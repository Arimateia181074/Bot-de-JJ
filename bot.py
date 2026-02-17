import discord
from discord.ext import commands
from discord import app_commands

import asyncio
import json
import os
import re
import time
import inspect
import logging
import unicodedata
from typing import Optional, Dict, Any

# =========================
# CONFIG
# =========================
TOKEN = os.getenv("DISCORD_TOKEN", "").strip()
SYNC_GLOBAL = True

DATA_FILE = "jj_data.json"
BACKUP_FILE = "jj_data.bak"
TMP_FILE = "jj_data.tmp"

# Tempo ativo: conta apenas intervalos curtos (não soma pausas longas)
ACTIVE_CAP_SECONDS = 15.0

# Se estiver OFFLINE, só conta tempo ativo se houve atividade recente
OFFLINE_ACTIVITY_GRACE_SECONDS = 120.0

# Relatório por inatividade
INACTIVITY_REPORT_AFTER_SECONDS = 30 * 60      # 30 minutos sem mensagem
INACTIVITY_REPORT_COOLDOWN_SECONDS = 60 * 60   # no máximo 1 por hora

# Alerta por infrações (total do ticket)
INFRACTION_ALERT_THRESHOLD = 15

# Baseline (novo modelo): nasce quando o servidor acumula 50 JJ "medidos" (delta_active > 0)
BASELINE_MIN_JJ = 50

# Limpeza mensal do baseline
BASELINE_AGING_PERIOD_SECONDS = 30 * 24 * 60 * 60   # 30 dias
BASELINE_AGING_DROP_USERS = 5
BASELINE_REJOIN_COOLDOWN_SECONDS = 60 * 60          # 1 hora sem reentrar após "drop"

# =========================
# LOGGING
# =========================
logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(name)s: %(message)s"
)
log = logging.getLogger("JJ")

# =========================
# INTENTS
# =========================
intents = discord.Intents.default()
intents.message_content = True
intents.guilds = True
intents.members = True
intents.presences = True  # necessário para status offline/online

bot = commands.Bot(command_prefix="!", intents=intents)

# =========================
# EXTENSO (1..100)
# =========================
NUM_WORDS: Dict[int, str] = {
    1: "UM", 2: "DOIS", 3: "TRÊS", 4: "QUATRO", 5: "CINCO",
    6: "SEIS", 7: "SETE", 8: "OITO", 9: "NOVE", 10: "DEZ",
    11: "ONZE", 12: "DOZE", 13: "TREZE",
    14: "CATORZE",  # aceita também QUATORZE via alias
    15: "QUINZE",
    16: "DEZESSEIS", 17: "DEZESSETE", 18: "DEZOITO", 19: "DEZENOVE",
    20: "VINTE", 30: "TRINTA", 40: "QUARENTA", 50: "CINQUENTA",
    60: "SESSENTA", 70: "SETENTA", 80: "OITENTA", 90: "NOVENTA",
    100: "CEM",
}

def _fill_21_99():
    ones = {1: "UM", 2: "DOIS", 3: "TRÊS", 4: "QUATRO", 5: "CINCO", 6: "SEIS", 7: "SETE", 8: "OITO", 9: "NOVE"}
    tens = {20: "VINTE", 30: "TRINTA", 40: "QUARENTA", 50: "CINQUENTA", 60: "SESSENTA", 70: "SETENTA", 80: "OITENTA", 90: "NOVENTA"}
    for u in range(1, 10):
        NUM_WORDS[20 + u] = f"{tens[20]} E {ones[u]}"
    for t in (30, 40, 50, 60, 70, 80, 90):
        for u in range(1, 10):
            NUM_WORDS[t + u] = f"{tens[t]} E {ones[u]}"

_fill_21_99()

ALIASES: Dict[str, int] = {"QUATORZE": 14}
WORD_TO_NUM: Dict[str, int] = {v: k for k, v in NUM_WORDS.items()}
WORD_TO_NUM.update(ALIASES)

# =========================
# STORAGE
# =========================
guild_config: Dict[int, Dict[str, int]] = {}
jj_data: Dict[int, Dict[int, Dict[str, Any]]] = {}

guild_stats: Dict[int, Dict[str, Any]] = {}

_save_lock = asyncio.Lock()

# ✅ CORRIGIDO: nunca tenta float(None) e nunca retorna None
def _safe_float(x, default=0.0) -> float:
    try:
        if x is None:
            return float(default) if default is not None else 0.0
        return float(x)
    except Exception:
        return float(default) if default is not None else 0.0

def _safe_int(x, default=0) -> int:
    try:
        if x is None:
            return int(default)
        return int(x)
    except Exception:
        return int(default)

def load_data():
    global guild_config, jj_data, guild_stats
    if not os.path.exists(DATA_FILE):
        return
    try:
        with open(DATA_FILE, "r", encoding="utf-8") as f:
            p = json.load(f)

        raw_gc = p.get("guild_config", {})
        raw_jj = p.get("jj_data", {})
        raw_stats = p.get("guild_stats", {})

        guild_config = {int(k): v for k, v in raw_gc.items() if isinstance(v, dict)}

        jj_data = {}
        for g, users in raw_jj.items():
            if not isinstance(users, dict):
                continue
            gid = int(g)
            jj_data[gid] = {}
            for u, d in users.items():
                try:
                    uid = int(u)
                except Exception:
                    continue
                if isinstance(d, dict):
                    jj_data[gid][uid] = d

        # stats (com migração do modelo antigo de lotes 25, se existir)
        guild_stats = {}
        for g, s in raw_stats.items():
            try:
                gid = int(g)
            except Exception:
                continue
            if not isinstance(s, dict):
                continue

            users = s.get("users", {})
            leaderboard = s.get("leaderboard", {})

            baseline_total_active_seconds = _safe_float(s.get("baseline_total_active_seconds", 0.0), default=0.0)
            baseline_total_jj = _safe_int(s.get("baseline_total_jj", 0), default=0)

            if baseline_total_jj == 0 and "baseline_lot_count" in s:
                old_sum = _safe_float(s.get("baseline_sum_seconds", 0.0), default=0.0)
                old_cnt = _safe_int(s.get("baseline_lot_count", 0), default=0)
                baseline_total_active_seconds = old_sum
                baseline_total_jj = old_cnt * 25

            fixed_users = {}
            if isinstance(users, dict):
                for uid_str, ud in users.items():
                    try:
                        uid = int(uid_str)
                    except Exception:
                        continue
                    if not isinstance(ud, dict):
                        continue

                    jj_count = ud.get("jj_count", None)
                    sum_seconds = ud.get("sum_seconds", None)

                    if jj_count is None and "lot_count" in ud:
                        old_lotc = _safe_int(ud.get("lot_count", 0), default=0)
                        jj_count = old_lotc * 25
                    if sum_seconds is None:
                        sum_seconds = 0.0

                    fixed_users[uid] = {
                        "first_contrib_at": _safe_float(ud.get("first_contrib_at", 0.0), default=0.0),
                        "sum_seconds": _safe_float(sum_seconds, default=0.0),
                        "jj_count": _safe_int(jj_count, default=0),
                        "excluded_until": _safe_float(ud.get("excluded_until", 0.0), default=0.0),
                    }

            fixed_lb = {}
            if isinstance(leaderboard, dict):
                for uid_str, v in leaderboard.items():
                    try:
                        uid = int(uid_str)
                    except Exception:
                        continue
                    fixed_lb[uid] = _safe_int(v, default=0)

            guild_stats[gid] = {
                "baseline_total_active_seconds": float(baseline_total_active_seconds),
                "baseline_total_jj": int(baseline_total_jj),
                "baseline_last_aging_at": _safe_float(s.get("baseline_last_aging_at", 0.0), default=0.0),
                "users": fixed_users,
                "leaderboard": fixed_lb,
            }

        log.info("Dados carregados com sucesso.")
    except Exception:
        log.exception("Falha ao carregar dados. Iniciando vazio.")
        guild_config, jj_data, guild_stats = {}, {}, {}

async def save_data():
    async with _save_lock:
        try:
            payload = {
                "guild_config": guild_config,
                "jj_data": jj_data,
                "guild_stats": guild_stats,
            }

            if os.path.exists(DATA_FILE):
                try:
                    with open(DATA_FILE, "r", encoding="utf-8") as src:
                        current = src.read()
                    with open(BACKUP_FILE, "w", encoding="utf-8") as bak:
                        bak.write(current)
                except Exception:
                    log.warning("Não foi possível criar backup do JSON.", exc_info=True)

            with open(TMP_FILE, "w", encoding="utf-8") as f:
                json.dump(payload, f, ensure_ascii=False, indent=2)

            os.replace(TMP_FILE, DATA_FILE)
        except Exception:
            log.exception("Falha ao salvar dados (atômico).")

def cfg_ready(gid: int) -> bool:
    c = guild_config.get(gid)
    if not c:
        return False
    for k in ("pay_channel", "alert_channel", "staff_role", "ticket_category"):
        if not isinstance(c.get(k), int) or c[k] == 0:
            return False
    return True

def bucket(gid: int) -> Dict[int, Dict[str, Any]]:
    jj_data.setdefault(gid, {})
    return jj_data[gid]

def stats_bucket(gid: int) -> Dict[str, Any]:
    s = guild_stats.setdefault(gid, {})
    s.setdefault("baseline_total_active_seconds", 0.0)
    s.setdefault("baseline_total_jj", 0)
    s.setdefault("baseline_last_aging_at", 0.0)
    s.setdefault("users", {})
    s.setdefault("leaderboard", {})
    return s

def stats_user(gid: int, uid: int) -> Dict[str, Any]:
    s = stats_bucket(gid)
    users = s["users"]
    u = users.setdefault(uid, {})
    u.setdefault("first_contrib_at", 0.0)
    u.setdefault("sum_seconds", 0.0)
    u.setdefault("jj_count", 0)
    u.setdefault("excluded_until", 0.0)
    return u

# =========================
# EMBEDS
# =========================
def emb(title: str, desc: str, color: int = 0x2B2D31) -> discord.Embed:
    e = discord.Embed(title=title.upper(), description=desc, color=color)
    e.timestamp = discord.utils.utcnow()
    e.set_footer(text="SISTEMA JJ • FISCALIZAÇÃO ATIVA")
    return e

async def send_e(target, title: str, desc: str, color: int = 0x2B2D31):
    await target.send(embed=emb(title, desc, color))

async def reply_e(inter: discord.Interaction, title: str, desc: str, color: int = 0x2B2D31, ephemeral: bool = True):
    if inter.response.is_done():
        await inter.followup.send(embed=emb(title, desc, color), ephemeral=ephemeral)
    else:
        await inter.response.send_message(embed=emb(title, desc, color), ephemeral=ephemeral)

# =========================
# JJ VALIDATION (RIGOROSO)
# =========================
def parse_jj(content: str) -> Optional[int]:
    if "\n" in content or "\r" in content or "\t" in content:
        return None

    # não pode ter espaços no começo/fim
    if content != content.strip():
        return None

    # deve terminar com UMA exclamação
    if not content.endswith("!"):
        return None
    if content.count("!") != 1:
        return None

    # apenas maiúsculas, acentos e espaço interno + !
    if not re.fullmatch(r"[A-ZÁÉÍÓÚÂÊÔÃÕÇ ]+!", content):
        return None

    word = content[:-1]
    if "  " in word:  # sem espaço duplo interno
        return None

    return WORD_TO_NUM.get(word)

# =========================
# TEXT_PAND DETECTOR
# =========================
def text_pand_hit(state: Dict[str, Any], now_ts: float) -> bool:
    last = state.get("last_valid_time")
    if last is None:
        state["last_valid_time"] = now_ts
        state["interval_base"] = None
        state["interval_hits"] = 0
        return False

    delta = now_ts - float(last)
    state["last_valid_time"] = now_ts

    if delta <= 0.05 or delta > 60:
        state["interval_base"] = None
        state["interval_hits"] = 0
        return False

    tol = 0.15
    base = state.get("interval_base")
    hits = int(state.get("interval_hits", 0))

    if base is None:
        state["interval_base"] = delta
        state["interval_hits"] = 1
        return False

    if abs(delta - float(base)) <= tol:
        hits += 1
        state["interval_hits"] = hits
    else:
        state["interval_base"] = delta
        state["interval_hits"] = 1

    return state["interval_hits"] >= 5

# =========================
# HELPERS
# =========================
def total_left(state: Dict[str, Any]) -> int:
    q = state.get("queue", [])
    if not q:
        return 0
    cur_total = int(q[0])
    prog = int(state.get("progress", 0))
    left_cur = max(0, cur_total - prog)
    left_next = sum(int(x) for x in q[1:]) if len(q) > 1 else 0
    return left_cur + left_next

def ensure_report_fields(st: Dict[str, Any]):
    now = time.time()
    st.setdefault("opened_at", now)
    st.setdefault("last_activity_at", now)
    st.setdefault("last_report_at", 0.0)
    st.setdefault("active_time", 0.0)

    st.setdefault("total_paid", 0)
    st.setdefault("total_infractions", 0)
    st.setdefault("inf_format", 0)
    st.setdefault("inf_order", 0)
    st.setdefault("inf_edit", 0)

    st.setdefault("series_completed", 0)
    st.setdefault("suspected", False)
    st.setdefault("suspected_any", False)

    st.setdefault("ticket_name", "")
    st.setdefault("inf_alert_sent", False)

    st.setdefault("baseline_pending_seconds", 0.0)
    st.setdefault("baseline_pending_jj", 0)

def ticket_ref(guild: discord.Guild, st: Dict[str, Any]) -> str:
    tid = int(st.get("ticket_channel", 0))
    tname = st.get("ticket_name") or "ticket-jj"
    ch = guild.get_channel(tid)
    if isinstance(ch, discord.TextChannel):
        return ch.mention
    return f"`{tname}` (ID: `{tid}`)"

def is_offline(member: discord.Member) -> bool:
    try:
        return member.status == discord.Status.offline
    except Exception:
        return False

def can_count_active_time(member: discord.Member, st: Dict[str, Any], now_ts: float) -> bool:
    if not is_offline(member):
        return True
    last_act = _safe_float(st.get("last_activity_at", 0.0), default=0.0)
    return (now_ts - last_act) <= OFFLINE_ACTIVITY_GRACE_SECONDS

def baseline_sec_per_jj(gid: int) -> Optional[float]:
    s = stats_bucket(gid)
    total_jj = int(s.get("baseline_total_jj", 0))
    total_sec = float(s.get("baseline_total_active_seconds", 0.0))
    if total_jj <= 0 or total_sec <= 0:
        return None
    return total_sec / total_jj

def performance_phrase(gid: int, paid: int, active_time: float) -> str:
    s = stats_bucket(gid)
    total_jj = int(s.get("baseline_total_jj", 0))
    total_sec = float(s.get("baseline_total_active_seconds", 0.0))

    if total_jj < BASELINE_MIN_JJ or total_sec <= 0:
        return f"Baseline do servidor ainda em construção: **{total_jj}/{BASELINE_MIN_JJ} JJ**."

    spj = total_sec / total_jj
    expected_seconds = max(1.0, paid * spj)
    ratio = active_time / expected_seconds if expected_seconds > 0 else 0.0

    if ratio <= 1.10:
        label = "RÁPIDO"
    elif ratio <= 1.50:
        label = "NORMAL"
    elif ratio <= 2.00:
        label = "LENTO"
    else:
        label = "MUITO LENTO"

    return (
        f"Padrão do servidor: **{spj:.2f}s/JJ** (base: {total_jj} JJ). "
        f"Esperado para {paid} JJ: **{expected_seconds:.1f}s**. "
        f"Tempo ativo: **{active_time:.1f}s** (**{ratio:.2f}×**) → **{label}**."
    )

async def delete_ticket_channel(guild: discord.Guild, channel_id: int, reason: str = "Encerramento automático do ticket JJ"):
    ch = guild.get_channel(channel_id)
    if isinstance(ch, discord.TextChannel):
        try:
            await ch.delete(reason=reason)
        except Exception:
            log.warning("Falha ao apagar ticket.", exc_info=True)

# =========================
# BASELINE: COMMIT / AGING
# =========================
def baseline_commit_if_clean(gid: int, uid: int, st: Dict[str, Any]):
    if st.get("suspected_any"):
        return

    pend_jj = int(st.get("baseline_pending_jj", 0))
    pend_sec = float(st.get("baseline_pending_seconds", 0.0))
    if pend_jj <= 0 or pend_sec <= 0:
        return

    now = time.time()
    u = stats_user(gid, uid)
    if float(u.get("excluded_until", 0.0)) > now:
        return

    s = stats_bucket(gid)
    s["baseline_total_active_seconds"] = float(s.get("baseline_total_active_seconds", 0.0)) + pend_sec
    s["baseline_total_jj"] = int(s.get("baseline_total_jj", 0)) + pend_jj

    if float(u.get("first_contrib_at", 0.0)) <= 0:
        u["first_contrib_at"] = now
    u["sum_seconds"] = float(u.get("sum_seconds", 0.0)) + pend_sec
    u["jj_count"] = int(u.get("jj_count", 0)) + pend_jj

async def baseline_monthly_aging_loop():
    await bot.wait_until_ready()
    while not bot.is_closed():
        try:
            now = time.time()
            for g in bot.guilds:
                gid = g.id
                s = stats_bucket(gid)
                last = float(s.get("baseline_last_aging_at", 0.0))
                if last <= 0:
                    s["baseline_last_aging_at"] = now
                    continue

                if (now - last) < BASELINE_AGING_PERIOD_SECONDS:
                    continue

                users: Dict[int, Dict[str, Any]] = s.get("users", {})
                candidates = []
                for uid, ud in users.items():
                    first = float(ud.get("first_contrib_at", 0.0))
                    jjc = int(ud.get("jj_count", 0))
                    sums = float(ud.get("sum_seconds", 0.0))
                    if first > 0 and jjc > 0 and sums > 0:
                        candidates.append((first, uid))

                candidates.sort(key=lambda x: x[0])
                drop = candidates[:BASELINE_AGING_DROP_USERS]

                if drop:
                    for _, uid in drop:
                        ud = users.get(uid, {})
                        sums = float(ud.get("sum_seconds", 0.0))
                        jjc = int(ud.get("jj_count", 0))

                        s["baseline_total_active_seconds"] = max(0.0, float(s.get("baseline_total_active_seconds", 0.0)) - sums)
                        s["baseline_total_jj"] = max(0, int(s.get("baseline_total_jj", 0)) - jjc)

                        ud["sum_seconds"] = 0.0
                        ud["jj_count"] = 0
                        ud["first_contrib_at"] = 0.0
                        ud["excluded_until"] = now + BASELINE_REJOIN_COOLDOWN_SECONDS
                        users[uid] = ud

                    s["users"] = users

                s["baseline_last_aging_at"] = now
                await save_data()
        except Exception:
            log.warning("Falha no baseline aging loop.", exc_info=True)

        await asyncio.sleep(24 * 60 * 60)

# =========================
# INACTIVITY REPORT LOOP
# =========================
async def inactivity_report_loop():
    await bot.wait_until_ready()
    while not bot.is_closed():
        try:
            now = time.time()
            for g in bot.guilds:
                gid = g.id
                if not cfg_ready(gid):
                    continue
                cfg = guild_config[gid]
                logs_chan = g.get_channel(cfg["alert_channel"])
                if not isinstance(logs_chan, discord.TextChannel):
                    continue

                b = bucket(gid)
                for uid, st in list(b.items()):
                    ensure_report_fields(st)

                    tid = int(st.get("ticket_channel", 0))
                    ch = g.get_channel(tid)
                    if not isinstance(ch, discord.TextChannel):
                        continue

                    last_act = float(st.get("last_activity_at", now))
                    last_rep = float(st.get("last_report_at", 0.0))
                    if (now - last_act) >= INACTIVITY_REPORT_AFTER_SECONDS and (now - last_rep) >= INACTIVITY_REPORT_COOLDOWN_SECONDS:
                        paid = int(st.get("total_paid", 0))
                        infra = int(st.get("total_infractions", 0))
                        left = total_left(st)
                        perf = performance_phrase(gid, paid, float(st.get("active_time", 0.0)))

                        staff_role = g.get_role(cfg["staff_role"])
                        mention_staff = staff_role.mention if staff_role else "@staff"

                        await send_e(
                            logs_chan,
                            "RELATÓRIO PARCIAL • INATIVIDADE",
                            (
                                f"{mention_staff}\n"
                                f"Jogador: <@{uid}>\n"
                                f"Ticket: {ticket_ref(g, st)}\n"
                                f"📌 Pago até agora: **{paid}** JJ | Restante: **{left}** JJ\n"
                                f"⚠️ Infrações totais: **{infra}** (Formato {int(st.get('inf_format',0))} | Ordem {int(st.get('inf_order',0))} | Edição {int(st.get('inf_edit',0))})\n"
                                f"⏱ Tempo ativo: **{float(st.get('active_time',0.0)):.1f}s**\n"
                                f"🏁 Desempenho: {perf}"
                            ),
                            0xFEE75C
                        )
                        st["last_report_at"] = now

                await save_data()
        except Exception:
            log.warning("Falha no inactivity report loop.", exc_info=True)

        await asyncio.sleep(120)

# =========================
# TICKETS
# =========================
def normalize_channel_base(name: str) -> str:
    name = unicodedata.normalize("NFD", name)
    name = "".join(c for c in name if unicodedata.category(c) != "Mn")
    name = name.lower()
    name = re.sub(r"[^a-z0-9]+", "-", name)
    name = re.sub(r"-{2,}", "-", name).strip("-")
    return name or "usuario"

async def create_ticket(guild: discord.Guild, member: discord.Member, cfg: Dict[str, int]) -> discord.TextChannel:
    category = guild.get_channel(cfg["ticket_category"])
    if not isinstance(category, discord.CategoryChannel):
        raise RuntimeError("Categoria de tickets inválida.")

    staff_role = guild.get_role(cfg["staff_role"])
    if staff_role is None:
        raise RuntimeError("Cargo responsável inválido.")

    me = guild.get_member(bot.user.id) if bot.user else None

    overwrites = {
        guild.default_role: discord.PermissionOverwrite(view_channel=False),
        member: discord.PermissionOverwrite(view_channel=True, send_messages=True, read_message_history=True),
        staff_role: discord.PermissionOverwrite(view_channel=True, send_messages=True, read_message_history=True),
    }
    if me:
        overwrites[me] = discord.PermissionOverwrite(view_channel=True, send_messages=True, manage_channels=True, read_message_history=True)

    base = normalize_channel_base(member.display_name)
    desired = f"{base}-jjs"

    chan_name = desired
    i = 2
    existing = {c.name for c in guild.channels if isinstance(c, discord.TextChannel)}
    while chan_name in existing:
        chan_name = f"{desired}-{i}"
        i += 1

    return await guild.create_text_channel(
        name=chan_name,
        category=category,
        overwrites=overwrites,
        reason="Ticket automático de JJ"
    )

# =========================
# CORE MONITOR
# =========================
async def maybe_send_infraction_alert(guild: discord.Guild, member: discord.Member, st: Dict[str, Any], cfg: Dict[str, int]):
    if st.get("inf_alert_sent"):
        return
    total_inf = int(st.get("total_infractions", 0))
    if total_inf < INFRACTION_ALERT_THRESHOLD:
        return

    logs_chan = guild.get_channel(cfg["alert_channel"])
    if not isinstance(logs_chan, discord.TextChannel):
        return

    staff_role = guild.get_role(cfg["staff_role"])
    mention_staff = staff_role.mention if staff_role else "@staff"

    await send_e(
        logs_chan,
        "ALERTA • INFRAÇÕES ELEVADAS",
        (
            f"{mention_staff}\n"
            f"Jogador: {member.mention}\n"
            f"Ticket: {ticket_ref(guild, st)}\n"
            f"⚠️ Infrações totais: **{total_inf}**\n"
            f"• Formato: **{int(st.get('inf_format',0))}**\n"
            f"• Ordem: **{int(st.get('inf_order',0))}**\n"
            f"• Edição: **{int(st.get('inf_edit',0))}**\n"
        ),
        0xED4245
    )
    st["inf_alert_sent"] = True

async def send_series_log(guild: discord.Guild, member: discord.Member, finished_amount: int, st: Dict[str, Any], cfg: Dict[str, int]):
    logs_chan = guild.get_channel(cfg["alert_channel"])
    if not isinstance(logs_chan, discord.TextChannel):
        return
    staff_role = guild.get_role(cfg["staff_role"])
    mention_staff = staff_role.mention if staff_role else "@staff"

    q = st.get("queue", [])
    rest_info = f"Restam **{sum(int(x) for x in q)}** JJ em outras série(s)." if q else "Não há outras séries pendentes."

    await send_e(
        logs_chan,
        "SÉRIE CONCLUÍDA",
        (
            f"{mention_staff}\n"
            f"{member.mention} concluiu uma série de **{finished_amount}** JJ.\n"
            f"{rest_info}\n"
            f"Ticket: {ticket_ref(guild, st)}"
        ),
        0x5865F2
    )

async def send_textpand_log(guild: discord.Guild, member: discord.Member, st: Dict[str, Any], cfg: Dict[str, int]):
    logs_chan = guild.get_channel(cfg["alert_channel"])
    if not isinstance(logs_chan, discord.TextChannel):
        return
    staff_role = guild.get_role(cfg["staff_role"])
    mention_staff = staff_role.mention if staff_role else "@staff"

    await send_e(
        logs_chan,
        "SUSPEITA DE TEXT_PAND",
        (
            f"{mention_staff}\n"
            f"Padrão de intervalos **muito fixos** detectado no pagamento.\n"
            f"Jogador: {member.mention}\n"
            f"Ticket: {ticket_ref(guild, st)}\n\n"
            f"➡️ Observação: **suspeita** (sem punição automática)."
        ),
        0xFEE75C
    )

async def send_final_report(guild: discord.Guild, member: discord.Member, st: Dict[str, Any], cfg: Dict[str, int]):
    logs_chan = guild.get_channel(cfg["alert_channel"])
    if not isinstance(logs_chan, discord.TextChannel):
        return

    staff_role = guild.get_role(cfg["staff_role"])
    mention_staff = staff_role.mention if staff_role else "@staff"

    opened = float(st.get("opened_at", 0.0))
    opened_txt = f"<t:{int(opened)}:f>" if opened > 0 else "`desconhecido`"
    closed_ts = time.time()
    closed_txt = f"<t:{int(closed_ts)}:f>"

    paid = int(st.get("total_paid", 0))
    infra = int(st.get("total_infractions", 0))
    active_time = float(st.get("active_time", 0.0))
    perf = performance_phrase(guild.id, paid, active_time)

    await send_e(
        logs_chan,
        "RELATÓRIO FINAL • QUITAÇÃO JJ",
        (
            f"{mention_staff}\n"
            f"👤 Jogador: {member.mention}\n"
            f"🧾 Ticket: {ticket_ref(guild, st)}\n"
            f"🕒 Aberto em: {opened_txt}\n"
            f"✅ Quitado em: {closed_txt}\n\n"
            f"📌 **Total pago:** **{paid}** JJ\n"
            f"⚠️ **Infrações totais:** **{infra}**\n"
            f"• Formato inválido: **{int(st.get('inf_format', 0))}**\n"
            f"• Ordem violada: **{int(st.get('inf_order', 0))}**\n"
            f"• Edição (grave): **{int(st.get('inf_edit', 0))}**\n\n"
            f"⏱ **Tempo ativo:** **{active_time:.1f}s**\n"
            f"🧩 Séries concluídas: **{int(st.get('series_completed', 0))}**\n"
            f"🤖 Suspeita text_pand: **{'SIM' if st.get('suspected_any') else 'NÃO'}**\n\n"
            f"🏁 Desempenho: {perf}"
        ),
        0x57F287
    )

async def handle_series_completion(guild: discord.Guild, member: discord.Member, st: Dict[str, Any], cfg: Dict[str, int]):
    q = st.get("queue", [])
    if not q:
        return

    ticket_id = int(st.get("ticket_channel", 0))
    ticket = guild.get_channel(ticket_id)
    if not isinstance(ticket, discord.TextChannel):
        return

    cur_total = int(q[0])
    prog = int(st.get("progress", 0))
    if prog < cur_total:
        return

    finished_amount = int(q[0])
    q.pop(0)

    st["series_completed"] = int(st.get("series_completed", 0)) + 1
    await send_series_log(guild, member, finished_amount, st, cfg)

    if not q:
        await send_e(
            ticket,
            "QUITAÇÃO CONFIRMADA",
            f"{member.mention}\n✅ Todas as séries de JJ foram **CONCLUÍDAS**.\n📌 Este ticket será encerrado automaticamente.",
            0x57F287
        )

        baseline_commit_if_clean(guild.id, member.id, st)

        s = stats_bucket(guild.id)
        lb = s["leaderboard"]
        lb[member.id] = int(lb.get(member.id, 0)) + int(st.get("total_paid", 0))

        await send_final_report(guild, member, st, cfg)

        b = bucket(guild.id)
        b.pop(member.id, None)
        await save_data()

        await asyncio.sleep(2.0)
        await delete_ticket_channel(guild, ticket_id, reason="Ticket JJ apagado: jogador concluiu todas as séries")
        return

    next_total = int(q[0])
    st.update({
        "progress": 0,
        "expected": 1,
        "suspected": False,
        "last_valid_time": None,
        "interval_base": None,
        "interval_hits": 0,
        "infractions": 0
    })

    await send_e(
        ticket,
        "SÉRIE ENCERRADA • NOVA SÉRIE PENDENTE",
        f"{member.mention}\n✅ Série concluída.\n⚠️ Há nova série pendente de **{next_total}** JJ.\n📌 Total restante: **{total_left(st)}** JJ.",
        0x5865F2
    )
    await save_data()

async def process_ticket_message(message: discord.Message):
    if not message.guild or message.author.bot:
        return

    gid = message.guild.id
    if not cfg_ready(gid):
        return

    b = bucket(gid)
    st = b.get(message.author.id)

    # qualquer mensagem do usuário atualiza atividade
    if st:
        ensure_report_fields(st)
        st["last_activity_at"] = time.time()

    # só processa pagamento dentro do ticket
    if not st:
        return
    if message.channel.id != int(st.get("ticket_channel", 0)):
        return

    cfg = guild_config[gid]
    ticket = message.channel

    ensure_report_fields(st)

    n = parse_jj(message.content)
    if n is None:
        st["infractions"] = int(st.get("infractions", 0)) + 1
        st["total_infractions"] = int(st.get("total_infractions", 0)) + 1
        st["inf_format"] = int(st.get("inf_format", 0)) + 1

        await send_e(
            ticket,
            "INFRAÇÃO: FORMATO INVÁLIDO",
            (
                f"{message.author.mention}\n"
                f"🚫 Mensagem fora do padrão obrigatório.\n\n"
                f"✅ Exemplo certo: `UM!`\n"
                f"✅ Sequência: `UM!` → `DOIS!` → `TRÊS!` ...\n"
                f"✅ Compostos: `VINTE E UM!`\n"
                f"🚫 Proibido: espaços no início/fim, quebra de linha, texto extra, números.\n\n"
                f"📌 Infrações nesta série: **{st['infractions']}**"
            ),
            0xED4245
        )
        await maybe_send_infraction_alert(message.guild, message.author, st, cfg)
        await save_data()
        return

    expected = int(st.get("expected", 1))
    if n != expected:
        st["infractions"] = int(st.get("infractions", 0)) + 1
        st["total_infractions"] = int(st.get("total_infractions", 0)) + 1
        st["inf_order"] = int(st.get("inf_order", 0)) + 1

        exp_word = NUM_WORDS.get(expected, str(expected))
        if expected == 14:
            exp_word = "CATORZE/QUATORZE"

        await send_e(
            ticket,
            "INFRAÇÃO: ORDEM VIOLADA",
            (
                f"{message.author.mention}\n"
                f"Você enviou **{message.content}**.\n"
                f"✅ O próximo correto era **`{exp_word}!`**.\n\n"
                f"🚫 Ordem crescente é obrigatória.\n"
                f"📌 Infrações nesta série: **{st['infractions']}**"
            ),
            0xED4245
        )
        await maybe_send_infraction_alert(message.guild, message.author, st, cfg)
        await save_data()
        return

    now_ts = time.time()

    delta_active = 0.0
    last_valid = st.get("last_valid_time")
    if last_valid is not None and can_count_active_time(message.author, st, now_ts):
        delta = now_ts - float(last_valid)
        if 0.0 < delta <= 60.0:
            delta_active = min(delta, ACTIVE_CAP_SECONDS)
            st["active_time"] = float(st.get("active_time", 0.0)) + delta_active

    st["progress"] = int(st.get("progress", 0)) + 1
    st["expected"] = expected + 1
    st["total_paid"] = int(st.get("total_paid", 0)) + 1

    if delta_active > 0:
        st["baseline_pending_seconds"] = float(st.get("baseline_pending_seconds", 0.0)) + delta_active
        st["baseline_pending_jj"] = int(st.get("baseline_pending_jj", 0)) + 1

    if text_pand_hit(st, now_ts) and not bool(st.get("suspected", False)):
        st["suspected"] = True
        st["suspected_any"] = True
        await send_textpand_log(message.guild, message.author, st, cfg)

    # sempre atualiza last_valid_time ao validar
    st["last_valid_time"] = now_ts

    left = total_left(st)
    if st["progress"] % 15 == 0 and left > 0:
        await send_e(
            ticket,
            "REGISTRO DE PROGRESSO",
            f"{message.author.mention}\n✅ Parcial confirmada: **{st['progress']}** JJ válidos.\n📌 Restam **{left}** JJ para quitação total.",
            0x5865F2
        )

    await maybe_send_infraction_alert(message.guild, message.author, st, cfg)
    await handle_series_completion(message.guild, message.author, st, cfg)
    await save_data()

@bot.event
async def on_message(message: discord.Message):
    await process_ticket_message(message)
    await bot.process_commands(message)

@bot.event
async def on_message_edit(before: discord.Message, after: discord.Message):
    if not after.guild or after.author.bot:
        return
    gid = after.guild.id
    if not cfg_ready(gid):
        return

    st = bucket(gid).get(after.author.id)
    if not st:
        return
    if after.channel.id != int(st.get("ticket_channel", 0)):
        return

    ensure_report_fields(st)
    st["last_activity_at"] = time.time()

    st["infractions"] = int(st.get("infractions", 0)) + 1
    st["total_infractions"] = int(st.get("total_infractions", 0)) + 1
    st["inf_edit"] = int(st.get("inf_edit", 0)) + 1

    await send_e(
        after.channel,
        "INFRAÇÃO GRAVE: EDIÇÃO DETECTADA",
        (
            f"{after.author.mention}\n"
            f"🚫 Editar mensagens é proibido durante o pagamento.\n"
            f"✅ Envie a próxima mensagem no padrão correto e siga a ordem.\n\n"
            f"📌 Infrações nesta série: **{st['infractions']}**"
        ),
        0xED4245
    )

    cfg = guild_config[gid]
    await maybe_send_infraction_alert(after.guild, after.author, st, cfg)
    await save_data()

# =========================
# PERMISSIONS
# =========================
def is_admin(inter: discord.Interaction) -> bool:
    return inter.user.guild_permissions.manage_guild

def has_role(member: discord.Member, role_id: int) -> bool:
    return any(r.id == role_id for r in member.roles)

async def require_guild(inter: discord.Interaction) -> bool:
    if inter.guild is None:
        await reply_e(inter, "COMANDO BLOQUEADO", "🚫 Este comando só pode ser usado **dentro de um servidor**.", 0xED4245, True)
        return False
    return True

def can_staff(inter: discord.Interaction, cfg: Dict[str, int]) -> bool:
    if is_admin(inter):
        return True
    role = inter.guild.get_role(cfg["staff_role"]) if inter.guild else None
    return bool(role and has_role(inter.user, role.id))

# =========================
# SYNC
# =========================
async def sync_everywhere():
    if SYNC_GLOBAL:
        await bot.tree.sync()
    for g in bot.guilds:
        try:
            guild_obj = discord.Object(id=g.id)
            bot.tree.clear_commands(guild=guild_obj)
            await bot.tree.sync(guild=guild_obj)
            await asyncio.sleep(1.0)
        except Exception:
            log.warning("Falha sync guild %s", g.id, exc_info=True)

# =========================
# COMMANDS
# =========================
class JJ(commands.Cog):
    def __init__(self, bot_: commands.Bot):
        self.bot = bot_

    @app_commands.command(
        name="jj_configurar",
        description="Configura o sistema de JJ no servidor."
    )
    @app_commands.describe(
        canal_pagamento="Canal onde os superiores usarão /jj_pedir.",
        canal_avisos="Canal de logs (suspeita, relatórios, alertas).",
        cargo_responsavel="Cargo dos superiores/responsáveis.",
        categoria_tickets="Categoria onde os tickets serão criados."
    )
    async def jj_configurar(
        self,
        inter: discord.Interaction,
        canal_pagamento: discord.TextChannel,
        canal_avisos: discord.TextChannel,
        cargo_responsavel: discord.Role,
        categoria_tickets: discord.CategoryChannel
    ):
        if not await require_guild(inter):
            return
        if not is_admin(inter):
            await reply_e(inter, "ACESSO NEGADO", "Permissão necessária: **Gerenciar Servidor**.", 0xED4245, True)
            return

        guild_config[inter.guild_id] = {
            "pay_channel": canal_pagamento.id,
            "alert_channel": canal_avisos.id,
            "staff_role": cargo_responsavel.id,
            "ticket_category": categoria_tickets.id
        }
        await save_data()

        await reply_e(
            inter,
            "CONFIGURAÇÃO REGISTRADA",
            (
                f"✅ Canal /jj_pedir: {canal_pagamento.mention}\n"
                f"✅ Canal de logs: {canal_avisos.mention}\n"
                f"✅ Cargo responsável: {cargo_responsavel.mention}\n"
                f"✅ Categoria de tickets: {categoria_tickets.mention}\n\n"
                f"📌 O pagamento acontece **somente dentro do ticket**."
            ),
            0x57F287,
            True
        )

    @app_commands.command(
        name="jj_paineldecontrole",
        description="Mostra as configurações e baseline atual."
    )
    async def jj_paineldecontrole(self, inter: discord.Interaction):
        if not await require_guild(inter):
            return
        gid = inter.guild_id
        if not cfg_ready(gid):
            await reply_e(inter, "SISTEMA NÃO CONFIGURADO", "Use **/jj_configurar** para ativar.", 0xFEE75C, True)
            return

        cfg = guild_config[gid]
        g = inter.guild
        cmd_chan = g.get_channel(cfg["pay_channel"])
        logs_chan = g.get_channel(cfg["alert_channel"])
        role = g.get_role(cfg["staff_role"])
        cat = g.get_channel(cfg["ticket_category"])

        s = stats_bucket(gid)
        total_jj = int(s.get("baseline_total_jj", 0))
        spj = baseline_sec_per_jj(gid)
        baseline_txt = f"{spj:.2f}s/JJ (base: {total_jj} JJ)" if (spj and total_jj >= BASELINE_MIN_JJ) else f"em construção: {total_jj}/{BASELINE_MIN_JJ} JJ"

        await reply_e(
            inter,
            "PAINEL DE CONTROLE",
            (
                f"**Canal /jj_pedir:** {cmd_chan.mention if isinstance(cmd_chan, discord.TextChannel) else '`Inválido`'}\n"
                f"**Canal de logs:** {logs_chan.mention if isinstance(logs_chan, discord.TextChannel) else '`Inválido`'}\n"
                f"**Cargo responsável:** {role.mention if role else '`Inválido`'}\n"
                f"**Categoria tickets:** {cat.mention if isinstance(cat, discord.CategoryChannel) else '`Inválido`'}\n\n"
                f"✅ Padrão: `UM!` → `DOIS!` → `TRÊS!` ...\n"
                f"✅ Compostos: `VINTE E UM!`\n"
                f"⏱ Baseline servidor: **{baseline_txt}** (exclui suspeitos)\n"
                f"📌 Relatório parcial: 30 min sem mensagem (máx 1/h)."
            ),
            0x5865F2,
            True
        )

    @app_commands.command(
        name="jj_pedir",
        description="Aplica JJ a um jogador e abre ticket exclusivo."
    )
    @app_commands.describe(jogador="Jogador que vai pagar", quantidade="Quantidade desta série (máx 100)")
    async def jj_pedir(self, inter: discord.Interaction, jogador: discord.Member, quantidade: int):
        if not await require_guild(inter):
            return
        gid = inter.guild_id

        if not cfg_ready(gid):
            await reply_e(inter, "SISTEMA NÃO CONFIGURADO", "Use **/jj_configurar** antes.", 0xFEE75C, True)
            return

        cfg = guild_config[gid]

        if inter.channel_id != cfg["pay_channel"]:
            ch = inter.guild.get_channel(cfg["pay_channel"])
            await reply_e(inter, "CANAL INCORRETO", f"Use este comando em {ch.mention if isinstance(ch, discord.TextChannel) else 'um canal configurado'}.", 0xED4245, True)
            return

        if not can_staff(inter, cfg):
            await reply_e(inter, "ACESSO NEGADO", "Apenas o **cargo responsável** (ou admin) pode aplicar JJ.", 0xED4245, True)
            return

        if quantidade <= 0 or quantidade > 100:
            await reply_e(inter, "QUANTIDADE INVÁLIDA", "Informe um valor entre **1 e 100**.", 0xFEE75C, True)
            return

        b = bucket(gid)
        st = b.get(jogador.id)

        if st:
            ensure_report_fields(st)
            st["queue"].append(int(quantidade))
            await save_data()

            await reply_e(
                inter,
                "SÉRIE ADICIONADA",
                (
                    f"✅ Série de **{quantidade}** JJ adicionada para {jogador.mention}.\n"
                    f"📌 Total pendente: **{total_left(st)}**\n"
                    f"Ticket: {ticket_ref(inter.guild, st)}"
                ),
                0x57F287,
                True
            )
            return

        try:
            ticket = await create_ticket(inter.guild, jogador, cfg)
        except Exception as e:
            await reply_e(inter, "FALHA AO CRIAR TICKET", f"Detalhes: `{e}`", 0xED4245, True)
            return

        st = {
            "queue": [int(quantidade)],
            "progress": 0,
            "expected": 1,
            "ticket_channel": ticket.id,
            "ticket_name": ticket.name,
            "suspected": False,
            "last_valid_time": None,
            "interval_base": None,
            "interval_hits": 0,
            "infractions": 0
        }
        ensure_report_fields(st)
        b[jogador.id] = st
        await save_data()

        await reply_e(
            inter,
            "PEDIDO REGISTRADO",
            f"✅ {jogador.mention} recebeu **{quantidade}** JJ.\n📌 Ticket aberto: {ticket.mention}",
            0x57F287,
            True
        )

        await send_e(
            ticket,
            "ORDEM DE PAGAMENTO",
            (
                f"{jogador.mention}\n"
                f"Você deve pagar **{quantidade}** JJ.\n\n"
                f"✅ Padrão: `UM!` → `DOIS!` → `TRÊS!` ...\n"
                f"✅ Compostos: `VINTE E UM!`\n"
                f"🚫 Proibido: espaços início/fim, quebras de linha, texto extra, números, fora de ordem ou editar.\n"
                f"📌 A cada 15 JJ válidos, o sistema mostra o restante."
            ),
            0x5865F2
        )

    # ✅ NOVO: lista de pendências (staff/admin)
    @app_commands.command(
        name="jj_listaspendentes",
        description="Mostra quem está pagando JJ, quanto fez e quanto falta (staff/admin)."
    )
    async def jj_listaspendentes(self, inter: discord.Interaction):
        if not await require_guild(inter):
            return
        gid = inter.guild_id

        if not cfg_ready(gid):
            await reply_e(inter, "SISTEMA NÃO CONFIGURADO", "Use **/jj_configurar**.", 0xFEE75C, True)
            return

        cfg = guild_config[gid]
        if not can_staff(inter, cfg):
            await reply_e(inter, "ACESSO NEGADO", "Apenas staff/admin pode usar este comando.", 0xED4245, True)
            return

        b = bucket(gid)
        if not b:
            await reply_e(inter, "PENDÊNCIAS", "✅ Não há tickets de JJ abertos agora.", 0x57F287, True)
            return

        # monta lista: (restante_total, infra_total, uid, linha)
        rows = []
        g = inter.guild
        for uid, st in b.items():
            ensure_report_fields(st)
            q = st.get("queue", [])
            if not q:
                continue
            cur_total = int(q[0])
            prog = int(st.get("progress", 0))
            left_total = total_left(st)

            infra = int(st.get("total_infractions", 0))
            suspected = "SIM" if st.get("suspected_any") else "NÃO"

            line = (
                f"• <@{uid}> | Ticket: {ticket_ref(g, st)}\n"
                f"  Série atual: **{prog}/{cur_total}** | Restante total: **{left_total}** | Infrações: **{infra}** | Suspeita: **{suspected}**"
            )
            rows.append((left_total, infra, uid, line))

        if not rows:
            await reply_e(inter, "PENDÊNCIAS", "✅ Não há tickets de JJ abertos agora.", 0x57F287, True)
            return

        # ordena: quem deve mais primeiro, depois mais infrações
        rows.sort(key=lambda x: (x[0], x[1]), reverse=True)

        # limite pra não estourar embed (mostra até 15)
        show = rows[:15]
        txt = "\n\n".join(r[3] for r in show)
        if len(rows) > 15:
            txt += f"\n\n… e mais **{len(rows) - 15}** pendência(s)."

        await reply_e(
            inter,
            "LISTA DE PENDÊNCIAS • JJ",
            txt,
            0x5865F2,
            True
        )

    @app_commands.command(
        name="jj_listageral",
        description="Mostra ranking de JJ pagos (global do servidor)."
    )
    async def jj_listageral(self, inter: discord.Interaction):
        if not await require_guild(inter):
            return
        gid = inter.guild_id
        if not cfg_ready(gid):
            await reply_e(inter, "SISTEMA NÃO CONFIGURADO", "Use **/jj_configurar**.", 0xFEE75C, True)
            return

        s = stats_bucket(gid)
        lb: Dict[int, int] = s.get("leaderboard", {})
        if not lb:
            await reply_e(inter, "LISTA GERAL", "Ainda não há registros de JJ pagos.", 0xFEE75C, True)
            return

        top = sorted(lb.items(), key=lambda kv: kv[1], reverse=True)[:20]
        lines = [f"**#{i+1}** <@{uid}> — **{val}** JJ" for i, (uid, val) in enumerate(top)]
        await reply_e(inter, "LISTA GERAL • JJ PAGOS", "\n".join(lines), 0x5865F2, True)

    @app_commands.command(
        name="resetlistageral",
        description="Reseta o ranking geral de JJ pagos (staff/admin)."
    )
    async def resetlistageral(self, inter: discord.Interaction):
        if not await require_guild(inter):
            return
        gid = inter.guild_id
        if not cfg_ready(gid):
            await reply_e(inter, "SISTEMA NÃO CONFIGURADO", "Use **/jj_configurar**.", 0xFEE75C, True)
            return
        cfg = guild_config[gid]
        if not can_staff(inter, cfg):
            await reply_e(inter, "ACESSO NEGADO", "Apenas staff/admin.", 0xED4245, True)
            return

        s = stats_bucket(gid)
        s["leaderboard"] = {}
        await save_data()
        await reply_e(inter, "LISTA GERAL RESETADA", "✅ Ranking de JJ pagos foi resetado.", 0x57F287, True)

    @app_commands.command(
        name="jj_reset",
        description="Reinicia a sincronização dos comandos do bot com o Discord."
    )
    async def jj_reset(self, inter: discord.Interaction):
        if not await require_guild(inter):
            return
        if not is_admin(inter):
            await reply_e(inter, "ACESSO NEGADO", "Permissão necessária: **Gerenciar Servidor**.", 0xED4245, True)
            return

        await reply_e(inter, "SINCRONIZAÇÃO", "⏳ Atualizando comandos (global + servidores)...", 0x5865F2, True)
        try:
            await sync_everywhere()
            await reply_e(inter, "SINCRONIZAÇÃO CONCLUÍDA", "✅ Comandos atualizados com sucesso.", 0x57F287, True)
        except Exception as e:
            await reply_e(inter, "FALHA NA SINCRONIZAÇÃO", f"Detalhes: `{e}`", 0xED4245, True)

# =========================
# ERR HANDLER
# =========================
@bot.tree.error
async def on_app_command_error(inter: discord.Interaction, error: app_commands.AppCommandError):
    await reply_e(inter, "ERRO DE OPERAÇÃO", f"Detalhes: `{error}`", 0xED4245, True)

# =========================
# READY
# =========================
@bot.event
async def on_ready():
    load_data()

    if not bot.get_cog("JJ"):
        maybe = bot.add_cog(JJ(bot))
        if inspect.isawaitable(maybe):
            await maybe

    try:
        await sync_everywhere()
    except Exception:
        log.warning("Falha no sync.", exc_info=True)

    if not getattr(bot, "_jj_loops_started", False):
        bot._jj_loops_started = True
        bot.loop.create_task(inactivity_report_loop())
        bot.loop.create_task(baseline_monthly_aging_loop())

    log.info("Bot online: %s | servidores: %s", bot.user, len(bot.guilds))

# =========================
# RUN
# =========================
if __name__ == "__main__":
    if not TOKEN:
        log.error("DISCORD_TOKEN vazio. Defina a variável de ambiente DISCORD_TOKEN e rode novamente.")
        raise SystemExit(1)

    bot.run(TOKEN)
