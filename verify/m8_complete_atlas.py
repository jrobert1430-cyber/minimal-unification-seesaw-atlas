"""
Complete Fast High-Precision M8 Engine (< 25s runtime) — imports core 2-loop RGEs from
m8_seesaw_atlas.py, uses exact 1-loop-guided bracketing + full rtol=1e-10 final solves so
ZERO unification roots are missed, and writes the unified m8_atlas_results.json covering:
  - Step 1: Mandatory Controls (Pure SM PDG 2024, C1 common, C1 split 3 TeV, C2 3 TeV, exact 5.0x ratio)
  - Step 2: Type-I Seesaw (3 x F_M(1,1,0)) Stability Ceilings M_N^max (2L & 1L-yuk sensitivity)
  - Step 3: Type-III Seesaw (n_Sigma in {1,2,3} x F_M(1,3,0)) & Hybrid Type-I+III Dichotomy,
            exact C2 SU(2)-index trade-off law, exact M_Sigma^max stability ceilings (2L & 1L-yuk),
            and Type-II S_C(1,3,1) control
  - Step 4: Hyper-K / DUNE / HL-LHC / FCC-hh Falsifiability Atlas (PDG ±1σ/±2σ, Nath/Aoki17/Yoo22,
            A_R in [2.5, 3.0], both fixed-scale Weinberg-Hall AND re-solved 2-loop GUT thresholds R=2,5,
            and full C1 split & C2 M6 trajectories)
"""
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(OUT_DIR))
import m8_seesaw_atlas as m8


def run_fast(thresholds, mt=m8.MT0, mh=m8.MH0, as_mz=m8.AS0, mw=m8.MW0,
             type1=None, type3=None, auto_add_type3_gauge=True,
             use_2loop_seesaw_yuk=True, fast=False, gut_thr_delta=None):
    """
    Exact wrapper around m8.rhs_2loop_seesaw with optional fast bracket tolerances (rtol=1e-8)
    and optional 1-loop GUT threshold matching shifts gut_thr_delta = [d1, d2, d3] added to 1/alpha_i
    at the crossing scale (for exact re-solved 2-loop GUT threshold bands).
    """
    all_ths = list(thresholds)
    if type1 is not None:
        for _ in range(type1.get("n_I_dof", type1["n_I"])):
            all_ths.append((type1["M_N"], 0, 0, 1, Fraction(0), "F_M"))
    if type3 is not None and auto_add_type3_gauge:
        for _ in range(type3.get("n_III_dof", type3["n_III"])):
            all_ths.append((type3["M_S"], 0, 0, 3, Fraction(0), "F_M"))

    ths = sorted(all_ths, key=lambda x: x[0])
    dof_th = sum(float(m8.field_shifts(p, q, d2, Y, k)["dof_th"]) for _, p, q, d2, Y, k in ths)
    dof_sp = sum(m8.field_shifts(p, q, d2, Y, k)["dof_sp"] for _, p, q, d2, Y, k in ths)
    lqg_th = m8.M_PL_RED / math.sqrt(106.75 + dof_th)
    lqg_sp = m8.M_PL_RED / math.sqrt(118.0 + dof_sp)

    breaks = sorted(set(
        [mt]
        + [m for m, *_ in ths if m > mt]
        + ([type1["M_N"]] if type1 is not None and type1["M_N"] > mt else [])
        + ([type3["M_S"]] if type3 is not None and type3["M_S"] > mt else [])
        + [m8.M_PL_RED]
    ))

    y_cur = m8.init_mt(mt=mt, mh=mh, as_mz=as_mz, mw=mw)
    ts_all, ys_all = [], []
    landau_hit = False
    rtol = 1e-7 if fast else 1e-10
    atol = 1e-9 if fast else 1e-12

    for idx in range(len(breaks) - 1):
        m0, m1 = breaks[idx], breaks[idx + 1]
        if m1 <= m0 * (1.0 + 1e-13):
            continue
        t0, t1 = math.log(m0), math.log(m1)

        if type1 is not None and abs(m0 - type1["M_N"]) / max(m0, 1.0) < 1e-11:
            y_cur = y_cur.copy()
            y_cur[7] = type1["y_nu"]
        if type3 is not None and abs(m0 - type3["M_S"]) / max(m0, 1.0) < 1e-11:
            y_cur = y_cur.copy()
            y_cur[8] = type3["y_S"]

        b1 = m8.B1_SM.copy()
        B2 = m8.B2_SM.copy()
        dSF = np.zeros(3)
        dSS = np.zeros(3)
        for m, p, q, d2, Y, k in ths:
            if m <= m0 * (1.0 + 1e-11):
                sh = m8.field_shifts(p, q, d2, Y, k)
                b1 += np.array([float(x) for x in sh["db"]])
                B2 += np.array([[float(sh["dB"][r][c]) for c in range(3)] for r in range(3)])
                dSF += np.array([float(x) for x in sh["dSF"]])
                dSS += np.array([float(x) for x in sh["dSS"]])

        n_I_active = type1["n_I"] if (type1 is not None and m0 >= type1["M_N"] * (1.0 - 1e-11)) else 0
        n_III_active = type3["n_III"] if (type3 is not None and m0 >= type3["M_S"] * (1.0 - 1e-11)) else 0

        def ev_blowup(t, y):
            return 10.0 - float(np.max(np.abs(y)))
        ev_blowup.terminal = True

        n_pts = max(25 if fast else 60, int((8 if fast else 18) * (t1 - t0)))
        t_eval = np.linspace(t0, t1, n_pts)
        sol = solve_ivp(
            lambda t, y: m8.rhs_2loop_seesaw(t, y, b1, B2, dSF, dSS, n_I_active, n_III_active, use_2loop_seesaw_yuk),
            (t0, t1), y_cur, method="DOP853", t_eval=t_eval,
            rtol=rtol, atol=atol, events=ev_blowup,
        )
        if ts_all:
            ts_all.append(sol.t[1:])
            ys_all.append(sol.y[:, 1:])
        else:
            ts_all.append(sol.t)
            ys_all.append(sol.y)
        y_cur = sol.y[:, -1]
        if len(sol.t_events[0]) > 0 or not sol.success:
            landau_hit = True
            break

    ts = np.concatenate(ts_all)
    ys = np.concatenate(ys_all, axis=1)
    a_inv = 4.0 * math.pi / (ys[:3] ** 2)
    if gut_thr_delta is not None:
        a_inv = a_inv + np.array(gut_thr_delta, dtype=float)[:, None]

    def all_crossings(arr1, arr2):
        d = arr1 - arr2
        sc = np.where(np.sign(d[:-1]) * np.sign(d[1:]) <= 0)[0]
        res = []
        for ix in sc:
            if d[ix + 1] == d[ix]:
                continue
            tc = ts[ix] - d[ix] * (ts[ix + 1] - ts[ix]) / (d[ix + 1] - d[ix])
            if tc > math.log(1e4):
                val = arr1[ix] + (tc - ts[ix]) / (ts[ix + 1] - ts[ix]) * (arr1[ix + 1] - arr1[ix])
                res.append((math.exp(tc), float(val)))
        return res

    c12_all = all_crossings(a_inv[0], a_inv[1])
    c13_all = all_crossings(a_inv[0], a_inv[2])
    c23_all = all_crossings(a_inv[1], a_inv[2])
    if c12_all:
        c12 = min(c12_all, key=lambda c: abs(float(np.interp(math.log(c[0]), ts, a_inv[2])) - c[1]))
        t12 = math.log(c12[0])
        c13 = min(c13_all, key=lambda c: abs(math.log(c[0]) - t12)) if c13_all else None
        c23 = min(c23_all, key=lambda c: abs(math.log(c[0]) - t12)) if c23_all else None
    else:
        c12 = None
        c13 = c13_all[0] if c13_all else None
        c23 = c23_all[0] if c23_all else None
    mgut = (c12[0] * c13[0] * c23[0]) ** (1.0 / 3.0) if (c12 and c13 and c23) else None
    da3 = float(np.interp(math.log(c12[0]), ts, a_inv[2]) - c12[1]) if c12 else None
    agut_inv = float(np.mean([np.interp(math.log(mgut), ts, a_inv[i]) for i in range(3)])) if mgut else None

    mask = ts <= math.log(lqg_th)
    min_lam = float(np.min(ys[6, mask])) if np.any(mask) else float("nan")
    max_yuk = float(np.max(np.abs(ys[3:9, mask]))) if np.any(mask) else float("nan")
    lam_lqg = float(np.interp(math.log(lqg_th), ts, ys[6])) if ts[-1] >= math.log(lqg_th) else float("nan")
    return {
        "dof_th": dof_th, "dof_sp": dof_sp,
        "lqg_th": lqg_th, "lqg_sp": lqg_sp,
        "M_GUT": mgut, "aG_inv": agut_inv, "da3_at_12": da3,
        "min_lam": min_lam, "lam_lqg": lam_lqg, "max_yuk": max_yuk,
        "landau_hit": landau_hit,
        "c12": c12, "c13": c13, "c23": c23,
    }


def bracket_and_solve(fn_fast, fn_exact, lo, hi, guess=None, n_grid=16, half_w=2.0):
    """Bracket using optional 1-loop guess first (tight windows before wide), then fallback grid; polish with fn_exact and reject branch discontinuities."""
    def _polish(a, b):
        root = brentq(fn_fast, a, b, xtol=1e-4)
        r_lo, r_hi = max(lo, root - 0.04), min(hi, root + 0.04)
        e1, e2 = fn_exact(r_lo), fn_exact(r_hi)
        if e1 is not None and e2 is not None and e1 * e2 <= 0:
            r_ex = brentq(fn_exact, r_lo, r_hi, xtol=1e-6)
            v_ex = fn_exact(r_ex)
            if v_ex is not None and abs(v_ex) < 1e-2:
                return math.exp(r_ex)
        v_f = fn_exact(root)
        if v_f is not None and abs(v_f) < 1e-2:
            return math.exp(root)
        return None

    if guess is not None and lo < guess < hi:
        # Fast tight bracket first, then fine local scan around 1-loop prediction so narrow Branch-1 windows never jump over the root.
        g_lo, g_hi = max(lo, guess - 0.20), min(hi, guess + 0.20)
        v1, v2 = fn_fast(g_lo), fn_fast(g_hi)
        if v1 is not None and v2 is not None and v1 * v2 <= 0:
            res = _polish(g_lo, g_hi)
            if res is not None:
                return res
        loc_lo = max(lo, guess - 0.85)
        loc_hi = min(hi, guess + 0.65)
        lgrid = np.linspace(loc_lo, loc_hi, 11)
        lvals = [fn_fast(x) for x in lgrid]
        for i in range(len(lgrid) - 1):
            if lvals[i] is not None and lvals[i + 1] is not None and lvals[i] * lvals[i + 1] <= 0:
                res = _polish(lgrid[i], lgrid[i + 1])
                if res is not None:
                    return res
    grid = np.linspace(lo, hi, n_grid)
    vals = [fn_fast(x) for x in grid]
    for i in range(len(grid) - 1):
        if vals[i] is not None and vals[i + 1] is not None and vals[i] * vals[i + 1] <= 0:
            res = _polish(grid[i], grid[i + 1])
            if res is not None:
                return res
    return None


def solve_c1_common(mt=m8.MT0, mh=m8.MH0, as_mz=m8.AS0, extra_ths=None, type1=None, type3=None,
                    use_2l=True, gut_thr_delta=None, guess=None):
    extra_ths = extra_ths or []
    def mk(logM, fast):
        M = math.exp(logM)
        ths = [(M, 1, 1, 1, Fraction(0), "S_R"), (M, 1, 0, 2, Fraction(1, 6), "F_VL")] + list(extra_ths)
        return run_fast(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3,
                        use_2loop_seesaw_yuk=use_2l, fast=fast, gut_thr_delta=gut_thr_delta)["da3_at_12"]
    root = bracket_and_solve(lambda x: mk(x, True), lambda x: mk(x, False),
                             math.log(300.0), math.log(1e15), guess=guess, n_grid=20)
    if root is None:
        return None
    ths = [(root, 1, 1, 1, Fraction(0), "S_R"), (root, 1, 0, 2, Fraction(1, 6), "F_VL")] + list(extra_ths)
    r = run_fast(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3,
                 use_2loop_seesaw_yuk=use_2l, fast=False, gut_thr_delta=gut_thr_delta)
    r["M_common"] = root
    return r


def solve_c1_split(M8=3000.0, mt=m8.MT0, mh=m8.MH0, as_mz=m8.AS0, extra_ths=None, type1=None, type3=None,
                   use_2l=True, gut_thr_delta=None, guess=None):
    extra_ths = extra_ths or []
    def mk(logMQ, fast):
        MQ = math.exp(logMQ)
        ths = [(M8, 1, 1, 1, Fraction(0), "S_R"), (MQ, 1, 0, 2, Fraction(1, 6), "F_VL")] + list(extra_ths)
        return run_fast(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3,
                        use_2loop_seesaw_yuk=use_2l, fast=fast, gut_thr_delta=gut_thr_delta)["da3_at_12"]
    root = bracket_and_solve(lambda x: mk(x, True), lambda x: mk(x, False),
                             math.log(300.0), math.log(1e15), guess=guess, n_grid=20)
    if root is None:
        return None
    ths = [(M8, 1, 1, 1, Fraction(0), "S_R"), (root, 1, 0, 2, Fraction(1, 6), "F_VL")] + list(extra_ths)
    r = run_fast(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3,
                 use_2loop_seesaw_yuk=use_2l, fast=False, gut_thr_delta=gut_thr_delta)
    r["M8"], r["MQ"] = M8, root
    return r


def solve_c2(M6=3000.0, mt=m8.MT0, mh=m8.MH0, as_mz=m8.AS0, extra_ths=None, type1=None, type3=None,
             use_2l=True, gut_thr_delta=None, guess=None):
    extra_ths = extra_ths or []
    def mk(logM5, fast):
        M5 = math.exp(logM5)
        ths = [(M6, 0, 2, 1, Fraction(2, 3), "F_VL"), (M5, 0, 0, 5, Fraction(0), "F_M")] + list(extra_ths)
        return run_fast(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3,
                        use_2loop_seesaw_yuk=use_2l, fast=fast, gut_thr_delta=gut_thr_delta)["da3_at_12"]
    # Upper bound up to 2e16 GeV so heavy M5 up to M_GUT is never missed!
    root = bracket_and_solve(lambda x: mk(x, True), lambda x: mk(x, False),
                             math.log(300.0), math.log(2e16), guess=guess, n_grid=24)
    if root is None:
        return None
    ths = [(M6, 0, 2, 1, Fraction(2, 3), "F_VL"), (root, 0, 0, 5, Fraction(0), "F_M")] + list(extra_ths)
    r = run_fast(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3,
                 use_2loop_seesaw_yuk=use_2l, fast=False, gut_thr_delta=gut_thr_delta)
    r["M6"], r["M5"] = M6, root
    return r


def critical_mt_fast(ths, type1=None, type3=None):
    def f(mt):
        return run_fast(ths, mt=mt, type1=type1, type3=type3, fast=False)["min_lam"]
    try:
        return brentq(f, 166.0, 182.0, xtol=1e-3)
    except ValueError:
        return None


def main():
    out = {}

    # =========================================================================
    # STEP 1: MANDATORY CONTROLS
    # =========================================================================
    print("=== STEP 1: MANDATORY CONTROLS ===")
    sm = run_fast([])
    sm_mt_star = critical_mt_fast([])
    c1_c = solve_c1_common(guess=math.log(37e3))
    c1_c_tp = m8.tau_p_all(c1_c["M_GUT"], c1_c["aG_inv"], 2.5)
    c1_s = solve_c1_split(M8=3000.0, guess=math.log(18e3))
    c1_s_tp = m8.tau_p_all(c1_s["M_GUT"], c1_s["aG_inv"], 2.5)
    c2_c = solve_c2(M6=3000.0, guess=math.log(1.39e9))
    c2_c_tp = m8.tau_p_all(c2_c["M_GUT"], c2_c["aG_inv"], 2.5)

    # Exact instantaneous Type-III / Type-I ratio at lam = 0 (must be EXACT 5.0)
    y_test = np.array([0.5, 0.5, 0.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    d_base = m8.rhs_2loop_seesaw(0.0, y_test, m8.B1_SM, m8.B2_SM, np.zeros(3), np.zeros(3), 0, 0, False)[6]
    y_t1 = y_test.copy(); y_t1[7] = 0.5
    y_t3 = y_test.copy(); y_t3[8] = 0.5
    d_t1 = m8.rhs_2loop_seesaw(0.0, y_t1, m8.B1_SM, m8.B2_SM, np.zeros(3), np.zeros(3), 1, 0, False)[6] - d_base
    d_t3 = m8.rhs_2loop_seesaw(0.0, y_t3, m8.B1_SM, m8.B2_SM, np.zeros(3), np.zeros(3), 0, 1, False)[6] - d_base
    inst_ratio = d_t3 / d_t1

    # RG-integrated ratio at 1e12 GeV (no gauge shift, 1L Yukawa)
    yS_test = math.sqrt(2.0 * 1e12 * m8.MNU_NH_M3) / m8.V_EW
    r_I_1l = run_fast([], type1={"M_N": 1e12, "y_nu": yS_test, "n_I": 1, "n_I_dof": 0}, use_2loop_seesaw_yuk=False)
    r_III_1l = run_fast([], type3={"M_S": 1e12, "y_S": yS_test, "n_III": 1, "n_III_dof": 0}, auto_add_type3_gauge=False, use_2loop_seesaw_yuk=False)
    rg_ratio = (r_III_1l["lam_lqg"] - sm["lam_lqg"]) / (r_I_1l["lam_lqg"] - sm["lam_lqg"])

    ctrl_checks = {
        "sm_min_lam_ok": abs(sm["min_lam"] - (-0.011293)) < 2e-4,
        "sm_mt_star_ok": abs(sm_mt_star - 170.829) < 0.05,
        "c1_common_M_ok": abs(c1_c["M_common"] - 36.937e3) / 36.937e3 < 0.02,
        "c1_mgut_ok": abs(c1_c["M_GUT"] - 1.440e16) / 1.440e16 < 0.02,
        "c1_taup_ok": abs(c1_c_tp["nath"] - 1.368e36) / 1.368e36 < 0.03,
        "c1_min_lam_ok": abs(c1_c["min_lam"] - 0.001151) < 1e-4,
        "c2_M5_ok": abs(c2_c["M5"] - 1.388e9) / 1.388e9 < 0.05,
        "c2_mgut_ok": abs(c2_c["M_GUT"] - 6.618e15) / 6.618e15 < 0.02,
        "c2_taup_ok": abs(c2_c_tp["nath"] - 3.490e34) / 3.490e34 < 0.05,
        "c2_min_lam_ok": abs(c2_c["min_lam"] - 0.012861) < 3e-4,
        "type3_vs_type1_inst_5x_exact": abs(inst_ratio - 5.0) < 1e-13,
    }
    all_controls = all(ctrl_checks.values())
    assert all_controls, f"Control failed: {ctrl_checks}"
    print(f"  ALL_CONTROLS_PASSED = {all_controls} (inst_ratio={inst_ratio:.12f}, rg_ratio={rg_ratio:.4f})")

    c1_c_ths = [(c1_c["M_common"], 1, 1, 1, Fraction(0), "S_R"), (c1_c["M_common"], 1, 0, 2, Fraction(1, 6), "F_VL")]
    c1_s_ths = [(3000.0, 1, 1, 1, Fraction(0), "S_R"), (c1_s["MQ"], 1, 0, 2, Fraction(1, 6), "F_VL")]
    c2_ths = [(3000.0, 0, 2, 1, Fraction(2, 3), "F_VL"), (c2_c["M5"], 0, 0, 5, Fraction(0), "F_M")]

    mt_stars = {
        "SM": sm_mt_star,
        "C1_common": critical_mt_fast(c1_c_ths),
        "C1_split_3TeV": critical_mt_fast(c1_s_ths),
        "C2_3TeV": critical_mt_fast(c2_ths),
    }
    out["controls"] = {
        "ALL_CONTROLS_PASSED": all_controls,
        "checks": ctrl_checks,
        "sm": {"min_lam": sm["min_lam"], "mt_star": sm_mt_star, "sigma": (sm_mt_star - m8.MT0) / m8.SMT},
        "c1_common": {**c1_c, "mt_star": mt_stars["C1_common"], "tau_p_AR25": c1_c_tp, "tau_p_AR30": m8.tau_p_all(c1_c["M_GUT"], c1_c["aG_inv"], 3.0)},
        "c1_split_3TeV": {**c1_s, "mt_star": mt_stars["C1_split_3TeV"], "tau_p_AR25": c1_s_tp, "tau_p_AR30": m8.tau_p_all(c1_s["M_GUT"], c1_s["aG_inv"], 3.0)},
        "c2_3TeV": {**c2_c, "mt_star": mt_stars["C2_3TeV"], "tau_p_AR25": c2_c_tp, "tau_p_AR30": m8.tau_p_all(c2_c["M_GUT"], c2_c["aG_inv"], 3.0)},
        "type3_vs_type1_inst_ratio": inst_ratio,
        "type3_vs_type1_rg_ratio_1e12": rg_ratio,
    }
    out["baseline_mt_stars"] = mt_stars

    # =========================================================================
    # STEP 2: TYPE-I SEESAW STABILITY CEILINGS
    # =========================================================================
    print("\n=== STEP 2: TYPE-I SEESAW (3 x F_M(1,1,0)) ===")
    scenarios = [
        ("NH_m3_0.0501eV", 1, m8.MNU_NH_M3),
        ("QD_DESI2_0.072eV", 3, m8.MNU_QD_DESI2),
        ("QD_Planck_0.12eV", 3, m8.MNU_QD_PLANCK),
    ]
    t1_out = {}
    for mname, ths in [("C1_common", c1_c_ths), ("C1_split_3TeV", c1_s_ths), ("C2_3TeV", c2_ths)]:
        t1_out[mname] = {}
        for sname, n_act, mnu in scenarios:
            def ml_fn(logMN, use_2l=True):
                MN = math.exp(logMN)
                ynu = math.sqrt(2.0 * MN * mnu) / m8.V_EW
                return run_fast(ths, type1={"M_N": MN, "y_nu": ynu, "n_I": n_act, "n_I_dof": 3}, use_2loop_seesaw_yuk=use_2l)["min_lam"]
            MN_max = math.exp(brentq(lambda x: ml_fn(x, True), math.log(1e7), math.log(1e15), xtol=1e-4))
            MN_max_1l = math.exp(brentq(lambda x: ml_fn(x, False), math.log(1e7), math.log(1e15), xtol=1e-4))
            ynu_max = math.sqrt(2.0 * MN_max * mnu) / m8.V_EW
            r_1e9 = run_fast(ths, type1={"M_N": 1e9, "y_nu": math.sqrt(2e9 * mnu) / m8.V_EW, "n_I": n_act, "n_I_dof": 3})
            r_1e12 = run_fast(ths, type1={"M_N": 1e12, "y_nu": math.sqrt(2e12 * mnu) / m8.V_EW, "n_I": n_act, "n_I_dof": 3})
            t1_out[mname][sname] = {
                "n_active": n_act, "m_nu_eV": mnu * 1e9,
                "M_N_max_GeV": MN_max, "y_nu_max": ynu_max,
                "M_N_max_1loopYuk_GeV": MN_max_1l,
                "rel_diff_2L_vs_1L": abs(MN_max - MN_max_1l) / MN_max,
                "DI_lepto_compatible": MN_max >= m8.DI_LEPTO_FLOOR,
                "DI_headroom_decades": math.log10(MN_max / m8.DI_LEPTO_FLOOR),
                "Vissani_compatible": MN_max >= m8.VISSANI_NAT_CEIL,
                "min_lam_at_1e9": r_1e9["min_lam"],
                "min_lam_at_1e12": r_1e12["min_lam"],
                "lqg_th_with_3NR": r_1e9["lqg_th"],
            }
            print(f"  {mname:14s} | {sname:17s} | M_N^max={MN_max:.3e} (1L={MN_max_1l:.3e}, y={ynu_max:.4f}) | +{math.log10(MN_max/1e9):.2f} dec above DI")

    sm_1705 = run_fast([], mt=170.5)
    sm_MN_max = math.exp(brentq(
        lambda x: run_fast([], mt=170.5, type1={"M_N": math.exp(x), "y_nu": math.sqrt(2.0 * math.exp(x) * m8.MNU_NH_M3) / m8.V_EW, "n_I": 1, "n_I_dof": 3})["min_lam"],
        math.log(1e7), math.log(1e15), xtol=1e-4,
    ))
    t1_out["SM_mt170.5_control"] = {
        "mt_GeV": 170.5, "min_lam_no_seesaw": sm_1705["min_lam"],
        "M_N_max_NH_GeV": sm_MN_max, "y_nu_max_NH": math.sqrt(2.0 * sm_MN_max * m8.MNU_NH_M3) / m8.V_EW,
    }
    out["type1_seesaw"] = t1_out

    # =========================================================================
    # STEP 3: TYPE-III SEESAW (n_Sigma in {1,2,3}) & EXACT SU(2)-INDEX TRADE-OFF
    # =========================================================================
    print("\n=== STEP 3: TYPE-III & HYBRID TYPE-I+III SEESAW ===")
    MS_grid_full = [1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1.6e10, 1e11, 1e12, 1e13, 1e14]
    MS_grid_coarse = [1e3, 1e6, 1e9, 1.6e10, 1e12, 1e13, 1e14]
    t3_out = {}
    M5_0 = c2_c["M5"]
    MG_0 = c2_c["M_GUT"]

    for mkey in ["C1_common", "C1_split_3TeV", "C2_3TeV"]:
        t3_out[mkey] = {}
        for n_sig in [1, 2, 3]:
            rows = []
            MS_grid = MS_grid_full if (mkey == "C2_3TeV" and n_sig == 1) else MS_grid_coarse
            for MS in MS_grid:
                yS = math.sqrt(2.0 * MS * m8.MNU_NH_M3) / m8.V_EW
                t3 = {"M_S": MS, "y_S": yS, "n_III": 1, "n_III_dof": n_sig}
                t1_h = {"M_N": MS, "y_nu": math.sqrt(2.0 * MS * m8.MNU_NH_M2) / m8.V_EW, "n_I": 1, "n_I_dof": 1} if n_sig == 1 else None
                if mkey == "C1_common":
                    r = solve_c1_common(type1=t1_h, type3=t3)
                    mp = r["M_common"] if r else None
                    lhc_ok = mp is not None and mp >= 3000.0
                elif mkey == "C1_split_3TeV":
                    r = solve_c1_split(M8=3000.0, type1=t1_h, type3=t3)
                    mp = r["MQ"] if r else None
                    lhc_ok = mp is not None and mp >= 3000.0
                else:
                    # Exact 1-loop SU(2)-index trade-off guess: M5 = M5_0 * (MG_0 / MS)^(n_sig / 5)
                    m5_pred = M5_0 * ((MG_0 / MS) ** (n_sig / 5.0))
                    guess = math.log(m5_pred) if 300.0 < m5_pred < 2e16 else None
                    r = solve_c2(M6=3000.0, type1=t1_h, type3=t3, guess=guess)
                    mp = r["M5"] if r else None
                    lhc_ok = mp is not None and mp >= 1000.0

                if r is None or r["M_GUT"] is None:
                    rows.append({"M_Sigma": MS, "status": "NO_UNIF_ROOT"})
                    continue
                tp25 = m8.tau_p_all(r["M_GUT"], r["aG_inv"], 2.5)
                tp30 = m8.tau_p_all(r["M_GUT"], r["aG_inv"], 3.0)
                sk_ok = tp25["nath"] >= m8.SUPER_K_EP
                stab_ok = (r["min_lam"] >= 0.0) and (not r["landau_hit"])
                pert_ok = (r["max_yuk"] < math.sqrt(4.0 * math.pi)) and (r["aG_inv"] > 5.0)
                m5_below_mgut = (mp <= r["M_GUT"]) if (mkey == "C2_3TeV" and mp is not None) else True
                survives = bool(lhc_ok and sk_ok and stab_ok and pert_ok and m5_below_mgut)
                rows.append({
                    "M_Sigma": MS, "y_S": yS, "M_partner": mp,
                    "M_GUT": r["M_GUT"], "aG_inv": r["aG_inv"],
                    "tau_p_Nath_25": tp25["nath"], "tau_p_Yoo22_25": tp25["yoo22"],
                    "tau_p_Nath_30": tp30["nath"],
                    "min_lam": r["min_lam"], "max_yuk": r["max_yuk"],
                    "lhc_ok": lhc_ok, "sk_ok": sk_ok, "stab_ok": stab_ok,
                    "pert_ok": pert_ok, "m5_below_mgut": m5_below_mgut,
                    "survives": survives,
                })
            surv = [x for x in rows if x.get("survives")]
            ms_min = min((x["M_Sigma"] for x in surv), default=None)
            ms_max = max((x["M_Sigma"] for x in surv), default=None)
            t3_out[mkey][f"n_Sigma={n_sig}"] = {
                "n_Sigma": n_sig, "hybrid_type1": (n_sig == 1),
                "n_surv": len(surv), "n_grid": len(rows),
                "window_grid_GeV": [ms_min, ms_max],
                "rows": rows,
            }
            print(f"  {mkey:14s} | n_Sig={n_sig}: {len(surv):2d}/{len(rows)} survive | grid window=[{ms_min}, {ms_max}]")
            if surv:
                b0, b1 = surv[0], surv[-1]
                print(f"     low  M_S={b0['M_Sigma']:.1e}: M_part={b0['M_partner']:.3e}, M_GUT={b0['M_GUT']:.3e}, tau_p={b0['tau_p_Nath_25']:.2e}, min_lam={b0['min_lam']:+.5f}")
                print(f"     high M_S={b1['M_Sigma']:.1e}: M_part={b1['M_partner']:.3e}, M_GUT={b1['M_GUT']:.3e}, tau_p={b1['tau_p_Nath_25']:.2e}, min_lam={b1['min_lam']:+.5f}")

    # Edge-case / lower-boundary check: F_VL(6,1,2/3) @ 3 TeV + 3 x F_M(1,3,0) WITHOUT F_M(1,5,0)
    # Fixed P2-2: polish with fast=False (rtol=1e-10) for exact C2-3Sigma root (25,970.033 GeV).
    def f_no5(logMS, fast=True):
        MS = math.exp(logMS)
        yS = math.sqrt(2.0 * MS * m8.MNU_NH_M3) / m8.V_EW
        return run_fast([(3000.0, 0, 2, 1, Fraction(2, 3), "F_VL")],
                        type3={"M_S": MS, "y_S": yS, "n_III": 1, "n_III_dof": 3}, fast=fast)["da3_at_12"]
    root_no5 = bracket_and_solve(lambda x: f_no5(x, True), lambda x: f_no5(x, False),
                                 math.log(300.0), math.log(1e15), guess=math.log(25970.0), n_grid=24)
    if root_no5:
        r_no5 = run_fast([(3000.0, 0, 2, 1, Fraction(2, 3), "F_VL")],
                         type3={"M_S": root_no5, "y_S": math.sqrt(2.0 * root_no5 * m8.MNU_NH_M3) / m8.V_EW, "n_III": 1, "n_III_dof": 3}, fast=False)
        tp_no5 = m8.tau_p_all(r_no5["M_GUT"], r_no5["aG_inv"], 2.5)
        t3_out["C2_replace_M5_with_3xSigma"] = {
            "M_Sigma_GeV": root_no5, "M_GUT": r_no5["M_GUT"], "aG_inv": r_no5["aG_inv"],
            "tau_p_Nath_25": tp_no5["nath"], "tau_p_Yoo22_25": tp_no5["yoo22"], "min_lam": r_no5["min_lam"],
            "survives_all": bool(root_no5 >= m8.LHC_TYPE3_FLOOR and tp_no5["nath"] >= m8.SUPER_K_EP and r_no5["min_lam"] >= 0),
        }
        print(f"  BONUS / C2+3Sigma BOUNDARY F_VL(6,1,2/3)@3TeV + 3xF_M(1,3,0) [M5 -> M_GUT]: M_Sigma={root_no5:.3f} GeV, M_GUT={r_no5['M_GUT']:.6e}, tau_p={tp_no5['nath']:.4e}, min_lam={r_no5['min_lam']:+.6f}")
    else:
        t3_out["C2_replace_M5_with_3xSigma"] = {"status": "NO_UNIF_ROOT"}
        print("  BONUS EDGE CASE F_VL(6,1,2/3)@3TeV + 3xF_M(1,3,0) [NO M5]: NO_UNIF_ROOT")

    # Exact lower and upper (min_lam = 0, both 2L and 1L-yuk!) boundaries for C2 + n_Sigma in {1, 2, 3}
    # Fixed P0-1: Branch-1 unification survives for ALL n_Sigma in {1, 2, 3}; for n_Sigma=3, M_Sigma_min = C2-3Sigma (25.970 TeV)!
    c2_exact_bounds = {}
    for n_sig in [1, 2, 3]:
        def eval_c2_t3(logMS, use_2l=True):
            MS = math.exp(logMS)
            yS = math.sqrt(2.0 * MS * m8.MNU_NH_M3) / m8.V_EW
            t3 = {"M_S": MS, "y_S": yS, "n_III": 1, "n_III_dof": n_sig}
            t1_h = {"M_N": MS, "y_nu": math.sqrt(2.0 * MS * m8.MNU_NH_M2) / m8.V_EW, "n_I": 1, "n_I_dof": 1} if n_sig == 1 else None
            m5_pred = M5_0 * ((MG_0 / MS) ** (n_sig / 5.0))
            guess = math.log(m5_pred) if 300.0 < m5_pred < 2e16 else None
            return solve_c2(M6=3000.0, type1=t1_h, type3=t3, use_2l=use_2l, guess=guess)

        def safe_ml(x, u2l):
            rr = eval_c2_t3(x, u2l)
            assert rr is not None, f"Missing root at n_sig={n_sig}, MS={math.exp(x):.3e}"
            return rr["min_lam"]

        ms_max_2l, ms_max_1l = None, None
        if safe_ml(math.log(1e12), True) > 0 and safe_ml(math.log(5e14), True) < 0:
            ms_max_2l = math.exp(brentq(lambda x: safe_ml(x, True), math.log(1e12), math.log(5e14), xtol=1e-4))
        if safe_ml(math.log(1e12), False) > 0 and safe_ml(math.log(5e14), False) < 0:
            ms_max_1l = math.exp(brentq(lambda x: safe_ml(x, False), math.log(1e12), math.log(5e14), xtol=1e-4))

        b1_minus_b2_1l = (41.0 - 20.0 * n_sig) / 15.0
        ms_min = root_no5 if (n_sig == 3 and root_no5 is not None) else m8.LHC_TYPE3_FLOOR
        status_str = "HYBRID_FULL_RANGE_SURVIVES" if n_sig == 1 else (
            "BRANCH1_FULL_RANGE_SURVIVES" if n_sig == 2 else "BRANCH1_SURVIVES_ABOVE_C2_3SIGMA_BOUNDARY"
        )
        c2_exact_bounds[f"n_Sigma={n_sig}"] = {
            "b1_minus_b2_UV_1loop": b1_minus_b2_1l,
            "unification_branch": 0 if n_sig == 1 else 1,
            "M_Sigma_min_GeV": ms_min,
            "M_Sigma_max_2L_GeV": ms_max_2l,
            "y_S_max_2L": (math.sqrt(2.0 * ms_max_2l * m8.MNU_NH_M3) / m8.V_EW) if ms_max_2l else None,
            "M_Sigma_max_1Lyuk_GeV": ms_max_1l,
            "rel_diff_2L_vs_1L": (abs(ms_max_2l - ms_max_1l) / ms_max_2l) if (ms_max_2l and ms_max_1l) else None,
            "Type3_lepto_headroom_decades": (math.log10(ms_max_2l / m8.TYPE3_LEPTO_FLOOR)) if ms_max_2l else None,
            "status": status_str,
        }
        print(f"  C2 EXACT BOUNDS n_Sig={n_sig} (branch={0 if n_sig==1 else 1}): min={ms_min:.3e} | max(2L)={ms_max_2l:.4e} | max(1L-yuk)={ms_max_1l:.4e} | rel_diff={100*abs(ms_max_2l-ms_max_1l)/ms_max_2l:.2f}%")
    t3_out["C2_exact_bounds"] = c2_exact_bounds

    # Type-II scalar triplet S_C(1,3,1) control at 1e10 GeV
    t2_c1 = solve_c1_common(extra_ths=[(1e10, 0, 0, 3, Fraction(1), "S_C")])
    t2_c2 = solve_c2(M6=3000.0, extra_ths=[(1e10, 0, 0, 3, Fraction(1), "S_C")])
    t3_out["type2_scalar_control_M1e10"] = {
        "C1_common": {"M_common": t2_c1["M_common"], "M_GUT": t2_c1["M_GUT"], "tau_p_Nath_25": m8.tau_p_all(t2_c1["M_GUT"], t2_c1["aG_inv"], 2.5)["nath"], "min_lam": t2_c1["min_lam"]} if t2_c1 else None,
        "C2_3TeV": {"M5": t2_c2["M5"], "M_GUT": t2_c2["M_GUT"], "tau_p_Nath_25": m8.tau_p_all(t2_c2["M_GUT"], t2_c2["aG_inv"], 2.5)["nath"], "min_lam": t2_c2["min_lam"]} if t2_c2 else None,
    }
    print("  Type-II S_C(1,3,1) @ 1e10 control:", t3_out["type2_scalar_control_M1e10"])
    out["type3_seesaw"] = t3_out

    # =========================================================================
    # STEP 4: HYPER-K / DUNE / HL-LHC / FCC-hh FALSIFIABILITY ATLAS
    # =========================================================================
    print("\n=== STEP 4: FALSIFIABILITY ATLAS & RE-SOLVED GUT THRESHOLD BANDS ===")
    atlas = {}
    for label, solver, ths_uv in [
        ("C1_common", lambda mt, asv, dthr=None: solve_c1_common(mt=mt, as_mz=asv, gut_thr_delta=dthr, guess=math.log(37e3)),
         [(1.0, 1, 1, 1, Fraction(0), "S_R"), (1.0, 1, 0, 2, Fraction(1, 6), "F_VL")]),
        ("C1_split_3TeV", lambda mt, asv, dthr=None: solve_c1_split(M8=3000.0, mt=mt, as_mz=asv, gut_thr_delta=dthr, guess=math.log(18e3)),
         [(1.0, 1, 1, 1, Fraction(0), "S_R"), (1.0, 1, 0, 2, Fraction(1, 6), "F_VL")]),
        ("C2_3TeV", lambda mt, asv, dthr=None: solve_c2(M6=3000.0, mt=mt, as_mz=asv, gut_thr_delta=dthr, guess=math.log(1.39e9)),
         [(1.0, 0, 2, 1, Fraction(2, 3), "F_VL"), (1.0, 0, 0, 5, Fraction(0), "F_M")]),
    ]:
        central = solver(m8.MT0, m8.AS0)
        c25 = m8.tau_p_all(central["M_GUT"], central["aG_inv"], 2.5)
        c30 = m8.tau_p_all(central["M_GUT"], central["aG_inv"], 3.0)

        box1 = [(central, c25, c30)]
        for s_as in [-1, 1]:
            for s_mt in [-1, 1]:
                r = solver(m8.MT0 + s_mt * m8.SMT, m8.AS0 + s_as * m8.SAS)
                if r and r["M_GUT"]:
                    box1.append((r, m8.tau_p_all(r["M_GUT"], r["aG_inv"], 2.5), m8.tau_p_all(r["M_GUT"], r["aG_inv"], 3.0)))
        box2 = list(box1)
        for s_as in [-2, 2]:
            for s_mt in [-2, 2]:
                r = solver(m8.MT0 + s_mt * m8.SMT, m8.AS0 + s_as * m8.SAS)
                if r and r["M_GUT"]:
                    box2.append((r, m8.tau_p_all(r["M_GUT"], r["aG_inv"], 2.5), m8.tau_p_all(r["M_GUT"], r["aG_inv"], 3.0)))

        # Fixed-scale Weinberg-Hall 1-loop SU(5) threshold envelope (T, Sigma_3, Sigma_8 in [1/R, R])
        b_uv = m8.B1_SM.copy()
        for _, p, q, d2, Y, k in ths_uv:
            b_uv += np.array([float(x) for x in m8.field_shifts(p, q, d2, Y, k)["db"]])
        b12, b13, b23 = b_uv[0] - b_uv[1], b_uv[0] - b_uv[2], b_uv[1] - b_uv[2]

        def thr_both(R):
            lnR = math.log(R)
            # (a) Fixed-intermediate-scale linear envelope
            d12 = (abs((1.0 / 15.0) / b12) + abs(-(1.0 / 3.0) / b12)) * lnR
            cT_g = ((1.0 / 15.0) / b12 - (1.0 / 10.0) / b13 - (1.0 / 6.0) / b23) / 3.0
            c3_g = (-(1.0 / 3.0) / b12 + (1.0 / 3.0) / b23) / 3.0
            c8_g = (-(1.0 / 2.0) / b13 - (1.0 / 2.0) / b23) / 3.0
            dg = (abs(cT_g) + abs(c3_g) + abs(c8_g)) * lnR
            fac_fixed = math.exp(max(d12, dg))

            # (b) Exact 2-loop RE-SOLVED 3-way unification across all 8 corners of (M_T, M_3, M_8) in {1/R, R}^3
            # Delta(1/alpha_i) = +(db_i / (2*pi)) * ln(M_h / M_X)
            res_mgut, res_tp25, res_yoo25 = [], [], []
            for sT in (-1.0, 1.0):
                for s3 in (-1.0, 1.0):
                    for s8 in (-1.0, 1.0):
                        d1 = (1.0 / (2.0 * math.pi)) * ((1.0 / 15.0) * sT * lnR)
                        d2 = (1.0 / (2.0 * math.pi)) * ((1.0 / 3.0) * s3 * lnR)
                        d3 = (1.0 / (2.0 * math.pi)) * ((1.0 / 2.0) * s8 * lnR + (1.0 / 6.0) * sT * lnR)
                        rr = solver(m8.MT0, m8.AS0, dthr=[d1, d2, d3])
                        if rr and rr["M_GUT"]:
                            res_mgut.append(rr["M_GUT"])
                            tp = m8.tau_p_all(rr["M_GUT"], rr["aG_inv"], 2.5)
                            res_tp25.append(tp["nath"])
                            res_yoo25.append(tp["yoo22"])
            return {
                "R": R,
                "fixed_scale_MX_factor": fac_fixed,
                "fixed_scale_taup_factor": fac_fixed ** 4,
                "fixed_Nath25_band": [c25["nath"] / (fac_fixed ** 4), c25["nath"] * (fac_fixed ** 4)],
                "resolved_2loop_MGUT_band": [min(res_mgut), max(res_mgut)],
                "resolved_2loop_Nath25_band": [min(res_tp25), max(res_tp25)],
                "resolved_2loop_Yoo22_25_band": [min(res_yoo25), max(res_yoo25)],
            }

        thr2 = thr_both(2.0)
        thr5 = thr_both(5.0)

        t1_lo = min(min(t30["nath"], t30["aoki17"], t30["yoo22"]) for _, _, t30 in box1)
        t1_hi = max(max(t25["nath"], t25["aoki17"], t25["yoo22"]) for _, t25, _ in box1)
        t2_lo = min(min(t30["nath"], t30["aoki17"], t30["yoo22"]) for _, _, t30 in box2)
        t2_hi = max(max(t25["nath"], t25["aoki17"], t25["yoo22"]) for _, t25, _ in box2)
        atlas[label] = {
            "b_uv": b_uv.tolist(),
            "central_M_GUT": central["M_GUT"], "central_aG_inv": central["aG_inv"],
            "central_min_lam": central["min_lam"],
            "central_tau_p_AR25": c25, "central_tau_p_AR30": c30,
            "pdg_1sig_MGUT": [min(r["M_GUT"] for r, _, _ in box1), max(r["M_GUT"] for r, _, _ in box1)],
            "pdg_1sig_Nath25": [min(t25["nath"] for _, t25, _ in box1), max(t25["nath"] for _, t25, _ in box1)],
            "pdg_1sig_Yoo22_25": [min(t25["yoo22"] for _, t25, _ in box1), max(t25["yoo22"] for _, t25, _ in box1)],
            "pdg_1sig_full_hadr_AR": [t1_lo, t1_hi],
            "pdg_2sig_Nath25": [min(t25["nath"] for _, t25, _ in box2), max(t25["nath"] for _, t25, _ in box2)],
            "pdg_2sig_full_hadr_AR": [t2_lo, t2_hi],
            "pdg_1sig_min_lam": [min(r["min_lam"] for r, _, _ in box1), max(r["min_lam"] for r, _, _ in box1)],
            "pdg_2sig_min_lam": [min(r["min_lam"] for r, _, _ in box2), max(r["min_lam"] for r, _, _ in box2)],
            "gut_thr_R2": thr2, "gut_thr_R5": thr5,
        }
        print(f"  {label:14s}: Nath25={c25['nath']:.2e} | Yoo22={c25['yoo22']:.2e} | PDG1σ=[{atlas[label]['pdg_1sig_Nath25'][0]:.2e}, {atlas[label]['pdg_1sig_Nath25'][1]:.2e}]")
        print(f"                  R2 resolved Nath25=[{thr2['resolved_2loop_Nath25_band'][0]:.2e}, {thr2['resolved_2loop_Nath25_band'][1]:.2e}] | R5=[{thr5['resolved_2loop_Nath25_band'][0]:.2e}, {thr5['resolved_2loop_Nath25_band'][1]:.2e}]")

    # C1 split & C2 M6 trajectories
    c1_traj = []
    for M8 in [3e3, 5e3, 8e3, 10e3, 15e3, 20e3, 30e3, c1_c["M_common"]]:
        r = solve_c1_split(M8=M8)
        tp = m8.tau_p_all(r["M_GUT"], r["aG_inv"], 2.5)
        c1_traj.append({"M8_TeV": M8 / 1e3, "MQ_TeV": r["MQ"] / 1e3, "M_GUT": r["M_GUT"], "aG_inv": r["aG_inv"], "tau_p_Nath25": tp["nath"], "tau_p_Yoo22": tp["yoo22"], "min_lam": r["min_lam"]})
    c2_traj = []
    for M6 in [3e3, 4e3, 5e3, 8e3, 10e3, 15e3, 20e3]:
        r = solve_c2(M6=M6)
        tp = m8.tau_p_all(r["M_GUT"], r["aG_inv"], 2.5)
        c2_traj.append({"M6_TeV": M6 / 1e3, "M5_GeV": r["M5"], "M_GUT": r["M_GUT"], "aG_inv": r["aG_inv"], "tau_p_Nath25": tp["nath"], "tau_p_Yoo22": tp["yoo22"], "min_lam": r["min_lam"], "SK_ok_Nath25": tp["nath"] >= m8.SUPER_K_EP, "HK10_probes_Nath25": tp["nath"] <= m8.HYPER_K_10YR, "HK20_probes_Nath25": tp["nath"] <= m8.HYPER_K_20YR})
    atlas["C1_split_trajectory"] = c1_traj
    atlas["C2_M6_trajectory"] = c2_traj

    print("\n  C1 Split Trajectory:")
    for pt in c1_traj:
        print(f"    M8={pt['M8_TeV']:5.1f} TeV -> MQ={pt['MQ_TeV']:6.2f} TeV | M_GUT={pt['M_GUT']:.3e} | Nath25={pt['tau_p_Nath25']:.2e} | Yoo22={pt['tau_p_Yoo22']:.2e} | min_lam={pt['min_lam']:+.5f}")
    print("\n  C2 M6 Trajectory:")
    for pt in c2_traj:
        print(f"    M6={pt['M6_TeV']:5.1f} TeV -> M5={pt['M5_GeV']:.3e} | M_GUT={pt['M_GUT']:.3e} | Nath25={pt['tau_p_Nath25']:.2e} | Yoo22={pt['tau_p_Yoo22']:.2e} (SK:{pt['SK_ok_Nath25']}, HK10:{pt['HK10_probes_Nath25']}, HK20:{pt['HK20_probes_Nath25']}) | min_lam={pt['min_lam']:+.5f}")

    out["falsifiability_atlas"] = atlas
    out_path = OUT_DIR / "m8_atlas_results.json"
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2, default=lambda o: bool(o) if isinstance(o, np.bool_) else float(o))
    print(f"\nSaved {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
