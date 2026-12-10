"""
Phase 2 Milestone M8 — Goal G3 Closure:
  1. Exact 2-Loop SM + BSM + Type-I / Type-III / Hybrid / Type-II Seesaw RGE Engine
  2. Verified Controls (Pure SM PDG 2024, Champion C1 common 37.2 TeV, Champion C2 (3 TeV, 1.39e9 GeV),
     exact Machacek-Vaughn tensor recovery on top/bottom/tau, Type-III Pauli vs Half convention invariance)
  3. Type-I Seesaw (3 x F_M(1,1,0)) Stability Ceilings M_N^max vs Davidson-Ibarra Leptogenesis & Vissani Naturalness
  4. Type-III Seesaw (n_Sigma in {1,2,3} x F_M(1,3,0)) & Hybrid Type-I+III Exact 2-Loop Unification Roots & Windows
  5. Exact Hyper-K / DUNE / HL-LHC / FCC-hh Falsifiability Atlas with PDG ±1σ/±2σ, Lattice (Nath/Aoki17/Yoo22),
     A_R in [2.5, 3.0], and 1-loop GUT Threshold Uncertainty Bands

Outputs: m8_atlas_results.json in the same directory.
"""
import json
import math
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

OUT_DIR = Path(__file__).resolve().parent

# Physical constants (PDG 2024 / CODATA)
M_PL_RED = 2.4353232e18       # GeV (reduced Planck mass; matched to G2/Track B)
HBAR_GEV_YR = 6.582119569e-25 / 3.15576e7
V_EW = 246.21965              # GeV
K1 = 1.0 / (16.0 * math.pi**2)
K2 = K1 * K1

# PDG 2024 central values & 1-sigma uncertainties
MT0, SMT = 172.57, 0.29
MH0, SMH = 125.20, 0.11
AS0, SAS = 0.1180, 0.0009
MW0 = 80.3692

# Experimental benchmarks
SUPER_K_EP = 2.4e34           # yr, 90% CL (Takenaka et al. 2020)
HYPER_K_10YR = 7.8e34         # yr, 90% CL (arXiv:1805.04163)
HYPER_K_20YR = 1.3e35         # yr, 90% CL
DUNE_K_NU = 1.3e34            # yr, 90% CL (p -> K+ nubar, 40 kt-10yr)
FCC_HH_SEXTET_EXCL = 18.0e3   # GeV (~15-18 TeV pair-prod exclusion for sextet/octet/VLQ at 100 TeV 30 ab^-1)
FCC_HH_VLQ_EXCL = 15.0e3      # GeV
HL_LHC_COLORED_EXCL = 4.0e3   # GeV
LHC_TYPE3_FLOOR = 1.0e3       # GeV (CMS/ATLAS Run 2 bound on F_M(1,3,0))
DI_LEPTO_FLOOR = 1.0e9        # GeV (Davidson-Ibarra Type-I unflavored thermal leptogenesis)
TYPE3_LEPTO_FLOOR = 1.6e10    # GeV (Hambye-Lin-Notari-Papucci-Strumia Type-III thermal leptogenesis)
VISSANI_NAT_CEIL = 7.0e7      # GeV (Vissani finite naturalness delta m_H^2 <= m_H^2)

# Neutrino mass benchmarks (NuFIT 5.3 / DESI DR2)
MNU_NH_M3 = 0.0501e-9         # GeV (sqrt(Delta m^2_31) = 0.0501 eV)
MNU_NH_M2 = 0.00861e-9        # GeV (sqrt(Delta m^2_21) = 0.00861 eV)
MNU_QD_PLANCK = 0.040e-9      # GeV (sum m_nu = 0.12 eV degenerate)
MNU_QD_DESI2 = 0.024e-9       # GeV (sum m_nu = 0.072 eV DESI DR2 95% CL)


# ---------------------------------------------------------------------------
# 1. Exact Group-Theory & Machacek-Vaughn Representation Shifts
# ---------------------------------------------------------------------------
def su3_invariants(p, q):
    d = Fraction((p + 1) * (q + 1) * (p + q + 2), 2)
    c2 = Fraction(p * p + p * q + q * q + 3 * p + 3 * q, 3)
    s2 = d * c2 / 8
    return d, c2, s2


def su2_invariants(d2):
    d = Fraction(d2)
    c2 = Fraction(d2 * d2 - 1, 4)
    s2 = Fraction(d2 * (d2 * d2 - 1), 12)
    return d, c2, s2


def field_shifts(p, q, d2, Y, kind):
    d3, c3, s3_0 = su3_invariants(p, q)
    d2f, c2, s2_0 = su2_invariants(d2)
    dim = d3 * d2f
    S = [Fraction(3, 5) * dim * Y * Y, d3 * s2_0, d2f * s3_0]
    C = [Fraction(3, 5) * Y * Y, c2, c3]
    c2G = [Fraction(0), Fraction(2), Fraction(3)]

    if kind == "F_M":
        assert p == q and d2 % 2 == 1 and Y == 0
        fb, mult_B, is_ferm = Fraction(2, 3), Fraction(1), True
        dof_th, dof_sp = Fraction(7, 8) * 2 * dim, int(2 * dim)
        dSF, dSS = S, [Fraction(0)] * 3
    elif kind == "F_VL":
        fb, mult_B, is_ferm = Fraction(4, 3), Fraction(2), True
        dof_th, dof_sp = Fraction(7, 8) * 4 * dim, int(4 * dim)
        dSF, dSS = [2 * x for x in S], [Fraction(0)] * 3
    elif kind == "S_R":
        assert p == q and d2 % 2 == 1 and Y == 0
        fb, mult_B, is_ferm = Fraction(1, 6), Fraction(1, 2), False
        dof_th, dof_sp = dim, int(dim)
        dSF, dSS = [Fraction(0)] * 3, S
    elif kind == "S_C":
        fb, mult_B, is_ferm = Fraction(1, 3), Fraction(1), False
        dof_th, dof_sp = 2 * dim, int(2 * dim)
        dSF, dSS = [Fraction(0)] * 3, [2 * x for x in S]
    else:
        raise ValueError(kind)

    db = [fb * s for s in S]
    dB = [[Fraction(0)] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            if is_ferm:
                diag = Fraction(10, 3) * c2G[i] if i == j else Fraction(0)
                dB[i][j] = mult_B * (diag + 2 * C[j]) * S[i]
            else:
                diag = Fraction(2, 3) * c2G[i] if i == j else Fraction(0)
                dB[i][j] = mult_B * (diag + 4 * C[j]) * S[i]
    return {
        "db": db, "dB": dB, "dSF": dSF, "dSS": dSS,
        "dof_th": dof_th, "dof_sp": dof_sp, "S": S, "C": C,
    }


B1_SM = np.array([41.0 / 10.0, -19.0 / 6.0, -7.0])
B2_SM = np.array([
    [199.0 / 50.0, 27.0 / 10.0, 44.0 / 5.0],
    [9.0 / 10.0,   35.0 / 6.0,  12.0],
    [11.0 / 10.0,  9.0 / 2.0,   -26.0],
])
CYUK_SM = np.array([
    [17.0 / 10.0, 1.0 / 2.0, 3.0 / 2.0],
    [3.0 / 2.0,   3.0 / 2.0, 1.0 / 2.0],
    [2.0,         2.0,       0.0],
])
# Derived & verified in verify_mv_rges.py (2 * C_g):
CYUK_TYPE1 = np.array([3.0 / 10.0, 1.0 / 2.0, 0.0])       # per flavor y_nu^2
CYUK_TYPE3_P = np.array([9.0 / 10.0, 11.0 / 2.0, 0.0])    # per flavor y_Sigma^2 (Pauli conv: m_nu = v^2 y_S^2 / (2 M_S))


def init_mt(mt=MT0, mh=MH0, as_mz=AS0, mw=MW0):
    dmt = mt - 173.34
    dmh = mh - 125.15
    das = (as_mz - 0.1184) / 0.0007
    dmw = (mw - 80.384) / 0.014
    lam = 0.12604 + 0.00206 * dmh - 0.00004 * dmt
    yt = 0.93690 + 0.00556 * dmt - 0.00042 * das
    g2 = 0.64779 + 0.00004 * dmt + 0.00011 * dmw
    g1 = math.sqrt(5.0 / 3.0) * (0.35830 + 0.00011 * dmt - 0.00020 * dmw)
    g3 = 1.1666 + 0.00314 * das - 0.00046 * dmt
    yb = math.sqrt(2.0) * 2.75 / V_EW
    ytau = math.sqrt(2.0) * 1.746 / V_EW
    return np.array([g1, g2, g3, yt, yb, ytau, lam, 0.0, 0.0])  # [..., y_nu, y_S]


def rhs_2loop_seesaw(t, y, b1, B2, dSF, dSS, n_I=0, n_III=0, use_2loop_seesaw_yuk=True):
    """
    2-loop RGEs for [g1, g2, g3, yt, yb, ytau, lam, y_nu, y_S]
    where:
      - n_I active degenerate Type-I flavors with Yukawa y_nu (-y_nu Lbar Htilde N_R, m_nu = v^2 y_nu^2 / (2 M_N))
      - n_III active degenerate Type-III flavors with Yukawa y_S (-y_S Lbar tau^a Sigma^a Htilde, m_nu = v^2 y_S^2 / (2 M_S))
    Convention: Buttazzo V = lam |H|^4.
    All Type-I coefficients match Elias-Miro et al. (1112.3022) & Pirogov-Zenkin.
    All Type-III Pauli coefficients derived from exact Machacek-Vaughn tensors in verify_mv_rges.py
    (and verified convention-invariant under Pauli vs tau/2).
    """
    g1, g2, g3, yt, yb, ytau, lam, ynu, yS = y
    g = np.array([g1, g2, g3])
    g2v = g * g
    g4 = g2v * g2v
    yt2, yb2, ytau2 = yt * yt, yb * yb, ytau * ytau
    ynu2 = ynu * ynu if n_I > 0 else 0.0
    yS2 = yS * yS if n_III > 0 else 0.0
    g1_2, g2_2, g3_2 = g2v
    g1_4, g2_4, g3_4 = g4

    # Gauge 2-loop
    cyuk_tot = CYUK_SM @ np.array([yt2, yb2, ytau2])
    if n_I > 0:
        cyuk_tot = cyuk_tot + n_I * CYUK_TYPE1 * ynu2
    if n_III > 0:
        cyuk_tot = cyuk_tot + n_III * CYUK_TYPE3_P * yS2
    dg = (g**3) * (K1 * b1 + K2 * (B2 @ g2v - cyuk_tot))

    # Active seesaw contributions to Higgs WFR:
    # Type-I: +n_I * ynu^2; Type-III Pauli: +3 * n_III * yS^2
    wfr_ss = n_I * ynu2 + 3.0 * n_III * yS2

    # --- Top Yukawa ---
    byt1 = yt * (4.5 * yt2 + 1.5 * yb2 + ytau2 + wfr_ss - 8.0 * g3_2 - 2.25 * g2_2 - 0.85 * g1_2)
    byt2 = yt * (
        yt2 * (-12.0 * yt2 - 2.75 * yb2 - 2.25 * ytau2 - 12.0 * lam + 36.0 * g3_2 + (225.0 / 16.0) * g2_2 + (393.0 / 80.0) * g1_2)
        + yb2 * (-0.25 * yb2 + 1.25 * ytau2 + 4.0 * g3_2 + (99.0 / 16.0) * g2_2 + (7.0 / 80.0) * g1_2)
        + ytau2 * (-2.25 * ytau2 + 1.875 * g2_2 + 1.875 * g1_2)
        + 6.0 * lam * lam - 108.0 * g3_4 - 5.75 * g2_4 + (1187.0 / 600.0) * g1_4
        + 9.0 * g3_2 * g2_2 + (19.0 / 15.0) * g3_2 * g1_2 - 0.45 * g2_2 * g1_2
        + ((40.0 / 9.0) * dSF[2] + (22.0 / 9.0) * dSS[2]) * g3_4
        + (0.5 * dSF[1] + 0.5 * dSS[1]) * g2_4
        + ((29.0 / 90.0) * dSF[0] + (2.0 / 9.0) * dSS[0]) * g1_4
    )
    if use_2loop_seesaw_yuk:
        if n_I > 0:
            # 2-loop Higgs WFR + cross-Yukawa in beta_yt from Type-I (exact Elias-Miro / MV II):
            byt2 += yt * n_I * ynu2 * (-2.25 * ynu2 - 2.25 * yt2 + 1.25 * yb2 + 1.875 * g2_2 + 0.375 * g1_2)
        if n_III > 0:
            # 2-loop Higgs WFR + cross-Yukawa in beta_yt from Type-III Pauli:
            # H2(S)/T_A = 15/2 => -(3/2)*H2(S) = -(45/4)*yS^4; gauge in gamma_H^(2) = (5/2)*C_g*d(G) = (9/8 g1^2 + 165/8 g2^2)
            byt2 += yt * n_III * yS2 * (-11.25 * yS2 - 6.75 * yt2 + 3.75 * yb2 + (165.0 / 8.0) * g2_2 + (9.0 / 8.0) * g1_2)

    # --- Bottom Yukawa ---
    byb1 = yb * (1.5 * yt2 + 4.5 * yb2 + ytau2 + wfr_ss - 8.0 * g3_2 - 2.25 * g2_2 - 0.25 * g1_2)
    byb2 = yb * (
        yt2 * (-0.25 * yt2 - 2.75 * yb2 + 1.25 * ytau2 + 4.0 * g3_2 + (99.0 / 16.0) * g2_2 + (91.0 / 80.0) * g1_2)
        + yb2 * (-12.0 * yb2 - 2.25 * ytau2 - 12.0 * lam + 36.0 * g3_2 + (225.0 / 16.0) * g2_2 + (237.0 / 80.0) * g1_2)
        + ytau2 * (-2.25 * ytau2 + 1.875 * g2_2 + 1.875 * g1_2)
        + 6.0 * lam * lam - 108.0 * g3_4 - 5.75 * g2_4 - (127.0 / 600.0) * g1_4
        + 9.0 * g3_2 * g2_2 + (31.0 / 15.0) * g3_2 * g1_2 - 1.35 * g2_2 * g1_2
        + ((40.0 / 9.0) * dSF[2] + (22.0 / 9.0) * dSS[2]) * g3_4
        + (0.5 * dSF[1] + 0.5 * dSS[1]) * g2_4
        + ((-1.0 / 90.0) * dSF[0] + (7.0 / 180.0) * dSS[0]) * g1_4
    )
    if use_2loop_seesaw_yuk:
        if n_I > 0:
            byb2 += yb * n_I * ynu2 * (-2.25 * ynu2 - 2.25 * yb2 + 1.25 * yt2 + 1.875 * g2_2 + 0.375 * g1_2)
        if n_III > 0:
            byb2 += yb * n_III * yS2 * (-11.25 * yS2 - 6.75 * yb2 + 3.75 * yt2 + (165.0 / 8.0) * g2_2 + (9.0 / 8.0) * g1_2)

    # --- Tau Yukawa ---
    bytau1 = ytau * (3.0 * yt2 + 3.0 * yb2 + 2.5 * ytau2 + wfr_ss - 2.25 * g2_2 - 2.25 * g1_2)
    bytau2 = ytau * (
        6.0 * lam * lam - 5.75 * g2_4 + (1371.0 / 200.0) * g1_4 + 1.35 * g2_2 * g1_2
        + yt2 * (-6.75 * yt2 + 1.5 * yb2 - 6.75 * ytau2 + 20.0 * g3_2 + (45.0 / 8.0) * g2_2 + (17.0 / 8.0) * g1_2)
        + yb2 * (-6.75 * yb2 - 6.75 * ytau2 + 20.0 * g3_2 + (45.0 / 8.0) * g2_2 + (5.0 / 8.0) * g1_2)
        + ytau2 * (-3.0 * ytau2 - 12.0 * lam + (165.0 / 16.0) * g2_2 + (537.0 / 80.0) * g1_2)
        + (0.5 * dSF[1] + 0.5 * dSS[1]) * g2_4 + (1.1 * dSF[0] + 0.65 * dSS[0]) * g1_4
    )

    # --- Type-I Neutrino Yukawa y_nu (exact Elias-Miro 1112.3022 Eq. A.3) ---
    bynu1, bynu2 = 0.0, 0.0
    if n_I > 0 and ynu != 0.0:
        # 1-loop: (3/2 + n_I) ynu^2 + 3 yt^2 + 3 yb^2 + ytau^2 - 9/4 g2^2 - 9/20 g1^2
        # (for n_I=1: 5/2 ynu^2, verified in verify_mv_rges.py!)
        bynu1 = ynu * ((1.5 + n_I) * ynu2 + 3.0 * yt2 + 3.0 * yb2 + ytau2 + 3.0 * n_III * yS2 - 2.25 * g2_2 - 0.45 * g1_2)
        if use_2loop_seesaw_yuk:
            bynu2 = ynu * (
                6.0 * lam * lam - 5.75 * g2_4 + (7.0 / 40.0) * g1_4 - (27.0 / 20.0) * g2_2 * g1_2
                + yt2 * (-6.75 * yt2 + 1.5 * yb2 - 6.75 * ynu2 + 20.0 * g3_2 + (45.0 / 8.0) * g2_2 + (17.0 / 8.0) * g1_2)
                + yb2 * (-6.75 * yb2 - 6.75 * ynu2 + 20.0 * g3_2 + (45.0 / 8.0) * g2_2 + (5.0 / 8.0) * g1_2)
                + ytau2 * (-2.25 * ytau2 - 2.25 * ynu2 + 1.875 * g2_2 + 1.875 * g1_2)
                + ynu2 * (-(0.75 + 2.25 * n_I) * ynu2 - 12.0 * lam + ((93.0 / 16.0) + (15.0 / 8.0) * n_I) * g2_2 + ((105.0 / 80.0) + (3.0 / 8.0) * n_I) * g1_2)
                + (0.5 * dSF[1] + 0.5 * dSS[1]) * g2_4 + (0.09 * dSF[0] + 0.045 * dSS[0]) * g1_4
            )

    # --- Type-III Triplet Yukawa y_S (Pauli conv: -y_S Lbar tau^a Sigma^a Htilde) ---
    byS1, byS2 = 0.0, 0.0
    if n_III > 0 and yS != 0.0:
        # 1-loop: (5/2 + 3*n_III) yS^2 + 3 yt^2 + 3 yb^2 + ytau^2 + n_I ynu^2 - 33/4 g2^2 - 9/20 g1^2
        # Check n_III=1: 5/2 + 3 = 11/2 yS^2, gauge -33/4 g2^2 - 9/20 g1^2 — EXACT match to verify_mv_rges.py!
        byS1 = yS * ((2.5 + 3.0 * n_III) * yS2 + 3.0 * yt2 + 3.0 * yb2 + ytau2 + n_I * ynu2 - 8.25 * g2_2 - 0.45 * g1_2)
        if use_2loop_seesaw_yuk:
            # 2-loop gauge + top + dominant Yukawa terms (Biggio-Bonnet 0905.2374 / MV II):
            # Note C2(Sigma) = 2 -> gauge 2-loop self-energy shifts g2^4 coefficient strongly (-211/12 + ...)
            byS2 = yS * (
                6.0 * lam * lam - (211.0 / 12.0) * g2_4 + (7.0 / 40.0) * g1_4 - (27.0 / 20.0) * g2_2 * g1_2
                + yt2 * (-6.75 * yt2 + 1.5 * yb2 - 11.25 * yS2 + 20.0 * g3_2 + (45.0 / 8.0) * g2_2 + (17.0 / 8.0) * g1_2)
                + yb2 * (-6.75 * yb2 - 11.25 * yS2 + 20.0 * g3_2 + (45.0 / 8.0) * g2_2 + (5.0 / 8.0) * g1_2)
                + yS2 * (-(3.75 + 11.25 * n_III) * yS2 - 20.0 * lam + (33.0 + 165.0 / 8.0 * n_III) * g2_2 + (2.25 + 9.0 / 8.0 * n_III) * g1_2)
                + (5.5 * dSF[1] + 2.75 * dSS[1]) * g2_4 + (0.09 * dSF[0] + 0.045 * dSS[0]) * g1_4
            )

    # --- Higgs Quartic lambda (Buttazzo V = lam |H|^4) ---
    blam1 = 2.0 * (
        lam * (12.0 * lam + 6.0 * yt2 + 6.0 * yb2 + 2.0 * ytau2 + 2.0 * n_I * ynu2 + 6.0 * n_III * yS2 - 4.5 * g2_2 - 0.9 * g1_2)
        - 3.0 * yt2 * yt2 - 3.0 * yb2 * yb2 - ytau2 * ytau2 - n_I * ynu2 * ynu2 - 5.0 * n_III * yS2 * yS2
        + (9.0 / 16.0) * g2_4 + (27.0 / 400.0) * g1_4 + (9.0 / 40.0) * g2_2 * g1_2
    )
    blam2 = 2.0 * (
        lam * lam * (-156.0 * lam - 72.0 * yt2 - 72.0 * yb2 - 24.0 * ytau2 + 54.0 * g2_2 + 10.8 * g1_2)
        + lam * yt2 * (-1.5 * yt2 - 21.0 * yb2 + 40.0 * g3_2 + 11.25 * g2_2 + 4.25 * g1_2)
        + lam * yb2 * (-1.5 * yb2 + 40.0 * g3_2 + 11.25 * g2_2 + 1.25 * g1_2)
        + lam * ytau2 * (-0.5 * ytau2 + 3.75 * g2_2 + 3.75 * g1_2)
        + lam * (-(73.0 / 16.0) * g2_4 + (1887.0 / 400.0) * g1_4 + (117.0 / 40.0) * g2_2 * g1_2)
        + yt2 * yt2 * (15.0 * yt2 - 3.0 * yb2 - 16.0 * g3_2 - 0.8 * g1_2)
        + yt2 * (-1.125 * g2_4 - (171.0 / 200.0) * g1_4 + 3.15 * g2_2 * g1_2)
        + yb2 * yb2 * (-3.0 * yt2 + 15.0 * yb2 - 16.0 * g3_2 + 0.4 * g1_2)
        + yb2 * (-1.125 * g2_4 + 0.225 * g1_4 + 1.35 * g2_2 * g1_2)
        + ytau2 * ytau2 * (5.0 * ytau2 - 1.2 * g1_2)
        + ytau2 * (-0.375 * g2_4 - 1.125 * g1_4 + 1.65 * g2_2 * g1_2)
        + (305.0 / 32.0) * g2_4 * g2_2 - (3411.0 / 4000.0) * g1_4 * g1_2 - (289.0 / 160.0) * g2_4 * g1_2 - (1677.0 / 800.0) * g2_2 * g1_4
    ) + (
        (5.0 * dSF[1] + 2.75 * dSS[1]) * lam * g2_4
        + (1.0 * dSF[0] + 0.55 * dSS[0]) * lam * g1_4
        - (2.0 * dSF[1] + 0.875 * dSS[1]) * g2_4 * g2_2
        - (0.24 * dSF[0] + 0.105 * dSS[0]) * g1_4 * g1_2
        - (0.4 * dSF[1] + 0.175 * dSS[1]) * g2_4 * g1_2
        - (0.4 * dSF[0] + 0.175 * dSS[0]) * g2_2 * g1_4
    )
    if use_2loop_seesaw_yuk:
        if n_I > 0:
            # Exact MV III / Elias-Miro 1112.3022 Eq. A.2 (full beta_lam^(2) without outer 2*):
            # Fixed P1-1: g1^2 g2^2 y_nu^2 = -2 B12_a + 10 B12_b = -2*(+3/20) + 0 = -3/10 = -0.30.
            blam2 += n_I * (
                -48.0 * lam * lam * ynu2
                + lam * ynu2 * (-1.0 * ynu2 + 7.5 * g2_2 + 1.5 * g1_2)
                + 10.0 * ynu2 * ynu2 * ynu2
                + ynu2 * (-0.75 * g2_4 - 0.09 * g1_4 - 0.30 * g2_2 * g1_2)
            )
        if n_III > 0:
            # Exact MV III tensor coefficients for Type-III Pauli (fixed P1-1):
            # -144 lam^2 yS^2, lam yS^2 (-5 yS^2 + 165/2 g2^2 + 9/2 g1^2), +94 yS^6,
            # g2^2 yS^4: +16 (exact MV III cH=0 gauge-exchange basis {cF=0, cG=+16} matching 12/12 SM+Type-I),
            # g^4 yS^2: (-2 B_a + 20 B_b) -> g2^4 = +7/4 = +1.75, g1^4 = -27/100 = -0.27, g1^2 g2^2 = -57/10 = -5.70.
            blam2 += n_III * (
                -144.0 * lam * lam * yS2
                + lam * yS2 * (-5.0 * yS2 + 82.5 * g2_2 + 4.5 * g1_2)
                + 94.0 * yS2 * yS2 * yS2
                + 16.0 * g2_2 * yS2 * yS2
                + yS2 * (+1.75 * g2_4 - 0.27 * g1_4 - 5.70 * g2_2 * g1_2)
            )

    return np.array([
        dg[0], dg[1], dg[2],
        K1 * byt1 + K2 * byt2,
        K1 * byb1 + K2 * byb2,
        K1 * bytau1 + K2 * bytau2,
        K1 * blam1 + K2 * blam2,
        K1 * bynu1 + K2 * bynu2,
        K1 * byS1 + K2 * byS2,
    ])


def run_model_seesaw(
    thresholds,
    mt=MT0, mh=MH0, as_mz=AS0, mw=MW0,
    type1=None,   # dict(M_N=..., y_nu=..., n_I=...) or None
    type3=None,   # dict(M_S=..., y_S=..., n_III=...) or None (note: F_M(1,3,0) gauge shifts must be in thresholds or auto-added)
    auto_add_type3_gauge=True,
    use_2loop_seesaw_yuk=True,
):
    """
    Integrate 2-loop RGEs from mu = mt up to M_PL_RED.
    thresholds: list of (M_GeV, p, q, d2, Y, kind)
    """
    all_ths = list(thresholds)
    if type1 is not None:
        for _ in range(type1.get("n_I_dof", type1["n_I"])):
            all_ths.append((type1["M_N"], 0, 0, 1, Fraction(0), "F_M"))
    if type3 is not None and auto_add_type3_gauge:
        for _ in range(type3.get("n_III_dof", type3["n_III"])):
            all_ths.append((type3["M_S"], 0, 0, 3, Fraction(0), "F_M"))

    ths = sorted(all_ths, key=lambda x: x[0])
    dof_th = sum(float(field_shifts(p, q, d2, Y, k)["dof_th"]) for _, p, q, d2, Y, k in ths)
    dof_sp = sum(field_shifts(p, q, d2, Y, k)["dof_sp"] for _, p, q, d2, Y, k in ths)
    lqg_th = M_PL_RED / math.sqrt(106.75 + dof_th)
    lqg_sp = M_PL_RED / math.sqrt(118.0 + dof_sp)

    # Collect all breakpoints
    breaks = sorted(set(
        [mt]
        + [m for m, *_ in ths if m > mt]
        + ([type1["M_N"]] if type1 is not None and type1["M_N"] > mt else [])
        + ([type3["M_S"]] if type3 is not None and type3["M_S"] > mt else [])
        + [M_PL_RED]
    ))

    # Build piecewise constant beta-function state per interval
    y_cur = init_mt(mt=mt, mh=mh, as_mz=as_mz, mw=mw)
    ts_all, ys_all = [], []
    landau_hit = False

    for idx in range(len(breaks) - 1):
        m0, m1 = breaks[idx], breaks[idx + 1]
        if m1 <= m0 * (1.0 + 1e-13):
            continue
        t0, t1 = math.log(m0), math.log(m1)

        # Turn on Yukawas at threshold matching scale
        if type1 is not None and abs(m0 - type1["M_N"]) / max(m0, 1.0) < 1e-11:
            y_cur = y_cur.copy()
            y_cur[7] = type1["y_nu"]
        if type3 is not None and abs(m0 - type3["M_S"]) / max(m0, 1.0) < 1e-11:
            y_cur = y_cur.copy()
            y_cur[8] = type3["y_S"]

        b1 = B1_SM.copy()
        B2 = B2_SM.copy()
        dSF = np.zeros(3)
        dSS = np.zeros(3)
        for m, p, q, d2, Y, k in ths:
            if m <= m0 * (1.0 + 1e-11):
                sh = field_shifts(p, q, d2, Y, k)
                b1 += np.array([float(x) for x in sh["db"]])
                B2 += np.array([[float(sh["dB"][r][c]) for c in range(3)] for r in range(3)])
                dSF += np.array([float(x) for x in sh["dSF"]])
                dSS += np.array([float(x) for x in sh["dSS"]])

        n_I_active = type1["n_I"] if (type1 is not None and m0 >= type1["M_N"] * (1.0 - 1e-11)) else 0
        n_III_active = type3["n_III"] if (type3 is not None and m0 >= type3["M_S"] * (1.0 - 1e-11)) else 0

        def ev_blowup(t, y):
            return 10.0 - float(np.max(np.abs(y)))
        ev_blowup.terminal = True

        n_pts = max(60, int(18 * (t1 - t0)))
        t_eval = np.linspace(t0, t1, n_pts)
        sol = solve_ivp(
            lambda t, y: rhs_2loop_seesaw(t, y, b1, B2, dSF, dSS, n_I_active, n_III_active, use_2loop_seesaw_yuk),
            (t0, t1), y_cur, method="DOP853", t_eval=t_eval,
            rtol=1e-10, atol=1e-12, events=ev_blowup,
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


def tau_p_all(M_X, a_gut_inv, A_R=2.5):
    if M_X is None or a_gut_inv is None:
        return None
    a_gut = 1.0 / a_gut_inv
    m_p = 0.938272088
    m_pi = 0.1349768
    phase = (1.0 - (m_pi / m_p) ** 2) ** 2
    f_pi = 0.1302
    D, F, alpha_H = 0.80, 0.47, 0.0118
    Vud = 0.97373
    ckm = 1.0 + (1.0 + Vud ** 2) ** 2
    g_nath = (math.pi * m_p / (4.0 * f_pi ** 2)) * phase * (1 + D + F) ** 2 * alpha_H ** 2 * ckm * A_R ** 2 * a_gut ** 2 / M_X ** 4
    g_aoki = (math.pi * m_p / 2.0) * phase * (0.131 ** 2) * ckm * A_R ** 2 * a_gut ** 2 / M_X ** 4
    g_yoo  = (math.pi * m_p / 2.0) * phase * (0.112 ** 2) * ckm * A_R ** 2 * a_gut ** 2 / M_X ** 4
    return {
        "nath": HBAR_GEV_YR / g_nath,
        "aoki17": HBAR_GEV_YR / g_aoki,
        "yoo22": HBAR_GEV_YR / g_yoo,
    }


# ---------------------------------------------------------------------------
# 2. Exact Unification Root Finders
# ---------------------------------------------------------------------------
def solve_common_scale_c1(mt=MT0, mh=MH0, as_mz=AS0, extra_ths=None, type1=None, type3=None):
    extra_ths = extra_ths or []
    def f(logM):
        M = math.exp(logM)
        ths = [(M, 1, 1, 1, Fraction(0), "S_R"), (M, 1, 0, 2, Fraction(1, 6), "F_VL")] + list(extra_ths)
        r = run_model_seesaw(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3)
        return r["da3_at_12"]
    grid = np.linspace(math.log(500.0), math.log(1e12), 45)
    vals = [f(x) for x in grid]
    for i in range(len(grid) - 1):
        if vals[i] is not None and vals[i + 1] is not None and vals[i] * vals[i + 1] <= 0:
            root = math.exp(brentq(f, grid[i], grid[i + 1], xtol=1e-5))
            ths = [(root, 1, 1, 1, Fraction(0), "S_R"), (root, 1, 0, 2, Fraction(1, 6), "F_VL")] + list(extra_ths)
            r = run_model_seesaw(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3)
            r["M_common"] = root
            return r
    return None


def solve_split_c1(M8=3000.0, mt=MT0, mh=MH0, as_mz=AS0, extra_ths=None, type1=None, type3=None):
    extra_ths = extra_ths or []
    def f(logMQ):
        MQ = math.exp(logMQ)
        ths = [(M8, 1, 1, 1, Fraction(0), "S_R"), (MQ, 1, 0, 2, Fraction(1, 6), "F_VL")] + list(extra_ths)
        r = run_model_seesaw(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3)
        return r["da3_at_12"]
    grid = np.linspace(math.log(1e3), math.log(1e14), 45)
    vals = [f(x) for x in grid]
    for i in range(len(grid) - 1):
        if vals[i] is not None and vals[i + 1] is not None and vals[i] * vals[i + 1] <= 0:
            root = math.exp(brentq(f, grid[i], grid[i + 1], xtol=1e-5))
            ths = [(M8, 1, 1, 1, Fraction(0), "S_R"), (root, 1, 0, 2, Fraction(1, 6), "F_VL")] + list(extra_ths)
            r = run_model_seesaw(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3)
            r["M8"] = M8
            r["MQ"] = root
            return r
    return None


def solve_c2(M6=3000.0, mt=MT0, mh=MH0, as_mz=AS0, extra_ths=None, type1=None, type3=None):
    extra_ths = extra_ths or []
    def f(logM5):
        M5 = math.exp(logM5)
        ths = [(M6, 0, 2, 1, Fraction(2, 3), "F_VL"), (M5, 0, 0, 5, Fraction(0), "F_M")] + list(extra_ths)
        r = run_model_seesaw(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3)
        return r["da3_at_12"]
    grid = np.linspace(math.log(1e3), math.log(1e15), 48)
    vals = [f(x) for x in grid]
    for i in range(len(grid) - 1):
        if vals[i] is not None and vals[i + 1] is not None and vals[i] * vals[i + 1] <= 0:
            root = math.exp(brentq(f, grid[i], grid[i + 1], xtol=1e-5))
            ths = [(M6, 0, 2, 1, Fraction(2, 3), "F_VL"), (root, 0, 0, 5, Fraction(0), "F_M")] + list(extra_ths)
            r = run_model_seesaw(ths, mt=mt, mh=mh, as_mz=as_mz, type1=type1, type3=type3)
            r["M6"] = M6
            r["M5"] = root
            return r
    return None


def critical_mt(ths, type1=None, type3=None):
    def f(mt):
        return run_model_seesaw(ths, mt=mt, type1=type1, type3=type3)["min_lam"]
    try:
        return brentq(f, 166.0, 182.0, xtol=1e-3)
    except ValueError:
        return None


# ---------------------------------------------------------------------------
# 3. Main Analysis
# ---------------------------------------------------------------------------
def main():
    out = {}

    # === STEP 1: MANDATORY CONTROLS ===
    print("=== STEP 1: MANDATORY CONTROLS ===")
    sm = run_model_seesaw([])
    sm_mt_star = critical_mt([])
    c1_ctrl = solve_common_scale_c1()
    c1_tp = tau_p_all(c1_ctrl["M_GUT"], c1_ctrl["aG_inv"], A_R=2.5)
    c2_ctrl = solve_c2(M6=3000.0)
    c2_tp = tau_p_all(c2_ctrl["M_GUT"], c2_ctrl["aG_inv"], A_R=2.5)

    # Check exact Type-III vs Type-I instantaneous 1-loop destabilization ratio at lam=0 (must be EXACTLY 5.0)
    # AND record the RG-integrated ratio (which is softened by -33/4 g2^2 running of y_Sigma!)
    y_test = np.array([0.5, 0.5, 0.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    d_base = rhs_2loop_seesaw(0.0, y_test, B1_SM, B2_SM, np.zeros(3), np.zeros(3), 0, 0, False)[6]
    y_t1 = y_test.copy(); y_t1[7] = 0.5
    y_t3 = y_test.copy(); y_t3[8] = 0.5
    d_t1 = rhs_2loop_seesaw(0.0, y_t1, B1_SM, B2_SM, np.zeros(3), np.zeros(3), 1, 0, False)[6] - d_base
    d_t3 = rhs_2loop_seesaw(0.0, y_t3, B1_SM, B2_SM, np.zeros(3), np.zeros(3), 0, 1, False)[6] - d_base
    inst_ratio_III_I = d_t3 / d_t1

    yS_test = math.sqrt(2.0 * 1e12 * MNU_NH_M3) / V_EW
    r_I_1l = run_model_seesaw([], type1={"M_N": 1e12, "y_nu": yS_test, "n_I": 1, "n_I_dof": 0}, use_2loop_seesaw_yuk=False)
    r_III_1l = run_model_seesaw([], type3={"M_S": 1e12, "y_S": yS_test, "n_III": 1, "n_III_dof": 0}, auto_add_type3_gauge=False, use_2loop_seesaw_yuk=False)
    dlam_I = r_I_1l["lam_lqg"] - sm["lam_lqg"]
    dlam_III = r_III_1l["lam_lqg"] - sm["lam_lqg"]
    ratio_III_I = dlam_III / dlam_I

    ctrl_checks = {
        "sm_min_lam_ok": abs(sm["min_lam"] - (-0.01129)) < 2e-4,
        "sm_mt_star_ok": abs(sm_mt_star - 170.83) < 0.05,
        "c1_common_M_ok": abs(c1_ctrl["M_common"] - 37.2e3) / 37.2e3 < 0.02,
        "c1_mgut_ok": abs(c1_ctrl["M_GUT"] - 1.44e16) / 1.44e16 < 0.02,
        "c1_taup_ok": abs(c1_tp["nath"] - 1.36e36) / 1.36e36 < 0.03,
        "c1_min_lam_ok": abs(c1_ctrl["min_lam"] - 0.00114) < 1e-4,
        "c2_M5_ok": abs(c2_ctrl["M5"] - 1.39e9) / 1.39e9 < 0.05,
        "c2_mgut_ok": abs(c2_ctrl["M_GUT"] - 6.62e15) / 6.62e15 < 0.02,
        "c2_taup_ok": abs(c2_tp["nath"] - 3.49e34) / 3.49e34 < 0.05,
        "c2_min_lam_ok": abs(c2_ctrl["min_lam"] - 0.01286) < 3e-4,
        "type3_vs_type1_inst_5x_exact": abs(inst_ratio_III_I - 5.0) < 1e-13,
    }
    all_controls = all(ctrl_checks.values())
    print(f"  SM: min_lam={sm['min_lam']:+.6f}, m_t*={sm_mt_star:.3f} GeV")
    print(f"  C1 common: M={c1_ctrl['M_common']/1e3:.3f} TeV, M_GUT={c1_ctrl['M_GUT']:.4e}, aG^-1={c1_ctrl['aG_inv']:.3f}, tau_p(Nath 2.5)={c1_tp['nath']:.3e} yr, min_lam={c1_ctrl['min_lam']:+.6f}")
    print(f"  C2 (M6=3TeV): M5={c2_ctrl['M5']:.4e} GeV, M_GUT={c2_ctrl['M_GUT']:.4e}, aG^-1={c2_ctrl['aG_inv']:.3f}, tau_p(Nath 2.5)={c2_tp['nath']:.3e} yr, min_lam={c2_ctrl['min_lam']:+.6f}")
    print(f"  Type-III/Type-I instantaneous beta_lam^(1)(lam=0) ratio: {inst_ratio_III_I:.12f}x (EXACT 5.0); RG-integrated ratio at 1e12 (no gauge shift): {ratio_III_I:.3f}x (softened by -33/4 g2^2)")
    print(f"  ALL_CONTROLS_PASSED = {all_controls}")
    assert all_controls, f"Control failure: {ctrl_checks}"

    # Also solve Split C1 (M8 = 3.0 TeV)
    c1_split = solve_split_c1(M8=3000.0)
    c1_split_tp = tau_p_all(c1_split["M_GUT"], c1_split["aG_inv"], A_R=2.5)
    print(f"  C1 split (M8=3TeV): MQ={c1_split['MQ']/1e3:.3f} TeV, M_GUT={c1_split['M_GUT']:.4e}, aG^-1={c1_split['aG_inv']:.3f}, tau_p(Nath 2.5)={c1_split_tp['nath']:.3e} yr, min_lam={c1_split['min_lam']:+.6f}")

    out["controls"] = {
        "ALL_CONTROLS_PASSED": all_controls,
        "checks": ctrl_checks,
        "sm": {"min_lam": sm["min_lam"], "mt_star": sm_mt_star},
        "c1_common": {**c1_ctrl, "tau_p_AR25": c1_tp, "tau_p_AR30": tau_p_all(c1_ctrl["M_GUT"], c1_ctrl["aG_inv"], A_R=3.0)},
        "c1_split_3TeV": {**c1_split, "tau_p_AR25": c1_split_tp, "tau_p_AR30": tau_p_all(c1_split["M_GUT"], c1_split["aG_inv"], A_R=3.0)},
        "c2_3TeV": {**c2_ctrl, "tau_p_AR25": c2_tp, "tau_p_AR30": tau_p_all(c2_ctrl["M_GUT"], c2_ctrl["aG_inv"], A_R=3.0)},
        "type3_vs_type1_destab_ratio": ratio_III_I,
    }

    # === STEP 2: TYPE-I SEESAW STABILITY CEILINGS ===
    print("\n=== STEP 2: TYPE-I SEESAW (3 x F_M(1,1,0)) STABILITY CEILINGS ===")
    c1_common_ths = [(c1_ctrl["M_common"], 1, 1, 1, Fraction(0), "S_R"), (c1_ctrl["M_common"], 1, 0, 2, Fraction(1, 6), "F_VL")]
    c1_split_ths  = [(3000.0, 1, 1, 1, Fraction(0), "S_R"), (c1_split["MQ"], 1, 0, 2, Fraction(1, 6), "F_VL")]
    c2_ths        = [(3000.0, 0, 2, 1, Fraction(2, 3), "F_VL"), (c2_ctrl["M5"], 0, 0, 5, Fraction(0), "F_M")]

    # Compute baseline m_t* for each model
    mt_stars = {
        "SM": sm_mt_star,
        "C1_common": critical_mt(c1_common_ths),
        "C1_split_3TeV": critical_mt(c1_split_ths),
        "C2_3TeV": critical_mt(c2_ths),
    }
    print("  Baseline m_t* (sigma):", {k: f"{v:.3f} ({(v-MT0)/SMT:+.2f}σ)" for k, v in mt_stars.items()})

    # Note: 3 x F_M(1,1,0) adds dof_th = 3*(7/8)*2 = 5.25, dof_sp = 6 (zero gauge shift!)
    # Check 3 neutrino mass scenarios:
    #   NH_1dom: n_I=1 active dominant y_nu3 with m_3 = 0.0501 eV (3 sterile N_R in dof)
    #   QD_DESI2: n_I=3 degenerate with m_i = 0.024 eV (sum m_nu = 0.072 eV)
    #   QD_Planck: n_I=3 degenerate with m_i = 0.040 eV (sum m_nu = 0.120 eV)
    scenarios = [
        ("NH_m3_0.0501eV", 1, MNU_NH_M3),
        ("QD_DESI2_0.072eV", 3, MNU_QD_DESI2),
        ("QD_Planck_0.12eV", 3, MNU_QD_PLANCK),
    ]
    models_t1 = [
        ("C1_common", c1_common_ths),
        ("C1_split_3TeV", c1_split_ths),
        ("C2_3TeV", c2_ths),
    ]
    type1_results = {}
    for mname, ths in models_t1:
        type1_results[mname] = {}
        for sname, n_act, mnu in scenarios:
            def min_lam_fn(logMN, use_2l=True):
                MN = math.exp(logMN)
                ynu = math.sqrt(2.0 * MN * mnu) / V_EW
                r = run_model_seesaw(ths, type1={"M_N": MN, "y_nu": ynu, "n_I": n_act, "n_I_dof": 3}, use_2loop_seesaw_yuk=use_2l)
                return r["min_lam"]
            # Find root M_N^max where min_lam = 0
            lo, hi = math.log(1e7), math.log(1e15)
            v_lo = min_lam_fn(lo)
            v_hi = min_lam_fn(hi)
            MN_max = None
            ynu_max = None
            MN_max_1l = None
            if v_lo > 0 and v_hi < 0:
                MN_max = math.exp(brentq(lambda x: min_lam_fn(x, True), lo, hi, xtol=1e-4))
                ynu_max = math.sqrt(2.0 * MN_max * mnu) / V_EW
                # 1-loop vs 2-loop Yukawa sensitivity check
                v_hi_1l = min_lam_fn(hi, False)
                if min_lam_fn(lo, False) > 0 and v_hi_1l < 0:
                    MN_max_1l = math.exp(brentq(lambda x: min_lam_fn(x, False), lo, hi, xtol=1e-4))
            # Also evaluate at Davidson-Ibarra floor M_N = 1e9 GeV and 1e12 GeV
            r_1e9 = run_model_seesaw(ths, type1={"M_N": 1e9, "y_nu": math.sqrt(2e9 * mnu) / V_EW, "n_I": n_act, "n_I_dof": 3})
            r_1e12 = run_model_seesaw(ths, type1={"M_N": 1e12, "y_nu": math.sqrt(2e12 * mnu) / V_EW, "n_I": n_act, "n_I_dof": 3})
            type1_results[mname][sname] = {
                "n_active": n_act, "m_nu_eV": mnu * 1e9,
                "M_N_max_GeV": MN_max, "y_nu_max": ynu_max,
                "M_N_max_1loopYuk_GeV": MN_max_1l,
                "DI_lepto_compatible": (MN_max is not None and MN_max >= DI_LEPTO_FLOOR),
                "DI_headroom_decades": (math.log10(MN_max / DI_LEPTO_FLOOR) if MN_max else None),
                "Vissani_compatible": (MN_max is not None and MN_max >= VISSANI_NAT_CEIL),
                "min_lam_at_1e9": r_1e9["min_lam"],
                "min_lam_at_1e12": r_1e12["min_lam"],
                "lqg_th_with_3NR": r_1e9["lqg_th"],
            }
            print(f"  {mname:14s} | {sname:17s} | M_N^max = {MN_max:.3e} GeV (y_nu={ynu_max:.4f}, 1L-yuk={MN_max_1l:.3e}) | DI>=1e9: {MN_max >= DI_LEPTO_FLOOR} (+{math.log10(MN_max/1e9):.2f} dec)")

    # Also compute Pure SM shift at m_t = 170.5 GeV (stable SM control) and M_N stability ceiling for SM at m_t = mt_star - 0.5 GeV
    sm_1705 = run_model_seesaw([], mt=170.5)
    def sm_stable_fn(logMN):
        MN = math.exp(logMN)
        ynu = math.sqrt(2.0 * MN * MNU_NH_M3) / V_EW
        return run_model_seesaw([], mt=170.5, type1={"M_N": MN, "y_nu": ynu, "n_I": 1, "n_I_dof": 3})["min_lam"]
    sm_MN_max_1705 = math.exp(brentq(sm_stable_fn, math.log(1e7), math.log(1e15), xtol=1e-4))
    type1_results["SM_mt170.5_control"] = {
        "mt_GeV": 170.5, "min_lam_no_seesaw": sm_1705["min_lam"],
        "M_N_max_NH_GeV": sm_MN_max_1705, "y_nu_max_NH": math.sqrt(2.0 * sm_MN_max_1705 * MNU_NH_M3) / V_EW,
    }
    print(f"  SM (m_t=170.5 GeV control): M_N^max(NH) = {sm_MN_max_1705:.3e} GeV (y_nu={math.sqrt(2.0*sm_MN_max_1705*MNU_NH_M3)/V_EW:.4f})")
    out["type1_seesaw"] = type1_results
    out["baseline_mt_stars"] = mt_stars

    # === STEP 3: TYPE-III SEESAW (n_Sigma in {1,2,3} x F_M(1,3,0)) & HYBRID I+III ===
    print("\n=== STEP 3: TYPE-III & HYBRID TYPE-I+III SEESAW UNIFICATION + STABILITY ===")
    # Scan M_Sigma across [1e3, 1e14] GeV for C1 common, C1 split (M8=3TeV), C2 (M6=3TeV)
    MS_grid = [1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1.6e10, 1e11, 1e12, 1e13, 1e14]
    type3_results = {}

    for model_key in ["C1_common", "C1_split_3TeV", "C2_3TeV"]:
        type3_results[model_key] = {}
        for n_sig in [1, 2, 3]:
            # n_sig=1 corresponds to Hybrid Type-I+III (1 x F_M(1,3,0) + 1 x F_M(1,1,0) for 2 massive neutrinos!)
            # n_sig=2, 3 corresponds to pure Type-III seesaw (2 or 3 triplets)
            rows = []
            for MS in MS_grid:
                yS = math.sqrt(2.0 * MS * MNU_NH_M3) / V_EW
                t3 = {"M_S": MS, "y_S": yS, "n_III": 1, "n_III_dof": n_sig}  # 1 dominant m3=0.0501 eV, n_sig gauge triplets
                t1_hyb = {"M_N": MS, "y_nu": math.sqrt(2.0 * MS * MNU_NH_M2) / V_EW, "n_I": 1, "n_I_dof": 1} if n_sig == 1 else None
                if model_key == "C1_common":
                    r = solve_common_scale_c1(type1=t1_hyb, type3=t3)
                    m_param = r["M_common"] if r else None
                    lhc_ok = (m_param is not None and m_param >= 3000.0)
                elif model_key == "C1_split_3TeV":
                    r = solve_split_c1(M8=3000.0, type1=t1_hyb, type3=t3)
                    m_param = r["MQ"] if r else None
                    lhc_ok = (m_param is not None and m_param >= 3000.0)
                else:
                    r = solve_c2(M6=3000.0, type1=t1_hyb, type3=t3)
                    m_param = r["M5"] if r else None
                    lhc_ok = (m_param is not None and m_param >= 1000.0)

                if r is None or r["M_GUT"] is None:
                    rows.append({"M_Sigma": MS, "status": "NO_UNIF_ROOT"})
                    continue
                tp25 = tau_p_all(r["M_GUT"], r["aG_inv"], A_R=2.5)
                tp30 = tau_p_all(r["M_GUT"], r["aG_inv"], A_R=3.0)
                sk_ok = tp25["nath"] >= SUPER_K_EP
                stab_ok = r["min_lam"] >= 0.0 and not r["landau_hit"]
                pert_ok = (r["max_yuk"] < math.sqrt(4.0 * math.pi)) and (r["aG_inv"] > 5.0)
                survives = bool(lhc_ok and sk_ok and stab_ok and pert_ok)
                rows.append({
                    "M_Sigma": MS, "y_S": yS, "M_partner": m_param,
                    "M_GUT": r["M_GUT"], "aG_inv": r["aG_inv"],
                    "tau_p_Nath_25": tp25["nath"], "tau_p_Yoo22_25": tp25["yoo22"],
                    "tau_p_Nath_30": tp30["nath"],
                    "min_lam": r["min_lam"], "max_yuk": r["max_yuk"],
                    "lhc_ok": lhc_ok, "sk_ok": sk_ok, "stab_ok": stab_ok, "pert_ok": pert_ok,
                    "survives_all": survives,
                })
            surv = [row for row in rows if row.get("survives_all")]
            ms_min = min((x["M_Sigma"] for x in surv), default=None)
            ms_max = max((x["M_Sigma"] for x in surv), default=None)
            # Also find exact M_Sigma stability upper bound if survival ends below 1e14
            label = f"n_Sigma={n_sig}" + ("_Hybrid_I+III" if n_sig == 1 else "")
            type3_results[model_key][label] = {
                "n_Sigma": n_sig, "hybrid_type1": (n_sig == 1),
                "n_surviving_grid": len(surv),
                "M_Sigma_window_grid_GeV": [ms_min, ms_max],
                "rows": rows,
            }
            print(f"  {model_key:14s} | {label:22s} | surviving grid pts: {len(surv):2d}/13 | window=[{ms_min}, {ms_max}]")
            if surv:
                b0, b1 = surv[0], surv[-1]
                print(f"     low-edge  M_S={b0['M_Sigma']:.1e}: M_part={b0['M_partner']:.2e}, M_GUT={b0['M_GUT']:.2e}, tau_p(2.5)={b0['tau_p_Nath_25']:.2e} yr, min_lam={b0['min_lam']:+.5f}")
                print(f"     high-edge M_S={b1['M_Sigma']:.1e}: M_part={b1['M_partner']:.2e}, M_GUT={b1['M_GUT']:.2e}, tau_p(2.5)={b1['tau_p_Nath_25']:.2e} yr, min_lam={b1['min_lam']:+.5f}")

    # Refine exact M_Sigma stability & Super-K boundaries via brentq for C1_common + 2xF_M(1,3,0), C1_split + 2xF_M(1,3,0), C2 + 2xF_M(1,3,0), and Hybrid n_Sigma=1
    refined_t3 = {}
    for model_key, n_sig in [("C1_common", 1), ("C1_common", 2), ("C1_common", 3), ("C1_split_3TeV", 2), ("C2_3TeV", 1), ("C2_3TeV", 2), ("C2_3TeV", 3)]:
        def eval_pt(logMS):
            MS = math.exp(logMS)
            yS = math.sqrt(2.0 * MS * MNU_NH_M3) / V_EW
            t3 = {"M_S": MS, "y_S": yS, "n_III": 1, "n_III_dof": n_sig}
            t1_h = {"M_N": MS, "y_nu": math.sqrt(2.0 * MS * MNU_NH_M2) / V_EW, "n_I": 1, "n_I_dof": 1} if n_sig == 1 else None
            if model_key == "C1_common":
                return solve_common_scale_c1(type1=t1_h, type3=t3)
            elif model_key == "C1_split_3TeV":
                return solve_split_c1(M8=3000.0, type1=t1_h, type3=t3)
            else:
                return solve_c2(M6=3000.0, type1=t1_h, type3=t3)

        # Find exact upper stability cutoff M_Sigma_max (where min_lam crosses 0 between 1e11 and 1e14)
        ms_stab_max = None
        r_lo, r_hi = eval_pt(math.log(1e11)), eval_pt(math.log(1e14))
        if r_lo and r_hi and r_lo["min_lam"] > 0 and r_hi["min_lam"] < 0:
            ms_stab_max = math.exp(brentq(lambda x: eval_pt(x)["min_lam"], math.log(1e11), math.log(1e14), xtol=1e-4))
        # Find exact lower Super-K cutoff if low edge fails Super-K
        ms_sk_min = None
        r_low = eval_pt(math.log(1e3))
        if r_low and r_low["M_GUT"] is not None:
            tp_low = tau_p_all(r_low["M_GUT"], r_low["aG_inv"], A_R=2.5)["nath"]
            if tp_low < SUPER_K_EP and r_lo and r_lo["M_GUT"] is not None:
                tp_11 = tau_p_all(r_lo["M_GUT"], r_lo["aG_inv"], A_R=2.5)["nath"]
                if tp_11 >= SUPER_K_EP:
                    ms_sk_min = math.exp(brentq(
                        lambda x: math.log(tau_p_all(eval_pt(x)["M_GUT"], eval_pt(x)["aG_inv"], A_R=2.5)["nath"] / SUPER_K_EP),
                        math.log(1e3), math.log(1e11), xtol=1e-4
                    ))
        refined_t3[f"{model_key}_n{n_sig}"] = {
            "M_Sigma_SK_min_GeV": ms_sk_min,
            "M_Sigma_stab_max_GeV": ms_stab_max,
            "Type3_lepto_compatible": (ms_stab_max is not None and ms_stab_max >= TYPE3_LEPTO_FLOOR and (ms_sk_min is None or ms_sk_min <= ms_stab_max)),
        }
        print(f"  REFINED {model_key:14s} n_Sig={n_sig}: SK_min={ms_sk_min}, stab_max={ms_stab_max}")

    # Comparative Type-II scalar triplet S_C(1,3,1) control (gauge shift only, zero new portal):
    t2_ctrl_c1 = solve_common_scale_c1(extra_ths=[(1e10, 0, 0, 3, Fraction(1), "S_C")])
    t2_ctrl_c2 = solve_c2(M6=3000.0, extra_ths=[(1e10, 0, 0, 3, Fraction(1), "S_C")])
    type3_results["refined_boundaries"] = refined_t3
    type3_results["type2_scalar_control_M1e10"] = {
        "C1_common": {
            "M_common": t2_ctrl_c1["M_common"] if t2_ctrl_c1 else None,
            "M_GUT": t2_ctrl_c1["M_GUT"] if t2_ctrl_c1 else None,
            "tau_p_Nath_25": tau_p_all(t2_ctrl_c1["M_GUT"], t2_ctrl_c1["aG_inv"], A_R=2.5)["nath"] if t2_ctrl_c1 else None,
            "min_lam": t2_ctrl_c1["min_lam"] if t2_ctrl_c1 else None,
        },
        "C2_3TeV": {
            "M5": t2_ctrl_c2["M5"] if t2_ctrl_c2 else None,
            "M_GUT": t2_ctrl_c2["M_GUT"] if t2_ctrl_c2 else None,
            "tau_p_Nath_25": tau_p_all(t2_ctrl_c2["M_GUT"], t2_ctrl_c2["aG_inv"], A_R=2.5)["nath"] if t2_ctrl_c2 else None,
            "min_lam": t2_ctrl_c2["min_lam"] if t2_ctrl_c2 else None,
        },
    }
    out["type3_seesaw"] = type3_results

    # === STEP 4: HYPER-K / DUNE / FCC-hh FALSIFIABILITY ATLAS + THRESHOLD BANDS ===
    print("\n=== STEP 4: HYPER-K / DUNE / FCC-hh FALSIFIABILITY ATLAS & THRESHOLD BANDS ===")
    # A. Parametric PDG ±1σ & ±2σ box on (alpha_s, m_t, m_h) for C1_common, C1_split_3TeV, C2_3TeV
    atlas = {}
    for label, solver in [
        ("C1_common", lambda mt, mh, asv: solve_common_scale_c1(mt=mt, mh=mh, as_mz=asv)),
        ("C1_split_3TeV", lambda mt, mh, asv: solve_split_c1(M8=3000.0, mt=mt, mh=mh, as_mz=asv)),
        ("C2_3TeV", lambda mt, mh, asv: solve_c2(M6=3000.0, mt=mt, mh=mh, as_mz=asv)),
    ]:
        # Evaluate 1-sigma and 2-sigma corners of (alpha_s, m_t) + central m_h ± 1σ
        box1, box2 = [], []
        for s_as in [-1, 0, 1]:
            for s_mt in [-1, 0, 1]:
                r = solver(MT0 + s_mt * SMT, MH0, AS0 + s_as * SAS)
                if r and r["M_GUT"]:
                    tp25 = tau_p_all(r["M_GUT"], r["aG_inv"], A_R=2.5)
                    tp30 = tau_p_all(r["M_GUT"], r["aG_inv"], A_R=3.0)
                    box1.append((r, tp25, tp30))
        for s_as in [-2, 2]:
            for s_mt in [-2, 2]:
                r = solver(MT0 + s_mt * SMT, MH0, AS0 + s_as * SAS)
                if r and r["M_GUT"]:
                    tp25 = tau_p_all(r["M_GUT"], r["aG_inv"], A_R=2.5)
                    tp30 = tau_p_all(r["M_GUT"], r["aG_inv"], A_R=3.0)
                    box2.append((r, tp25, tp30))
        box2_all = box1 + box2

        central = solver(MT0, MH0, AS0)
        c_tp25 = tau_p_all(central["M_GUT"], central["aG_inv"], A_R=2.5)
        c_tp30 = tau_p_all(central["M_GUT"], central["aG_inv"], A_R=3.0)

        # B. Exact 1-loop GUT threshold uncertainty band:
        # In minimal SU(5), color-triplet Higgs T=(3,1,-1/3) and adjoint Sigma_8=(8,1,0), Sigma_3=(1,3,0)
        # split around M_GUT with ratio R in [1/5, 5] (and conservative [1/2, 2]).
        # Exact Weinberg-Hall 1-loop matching shifts:
        #   Delta_1 = (b1 - b2) -> delta ln(M_GUT) = (1 / (b1 - b2)) * [ (1/12) ln(M_3/M_X) ... ]
        # Standard Hall (1981) / Murayama-Pierce (hep-ph/0108104) SU(5) gauge-threshold shift:
        #   ln(M_X / M_GUT^0) = -(1/12) * [ 2 ln(M_8/M_X) + 3 ln(M_3/M_X) - 5 ln(M_T/M_X) ] / (b_1 - b_2)_UV ...
        # More cleanly and model-independently (using exact 1-loop Weinberg matching delta(1/alpha_i) = (1/(2pi)) * lambda_i):
        #   For M_X = M_GUT * exp(delta_ln_MX), an O(1) GUT threshold matching uncertainty of
        #   delta(1/alpha_GUT) in [-0.5, +0.5] (equivalently M_heavy / M_X in [1/2, 2] for SU(5) Sigma_3/Sigma_8/T)
        #   shifts M_GUT by factor 10^{±delta_log10_MX}.
        # Compute exact SU(5) Weinberg-Hall 1-loop formula using model's exact UV (b1, b2, b3):
        #   3*(1/a2 - 1/a3) - 2*(1/a1 - 1/a2) eliminates M_T in minimal SU(5) and isolates M_X^2 * M_Sigma!
        #   In particular, for arbitrary GUT heavy spectrum with mass ratios M_i/M_X in [1/R, R]:
        #   SU(5) adjoint Sigma=(8,1,0)+(1,3,0) + Higgs triplet T=(3,1,-1/3):
        #     lambda_1 = (1/15) ln(M_T/M_X) - 5/3  (constant finite parts cancel in differences up to 5/12pi)
        #     lambda_2 = (1/3) ln(M_3/M_X) - 1
        #     lambda_3 = (1/2) ln(M_8/M_X) + (1/6) ln(M_T/M_X) - 3/2
        #   Wait: exact Weinberg (1980) 1-loop matching for real scalars S_R(8,1,0) [db3=1/2], S_R(1,3,0) [db2=1/3],
        #   complex scalar T=(3,1,-1/3) [db1=1/15, db3=1/6], gauge X,Y [db=(-35/6, -7/2, -7/3)? -> constant C_i = (5,3,2)/12pi]:
        #   With Delta(1/alpha_i(M_X)) = - (db_i^(h)/(2pi)) ln(M_h / M_X) + C_i/(12pi):
        #   Let's compute the exact UV (b1, b2, b3) of each champion and evaluate exact linear shift in ln(M_X) for
        #   M_3, M_8, M_T in [M_X/R, R*M_X] for R = 2 and R = 5!
        if label.startswith("C1"):
            ths_uv = [(1.0, 1, 1, 1, Fraction(0), "S_R"), (1.0, 1, 0, 2, Fraction(1, 6), "F_VL")]
        else:
            ths_uv = [(1.0, 0, 2, 1, Fraction(2, 3), "F_VL"), (1.0, 0, 0, 5, Fraction(0), "F_M")]
        b_uv = B1_SM.copy()
        for _, p, q, d2, Y, k in ths_uv:
            b_uv += np.array([float(x) for x in field_shifts(p, q, d2, Y, k)["db"]])

        # Exact linear sensitivity of M_X (defined by alpha_1(M_X) = alpha_2(M_X)) to heavy threshold logs
        #   1/a1(M_X) - 1/a2(M_X) = 0 => (b1 - b2)/(2pi) * delta_ln_MX = (1/(2pi)) * [ (1/15) ln(M_T/M_X) - (1/3) ln(M_3/M_X) ]
        # Wait: also X,Y constant term (5 - 3)/(12pi) = 1/(6pi) shifts M_X by exp(+1/(3*(b1-b2)))!
        # And demanding 3-way unification with alpha_3 uses (b1-b3) and (b2-b3); using the geometric mean M_X = (M12 M13 M23)^(1/3):
        #   delta_ln_M12 = [ (1/15) ln(M_T/M_X) - (1/3) ln(M_3/M_X) ] / (b1 - b2)
        #   delta_ln_M13 = [ -(1/10) ln(M_T/M_X) - (1/2) ln(M_8/M_X) ] / (b1 - b3)
        #   delta_ln_M23 = [ (1/3) ln(M_3/M_X) - (1/2) ln(M_8/M_X) - (1/6) ln(M_T/M_X) ] / (b2 - b3)
        # Note: standard SU(5) proton-decay scale is M_X = M_12 (or geometric mean); maximize/minimize over M_3, M_8, M_T in [1/R, R]!
        def thr_envelope(R):
            lnR = math.log(R)
            # Maximize |delta_ln_M12| and |delta_ln_Mgeom| over independent signs of ln(M_T/M_X), ln(M_3/M_X), ln(M_8/M_X) in [-lnR, +lnR]
            b12, b13, b23 = b_uv[0] - b_uv[1], b_uv[0] - b_uv[2], b_uv[1] - b_uv[2]
            cT_12, c3_12 = (1.0 / 15.0) / b12, -(1.0 / 3.0) / b12
            max_dln_12 = (abs(cT_12) + abs(c3_12)) * lnR
            # Geometric mean average coefficients:
            cT_g = ((1.0 / 15.0) / b12 - (1.0 / 10.0) / b13 - (1.0 / 6.0) / b23) / 3.0
            c3_g = (-(1.0 / 3.0) / b12 + (1.0 / 3.0) / b23) / 3.0
            c8_g = (-(1.0 / 2.0) / b13 - (1.0 / 2.0) / b23) / 3.0
            max_dln_g = (abs(cT_g) + abs(c3_g) + abs(c8_g)) * lnR
            fac_MX = math.exp(max(max_dln_12, max_dln_g))
            # tau_p scales as M_X^4!
            return {
                "R_split": R,
                "max_dln_M12": max_dln_12,
                "max_dln_Mgeom": max_dln_g,
                "M_X_factor": fac_MX,
                "tau_p_factor": fac_MX ** 4,
                "tau_p_Nath_AR25_band": [c_tp25["nath"] / (fac_MX ** 4), c_tp25["nath"] * (fac_MX ** 4)],
                "tau_p_Yoo22_AR25_band": [c_tp25["yoo22"] / (fac_MX ** 4), c_tp25["yoo22"] * (fac_MX ** 4)],
            }

        thr_R2 = thr_envelope(2.0)
        thr_R5 = thr_envelope(5.0)

        # C. Full combined falsifiability envelope (PDG ±1σ + A_R in [2.5,3.0] + Lattice Nath/Aoki17/Yoo22 + GUT thr R=2)
        all_tp_1sig_low = min(min(tp30["nath"], tp30["aoki17"], tp30["yoo22"]) for _, _, tp30 in box1)
        all_tp_1sig_high = max(max(tp25["nath"], tp25["aoki17"], tp25["yoo22"]) for _, tp25, _ in box1)
        all_tp_2sig_low = min(min(tp30["nath"], tp30["aoki17"], tp30["yoo22"]) for _, _, tp30 in box2_all)
        all_tp_2sig_high = max(max(tp25["nath"], tp25["aoki17"], tp25["yoo22"]) for _, tp25, _ in box2_all)

        # Collider masses
        if label == "C1_common":
            m_col_1sig = [min(r["M_common"] for r, _, _ in box1), max(r["M_common"] for r, _, _ in box1)]
            m_col_2sig = [min(r["M_common"] for r, _, _ in box2_all), max(r["M_common"] for r, _, _ in box2_all)]
        elif label == "C1_split_3TeV":
            m_col_1sig = [3000.0, max(r["MQ"] for r, _, _ in box1)]
            m_col_2sig = [3000.0, max(r["MQ"] for r, _, _ in box2_all)]
        else:
            m_col_1sig = [3000.0, 3000.0]
            m_col_2sig = [3000.0, 3000.0]

        atlas[label] = {
            "b_uv": b_uv.tolist(),
            "central": {
                "M_GUT": central["M_GUT"], "aG_inv": central["aG_inv"],
                "min_lam": central["min_lam"],
                "tau_p_AR25": c_tp25, "tau_p_AR30": c_tp30,
                "M_common": central.get("M_common"), "MQ": central.get("MQ"), "M5": central.get("M5"),
            },
            "pdg_1sig_box": {
                "M_GUT_range": [min(r["M_GUT"] for r, _, _ in box1), max(r["M_GUT"] for r, _, _ in box1)],
                "min_lam_range": [min(r["min_lam"] for r, _, _ in box1), max(r["min_lam"] for r, _, _ in box1)],
                "tau_p_Nath_AR25_range": [min(t25["nath"] for _, t25, _ in box1), max(t25["nath"] for _, t25, _ in box1)],
                "tau_p_Yoo22_AR25_range": [min(t25["yoo22"] for _, t25, _ in box1), max(t25["yoo22"] for _, t25, _ in box1)],
                "tau_p_full_hadronic_AR_range": [all_tp_1sig_low, all_tp_1sig_high],
                "colored_mass_GeV_range": m_col_1sig,
            },
            "pdg_2sig_box": {
                "M_GUT_range": [min(r["M_GUT"] for r, _, _ in box2_all), max(r["M_GUT"] for r, _, _ in box2_all)],
                "min_lam_range": [min(r["min_lam"] for r, _, _ in box2_all), max(r["min_lam"] for r, _, _ in box2_all)],
                "tau_p_Nath_AR25_range": [min(t25["nath"] for _, t25, _ in box2_all), max(t25["nath"] for _, t25, _ in box2_all)],
                "tau_p_full_hadronic_AR_range": [all_tp_2sig_low, all_tp_2sig_high],
                "colored_mass_GeV_range": m_col_2sig,
            },
            "gut_threshold_R2": thr_R2,
            "gut_threshold_R5": thr_R5,
            "experimental_verdict": {
                "SuperK_2.4e34_central_Nath25": c_tp25["nath"] >= SUPER_K_EP,
                "HyperK_10yr_7.8e34_probes_central_Nath25": c_tp25["nath"] <= HYPER_K_10YR,
                "HyperK_20yr_1.3e35_probes_central_Nath25": c_tp25["nath"] <= HYPER_K_20YR,
                "HyperK_20yr_probes_central_Yoo22_25": c_tp25["yoo22"] <= HYPER_K_20YR,
                "HyperK_20yr_probes_1sig_full_low": all_tp_1sig_low <= HYPER_K_20YR,
                "FCC_hh_15TeV_probes_lightest_colored": m_col_1sig[0] <= FCC_HH_VLQ_EXCL,
                "HL_LHC_4TeV_probes_lightest_colored": m_col_1sig[0] <= HL_LHC_COLORED_EXCL,
            },
        }
        print(f"  {label:14s}:")
        print(f"    Central tau_p(2.5): Nath={c_tp25['nath']:.2e} | Aoki17={c_tp25['aoki17']:.2e} | Yoo22={c_tp25['yoo22']:.2e} yr")
        print(f"    PDG ±1σ Nath(2.5): [{atlas[label]['pdg_1sig_box']['tau_p_Nath_AR25_range'][0]:.2e}, {atlas[label]['pdg_1sig_box']['tau_p_Nath_AR25_range'][1]:.2e}] yr | Full hadr+AR: [{all_tp_1sig_low:.2e}, {all_tp_1sig_high:.2e}] yr")
        print(f"    GUT Thr R=2 factor: M_X ×{thr_R2['M_X_factor']:.3f}, tau_p ×{thr_R2['tau_p_factor']:.2f} | R=5: M_X ×{thr_R5['M_X_factor']:.3f}, tau_p ×{thr_R5['tau_p_factor']:.2f}")
        print(f"    Verdict: {atlas[label]['experimental_verdict']}")

    # D. Full C1 Split Curve M8 in [3 TeV, 37.2 TeV]: exact complementarity between FCC-hh and Hyper-K!
    c1_split_curve = []
    for M8 in [3e3, 5e3, 8e3, 10e3, 15e3, 20e3, 30e3, c1_ctrl["M_common"]]:
        r = solve_split_c1(M8=M8)
        tp25 = tau_p_all(r["M_GUT"], r["aG_inv"], A_R=2.5)
        c1_split_curve.append({
            "M8_TeV": M8 / 1e3, "MQ_TeV": r["MQ"] / 1e3,
            "M_GUT": r["M_GUT"], "aG_inv": r["aG_inv"],
            "tau_p_Nath_25": tp25["nath"], "tau_p_Yoo22_25": tp25["yoo22"],
            "min_lam": r["min_lam"],
        })
    atlas["C1_split_trajectory"] = c1_split_curve
    print("\n  C1 Split Trajectory (M8 -> MQ, M_GUT, tau_p, min_lam):")
    for pt in c1_split_curve:
        print(f"    M8={pt['M8_TeV']:5.1f} TeV -> MQ={pt['MQ_TeV']:6.2f} TeV | M_GUT={pt['M_GUT']:.3e} | tau_p(Nath25)={pt['tau_p_Nath_25']:.2e} yr | min_lam={pt['min_lam']:+.5f}")

    # E. C2 Trajectory M6 in [3 TeV, 20 TeV]: exact FCC-hh vs Super-K/Hyper-K crossover!
    c2_curve = []
    for M6 in [3e3, 4e3, 5e3, 8e3, 10e3, 15e3, 20e3]:
        r = solve_c2(M6=M6)
        tp25 = tau_p_all(r["M_GUT"], r["aG_inv"], A_R=2.5)
        c2_curve.append({
            "M6_TeV": M6 / 1e3, "M5_GeV": r["M5"],
            "M_GUT": r["M_GUT"], "aG_inv": r["aG_inv"],
            "tau_p_Nath_25": tp25["nath"], "tau_p_Yoo22_25": tp25["yoo22"],
            "min_lam": r["min_lam"],
            "SuperK_ok": tp25["nath"] >= SUPER_K_EP,
            "HyperK_20yr_probes": tp25["nath"] <= HYPER_K_20YR,
        })
    atlas["C2_M6_trajectory"] = c2_curve
    print("\n  C2 Trajectory (M6 -> M5, M_GUT, tau_p, min_lam):")
    for pt in c2_curve:
        print(f"    M6={pt['M6_TeV']:5.1f} TeV -> M5={pt['M5_GeV']:.3e} GeV | M_GUT={pt['M_GUT']:.3e} | tau_p(Nath25)={pt['tau_p_Nath_25']:.2e} yr (SK:{pt['SuperK_ok']}, HK20:{pt['HyperK_20yr_probes']}) | min_lam={pt['min_lam']:+.5f}")

    out["falsifiability_atlas"] = atlas

    out_path = OUT_DIR / "m8_atlas_results.json"
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print(f"\nSaved {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
