# Minimal Anomaly-Free Gauge Unification, Type-I/III Seesaw Dichotomy, and Hyper-K / DUNE / FCC-hh Falsifiability Atlas (`DOI-67`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25071142.svg)](https://doi.org/10.5281/zenodo.25071142)
[![Live Atlas](https://img.shields.io/badge/Live_Atlas-GitHub_Pages-38bdf8?style=flat)](https://jrobert1430-cyber.github.io/minimal-unification-seesaw-atlas/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean_4.36.0-19%2F19_theorems_%C2%B7_0_sorry-4ade80?style=flat)](M8_G3_Unification.lean)

> [!IMPORTANT]
> **Plain-English Bottom Line:** Adding Type-III seesaw triplets $\Sigma \sim F_M(1,3,0)$ destabilizes the Higgs quartic at **5× the Type-I rate** ($\Delta\beta_\lambda^{(1)} = -40 M_\Sigma^2 m_\nu^2 / v^4$) and splits minimal two-multiplet non-SUSY unification in two: **Champion C1** (`S_R(8,1,0) + F_VL(3,2,1/6)`) is **100% killed** (`0/7`) for all $n_\Sigma \in \{1,2,3\}$, whereas **Champion C2** (`F_VL(6bar,1,2/3) + F_M(1,5,0)`) survives **all** $n_\Sigma \in \{1,2,3\}$ up to $M_\Sigma^{\max} = 1.615\text{–}1.644 \times 10^{14}\,\mathrm{GeV}$ and isolates the standalone boundary twin **`C2-3Sigma`** ($M_\Sigma = 25.970\,\mathrm{TeV}$, $\tau_p = 3.508 \times 10^{34}\,\mathrm{yr}$, $\min\lambda = +0.01698$). Across all PDG $\pm 1\sigma$ and two-loop $R=2,5$ GUT threshold bands, C2 is trapped in $M_6 \in [3.0, 5.34]\,\mathrm{TeV}$ (Nath $A_R=2.5$) with **100% of its parameter space below Hyper-K 10 yr ($7.8 \times 10^{34}\,\mathrm{yr}$)**.

![Overview](figures/overview.svg)

**Provenance:** Autonomous AI Research Agents (Heuristic Guidance & Curation: Josh Roberts — no human authorship of derivations, proofs, code, or prose; not yet human peer-reviewed)  
**Zenodo Archive:** Concept DOI [`10.5281/zenodo.25071142`](https://doi.org/10.5281/zenodo.25071142) · `v1.0.0` DOI [`10.5281/zenodo.25071143`](https://zenodo.org/records/25071143)  
**Interactive Summary:** [GitHub Pages Atlas](https://jrobert1430-cyber.github.io/minimal-unification-seesaw-atlas/)  
**Date:** 2026-12-10  
**License:** Dual `Apache-2.0` (code, verification scripts, Lean 4 proofs) + `CC-BY-4.0` (manuscript & audit prose)

Complete, self-contained journal-ready LaTeX manuscript (`paper/main.pdf`), exact SymPy Machacek–Vaughn tensor verifier and SciPy two-loop RGE engine (`verify/`), independent Blind-Critic sign-off (`audit/CRITIC_M8_SIGNOFF.md`, `0 P0 / 0 P1 / 0 P2`), and standalone zero-Mathlib **Lean 4.36.0** formal proof archive (`M8_G3_Unification.lean`, `1,342` LOC, `19/19` public theorems, `0 sorry`, `0` warnings) establishing the complete two-loop seesaw stability and experimental falsifiability atlas for minimal two-multiplet anomaly-free non-supersymmetric completions of the Standard Model.

---

## Register A — Plain-English Summary & Reviewer "So What?" Gate

### What breaks without this result?
In the pure Standard Model (PDG 2024 inputs: $m_t = 172.57\,\mathrm{GeV}$, $m_h = 125.20\,\mathrm{GeV}$, $\alpha_s(M_Z) = 0.1180$, $M_W = 80.3692\,\mathrm{GeV}$), two independent structural failures occur well below the Planck scale: (1) the three gauge couplings $(\alpha_1^{-1}, \alpha_2^{-1}, \alpha_3^{-1})$ fail to meet at a single unification point, and (2) the Higgs quartic coupling turns negative ($\min\lambda = -0.011293$, a $-6.00\sigma$ instability relative to $m_t^* = 170.829\,\mathrm{GeV}$). Two minimal 2-multiplet anomaly-free non-supersymmetric extensions — **Champion C1** (`S_R(8,1,0) + F_VL(3,2,1/6)`) and **Champion C2** (`F_VL(6bar,1,2/3) + F_M(1,5,0)`) — simultaneously achieve exact two-loop gauge unification and electroweak vacuum stability ($\min\lambda > 0$). Without neutrino mass generation, however, neither model accounts for active neutrino oscillations ($m_\nu \sim 0.05\,\mathrm{eV}$), leaving open whether embedding Type-I, Type-II, or Type-III seesaw sectors destabilizes the Higgs vacuum, destroys unification, or pushes proton decay $\tau(p \to e^+\pi^0)$ below Super-Kamiokande ($2.4\times 10^{34}\,\mathrm{yr}$) or out of reach of Hyper-Kamiokande ($7.8\times 10^{34}\,\mathrm{yr}$ at 10 yr; $1.3\times 10^{35}\,\mathrm{yr}$ at 20 yr).

### Concrete Toy Example
Adding a single Type-III Majorana triplet $\Sigma \sim F_M(1,3,0)$ to the Standard Model produces a one-loop Higgs-quartic Yukawa destabilization $\Delta\beta_\lambda^{(1)}(y^4) = -40 M_\Sigma^2 m_\nu^2 / v^4$, which is **identically 5× steeper** than Type-I right-handed neutrinos ($-8 M_N^2 m_\nu^2 / v^4$) regardless of whether the triplet coupling uses Pauli ($\tau^a$) or half-Pauli ($\tau^a/2$) normalization. When combined with two-loop gauge unification, this triggers a **sharp C1-vs-C2 structural dichotomy**:
- On **Champion C1** (`C1_common` and `C1_split_3TeV`), Type-III seesaw is **100% killed for all** $n_\Sigma \in \{1,2,3\}$ (`0/7` grid survival each).
- On **Champion C2**, the exact 5:1 $SU(2)$-index trade-off $(M_5 / M_5^{(0)})^5 \approx (M_{\rm GUT} / M_\Sigma)^{n_\Sigma}$ preserves exact two-loop unification for **all** $n_\Sigma \in \{1,2,3\}$: on the standard single-crossing Branch 0 for Hybrid $n_\Sigma = 1$ ($M_\Sigma \in [1\,\mathrm{TeV}, 1.6436\times 10^{14}\,\mathrm{GeV}]$), and via an **inverted-slope Branch-1 double crossing** ($b_1 - b_2 = (41 - 20 n_\Sigma)/15$ flipped negative by two-loop $\Delta B_{22}(1,5,0) = 560/3$ at $n_\Sigma = 2$ and already $-19/15$ at $n_\Sigma = 3$) for pure Type-III $n_\Sigma = 2$ (`7/7`: $[1\,\mathrm{TeV}, 1.6324\times 10^{14}\,\mathrm{GeV}]$) and $n_\Sigma = 3$ (`6/7`: $[25.970\,\mathrm{TeV}, 1.6149\times 10^{14}\,\mathrm{GeV}]$).
- At the exact $M_5 \to M_{\rm GUT}$ decoupling boundary of the $n_\Sigma = 3$ branch, the quintuplet drops out completely, isolating the constructive standalone twin **`C2-3Sigma`** (`F_VL(6bar,1,2/3) @ 3 TeV + 3 x F_M(1,3,0)`) at $M_\Sigma = 25.970\,\mathrm{TeV}$ (FCC-hh range), $M_{\rm GUT} = 6.6267\times 10^{15}\,\mathrm{GeV}$, $\tau_p(\mathrm{Nath}\ A_R=2.5) = 3.508\times 10^{34}\,\mathrm{yr}$ (inside Hyper-K 10-year reach), and **stronger** Higgs stability ($\min\lambda = +0.01698$ vs. $+0.01286$ in C2).

### What theorists and experimentalists can now decide directly
1. **Complete Experimental Falsifiability of C2 (and `C2-3Sigma`):** Raising the color-sextet mass $M_6$ in Champion C2 *monotonically lowers* $M_{\rm GUT}$ and $\tau_p$ (`3 TeV -> 3.49e34 yr`, `5 TeV -> 2.50e34 yr`, `8 TeV -> 1.85e34 yr < Super-K`), trapping C2 inside a **hard bounded window** $M_6 \in [3.0, 5.34]\,\mathrm{TeV}$ (Nath $A_R=2.5$; `3.05 TeV` at $A_R=3.0$, `7.40 TeV` Aoki17, `12.13 TeV` Yoo22) whose entire PDG $\pm 1\sigma$ (`[2.89, 4.21]e34 yr`) and two-loop re-solved $R=2,5$ GUT threshold bands (`[2.37, 5.13]e34 yr`) lie **100% below Hyper-K 10 yr** (`7.8e34 yr`). HL-LHC + Hyper-K 10 yr + FCC-hh will decisively prove or falsify C2 and `C2-3Sigma`.
2. **Sharp C1-vs-C2 Seesaw Selection Rule:** Type-I seesaw (`3 x F_M(1,1,0)`) preserves unification identically ($\Delta b = \Delta B = 0$) and provides **`+4.94` to `+5.64` decades** of vacuum-stable headroom above the Davidson–Ibarra thermal leptogenesis floor ($10^9\,\mathrm{GeV}$) across all C1 and C2 variants. Type-III seesaw ($n_\Sigma \in \{1,2,3\}$) is **100% killed** on C1, whereas C2 survives all $n_\Sigma \in \{1,2,3\}$ up to $M_\Sigma^{\max} = 1.644 / 1.632 / 1.615\times 10^{14}\,\mathrm{GeV}$ (`+4.00` to `+4.01` decades above Type-III leptogenesis $1.6\times 10^{10}\,\mathrm{GeV}$). Type-II scalar triplets (`S_C(1,3,1)` at $10^{10}\,\mathrm{GeV}$) fail Super-K on both C1 (`3.76e32 yr`) and C2 (`1.24e33 yr`).
3. **Explicit Scope Boundaries:** Proton-decay ceilings assume standard minimal $SU(5)$ $X,Y$-boson dimension-6 gauge mediation without fine-tuned flavor-mixing suppressions or $R > 5$ split GUT multiplets; vacuum-stability ceilings assume tree-level seesaw matching without additional scalar portals.

---

## Register B — Exact Verified Specification & Certified Receipts

- **Lean 4.36.0 Kernel Archive:** [`M8_G3_Unification.lean`](M8_G3_Unification.lean) (`1,342` LOC, `19/19` public theorems including `m8_non_vacuity_witness`, `0 sorry`, `0` warnings, `0` Mathlib dependencies, standard axioms `[propext, Classical.choice, Quot.sound]` only, exact SHA-256 `e3ac7676a687d598843f140ac77492a4990f7ca2c3fdfcef3a79a3d3a2aa141f`).
- **Symbolic & Two-Loop Numerical Verification (`verify/`):**
  - [`verify/verify_mv_rges.py`](verify/verify_mv_rges.py) — Exact SymPy derivation and SM control verification of Machacek–Vaughn I/II/III tensor contractions for SM $(t,b,\tau)$, Type-I $N_R$, and Type-III $\Sigma_R$ (proving exact convention invariance between Pauli $\tau^a$ and half-Pauli $\tau^a/2$ normalizations and the $5\times$ quartic destabilization ratio).
  - [`verify/m8_seesaw_atlas.py`](verify/m8_seesaw_atlas.py) & [`verify/m8_complete_atlas.py`](verify/m8_complete_atlas.py) — Unified multi-branch two-loop SM + BSM + Type-I/II/III seesaw RGE solver writing [`verify/m8_atlas_results.json`](verify/m8_atlas_results.json) (`ALL_CONTROLS_PASSED = True`, `11/11` mandatory controls passing).
  - Residual 2-loop Type-III Yukawa scheme sensitivity across `{MV III +16, collinear -40, 1L-yuk}` is explicitly bounded at $\le 0.75\%$ (`1.6436e14` vs. `1.6357e14` [`0.48%`] vs. `1.6312e14` [`0.75%`]).
- **Blind-Critic Audit & Manuscript (`audit/`, `paper/`):**
  - [`audit/CRITIC_M8_SIGNOFF.md`](audit/CRITIC_M8_SIGNOFF.md) — Independent Post-Hotpatch Blind-Critic Sign-Off (`CERTIFIED`, `0 P0 / 0 P1 / 0 P2`, all 6 findings from Pass 1 closed).
  - [`audit/REPORT_M8.md`](audit/REPORT_M8.md) — Complete certified technical dossier.
  - [`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib), [`paper/main.pdf`](paper/main.pdf) — Journal-ready manuscript compiled cleanly with `pdflatex` + `bibtex` (`0` errors, `0` undefined references/citations).

### Summary Table of Certified Benchmarks

| Benchmark Model | Mass Spectrum | $M_{\rm GUT}$ (GeV) | $\alpha_{\rm GUT}^{-1}$ | $\min\lambda$ ($m_t^*$, GeV) | $\tau_p$ Nath / Aoki17 / Yoo22 ($A_R=2.5$, yr) | Experimental Verdict |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **Pure SM** (PDG 2024) | — | No unif. | — | `-0.011293` (`170.829`) | — | $-6.00\sigma$ metastable |
| **`C1_common`** | $M = 36.937\,\mathrm{TeV}$ | `1.4400e16` | `36.978` | `+0.001151` (`172.763`) | `1.37e36 / 1.69e36 / 2.31e36` | Safe from HK 20 yr; above FCC-hh |
| **`C1_split_3TeV`** | $M_8=3.0, M_Q=18.013\,\mathrm{TeV}$ | `1.8878e16` | `36.775` | `+0.003656` (`173.193`) | `4.00e36 / 4.93e36 / 6.74e36` | HL-LHC + FCC-hh probe $S_R, F_{\rm VL}$ |
| **`C2_3TeV`** | $M_6=3.0\,\mathrm{TeV}, M_5=1.388\times 10^9\,\mathrm{GeV}$ | `6.6177e15` | `27.966` | `+0.012861` (`174.922`) | `3.49e34 / 4.30e34 / 5.89e34` | **100% inside HK 10 yr + HL-LHC/FCC-hh** |
| **`C2-3Sigma`** | $M_6=3.0, M_\Sigma=25.970\,\mathrm{TeV}$ | `6.6267e15` | `27.961` | `+0.016977` | `3.51e34 / — / 5.92e34` | **Simultaneous HK 10 yr + FCC-hh** |

---

## Repository Layout

- `Makefile` — One-command verification and manuscript build (`make all`, `verify-lean`, `verify-py`, `paper`, `clean`).
- `M8_G3_Unification.lean` — Standalone zero-Mathlib Lean 4.36.0 proof archive (`19/19` theorems).
- `lean-toolchain`, `lakefile.toml` — Pinned Lean `v4.36.0` toolchain and Lake build descriptor.
- `verify/` — Exact SymPy Machacek–Vaughn verifier (`verify_mv_rges.py`), two-loop seesaw & atlas solvers (`m8_seesaw_atlas.py`, `m8_complete_atlas.py`), certified output (`m8_atlas_results.json`), and `verification_receipt.json`.
- `audit/` — Independent Blind-Critic sign-off (`CRITIC_M8_SIGNOFF.md`) and technical dossier (`REPORT_M8.md`).
- `paper/` — Journal-ready LaTeX manuscript (`main.tex`), verified bibliography (`references.bib`), and compiled PDF (`main.pdf`).
- `figures/`, `docs/` — Dark-mode overview SVG (`figures/overview.svg`, `docs/overview.svg`) and GitHub Pages landing page (`docs/index.html`).
- `CITATION.cff`, `.zenodo.json`, `LICENSE` — Citation metadata, Zenodo descriptor, and dual Apache-2.0 / CC-BY-4.0 license.

---

## Assumptions, Verification & How to Challenge / Reproduce

### Key Assumptions & Falsification Hooks
- **Minimal $SU(5)$ gauge-mediated proton decay:** $\tau_p$ bounds assume $X,Y$-boson dimension-6 mediation with renormalization factor $A_R = 2.5$ (and sensitivity checked at $A_R = 3.0$) and no fine-tuned $V_{UD}$ flavor-mixing cancellations or GUT-scale threshold splittings beyond $R \in [1/5, 5]$.
- **Tree-level seesaw matching:** Vacuum-stability ceilings assume pure minimal seesaw Yukawa matching without extra scalar portals (`S_C(1,3,1)` at $10^{10}\,\mathrm{GeV}$ already fails Super-K on both C1 and C2).
- **2-loop Type-III Yukawa collinearity:** All $g^4 y_\Sigma^2$ and $g^2 y_\Sigma^4$ terms are fixed against Machacek–Vaughn III (`verify/verify_mv_rges.py`); residual scheme sensitivity across `{MV III +16, collinear -40, 1L-yuk}` is bounded at $\le 0.75\%$.
- **How to falsify:** (1) Hyper-K 10 yr null result ($> 7.8 \times 10^{34}\,\mathrm{yr}$) combined with HL-LHC / FCC-hh exclusion of $F_{\rm VL}(\bar 6,1,2/3)$ in $[3.0, 5.34]\,\mathrm{TeV}$ (or $F_M(1,3,0)$ at $25.970\,\mathrm{TeV}$) rules out C2 and `C2-3Sigma`; (2) inspect [`audit/CRITIC_M8_SIGNOFF.md`](audit/CRITIC_M8_SIGNOFF.md) and re-run the independent solvers below.

### One-Command Reproduction

Run the entire end-to-end verification and manuscript pipeline (Lean 4.36.0 kernel proof check, SymPy + SciPy two-loop numerical verification suite, and `pdflatex` + `bibtex` manuscript build):

```bash
make all
```

Or run individual stages directly:

```bash
lake build         # Build M8_G3_Unification via pinned leanprover/lean4:v4.36.0
make verify-lean   # Direct Lean 4.36.0 kernel check (exit 0, 0 sorry, 0 warnings)
make verify-py     # SymPy Machacek-Vaughn tensor checks + SciPy 2-loop atlas (11/11 controls PASS)
make paper         # Compile paper/main.pdf with BibTeX
make clean         # Remove LaTeX auxiliary intermediates
```

Or invoke the Python verifiers directly without `make`:

```bash
python3 verify/verify_mv_rges.py
python3 verify/m8_complete_atlas.py
```
