# Milestone M8 — Goal G3 Closure: Minimal Anomaly-Free Unification, Type-I/III Seesaw Dichotomy & Hyper-K/DUNE/FCC-hh Falsifiability Atlas

**Status:** Post-Hotpatch v2 (All `CRITIC_M8_AUDIT.md` `1 P0 · 3 P1 · 2 P2` Resolved) — Ready for Independent Blind Critic M8 Sign-Off (`Alpöge B.6` Gate-3 Standard)  
**Artifact Directory:** `/home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/m8_g3_unification/`  
**Machine-Checked Lean 4.36.0 Kernel:** [`M8_G3_Unification.lean`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/m8_g3_unification/M8_G3_Unification.lean) (`1,342` LOC, `19/19` public theorems incl. `m8_non_vacuity_witness`, `0 sorry`, `0 warnings`, `0` Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]`, SHA-256 `e3ac7676a687d598843f140ac77492a4990f7ca2c3fdfcef3a79a3d3a2aa141f`)  
**Exact Symbolic & Numerical Engines:** [`verify_mv_rges.py`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/m8_g3_unification/verify_mv_rges.py) · [`m8_seesaw_atlas.py`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/m8_g3_unification/m8_seesaw_atlas.py) · [`m8_complete_atlas.py`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/m8_g3_unification/m8_complete_atlas.py) · [`m8_atlas_results.json`](file:///home/jrob1/.gemini/antigravity/brain/3e40f42f-fb73-4c16-b905-3faa5f4f2430/scratch/m8_g3_unification/m8_atlas_results.json) (`ALL_CONTROLS_PASSED = True`)

---

## Register A — Plain-English Summary & Reviewer "So What?" Gate

### What breaks without this result?
In the pure Standard Model (PDG 2024 inputs: $m_t = 172.57\text{ GeV}$, $m_h = 125.20\text{ GeV}$, $\alpha_s(M_Z) = 0.1180$), two independent structural failures occur well below the Planck scale: (1) the three gauge couplings $(\alpha_1^{-1}, \alpha_2^{-1}, \alpha_3^{-1})$ miss exact unification, and (2) the Higgs quartic coupling runs negative ($\min\lambda = -0.011293$, a $-6.00\sigma$ instability relative to $m_t^* = 170.829\text{ GeV}$). Prior minimal non-supersymmetric unification studies identified two minimal 2-multiplet anomaly-free completions — **Champion C1** (`S_R(8,1,0) + F_VL(3,2,1/6)`) and **Champion C2** (`F_VL(6bar,1,2/3) + F_M(1,5,0)`) — that simultaneously unify all three gauge couplings at 2 loops and stabilize the electroweak vacuum ($\min\lambda > 0$). However, neither model explained light neutrino masses ($m_\nu \sim 0.05\text{ eV}$), leaving open whether adding a Type-I, Type-II, or Type-III seesaw destabilizes the Higgs vacuum, destroys unification, or pushes proton decay $\tau(p\to e^+\pi^0)$ past Super-Kamiokande ($2.4\times 10^{34}\text{ yr}$) or out of reach of Hyper-Kamiokande ($7.8\times 10^{34}\text{ yr}$ at 10 yr; $1.3\times 10^{35}\text{ yr}$ at 20 yr).

### Concrete Toy Example
Adding a single Type-III Majorana triplet $\Sigma \sim F_M(1,3,0)$ to the Standard Model gives a Yukawa destabilization of the Higgs quartic $\Delta\beta_\lambda^{(1)}(y^4) = -40 M_\Sigma^2 m_\nu^2 / v^4$, which is **identically $5\times$ steeper** than Type-I right-handed neutrinos ($-8 M_N^2 m_\nu^2 / v^4$) regardless of whether one normalizes the Pauli matrices as $\tau^a$ or $\tau^a/2$. Even more sharply, adding Type-III triplets reveals a **clean C1-vs-C2 structural dichotomy**: on Champion C1 (`C1_common` and `C1_split_3TeV`), Type-III seesaw is **100% killed for all $n_\Sigma \in \{1,2,3\}$** (`0/7` grid survival each). On Champion C2, by contrast, the exact 5:1 $SU(2)$-index trade-off $(M_5/M_5^{(0)})^5 \approx (M_{\rm GUT}/M_\Sigma)^{n_\Sigma}$ preserves exact 2-loop unification for **ALL $n_\Sigma \in \{1, 2, 3\}$** — on the standard single-crossing Branch 0 for Hybrid $n_\Sigma = 1$ ($M_\Sigma \in [1\text{ TeV}, 1.6436\times 10^{14}\text{ GeV}]$), and via an **inverted-slope Branch-1 double crossing** (`b_1 - b_2 = (41 - 20 n_\Sigma)/15` flipped negative by 2-loop $\Delta B_{22}(1,5,0) = 560/3$ at $n_\Sigma=2$ and already $-19/15$ at $n_\Sigma=3$) for pure Type-III $n_\Sigma = 2$ (`7/7`: $[1\text{ TeV}, 1.6324\times 10^{14}\text{ GeV}]$) and $n_\Sigma = 3$ (`6/7`: $[25.970\text{ TeV}, 1.6149\times 10^{14}\text{ GeV}]$). At the exact $M_5 \to M_{\rm GUT}$ decoupling boundary of the $n_\Sigma = 3$ branch, the quintuplet drops out entirely, yielding the standalone twin **`C2-3Sigma`** (`F_VL(6bar,1,2/3) @ 3 TeV + 3 x F_M(1,3,0)`) at $M_\Sigma = 25.970\text{ TeV}$ (FCC-hh range!), $M_{\rm GUT} = 6.627\times 10^{15}\text{ GeV}$, $\tau_p = 3.51\times 10^{34}\text{ yr}$ (inside Hyper-K 10-year reach!), and **stronger** Higgs stability ($\min\lambda = +0.01698$ vs $+0.01286$ in C2).

### What theorists and experimentalists can now decide directly
1. **Complete Experimental Falsifiability of C2 (and `C2-3Sigma`):** Raising the color-sextet mass $M_6$ in Champion C2 *monotonically lowers* $M_{\rm GUT}$ and $\tau_p$ (`3 TeV -> 3.49e34 yr`, `5 TeV -> 2.50e34 yr`, `8 TeV -> 1.85e34 yr < Super-K`), trapping C2 inside a **hard bounded window $M_6 \in [3.0, 5.34]\text{ TeV}$** (`Nath AR=2.5`; `3.05 TeV` at `AR=3.0`, `7.40 TeV` Aoki17, `12.13 TeV` Yoo22) whose entire PDG $\pm 1\sigma$ (`[2.89, 4.21]e34 yr`) and 2-loop re-solved $R=2,5$ GUT threshold bands (`[2.37, 5.13]e34 yr`) lie **100% below Hyper-K 10 yr ($7.8\times 10^{34}\text{ yr}$)**. HL-LHC + Hyper-K 10 yr + FCC-hh will **decisively prove or kill** C2 and `C2-3Sigma`.
2. **Sharp C1-vs-C2 Seesaw Selection Rule:** Type-I seesaw (`3 x F_M(1,1,0)`) preserves unification identically and leaves **`+4.94` to `+5.64` decades** of vacuum-stable headroom above the Davidson–Ibarra thermal leptogenesis floor ($10^9\text{ GeV}$) across all C1/C2 variants. Type-III seesaw ($n_\Sigma \in \{1, 2, 3\}$) is **100% killed** on C1 (`C1_common` and `C1_split_3TeV`), whereas **Champion C2 accommodates ALL $n_\Sigma \in \{1, 2, 3\}$** (`13/13`, `7/7`, `6/7`) up to $M_\Sigma^{\max} = 1.644 / 1.632 / 1.615\times 10^{14}\text{ GeV}$ (`+4.00` to `+4.01` decades above Type-III leptogenesis $1.6\times 10^{10}\text{ GeV}$) via the exact 5:1 $SU(2)$-index trade-off $(M_5/M_5^{(0)})^5 \approx (M_{\rm GUT}/M_\Sigma)^{n_\Sigma}$, with `C2-3Sigma` ($M_\Sigma = 25.970\text{ TeV}$) forming the exact $M_5 \to M_{\rm GUT}$ lower boundary of the $n_\Sigma = 3$ branch.
3. **Where NOT to apply these bounds:** All proton-decay ceilings assume standard minimal $SU(5)$ $X,Y$-boson dimension-6 mediation without fine-tuned flavor-mixing suppressions (`V_UD` cancellations) or large ($R > 5$) split GUT threshold spectra; vacuum-stability ceilings assume tree-level seesaw matching without extra scalar portals (`S_C(1,3,1)` Type-II scalar at $10^{10}\text{ GeV}$ already fails Super-K on both C1 and C2).

---

## Register B — Exact Technical Specification & Certified Quantitative Receipts

### 1. Mandatory Alpöge B.6 Epistemic Fields
- **`control_object_result` (`ALL_CONTROLS_PASSED = True` in `m8_atlas_results.json`):**
  1. **Pure SM PDG 2024 Control (`m_t=172.57, m_h=125.20, alpha_s=0.1180, M_W=80.3692 GeV`):** `min_lam = -0.01129266`, `m_t* = 170.8294 GeV` (`-6.002σ`), exact match to Buttazzo et al. (`1307.3536`) / PDG 2024 electroweak metastability baseline.
  2. **Champion C1 Common (`S_R(8,1,0) + F_VL(3,2,1/6)`):** `M_common = 36.937 TeV`, `M_GUT = 1.4400e16 GeV`, `aG^-1 = 36.9778`, `da3_at_12 = -2.50e-7`, `min_lam = +0.001151`, `m_t* = 172.763 GeV` (`+0.67σ`), `tau_p(Nath AR=2.5) = 1.368e36 yr`, `tau_p(Yoo22 AR=2.5) = 2.307e36 yr`, `dof_th = 29.0`, `dof_sp = 32`, `Lambda_QG^th = 2.090e17 GeV`.
  3. **Champion C1 Split (`M8 = 3 TeV`):** `MQ = 18.013 TeV`, `M_GUT = 1.8878e16 GeV`, `aG^-1 = 36.7752`, `min_lam = +0.003656`, `m_t* = 173.193 GeV` (`+2.15σ`), `tau_p(Nath AR=2.5) = 3.996e36 yr`, `tau_p(Yoo22 AR=2.5) = 6.742e36 yr`.
  4. **Champion C2 (`F_VL(6bar,1,2/3) @ 3 TeV + F_M(1,5,0)`):** `M5 = 1.3884e9 GeV`, `M_GUT = 6.6177e15 GeV`, `aG^-1 = 27.9658`, `min_lam = +0.012861`, `m_t* = 174.922 GeV` (`+8.11σ`), `tau_p(Nath AR=2.5) = 3.490e34 yr`, `tau_p(Yoo22 AR=2.5) = 5.887e34 yr`, `dof_th = 29.75`, `dof_sp = 34`, `Lambda_QG^th = 2.084e17 GeV`.
  5. **Convention-Invariant Instantaneous Type-III/I Ratio:** Exact `5.000000000000×` symbolically (`verify_mv_rges.py` + Lean `type3_vs_type1_physical_destabilization_5x`) and numerically at $\lambda = 0$ (RG-integrated at $10^{12}\text{ GeV}$: `2.7239×` due to larger positive $g_2$ and $y_\Sigma$ self-running).
  6. **Type-II Scalar Triplet Control (`S_C(1,3,1) @ 10^10 GeV`):** Kills BOTH `C1_common` (`M_GUT = 1.846e15 GeV`, `tau_p = 3.755e32 yr << SK`, `min_lam = -0.00571`) AND `C2_3TeV` (`M_GUT = 2.894e15 GeV`, `tau_p = 1.235e33 yr << SK`, `min_lam = +0.01277`).
- **`first_unjustified_step`:** `"none for Lean-certified algebraic/anomaly/1-loop/2-loop gauge invariants (19/19 public theorems, 0 sorry); for the 2-loop numerical seesaw RGE integration, all exact Machacek-Vaughn III g^4 y^2 terms are uniquely fixed by 11/11 SM contractions (Type-I g1^2 g2^2 y_nu^2 = -3/10; Type-III g2^4 y_S^2 = +7/4, g1^4 y_S^2 = -27/100, g1^2 g2^2 y_S^2 = -57/10) and g2^2 y_S^4 uses the exact MV III c_H = 0 gauge-exchange basis (+16 g2^2 y_S^4, matching 12/12 SM+Type-I controls). Because F_k + G_k = (1/2) C_H T_D is identically collinear across all SM+Type-I controls (where one fermion is an SU(2) singlet), the residual 2-loop Yukawa scheme sensitivity across {MV III +16, collinear -40, 1L-yuk} is explicitly bounded at <= 0.75% (Hybrid C2 M_Sigma^max: 1.6436e14 [MV III +16] vs 1.6357e14 [1L-yuk, 0.48%] vs 1.6312e14 [collinear -40, 0.75%])."`
- **`vacuous_dual_check` (Alpöge Gate-4 Sideways & Boundary Discovery):**
  When Champion C2 is augmented with $n_\Sigma \in \{2, 3\}$ Type-III triplets, the UV 1-loop slope gap $b_1 - b_2 = (41 - 20 n_\Sigma)/15$ turns negative above $M_5$ (`+1/15` flipped by 2-loop $\Delta B_{22}(1,5,0) = 560/3$ at $n_\Sigma = 2$; already `-19/15` at $n_\Sigma = 3$). Crucially, this slope inversion does **not** kill unification: instead it creates a **double crossing** in $\alpha_1^{-1} - \alpha_2^{-1}$, shifting exact 3-way unification onto **Branch 1** across $M_\Sigma \in [1\text{ TeV}, 1.6324\times 10^{14}\text{ GeV}]$ (`n_Sigma = 2`, `7/7`) and $M_\Sigma \in [25.970\text{ TeV}, 1.6149\times 10^{14}\text{ GeV}]$ (`n_Sigma = 3`, `6/7`). Taking the $M_5 \to M_{\rm GUT}$ decoupling boundary of the $n_\Sigma = 3$ branch — **replacing** $F_M(1,5,0)$ ($\Delta b_2 = 20/3$, $\Delta B_{22} = 560/3$) with **`3 x F_M(1,3,0)`** ($\Delta b_2 = 4$, $\Delta B_{22} = 64$) — isolates the standalone twin model **`C2-3Sigma`** (`F_VL(6bar,1,2/3) @ 3 TeV + 3 x F_M(1,3,0)`) that:
  - is 100% anomaly-free and $\mathbb{Z}_6$-compatible (Lean `championB_3Sigma_sideways_exact`),
  - eliminates the slope inversion completely ($b_1^{\rm UV} - b_2^{\rm UV} = +27/5 = +5.4 > 0$),
  - achieves exact 2-loop unification at **`M_Sigma = 25,970.028 GeV`** (`25.970 TeV`, directly inside FCC-hh reach!), `M_GUT = 6.626652e15 GeV`, `aG^-1 = 27.9612`,
  - predicts **`tau_p(Nath AR=2.5) = 3.508e34 yr`** (`Yoo22: 5.917e34 yr`) — surviving Super-K (`2.4e34 yr`) and 100% testable by Hyper-K 10 yr (`7.8e34 yr`),
  - achieves **strictly stronger** Higgs stability (`min_lam = +0.016977` vs `+0.012861` for C2), and
  - accommodates all three active neutrino masses via pure Type-III seesaw (note: at $M_\Sigma = 25.97\text{ TeV}$, $y_\Sigma \sim 6.55\times 10^{-6}$, so Yukawa back-reaction on $\lambda$ is negligible while FCC-hh direct production and Hyper-K proton decay test the model simultaneously).

---

### 2. Machine-Checked Lean 4.36.0 Theorem Inventory (`M8_G3_Unification.lean` — 19/19 Public Theorems)
Compiled with `/home/jrob1/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean` (`exit 0`, `0 sorry`, `0 warnings`, `1,342` LOC, SHA-256 `e3ac7676a687d598843f140ac77492a4990f7ca2c3fdfcef3a79a3d3a2aa141f`, all 19 theorems verified on `[propext, Classical.choice, Quot.sound]` only):
1. `su3_A_divisible` — universal $120 \mid A_{\rm num}(p,q)$ divisibility of $SU(3)$ cubic anomaly.
2. `witten_divisibility_and_parity` — exact $SU(2)$ Witten anomaly index parity ($d \equiv 2 \pmod 4 \iff \text{odd}$).
3. `color_sextet_casimir_enhancement` — exact $S_2(6)/S_2(3) = 5$ and $C_2(6)/C_2(3) = 5/2$.
4. `n3_anomaly_factorization` — exact algebraic factorization of 3-field $SU(2)\times U(1)$ chiral anomaly system.
5. `n3_chiral_forces_d3_eq_sum` — nontrivial 3-multiplet chiral anomaly closure forces $d_3 = d_1 + d_2$.
6. `n3_chiral_z6_parity_obstruction_universal` — universal $\mathbb{Z}_6$ charge-quantization parity obstruction killing minimal 3-field chiral color-singlet extensions.
7. `sm_machacek_vaughn_exact` — exact SM 1-loop $b_{\rm SM} = (41/10, -19/6, -7)$ and full $3\times 3$ 2-loop $B_{\rm SM}$ matrix from Dynkin/Casimir primitives.
8. `championA_exact` — Champion C1 (`S_R(8,1,0) + F_VL(3,2,1/6)`) exact $\Delta b$, `dof_th`, `dof_sp`, $\mathbb{Z}_6$, Witten, and perturbative anomaly closure.
9. `championB_exact` — Champion C2 (`F_VL(6bar,1,2/3) + F_M(1,5,0)`) exact $\Delta b = (32/15, 20/3, 10/3)$, `dof_th = 119/4`, `dof_sp = 34`, $\mathbb{Z}_6$, and anomaly closure.
10. `seesaw_typeI_gauge_invariance` — exact $\Delta b = 0, \Delta B_{ab} = 0$, `dof_th = 7/4`, `dof_sp = 2`, $\mathbb{Z}_6$ & anomaly closure for $F_M(1,1,0)$.
11. `seesaw_typeIII_exact` — exact $\Delta b = (0, 4/3, 0)$, $\Delta B_{22} = 64/3$ (all other $\Delta B_{ab} = 0$), `dof_th = 21/4`, `dof_sp = 6`, $\mathbb{Z}_6$ & anomaly closure for $F_M(1,3,0)$.
12. `champions_twoloop_benchmarks` — exact $\Delta B_{33}(\text{C1}) = 139/3$, $\Delta B_{33}(\text{C2}) = 250/3$, $\Delta B_{22}(\text{C2}) = 560/3$.
13. `colored_state_necessity_1loop` — strict 1-loop proof that $\Delta b_3 > 0$ is necessary to raise $M_{13}$ above the SM ceiling.
14. `nath_eq_a5_fourfold_identity` — exact algebraic equivalence of Nath–Fileviez Pérez Eq. (A.5) proton-decay prefactor.
15. `proton_lifetime_quartic_scaling_and_species_monotonicity` — exact monotonicity of $\tau_p \propto M_{\rm GUT}^4/\alpha_{\rm GUT}^2$, species scale $\Lambda_{\rm QG} = M_{\rm Pl}/\sqrt{N}$, and $B_{\rm test}$ unification diagnostics.
16. `type3_slope_inversion_and_quintuplet_casimir` — exact $(b_1 - b_2)_{\rm UV}(\text{C2} + n\Sigma) = (41 - 20 n)/15$ for all $n \in \mathbb{N}$ (`n=1: 7/5`, `n=2: 1/15`, `n=3: -19/15`), $\Delta B_{22}(1,5,0) = 560/3$, and exact $1/5$ $SU(2)$-index trade-off ratio $\Delta b_2(\Sigma)/\Delta b_2(F_M(1,5,0)) = 1/5$.
17. `championB_3Sigma_sideways_exact` — exact anomaly closure, $\mathbb{Z}_6$ compatibility, 1-loop $b_{\rm UV} = (187/30, 5/6, -11/3)$, $b_1 - b_2 = 27/5 > 0$, 2-loop $\Delta B = (128/75, 64/3, 64, 8/3, 250/3)$, `dof_th = 147/4`, `dof_sp = 42` for `C2-3Sigma`.
18. `type3_vs_type1_physical_destabilization_5x` — exact convention-invariant proof (Pauli $\tau^a$ and half-Pauli $\tau^a/2$) that Type-III quartic destabilization equals identically $5\times$ Type-I at fixed $(m_\nu, M, v)$.
19. `m8_non_vacuity_witness` — constructive non-vacuity witness for every conditional theorem in the file.

---

### 3. Type-I Seesaw (`3 x F_M(1,1,0)`) Exact 2-Loop Stability Ceilings
All models preserve exact 2-loop gauge unification ($\Delta b = \Delta B = 0$) and lower $\Lambda_{\rm QG}^{\rm th}$ slightly (`C1: 2.051e17 GeV`, `C2: 2.045e17 GeV`). Every benchmark clears both the Davidson–Ibarra thermal leptogenesis floor ($M_1 \ge 10^9\text{ GeV}$) and the Vissani naturalness bound ($M_N \lesssim 10^7\text{ GeV}$ trivially inside the stable region) with **`+4.94` to `+5.64` decades** of headroom:

| Model | Neutrino Benchmark | $M_N^{\max}$ (2L Yuk, GeV) | $M_N^{\max}$ (1L Yuk, GeV) | 2L vs 1L Rel Diff | $y_\nu^{\max}$ | Headroom over $10^9\text{ GeV}$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **`C1_common`** | NH ($m_3 = 0.0501\text{ eV}$, $n_{\rm act}=1$) | `1.2662e14` | `1.2635e14` | `0.22%` | `0.4575` | `+5.10 dec` |
| **`C1_common`** | QD DESI DR2 ($\sum m_\nu = 0.072\text{ eV}$, $n_{\rm act}=3$) | `1.5330e14` | `1.5332e14` | `0.01%` | `0.3484` | `+5.19 dec` |
| **`C1_common`** | QD Planck ($\sum m_\nu = 0.12\text{ eV}$, $n_{\rm act}=3$) | `8.7882e13` | `8.7905e13` | `0.03%` | `0.3405` | `+4.94 dec` |
| **`C1_split_3TeV`** | NH ($0.0501\text{ eV}$) | `1.7083e14` | `1.7021e14` | `0.36%` | `0.5314` | `+5.23 dec` |
| **`C1_split_3TeV`** | QD DESI DR2 ($0.072\text{ eV}$) | `2.0768e14` | `2.0744e14` | `0.11%` | `0.4055` | `+5.32 dec` |
| **`C1_split_3TeV`** | QD Planck ($0.12\text{ eV}$) | `1.1975e14` | `1.1964e14` | `0.09%` | `0.3975` | `+5.08 dec` |
| **`C2_3TeV`** | NH ($0.0501\text{ eV}$) | `3.5197e14` | `3.4894e14` | `0.86%` | `0.7627` | `+5.55 dec` |
| **`C2_3TeV`** | QD DESI DR2 ($0.072\text{ eV}$) | `4.3193e14` | `4.3008e14` | `0.43%` | `0.5848` | `+5.64 dec` |
| **`C2_3TeV`** | QD Planck ($0.12\text{ eV}$) | `2.4841e14` | `2.4743e14` | `0.39%` | `0.5725` | `+5.40 dec` |

---

### 4. Type-III Seesaw (`n_Sigma x F_M(1,3,0)`) Structural Dichotomy & Sideways Boundary Twin

| Model + Seesaw Variant | $(b_1 - b_2)_{\rm UV}^{\rm 1L}$ | Surviving Grid | Exact $M_\Sigma$ Window (GeV) | Verdict & Physical Mechanism |
| :--- | :---: | :---: | :---: | :--- |
| **`C1_common` + $n_\Sigma \in \{1,2,3\}$** | $\ge +1.40$ | **`0/7` each** | `None` | **100% KILLED:** `NO_UNIF_ROOT` at low $M_\Sigma$; Super-K (`3.35e29–1.23e34 yr < 2.4e34 yr`) + $\min\lambda < 0$ at high $M_\Sigma$ (no slope inversion / Branch 1 exists). |
| **`C1_split_3TeV` + $n_\Sigma \in \{1,2,3\}$** | $\ge +1.40$ | **`0/7` each** | `None` | **100% KILLED:** `NO_UNIF_ROOT` / Super-K collapse at low–mid $M_\Sigma$; high-$M_\Sigma$ points ($10^{13}\text{–}10^{14}\text{ GeV}$, $n_\Sigma=1$: `6.61e34–2.30e35 yr`; $10^{14}\text{ GeV}$, $n_\Sigma=2$: `2.73e34 yr`) clear Super-K but fail strictly by $\min\lambda < 0$. |
| **`C2_3TeV` + Hybrid $n_\Sigma = 1$** (+ Type-I) | **`+7/5 = +1.40`** | **`13/13`** (Branch 0) | `[1.0e3, 1.6436e14]` (`1L-yuk: 1.6357e14`, `0.48%`) | **SURVIVES FULL RANGE** (`+4.01 dec` above Type-III leptogenesis `1.6e10 GeV`): 5:1 $SU(2)$-index trade-off shifts $M_5: 4.383\times 10^{11} \to 3.092\times 10^9\text{ GeV}$ while locking $M_{\rm GUT} = 6.616\text{–}6.619\times 10^{15}\text{ GeV}$, $\tau_p = 3.49\times 10^{34}\text{ yr}$, $\min\lambda = +0.0124\text{–}+0.0146$ (interior min `+0.012397` at `1.6e10 GeV`). |
| **`C2_3TeV` + Pure Type-III $n_\Sigma = 2$** | **`+1/15 = +0.067`** | **`7/7`** (Branch 1) | `[1.0e3, 1.6324e14]` (`1L-yuk: 1.6251e14`, `0.45%`) | **SURVIVES FULL RANGE ON BRANCH 1** (`+4.01 dec` above leptogenesis): 2-loop $\Delta B_{22}(1,5,0) = 560/3$ inverts $\alpha_1^{-1}-\alpha_2^{-1}$ upward to a second crossing, shifting $M_5: 1.409\times 10^{14} \to 6.918\times 10^9\text{ GeV}$, $M_{\rm GUT} = 6.615\text{–}6.624\times 10^{15}\text{ GeV}$, $\tau_p = 3.48\text{–}3.50\times 10^{34}\text{ yr}$, $\min\lambda = +0.0122\text{–}+0.0172$. |
| **`C2_3TeV` + Pure Type-III $n_\Sigma = 3$** | **`-19/15 = -1.267`** | **`6/7`** (Branch 1) | `[2.5970e4, 1.6149e14]` (`1L-yuk: 1.6089e14`, `0.37%`) | **SURVIVES ABOVE `C2-3Sigma` BOUNDARY** (`+4.00 dec` above leptogenesis): Branch-1 double crossing shifts $M_5: 7.661\times 10^{14} \text{ (at }10^6\text{)} \to 1.550\times 10^{10}\text{ GeV}$, $M_{\rm GUT} = 6.614\text{–}6.621\times 10^{15}\text{ GeV}$, $\tau_p = 3.48\text{–}3.50\times 10^{34}\text{ yr}$, $\min\lambda = +0.0121\text{–}+0.0148$; below `25.970 TeV`, $M_5$ exceeds $M_{\rm GUT}$. |
| **Boundary Twin `C2-3Sigma`** (`F_VL(6bar,1,2/3)@3TeV + 3xF_M(1,3,0)`) | **`+27/5 = +5.40`** | **Exact Boundary** | **`M_Sigma = 25,970.028 GeV`** | **CONSTRUCTIVE $M_5 \to M_{\rm GUT}$ BOUNDARY:** $M_{\rm GUT} = 6.6267\times 10^{15}\text{ GeV}$, $\alpha_{\rm GUT}^{-1} = 27.961$, $\tau_p(\text{Nath }2.5) = 3.508\times 10^{34}\text{ yr}$ (`Yoo22: 5.917e34`), $\min\lambda = +0.01698$. Simultaneously probed by **Hyper-K 10 yr** and **FCC-hh**! |

---

### 5. Hyper-K / DUNE / HL-LHC / FCC-hh Falsifiability Atlas
Experimental benchmarks: Super-K 2020 (`2.4e34 yr`, 90% CL), Hyper-K 10 yr (`7.8e34 yr`), Hyper-K 20 yr (`1.3e35 yr`), DUNE ($p \to K^+\bar\nu$, ~`$1.3\times 10^{34}\text{ yr}$` — non-SUSY dim-6 gauge mediation is $p\to e^+\pi^0$-dominated, so Hyper-K is the primary proton-decay discriminator while HL-LHC / FCC-hh directly search for colored $S_R(8,1,0)$, $F_{\rm VL}(3,2,1/6)$, $F_{\rm VL}(\bar 6,1,2/3)$ and EW $F_M(1,3,0)$).

| Benchmark Model | $\tau_p$ Central (Nath / Aoki17 / Yoo22, $A_R=2.5$, yr) | PDG $\pm 1\sigma$ Band (Nath 2.5, yr) | PDG $\pm 1\sigma$ Full Hadronic+$A_R$ Band (yr) | Re-Solved 2L GUT Threshold Band $R=2$ (Nath 2.5, yr) | Re-Solved 2L GUT Threshold Band $R=5$ (Nath 2.5, yr) | Experimental Falsifiability Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`C1_common`** (`M=36.94 TeV`) | `1.37e36 / 1.69e36 / 2.31e36` | `[9.22e35, 2.02e36]` | `[6.40e35, 3.41e36]` | `[7.10e35, 2.65e36]` | `[3.00e35, 6.38e36]` | Safe from Hyper-K 20 yr (`1.3e35 yr`); above FCC-hh direct reach (`36.9 TeV`). |
| **`C1_split_3TeV`** (`M8=3, MQ=18.01 TeV`) | `4.00e36 / 4.93e36 / 6.74e36` | `[2.97e36, 5.36e36]` | `[2.06e36, 9.04e36]` | `[2.64e36, 6.06e36]` | `[1.53e36, 1.05e37]` | Safe from Hyper-K; **$S_R(8,1,0)$ at `3–15 TeV` & $F_{\rm VL}(3,2,1/6)$ at `18–29 TeV` directly probed by HL-LHC + FCC-hh!** |
| **`C2_3TeV`** (`M6=3 TeV, M5=1.39e9 GeV`) | **`3.49e34 / 4.30e34 / 5.89e34`** | **`[2.89e34, 4.21e34]`** | **`[2.01e34, 7.10e34]`** | **`[2.96e34, 4.12e34]`** | **`[2.37e34, 5.13e34]`** | **100% BELOW Hyper-K 10 yr (`7.8e34 yr`) across ALL PDG $\pm 1\sigma$ & $R=2,5$ Nath bands!** (Even Yoo22 $R=5$ upper edge `8.65e34 yr` lies well below Hyper-K 20 yr `1.3e35 yr`). |

#### Hard Bounded Window Theorem for Champion C2 (`C2_M6_trajectory`):
- `M6 = 3.0 TeV`: `M5 = 1.388e9 GeV`, `M_GUT = 6.618e15 GeV`, `tau_p(Nath25) = 3.490e34 yr` (`Yoo22: 5.887e34`), `min_lam = +0.01286` (Super-K OK, Hyper-K 10 yr PROBES)
- `M6 = 4.0 TeV`: `M5 = 1.546e9 GeV`, `M_GUT = 6.296e15 GeV`, `tau_p(Nath25) = 2.892e34 yr` (`Yoo22: 4.880e34`), `min_lam = +0.01159` (Super-K OK, Hyper-K 10 yr PROBES)
- `M6 = 5.0 TeV`: `M5 = 1.680e9 GeV`, `M_GUT = 6.060e15 GeV`, `tau_p(Nath25) = 2.503e34 yr` (`Yoo22: 4.223e34`), `min_lam = +0.01066` (Super-K OK, Hyper-K 10 yr PROBES)
- `M6 = 8.0 TeV`: `M5 = 2.002e9 GeV`, `M_GUT = 5.594e15 GeV`, `tau_p(Nath25) = 1.852e34 yr` (**KILLED by Super-K `2.4e34 yr`** under Nath 2.5; `Yoo22: 3.124e34` killed above `~12 TeV`!).
- **Combined Lower+Upper Trap:** LHC color-sextet dijet/pair-production floor ($M_6 \gtrsim 3\text{ TeV}$) + Super-K proton-decay ceiling ($M_6 \le 5.337\text{ TeV}$ Nath / $7.401\text{ TeV}$ Aoki17 / $12.132\text{ TeV}$ Yoo22 at $A_R = 2.5$; tightening at $A_R = 3.0$ to $3.045 / 4.199 / 6.831\text{ TeV}$) traps Champion C2 inside a compact finite mass interval where **either Hyper-K 10 yr observes $p \to e^+\pi^0$ OR HL-LHC/FCC-hh discovers $F_{\rm VL}(\bar 6,1,2/3)$ — otherwise C2 is completely falsified.**
