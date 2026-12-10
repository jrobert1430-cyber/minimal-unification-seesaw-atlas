/-
  M8_G3_Unification.lean
  Standalone, Zero-Mathlib, Zero-Sorry Lean 4.36.0 Formalization
  Phase 2 Milestone M8 — Goal G3 Closure:
    Pillar 1: Exact SU(3) & SU(2) Representation Invariants & Witten Global Anomaly
    Pillar 2: Universal n = 3 Uncolored Chiral Z6 Parity Obstruction Theorem
    Pillar 3: Exact Machacek-Vaughn Rational Coefficients, Champions A & B,
              Type-I/III Seesaw Shifts & Z6 / Anomaly Closure
    Pillar 4: Exact Structural Unification, Proton-Decay & Species-Scale Bounds
              + Explicit Non-Vacuity Witness Theorem
-/

namespace M8G3Unification

/-! ============================================================================
    PILLAR 1 — Exact SU(3) & SU(2) Representation Invariants & Witten Anomaly
    ============================================================================ -/

/-- Dimension of the SU(3) irreducible representation with Dynkin labels (p, q). -/
def su3_dim (p q : Nat) : Nat :=
  (p + 1) * (q + 1) * (p + q + 2) / 2

/-- Quadratic Casimir C2(p, q) of the SU(3) irrep (p, q). -/
def su3_C2 (p q : Nat) : Rat :=
  ((p * p + p * q + q * q + 3 * p + 3 * q : Nat) : Rat) / 3

/-- Dynkin index S2(p, q) = dim(p, q) * C2(p, q) / 8 of the SU(3) irrep (p, q). -/
def su3_S2 (p q : Nat) : Rat :=
  ((su3_dim p q : Rat) * su3_C2 p q) / 8

/-- Unnormalized numerator of the SU(3)^3 cubic anomaly coefficient A(p, q). -/
def su3_A_num (p q : Nat) : Int :=
  ((p : Int) - q) * ((p : Int) + 2 * q + 3) * (2 * (p : Int) + q + 3) *
    ((p : Int) + 1) * ((q : Int) + 1) * ((p : Int) + q + 2)

/-- Normalized SU(3)^3 cubic anomaly coefficient A(p, q), normalized so A(1, 0) = 1. -/
def su3_A (p q : Nat) : Int :=
  su3_A_num p q / 120

/-- Quadratic Casimir C2(d) = (d^2 - 1) / 4 of the d-dimensional SU(2) irrep. -/
def su2_C2 (d : Nat) : Rat :=
  (((d : Int) * d - 1 : Int) : Rat) / 4

/-- Dynkin index S2(d) = d * (d^2 - 1) / 12 of the d-dimensional SU(2) irrep. -/
def su2_S2 (d : Nat) : Rat :=
  (((d : Int) * ((d : Int) * d - 1) : Int) : Rat) / 12

/-- Witten SU(2) global anomaly index 2 * S2(d) = d * (d^2 - 1) / 6. -/
def witten_index (d : Nat) : Nat :=
  d * (d * d - 1) / 6

/-- Exact integrality: 120 divides the SU(3)^3 cubic anomaly numerator for all (p, q). -/
theorem su3_A_divisible (p q : Nat) : (120 : Int) ∣ su3_A_num p q := by
  have h8 : su3_A_num p q % 8 = 0 := by
    have hp : p % 8 < 8 := Nat.mod_lt p (by decide)
    have hq : q % 8 < 8 := Nat.mod_lt q (by decide)
    let rp := p % 8
    let rq := q % 8
    have hp' : (p : Int) = 8 * (p / 8 : Nat) + rp := by omega
    have hq' : (q : Int) = 8 * (q / 8 : Nat) + rq := by omega
    have hmod : su3_A_num p q % 8 = su3_A_num rp rq % 8 := by
      unfold su3_A_num
      rw [hp', hq']
      have hdvd : (8 : Int) ∣
          ((8 * ↑(p / 8) + ↑rp - (8 * ↑(q / 8) + ↑rq)) *
            (8 * ↑(p / 8) + ↑rp + 2 * (8 * ↑(q / 8) + ↑rq) + 3) *
            (2 * (8 * ↑(p / 8) + ↑rp) + (8 * ↑(q / 8) + ↑rq) + 3) *
            (8 * ↑(p / 8) + ↑rp + 1) * (8 * ↑(q / 8) + ↑rq + 1) *
            (8 * ↑(p / 8) + ↑rp + (8 * ↑(q / 8) + ↑rq) + 2) -
          (↑rp - ↑rq) * (↑rp + 2 * ↑rq + 3) * (2 * ↑rp + ↑rq + 3) *
            (↑rp + 1) * (↑rq + 1) * (↑rp + ↑rq + 2)) := by
        have hcong : ∀ (a1 b1 a2 b2 : Int),
            (8 : Int) ∣ (a1 - b1) → (8 : Int) ∣ (a2 - b2) → (8 : Int) ∣ (a1 * a2 - b1 * b2) := by
          intro a1 b1 a2 b2 ⟨k1, hk1⟩ ⟨k2, hk2⟩
          refine ⟨k1 * a2 + b1 * k2, ?_⟩; grind
        apply hcong; apply hcong; apply hcong; apply hcong; apply hcong
        · exact ⟨↑(p / 8) - ↑(q / 8), by grind⟩
        · exact ⟨↑(p / 8) + 2 * ↑(q / 8), by grind⟩
        · exact ⟨2 * ↑(p / 8) + ↑(q / 8), by grind⟩
        · exact ⟨↑(p / 8), by grind⟩
        · exact ⟨↑(q / 8), by grind⟩
        · exact ⟨↑(p / 8) + ↑(q / 8), by grind⟩
      obtain ⟨k, hk⟩ := hdvd
      omega
    rw [hmod]
    have hfin : ∀ a b : Fin 8, su3_A_num a.val b.val % 8 = 0 := by decide
    exact hfin ⟨rp, hp⟩ ⟨rq, hq⟩
  have h3 : su3_A_num p q % 3 = 0 := by
    have hp : p % 3 < 3 := Nat.mod_lt p (by decide)
    have hq : q % 3 < 3 := Nat.mod_lt q (by decide)
    let rp := p % 3
    let rq := q % 3
    have hp' : (p : Int) = 3 * (p / 3 : Nat) + rp := by omega
    have hq' : (q : Int) = 3 * (q / 3 : Nat) + rq := by omega
    have hmod : su3_A_num p q % 3 = su3_A_num rp rq % 3 := by
      unfold su3_A_num
      rw [hp', hq']
      have hdvd : (3 : Int) ∣
          ((3 * ↑(p / 3) + ↑rp - (3 * ↑(q / 3) + ↑rq)) *
            (3 * ↑(p / 3) + ↑rp + 2 * (3 * ↑(q / 3) + ↑rq) + 3) *
            (2 * (3 * ↑(p / 3) + ↑rp) + (3 * ↑(q / 3) + ↑rq) + 3) *
            (3 * ↑(p / 3) + ↑rp + 1) * (3 * ↑(q / 3) + ↑rq + 1) *
            (3 * ↑(p / 3) + ↑rp + (3 * ↑(q / 3) + ↑rq) + 2) -
          (↑rp - ↑rq) * (↑rp + 2 * ↑rq + 3) * (2 * ↑rp + ↑rq + 3) *
            (↑rp + 1) * (↑rq + 1) * (↑rp + ↑rq + 2)) := by
        have hcong : ∀ (a1 b1 a2 b2 : Int),
            (3 : Int) ∣ (a1 - b1) → (3 : Int) ∣ (a2 - b2) → (3 : Int) ∣ (a1 * a2 - b1 * b2) := by
          intro a1 b1 a2 b2 ⟨k1, hk1⟩ ⟨k2, hk2⟩
          refine ⟨k1 * a2 + b1 * k2, ?_⟩; grind
        apply hcong; apply hcong; apply hcong; apply hcong; apply hcong
        · exact ⟨↑(p / 3) - ↑(q / 3), by grind⟩
        · exact ⟨↑(p / 3) + 2 * ↑(q / 3), by grind⟩
        · exact ⟨2 * ↑(p / 3) + ↑(q / 3), by grind⟩
        · exact ⟨↑(p / 3), by grind⟩
        · exact ⟨↑(q / 3), by grind⟩
        · exact ⟨↑(p / 3) + ↑(q / 3), by grind⟩
      obtain ⟨k, hk⟩ := hdvd
      omega
    rw [hmod]
    have hfin : ∀ a b : Fin 3, su3_A_num a.val b.val % 3 = 0 := by decide
    exact hfin ⟨rp, hp⟩ ⟨rq, hq⟩
  have h5 : su3_A_num p q % 5 = 0 := by
    have hp : p % 5 < 5 := Nat.mod_lt p (by decide)
    have hq : q % 5 < 5 := Nat.mod_lt q (by decide)
    let rp := p % 5
    let rq := q % 5
    have hp' : (p : Int) = 5 * (p / 5 : Nat) + rp := by omega
    have hq' : (q : Int) = 5 * (q / 5 : Nat) + rq := by omega
    have hmod : su3_A_num p q % 5 = su3_A_num rp rq % 5 := by
      unfold su3_A_num
      rw [hp', hq']
      have hdvd : (5 : Int) ∣
          ((5 * ↑(p / 5) + ↑rp - (5 * ↑(q / 5) + ↑rq)) *
            (5 * ↑(p / 5) + ↑rp + 2 * (5 * ↑(q / 5) + ↑rq) + 3) *
            (2 * (5 * ↑(p / 5) + ↑rp) + (5 * ↑(q / 5) + ↑rq) + 3) *
            (5 * ↑(p / 5) + ↑rp + 1) * (5 * ↑(q / 5) + ↑rq + 1) *
            (5 * ↑(p / 5) + ↑rp + (5 * ↑(q / 5) + ↑rq) + 2) -
          (↑rp - ↑rq) * (↑rp + 2 * ↑rq + 3) * (2 * ↑rp + ↑rq + 3) *
            (↑rp + 1) * (↑rq + 1) * (↑rp + ↑rq + 2)) := by
        have hcong : ∀ (a1 b1 a2 b2 : Int),
            (5 : Int) ∣ (a1 - b1) → (5 : Int) ∣ (a2 - b2) → (5 : Int) ∣ (a1 * a2 - b1 * b2) := by
          intro a1 b1 a2 b2 ⟨k1, hk1⟩ ⟨k2, hk2⟩
          refine ⟨k1 * a2 + b1 * k2, ?_⟩; grind
        apply hcong; apply hcong; apply hcong; apply hcong; apply hcong
        · exact ⟨↑(p / 5) - ↑(q / 5), by grind⟩
        · exact ⟨↑(p / 5) + 2 * ↑(q / 5), by grind⟩
        · exact ⟨2 * ↑(p / 5) + ↑(q / 5), by grind⟩
        · exact ⟨↑(p / 5), by grind⟩
        · exact ⟨↑(q / 5), by grind⟩
        · exact ⟨↑(p / 5) + ↑(q / 5), by grind⟩
      obtain ⟨k, hk⟩ := hdvd
      omega
    rw [hmod]
    have hfin : ∀ a b : Fin 5, su3_A_num a.val b.val % 5 = 0 := by decide
    exact hfin ⟨rp, hp⟩ ⟨rq, hq⟩
  exact Int.dvd_of_emod_eq_zero (by omega)

/-- Theorem 1 (Witten Divisibility and Parity):
    For every SU(2) irrep of dimension d >= 1, 6 divides d * (d^2 - 1), and the
    Witten global anomaly index witten_index(d) = d * (d^2 - 1) / 6 is odd if and
    only if d ≡ 2 (mod 4). -/
theorem witten_divisibility_and_parity (d : Nat) (hd : d ≥ 1) :
    6 ∣ d * (d * d - 1) ∧ (witten_index d % 2 = 1 ↔ d % 4 = 2) := by
  have hd_int : ((d * (d * d - 1) : Nat) : Int) = (d : Int) * ((d : Int) * d - 1) := by
    have h1 : 1 ≤ d * d := Nat.mul_pos hd hd
    rw [Int.natCast_mul, Int.natCast_sub h1, Int.natCast_mul]; rfl
  let q := d / 12
  let r := d % 12
  have hr : r < 12 := Nat.mod_lt d (by decide)
  have hdecomp : d = 12 * q + r := by omega
  have hpoly : (d : Int) * ((d : Int) * d - 1) =
      12 * ((144 * (q : Int) * q * q + 36 * q * q * r + 3 * q * r * r - q : Int)) +
      (r : Int) * ((r : Int) * r - 1) := by
    have hd' : (d : Int) = 12 * q + r := by omega
    rw [hd']; grind
  have hfin : ∀ x : Fin 12,
      ((x.val : Int) * ((x.val : Int) * x.val - 1)) % 6 = 0 ∧
      ((((x.val : Int) * ((x.val : Int) * x.val - 1)) / 6) % 2 = 1 ↔ x.val % 4 = 2) := by
    decide
  have hr1 : ((r : Int) * ((r : Int) * r - 1)) % 6 = 0 := (hfin ⟨r, hr⟩).1
  have hr2 : (((r : Int) * ((r : Int) * r - 1)) / 6) % 2 = 1 ↔ r % 4 = 2 := (hfin ⟨r, hr⟩).2
  have hmod6 : ((d * (d * d - 1) : Nat) : Int) % 6 = 0 := by
    rw [hd_int, hpoly]; omega
  have hdvd : 6 ∣ d * (d * d - 1) := by
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hpar : witten_index d % 2 = 1 ↔ d % 4 = 2 := by
    unfold witten_index
    have hdiv_eq : ((d * (d * d - 1) / 6 : Nat) : Int) =
        ((d * (d * d - 1) : Nat) : Int) / 6 := Int.natCast_ediv (d * (d * d - 1)) 6
    rw [hd_int, hpoly] at hdiv_eq
    have h2 : (((d * (d * d - 1) / 6 : Nat) : Int) % 2 = 1) ↔
        (((r : Int) * ((r : Int) * r - 1) / 6) % 2 = 1) := by omega
    have h4 : d % 4 = 2 ↔ r % 4 = 2 := by omega
    constructor
    · intro h
      have h' : (((d * (d * d - 1) / 6 : Nat) : Int) % 2 = 1) := by omega
      exact h4.mpr (hr2.mp (h2.mp h'))
    · intro h
      have h' : (((d * (d * d - 1) / 6 : Nat) : Int) % 2 = 1) :=
        h2.mpr (hr2.mpr (h4.mp h))
      omega
  exact ⟨hdvd, hpar⟩

/-- Theorem 2 (Color Sextet Casimir & Dynkin Enhancement):
    Exact rational enhancement of the color sextet (2, 0) over the fundamental (1, 0)
    and octet (1, 1) representations. -/
theorem color_sextet_casimir_enhancement :
    su3_S2 2 0 = 5 * su3_S2 1 0 ∧
    su3_S2 2 0 = 5 / 2 ∧
    su3_S2 1 0 = 1 / 2 ∧
    su3_C2 2 0 = (5 / 2 : Rat) * su3_C2 1 0 ∧
    su3_C2 2 0 = 10 / 3 ∧
    su3_C2 1 0 = 4 / 3 ∧
    su3_C2 1 1 = 3 ∧
    su3_C2 2 0 > su3_C2 1 1 := by
  unfold su3_S2 su3_C2 su3_dim
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-! ============================================================================
    PILLAR 2 — Universal n = 3 Uncolored Chiral Z6 Parity Obstruction Theorem
    ============================================================================ -/

/-- Gravitational anomaly cancellation for 3 uncolored Weyl irreps (d_i, Y_i) over Rat. -/
def anomaly_grav (d1 d2 d3 : Nat) (Y1 Y2 Y3 : Rat) : Prop :=
  (d1 : Rat) * Y1 + (d2 : Rat) * Y2 + (d3 : Rat) * Y3 = 0

/-- Mixed SU(2)^2-U(1)_Y anomaly cancellation for 3 uncolored Weyl irreps over Rat. -/
def anomaly_su2 (d1 d2 d3 : Nat) (Y1 Y2 Y3 : Rat) : Prop :=
  (d1 : Rat) * ((d1 : Rat)^2 - 1) * Y1 +
  (d2 : Rat) * ((d2 : Rat)^2 - 1) * Y2 +
  (d3 : Rat) * ((d3 : Rat)^2 - 1) * Y3 = 0

/-- Cubic U(1)_Y^3 anomaly cancellation for 3 uncolored Weyl irreps over Rat. -/
def anomaly_u1_cubed (d1 d2 d3 : Nat) (Y1 Y2 Y3 : Rat) : Prop :=
  (d1 : Rat) * Y1^3 + (d2 : Rat) * Y2^3 + (d3 : Rat) * Y3^3 = 0

/-- Theorem 3 (n = 3 Anomaly Cubic Factorization Identity):
    Exact universal polynomial factorization of the U(1)^3 anomaly on the 1D kernel
    of the gravitational and SU(2)^2-U(1) anomaly equations. -/
theorem n3_anomaly_factorization (d1 d2 d3 : Int) :
    let Y1 := d2 * d3 * (d3 * d3 - d2 * d2)
    let Y2 := d3 * d1 * (d1 * d1 - d3 * d3)
    let Y3 := d1 * d2 * (d2 * d2 - d1 * d1)
    d1 * Y1 + d2 * Y2 + d3 * Y3 = 0 ∧
    d1 * d1 * d1 * Y1 + d2 * d2 * d2 * Y2 + d3 * d3 * d3 * Y3 = 0 ∧
    d1 * (Y1 * Y1 * Y1) + d2 * (Y2 * Y2 * Y2) + d3 * (Y3 * Y3 * Y3) =
      -d1 * d2 * d3 * (d1 - d2) * (d1 + d2) * (d1 - d3) * (d1 + d3) *
        (d2 - d3) * (d2 + d3) * (d1 - d2 - d3) * (d1 - d2 + d3) *
        (d1 + d2 - d3) * (d1 + d2 + d3) := by
  dsimp only
  refine ⟨by grind, by grind, by grind⟩

/-- Theorem 4 (n = 3 Chiral Anomaly Cancellation Forces d3 = d1 + d2):
    For ALL integers 0 < d1 < d2 < d3 and ALL not-all-zero integer hypercharges
    (Y1, Y2, Y3) satisfying the 3 anomaly equations, d3 = d1 + d2 and the hypercharges
    satisfy the exact linear ratios Y1*(d2-d1) = Y3*(d1+2*d2) and Y2*(d2-d1) = -Y3*(2*d1+d2). -/
theorem n3_chiral_forces_d3_eq_sum (d1 d2 d3 Y1 Y2 Y3 : Int)
    (h1pos : 0 < d1) (h12 : d1 < d2) (h23 : d2 < d3)
    (hnz : Y1 ≠ 0 ∨ Y2 ≠ 0 ∨ Y3 ≠ 0)
    (hgrav : d1 * Y1 + d2 * Y2 + d3 * Y3 = 0)
    (hsu2 : d1 * (d1 * d1 - 1) * Y1 + d2 * (d2 * d2 - 1) * Y2 + d3 * (d3 * d3 - 1) * Y3 = 0)
    (hu1 : d1 * (Y1 * Y1 * Y1) + d2 * (Y2 * Y2 * Y2) + d3 * (Y3 * Y3 * Y3) = 0) :
    d3 = d1 + d2 ∧
    Y1 * (d2 - d1) = Y3 * (d1 + 2 * d2) ∧
    Y2 * (d2 - d1) = -Y3 * (2 * d1 + d2) := by
  let k1 : Int := d2 * d3 * (d3 * d3 - d2 * d2)
  let k2 : Int := d3 * d1 * (d1 * d1 - d3 * d3)
  let k3 : Int := d1 * d2 * (d2 * d2 - d1 * d1)
  have hcub : d1 * d1 * d1 * Y1 + d2 * d2 * d2 * Y2 + d3 * d3 * d3 * Y3 = 0 := by grind
  have hY1k3 : Y1 * k3 = Y3 * k1 := by
    have hstep : d1 * (d2 * d2 - d1 * d1) * Y1 + d3 * (d2 * d2 - d3 * d3) * Y3 = 0 := by
      have : d2 * d2 * (d1 * Y1 + d2 * Y2 + d3 * Y3) -
          (d1 * d1 * d1 * Y1 + d2 * d2 * d2 * Y2 + d3 * d3 * d3 * Y3) = 0 := by grind
      grind
    have : d2 * (d1 * (d2 * d2 - d1 * d1) * Y1 + d3 * (d2 * d2 - d3 * d3) * Y3) = 0 := by
      rw [hstep]; grind
    grind
  have hY2k3 : Y2 * k3 = Y3 * k2 := by
    have hstep : d2 * (d1 * d1 - d2 * d2) * Y2 + d3 * (d1 * d1 - d3 * d3) * Y3 = 0 := by
      have : d1 * d1 * (d1 * Y1 + d2 * Y2 + d3 * Y3) -
          (d1 * d1 * d1 * Y1 + d2 * d2 * d2 * Y2 + d3 * d3 * d3 * Y3) = 0 := by grind
      grind
    have : d1 * (d2 * (d1 * d1 - d2 * d2) * Y2 + d3 * (d1 * d1 - d3 * d3) * Y3) = 0 := by
      rw [hstep]; grind
    grind
  have hk3_pos : 0 < k3 := by
    have h2pos : 0 < d2 := by omega
    have hsub : 0 < d2 - d1 := by omega
    have hadd : 0 < d2 + d1 := by omega
    have hsq : d2 * d2 - d1 * d1 = (d2 - d1) * (d2 + d1) := by grind
    have hp1 : 0 < d1 * d2 := Int.mul_pos h1pos h2pos
    have hp2 : 0 < (d2 - d1) * (d2 + d1) := Int.mul_pos hsub hadd
    show 0 < d1 * d2 * (d2 * d2 - d1 * d1)
    rw [hsq]
    exact Int.mul_pos hp1 hp2
  have hk3_ne : k3 ≠ 0 := by omega
  have hY3_ne : Y3 ≠ 0 := by
    intro hY3
    have hY1 : Y1 = 0 := by
      have : Y1 * k3 = 0 := by rw [hY1k3, hY3]; grind
      exact (Int.mul_eq_zero.mp this).resolve_right hk3_ne
    have hY2 : Y2 = 0 := by
      have : Y2 * k3 = 0 := by rw [hY2k3, hY3]; grind
      exact (Int.mul_eq_zero.mp this).resolve_right hk3_ne
    rcases hnz with h | h | h
    · exact h hY1
    · exact h hY2
    · exact h hY3
  have hY3_cub_ne : Y3 * Y3 * Y3 ≠ 0 := by
    intro h
    rcases Int.mul_eq_zero.mp h with h12' | h3'
    · rcases Int.mul_eq_zero.mp h12' with h1' | h2'
      · exact hY3_ne h1'
      · exact hY3_ne h2'
    · exact hY3_ne h3'
  have hscaled : (Y3 * Y3 * Y3) * (d1 * (k1 * k1 * k1) + d2 * (k2 * k2 * k2) + d3 * (k3 * k3 * k3)) = 0 := by
    have h1 : (k3 * k3 * k3) * (d1 * (Y1 * Y1 * Y1) + d2 * (Y2 * Y2 * Y2) + d3 * (Y3 * Y3 * Y3)) = 0 := by
      rw [hu1]; grind
    have heq : (k3 * k3 * k3) * (d1 * (Y1 * Y1 * Y1) + d2 * (Y2 * Y2 * Y2) + d3 * (Y3 * Y3 * Y3)) =
        d1 * ((Y1 * k3) * (Y1 * k3) * (Y1 * k3)) +
        d2 * ((Y2 * k3) * (Y2 * k3) * (Y2 * k3)) +
        d3 * ((Y3 * k3) * (Y3 * k3) * (Y3 * k3)) := by grind
    rw [heq, hY1k3, hY2k3] at h1
    grind
  have hpoly0 : d1 * (k1 * k1 * k1) + d2 * (k2 * k2 * k2) + d3 * (k3 * k3 * k3) = 0 :=
    (Int.mul_eq_zero.mp hscaled).resolve_left hY3_cub_ne
  have hfact := (n3_anomaly_factorization d1 d2 d3).2.2
  have hprod0 : -d1 * d2 * d3 * (d1 - d2) * (d1 + d2) * (d1 - d3) * (d1 + d3) *
      (d2 - d3) * (d2 + d3) * (d1 - d2 - d3) * (d1 - d2 + d3) *
      (d1 + d2 - d3) * (d1 + d2 + d3) = 0 := by
    rw [← hfact]; exact hpoly0
  have hd3_eq : d3 = d1 + d2 := by
    have h_ne : ∀ (a b : Int), a * b = 0 → a ≠ 0 → b = 0 := fun a b hab ha =>
      (Int.mul_eq_zero.mp hab).resolve_left ha
    have h_ne_r : ∀ (a b : Int), a * b = 0 → b ≠ 0 → a = 0 := fun a b hab hb =>
      (Int.mul_eq_zero.mp hab).resolve_right hb
    have step1 := h_ne_r _ (d1 + d2 + d3) hprod0 (by omega)
    have hfac_ne :
        -d1 * d2 * d3 * (d1 - d2) * (d1 + d2) * (d1 - d3) * (d1 + d3) *
        (d2 - d3) * (d2 + d3) * (d1 - d2 - d3) * (d1 - d2 + d3) ≠ 0 := by
      intro hz
      have f1 : (-d1 : Int) ≠ 0 := by omega
      have f2 : d2 ≠ 0 := by omega
      have f3 : d3 ≠ 0 := by omega
      have f4 : d1 - d2 ≠ 0 := by omega
      have f5 : d1 + d2 ≠ 0 := by omega
      have f6 : d1 - d3 ≠ 0 := by omega
      have f7 : d1 + d3 ≠ 0 := by omega
      have f8 : d2 - d3 ≠ 0 := by omega
      have f9 : d2 + d3 ≠ 0 := by omega
      have f10 : d1 - d2 - d3 ≠ 0 := by omega
      have f11 : d1 - d2 + d3 ≠ 0 := by omega
      have hz10 := h_ne_r _ _ hz f11
      have hz9 := h_ne_r _ _ hz10 f10
      have hz8 := h_ne_r _ _ hz9 f9
      have hz7 := h_ne_r _ _ hz8 f8
      have hz6 := h_ne_r _ _ hz7 f7
      have hz5 := h_ne_r _ _ hz6 f6
      have hz4 := h_ne_r _ _ hz5 f5
      have hz3 := h_ne_r _ _ hz4 f4
      have hz2 := h_ne_r _ _ hz3 f3
      have hz1 := h_ne_r _ _ hz2 f2
      exact f1 hz1
    have hzero := h_ne _ (d1 + d2 - d3) step1 hfac_ne
    omega
  have hcommon_ne : d1 * d2 * (d1 + d2) ≠ 0 := by
    have hp1 : 0 < d1 * d2 := Int.mul_pos h1pos (by omega)
    have hp2 : 0 < d1 * d2 * (d1 + d2) := Int.mul_pos hp1 (by omega)
    omega
  have hrat1 : Y1 * (d2 - d1) = Y3 * (d1 + 2 * d2) := by
    have hsub : (d1 * d2 * (d1 + d2)) * (Y1 * (d2 - d1) - Y3 * (d1 + 2 * d2)) = 0 := by
      have : Y1 * (d1 * d2 * (d2 * d2 - d1 * d1)) =
          Y3 * (d2 * (d1 + d2) * ((d1 + d2) * (d1 + d2) - d2 * d2)) := by
        simpa [k1, k3, hd3_eq] using hY1k3
      grind
    have hdiff := (Int.mul_eq_zero.mp hsub).resolve_left hcommon_ne
    omega
  have hrat2 : Y2 * (d2 - d1) = -Y3 * (2 * d1 + d2) := by
    have hsub : (d1 * d2 * (d1 + d2)) * (Y2 * (d2 - d1) + Y3 * (2 * d1 + d2)) = 0 := by
      have : Y2 * (d1 * d2 * (d2 * d2 - d1 * d1)) =
          Y3 * ((d1 + d2) * d1 * (d1 * d1 - (d1 + d2) * (d1 + d2))) := by
        simpa [k2, k3, hd3_eq] using hY2k3
      grind
    have hdiff := (Int.mul_eq_zero.mp hsub).resolve_left hcommon_ne
    grind
  exact ⟨hd3_eq, hrat1, hrat2⟩

/-- Helper: Int cast to Rat is injective. -/
private theorem int_cast_rat_inj {a b : Int} (h : (a : Rat) = (b : Rat)) : a = b := by
  have hnum := congrArg Rat.num h
  simpa using hnum

/-- Theorem 5 (Universal n = 3 Uncolored Chiral Z6 Parity Obstruction Theorem):
    For ALL natural numbers 0 < d1 < d2 < d3, there DO NOT EXIST rational hypercharges
    (Y1, Y2, Y3) (not all zero) simultaneously satisfying all three gauge/gravitational
    anomaly cancellation equations AND Z6 electric charge quantization (Q = T3 + Y ∈ Z
    for all color-singlet components). -/
theorem n3_chiral_z6_parity_obstruction_universal (d1 d2 d3 : Nat)
    (h1pos : 0 < d1) (h12 : d1 < d2) (h23 : d2 < d3) :
    ¬ ∃ (Y1 Y2 Y3 : Rat),
        (Y1 ≠ 0 ∨ Y2 ≠ 0 ∨ Y3 ≠ 0) ∧
        anomaly_grav d1 d2 d3 Y1 Y2 Y3 ∧
        anomaly_su2 d1 d2 d3 Y1 Y2 Y3 ∧
        anomaly_u1_cubed d1 d2 d3 Y1 Y2 Y3 ∧
        (∃ q1 q2 q3 : Int,
          2 * Y1 = ((2 * q1 + ((d1 : Int) - 1) : Int) : Rat) ∧
          2 * Y2 = ((2 * q2 + ((d2 : Int) - 1) : Int) : Rat) ∧
          2 * Y3 = ((2 * q3 + ((d3 : Int) - 1) : Int) : Rat)) := by
  rintro ⟨Y1, Y2, Y3, hnz, hgrav, hsu2, hu1, ⟨q1, q2, q3, hq1, hq2, hq3⟩⟩
  generalize ha1_eq : (2 * q1 + ((d1 : Int) - 1) : Int) = a1 at hq1
  generalize ha2_eq : (2 * q2 + ((d2 : Int) - 1) : Int) = a2 at hq2
  generalize ha3_eq : (2 * q3 + ((d3 : Int) - 1) : Int) = a3 at hq3
  have hd1r : ((d1 : Int) : Rat) = (d1 : Rat) := rfl
  have hd2r : ((d2 : Int) : Rat) = (d2 : Rat) := rfl
  have hd3r : ((d3 : Int) : Rat) = (d3 : Rat) := rfl
  have hanz : a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0 := by
    rcases hnz with h | h | h
    · left; intro ha; apply h
      have : (2 : Rat) * Y1 = 0 := by rw [hq1, ha]; grind
      grind
    · right; left; intro ha; apply h
      have : (2 : Rat) * Y2 = 0 := by rw [hq2, ha]; grind
      grind
    · right; right; intro ha; apply h
      have : (2 : Rat) * Y3 = 0 := by rw [hq3, ha]; grind
      grind
  have hgrav_int : (d1 : Int) * a1 + (d2 : Int) * a2 + (d3 : Int) * a3 = 0 := by
    apply int_cast_rat_inj
    unfold anomaly_grav at hgrav
    have hcast : (((d1 : Int) * a1 + (d2 : Int) * a2 + (d3 : Int) * a3 : Int) : Rat) =
        2 * ((d1 : Rat) * Y1 + (d2 : Rat) * Y2 + (d3 : Rat) * Y3) := by
      grind
    rw [hcast, hgrav]; grind
  have hsu2_int : (d1 : Int) * ((d1 : Int) * d1 - 1) * a1 +
      (d2 : Int) * ((d2 : Int) * d2 - 1) * a2 +
      (d3 : Int) * ((d3 : Int) * d3 - 1) * a3 = 0 := by
    apply int_cast_rat_inj
    unfold anomaly_su2 at hsu2
    have hcast : (((d1 : Int) * ((d1 : Int) * d1 - 1) * a1 +
        (d2 : Int) * ((d2 : Int) * d2 - 1) * a2 +
        (d3 : Int) * ((d3 : Int) * d3 - 1) * a3 : Int) : Rat) =
        2 * ((d1 : Rat) * ((d1 : Rat)^2 - 1) * Y1 +
             (d2 : Rat) * ((d2 : Rat)^2 - 1) * Y2 +
             (d3 : Rat) * ((d3 : Rat)^2 - 1) * Y3) := by
      grind
    rw [hcast, hsu2]; grind
  have hu1_int : (d1 : Int) * (a1 * a1 * a1) + (d2 : Int) * (a2 * a2 * a2) +
      (d3 : Int) * (a3 * a3 * a3) = 0 := by
    apply int_cast_rat_inj
    unfold anomaly_u1_cubed at hu1
    have hcast : (((d1 : Int) * (a1 * a1 * a1) + (d2 : Int) * (a2 * a2 * a2) +
        (d3 : Int) * (a3 * a3 * a3) : Int) : Rat) =
        8 * ((d1 : Rat) * Y1^3 + (d2 : Rat) * Y2^3 + (d3 : Rat) * Y3^3) := by
      grind
    rw [hcast, hu1]; grind
  obtain ⟨hd3_eq, hrat1, hrat2⟩ :=
    n3_chiral_forces_d3_eq_sum d1 d2 d3 a1 a2 a3 (by omega) (by omega) (by omega)
      hanz hgrav_int hsu2_int hu1_int
  let g : Nat := Nat.gcd d1 d2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d2 h1pos
  have hdvd1 : g ∣ d1 := Nat.gcd_dvd_left d1 d2
  have hdvd2 : g ∣ d2 := Nat.gcd_dvd_right d1 d2
  let D1 : Nat := d1 / g
  let D2 : Nat := d2 / g
  have hd1_eq : d1 = g * D1 := (Nat.mul_div_cancel' hdvd1).symm
  have hd2_eq : d2 = g * D2 := (Nat.mul_div_cancel' hdvd2).symm
  have hd1i : (d1 : Int) = (g : Int) * D1 := by
    rw [hd1_eq, Int.natCast_mul]
  have hd2i : (d2 : Int) = (g : Int) * D2 := by
    rw [hd2_eq, Int.natCast_mul]
  have hD12 : D1 < D2 := by
    cases Nat.lt_or_ge D1 D2 with
    | inl hlt => exact hlt
    | inr hge =>
      have : g * D2 ≤ g * D1 := Nat.mul_le_mul_left g hge
      omega
  have hnot_both_even : ¬ (D1 % 2 = 0 ∧ D2 % 2 = 0) := by
    rintro ⟨he1, he2⟩
    have h2g_d1 : 2 * g ∣ d1 := by
      refine ⟨D1 / 2, ?_⟩
      have hD1_eq : D1 = 2 * (D1 / 2) := by omega
      rw [hd1_eq, hD1_eq]; grind
    have h2g_d2 : 2 * g ∣ d2 := by
      refine ⟨D2 / 2, ?_⟩
      have hD2_eq : D2 = 2 * (D2 / 2) := by omega
      rw [hd2_eq, hD2_eq]; grind
    have h2g_g : 2 * g ∣ g := Nat.dvd_gcd h2g_d1 h2g_d2
    have hle : 2 * g ≤ g := Nat.le_of_dvd hg_pos h2g_g
    omega
  have hg_int_ne : (g : Int) ≠ 0 := by omega
  have hE1 : a1 * ((D2 : Int) - D1) = a3 * ((D1 : Int) + 2 * D2) := by
    have hmul : (g : Int) * (a1 * ((D2 : Int) - D1) - a3 * ((D1 : Int) + 2 * D2)) = 0 := by
      rw [hd1i, hd2i] at hrat1
      grind
    have h0 := (Int.mul_eq_zero.mp hmul).resolve_left hg_int_ne
    omega
  have hE2 : a2 * ((D2 : Int) - D1) = -a3 * (2 * (D1 : Int) + D2) := by
    have hmul : (g : Int) * (a2 * ((D2 : Int) - D1) + a3 * (2 * (D1 : Int) + D2)) = 0 := by
      rw [hd1i, hd2i] at hrat2
      grind
    have h0 := (Int.mul_eq_zero.mp hmul).resolve_left hg_int_ne
    grind
  have hDsub_ne : (D2 : Int) - D1 ≠ 0 := by omega
  have hE3 : a1 * (2 * (D1 : Int) + D2) = -a2 * ((D1 : Int) + 2 * D2) := by
    have hmul : ((D2 : Int) - D1) * (a1 * (2 * (D1 : Int) + D2) + a2 * ((D1 : Int) + 2 * D2)) = 0 := by
      have h1 : (a1 * ((D2 : Int) - D1)) * (2 * (D1 : Int) + D2) =
          (a3 * ((D1 : Int) + 2 * D2)) * (2 * (D1 : Int) + D2) := by rw [hE1]
      have h2 : (a2 * ((D2 : Int) - D1)) * ((D1 : Int) + 2 * D2) =
          (-a3 * (2 * (D1 : Int) + D2)) * ((D1 : Int) + 2 * D2) := by rw [hE2]
      grind
    have h0 := (Int.mul_eq_zero.mp hmul).resolve_left hDsub_ne
    grind
  have ha1_def : a1 = 2 * q1 + ((g : Int) * D1 - 1) := by
    omega
  have ha2_def : a2 = 2 * q2 + ((g : Int) * D2 - 1) := by
    omega
  have ha3_def : a3 = 2 * q3 + ((g : Int) * (D1 + D2) - 1) := by
    have : (d3 : Int) = (g : Int) * (D1 + D2) := by
      grind
    omega
  rcases Nat.mod_two_eq_zero_or_one D1 with hD1e | hD1o
  · -- D1 even -> D2 must be odd
    rcases Nat.mod_two_eq_zero_or_one D2 with hD2e | hD2o
    · exact hnot_both_even ⟨hD1e, hD2e⟩
    · -- D1 even, D2 odd: a1 odd, (2*D1 + D2) odd, (D1 + 2*D2) even -> E3 gives odd = even
      have ha1_odd : a1 % 2 = 1 := by
        have hgd1 : ((g : Int) * D1) % 2 = 0 := by
          have : (D1 : Int) = 2 * (D1 / 2 : Nat) := by omega
          rw [this]; grind
        omega
      have hf1_odd : (2 * (D1 : Int) + D2) % 2 = 1 := by omega
      have hf2_even : ((D1 : Int) + 2 * D2) % 2 = 0 := by omega
      have hL : (a1 * (2 * (D1 : Int) + D2)) % 2 = 1 := by
        rw [Int.mul_emod, ha1_odd, hf1_odd]; decide
      have hR : (-a2 * ((D1 : Int) + 2 * D2)) % 2 = 0 := by
        rw [Int.mul_emod, hf2_even]; simp
      rw [hE3] at hL; omega
  · rcases Nat.mod_two_eq_zero_or_one D2 with hD2e | hD2o
    · -- D1 odd, D2 even: a2 odd, (D1 + 2*D2) odd, (2*D1 + D2) even -> E3 gives even = odd
      have ha2_odd : a2 % 2 = 1 := by
        have hgd2 : ((g : Int) * D2) % 2 = 0 := by
          have : (D2 : Int) = 2 * (D2 / 2 : Nat) := by omega
          rw [this]; grind
        omega
      have hf1_even : (2 * (D1 : Int) + D2) % 2 = 0 := by omega
      have hf2_odd : ((D1 : Int) + 2 * D2) % 2 = 1 := by omega
      have hL : (a1 * (2 * (D1 : Int) + D2)) % 2 = 0 := by
        rw [Int.mul_emod, hf1_even]; simp
      have hR : (-a2 * ((D1 : Int) + 2 * D2)) % 2 = 1 := by
        have hneg : (-a2) % 2 = 1 := by omega
        rw [Int.mul_emod, hneg, hf2_odd]; decide
      rw [hE3] at hL; omega
    · -- D1 odd, D2 odd: a3 odd, (D1 + 2*D2) odd, (D2 - D1) even -> E1 gives even = odd
      have ha3_odd : a3 % 2 = 1 := by
        have hgd3 : ((g : Int) * (D1 + D2)) % 2 = 0 := by
          have : ((D1 : Int) + D2) = 2 * ((D1 + D2) / 2 : Nat) := by omega
          rw [this]; grind
        omega
      have hsub_even : ((D2 : Int) - D1) % 2 = 0 := by omega
      have hf2_odd : ((D1 : Int) + 2 * D2) % 2 = 1 := by omega
      have hL : (a1 * ((D2 : Int) - D1)) % 2 = 0 := by
        rw [Int.mul_emod, hsub_even]; simp
      have hR : (a3 * ((D1 : Int) + 2 * D2)) % 2 = 1 := by
        rw [Int.mul_emod, ha3_odd, hf2_odd]; decide
      rw [hE1] at hL; omega

/-! ============================================================================
    PILLAR 3 — Exact Machacek-Vaughn Rational Coefficients, Champions A & B,
               Type-I/III Seesaw Shifts & Z6 / Anomaly Closure
    ============================================================================ -/

/-- Exact Z6 quotient compatibility condition for (SU(3)_C x SU(2)_L x U(1)_Y)/Z6:
    2*(p - q) + 3*(d2 - 1) + 6*Y ≡ 0 (mod 6). -/
def z6_compatible (p q d2 : Nat) (sixY : Int) : Prop :=
  (2 * ((p : Int) - q) + 3 * ((d2 : Int) - 1) + sixY) % 6 = 0

/-- Field multiplet species for Machacek-Vaughn 1- and 2-loop RG running. -/
inductive Species where
  | F_M   -- 1 Weyl (Majorana / chiral) fermion
  | F_VL  -- 1 Vector-like (Dirac) fermion = R + R_bar
  | S_R   -- 1 Real scalar
  | S_C   -- 1 Complex scalar
  deriving DecidableEq, Repr

/-- Exact multiplet specification: species, SU(3) Dynkin labels (p, q), SU(2) dim d2, and 6*Y. -/
structure Multiplet where
  species : Species
  p : Nat
  q : Nat
  d2 : Nat
  sixY : Int

/-- Hypercharge Y = sixY / 6 as a rational number. -/
def Multiplet.Y (m : Multiplet) : Rat :=
  (m.sixY : Rat) / 6

/-- GUT-normalized U(1)_Y Casimir/Dynkin factor C1 = S1 = (3/5) * Y^2. -/
def Multiplet.S1 (m : Multiplet) : Rat :=
  (3 / 5 : Rat) * (m.Y * m.Y)

/-- SU(3) dimension of the multiplet. -/
def Multiplet.d3 (m : Multiplet) : Nat := su3_dim m.p m.q

/-- Exact 1-loop beta-function shift (db1, db2, db3) for a single multiplet. -/
def db1 (m : Multiplet) : Rat :=
  let base := (m.d3 : Rat) * (m.d2 : Rat) * m.S1
  match m.species with
  | .F_M  => (2 / 3 : Rat) * base
  | .F_VL => (4 / 3 : Rat) * base
  | .S_R  => (1 / 6 : Rat) * base
  | .S_C  => (1 / 3 : Rat) * base

def db2 (m : Multiplet) : Rat :=
  let base := (m.d3 : Rat) * su2_S2 m.d2
  match m.species with
  | .F_M  => (2 / 3 : Rat) * base
  | .F_VL => (4 / 3 : Rat) * base
  | .S_R  => (1 / 6 : Rat) * base
  | .S_C  => (1 / 3 : Rat) * base

def db3 (m : Multiplet) : Rat :=
  let base := (m.d2 : Rat) * su3_S2 m.p m.q
  match m.species with
  | .F_M  => (2 / 3 : Rat) * base
  | .F_VL => (4 / 3 : Rat) * base
  | .S_R  => (1 / 6 : Rat) * base
  | .S_C  => (1 / 3 : Rat) * base

/-- Adjoint Casimir C2(G_a) for a ∈ {0, 1, 2} corresponding to {U(1), SU(2), SU(3)}. -/
def adj_C2 : Fin 3 → Rat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

/-- Multiplet Casimir C2(R_a) for a ∈ {0, 1, 2}. -/
def Multiplet.C2_a (m : Multiplet) : Fin 3 → Rat
  | ⟨0, _⟩ => m.S1
  | ⟨1, _⟩ => su2_C2 m.d2
  | ⟨2, _⟩ => su3_C2 m.p m.q

/-- Multiplet total Dynkin weight S_a(R_a) * prod_{c ≠ a} d_c for a ∈ {0, 1, 2}. -/
def Multiplet.S_tot (m : Multiplet) : Fin 3 → Rat
  | ⟨0, _⟩ => (m.d3 : Rat) * (m.d2 : Rat) * m.S1
  | ⟨1, _⟩ => (m.d3 : Rat) * su2_S2 m.d2
  | ⟨2, _⟩ => (m.d2 : Rat) * su3_S2 m.p m.q

/-- Exact 2-loop Machacek-Vaughn gauge beta-matrix contribution dB_{ab} for a multiplet. -/
def dB (m : Multiplet) (a b : Fin 3) : Rat :=
  let Sa := m.S_tot a
  let Cb := m.C2_a b
  let CGa := if a = b then adj_C2 a else 0
  match m.species with
  | .F_M  => ((10 / 3 : Rat) * CGa + 2 * Cb) * Sa
  | .F_VL => 2 * (((10 / 3 : Rat) * CGa + 2 * Cb) * Sa)
  | .S_R  => (((1 / 3 : Rat) * CGa + 2 * Cb) * Sa)
  | .S_C  => (((2 / 3 : Rat) * CGa + 4 * Cb) * Sa)

/-- Exact thermal effective degrees of freedom dof_th = g_*. -/
def dof_th (m : Multiplet) : Rat :=
  let comps : Rat := (m.d3 : Rat) * (m.d2 : Rat)
  match m.species with
  | .F_M  => (7 / 4 : Rat) * comps
  | .F_VL => (7 / 2 : Rat) * comps
  | .S_R  => comps
  | .S_C  => 2 * comps

/-- Exact physical species count dof_sp = N_sp. -/
def dof_sp (m : Multiplet) : Nat :=
  let comps : Nat := m.d3 * m.d2
  match m.species with
  | .F_M  => 2 * comps
  | .F_VL => 4 * comps
  | .S_R  => comps
  | .S_C  => 2 * comps

/-- Witten SU(2) global anomaly parity contribution (mod 2) of a multiplet. -/
def multiplet_witten_mod2 (m : Multiplet) : Nat :=
  match m.species with
  | .F_M  => (m.d3 * witten_index m.d2) % 2
  | .F_VL => 0  -- vector-like pair R + R_bar contributes 2 * d3 * witten_index(d2) ≡ 0 (mod 2)
  | .S_R  => 0  -- scalar: no fermion Witten anomaly
  | .S_C  => 0  -- scalar: no fermion Witten anomaly

/-- Perturbative anomaly vector (A_SU3^3, A_SU3^2_U1, A_SU2^2_U1, A_grav_U1, A_U1^3)
    contributed by a single multiplet (vector-like and scalar states contribute identically 0). -/
def multiplet_pert_anomalies (m : Multiplet) : Int × Rat × Rat × Rat × Rat :=
  match m.species with
  | .F_M =>
      ( (m.d2 : Int) * su3_A m.p m.q,
        (m.d2 : Rat) * su3_S2 m.p m.q * m.Y,
        (m.d3 : Rat) * su2_S2 m.d2 * m.Y,
        (m.d3 : Rat) * (m.d2 : Rat) * m.Y,
        (m.d3 : Rat) * (m.d2 : Rat) * (m.Y * m.Y * m.Y) )
  | .F_VL => (0, 0, 0, 0, 0)
  | .S_R  => (0, 0, 0, 0, 0)
  | .S_C  => (0, 0, 0, 0, 0)

/-- Sum of 1-loop shifts over a list of multiplets. -/
def sum_db1 (ms : List Multiplet) : Rat := ms.foldl (fun acc m => acc + db1 m) 0
def sum_db2 (ms : List Multiplet) : Rat := ms.foldl (fun acc m => acc + db2 m) 0
def sum_db3 (ms : List Multiplet) : Rat := ms.foldl (fun acc m => acc + db3 m) 0
def sum_dB (ms : List Multiplet) (a b : Fin 3) : Rat := ms.foldl (fun acc m => acc + dB m a b) 0
def sum_dof_th (ms : List Multiplet) : Rat := ms.foldl (fun acc m => acc + dof_th m) 0
def sum_dof_sp (ms : List Multiplet) : Nat := ms.foldl (fun acc m => acc + dof_sp m) 0

-- Standard Model 1-generation Weyl fermions + Higgs doublet
def sm_Q  : Multiplet := ⟨.F_M, 1, 0, 2,  1⟩  -- (3, 2, +1/6)
def sm_uc : Multiplet := ⟨.F_M, 0, 1, 1, -4⟩  -- (3bar, 1, -2/3)
def sm_dc : Multiplet := ⟨.F_M, 0, 1, 1,  2⟩  -- (3bar, 1, +1/3)
def sm_L  : Multiplet := ⟨.F_M, 0, 0, 2, -3⟩  -- (1, 2, -1/2)
def sm_ec : Multiplet := ⟨.F_M, 0, 0, 1,  6⟩  -- (1, 1, +1)
def sm_H  : Multiplet := ⟨.S_C, 0, 0, 2,  3⟩  -- (1, 2, +1/2)

def sm_gen : List Multiplet := [sm_Q, sm_uc, sm_dc, sm_L, sm_ec]
def sm_matter : List Multiplet := sm_gen ++ sm_gen ++ sm_gen ++ [sm_H]

/-- Pure gauge 1-loop beta coefficients (-11/3 * C2(G_a)). -/
def b_gauge : Fin 3 → Rat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => -22 / 3
  | ⟨2, _⟩ => -11

/-- Pure gauge 2-loop beta coefficients (-34/3 * C2(G_a)^2) on diagonal. -/
def B_gauge (a b : Fin 3) : Rat :=
  if a = b then (-34 / 3 : Rat) * (adj_C2 a * adj_C2 a) else 0

def b_SM : Rat × Rat × Rat :=
  (b_gauge ⟨0, by decide⟩ + sum_db1 sm_matter,
   b_gauge ⟨1, by decide⟩ + sum_db2 sm_matter,
   b_gauge ⟨2, by decide⟩ + sum_db3 sm_matter)

def B_SM (a b : Fin 3) : Rat :=
  B_gauge a b + sum_dB sm_matter a b

-- Champion A: S_R(8, 1, 0) + F_VL(3, 2, 1/6)
def champA_SR8 : Multiplet := ⟨.S_R, 1, 1, 1, 0⟩
def champA_FVL32 : Multiplet := ⟨.F_VL, 1, 0, 2, 1⟩
def championA : List Multiplet := [champA_SR8, champA_FVL32]

-- Champion B: F_VL(6bar, 1, 2/3) + F_M(1, 5, 0)
def champB_FVL6b : Multiplet := ⟨.F_VL, 0, 2, 1, 4⟩
def champB_FM5 : Multiplet := ⟨.F_M, 0, 0, 5, 0⟩
def championB : List Multiplet := [champB_FVL6b, champB_FM5]

-- Type-I Seesaw: N_R = F_M(1, 1, 0)
def seesaw_typeI : Multiplet := ⟨.F_M, 0, 0, 1, 0⟩

-- Type-III Seesaw: Sigma = F_M(1, 3, 0)
def seesaw_typeIII : Multiplet := ⟨.F_M, 0, 0, 3, 0⟩

/-- Helper: exhaustive case split over Fin 3 without Mathlib. -/
private theorem fin3_forall (P : Fin 3 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ x : Fin 3, P x := by
  intro ⟨n, hn⟩
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

/-- Theorem 6 (Exact Standard Model 1-Loop b_SM & 2-Loop B_SM Coefficients + Z6 Compatibility):
    Derived directly from the general Machacek-Vaughn formulas applied to 3 SM generations + Higgs. -/
theorem sm_machacek_vaughn_exact :
    b_SM = (41 / 10, -19 / 6, -7) ∧
    B_SM ⟨0, by decide⟩ ⟨0, by decide⟩ = 199 / 50 ∧
    B_SM ⟨0, by decide⟩ ⟨1, by decide⟩ = 27 / 10 ∧
    B_SM ⟨0, by decide⟩ ⟨2, by decide⟩ = 44 / 5 ∧
    B_SM ⟨1, by decide⟩ ⟨0, by decide⟩ = 9 / 10 ∧
    B_SM ⟨1, by decide⟩ ⟨1, by decide⟩ = 35 / 6 ∧
    B_SM ⟨1, by decide⟩ ⟨2, by decide⟩ = 12 ∧
    B_SM ⟨2, by decide⟩ ⟨0, by decide⟩ = 11 / 10 ∧
    B_SM ⟨2, by decide⟩ ⟨1, by decide⟩ = 9 / 2 ∧
    B_SM ⟨2, by decide⟩ ⟨2, by decide⟩ = -26 ∧
    (∀ m ∈ sm_matter, z6_compatible m.p m.q m.d2 m.sixY) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold b_SM b_gauge sum_db1 sum_db2 sum_db3 sm_matter sm_gen
      sm_Q sm_uc sm_dc sm_L sm_ec sm_H db1 db2 db3 Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2
    simp only [List.cons_append, List.nil_append, List.foldl]
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  · unfold B_SM B_gauge sum_dB sm_matter sm_gen sm_Q sm_uc sm_dc sm_L sm_ec sm_H
      dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.cons_append, List.nil_append, List.foldl]
    grind
  · unfold B_SM B_gauge sum_dB sm_matter sm_gen sm_Q sm_uc sm_dc sm_L sm_ec sm_H
      dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.cons_append, List.nil_append, List.foldl]
    grind
  · unfold B_SM B_gauge sum_dB sm_matter sm_gen sm_Q sm_uc sm_dc sm_L sm_ec sm_H
      dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.cons_append, List.nil_append, List.foldl]
    grind
  · unfold B_SM B_gauge sum_dB sm_matter sm_gen sm_Q sm_uc sm_dc sm_L sm_ec sm_H
      dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.cons_append, List.nil_append, List.foldl]
    grind
  · unfold B_SM B_gauge sum_dB sm_matter sm_gen sm_Q sm_uc sm_dc sm_L sm_ec sm_H
      dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.cons_append, List.nil_append, List.foldl]
    grind
  · unfold B_SM B_gauge sum_dB sm_matter sm_gen sm_Q sm_uc sm_dc sm_L sm_ec sm_H
      dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.cons_append, List.nil_append, List.foldl]
    grind
  · unfold B_SM B_gauge sum_dB sm_matter sm_gen sm_Q sm_uc sm_dc sm_L sm_ec sm_H
      dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.cons_append, List.nil_append, List.foldl]
    grind
  · unfold B_SM B_gauge sum_dB sm_matter sm_gen sm_Q sm_uc sm_dc sm_L sm_ec sm_H
      dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.cons_append, List.nil_append, List.foldl]
    grind
  · unfold B_SM B_gauge sum_dB sm_matter sm_gen sm_Q sm_uc sm_dc sm_L sm_ec sm_H
      dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.cons_append, List.nil_append, List.foldl]
    grind
  · intro m hm
    simp only [sm_matter, sm_gen, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (((h | h | h | h | h) | (h | h | h | h | h)) | (h | h | h | h | h)) | h <;>
      subst h <;> unfold z6_compatible <;> decide

/-- Theorem 7 (Champion A Exact Invariants, Z6 Compatibility & Anomaly Closure):
    S_R(8, 1, 0) + F_VL(3, 2, 1/6) yields db = (2/15, 2, 11/6), dof_th = 29, dof_sp = 32,
    full Z6 compatibility, zero Witten anomaly, and identically zero perturbative anomalies. -/
theorem championA_exact :
    sum_db1 championA = 2 / 15 ∧
    sum_db2 championA = 2 ∧
    sum_db3 championA = 11 / 6 ∧
    sum_dof_th championA = 29 ∧
    sum_dof_sp championA = 32 ∧
    z6_compatible champA_SR8.p champA_SR8.q champA_SR8.d2 champA_SR8.sixY ∧
    z6_compatible champA_FVL32.p champA_FVL32.q champA_FVL32.d2 champA_FVL32.sixY ∧
    multiplet_witten_mod2 champA_SR8 = 0 ∧
    multiplet_witten_mod2 champA_FVL32 = 0 ∧
    multiplet_pert_anomalies champA_SR8 = (0, 0, 0, 0, 0) ∧
    multiplet_pert_anomalies champA_FVL32 = (0, 0, 0, 0, 0) := by
  unfold championA champA_SR8 champA_FVL32 sum_db1 sum_db2 sum_db3 sum_dof_th sum_dof_sp
    db1 db2 db3 dof_th dof_sp Multiplet.d3 Multiplet.S1 Multiplet.Y
    su3_S2 su3_C2 su3_dim su2_S2 z6_compatible multiplet_witten_mod2 multiplet_pert_anomalies
  simp only [List.foldl]
  refine ⟨by grind, by grind, by grind, by grind, by decide, by decide, by decide,
    by decide, by decide, trivial, trivial⟩

/-- Theorem 8 (Champion B Exact Invariants, Z6 Compatibility & Anomaly Closure):
    F_VL(6bar, 1, 2/3) + F_M(1, 5, 0) yields db = (32/15, 20/3, 10/3), dof_th = 119/4,
    dof_sp = 34, full Z6 compatibility, zero Witten anomaly, and zero perturbative anomalies. -/
theorem championB_exact :
    sum_db1 championB = 32 / 15 ∧
    sum_db2 championB = 20 / 3 ∧
    sum_db3 championB = 10 / 3 ∧
    sum_dof_th championB = 119 / 4 ∧
    sum_dof_sp championB = 34 ∧
    z6_compatible champB_FVL6b.p champB_FVL6b.q champB_FVL6b.d2 champB_FVL6b.sixY ∧
    z6_compatible champB_FM5.p champB_FM5.q champB_FM5.d2 champB_FM5.sixY ∧
    multiplet_witten_mod2 champB_FVL6b = 0 ∧
    multiplet_witten_mod2 champB_FM5 = 0 ∧
    multiplet_pert_anomalies champB_FVL6b = (0, 0, 0, 0, 0) ∧
    multiplet_pert_anomalies champB_FM5 = (0, 0, 0, 0, 0) := by
  unfold championB champB_FVL6b champB_FM5 sum_db1 sum_db2 sum_db3 sum_dof_th sum_dof_sp
    db1 db2 db3 dof_th dof_sp z6_compatible multiplet_witten_mod2 multiplet_pert_anomalies
    Multiplet.d3 Multiplet.S1 Multiplet.Y su3_S2 su3_C2 su3_dim su2_S2 su3_A su3_A_num witten_index
  simp only [List.foldl]
  refine ⟨by grind, by grind, by grind, by grind, by decide, by decide, by decide,
    by decide, by decide, trivial, ?_⟩
  refine Prod.ext (by decide) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))

/-- Theorem 9 (Type-I Seesaw Gauge-Unification Invariance):
    Right-handed neutrino N_R = F_M(1, 1, 0) leaves all 1-loop and 2-loop gauge beta
    coefficients identically unchanged (db = 0, dB = 0), adds dof_th = 7/4, dof_sp = 2,
    and is Z6-compatible and completely anomaly-free. -/
theorem seesaw_typeI_gauge_invariance :
    db1 seesaw_typeI = 0 ∧
    db2 seesaw_typeI = 0 ∧
    db3 seesaw_typeI = 0 ∧
    (∀ a b : Fin 3, dB seesaw_typeI a b = 0) ∧
    dof_th seesaw_typeI = 7 / 4 ∧
    dof_sp seesaw_typeI = 2 ∧
    z6_compatible seesaw_typeI.p seesaw_typeI.q seesaw_typeI.d2 seesaw_typeI.sixY ∧
    multiplet_witten_mod2 seesaw_typeI = 0 ∧
    multiplet_pert_anomalies seesaw_typeI = (0, 0, 0, 0, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold seesaw_typeI db1 Multiplet.d3 Multiplet.S1 Multiplet.Y su3_dim; grind
  · unfold seesaw_typeI db2 Multiplet.d3 su3_dim su2_S2; grind
  · unfold seesaw_typeI db3 su3_S2 su3_C2 su3_dim; grind
  · refine fin3_forall _ ?_ ?_ ?_ <;> refine fin3_forall _ ?_ ?_ ?_ <;> (
      unfold seesaw_typeI dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1
        Multiplet.Y su3_S2 su3_C2 su3_dim su2_S2 su2_C2
      grind)
  · unfold seesaw_typeI dof_th Multiplet.d3 su3_dim; grind
  · decide
  · unfold z6_compatible seesaw_typeI; decide
  · decide
  · unfold seesaw_typeI multiplet_pert_anomalies Multiplet.d3 Multiplet.Y
      su3_A su3_A_num su3_S2 su3_C2 su3_dim su2_S2
    refine Prod.ext (by decide) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))

/-- Theorem 10 (Type-III Seesaw Exact Shifts, Z6 Compatibility & Anomaly Closure):
    Adjoint fermion triplet F_M(1, 3, 0) yields db = (0, 4/3, 0), dB_22 = 64/3 (and all other
    dB_{ab} = 0), dof_th = 21/4, dof_sp = 6, Z6 compatibility, and zero anomalies. -/
theorem seesaw_typeIII_exact :
    db1 seesaw_typeIII = 0 ∧
    db2 seesaw_typeIII = 4 / 3 ∧
    db3 seesaw_typeIII = 0 ∧
    dB seesaw_typeIII ⟨1, by decide⟩ ⟨1, by decide⟩ = 64 / 3 ∧
    (∀ a b : Fin 3, ¬(a = ⟨1, by decide⟩ ∧ b = ⟨1, by decide⟩) → dB seesaw_typeIII a b = 0) ∧
    dof_th seesaw_typeIII = 21 / 4 ∧
    dof_sp seesaw_typeIII = 6 ∧
    z6_compatible seesaw_typeIII.p seesaw_typeIII.q seesaw_typeIII.d2 seesaw_typeIII.sixY ∧
    multiplet_witten_mod2 seesaw_typeIII = 0 ∧
    multiplet_pert_anomalies seesaw_typeIII = (0, 0, 0, 0, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold seesaw_typeIII db1 Multiplet.d3 Multiplet.S1 Multiplet.Y su3_dim; grind
  · unfold seesaw_typeIII db2 Multiplet.d3 su3_dim su2_S2; grind
  · unfold seesaw_typeIII db3 su3_S2 su3_C2 su3_dim; grind
  · unfold seesaw_typeIII dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3
      su3_dim su2_S2 su2_C2; grind
  · refine fin3_forall _ ?_ ?_ ?_ <;> refine fin3_forall _ ?_ ?_ ?_ <;> intro hne
    all_goals
      try (exfalso; exact hne ⟨rfl, rfl⟩)
      try (
        unfold seesaw_typeIII dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1
          Multiplet.Y su3_S2 su3_C2 su3_dim su2_S2 su2_C2
        grind)
  · unfold seesaw_typeIII dof_th Multiplet.d3 su3_dim; grind
  · decide
  · unfold z6_compatible seesaw_typeIII; decide
  · decide
  · unfold seesaw_typeIII multiplet_pert_anomalies Multiplet.d3 Multiplet.Y
      su3_A su3_A_num su3_S2 su3_C2 su3_dim su2_S2
    refine Prod.ext (by decide) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))

/-- Theorem 11 (Champion A + Champion B Exact 2-Loop Diagonal Shifts Check):
    Verifies exact rational 2-loop diagonal entries dB_33 for Champion A (S_R(8,1,0) + F_VL(3,2,1/6))
    and Champion B (F_VL(6bar,1,2/3) + F_M(1,5,0)), plus dB_22 for Champion B's quintuplet. -/
theorem champions_twoloop_benchmarks :
    sum_dB championA ⟨2, by decide⟩ ⟨2, by decide⟩ = 139 / 3 ∧
    sum_dB championB ⟨2, by decide⟩ ⟨2, by decide⟩ = 250 / 3 ∧
    sum_dB championB ⟨1, by decide⟩ ⟨1, by decide⟩ = 560 / 3 := by
  unfold championA championB champA_SR8 champA_FVL32 champB_FVL6b champB_FM5
    sum_dB dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3
    su3_S2 su3_C2 su3_dim su2_S2 su2_C2
  simp only [List.foldl]
  refine ⟨by grind, by grind, by grind⟩

/-! ============================================================================
    PILLAR 4 — Exact Structural Unification, Proton-Decay & Species-Scale Bounds
    ============================================================================ -/

/-- Helper: positive quotient of positive rationals. -/
private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

/-- Helper: non-negative product of non-negative rationals. -/
private theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases Rat.le_iff_lt_or_eq.mp ha with hlt | rfl
  · rcases Rat.le_iff_lt_or_eq.mp hb with hltb | rfl
    · exact Rat.le_of_lt (Rat.mul_pos hlt hltb)
    · grind
  · grind

/-- Helper: non-negative quotient of non-negative numerator and positive denominator. -/
private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact rat_mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

/-- Theorem 12 (Colored State Necessity for Raising M_13 at 1-Loop):
    Given a1_0 > a3_0, b1_SM > 0 > b3_SM, and any color-singlet BSM extension (db3 = 0,
    db1 >= 0) entering at 0 <= t_BSM <= t_13_SM, the exact 1-loop (alpha_1, alpha_3)
    crossing scale t_13_BSM satisfies t_BSM <= t_13_BSM <= t_13_SM (with strict inequality
    t_13_BSM < t_13_SM whenever db1 > 0 and t_BSM < t_13_SM). Thus db3 > 0 is strictly
    necessary to raise M_GUT above the Standard Model ceiling! -/
theorem colored_state_necessity_1loop
    (a1_0 a3_0 b1_SM b3_SM db1_bsm t_BSM : Rat)
    (ha : a1_0 > a3_0) (hb1 : b1_SM > 0) (hb3 : b3_SM < 0)
    (hdb1 : db1_bsm ≥ 0) (ht0 : 0 ≤ t_BSM)
    (ht_le : t_BSM ≤ (a1_0 - a3_0) / (b1_SM - b3_SM)) :
    let t_13_SM := (a1_0 - a3_0) / (b1_SM - b3_SM)
    let t_13_BSM := (a1_0 - a3_0 + db1_bsm * t_BSM) / (b1_SM - b3_SM + db1_bsm)
    (a1_0 - b1_SM * t_13_BSM - db1_bsm * (t_13_BSM - t_BSM) = a3_0 - b3_SM * t_13_BSM) ∧
    t_BSM ≤ t_13_BSM ∧
    t_13_BSM ≤ t_13_SM ∧
    (db1_bsm > 0 → t_BSM < t_13_SM → t_13_BSM < t_13_SM) := by
  dsimp only
  have _ := ha
  have _ := ht0
  let B := b1_SM - b3_SM
  have hB_pos : 0 < B := by grind
  have hBdb_pos : 0 < B + db1_bsm := by grind
  have hB_ne : B ≠ 0 := by grind
  have hBdb_ne : B + db1_bsm ≠ 0 := by grind
  have hcross :
      a1_0 - b1_SM * ((a1_0 - a3_0 + db1_bsm * t_BSM) / (B + db1_bsm)) -
        db1_bsm * ((a1_0 - a3_0 + db1_bsm * t_BSM) / (B + db1_bsm) - t_BSM) =
      a3_0 - b3_SM * ((a1_0 - a3_0 + db1_bsm * t_BSM) / (B + db1_bsm)) := by
    grind
  have hdiff_SM :
      (a1_0 - a3_0) / B - (a1_0 - a3_0 + db1_bsm * t_BSM) / (B + db1_bsm) =
      (db1_bsm * ((a1_0 - a3_0) / B - t_BSM)) / (B + db1_bsm) := by
    grind
  have hdiff_BSM :
      (a1_0 - a3_0 + db1_bsm * t_BSM) / (B + db1_bsm) - t_BSM =
      (B * ((a1_0 - a3_0) / B - t_BSM)) / (B + db1_bsm) := by
    grind
  have hgap_nonneg : 0 ≤ (a1_0 - a3_0) / B - t_BSM := by grind
  have hge_BSM : t_BSM ≤ (a1_0 - a3_0 + db1_bsm * t_BSM) / (B + db1_bsm) := by
    have hnum : 0 ≤ B * ((a1_0 - a3_0) / B - t_BSM) :=
      rat_mul_nonneg (Rat.le_of_lt hB_pos) hgap_nonneg
    have hq : 0 ≤ (B * ((a1_0 - a3_0) / B - t_BSM)) / (B + db1_bsm) :=
      rat_div_nonneg hnum hBdb_pos
    rw [← hdiff_BSM] at hq
    grind
  have hle_SM : (a1_0 - a3_0 + db1_bsm * t_BSM) / (B + db1_bsm) ≤ (a1_0 - a3_0) / B := by
    have hnum : 0 ≤ db1_bsm * ((a1_0 - a3_0) / B - t_BSM) :=
      rat_mul_nonneg hdb1 hgap_nonneg
    have hq : 0 ≤ (db1_bsm * ((a1_0 - a3_0) / B - t_BSM)) / (B + db1_bsm) :=
      rat_div_nonneg hnum hBdb_pos
    rw [← hdiff_SM] at hq
    grind
  have hstrict : db1_bsm > 0 → t_BSM < (a1_0 - a3_0) / B →
      (a1_0 - a3_0 + db1_bsm * t_BSM) / (B + db1_bsm) < (a1_0 - a3_0) / B := by
    intro hdb_pos hgap_pos
    have hnum : 0 < db1_bsm * ((a1_0 - a3_0) / B - t_BSM) :=
      Rat.mul_pos hdb_pos (by grind)
    have hq : 0 < (db1_bsm * ((a1_0 - a3_0) / B - t_BSM)) / (B + db1_bsm) :=
      rat_div_pos hnum hBdb_pos
    rw [← hdiff_SM] at hq
    grind
  exact ⟨hcross, hge_BSM, hle_SM, hstrict⟩

/-- Theorem 13 (Nath-Fileviez Perez Eq. A.5 Exact Fourfold Identity):
    Proves (1 / (16 * pi)) * (4 * pi^2) = pi / 4 = 4 * (pi / 16) for all pi ≠ 0,
    certifying the exact 4x prefactor correction in the proton-decay width formula. -/
theorem nath_eq_a5_fourfold_identity (pi : Rat) (hpi : pi ≠ 0) :
    (1 / (16 * pi)) * (4 * (pi * pi)) = pi / 4 ∧ pi / 4 = 4 * (pi / 16) := by
  exact ⟨by grind, by grind⟩

/-- Exact 1-loop B-test unification ratio B = (b2 - b3) / (b1 - b2). -/
def B_test (b1 b2 b3 : Rat) : Rat :=
  (b2 - b3) / (b1 - b2)

/-- Theorem 14 (Proton-Lifetime Quartic Scaling, Species-Scale Monotonicity & Exact B-Test Ratios):
    (a) Monotone quartic scaling M_1^4 / alpha_1^2 < M_2^4 / alpha_2^2 for M_1 < M_2, alpha_1 >= alpha_2 > 0;
    (b) Strict species-scale monotonicity M_Pl^2 / N_2 < M_Pl^2 / N_1 for 0 < N_1 < N_2;
    (c) Exact 1-loop B-test ratios for SM (115/218 < 71/100), Champion A (20/27 > 73/100),
        and Champion B (215/82 > 73/100), proving both champions cross the exact [0.71, 0.73]
        unification band from below. -/
theorem proton_lifetime_quartic_scaling_and_species_monotonicity :
    (∀ M1 M2 alpha1 alpha2 : Rat,
      0 < M1 → M1 < M2 → 0 < alpha2 → alpha2 ≤ alpha1 →
      (M1 * M1 * M1 * M1) / (alpha1 * alpha1) < (M2 * M2 * M2 * M2) / (alpha2 * alpha2)) ∧
    (∀ M_Pl N1 N2 : Rat,
      0 < M_Pl → 0 < N1 → N1 < N2 →
      (M_Pl * M_Pl) / N2 < (M_Pl * M_Pl) / N1) ∧
    (let B_SM_val := B_test b_SM.1 b_SM.2.1 b_SM.2.2
     let B_A_val := B_test (b_SM.1 + sum_db1 championA) (b_SM.2.1 + sum_db2 championA) (b_SM.2.2 + sum_db3 championA)
     let B_B_val := B_test (b_SM.1 + sum_db1 championB) (b_SM.2.1 + sum_db2 championB) (b_SM.2.2 + sum_db3 championB)
     B_SM_val = 115 / 218 ∧
     B_A_val = 20 / 27 ∧
     B_B_val = 215 / 82 ∧
     B_SM_val < 71 / 100 ∧
     73 / 100 < B_A_val ∧
     B_A_val < B_B_val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M1 M2 alpha1 alpha2 hM1 hM12 ha2 ha12
    have hM2 : 0 < M2 := by grind
    have ha1 : 0 < alpha1 := by grind
    have hM1_sq : 0 < M1 * M1 := Rat.mul_pos hM1 hM1
    have hM2_sq : 0 < M2 * M2 := Rat.mul_pos hM2 hM2
    have hM_sq_lt : M1 * M1 < M2 * M2 := by
      have h1 : M1 * M1 < M2 * M1 := Rat.mul_lt_mul_of_pos_right hM12 hM1
      have h2 : M2 * M1 < M2 * M2 := Rat.mul_lt_mul_of_pos_left hM12 hM2
      grind
    have hM4_lt : M1 * M1 * M1 * M1 < M2 * M2 * M2 * M2 := by
      have h1 : (M1 * M1) * (M1 * M1) < (M2 * M2) * (M1 * M1) :=
        Rat.mul_lt_mul_of_pos_right hM_sq_lt hM1_sq
      have h2 : (M2 * M2) * (M1 * M1) < (M2 * M2) * (M2 * M2) :=
        Rat.mul_lt_mul_of_pos_left hM_sq_lt hM2_sq
      grind
    have ha1_sq : 0 < alpha1 * alpha1 := Rat.mul_pos ha1 ha1
    have ha2_sq : 0 < alpha2 * alpha2 := Rat.mul_pos ha2 ha2
    have ha_sq_le : alpha2 * alpha2 ≤ alpha1 * alpha1 := by
      have hdiff : alpha1 * alpha1 - alpha2 * alpha2 = (alpha1 - alpha2) * (alpha1 + alpha2) := by
        grind
      have hnn : 0 ≤ (alpha1 - alpha2) * (alpha1 + alpha2) :=
        rat_mul_nonneg (by grind) (by grind)
      grind
    have hden_pos : 0 < (alpha1 * alpha1) * (alpha2 * alpha2) := Rat.mul_pos ha1_sq ha2_sq
    have hM1_4_pos : 0 < M1 * M1 * M1 * M1 := by
      have : (M1 * M1) * (M1 * M1) = M1 * M1 * M1 * M1 := by grind
      rw [← this]; exact Rat.mul_pos hM1_sq hM1_sq
    have hterm1 : 0 < (M2 * M2 * M2 * M2 - M1 * M1 * M1 * M1) * (alpha1 * alpha1) :=
      Rat.mul_pos (by grind) ha1_sq
    have hterm2 : 0 ≤ (M1 * M1 * M1 * M1) * (alpha1 * alpha1 - alpha2 * alpha2) :=
      rat_mul_nonneg (Rat.le_of_lt hM1_4_pos) (by grind)
    have hnum_pos : 0 < (M2 * M2 * M2 * M2) * (alpha1 * alpha1) -
        (M1 * M1 * M1 * M1) * (alpha2 * alpha2) := by
      have : (M2 * M2 * M2 * M2) * (alpha1 * alpha1) -
          (M1 * M1 * M1 * M1) * (alpha2 * alpha2) =
          (M2 * M2 * M2 * M2 - M1 * M1 * M1 * M1) * (alpha1 * alpha1) +
          (M1 * M1 * M1 * M1) * (alpha1 * alpha1 - alpha2 * alpha2) := by grind
      grind
    have hdiff : (M2 * M2 * M2 * M2) / (alpha2 * alpha2) -
        (M1 * M1 * M1 * M1) / (alpha1 * alpha1) =
        ((M2 * M2 * M2 * M2) * (alpha1 * alpha1) -
         (M1 * M1 * M1 * M1) * (alpha2 * alpha2)) /
        ((alpha1 * alpha1) * (alpha2 * alpha2)) := by
      have h1 : alpha1 * alpha1 ≠ 0 := by grind
      have h2 : alpha2 * alpha2 ≠ 0 := by grind
      grind
    have hq_pos := rat_div_pos hnum_pos hden_pos
    rw [← hdiff] at hq_pos
    grind
  · intro M_Pl N1 N2 hM hN1 hN12
    have hN2 : 0 < N2 := by grind
    have hM2 : 0 < M_Pl * M_Pl := Rat.mul_pos hM hM
    have hden : 0 < N1 * N2 := Rat.mul_pos hN1 hN2
    have hnum : 0 < (M_Pl * M_Pl) * (N2 - N1) := Rat.mul_pos hM2 (by grind)
    have hdiff : (M_Pl * M_Pl) / N1 - (M_Pl * M_Pl) / N2 =
        ((M_Pl * M_Pl) * (N2 - N1)) / (N1 * N2) := by
      have h1 : N1 ≠ 0 := by grind
      have h2 : N2 ≠ 0 := by grind
      grind
    have hq_pos := rat_div_pos hnum hden
    rw [← hdiff] at hq_pos
    grind
  · dsimp only
    have hbSM := sm_machacek_vaughn_exact.1
    have hA := championA_exact
    have hB := championB_exact
    have hb1 : b_SM.1 = 41 / 10 := congrArg Prod.fst hbSM
    have hb2 : b_SM.2.1 = -19 / 6 := congrArg (fun x => x.2.1) hbSM
    have hb3 : b_SM.2.2 = -7 := congrArg (fun x => x.2.2) hbSM
    rw [hb1, hb2, hb3, hA.1, hA.2.1, hA.2.2.1, hB.1, hB.2.1, hB.2.2.1]
    unfold B_test
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Alpöge Gate-4 Sideways Discovery: replace F_M(1,5,0) in Champion B with 3 copies of F_M(1,3,0). -/
def championB_3Sigma : List Multiplet :=
  [champB_FVL6b, seesaw_typeIII, seesaw_typeIII, seesaw_typeIII]

/-- Theorem 15 (Exact Type-III Slope-Inversion Law, Quintuplet Casimir, & SU(2)-Index Trade-Off):
    For Champion B (`F_VL(6bar,1,2/3) + F_M(1,5,0)`) augmented by `n` copies of `F_M(1,3,0)`,
    the UV 1-loop hypercharge-vs-SU(2) slope gap is identically `(41 - 20 n) / 15`:
      - `n = 0`: +41/15, `n = 1`: +7/5 (single-crossing Branch 0 via 5:1 SU(2)-index trade-off),
      - `n = 2`: +1/15 (marginal at 1-loop, inverted by `dB_{22}(1,5,0) = 560/3` creating a
        double-crossing Branch-1 unification root across `M_Sigma ∈ [1 TeV, M_Sigma^max]`),
      - `n = 3`: -19/15 < 0 (already inverted at 1-loop, creating Branch-1 unification for
        `M_Sigma ∈ [25.970 TeV, M_Sigma^max]` whose `M_5 → M_GUT` boundary is `championB_3Sigma`).
    Moreover, `db2(F_M(1,3,0)) / db2(F_M(1,5,0)) = 1/5`, yielding `(M5/M5_0)^5 ≈ M_GUT / M_Sigma`. -/
theorem type3_slope_inversion_and_quintuplet_casimir :
    (∀ n : Nat,
      (b_SM.1 + sum_db1 championB + (n : Rat) * db1 seesaw_typeIII) -
      (b_SM.2.1 + sum_db2 championB + (n : Rat) * db2 seesaw_typeIII) =
      (41 - 20 * (n : Rat)) / 15) ∧
    (b_SM.1 + sum_db1 championB + 1 * db1 seesaw_typeIII) -
      (b_SM.2.1 + sum_db2 championB + 1 * db2 seesaw_typeIII) = 7 / 5 ∧
    (b_SM.1 + sum_db1 championB + 2 * db1 seesaw_typeIII) -
      (b_SM.2.1 + sum_db2 championB + 2 * db2 seesaw_typeIII) = 1 / 15 ∧
    (b_SM.1 + sum_db1 championB + 3 * db1 seesaw_typeIII) -
      (b_SM.2.1 + sum_db2 championB + 3 * db2 seesaw_typeIII) = -19 / 15 ∧
    dB champB_FM5 1 1 = 560 / 3 ∧
    db2 seesaw_typeIII / db2 champB_FM5 = 1 / 5 := by
  have hSM := sm_machacek_vaughn_exact.1
  have hB := championB_exact
  have hS := seesaw_typeIII_exact
  have hb1 : b_SM.1 = 41 / 10 := congrArg Prod.fst hSM
  have hb2 : b_SM.2.1 = -19 / 6 := congrArg (fun x => x.2.1) hSM
  have hB1 : sum_db1 championB = 32 / 15 := hB.1
  have hB2 : sum_db2 championB = 20 / 3 := hB.2.1
  have hS1 : db1 seesaw_typeIII = 0 := hS.1
  have hS2 : db2 seesaw_typeIII = 4 / 3 := hS.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [hb1, hb2, hB1, hB2, hS1, hS2]
    grind
  · rw [hb1, hb2, hB1, hB2, hS1, hS2]; grind
  · rw [hb1, hb2, hB1, hB2, hS1, hS2]; grind
  · rw [hb1, hb2, hB1, hB2, hS1, hS2]; grind
  · unfold champB_FM5 dB adj_C2 Multiplet.S_tot Multiplet.C2_a Multiplet.d3
      su3_dim su2_S2 su2_C2; grind
  · unfold seesaw_typeIII champB_FM5 db2 Multiplet.d3 su3_dim su2_S2; grind

/-- Theorem 16 (Alpöge Gate-4 Sideways Discovery — `F_VL(6bar,1,2/3) + 3 × F_M(1,3,0)`):
    Replacing the quintuplet `F_M(1,5,0)` in Champion B with three Type-III triplets `3 × F_M(1,3,0)`
    preserves exact anomaly freedom and Z6 compatibility, eliminates the b1-b2 slope inversion
    (`b1_UV - b2_UV = 27/5 > 0`), and matches the exact 2-loop gauge invariants. -/
theorem championB_3Sigma_sideways_exact :
    sum_db1 championB_3Sigma = 32 / 15 ∧
    sum_db2 championB_3Sigma = 4 ∧
    sum_db3 championB_3Sigma = 10 / 3 ∧
    (b_SM.1 + sum_db1 championB_3Sigma) = 187 / 30 ∧
    (b_SM.2.1 + sum_db2 championB_3Sigma) = 5 / 6 ∧
    (b_SM.2.2 + sum_db3 championB_3Sigma) = -11 / 3 ∧
    (b_SM.1 + sum_db1 championB_3Sigma) - (b_SM.2.1 + sum_db2 championB_3Sigma) = 27 / 5 ∧
    sum_dB championB_3Sigma 0 0 = 128 / 75 ∧
    sum_dB championB_3Sigma 0 2 = 64 / 3 ∧
    sum_dB championB_3Sigma 1 1 = 64 ∧
    sum_dB championB_3Sigma 2 0 = 8 / 3 ∧
    sum_dB championB_3Sigma 2 2 = 250 / 3 ∧
    sum_dof_th championB_3Sigma = 147 / 4 ∧
    sum_dof_sp championB_3Sigma = 42 ∧
    multiplet_pert_anomalies champB_FVL6b = (0, 0, 0, 0, 0) ∧
    multiplet_pert_anomalies seesaw_typeIII = (0, 0, 0, 0, 0) ∧
    (multiplet_witten_mod2 champB_FVL6b + 3 * multiplet_witten_mod2 seesaw_typeIII) % 2 = 0 ∧
    z6_compatible 0 2 1 4 ∧ z6_compatible 0 0 3 0 := by
  have hSM := sm_machacek_vaughn_exact.1
  have hB := championB_exact
  have hS := seesaw_typeIII_exact
  have hb1 : b_SM.1 = 41 / 10 := congrArg Prod.fst hSM
  have hb2 : b_SM.2.1 = -19 / 6 := congrArg (fun x => x.2.1) hSM
  have hb3 : b_SM.2.2 = -7 := congrArg (fun x => x.2.2) hSM
  have hdb1 : sum_db1 championB_3Sigma = 32 / 15 := by
    unfold championB_3Sigma champB_FVL6b seesaw_typeIII sum_db1 db1
      Multiplet.d3 Multiplet.S1 Multiplet.Y su3_dim
    simp only [List.foldl]; grind
  have hdb2 : sum_db2 championB_3Sigma = 4 := by
    unfold championB_3Sigma champB_FVL6b seesaw_typeIII sum_db2 db2
      Multiplet.d3 su3_dim su2_S2
    simp only [List.foldl]; grind
  have hdb3 : sum_db3 championB_3Sigma = 10 / 3 := by
    unfold championB_3Sigma champB_FVL6b seesaw_typeIII sum_db3 db3
      su3_S2 su3_C2 su3_dim
    simp only [List.foldl]; grind
  refine ⟨hdb1, hdb2, hdb3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide,
    hB.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2, by decide, ?_, ?_⟩
  · rw [hb1, hdb1]; grind
  · rw [hb2, hdb2]; grind
  · rw [hb3, hdb3]; grind
  · rw [hb1, hb2, hdb1, hdb2]; grind
  · unfold championB_3Sigma champB_FVL6b seesaw_typeIII sum_dB dB adj_C2
      Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.foldl]; grind
  · unfold championB_3Sigma champB_FVL6b seesaw_typeIII sum_dB dB adj_C2
      Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.foldl]; grind
  · unfold championB_3Sigma champB_FVL6b seesaw_typeIII sum_dB dB adj_C2
      Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.foldl]; grind
  · unfold championB_3Sigma champB_FVL6b seesaw_typeIII sum_dB dB adj_C2
      Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.foldl]; grind
  · unfold championB_3Sigma champB_FVL6b seesaw_typeIII sum_dB dB adj_C2
      Multiplet.S_tot Multiplet.C2_a Multiplet.d3 Multiplet.S1 Multiplet.Y
      su3_S2 su3_C2 su3_dim su2_S2 su2_C2
    simp only [List.foldl]; grind
  · unfold championB_3Sigma champB_FVL6b seesaw_typeIII sum_dof_th dof_th Multiplet.d3 su3_dim
    simp only [List.foldl]; grind
  · unfold z6_compatible; decide
  · unfold z6_compatible; decide

/-- Theorem 17 (Convention-Invariant Exact 5× Type-III vs Type-I Higgs Destabilization Ratio):
    At fixed light neutrino mass `m_nu`, seesaw scale `M`, and Higgs VEV `v ≠ 0`, both the
    Pauli (`y_P^2 = 2 M m_nu / v^2`, `Δβ_λ = -10 y_P^4`) and half-Pauli (`y_H^2 = 8 M m_nu / v^2`,
    `Δβ_λ = -(5/8) y_H^4`) Type-III normalizations give the identical physical quartic slope
    `-40 M^2 m_nu^2 / v^4`, which is identically `5×` the Type-I slope `-8 M^2 m_nu^2 / v^4`. -/
theorem type3_vs_type1_physical_destabilization_5x :
    ∀ (m_nu M v : Rat), v ≠ 0 →
      let y1_sq := 2 * M * m_nu / (v * v)
      let y3P_sq := 2 * M * m_nu / (v * v)
      let y3H_sq := 8 * M * m_nu / (v * v)
      let blam_I := -2 * (y1_sq * y1_sq)
      let blam_IIIP := -10 * (y3P_sq * y3P_sq)
      let blam_IIIH := -(5 / 8 : Rat) * (y3H_sq * y3H_sq)
      blam_I = -8 * (M * M) * (m_nu * m_nu) / ((v * v) * (v * v)) ∧
      blam_IIIP = -40 * (M * M) * (m_nu * m_nu) / ((v * v) * (v * v)) ∧
      blam_IIIH = blam_IIIP ∧
      blam_IIIP = 5 * blam_I := by
  intro m_nu M v hv
  have hv2 : v * v ≠ 0 := by grind
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Theorem 18 (Explicit Non-Vacuity Witness Theorem):
    Constructively witnesses that the hypotheses of EVERY conditional theorem in this
    file are simultaneously satisfiable by concrete integer/rational values, ruling out
    any vacuous implication. -/
theorem m8_non_vacuity_witness :
    -- 1. Witness for Theorem 1 (witten_divisibility_and_parity): d = 2 (odd) and d = 4 (even)
    ((2 ≥ 1 ∧ witten_index 2 = 1 ∧ witten_index 2 % 2 = 1) ∧
     (4 ≥ 1 ∧ witten_index 4 = 10 ∧ witten_index 4 % 2 = 0)) ∧
    -- 2. Witness for Theorems 4 & 5: (d1, d2, d3) = (1, 2, 3), (Y1, Y2, Y3) = (5, -4, 1)
    --    satisfies ALL 3 anomaly equations (proving Theorem 4 is non-vacuous and that the
    --    Z6 charge quantization constraint is strictly necessary for Theorem 5!)
    ((0 : Int) < 1 ∧ (1 : Int) < 2 ∧ (2 : Int) < 3 ∧
     ((5 : Int) ≠ 0 ∨ (-4 : Int) ≠ 0 ∨ (1 : Int) ≠ 0) ∧
     (1 : Int) * 5 + 2 * (-4) + 3 * 1 = 0 ∧
     (1 : Int) * (1 * 1 - 1) * 5 + 2 * (2 * 2 - 1) * (-4) + 3 * (3 * 3 - 1) * 1 = 0 ∧
     (1 : Int) * (5 * 5 * 5) + 2 * ((-4) * (-4) * (-4)) + 3 * (1 * 1 * 1) = 0) ∧
    -- 3. Witness for Theorem 12 (colored_state_necessity_1loop): realistic SM values
    ((59 : Rat) > 17 / 2 ∧ (41 / 10 : Rat) > 0 ∧ (-7 : Rat) < 0 ∧
     (1 : Rat) ≥ 0 ∧ (0 : Rat) ≤ 1 ∧ (1 : Rat) ≤ (59 - 17 / 2) / (41 / 10 - (-7))) ∧
    -- 4. Witness for Theorem 13 (nath_eq_a5_fourfold_identity): pi = 355/113 ≠ 0
    ((355 / 113 : Rat) ≠ 0) ∧
    -- 5. Witness for Theorem 14 (proton lifetime & species scale monotonicity)
    ((0 : Rat) < 1 ∧ (1 : Rat) < 2 ∧ (0 : Rat) < 1 / 30 ∧ (1 / 30 : Rat) ≤ 1 / 25 ∧
     (0 : Rat) < 1 ∧ (0 : Rat) < 100 ∧ (100 : Rat) < 132) ∧
    -- 6. Witness for Theorem 17 (type3_vs_type1_physical_destabilization_5x): v = 246 ≠ 0
    ((246 : Rat) ≠ 0) := by
  refine ⟨⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩,
    ⟨by decide, by decide, by decide, Or.inl (by decide), by decide, by decide, by decide⟩,
    ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩,
    by grind,
    ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩,
    by grind⟩

end M8G3Unification

-- Axiom audit for every single public theorem in M8_G3_Unification.lean
#print axioms M8G3Unification.su3_A_divisible
#print axioms M8G3Unification.witten_divisibility_and_parity
#print axioms M8G3Unification.color_sextet_casimir_enhancement
#print axioms M8G3Unification.n3_anomaly_factorization
#print axioms M8G3Unification.n3_chiral_forces_d3_eq_sum
#print axioms M8G3Unification.n3_chiral_z6_parity_obstruction_universal
#print axioms M8G3Unification.sm_machacek_vaughn_exact
#print axioms M8G3Unification.championA_exact
#print axioms M8G3Unification.championB_exact
#print axioms M8G3Unification.seesaw_typeI_gauge_invariance
#print axioms M8G3Unification.seesaw_typeIII_exact
#print axioms M8G3Unification.champions_twoloop_benchmarks
#print axioms M8G3Unification.colored_state_necessity_1loop
#print axioms M8G3Unification.nath_eq_a5_fourfold_identity
#print axioms M8G3Unification.proton_lifetime_quartic_scaling_and_species_monotonicity
#print axioms M8G3Unification.type3_slope_inversion_and_quintuplet_casimir
#print axioms M8G3Unification.championB_3Sigma_sideways_exact
#print axioms M8G3Unification.type3_vs_type1_physical_destabilization_5x
#print axioms M8G3Unification.m8_non_vacuity_witness
