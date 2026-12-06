module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   "On classical solutions in the stabilization problem for nonholonomic control systems with
   time-varying feedback laws", arXiv:2503.18006 (v1), https://arxiv.org/abs/2503.18006, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312233. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18006.BrockettCounterexamples
import TauCeti.Analysis.ODE.Gronwall.Interior
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Weighted Homogeneous Polynomial Lyapunov Function `V_{4,6}` and Gauge Grönwall Estimate

Constructs the Kawski–Hermes weighted polynomial Lyapunov function
`brockettWeightedLyapunov` (`V_{4,6}(x) = (1/4) ∑_{j<4} x_j⁴ + (1/6) ∑_{r≥4} x_r⁶`) and the
associated homogeneous degree-4 polynomial gauge `homogGauge4` (`G(x) = ∑_{j<4} x_j⁴ +
∑_{r≥4} x_r¹⁰`), proves negative definiteness of `W_{4,6}` on `Metric.closedBall 0 (1 / 2)` for
`0 < |γ| < 1 / √420`, and proves the uniform one-period polynomial Grönwall bound for `homogGauge4`
along classical solutions of `(3.4)` at `p = 3`.
-/

@[expose] public section

open Set Filter Topology

namespace Papers.arxiv_2503_18006

/-! ### 1. Weighted Homogeneous Polynomial Lyapunov Function `V_{4,6}` and Gauge `G` -/

/-- Weighted polynomial Lyapunov function
`V_{4,6}(x) = (1/4)(x_0⁴ + x_1⁴ + x_2⁴ + x_3⁴) + (1/6)(x_4⁶ + … + x_9⁶)`
for the 10-state Brockett closed-loop system `(3.4)` at `p = 3`. -/
noncomputable def brockettWeightedLyapunov (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  (1 / 4) * (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 + x 3 ^ 4) +
    (1 / 6) * (x 4 ^ 6 + x 5 ^ 6 + x 6 ^ 6 + x 7 ^ 6 + x 8 ^ 6 + x 9 ^ 6)

lemma brockettWeightedLyapunov_def (x : EuclideanSpace ℝ (Fin 10)) :
    brockettWeightedLyapunov x =
      (1 / 4) * (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 + x 3 ^ 4) +
        (1 / 6) * (x 4 ^ 6 + x 5 ^ 6 + x 6 ^ 6 + x 7 ^ 6 + x 8 ^ 6 + x 9 ^ 6) := rfl

/-- Planar quartic sum `Q_4(x) = x_0⁴ + x_1⁴ + x_2⁴ + x_3⁴`. -/
def planarPow4 (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 + x 3 ^ 4

/-- Bracket tenth-power sum `Q_{10}(x) = x_4¹⁰ + … + x_9¹⁰`. -/
def bracketPow10 (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  x 4 ^ 10 + x 5 ^ 10 + x 6 ^ 10 + x 7 ^ 10 + x 8 ^ 10 + x 9 ^ 10

/-- Homogeneous polynomial gauge `G(x) = ∑_{j=0}^3 x_j⁴ + ∑_{r=4}^9 x_r¹⁰`. -/
def homogGauge4 (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  planarPow4 x + bracketPow10 x

/-- Homogeneous degree-1 scale `μ(x) = G(x)^{1/4}`. -/
noncomputable def homogMu (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  (homogGauge4 x) ^ (1 / 4 : ℝ)

lemma planarPow4_nonneg (x : EuclideanSpace ℝ (Fin 10)) : 0 ≤ planarPow4 x := by
  have h : ∀ j : Fin 10, 0 ≤ x j ^ 4 := fun j ↦ Even.pow_nonneg (by decide) _
  dsimp only [planarPow4]; linarith [h 0, h 1, h 2, h 3]

lemma bracketPow10_nonneg (x : EuclideanSpace ℝ (Fin 10)) : 0 ≤ bracketPow10 x := by
  have h : ∀ j : Fin 10, 0 ≤ x j ^ 10 := fun j ↦ Even.pow_nonneg (by decide) _
  dsimp only [bracketPow10]; linarith [h 4, h 5, h 6, h 7, h 8, h 9]

lemma homogGauge4_nonneg (x : EuclideanSpace ℝ (Fin 10)) : 0 ≤ homogGauge4 x :=
  add_nonneg (planarPow4_nonneg x) (bracketPow10_nonneg x)

lemma homogGauge4_zero : homogGauge4 0 = 0 := by
  simp [homogGauge4, planarPow4, bracketPow10]

lemma eq_zero_of_homogGauge4_eq_zero {x : EuclideanSpace ℝ (Fin 10)}
    (h : homogGauge4 x = 0) : x = 0 := by
  have p0 : 0 ≤ x 0 ^ 4 := Even.pow_nonneg (by decide) _
  have p1 : 0 ≤ x 1 ^ 4 := Even.pow_nonneg (by decide) _
  have p2 : 0 ≤ x 2 ^ 4 := Even.pow_nonneg (by decide) _
  have p3 : 0 ≤ x 3 ^ 4 := Even.pow_nonneg (by decide) _
  have p4 : 0 ≤ x 4 ^ 10 := Even.pow_nonneg (by decide) _
  have p5 : 0 ≤ x 5 ^ 10 := Even.pow_nonneg (by decide) _
  have p6 : 0 ≤ x 6 ^ 10 := Even.pow_nonneg (by decide) _
  have p7 : 0 ≤ x 7 ^ 10 := Even.pow_nonneg (by decide) _
  have p8 : 0 ≤ x 8 ^ 10 := Even.pow_nonneg (by decide) _
  have p9 : 0 ≤ x 9 ^ 10 := Even.pow_nonneg (by decide) _
  dsimp only [homogGauge4, planarPow4, bracketPow10] at h
  have z0 : x 0 = 0 := eq_zero_of_pow_eq_zero (n := 4) (by linarith)
  have z1 : x 1 = 0 := eq_zero_of_pow_eq_zero (n := 4) (by linarith)
  have z2 : x 2 = 0 := eq_zero_of_pow_eq_zero (n := 4) (by linarith)
  have z3 : x 3 = 0 := eq_zero_of_pow_eq_zero (n := 4) (by linarith)
  have z4 : x 4 = 0 := eq_zero_of_pow_eq_zero (n := 10) (by linarith)
  have z5 : x 5 = 0 := eq_zero_of_pow_eq_zero (n := 10) (by linarith)
  have z6 : x 6 = 0 := eq_zero_of_pow_eq_zero (n := 10) (by linarith)
  have z7 : x 7 = 0 := eq_zero_of_pow_eq_zero (n := 10) (by linarith)
  have z8 : x 8 = 0 := eq_zero_of_pow_eq_zero (n := 10) (by linarith)
  have z9 : x 9 = 0 := eq_zero_of_pow_eq_zero (n := 10) (by linarith)
  ext j; fin_cases j <;> assumption

lemma homogGauge4_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin 10)} (hx : x ≠ 0) :
    0 < homogGauge4 x :=
  lt_of_le_of_ne (homogGauge4_nonneg x) fun h ↦ hx (eq_zero_of_homogGauge4_eq_zero h.symm)

lemma homogMu_nonneg (x : EuclideanSpace ℝ (Fin 10)) : 0 ≤ homogMu x :=
  Real.rpow_nonneg (homogGauge4_nonneg x) _

lemma homogMu_pow4 (x : EuclideanSpace ℝ (Fin 10)) : homogMu x ^ 4 = homogGauge4 x := by
  dsimp only [homogMu]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (homogGauge4_nonneg x)]
  norm_num

lemma fin10_lt_four_cases {j : Fin 10} (hj : j.1 < 4) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> simp_all

lemma fin10_ge_four_cases {r : Fin 10} (hr : 4 ≤ r.1) :
    r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by
  fin_cases r <;> simp_all

lemma fin10_cases (i : Fin 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  fin_cases i <;> simp

lemma abs_planar_le_homogMu (x : EuclideanSpace ℝ (Fin 10)) {j : Fin 10} (hj : j.1 < 4) :
    |x j| ≤ homogMu x := by
  have hp : |x j| ^ 4 ≤ homogGauge4 x := by
    rw [Even.pow_abs (by decide)]
    have p0 : 0 ≤ x 0 ^ 4 := Even.pow_nonneg (by decide) _
    have p1 : 0 ≤ x 1 ^ 4 := Even.pow_nonneg (by decide) _
    have p2 : 0 ≤ x 2 ^ 4 := Even.pow_nonneg (by decide) _
    have p3 : 0 ≤ x 3 ^ 4 := Even.pow_nonneg (by decide) _
    have hb := bracketPow10_nonneg x
    dsimp only [homogGauge4, planarPow4]
    rcases fin10_lt_four_cases hj with rfl | rfl | rfl | rfl <;> linarith
  have h1 := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
    show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1

lemma abs_rpow_five_halves_le_homogMu (x : EuclideanSpace ℝ (Fin 10)) {r : Fin 10}
    (hr : 4 ≤ r.1) : |x r| ^ (5 / 2 : ℝ) ≤ homogMu x := by
  have hp10 : x r ^ 10 ≤ homogGauge4 x := by
    have p4 : 0 ≤ x 4 ^ 10 := Even.pow_nonneg (by decide) _
    have p5 : 0 ≤ x 5 ^ 10 := Even.pow_nonneg (by decide) _
    have p6 : 0 ≤ x 6 ^ 10 := Even.pow_nonneg (by decide) _
    have p7 : 0 ≤ x 7 ^ 10 := Even.pow_nonneg (by decide) _
    have p8 : 0 ≤ x 8 ^ 10 := Even.pow_nonneg (by decide) _
    have p9 : 0 ≤ x 9 ^ 10 := Even.pow_nonneg (by decide) _
    have hp := planarPow4_nonneg x
    dsimp only [homogGauge4, bracketPow10]
    rcases fin10_ge_four_cases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have h1 := Real.rpow_le_rpow (Even.pow_nonneg (by decide) _) hp10 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hlhs : (x r ^ 10) ^ (1 / 4 : ℝ) = |x r| ^ (5 / 2 : ℝ) := by
    rw [← Even.pow_abs (by decide : Even 10) (x r), ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  rwa [hlhs] at h1

lemma abs_pow5_le_homogMu_sq (x : EuclideanSpace ℝ (Fin 10)) {r : Fin 10}
    (hr : 4 ≤ r.1) : |x r ^ 5| ≤ homogMu x ^ 2 := by
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _)
    (abs_rpow_five_halves_le_homogMu x hr) 2
  have hlhs : (|x r| ^ (5 / 2 : ℝ)) ^ 2 = |x r ^ 5| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      show (5 / 2 : ℝ) * (2 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast, abs_pow]
  rwa [hlhs] at h

lemma homogMu_le_two_of_mem_closedBall {x : EuclideanSpace ℝ (Fin 10)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1) :
    homogMu x ≤ 2 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hc : ∀ i : Fin 10, |x i| ≤ 1 := fun i ↦ (PiLp.norm_apply_le x i).trans hx
  have hp4 : ∀ i : Fin 10, x i ^ 4 ≤ 1 := fun i ↦ by
    rw [← Even.pow_abs (by decide : Even 4)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hc i) 4).trans_eq (one_pow 4)
  have hp10 : ∀ i : Fin 10, x i ^ 10 ≤ 1 := fun i ↦ by
    rw [← Even.pow_abs (by decide : Even 10)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hc i) 10).trans_eq (one_pow 10)
  have hg_le : homogGauge4 x ≤ 16 := by
    dsimp only [homogGauge4, planarPow4, bracketPow10]
    linarith [hp4 0, hp4 1, hp4 2, hp4 3, hp10 4, hp10 5, hp10 6, hp10 7, hp10 8, hp10 9]
  have h1 := Real.rpow_le_rpow (homogGauge4_nonneg x) hg_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    norm_num
  rwa [h16] at h1

/-- `brockettWeightedLyapunov` is smooth (`ContDiff ℝ ⊤`). -/
theorem brockettWeightedLyapunov_contDiff : ContDiff ℝ ⊤ brockettWeightedLyapunov := by
  have hp : ∀ j : Fin 10, ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) ↦ x j) := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).contDiff
  unfold brockettWeightedLyapunov
  fun_prop

/-- `brockettWeightedLyapunov` is positive definite everywhere on `ℝ¹⁰`. -/
theorem brockettWeightedLyapunov_posDef : IsPositiveDefiniteOn brockettWeightedLyapunov univ := by
  refine ⟨by simp [brockettWeightedLyapunov], fun x _ hx0 ↦ ?_⟩
  have p0 : 0 ≤ x 0 ^ 4 := Even.pow_nonneg (by decide) _
  have p1 : 0 ≤ x 1 ^ 4 := Even.pow_nonneg (by decide) _
  have p2 : 0 ≤ x 2 ^ 4 := Even.pow_nonneg (by decide) _
  have p3 : 0 ≤ x 3 ^ 4 := Even.pow_nonneg (by decide) _
  have p4 : 0 ≤ x 4 ^ 6 := Even.pow_nonneg (by decide) _
  have p5 : 0 ≤ x 5 ^ 6 := Even.pow_nonneg (by decide) _
  have p6 : 0 ≤ x 6 ^ 6 := Even.pow_nonneg (by decide) _
  have p7 : 0 ≤ x 7 ^ 6 := Even.pow_nonneg (by decide) _
  have p8 : 0 ≤ x 8 ^ 6 := Even.pow_nonneg (by decide) _
  have p9 : 0 ≤ x 9 ^ 6 := Even.pow_nonneg (by decide) _
  by_contra hle
  push Not at hle
  simp only [brockettWeightedLyapunov] at hle
  have hx_eq : x = 0 := by
    have z0 : x 0 = 0 := eq_zero_of_pow_eq_zero (n := 4) (by linarith)
    have z1 : x 1 = 0 := eq_zero_of_pow_eq_zero (n := 4) (by linarith)
    have z2 : x 2 = 0 := eq_zero_of_pow_eq_zero (n := 4) (by linarith)
    have z3 : x 3 = 0 := eq_zero_of_pow_eq_zero (n := 4) (by linarith)
    have z4 : x 4 = 0 := eq_zero_of_pow_eq_zero (n := 6) (by linarith)
    have z5 : x 5 = 0 := eq_zero_of_pow_eq_zero (n := 6) (by linarith)
    have z6 : x 6 = 0 := eq_zero_of_pow_eq_zero (n := 6) (by linarith)
    have z7 : x 7 = 0 := eq_zero_of_pow_eq_zero (n := 6) (by linarith)
    have z8 : x 8 = 0 := eq_zero_of_pow_eq_zero (n := 6) (by linarith)
    have z9 : x 9 = 0 := eq_zero_of_pow_eq_zero (n := 6) (by linarith)
    ext j; fin_cases j <;> assumption
  exact hx0 hx_eq

/-- Fréchet derivative of `brockettWeightedLyapunov` at `x` applied to `v`. -/
lemma fderiv_brockettWeightedLyapunov (x v : EuclideanSpace ℝ (Fin 10)) :
    fderiv ℝ brockettWeightedLyapunov x v =
      x 0 ^ 3 * v 0 + x 1 ^ 3 * v 1 + x 2 ^ 3 * v 2 + x 3 ^ 3 * v 3 +
        x 4 ^ 5 * v 4 + x 5 ^ 5 * v 5 + x 6 ^ 5 * v 6 +
        x 7 ^ 5 * v 7 + x 8 ^ 5 * v 8 + x 9 ^ 5 * v 9 := by
  have hp4 : ∀ j : Fin 10, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 10) ↦ (EuclideanSpace.proj j) y ^ 4)
      ((4 * x j ^ 3) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)) x := fun j ↦ by
    simpa [Nat.cast_ofNat, mul_comm] using
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 4
  have hp6 : ∀ j : Fin 10, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 10) ↦ (EuclideanSpace.proj j) y ^ 6)
      ((6 * x j ^ 5) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)) x := fun j ↦ by
    simpa [Nat.cast_ofNat, mul_comm] using
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 6
  have hd := (((((hp4 0).add (hp4 1)).add ((hp4 2).add (hp4 3))).const_mul (1 / 4 : ℝ)).add
    ((((((hp6 4).add (hp6 5)).add ((hp6 6).add (hp6 7))).add
      ((hp6 8).add (hp6 9))).const_mul (1 / 6 : ℝ))))
  have hd' : HasFDerivAt brockettWeightedLyapunov _ x :=
    hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [brockettWeightedLyapunov, Pi.add_apply]
      change (1 / 4) * (y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4 + y 3 ^ 4) +
          (1 / 6) * (y 4 ^ 6 + y 5 ^ 6 + y 6 ^ 6 + y 7 ^ 6 + y 8 ^ 6 + y 9 ^ 6) =
        (1 / 4) * ((y 0 ^ 4 + y 1 ^ 4) + (y 2 ^ 4 + y 3 ^ 4)) +
          (1 / 6) * (((y 4 ^ 6 + y 5 ^ 6) + (y 6 ^ 6 + y 7 ^ 6)) + (y 8 ^ 6 + y 9 ^ 6))
      ring)
  rw [hd'.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change (1 / 4) * ((4 * x 0 ^ 3 * v 0 + 4 * x 1 ^ 3 * v 1) +
      (4 * x 2 ^ 3 * v 2 + 4 * x 3 ^ 3 * v 3)) +
    (1 / 6) * (((6 * x 4 ^ 5 * v 4 + 6 * x 5 ^ 5 * v 5) +
      (6 * x 6 ^ 5 * v 6 + 6 * x 7 ^ 5 * v 7)) +
      (6 * x 8 ^ 5 * v 8 + 6 * x 9 ^ 5 * v 9)) = _
  ring

private lemma differentiable_homogGauge4 : Differentiable ℝ homogGauge4 := by
  have hp : ∀ j : Fin 10, Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 10) ↦ x j) := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).differentiable
  unfold homogGauge4 planarPow4 bracketPow10
  fun_prop

private lemma fderiv_homogGauge4 (x v : EuclideanSpace ℝ (Fin 10)) :
    fderiv ℝ homogGauge4 x v =
      4 * (x 0 ^ 3 * v 0 + x 1 ^ 3 * v 1 + x 2 ^ 3 * v 2 + x 3 ^ 3 * v 3) +
        10 * (x 4 ^ 9 * v 4 + x 5 ^ 9 * v 5 + x 6 ^ 9 * v 6 +
          x 7 ^ 9 * v 7 + x 8 ^ 9 * v 8 + x 9 ^ 9 * v 9) := by
  have hp4 : ∀ j : Fin 10, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 10) ↦ (EuclideanSpace.proj j) y ^ 4)
      ((4 * x j ^ 3) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)) x := fun j ↦ by
    simpa [Nat.cast_ofNat, mul_comm] using
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 4
  have hp10 : ∀ j : Fin 10, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 10) ↦ (EuclideanSpace.proj j) y ^ 10)
      ((10 * x j ^ 9) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)) x :=
    fun j ↦ by
      simpa [Nat.cast_ofNat, mul_comm] using
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 10
  have hd := (((hp4 0).add (hp4 1)).add (hp4 2)).add (hp4 3) |>.add
    ((((((hp10 4).add (hp10 5)).add (hp10 6)).add (hp10 7)).add (hp10 8)).add (hp10 9))
  have hd' : HasFDerivAt homogGauge4 _ x :=
    hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [homogGauge4, planarPow4, bracketPow10, Pi.add_apply]; rfl)
  rw [hd'.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change (4 * x 0 ^ 3 * v 0 + 4 * x 1 ^ 3 * v 1 + 4 * x 2 ^ 3 * v 2 + 4 * x 3 ^ 3 * v 3) +
      (10 * x 4 ^ 9 * v 4 + 10 * x 5 ^ 9 * v 5 + 10 * x 6 ^ 9 * v 6 +
        10 * x 7 ^ 9 * v 7 + 10 * x 8 ^ 9 * v 8 + 10 * x 9 ^ 9 * v 9) = _
  ring

/-! ### 2. Exact Bracket Vector Identity and Negative Definiteness of `W_{4,6}` on `B̄(0, 1/2)` -/

/-- Explicit Lie bracket `[g_{I.1}^I, g_{I.2}^I](x)` at `p = 3` everywhere on `ℝ¹⁰`. -/
lemma brockett_osc_lieBracket_p3 {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs)
    (x : EuclideanSpace ℝ (Fin 10)) :
    VectorField.lieBracket ℝ (brockettGI 3 I I.1) (brockettGI 3 I I.2) x =
      (-x (brockettTargetIdx I) ^ 5) • EuclideanSpace.single (brockettTargetIdx I) 1 -
        ((5 / 4) * x (brockettTargetIdx I) ^ 4 * brockettFields I.1 x (brockettTargetIdx I)) •
          brockettFields I.2 x +
        ((5 / 4) * x (brockettTargetIdx I) ^ 4 * brockettFields I.2 x (brockettTargetIdx I)) •
          brockettFields I.1 x := by
  set r := brockettTargetIdx I
  have hv1_eq := brockettVI_p3_fst hI
  have hv2_eq := brockettVI_p3_snd hI
  have hcoord_r : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 10) ↦ y r)
      (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt
  have hd1 : HasFDerivAt (brockettVI 3 I I.1)
      ((1 / Real.sqrt 2 : ℝ) • (((5 / 2 : ℝ) * Real.sign (x r) * |x r| ^ (3 / 2 : ℝ)) •
        (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ))) x := by
    rw [hv1_eq]
    exact ((hasDerivAt_abs_rpow_five_halves (x r)).comp_hasFDerivAt x hcoord_r).const_mul _
  have hd2 : HasFDerivAt (brockettVI 3 I I.2)
      ((-(1 / Real.sqrt 2 : ℝ)) • (((5 / 2 : ℝ) * |x r| ^ (3 / 2 : ℝ)) •
        (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ))) x := by
    rw [hv2_eq]
    exact ((hasDerivAt_sign_abs_rpow_five_halves (x r)).comp_hasFDerivAt x hcoord_r).const_mul _
  have hbr := lieBracket_smul_vecField hd1.differentiableAt hd2.differentiableAt
    ((brockettFields_contDiff I.1).differentiable (by simp) x)
    ((brockettFields_contDiff I.2).differentiable (by simp) x)
  have hf1_eq : fderiv ℝ (brockettVI 3 I I.1) x (brockettFields I.2 x) =
      (1 / Real.sqrt 2) * ((5 / 2) * Real.sign (x r) * |x r| ^ (3 / 2 : ℝ)) *
        (brockettFields I.2 x r) := by
    rw [hd1.fderiv]; simp only [smul_apply, smul_eq_mul]
    change (1 / Real.sqrt 2) * ((5 / 2) * Real.sign (x r) *
      |x r| ^ (3 / 2 : ℝ) * (brockettFields I.2 x r)) = _; ring
  have hf2_eq : fderiv ℝ (brockettVI 3 I I.2) x (brockettFields I.1 x) =
      -(1 / Real.sqrt 2) * ((5 / 2) * |x r| ^ (3 / 2 : ℝ)) * (brockettFields I.1 x r) := by
    rw [hd2.fderiv]; simp only [smul_apply, smul_eq_mul]
    change -(1 / Real.sqrt 2) * ((5 / 2) *
      |x r| ^ (3 / 2 : ℝ) * (brockettFields I.1 x r)) = _; ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpow5 : |x r| ^ (5 / 2 : ℝ) * |x r| ^ (5 / 2 : ℝ) = |x r| ^ (5 : ℕ) := by
    rw [← Real.rpow_add' (abs_nonneg _) (by norm_num : (5 / 2 : ℝ) + 5 / 2 ≠ 0),
      show (5 / 2 : ℝ) + 5 / 2 = (5 : ℕ) by norm_num, Real.rpow_natCast]
  have hpow4 : |x r| ^ (5 / 2 : ℝ) * |x r| ^ (3 / 2 : ℝ) = x r ^ 4 := by
    rw [← Real.rpow_add' (abs_nonneg _) (by norm_num : (5 / 2 : ℝ) + 3 / 2 ≠ 0),
      show (5 / 2 : ℝ) + 3 / 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) (x r)
  have hsign5 : Real.sign (x r) * |x r| ^ (5 : ℕ) = x r ^ 5 := by
    rcases lt_trichotomy (x r) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · simp [heq]
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have hsign_sq4 : Real.sign (x r) ^ 2 * x r ^ 4 = x r ^ 4 := by
    rcases lt_trichotomy (x r) 0 with hlt | heq | hgt <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, *]
  have hprod : brockettVI 3 I I.1 x * brockettVI 3 I I.2 x = -(1 / 2) * x r ^ 5 := by
    rw [hv1_eq, hv2_eq]; dsimp only
    calc ((1 / Real.sqrt 2) * |x r| ^ (5 / 2 : ℝ)) *
          (-(1 / Real.sqrt 2) * (Real.sign (x r) * |x r| ^ (5 / 2 : ℝ)))
        = -(1 / Real.sqrt 2 ^ 2) * (Real.sign (x r) *
            (|x r| ^ (5 / 2 : ℝ) * |x r| ^ (5 / 2 : ℝ))) := by ring
      _ = -(1 / 2) * x r ^ 5 := by rw [hsq2, hpow5, hsign5]
  have hc1 : brockettVI 3 I I.1 x * fderiv ℝ (brockettVI 3 I I.2) x (brockettFields I.1 x) =
      -(5 / 4) * x r ^ 4 * (brockettFields I.1 x r) := by
    rw [hv1_eq, hf2_eq]; dsimp only
    calc ((1 / Real.sqrt 2) * |x r| ^ (5 / 2 : ℝ)) *
          (-(1 / Real.sqrt 2) * ((5 / 2) * |x r| ^ (3 / 2 : ℝ)) * (brockettFields I.1 x r))
        = -(5 / 4) * (1 / (Real.sqrt 2 ^ 2 / 2)) *
            (|x r| ^ (5 / 2 : ℝ) * |x r| ^ (3 / 2 : ℝ)) * (brockettFields I.1 x r) := by ring
      _ = -(5 / 4) * x r ^ 4 * (brockettFields I.1 x r) := by rw [hsq2, hpow4]; ring
  have hc2 : brockettVI 3 I I.2 x * fderiv ℝ (brockettVI 3 I I.1) x (brockettFields I.2 x) =
      -(5 / 4) * x r ^ 4 * (brockettFields I.2 x r) := by
    rw [hv2_eq, hf1_eq]; dsimp only
    calc (-(1 / Real.sqrt 2) * (Real.sign (x r) * |x r| ^ (5 / 2 : ℝ))) *
          ((1 / Real.sqrt 2) * ((5 / 2) * Real.sign (x r) * |x r| ^ (3 / 2 : ℝ)) *
            (brockettFields I.2 x r))
        = -(5 / 4) * (1 / (Real.sqrt 2 ^ 2 / 2)) *
            (Real.sign (x r) ^ 2 * (|x r| ^ (5 / 2 : ℝ) * |x r| ^ (3 / 2 : ℝ))) *
              (brockettFields I.2 x r) := by ring
      _ = -(5 / 4) * x r ^ 4 * (brockettFields I.2 x r) := by rw [hsq2, hpow4, hsign_sq4]; ring
  change VectorField.lieBracket ℝ
      (fun y ↦ brockettVI 3 I I.1 y • brockettFields I.1 y)
      (fun y ↦ brockettVI 3 I I.2 y • brockettFields I.2 y) x = _
  rw [hbr, brockett_lieBracket_eq hI x, hprod, hc1, hc2, smul_smul]
  module

private lemma planar_sum_pow4_le (x : EuclideanSpace ℝ (Fin 10)) :
    (|x 0| + |x 1| + |x 2| + |x 3|) ^ 4 ≤ 64 * planarPow4 x := by
  set S1 := |x 0| + |x 1| + |x 2| + |x 3|
  set Q2 := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  have hS1_sq : S1 ^ 2 ≤ 4 * Q2 := by
    dsimp only [S1, Q2]
    nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 0| - |x 2|), sq_nonneg (|x 0| - |x 3|),
      sq_nonneg (|x 1| - |x 2|), sq_nonneg (|x 1| - |x 3|), sq_nonneg (|x 2| - |x 3|),
      sq_abs (x 0), sq_abs (x 1), sq_abs (x 2), sq_abs (x 3)]
  have hQ2_sq : Q2 ^ 2 ≤ 4 * planarPow4 x := by
    dsimp only [Q2, planarPow4]
    nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (x 0 ^ 2 - x 2 ^ 2),
      sq_nonneg (x 0 ^ 2 - x 3 ^ 2), sq_nonneg (x 1 ^ 2 - x 2 ^ 2),
      sq_nonneg (x 1 ^ 2 - x 3 ^ 2), sq_nonneg (x 2 ^ 2 - x 3 ^ 2)]
  have hsq2 : (S1 ^ 2) ^ 2 ≤ (4 * Q2) ^ 2 := pow_le_pow_left₀ (sq_nonneg S1) hS1_sq 2
  nlinarith [planarPow4_nonneg x]

private lemma bracket_sum_pow5_sq_le (x : EuclideanSpace ℝ (Fin 10)) :
    (|x 4| ^ 5 + |x 5| ^ 5 + |x 6| ^ 5 + |x 7| ^ 5 + |x 8| ^ 5 + |x 9| ^ 5) ^ 2 ≤
      6 * bracketPow10 x := by
  have hp10 : ∀ j : Fin 10, (|x j| ^ 5) ^ 2 = x j ^ 10 := fun j ↦ by
    rw [← pow_mul, Even.pow_abs (by decide : Even 10)]
  dsimp only [bracketPow10]
  nlinarith [sq_nonneg (|x 4| ^ 5 - |x 5| ^ 5), sq_nonneg (|x 4| ^ 5 - |x 6| ^ 5),
    sq_nonneg (|x 4| ^ 5 - |x 7| ^ 5), sq_nonneg (|x 4| ^ 5 - |x 8| ^ 5),
    sq_nonneg (|x 4| ^ 5 - |x 9| ^ 5), sq_nonneg (|x 5| ^ 5 - |x 6| ^ 5),
    sq_nonneg (|x 5| ^ 5 - |x 7| ^ 5), sq_nonneg (|x 5| ^ 5 - |x 8| ^ 5),
    sq_nonneg (|x 5| ^ 5 - |x 9| ^ 5), sq_nonneg (|x 6| ^ 5 - |x 7| ^ 5),
    sq_nonneg (|x 6| ^ 5 - |x 8| ^ 5), sq_nonneg (|x 6| ^ 5 - |x 9| ^ 5),
    sq_nonneg (|x 7| ^ 5 - |x 8| ^ 5), sq_nonneg (|x 7| ^ 5 - |x 9| ^ 5),
    sq_nonneg (|x 8| ^ 5 - |x 9| ^ 5),
    hp10 4, hp10 5, hp10 6, hp10 7, hp10 8, hp10 9]

private lemma abs_fderiv_weighted_fields_prod_le (x : EuclideanSpace ℝ (Fin 10))
    {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs) :
    |fderiv ℝ brockettWeightedLyapunov x (brockettFields I.2 x) *
        brockettFields I.1 x (brockettTargetIdx I) -
      fderiv ℝ brockettWeightedLyapunov x (brockettFields I.1 x) *
        brockettFields I.2 x (brockettTargetIdx I)| ≤
      2 * (448 * planarPow4 x + (1 / 4) * bracketPow10 x) := by
  set S1 := |x 0| + |x 1| + |x 2| + |x 3|
  set S3 := |x 0| ^ 3 + |x 1| ^ 3 + |x 2| ^ 3 + |x 3| ^ 3
  set B5 := |x 4| ^ 5 + |x 5| ^ 5 + |x 6| ^ 5 + |x 7| ^ 5 + |x 8| ^ 5 + |x 9| ^ 5
  have hS1_nn : 0 ≤ S1 := by dsimp only [S1]; positivity
  have habs4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have hp3 : ∀ j : Fin 10, |x j ^ 3| = |x j| ^ 3 := fun j ↦ abs_pow _ 3
  have hp5 : ∀ j : Fin 10, |x j ^ 5| = |x j| ^ 5 := fun j ↦ abs_pow _ 5
  have hc0 : |x 0| ≤ S1 := by
    dsimp only [S1]; linarith [abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
  have hc1 : |x 1| ≤ S1 := by
    dsimp only [S1]; linarith [abs_nonneg (x 0), abs_nonneg (x 2), abs_nonneg (x 3)]
  have hc2 : |x 2| ≤ S1 := by
    dsimp only [S1]; linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 3)]
  have hc3 : |x 3| ≤ S1 := by
    dsimp only [S1]; linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  have hb5 : ∀ j : Fin 10, 0 ≤ |x j| ^ 5 := fun _ ↦ by positivity
  have hs3 : ∀ j : Fin 10, 0 ≤ |x j| ^ 3 := fun _ ↦ by positivity
  have hLf : ∀ k : Fin 4, |fderiv ℝ brockettWeightedLyapunov x (brockettFields k x)| ≤
      S3 + B5 * S1 := by
    intro k; rw [fderiv_brockettWeightedLyapunov]
    fin_cases k
    · suffices |x 0 ^ 3 + -(x 4 ^ 5 * x 1) + -(x 5 ^ 5 * x 2) + -(x 6 ^ 5 * x 3)| ≤
          S3 + B5 * S1 by simpa [brockettFields_zero, vecOf_apply]
      have h := habs4 (x 0 ^ 3) (-(x 4 ^ 5 * x 1)) (-(x 5 ^ 5 * x 2)) (-(x 6 ^ 5 * x 3))
      rw [abs_neg, abs_mul, abs_neg, abs_mul, abs_neg, abs_mul, hp3 0, hp5 4, hp5 5, hp5 6] at h
      have m1 := mul_le_mul_of_nonneg_left hc1 (hb5 4)
      have m2 := mul_le_mul_of_nonneg_left hc2 (hb5 5)
      have m3 := mul_le_mul_of_nonneg_left hc3 (hb5 6)
      have m7 := mul_nonneg (hb5 7) hS1_nn
      have m8 := mul_nonneg (hb5 8) hS1_nn
      have m9 := mul_nonneg (hb5 9) hS1_nn
      dsimp only [S3, B5]
      linarith [hs3 1, hs3 2, hs3 3]
    · suffices |x 1 ^ 3 + x 4 ^ 5 * x 0 + -(x 7 ^ 5 * x 2) + -(x 8 ^ 5 * x 3)| ≤
          S3 + B5 * S1 by simpa [brockettFields_one, vecOf_apply]
      have h := habs4 (x 1 ^ 3) (x 4 ^ 5 * x 0) (-(x 7 ^ 5 * x 2)) (-(x 8 ^ 5 * x 3))
      rw [abs_mul, abs_neg, abs_mul, abs_neg, abs_mul, hp3 1, hp5 4, hp5 7, hp5 8] at h
      have m0 := mul_le_mul_of_nonneg_left hc0 (hb5 4)
      have m2 := mul_le_mul_of_nonneg_left hc2 (hb5 7)
      have m3 := mul_le_mul_of_nonneg_left hc3 (hb5 8)
      have m5 := mul_nonneg (hb5 5) hS1_nn
      have m6 := mul_nonneg (hb5 6) hS1_nn
      have m9 := mul_nonneg (hb5 9) hS1_nn
      dsimp only [S3, B5]
      linarith [hs3 0, hs3 2, hs3 3]
    · suffices |x 2 ^ 3 + x 5 ^ 5 * x 0 + x 7 ^ 5 * x 1 + -(x 9 ^ 5 * x 3)| ≤
          S3 + B5 * S1 by simpa [brockettFields_two, vecOf_apply]
      have h := habs4 (x 2 ^ 3) (x 5 ^ 5 * x 0) (x 7 ^ 5 * x 1) (-(x 9 ^ 5 * x 3))
      rw [abs_mul, abs_mul, abs_neg, abs_mul, hp3 2, hp5 5, hp5 7, hp5 9] at h
      have m0 := mul_le_mul_of_nonneg_left hc0 (hb5 5)
      have m1 := mul_le_mul_of_nonneg_left hc1 (hb5 7)
      have m3 := mul_le_mul_of_nonneg_left hc3 (hb5 9)
      have m4 := mul_nonneg (hb5 4) hS1_nn
      have m6 := mul_nonneg (hb5 6) hS1_nn
      have m8 := mul_nonneg (hb5 8) hS1_nn
      dsimp only [S3, B5]
      linarith [hs3 0, hs3 1, hs3 3]
    · suffices |x 3 ^ 3 + x 6 ^ 5 * x 0 + x 8 ^ 5 * x 1 + x 9 ^ 5 * x 2| ≤
          S3 + B5 * S1 by simpa [brockettFields_three, vecOf_apply]
      have h := habs4 (x 3 ^ 3) (x 6 ^ 5 * x 0) (x 8 ^ 5 * x 1) (x 9 ^ 5 * x 2)
      rw [abs_mul, abs_mul, abs_mul, hp3 3, hp5 6, hp5 8, hp5 9] at h
      have m0 := mul_le_mul_of_nonneg_left hc0 (hb5 6)
      have m1 := mul_le_mul_of_nonneg_left hc1 (hb5 8)
      have m2 := mul_le_mul_of_nonneg_left hc2 (hb5 9)
      have m4 := mul_nonneg (hb5 4) hS1_nn
      have m5 := mul_nonneg (hb5 5) hS1_nn
      have m7 := mul_nonneg (hb5 7) hS1_nn
      dsimp only [S3, B5]
      linarith [hs3 0, hs3 1, hs3 2]
  have hfr : ∀ k : Fin 4, |brockettFields k x (brockettTargetIdx I)| ≤ S1 := by
    intro k
    have hImem := hI
    simp only [brockettPairs_def, Finset.mem_insert, Finset.mem_singleton] at hImem
    rcases hImem with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;>
      simp [brockettTargetIdx_def, brockettFields_def, vecOf_apply, S1] <;>
      linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
  have hS3_le : S3 ≤ S1 ^ 3 := by
    have hp : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 3 + b ^ 3 ≤ (a + b) ^ 3 := fun a b ha hb ↦ by
      nlinarith [mul_nonneg ha hb]
    have hab := hp _ _ (abs_nonneg (x 0)) (abs_nonneg (x 1))
    have hcd := hp _ _ (abs_nonneg (x 2)) (abs_nonneg (x 3))
    have habcd := hp (|x 0| + |x 1|) (|x 2| + |x 3|) (by positivity) (by positivity)
    dsimp only [S3, S1]; linarith
  have hS1_4 : S1 ^ 4 ≤ 64 * planarPow4 x := planar_sum_pow4_le x
  have hB5_2 : B5 ^ 2 ≤ 6 * bracketPow10 x := bracket_sum_pow5_sq_le x
  have h1 : S3 * S1 ≤ 64 * planarPow4 x :=
    (mul_le_mul_of_nonneg_right hS3_le hS1_nn).trans
      ((le_of_eq (by ring : S1 ^ 3 * S1 = S1 ^ 4)).trans hS1_4)
  have h2 : B5 * S1 ^ 2 ≤ (1 / 24) * B5 ^ 2 + 6 * S1 ^ 4 := by
    have hsq := sq_nonneg (B5 - 12 * S1 ^ 2)
    linarith [show (B5 - 12 * S1 ^ 2) ^ 2 = B5 ^ 2 - 24 * (B5 * S1 ^ 2) + 144 * S1 ^ 4 by ring]
  have hSB_nn : 0 ≤ S3 + B5 * S1 := by dsimp only [S3, B5, S1]; positivity
  calc _ ≤ |fderiv ℝ brockettWeightedLyapunov x (brockettFields I.2 x)| *
            |brockettFields I.1 x (brockettTargetIdx I)| +
          |fderiv ℝ brockettWeightedLyapunov x (brockettFields I.1 x)| *
            |brockettFields I.2 x (brockettTargetIdx I)| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ (S3 + B5 * S1) * S1 + (S3 + B5 * S1) * S1 :=
        add_le_add (mul_le_mul (hLf I.2) (hfr I.1) (abs_nonneg _) hSB_nn)
          (mul_le_mul (hLf I.1) (hfr I.2) (abs_nonneg _) hSB_nn)
    _ = 2 * (S3 * S1 + B5 * S1 ^ 2) := by ring
    _ ≤ 2 * (448 * planarPow4 x + (1 / 4) * bracketPow10 x) := by linarith

/-- **Weighted Lyapunov drift upper bound on `Metric.closedBall 0 (1 / 2)`**:
`W_{4,6}(x) ≤ -(1 - 420 γ²)(x_0⁴ + x_1⁴ + x_2⁴ + x_3⁴) - (γ² / 2)(x_4¹⁰ + … + x_9¹⁰)`. -/
theorem brockett_weighted_lyapunovMainPart_closedBall_bound (γ : ℝ)
    {x : EuclideanSpace ℝ (Fin 10)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) (1 / 2)) :
    lyapunovMainPart brockettPairs brockettG0 (brockettGI 3) brockettWeightedLyapunov γ x ≤
      -(1 - 420 * γ ^ 2) * (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 + x 3 ^ 4) -
        (γ ^ 2 / 2) * (x 4 ^ 10 + x 5 ^ 10 + x 6 ^ 10 + x 7 ^ 10 + x 8 ^ 10 + x 9 ^ 10) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hp4_16 : ∀ j : Fin 10, x j ^ 4 ≤ 1 / 16 := fun j ↦ by
    rw [← Even.pow_abs (by decide : Even 4)]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((PiLp.norm_apply_le x j).trans hx) 4).trans_eq
      (by norm_num)
  have h4_nn : ∀ j : Fin 10, 0 ≤ x j ^ 4 := fun j ↦ Even.pow_nonneg (by decide) _
  have hpair_le : ∀ I ∈ brockettPairs,
      lieDeriv (VectorField.lieBracket ℝ (brockettGI 3 I I.1) (brockettGI 3 I I.2))
        brockettWeightedLyapunov x ≤
      -x (brockettTargetIdx I) ^ 10 + 70 * planarPow4 x + (5 / 128) * bracketPow10 x := by
    intro I hI
    have hV_er : fderiv ℝ brockettWeightedLyapunov x
        (EuclideanSpace.single (brockettTargetIdx I) 1) = x (brockettTargetIdx I) ^ 5 := by
      rw [fderiv_brockettWeightedLyapunov]
      have hImem := hI
      simp only [brockettPairs_def, Finset.mem_insert, Finset.mem_singleton] at hImem
      rcases hImem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [brockettTargetIdx_def]
    have hbr_eq : lieDeriv (VectorField.lieBracket ℝ (brockettGI 3 I I.1) (brockettGI 3 I I.2))
        brockettWeightedLyapunov x =
        -x (brockettTargetIdx I) ^ 10 - (5 / 4) * x (brockettTargetIdx I) ^ 4 *
          (fderiv ℝ brockettWeightedLyapunov x (brockettFields I.2 x) *
             brockettFields I.1 x (brockettTargetIdx I) -
           fderiv ℝ brockettWeightedLyapunov x (brockettFields I.1 x) *
             brockettFields I.2 x (brockettTargetIdx I)) := by
      rw [lieDeriv_def, brockett_osc_lieBracket_p3 hI x, map_add, map_sub, map_smul, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hV_er]
      ring
    rw [hbr_eq]
    have hdiff := abs_fderiv_weighted_fields_prod_le x hI
    have habs := le_abs_self (-(5 / 4) * x (brockettTargetIdx I) ^ 4 *
      (fderiv ℝ brockettWeightedLyapunov x (brockettFields I.2 x) *
         brockettFields I.1 x (brockettTargetIdx I) -
       fderiv ℝ brockettWeightedLyapunov x (brockettFields I.1 x) *
         brockettFields I.2 x (brockettTargetIdx I)))
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
      abs_of_nonneg (h4_nn _)] at habs
    have h2B_nn : 0 ≤ 2 * (448 * planarPow4 x + (1 / 4) * bracketPow10 x) := by
      linarith [planarPow4_nonneg x, bracketPow10_nonneg x]
    have hm1 := habs.trans (mul_le_mul_of_nonneg_left hdiff
      (mul_nonneg (by norm_num) (h4_nn _)))
    have hm2 : (5 / 4) * x (brockettTargetIdx I) ^ 4 *
        (2 * (448 * planarPow4 x + (1 / 4) * bracketPow10 x)) ≤
        (5 / 4) * (1 / 16) * (2 * (448 * planarPow4 x + (1 / 4) * bracketPow10 x)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hp4_16 _) (by norm_num)) h2B_nn
    linarith
  have hLg0 : lieDeriv brockettG0 brockettWeightedLyapunov x = -planarPow4 x := by
    rw [lieDeriv_def, fderiv_brockettWeightedLyapunov, brockettG0_eq]
    simp [planarPow4, vecOf_apply]; ring
  have hsum_le : ∑ I ∈ brockettPairs,
      lieDeriv (VectorField.lieBracket ℝ (brockettGI 3 I I.1) (brockettGI 3 I I.2))
        brockettWeightedLyapunov x ≤
      420 * planarPow4 x - (1 / 2) * bracketPow10 x := by
    have hsum6 : ∑ I ∈ brockettPairs,
        (-x (brockettTargetIdx I) ^ 10 + 70 * planarPow4 x + (5 / 128) * bracketPow10 x) =
        420 * planarPow4 x - (49 / 64) * bracketPow10 x := by
      dsimp only [brockettPairs_def, bracketPow10]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [brockettTargetIdx_01, brockettTargetIdx_02, brockettTargetIdx_03,
        brockettTargetIdx_12, brockettTargetIdx_13, brockettTargetIdx_23]
      ring
    have hsum1 := (Finset.sum_le_sum hpair_le).trans_eq hsum6
    linarith [bracketPow10_nonneg x]
  rw [lyapunovMainPart_def, hLg0]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg γ)
  dsimp only [planarPow4, bracketPow10] at hLg0 hmul ⊢
  linarith

lemma lyapunovMainPart_weighted_zero (γ : ℝ) :
    lyapunovMainPart brockettPairs brockettG0 (brockettGI 3) brockettWeightedLyapunov γ 0 = 0 := by
  rw [lyapunovMainPart_def, Finset.sum_eq_zero fun I hI ↦ by
    simp [lieDeriv_def, brockett_osc_lieBracket_p3 hI, fderiv_brockettWeightedLyapunov]]
  simp [lieDeriv_def, brockettG0_eq, fderiv_brockettWeightedLyapunov]

lemma homogGauge4_le_neg_lyapunovMainPart {γ : ℝ} (_hγ : 0 < |γ|)
    (_hγ_lt : |γ| < 1 / Real.sqrt 420) {x : EuclideanSpace ℝ (Fin 10)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) (1 / 2)) :
    min (1 - 420 * γ ^ 2) (γ ^ 2 / 2) * homogGauge4 x ≤
      -lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
        brockettWeightedLyapunov γ x := by
  have hle := brockett_weighted_lyapunovMainPart_closedBall_bound γ hx
  have hp := planarPow4_nonneg x
  have hb := bracketPow10_nonneg x
  have h1 : min (1 - 420 * γ ^ 2) (γ ^ 2 / 2) * planarPow4 x ≤
      (1 - 420 * γ ^ 2) * planarPow4 x := mul_le_mul_of_nonneg_right (min_le_left _ _) hp
  have h2 : min (1 - 420 * γ ^ 2) (γ ^ 2 / 2) * bracketPow10 x ≤
      (γ ^ 2 / 2) * bracketPow10 x := mul_le_mul_of_nonneg_right (min_le_right _ _) hb
  dsimp only [homogGauge4]
  change min (1 - 420 * γ ^ 2) (γ ^ 2 / 2) * (planarPow4 x + bracketPow10 x) ≤ _
  dsimp only [planarPow4, bracketPow10] at h1 h2 ⊢
  linarith

lemma gain_const_pos {γ : ℝ} (hγ : 0 < |γ|) (hγ_lt : |γ| < 1 / Real.sqrt 420) :
    0 < min (1 - 420 * γ ^ 2) (γ ^ 2 / 2) := by
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hγ)
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))] at hγ_lt
  have hsq : (|γ| * Real.sqrt 420) ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ hγ_lt (by positivity) two_ne_zero
  rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num), one_pow] at hsq
  exact lt_min (by linarith) (by positivity)

/-- **Negative definiteness of `W_{4,6}` on `Metric.closedBall 0 (1 / 2)`** for
`0 < |γ| < 1 / √420`. -/
theorem brockett_weighted_negDef_closedBall {γ : ℝ} (hγ : 0 < |γ|)
    (hγ_lt : |γ| < 1 / Real.sqrt 420) :
    IsNegativeDefiniteOn
      (lyapunovMainPart brockettPairs brockettG0 (brockettGI 3) brockettWeightedLyapunov γ)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) (1 / 2)) := by
  have hc_pos := gain_const_pos hγ hγ_lt
  refine ⟨lyapunovMainPart_weighted_zero γ, fun x hx hx0 ↦ ?_⟩
  have h1 := homogGauge4_le_neg_lyapunovMainPart hγ hγ_lt hx
  have hg_pos := homogGauge4_pos_of_ne_zero hx0
  have hprod : 0 < min (1 - 420 * γ ^ 2) (γ ^ 2 / 2) * homogGauge4 x := mul_pos hc_pos hg_pos
  linarith

/-! ### 3. Polynomial Grönwall Bound for `homogGauge4` on `[0, ε]` (`0 < ε ≤ 1`) -/

private lemma abs_fderiv_homogGauge4_gI_le {I : Fin 4 × Fin 4} (k : Fin 4)
    {x : EuclideanSpace ℝ (Fin 10)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1) :
    |fderiv ℝ homogGauge4 x (brockettGI 3 I k x)| ≤ 388 * homogGauge4 x := by
  by_cases hI : I ∈ brockettPairs
  · rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hc : ∀ j : Fin 10, |x j| ≤ 1 := fun j ↦ (PiLp.norm_apply_le x j).trans hx
    set a := |brockettVI 3 I k x|
    have ha_nn : 0 ≤ a := abs_nonneg _
    have ha_le : a ≤ |x (brockettTargetIdx I)| ^ (5 / 2 : ℝ) := by
      have hrt2 : 1 / Real.sqrt 2 ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_one]
        exact Real.sqrt_le_sqrt one_le_two
      have hsign : ∀ u : ℝ, |Real.sign u| ≤ 1 := fun u ↦ by
        rcases lt_trichotomy u 0 with h | rfl | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]
      by_cases hk1 : k = I.1
      · subst hk1; dsimp only [a]; rw [brockettVI_p3_fst hI]; dsimp only
        rw [abs_mul, abs_of_pos (by positivity),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact (mul_le_mul_of_nonneg_right hrt2 (by positivity)).trans_eq (one_mul _)
      · by_cases hk2 : k = I.2
        · subst hk2; dsimp only [a]; rw [brockettVI_p3_snd hI]; dsimp only
          rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          have hs : |Real.sign (x (brockettTargetIdx I))| *
              |x (brockettTargetIdx I)| ^ (5 / 2 : ℝ) ≤
              |x (brockettTargetIdx I)| ^ (5 / 2 : ℝ) :=
            (mul_le_mul_of_nonneg_right (hsign (x (brockettTargetIdx I)))
              (Real.rpow_nonneg (abs_nonneg (x (brockettTargetIdx I))) (5 / 2 : ℝ))).trans_eq
              (one_mul _)
          exact (mul_le_mul hrt2 hs (by positivity) zero_le_one).trans_eq (one_mul _)
        · simp [a, brockettVI_def, hI, hk1, hk2, Real.rpow_nonneg (abs_nonneg _)]
    have hr4 : 4 ≤ (brockettTargetIdx I).1 := by
      have hImem := hI
      simp only [brockettPairs_def, Finset.mem_insert, Finset.mem_singleton] at hImem
      rcases hImem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have ha4 : a ^ 4 ≤ homogGauge4 x := by
      have h1 := pow_le_pow_left₀ ha_nn (ha_le.trans (abs_rpow_five_halves_le_homogMu x hr4)) 4
      rwa [homogMu_pow4] at h1
    set S1 := |x 0| + |x 1| + |x 2| + |x 3|
    set S3 := |x 0| ^ 3 + |x 1| ^ 3 + |x 2| ^ 3 + |x 3| ^ 3
    set B5 := |x 4| ^ 5 + |x 5| ^ 5 + |x 6| ^ 5 + |x 7| ^ 5 + |x 8| ^ 5 + |x 9| ^ 5
    have hS1_nn : 0 ≤ S1 := by dsimp only [S1]; positivity
    have hS3_le : S3 ≤ S1 ^ 3 := by
      have hp : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ 3 + v ^ 3 ≤ (u + v) ^ 3 := fun u v hu hv ↦ by
        nlinarith [mul_nonneg hu hv]
      have h01 := hp _ _ (abs_nonneg (x 0)) (abs_nonneg (x 1))
      have h23 := hp _ _ (abs_nonneg (x 2)) (abs_nonneg (x 3))
      have h0123 := hp (|x 0| + |x 1|) (|x 2| + |x 3|) (by positivity) (by positivity)
      dsimp only [S3, S1]; linarith
    have hp9_le5 : ∀ r : Fin 10, |x r ^ 9| ≤ |x r| ^ 5 := fun r ↦ by
      rw [abs_pow]
      have h4 : |x r| ^ 4 ≤ 1 := (pow_le_pow_left₀ (abs_nonneg _) (hc r) 4).trans_eq (one_pow 4)
      calc |x r| ^ 9 = |x r| ^ 4 * |x r| ^ 5 := by ring
        _ ≤ 1 * |x r| ^ 5 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = |x r| ^ 5 := one_mul _
    have habs4 : ∀ p q r s : ℝ, |p + q + r + s| ≤ |p| + |q| + |r| + |s| := fun p q r s ↦ by
      linarith [abs_add_le (p + q + r) s, abs_add_le (p + q) r, abs_add_le p q]
    have hDG_fk : |fderiv ℝ homogGauge4 x (brockettFields k x)| ≤ 4 * S3 + 10 * B5 * S1 := by
      rw [fderiv_homogGauge4]
      have hp3 : ∀ j : Fin 10, |x j ^ 3| = |x j| ^ 3 := fun j ↦ abs_pow _ 3
      have hb5 : ∀ j : Fin 10, 0 ≤ |x j| ^ 5 := fun _ ↦ by positivity
      have hs3 : ∀ j : Fin 10, 0 ≤ |x j| ^ 3 := fun _ ↦ by positivity
      have hc0 : |x 0| ≤ S1 := by
        dsimp only [S1]; linarith [abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
      have hc1 : |x 1| ≤ S1 := by
        dsimp only [S1]; linarith [abs_nonneg (x 0), abs_nonneg (x 2), abs_nonneg (x 3)]
      have hc2 : |x 2| ≤ S1 := by
        dsimp only [S1]; linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 3)]
      have hc3 : |x 3| ≤ S1 := by
        dsimp only [S1]; linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl | rfl
      · simp only [brockettFields_zero, vecOf_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, mul_one, add_zero, mul_neg]
        rw [show 4 * x 0 ^ 3 + 10 * (-(x 4 ^ 9 * x 1) + -(x 5 ^ 9 * x 2) + -(x 6 ^ 9 * x 3)) =
          4 * x 0 ^ 3 + -(10 * x 4 ^ 9 * x 1) + -(10 * x 5 ^ 9 * x 2) + -(10 * x 6 ^ 9 * x 3) by
          ring]
        have h := habs4 (4 * x 0 ^ 3) (-(10 * x 4 ^ 9 * x 1)) (-(10 * x 5 ^ 9 * x 2))
          (-(10 * x 6 ^ 9 * x 3))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hp3 0,
          abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
          abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
          abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h
        have m1 := mul_le_mul (hp9_le5 4) hc1 (abs_nonneg _) (hb5 4)
        have m2 := mul_le_mul (hp9_le5 5) hc2 (abs_nonneg _) (hb5 5)
        have m3 := mul_le_mul (hp9_le5 6) hc3 (abs_nonneg _) (hb5 6)
        have m7 := mul_nonneg (hb5 7) hS1_nn
        have m8 := mul_nonneg (hb5 8) hS1_nn
        have m9 := mul_nonneg (hb5 9) hS1_nn
        dsimp only [S3, B5]; linarith [hs3 1, hs3 2, hs3 3]
      · simp only [brockettFields_one, vecOf_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add, mul_neg]
        rw [show 4 * x 1 ^ 3 + 10 * (x 4 ^ 9 * x 0 + -(x 7 ^ 9 * x 2) + -(x 8 ^ 9 * x 3)) =
          4 * x 1 ^ 3 + 10 * x 4 ^ 9 * x 0 + -(10 * x 7 ^ 9 * x 2) + -(10 * x 8 ^ 9 * x 3) by
          ring]
        have h := habs4 (4 * x 1 ^ 3) (10 * x 4 ^ 9 * x 0) (-(10 * x 7 ^ 9 * x 2))
          (-(10 * x 8 ^ 9 * x 3))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hp3 1,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
          abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
          abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h
        have m0 := mul_le_mul (hp9_le5 4) hc0 (abs_nonneg _) (hb5 4)
        have m2 := mul_le_mul (hp9_le5 7) hc2 (abs_nonneg _) (hb5 7)
        have m3 := mul_le_mul (hp9_le5 8) hc3 (abs_nonneg _) (hb5 8)
        have m5 := mul_nonneg (hb5 5) hS1_nn
        have m6 := mul_nonneg (hb5 6) hS1_nn
        have m9 := mul_nonneg (hb5 9) hS1_nn
        dsimp only [S3, B5]; linarith [hs3 0, hs3 2, hs3 3]
      · simp only [brockettFields_two, vecOf_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add, mul_neg]
        rw [show 4 * x 2 ^ 3 + 10 * (x 5 ^ 9 * x 0 + x 7 ^ 9 * x 1 + -(x 9 ^ 9 * x 3)) =
          4 * x 2 ^ 3 + 10 * x 5 ^ 9 * x 0 + 10 * x 7 ^ 9 * x 1 + -(10 * x 9 ^ 9 * x 3) by
          ring]
        have h := habs4 (4 * x 2 ^ 3) (10 * x 5 ^ 9 * x 0) (10 * x 7 ^ 9 * x 1)
          (-(10 * x 9 ^ 9 * x 3))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hp3 2,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
          abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h
        have m0 := mul_le_mul (hp9_le5 5) hc0 (abs_nonneg _) (hb5 5)
        have m1 := mul_le_mul (hp9_le5 7) hc1 (abs_nonneg _) (hb5 7)
        have m3 := mul_le_mul (hp9_le5 9) hc3 (abs_nonneg _) (hb5 9)
        have m4 := mul_nonneg (hb5 4) hS1_nn
        have m6 := mul_nonneg (hb5 6) hS1_nn
        have m8 := mul_nonneg (hb5 8) hS1_nn
        dsimp only [S3, B5]; linarith [hs3 0, hs3 1, hs3 3]
      · simp only [brockettFields_three, vecOf_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add]
        rw [show 4 * x 3 ^ 3 + 10 * (x 6 ^ 9 * x 0 + x 8 ^ 9 * x 1 + x 9 ^ 9 * x 2) =
          4 * x 3 ^ 3 + 10 * x 6 ^ 9 * x 0 + 10 * x 8 ^ 9 * x 1 + 10 * x 9 ^ 9 * x 2 by
          ring]
        have h := habs4 (4 * x 3 ^ 3) (10 * x 6 ^ 9 * x 0) (10 * x 8 ^ 9 * x 1)
          (10 * x 9 ^ 9 * x 2)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hp3 3,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h
        have m0 := mul_le_mul (hp9_le5 6) hc0 (abs_nonneg _) (hb5 6)
        have m1 := mul_le_mul (hp9_le5 8) hc1 (abs_nonneg _) (hb5 8)
        have m2 := mul_le_mul (hp9_le5 9) hc2 (abs_nonneg _) (hb5 9)
        have m4 := mul_nonneg (hb5 4) hS1_nn
        have m5 := mul_nonneg (hb5 5) hS1_nn
        have m7 := mul_nonneg (hb5 7) hS1_nn
        dsimp only [S3, B5]; linarith [hs3 0, hs3 1, hs3 2]
    have hS1_4 : S1 ^ 4 ≤ 64 * planarPow4 x := planar_sum_pow4_le x
    have hB5_2 : B5 ^ 2 ≤ 6 * bracketPow10 x := bracket_sum_pow5_sq_le x
    have hyoung1 : 4 * a * S3 ≤ 193 * homogGauge4 x := by
      have h1 : 4 * a * S3 ≤ 4 * a * S1 ^ 3 :=
        mul_le_mul_of_nonneg_left hS3_le (by positivity)
      have h2 : 4 * a * S1 ^ 3 ≤ a ^ 4 + 3 * S1 ^ 4 := by
        have hsq : 0 ≤ (a - S1) ^ 2 * ((a + S1) ^ 2 + 2 * S1 ^ 2) := by positivity
        linarith [show (a - S1) ^ 2 * ((a + S1) ^ 2 + 2 * S1 ^ 2) =
          a ^ 4 + 3 * S1 ^ 4 - 4 * a * S1 ^ 3 by ring]
      dsimp only [homogGauge4] at ha4 ⊢
      linarith [bracketPow10_nonneg x]
    have hyoung2 : 10 * a * B5 * S1 ≤ 195 * homogGauge4 x := by
      have haS_sq : (a * S1) ^ 2 ≤ (1 / 2) * (a ^ 4 + S1 ^ 4) := by
        have hsq := sq_nonneg (a ^ 2 - S1 ^ 2)
        linarith [show (a ^ 2 - S1 ^ 2) ^ 2 = a ^ 4 - 2 * (a * S1) ^ 2 + S1 ^ 4 by ring]
      have hprod : 2 * (a * S1) * B5 ≤ (a * S1) ^ 2 + B5 ^ 2 := by
        have hsq := sq_nonneg (a * S1 - B5)
        linarith [show (a * S1 - B5) ^ 2 = (a * S1) ^ 2 - 2 * (a * S1) * B5 + B5 ^ 2 by ring]
      dsimp only [homogGauge4] at ha4 ⊢
      linarith [planarPow4_nonneg x, bracketPow10_nonneg x]
    rw [brockettGI_def, closedLoopOscField_def, map_smul, smul_eq_mul, abs_mul]
    have hm := mul_le_mul_of_nonneg_left hDG_fk ha_nn
    dsimp only [a] at hm hyoung1 hyoung2
    linarith
  · have hzero : brockettGI 3 I k x = 0 := by
      simp [brockettGI_def, closedLoopOscField_def, brockettVI_def, hI]
    rw [hzero, map_zero, abs_zero]
    exact mul_nonneg (by norm_num) (homogGauge4_nonneg x)

/-- Uniform one-period Grönwall estimate for `homogGauge4` along classical solutions of `(3.4)` in
`Metric.closedBall 0 1` (`0 < ε ≤ 1`). -/
lemma homogGauge4_gronwall_le {γ ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    {x : ℝ → EuclideanSpace ℝ (Fin 10)}
    (hsol : IsClassicalSolutionOn
      (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1) (Icc 0 ε) x) :
    ∀ s ∈ Icc 0 ε, homogGauge4 (x s) ≤
      Real.exp (4 + 388 * |γ| * oscInputBoundConst brockettPairs brockettKappa) *
        homogGauge4 (x 0) := by
  let K_G := 4 + |γ| * (oscInputBoundConst brockettPairs brockettKappa / Real.sqrt ε) * 388
  have hK_nn : 0 ≤ K_G := by
    dsimp only [K_G]
    exact add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (abs_nonneg _)
      (div_nonneg (oscInputBoundConst_nonneg _ _) (Real.sqrt_nonneg _))) (by norm_num))
  let g : ℝ → ℝ := fun t ↦ homogGauge4 (x t)
  have hg_deriv : ∀ t ∈ Icc 0 ε,
      HasDerivAt g
        (fderiv ℝ homogGauge4 (x t)
          (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε (x t) t))
        t := fun t ht ↦
    ((differentiable_homogGauge4 (x t)).hasFDerivAt).comp_hasDerivAt t (hsol t ht).2
  have hg_cont : ContinuousOn g (Icc 0 ε) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hrhs : ∀ t ∈ Ioo 0 ε,
      ‖fderiv ℝ homogGauge4 (x t)
          (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε (x t) t)‖ ≤
        K_G * ‖g t‖ + 0 := by
    intro t ht
    have ht_Icc : t ∈ Icc 0 ε := ⟨ht.1.le, ht.2.le⟩
    have hxB := (hsol t ht_Icc).1
    rw [add_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (homogGauge4_nonneg (x t)),
      closedLoopField_def, map_add, map_smul, map_sum, smul_eq_mul]
    have hg0 : |fderiv ℝ homogGauge4 (x t) (brockettG0 (x t))| ≤ 4 * homogGauge4 (x t) := by
      have h : fderiv ℝ homogGauge4 (x t) (brockettG0 (x t)) = -4 * planarPow4 (x t) := by
        rw [fderiv_homogGauge4, brockettG0_eq]
        simp only [planarPow4, vecOf_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring
      rw [h, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (planarPow4_nonneg (x t))]
      dsimp only [homogGauge4]; linarith [bracketPow10_nonneg (x t)]
    have hsum : |∑ I ∈ brockettPairs, fderiv ℝ homogGauge4 (x t)
        (∑ k : Fin 4, oscillatingInput 4 brockettKappa I ε k t • brockettGI 3 I k (x t))| ≤
        (oscInputBoundConst brockettPairs brockettKappa / Real.sqrt ε) *
          (388 * homogGauge4 (x t)) := by
      calc _ ≤ ∑ I ∈ brockettPairs, ∑ k : Fin 4,
              |oscillatingInput 4 brockettKappa I ε k t| *
                |fderiv ℝ homogGauge4 (x t) (brockettGI 3 I k (x t))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
            rw [map_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [map_smul, smul_eq_mul, abs_mul]
        _ ≤ ∑ I ∈ brockettPairs, ∑ k : Fin 4,
              |oscillatingInput 4 brockettKappa I ε k t| * (388 * homogGauge4 (x t)) :=
            Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (abs_fderiv_homogGauge4_gI_le (I := I) k hxB) (abs_nonneg _)
        _ = (∑ I ∈ brockettPairs, ∑ k : Fin 4, |oscillatingInput 4 brockettKappa I ε k t|) *
              (388 * homogGauge4 (x t)) := by simp only [Finset.sum_mul]
        _ ≤ (oscInputBoundConst brockettPairs brockettKappa / Real.sqrt ε) *
              (388 * homogGauge4 (x t)) :=
            mul_le_mul_of_nonneg_right
              (oscillatingInput_sum_bound brockettPairs (by decide) brockettKappa ε t)
              (mul_nonneg (by norm_num) (homogGauge4_nonneg _))
    calc |fderiv ℝ homogGauge4 (x t) (brockettG0 (x t)) +
            γ * ∑ I ∈ brockettPairs, fderiv ℝ homogGauge4 (x t)
              (∑ k : Fin 4, oscillatingInput 4 brockettKappa I ε k t • brockettGI 3 I k (x t))|
        ≤ |fderiv ℝ homogGauge4 (x t) (brockettG0 (x t))| +
            |γ| * |∑ I ∈ brockettPairs, fderiv ℝ homogGauge4 (x t)
              (∑ k : Fin 4, oscillatingInput 4 brockettKappa I ε k t • brockettGI 3 I k (x t))| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (le_of_eq (abs_mul _ _)))
      _ ≤ 4 * homogGauge4 (x t) +
            |γ| * ((oscInputBoundConst brockettPairs brockettKappa / Real.sqrt ε) *
              (388 * homogGauge4 (x t))) :=
          add_le_add hg0 (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
      _ = K_G * g t := by dsimp only [K_G, g]; ring
  intro s hs
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0) ⟨le_rfl, hε.le⟩
    hg_cont (fun t ht ↦ hg_deriv t ⟨ht.1.le, ht.2.le⟩) le_rfl hrhs s hs
  rw [sub_zero, abs_of_nonneg hs.1, Real.norm_eq_abs, abs_of_nonneg (homogGauge4_nonneg (x s)),
    Real.norm_eq_abs, abs_of_nonneg (homogGauge4_nonneg (x 0))] at hgron
  have hgb : gronwallBound (g 0) K_G 0 s ≤ g 0 * Real.exp (K_G * s) := by
    unfold gronwallBound; split_ifs with h0
    · simp [h0]
    · ring_nf; exact le_rfl
  have hKs : K_G * s ≤ 4 + 388 * |γ| * oscInputBoundConst brockettPairs brockettKappa := by
    have h1 : K_G * s ≤ K_G * ε := mul_le_mul_of_nonneg_left hs.2 hK_nn
    have hrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hrt_le1 : Real.sqrt ε ≤ 1 := (Real.sqrt_le_sqrt hε_le).trans_eq Real.sqrt_one
    have h2 : K_G * ε = 4 * ε +
        388 * |γ| * oscInputBoundConst brockettPairs brockettKappa * Real.sqrt ε := by
      dsimp only [K_G]
      calc (4 + |γ| * (oscInputBoundConst brockettPairs brockettKappa / Real.sqrt ε) * 388) * ε
          = 4 * ε + 388 * |γ| * oscInputBoundConst brockettPairs brockettKappa *
              (ε / Real.sqrt ε) := by ring
        _ = 4 * ε + 388 * |γ| * oscInputBoundConst brockettPairs brockettKappa * Real.sqrt ε := by
            congr 2; rw [div_eq_iff hrt_ne, Real.mul_self_sqrt hε.le]
    have hosc_nn := oscInputBoundConst_nonneg brockettPairs brockettKappa
    have h3 : (388 * |γ| * oscInputBoundConst brockettPairs brockettKappa) * Real.sqrt ε ≤
        (388 * |γ| * oscInputBoundConst brockettPairs brockettKappa) * 1 :=
      mul_le_mul_of_nonneg_left hrt_le1 (by positivity)
    linarith
  exact hgron.trans (hgb.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKs)
    (homogGauge4_nonneg _)).trans_eq (mul_comm _ _)))

end Papers.arxiv_2503_18006
