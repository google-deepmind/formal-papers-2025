module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Raphael Hauser, Yang Liu,
   Karl Welzel, Wenqi Zhu, "Efficient Implementation of Third-Order Tensor Methods with Adaptive
   Regularization for Unconstrained Optimization", arXiv:2501.00404 (v3),
   https://arxiv.org/abs/2501.00404, DOI: https://doi.org/10.1007/s12532-026-00313-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Papers.arxiv_2501_00404.Models
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Benchmark Test Functions and Third-Order Slalom and Hairpin Constructions

Formalizes the benchmark objective functions and piecewise $C^3$ test-function constructions from
`arXiv:2501.00404v3`:

## Main declarations

- `regThirdOrderPoly`, `regThirdOrderPoly_zero`, `regThirdOrderPoly_coercive`,
  `regThirdOrderPoly_exists_isMinOn_univ`: regularized third-order polynomial test objective, its
  value at the origin, coercivity for $c \ge 4$, and existence of a global minimizer.
- `rosenbrock`, `rosenbrock_nonneg`, `rosenbrock_ones`, `rosenbrock_eq_zero_iff`,
  `rosenbrock_isMinOn_univ_iff`, `rosenbrock_zero`: multidimensional Rosenbrock function,
  nonnegativity, unique global minimizer at $(1, \dots, 1)^\top$ for $d \ge 2$, and value $d - 1$
  at the default starting point $0$.
- `sigmoid`, `hasDerivAt_sigmoid`, `nlsObjective`, `nlsObjective_nonneg`, `nlsObjective_le_one`,
  `nlsObjective_zero`: logistic sigmoid and binary-classification nonlinear least-squares
  objective.
- `slalomHelperPoly`, `slalomH1`, `slalomH2`, `slalomH2_contDiff_three`,
  `slalomH2_saddle_at_half_int`, `slalomH3`, `slalomStep01`, `slalomStep01_contDiff_three`: 1D
  Hermite building blocks (Eq. (33)) and $C^3$ step transition.
- Companion module `SlalomHairpin`: 2D `slalomH4`, `slalomStepFun`, `hairpinBarrier`,
  `fHairpin`, `fSlalom`, `fSlalomCorrected`, and the Eq. (40) discrepancy witness.

## Source correspondence

- `appendix.tex`: Appendix A (Test functions), Appendix A.1 (Eq. (30)),
  Appendix A.2 (Eq. (31)), Appendix A.3 (Eq. (32)), Appendix A.4 (Eq. (33), Eq. (37),
  Eq. (39), Eq. (40)).

## Formalization notes

- In Eq. (40) (`appendix.tex:150-152`), the printed $y \le 0$ branch writes
  $g(x + 1 - 2\lfloor (x + 1) / 2 \rfloor, y) + 2\lfloor (x + 1) / 2 \rfloor$, whose first
  argument ranges over $[0, 2)$ rather than $[-1, 1]$ (for instance $3 / 2 \notin [-1, 1]$ at
  $x = 1 / 2$) and evaluates to $1$ at $(x, y) = (0, 0)$ whereas the $y \ge 0$ branch evaluates
  to $0$ (`slalom_printed_y0_discrepancy`). Omitting the inner $+ 1$ yields
  $g(x - 2\lfloor (x + 1) / 2 \rfloor, y) + 2\lfloor (x + 1) / 2 \rfloor$ (`fSlalomCorrected`),
  keeping both shifted arguments in $[-1, 1)$ and making both branches agree identically with
  $r x + h_2(x)$ along $y = 0$ (`slalom_corrected_branches_agree_at_zero`,
  `fSlalomCorrected_continuous`).
-/

public section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2501_00404

/-! ### Smoothness gluing helpers on `ℝ` -/

section C3GluingHelpers

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {a d : ℝ}
    (hL : HasDerivWithinAt f d (Iic a) a) (hR : HasDerivWithinAt f d (Ici a) a) :
    HasDerivAt f d a := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
  exact hL.union hR

private lemma continuousAt_of_Iic_Ici {f : ℝ → ℝ} {a : ℝ}
    (hL : ContinuousWithinAt f (Iic a) a) (hR : ContinuousWithinAt f (Ici a) a) :
    ContinuousAt f a := by
  rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := a)]
  exact hL.union hR

private lemma Icc_mem_nhdsWithin_Iic {b a : ℝ} (hba : b < a) :
    Icc b a ∈ 𝓝[Iic a] a :=
  Filter.mem_of_superset (inter_mem_nhdsWithin (Iic a) (Ioi_mem_nhds hba))
    fun _ hx ↦ ⟨hx.2.le, hx.1⟩

private lemma Icc_mem_nhdsWithin_Ici {a c : ℝ} (hac : a < c) :
    Icc a c ∈ 𝓝[Ici a] a :=
  Filter.mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds hac))
    fun _ hx ↦ ⟨hx.1, hx.2.le⟩

private lemma hasDerivWithinAt_Iic_of_eqOn_Icc {f g : ℝ → ℝ} {b a d : ℝ} (hba : b < a)
    (heq : EqOn f g (Icc b a)) (hg : HasDerivAt g d a) :
    HasDerivWithinAt f d (Iic a) a :=
  hg.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhdsWithin_Iic hba) heq) (heq ⟨hba.le, le_rfl⟩)

private lemma hasDerivWithinAt_Ici_of_eqOn_Icc {f g : ℝ → ℝ} {a c d : ℝ} (hac : a < c)
    (heq : EqOn f g (Icc a c)) (hg : HasDerivAt g d a) :
    HasDerivWithinAt f d (Ici a) a :=
  hg.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhdsWithin_Ici hac) heq) (heq ⟨le_rfl, hac.le⟩)

private lemma contDiff_three_of_hasDerivAt {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : ∀ x, HasDerivAt f (f₁ x) x)
    (hf₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₃ : ∀ x, HasDerivAt f₂ (f₃ x) x)
    (hc₃ : Continuous f₃) :
    ContDiff ℝ 3 f ∧ deriv f = f₁ ∧ iteratedDeriv 2 f = f₂ ∧ iteratedDeriv 3 f = f₃ := by
  have hd₀ : deriv f = f₁ := funext fun x ↦ (hf₁ x).deriv
  have hd₁ : deriv f₁ = f₂ := funext fun x ↦ (hf₂ x).deriv
  have hd₂ : deriv f₂ = f₃ := funext fun x ↦ (hf₃ x).deriv
  have hc₁ : ContDiff ℝ 1 f₂ :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf₃ x).differentiableAt, hd₂ ▸ hc₃⟩
  have hc₂ : ContDiff ℝ 2 f₁ := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl]
    exact contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hf₂ x).differentiableAt, by simp, hd₁ ▸ hc₁⟩
  have hc₀ : ContDiff ℝ 3 f := by
    rw [show (3 : ℕ∞ω) = 2 + 1 from rfl]
    exact contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hf₁ x).differentiableAt, by simp, hd₀ ▸ hc₂⟩
  have hi₂ : iteratedDeriv 2 f = f₂ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd₀, hd₁]
  have hi₃ : iteratedDeriv 3 f = f₃ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hi₂, hd₂]
  exact ⟨hc₀, hd₀, hi₂, hi₃⟩

end C3GluingHelpers

/-! ### Regularized third-order polynomials -/

section RegThirdOrderPoly

/-- Regularized third-order polynomial test objective
`f(x) = ⟪b, x⟫ + (1 / 2) ⟪x, H x⟫ + (1 / 6) T(x, x, x) + ‖x‖ ^ c` on `ℝ ^ d`. -/
noncomputable def regThirdOrderPoly {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (c : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ + (1 / 6 : ℝ) * T (fun _ ↦ x) + ‖x‖ ^ c

lemma regThirdOrderPoly_def {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (c : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    regThirdOrderPoly b H T c x =
      ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ +
        (1 / 6 : ℝ) * T (fun _ ↦ x) + ‖x‖ ^ c := by
  rw [regThirdOrderPoly]

/-- For `1 ≤ c`, the regularized third-order polynomial vanishes at `0`. -/
@[simp, grind =]
theorem regThirdOrderPoly_zero {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    {c : ℕ} (hc : 1 ≤ c) :
    regThirdOrderPoly b H T c 0 = 0 := by
  have hT : T (fun _ ↦ 0) = 0 := T.map_coord_zero (0 : Fin 3) rfl
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp hc
  rw [regThirdOrderPoly_def, inner_zero_right, map_zero, inner_zero_right, hT, norm_zero,
    zero_pow hc0]
  ring

/-- Continuity of `regThirdOrderPoly b H T c` on `ℝ ^ d`. -/
theorem regThirdOrderPoly_continuous {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d)) ℝ) (c : ℕ) :
    Continuous (regThirdOrderPoly b H T c) := by
  have hH : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ H.toEuclideanLin x) :=
    H.toEuclideanLin.continuous_of_finiteDimensional
  have hT : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ T (fun _ ↦ x)) :=
    T.cont.comp (continuous_pi fun _ ↦ continuous_id)
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪b, x⟫_ℝ) :=
    continuous_const.inner continuous_id
  have h2 :
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ) :=
    continuous_const.mul (continuous_id.inner hH)
  have h3 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 6 : ℝ) * T (fun _ ↦ x)) :=
    continuous_const.mul hT
  have h4 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ c) :=
    continuous_norm.pow c
  have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ +
        (1 / 6 : ℝ) * T (fun _ ↦ x) + ‖x‖ ^ c) :=
    ((h1.add h2).add h3).add h4
  have heq : regThirdOrderPoly b H T c = fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ +
        (1 / 6 : ℝ) * T (fun _ ↦ x) + ‖x‖ ^ c :=
    funext (regThirdOrderPoly_def b H T c)
  rwa [heq]

/-- For regularization exponent `4 ≤ c`, `regThirdOrderPoly b H T c` is coercive on `ℝ ^ d`. -/
theorem regThirdOrderPoly_coercive {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    {c : ℕ} (hc : 4 ≤ c) :
    Tendsto (regThirdOrderPoly b H T c) (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap H.toEuclideanLin
  let M : ℝ := ‖b‖ + ‖L‖ + ‖T‖ + 1
  rw [Filter.tendsto_atTop]
  intro R
  have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
    tendsto_norm_cocompact_atTop
  filter_upwards [hnorm.eventually (eventually_ge_atTop (max 1 (M + max R 0)))] with x hx
  have hx1 : 1 ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hxM : M + max R 0 ≤ ‖x‖ := le_trans (le_max_right _ _) hx
  have hx_nonneg : 0 ≤ ‖x‖ := by linarith
  have hx2 : ‖x‖ ≤ ‖x‖ ^ 3 := by nlinarith [sq_nonneg ‖x‖]
  have hx3 : ‖x‖ ^ 2 ≤ ‖x‖ ^ 3 := by nlinarith [sq_nonneg ‖x‖]
  have hb : -‖b‖ * ‖x‖ ≤ ⟪b, x⟫_ℝ :=
    neg_mul_eq_neg_mul ‖b‖ ‖x‖ ▸ neg_le_of_abs_le (abs_real_inner_le_norm b x)
  have hH_norm : |⟪x, H.toEuclideanLin x⟫_ℝ| ≤ ‖L‖ * ‖x‖ ^ 2 := by
    calc |⟪x, H.toEuclideanLin x⟫_ℝ|
        ≤ ‖x‖ * ‖L x‖ := abs_real_inner_le_norm x (L x)
      _ ≤ ‖x‖ * (‖L‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm x) hx_nonneg
      _ = ‖L‖ * ‖x‖ ^ 2 := by ring
  have hH_lb : -‖L‖ * ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ := by
    have := neg_le_of_abs_le hH_norm
    have hL0 : 0 ≤ ‖L‖ * ‖x‖ ^ 2 := by positivity
    linarith
  have hT_norm : |T (fun _ ↦ x)| ≤ ‖T‖ * ‖x‖ ^ 3 := by
    simpa [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      T.le_opNorm (fun _ ↦ x)
  have hT_lb : -‖T‖ * ‖x‖ ^ 3 ≤ (1 / 6 : ℝ) * T (fun _ ↦ x) := by
    have := neg_le_of_abs_le hT_norm
    have hT0 : 0 ≤ ‖T‖ * ‖x‖ ^ 3 := by positivity
    linarith
  have hpow : ‖x‖ ^ 4 ≤ ‖x‖ ^ c := pow_le_pow_right₀ hx1 hc
  have h1_3 : (1 : ℝ) ≤ ‖x‖ ^ 3 := by nlinarith
  have hdiff_nonneg : 0 ≤ ‖x‖ - M := by
    have : 0 ≤ max R 0 := le_max_right R 0
    linarith
  calc R ≤ max R 0 := le_max_left R 0
    _ ≤ (‖x‖ - M) * 1 := by linarith
    _ ≤ (‖x‖ - M) * ‖x‖ ^ 3 := mul_le_mul_of_nonneg_left h1_3 hdiff_nonneg
    _ = ‖x‖ ^ 4 - (‖b‖ + ‖L‖ + ‖T‖ + 1) * ‖x‖ ^ 3 := by ring
    _ ≤ ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ +
          (1 / 6 : ℝ) * T (fun _ ↦ x) + ‖x‖ ^ c := by
        have hb' : -‖b‖ * ‖x‖ ^ 3 ≤ -‖b‖ * ‖x‖ := by nlinarith [norm_nonneg b]
        have hL' : -‖L‖ * ‖x‖ ^ 3 ≤ -‖L‖ * ‖x‖ ^ 2 := by nlinarith [norm_nonneg L]
        linarith
    _ = regThirdOrderPoly b H T c x := (regThirdOrderPoly_def b H T c x).symm

/-- For `4 ≤ c`, `regThirdOrderPoly b H T c` attains a global minimum on `ℝ ^ d`. -/
theorem regThirdOrderPoly_exists_isMinOn_univ {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    {c : ℕ} (hc : 4 ≤ c) :
    ∃ x_star : EuclideanSpace ℝ (Fin d), IsMinOn (regThirdOrderPoly b H T c) univ x_star := by
  obtain ⟨x_star, hx⟩ := (regThirdOrderPoly_continuous b H T c).exists_forall_le
    (regThirdOrderPoly_coercive b H T hc)
  exact ⟨x_star, fun y _ ↦ hx y⟩

end RegThirdOrderPoly

/-! ### Multidimensional Rosenbrock function -/

section Rosenbrock

/-- Multidimensional Rosenbrock objective
`f(x) = ∑_{i = 0}^{d - 2} (100 (x_i ^ 2 - x_{i + 1}) ^ 2 + (x_i - 1) ^ 2)` on `ℝ ^ d`. -/
def rosenbrock (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin (d - 1),
    (100 * (x.ofLp ⟨i.1, by omega⟩ ^ 2 - x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 +
      (x.ofLp ⟨i.1, by omega⟩ - 1) ^ 2)

lemma rosenbrock_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rosenbrock d x =
      ∑ i : Fin (d - 1),
        (100 * (x.ofLp ⟨i.1, by omega⟩ ^ 2 - x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 +
          (x.ofLp ⟨i.1, by omega⟩ - 1) ^ 2) := by
  rw [rosenbrock]

/-- The all-ones vector `(1, ..., 1)^\top` in `ℝ ^ d`. -/
def rosenbrockOnes (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

lemma rosenbrockOnes_def (d : ℕ) :
    rosenbrockOnes d = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by
  rw [rosenbrockOnes]

@[simp, grind =]
lemma rosenbrockOnes_ofLp (d : ℕ) (i : Fin d) :
    (rosenbrockOnes d).ofLp i = 1 := by
  simp [rosenbrockOnes_def]

/-- The multidimensional Rosenbrock function is everywhere nonnegative. -/
theorem rosenbrock_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rosenbrock d x := by
  rw [rosenbrock_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- At `x* = (1, ..., 1)^\top`, the multidimensional Rosenbrock function vanishes. -/
@[simp, grind =]
theorem rosenbrock_ones (d : ℕ) :
    rosenbrock d (rosenbrockOnes d) = 0 := by
  simp [rosenbrock_def]

/-- For `2 ≤ d`, `rosenbrock d x = 0` if and only if every coordinate of `x` equals `1`,
establishing that `(1, ..., 1)^\top` is the unique global minimizer of `rosenbrock d`. -/
theorem rosenbrock_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    rosenbrock d x = 0 ↔ ∀ i : Fin d, x.ofLp i = 1 := by
  constructor
  · intro h0
    rw [rosenbrock_def] at h0
    have hterm : ∀ i : Fin (d - 1),
        100 * (x.ofLp ⟨i.1, by omega⟩ ^ 2 - x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 +
          (x.ofLp ⟨i.1, by omega⟩ - 1) ^ 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).mp h0 i (Finset.mem_univ i)
    intro j
    by_cases hj : j.1 < d - 1
    · have hi := hterm ⟨j.1, hj⟩
      have hsq1 : 0 ≤ (x.ofLp ⟨j.1, by omega⟩ ^ 2 - x.ofLp ⟨j.1 + 1, by omega⟩) ^ 2 := sq_nonneg _
      have hsq2 : (x.ofLp j - 1) ^ 2 = 0 := by
        have hsub : (x.ofLp ⟨j.1, by omega⟩ - 1) ^ 2 ≤ 0 := by linarith
        have hge : 0 ≤ (x.ofLp j - 1) ^ 2 := sq_nonneg _
        have hj' : (⟨j.1, by omega⟩ : Fin d) = j := Fin.ext rfl
        rw [hj'] at hsub
        linarith
      linarith [sq_eq_zero_iff.mp hsq2]
    · have hjeq : j.1 = d - 1 := by omega
      let k : Fin (d - 1) := ⟨d - 2, by omega⟩
      have hk := hterm k
      have hk1 : (x.ofLp ⟨k.1, by omega⟩ - 1) ^ 2 = 0 := by
        have hsq : 0 ≤ (x.ofLp ⟨k.1, by omega⟩ ^ 2 - x.ofLp ⟨k.1 + 1, by omega⟩) ^ 2 := sq_nonneg _
        have hle : (x.ofLp ⟨k.1, by omega⟩ - 1) ^ 2 ≤ 0 := by linarith
        linarith [sq_nonneg (x.ofLp ⟨k.1, by omega⟩ - 1)]
      have xk_eq : x.ofLp ⟨k.1, by omega⟩ = 1 := by linarith [sq_eq_zero_iff.mp hk1]
      have hk2 : (x.ofLp ⟨k.1, by omega⟩ ^ 2 - x.ofLp ⟨k.1 + 1, by omega⟩) ^ 2 = 0 := by
        have hle : 100 * (x.ofLp ⟨k.1, by omega⟩ ^ 2 - x.ofLp ⟨k.1 + 1, by omega⟩) ^ 2 ≤ 0 := by
          linarith
        have hge : 0 ≤ (x.ofLp ⟨k.1, by omega⟩ ^ 2 - x.ofLp ⟨k.1 + 1, by omega⟩) ^ 2 := sq_nonneg _
        linarith
      have xk1_eq : x.ofLp ⟨k.1 + 1, by omega⟩ = 1 := by
        have := sq_eq_zero_iff.mp hk2
        nlinarith [xk_eq]
      have hkj : (⟨k.1 + 1, by omega⟩ : Fin d) = j := by
        ext
        change d - 2 + 1 = j.1
        omega
      simpa [hkj] using xk1_eq
  · intro hx
    simp [rosenbrock_def, hx]

/-- For `2 ≤ d`, `rosenbrockOnes d` is the unique global minimizer of `rosenbrock d`. -/
theorem rosenbrock_isMinOn_univ_iff {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (rosenbrock d) univ x ↔ x = rosenbrockOnes d := by
  constructor
  · intro hmin
    have hle : rosenbrock d x ≤ 0 := by
      simpa using (hmin (mem_univ (rosenbrockOnes d)) : rosenbrock d x ≤ _)
    have h0 : rosenbrock d x = 0 := le_antisymm hle (rosenbrock_nonneg d x)
    have hcoords := (rosenbrock_eq_zero_iff hd x).mp h0
    ext i
    simp [hcoords i]
  · rintro rfl y _
    simpa using rosenbrock_nonneg d y

/-- At the default starting point `0`, `rosenbrock d 0 = d - 1` for `1 ≤ d`. -/
@[simp]
theorem rosenbrock_zero {d : ℕ} (hd : 1 ≤ d) :
    rosenbrock d 0 = (d : ℝ) - 1 := by
  rw [rosenbrock_def]
  simp [Nat.cast_sub hd]

end Rosenbrock

/-! ### Nonlinear least-squares objective -/

section NonlinearLeastSquares

/-- Standard logistic sigmoid function `ψ(t) = 1 / (1 + exp (-t))`. -/
noncomputable def sigmoid (t : ℝ) : ℝ :=
  1 / (1 + Real.exp (-t))

lemma sigmoid_def (t : ℝ) :
    sigmoid t = 1 / (1 + Real.exp (-t)) := by
  rw [sigmoid]

@[simp, grind =]
theorem sigmoid_zero : sigmoid 0 = 1 / 2 := by
  rw [sigmoid_def]
  norm_num

/-- `sigmoid t` is strictly positive for every `t : ℝ`. -/
theorem sigmoid_pos (t : ℝ) : 0 < sigmoid t := by
  rw [sigmoid_def]
  have : 0 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  positivity

/-- `sigmoid t < 1` for every `t : ℝ`. -/
theorem sigmoid_lt_one (t : ℝ) : sigmoid t < 1 := by
  rw [sigmoid_def, div_lt_one (by linarith [Real.exp_pos (-t)])]
  linarith [Real.exp_pos (-t)]

/-- The derivative of `sigmoid` satisfies `sigmoid' t = sigmoid t * (1 - sigmoid t)`. -/
theorem hasDerivAt_sigmoid (t : ℝ) :
    HasDerivAt sigmoid (sigmoid t * (1 - sigmoid t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using HasDerivAt.const_add 1 (hasDerivAt_neg t).exp
  have hne : 1 + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (-s))⁻¹)
      (-(-Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2) t := h1.inv hne
  have heq : sigmoid = fun s : ℝ ↦ (1 + Real.exp (-s))⁻¹ := by
    ext s
    simp [sigmoid_def]
  have hrhs : sigmoid t * (1 - sigmoid t) = -(-Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2 := by
    rw [sigmoid_def]
    field_simp [hne]
    ring
  rw [hrhs, heq]
  exact hinv

/-- Binary-classification nonlinear least-squares objective
`f(x) = (1 / n) ∑_{i = 0}^{n - 1} (sigmoid ⟪a_i, x⟫ - b_i) ^ 2`. -/
noncomputable def nlsObjective {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (sigmoid ⟪a i, x⟫_ℝ - b i) ^ 2

lemma nlsObjective_def {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nlsObjective a b x = (1 / (n : ℝ)) * ∑ i : Fin n, (sigmoid ⟪a i, x⟫_ℝ - b i) ^ 2 := by
  rw [nlsObjective]

/-- Nonnegativity of the nonlinear least-squares objective. -/
theorem nlsObjective_nonneg {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ nlsObjective a b x := by
  rw [nlsObjective_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Strict upper bound `nlsObjective a b x < 1` for binary labels `b_i ∈ {0, 1}` and `1 ≤ n`. -/
theorem nlsObjective_lt_one {n d : ℕ} {a : Fin n → EuclideanSpace ℝ (Fin d)}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) :
    nlsObjective a b x < 1 := by
  rw [nlsObjective_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ i : Fin n, (sigmoid ⟪a i, x⟫_ℝ - b i) ^ 2 < 1 := by
    intro i
    have hs0 := sigmoid_pos ⟪a i, x⟫_ℝ
    have hs1 := sigmoid_lt_one ⟪a i, x⟫_ℝ
    rcases hb i with h0 | h1
    · rw [h0]; nlinarith
    · rw [mem_singleton_iff.mp h1]; nlinarith
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum : ∑ i : Fin n, (sigmoid ⟪a i, x⟫_ℝ - b i) ^ 2 < n := by
    calc ∑ i : Fin n, (sigmoid ⟪a i, x⟫_ℝ - b i) ^ 2
        < ∑ _i : Fin n, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hterm i
      _ = n := by simp
  calc (1 / (n : ℝ)) * ∑ i : Fin n, (sigmoid ⟪a i, x⟫_ℝ - b i) ^ 2
      < (1 / (n : ℝ)) * n := mul_lt_mul_of_pos_left hsum (by positivity)
    _ = 1 := one_div_mul_cancel hn_pos.ne'

/-- Upper bound `nlsObjective a b x ≤ 1` for binary labels `b_i ∈ {0, 1}` and `1 ≤ n`. -/
theorem nlsObjective_le_one {n d : ℕ} {a : Fin n → EuclideanSpace ℝ (Fin d)}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) :
    nlsObjective a b x ≤ 1 :=
  (nlsObjective_lt_one hb hn x).le

/-- At the default starting point `x = 0` with binary labels `b_i ∈ {0, 1}` and `1 ≤ n`,
`nlsObjective a b 0 = 1 / 4`. -/
theorem nlsObjective_zero {n d : ℕ} {a : Fin n → EuclideanSpace ℝ (Fin d)}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) :
    nlsObjective a b 0 = 1 / 4 := by
  rw [nlsObjective_def]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hterm :
      ∀ i : Fin n, (sigmoid ⟪a i, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ - b i) ^ 2 = 1 / 4 := by
    intro i
    rcases hb i with h0 | h1
    · rw [h0, inner_zero_right, sigmoid_zero]; norm_num
    · rw [mem_singleton_iff.mp h1, inner_zero_right, sigmoid_zero]; norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

end NonlinearLeastSquares

/-! ### Slalom and hairpin turn functions -/

section SlalomAndHairpin

/-- Septic Hermite helper polynomial family `q_z(x)` satisfying `q(0) = 0`, `q(1) = 1`,
`q'(0) = q'(1) = 0`, `q''(0) = q''(1) = 0`, and `q'''(0) = q'''(1) = z`. -/
noncomputable def slalomHelperPoly (z x : ℝ) : ℝ :=
  -20 * x ^ 7 + 70 * x ^ 6 - 84 * x ^ 5 + 35 * x ^ 4 +
    (z / 6) * (2 * x ^ 7 - 7 * x ^ 6 + 9 * x ^ 5 - 5 * x ^ 4 + x ^ 3)

lemma slalomHelperPoly_def (z x : ℝ) :
    slalomHelperPoly z x =
      -20 * x ^ 7 + 70 * x ^ 6 - 84 * x ^ 5 + 35 * x ^ 4 +
        (z / 6) * (2 * x ^ 7 - 7 * x ^ 6 + 9 * x ^ 5 - 5 * x ^ 4 + x ^ 3) := by
  rw [slalomHelperPoly]

private noncomputable def slalomHelperPolyD1 (z x : ℝ) : ℝ :=
  -140 * x ^ 6 + 420 * x ^ 5 - 420 * x ^ 4 + 140 * x ^ 3 +
    (z / 6) * (14 * x ^ 6 - 42 * x ^ 5 + 45 * x ^ 4 - 20 * x ^ 3 + 3 * x ^ 2)

private noncomputable def slalomHelperPolyD2 (z x : ℝ) : ℝ :=
  -840 * x ^ 5 + 2100 * x ^ 4 - 1680 * x ^ 3 + 420 * x ^ 2 +
    (z / 6) * (84 * x ^ 5 - 210 * x ^ 4 + 180 * x ^ 3 - 60 * x ^ 2 + 6 * x)

private noncomputable def slalomHelperPolyD3 (z x : ℝ) : ℝ :=
  -4200 * x ^ 4 + 8400 * x ^ 3 - 5040 * x ^ 2 + 840 * x +
    (z / 6) * (420 * x ^ 4 - 840 * x ^ 3 + 540 * x ^ 2 - 120 * x + 6)

private lemma hasDerivAt_slalomHelperPoly (z x : ℝ) :
    HasDerivAt (slalomHelperPoly z) (slalomHelperPolyD1 z x) x := by
  have hp : ∀ k : ℕ, HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * x ^ (k - 1)) x :=
    fun k ↦ hasDerivAt_pow k x
  have h := (((((hp 7).const_mul (-20)).add ((hp 6).const_mul 70)).sub
      ((hp 5).const_mul 84)).add ((hp 4).const_mul 35)).add
    (((((((hp 7).const_mul 2).sub ((hp 6).const_mul 7)).add
      ((hp 5).const_mul 9)).sub ((hp 4).const_mul 5)).add (hp 3)).const_mul (z / 6))
  convert h using 1
  · ext t; simp [slalomHelperPoly_def]
  · simp [slalomHelperPolyD1]; ring

private lemma hasDerivAt_slalomHelperPolyD1 (z x : ℝ) :
    HasDerivAt (slalomHelperPolyD1 z) (slalomHelperPolyD2 z x) x := by
  have hp : ∀ k : ℕ, HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * x ^ (k - 1)) x :=
    fun k ↦ hasDerivAt_pow k x
  have h := (((((hp 6).const_mul (-140)).add ((hp 5).const_mul 420)).sub
      ((hp 4).const_mul 420)).add ((hp 3).const_mul 140)).add
    (((((((hp 6).const_mul 14).sub ((hp 5).const_mul 42)).add
      ((hp 4).const_mul 45)).sub ((hp 3).const_mul 20)).add
      ((hp 2).const_mul 3)).const_mul (z / 6))
  convert h using 1
  · ext t; simp [slalomHelperPolyD1]
  · simp [slalomHelperPolyD2]; ring

private lemma hasDerivAt_slalomHelperPolyD2 (z x : ℝ) :
    HasDerivAt (slalomHelperPolyD2 z) (slalomHelperPolyD3 z x) x := by
  have hp : ∀ k : ℕ, HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * x ^ (k - 1)) x :=
    fun k ↦ hasDerivAt_pow k x
  have h := (((((hp 5).const_mul (-840)).add ((hp 4).const_mul 2100)).sub
      ((hp 3).const_mul 1680)).add ((hp 2).const_mul 420)).add
    (((((((hp 5).const_mul 84).sub ((hp 4).const_mul 210)).add
      ((hp 3).const_mul 180)).sub ((hp 2).const_mul 60)).add
      ((hasDerivAt_id x).const_mul 6)).const_mul (z / 6))
  convert h using 1
  · ext t; simp [slalomHelperPolyD2]
  · simp [slalomHelperPolyD3]; ring

private lemma deriv_slalomHelperPoly_eq (z : ℝ) :
    deriv (slalomHelperPoly z) = slalomHelperPolyD1 z :=
  funext fun x ↦ (hasDerivAt_slalomHelperPoly z x).deriv

private lemma iteratedDeriv_two_slalomHelperPoly_eq (z : ℝ) :
    iteratedDeriv 2 (slalomHelperPoly z) = slalomHelperPolyD2 z := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_slalomHelperPoly_eq]
  exact funext fun x ↦ (hasDerivAt_slalomHelperPolyD1 z x).deriv

private lemma iteratedDeriv_three_slalomHelperPoly_eq (z : ℝ) :
    iteratedDeriv 3 (slalomHelperPoly z) = slalomHelperPolyD3 z := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    iteratedDeriv_two_slalomHelperPoly_eq]
  exact funext fun x ↦ (hasDerivAt_slalomHelperPolyD2 z x).deriv

@[simp, grind =]
theorem slalomHelperPoly_zero (z : ℝ) : slalomHelperPoly z 0 = 0 := by
  rw [slalomHelperPoly_def]; ring

@[simp, grind =]
theorem slalomHelperPoly_one (z : ℝ) : slalomHelperPoly z 1 = 1 := by
  rw [slalomHelperPoly_def]; ring

@[simp, grind =]
theorem deriv_slalomHelperPoly_zero (z : ℝ) : deriv (slalomHelperPoly z) 0 = 0 := by
  rw [deriv_slalomHelperPoly_eq, slalomHelperPolyD1]; ring

@[simp, grind =]
theorem deriv_slalomHelperPoly_one (z : ℝ) : deriv (slalomHelperPoly z) 1 = 0 := by
  rw [deriv_slalomHelperPoly_eq, slalomHelperPolyD1]; ring

@[simp]
theorem iteratedDeriv_one_slalomHelperPoly_zero (z : ℝ) :
    iteratedDeriv 1 (slalomHelperPoly z) 0 = 0 := by
  simp [iteratedDeriv_one]

@[simp]
theorem iteratedDeriv_one_slalomHelperPoly_one (z : ℝ) :
    iteratedDeriv 1 (slalomHelperPoly z) 1 = 0 := by
  simp [iteratedDeriv_one]

@[simp, grind =]
theorem iteratedDeriv_two_slalomHelperPoly_zero (z : ℝ) :
    iteratedDeriv 2 (slalomHelperPoly z) 0 = 0 := by
  rw [iteratedDeriv_two_slalomHelperPoly_eq, slalomHelperPolyD2]; ring

@[simp, grind =]
theorem iteratedDeriv_two_slalomHelperPoly_one (z : ℝ) :
    iteratedDeriv 2 (slalomHelperPoly z) 1 = 0 := by
  rw [iteratedDeriv_two_slalomHelperPoly_eq, slalomHelperPolyD2]; ring

@[simp, grind =]
theorem iteratedDeriv_three_slalomHelperPoly_zero (z : ℝ) :
    iteratedDeriv 3 (slalomHelperPoly z) 0 = z := by
  rw [iteratedDeriv_three_slalomHelperPoly_eq, slalomHelperPolyD3]; ring

@[simp, grind =]
theorem iteratedDeriv_three_slalomHelperPoly_one (z : ℝ) :
    iteratedDeriv 3 (slalomHelperPoly z) 1 = z := by
  rw [iteratedDeriv_three_slalomHelperPoly_eq, slalomHelperPolyD3]; ring

/-- Complete Hermite boundary specification of `slalomHelperPoly z` at `0` and `1`:
`q(0) = 0`, `q(1) = 1`, `q'(0) = q'(1) = 0`, `q''(0) = q''(1) = 0`, and
`q'''(0) = q'''(1) = z`. -/
theorem slalomHelperPoly_hermite (z : ℝ) :
    slalomHelperPoly z 0 = 0 ∧ slalomHelperPoly z 1 = 1 ∧
      iteratedDeriv 1 (slalomHelperPoly z) 0 = 0 ∧
      iteratedDeriv 1 (slalomHelperPoly z) 1 = 0 ∧
      iteratedDeriv 2 (slalomHelperPoly z) 0 = 0 ∧
      iteratedDeriv 2 (slalomHelperPoly z) 1 = 0 ∧
      iteratedDeriv 3 (slalomHelperPoly z) 0 = z ∧
      iteratedDeriv 3 (slalomHelperPoly z) 1 = z := by
  simp

/-- Quintic polynomial `h_1(x) = 6 x ^ 5 - 15 x ^ 4 + 10 x ^ 3` solving the Hermite conditions
for `z = 60`. -/
def slalomH1 (x : ℝ) : ℝ :=
  6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3

lemma slalomH1_def (x : ℝ) :
    slalomH1 x = 6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3 := by
  rw [slalomH1]

/-- `slalomH1` coincides with `slalomHelperPoly 60`. -/
theorem slalomH1_eq_slalomHelperPoly (x : ℝ) :
    slalomH1 x = slalomHelperPoly 60 x := by
  rw [slalomH1_def, slalomHelperPoly_def]
  ring

private lemma slalomH1_eq_fun : slalomH1 = slalomHelperPoly 60 :=
  funext slalomH1_eq_slalomHelperPoly

/-- Periodic-staircase fast-decrease helper
`h_2(x) = h_1(x + 1 / 2 - ⌊x + 1 / 2⌋) + ⌊x + 1 / 2⌋ - 1 / 2`. -/
noncomputable def slalomH2 (x : ℝ) : ℝ :=
  slalomH1 (x + 1 / 2 - ⌊x + 1 / 2⌋) + ⌊x + 1 / 2⌋ - 1 / 2

lemma slalomH2_def (x : ℝ) :
    slalomH2 x = slalomH1 (x + 1 / 2 - ⌊x + 1 / 2⌋) + ⌊x + 1 / 2⌋ - 1 / 2 := by
  rw [slalomH2]

/-- Shifting `x` by an integer `k` shifts `slalomH2 x` by `k`. -/
theorem slalomH2_add_intCast (x : ℝ) (k : ℤ) :
    slalomH2 (x + k) = slalomH2 x + k := by
  rw [slalomH2_def, slalomH2_def, show x + (k : ℝ) + 1 / 2 = (x + 1 / 2) + k by ring,
    Int.floor_add_intCast]
  push_cast
  ring_nf

/-- Subtracting an integer `k` from `x` subtracts `k` from `slalomH2 x`. -/
theorem slalomH2_sub_intCast (x : ℝ) (k : ℤ) :
    slalomH2 (x - k) = slalomH2 x - k := by
  simpa [sub_eq_add_neg] using slalomH2_add_intCast x (-k)

private lemma slalomH2_eq_on_Icc (n : ℤ) :
    EqOn slalomH2 (fun x ↦ slalomH1 (x + 1 / 2 - n) + n - 1 / 2)
      (Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hfl : ⌊(n : ℝ) + 1 / 2 + 1 / 2⌋ = n + 1 := by
      rw [show (n : ℝ) + 1 / 2 + 1 / 2 = ((n + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    rw [slalomH2_def, hfl]
    push_cast
    rw [show (n : ℝ) + 1 / 2 + 1 / 2 - (n + 1) = 0 by ring,
      show (n : ℝ) + 1 / 2 + 1 / 2 - n = 1 by ring,
      slalomH1_eq_slalomHelperPoly, slalomH1_eq_slalomHelperPoly,
      slalomHelperPoly_zero, slalomHelperPoly_one]
    ring
  · have hfl : ⌊x + 1 / 2⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith⟩
    rw [slalomH2_def, hfl]

private noncomputable def slalomH2D1 (x : ℝ) : ℝ :=
  slalomHelperPolyD1 60 (x + 1 / 2 - ⌊x + 1 / 2⌋)

private noncomputable def slalomH2D2 (x : ℝ) : ℝ :=
  slalomHelperPolyD2 60 (x + 1 / 2 - ⌊x + 1 / 2⌋)

private noncomputable def slalomH2D3 (x : ℝ) : ℝ :=
  slalomHelperPolyD3 60 (x + 1 / 2 - ⌊x + 1 / 2⌋)

private lemma slalomH2D_eq_on_Icc (n : ℤ) :
    EqOn slalomH2D1 (fun x ↦ slalomHelperPolyD1 60 (x + 1 / 2 - n))
        (Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) ∧
      EqOn slalomH2D2 (fun x ↦ slalomHelperPolyD2 60 (x + 1 / 2 - n))
        (Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) ∧
      EqOn slalomH2D3 (fun x ↦ slalomHelperPolyD3 60 (x + 1 / 2 - n))
        (Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · have hfl : ⌊(n : ℝ) + 1 / 2 + 1 / 2⌋ = n + 1 := by
        rw [show (n : ℝ) + 1 / 2 + 1 / 2 = ((n + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
      rw [slalomH2D1, hfl]
      push_cast
      rw [show (n : ℝ) + 1 / 2 + 1 / 2 - (n + 1) = 0 by ring,
        show (n : ℝ) + 1 / 2 + 1 / 2 - n = 1 by ring]
      simp only [slalomHelperPolyD1]; ring
    · have hfl : ⌊x + 1 / 2⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith⟩
      rw [slalomH2D1, hfl]
  · intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · have hfl : ⌊(n : ℝ) + 1 / 2 + 1 / 2⌋ = n + 1 := by
        rw [show (n : ℝ) + 1 / 2 + 1 / 2 = ((n + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
      rw [slalomH2D2, hfl]
      push_cast
      rw [show (n : ℝ) + 1 / 2 + 1 / 2 - (n + 1) = 0 by ring,
        show (n : ℝ) + 1 / 2 + 1 / 2 - n = 1 by ring]
      simp only [slalomHelperPolyD2]; ring
    · have hfl : ⌊x + 1 / 2⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith⟩
      rw [slalomH2D2, hfl]
  · intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · have hfl : ⌊(n : ℝ) + 1 / 2 + 1 / 2⌋ = n + 1 := by
        rw [show (n : ℝ) + 1 / 2 + 1 / 2 = ((n + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
      rw [slalomH2D3, hfl]
      push_cast
      rw [show (n : ℝ) + 1 / 2 + 1 / 2 - (n + 1) = 0 by ring,
        show (n : ℝ) + 1 / 2 + 1 / 2 - n = 1 by ring]
      simp only [slalomHelperPolyD3]; ring
    · have hfl : ⌊x + 1 / 2⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith⟩
      rw [slalomH2D3, hfl]

private lemma slalomH2_deriv_package :
    ContDiff ℝ 3 slalomH2 ∧ deriv slalomH2 = slalomH2D1 ∧
      iteratedDeriv 2 slalomH2 = slalomH2D2 ∧ iteratedDeriv 3 slalomH2 = slalomH2D3 := by
  have hshift : ∀ (n : ℤ) (x : ℝ), HasDerivAt (fun t : ℝ ↦ t + 1 / 2 - n) 1 x := by
    intro n x
    simpa using ((hasDerivAt_id x).add_const (1 / 2 : ℝ)).sub_const (n : ℝ)
  have hp0 : ∀ (n : ℤ) (x : ℝ),
      HasDerivAt (fun t : ℝ ↦ slalomH1 (t + 1 / 2 - n) + n - 1 / 2)
        (slalomHelperPolyD1 60 (x + 1 / 2 - n)) x := by
    intro n x
    have hc := (hasDerivAt_slalomHelperPoly 60 (x + 1 / 2 - n)).comp x (hshift n x)
    convert (hc.add_const (n : ℝ)).sub_const (1 / 2 : ℝ) using 1
    · ext t; simp [slalomH1_eq_fun]
    · ring
  have hp1 : ∀ (n : ℤ) (x : ℝ),
      HasDerivAt (fun t : ℝ ↦ slalomHelperPolyD1 60 (t + 1 / 2 - n))
        (slalomHelperPolyD2 60 (x + 1 / 2 - n)) x := by
    intro n x
    simpa [Function.comp_def] using
      (hasDerivAt_slalomHelperPolyD1 60 (x + 1 / 2 - n)).comp x (hshift n x)
  have hp2 : ∀ (n : ℤ) (x : ℝ),
      HasDerivAt (fun t : ℝ ↦ slalomHelperPolyD2 60 (t + 1 / 2 - n))
        (slalomHelperPolyD3 60 (x + 1 / 2 - n)) x := by
    intro n x
    simpa [Function.comp_def] using
      (hasDerivAt_slalomHelperPolyD2 60 (x + 1 / 2 - n)).comp x (hshift n x)
  apply contDiff_three_of_hasDerivAt
  · intro x
    let n : ℤ := ⌊x + 1 / 2⌋
    by_cases hx : x + 1 / 2 = n
    · let m : ℤ := n - 1
      have hxm : x = (m : ℝ) + 1 / 2 := by push_cast [m]; linarith
      rw [hxm]
      have hdL := (slalomH2D_eq_on_Icc m).1 ⟨by linarith, le_rfl⟩
      have hdR := (slalomH2D_eq_on_Icc (m + 1)).1 (x := (m : ℝ) + 1 / 2)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      apply hasDerivAt_of_Iic_Ici
      · rw [hdL]
        exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := (m : ℝ) - 1 / 2) (by linarith)
          (slalomH2_eq_on_Icc m) (hp0 m _)
      · rw [hdR]
        exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := ((m + 1 : ℤ) : ℝ) + 1 / 2)
          (by push_cast; linarith)
          (fun t ht ↦ slalomH2_eq_on_Icc (m + 1)
            ⟨by push_cast; linarith [ht.1], ht.2⟩) (hp0 (m + 1) _)
    · have hlt1 : (n : ℝ) - 1 / 2 < x := by
        linarith [lt_of_le_of_ne (Int.floor_le (x + 1 / 2)) (Ne.symm hx)]
      have hlt2 : x < (n : ℝ) + 1 / 2 := by linarith [Int.lt_floor_add_one (x + 1 / 2)]
      rw [(slalomH2D_eq_on_Icc n).1 ⟨hlt1.le, hlt2.le⟩]
      exact (hp0 n x).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hlt1 hlt2)
          fun t ht ↦ slalomH2_eq_on_Icc n ⟨ht.1.le, ht.2.le⟩)
  · intro x
    let n : ℤ := ⌊x + 1 / 2⌋
    by_cases hx : x + 1 / 2 = n
    · let m : ℤ := n - 1
      have hxm : x = (m : ℝ) + 1 / 2 := by push_cast [m]; linarith
      rw [hxm]
      have hdL := (slalomH2D_eq_on_Icc m).2.1 ⟨by linarith, le_rfl⟩
      have hdR := (slalomH2D_eq_on_Icc (m + 1)).2.1 (x := (m : ℝ) + 1 / 2)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      apply hasDerivAt_of_Iic_Ici
      · rw [hdL]
        exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := (m : ℝ) - 1 / 2) (by linarith)
          (slalomH2D_eq_on_Icc m).1 (hp1 m _)
      · rw [hdR]
        exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := ((m + 1 : ℤ) : ℝ) + 1 / 2)
          (by push_cast; linarith)
          (fun t ht ↦ (slalomH2D_eq_on_Icc (m + 1)).1
            ⟨by push_cast; linarith [ht.1], ht.2⟩) (hp1 (m + 1) _)
    · have hlt1 : (n : ℝ) - 1 / 2 < x := by
        linarith [lt_of_le_of_ne (Int.floor_le (x + 1 / 2)) (Ne.symm hx)]
      have hlt2 : x < (n : ℝ) + 1 / 2 := by linarith [Int.lt_floor_add_one (x + 1 / 2)]
      rw [(slalomH2D_eq_on_Icc n).2.1 ⟨hlt1.le, hlt2.le⟩]
      exact (hp1 n x).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hlt1 hlt2)
          fun t ht ↦ (slalomH2D_eq_on_Icc n).1 ⟨ht.1.le, ht.2.le⟩)
  · intro x
    let n : ℤ := ⌊x + 1 / 2⌋
    by_cases hx : x + 1 / 2 = n
    · let m : ℤ := n - 1
      have hxm : x = (m : ℝ) + 1 / 2 := by push_cast [m]; linarith
      rw [hxm]
      have hdL := (slalomH2D_eq_on_Icc m).2.2 ⟨by linarith, le_rfl⟩
      have hdR := (slalomH2D_eq_on_Icc (m + 1)).2.2 (x := (m : ℝ) + 1 / 2)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      apply hasDerivAt_of_Iic_Ici
      · rw [hdL]
        exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := (m : ℝ) - 1 / 2) (by linarith)
          (slalomH2D_eq_on_Icc m).2.1 (hp2 m _)
      · rw [hdR]
        exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := ((m + 1 : ℤ) : ℝ) + 1 / 2)
          (by push_cast; linarith)
          (fun t ht ↦ (slalomH2D_eq_on_Icc (m + 1)).2.1
            ⟨by push_cast; linarith [ht.1], ht.2⟩) (hp2 (m + 1) _)
    · have hlt1 : (n : ℝ) - 1 / 2 < x := by
        linarith [lt_of_le_of_ne (Int.floor_le (x + 1 / 2)) (Ne.symm hx)]
      have hlt2 : x < (n : ℝ) + 1 / 2 := by linarith [Int.lt_floor_add_one (x + 1 / 2)]
      rw [(slalomH2D_eq_on_Icc n).2.2 ⟨hlt1.le, hlt2.le⟩]
      exact (hp2 n x).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hlt1 hlt2)
          fun t ht ↦ (slalomH2D_eq_on_Icc n).2.1 ⟨ht.1.le, ht.2.le⟩)
  · rw [continuous_iff_continuousAt]
    intro x
    have hc_poly : ∀ k : ℤ, Continuous (fun t : ℝ ↦ slalomHelperPolyD3 60 (t + 1 / 2 - k)) := by
      intro k
      unfold slalomHelperPolyD3
      fun_prop
    let n : ℤ := ⌊x + 1 / 2⌋
    by_cases hx : x + 1 / 2 = n
    · let m : ℤ := n - 1
      have hxm : x = (m : ℝ) + 1 / 2 := by push_cast [m]; linarith
      rw [hxm]
      apply continuousAt_of_Iic_Ici
      · exact (hc_poly m).continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Icc_mem_nhdsWithin_Iic (b := (m : ℝ) - 1 / 2) (by linarith))
            (slalomH2D_eq_on_Icc m).2.2)
          ((slalomH2D_eq_on_Icc m).2.2 ⟨by linarith, le_rfl⟩)
      · exact (hc_poly (m + 1)).continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem
            (Icc_mem_nhdsWithin_Ici (c := ((m + 1 : ℤ) : ℝ) + 1 / 2) (by push_cast; linarith))
            fun t ht ↦ (slalomH2D_eq_on_Icc (m + 1)).2.2
              ⟨by push_cast; linarith [ht.1], ht.2⟩)
          ((slalomH2D_eq_on_Icc (m + 1)).2.2
            ⟨by push_cast; linarith, by push_cast; linarith⟩)
    · have hlt1 : (n : ℝ) - 1 / 2 < x := by
        linarith [lt_of_le_of_ne (Int.floor_le (x + 1 / 2)) (Ne.symm hx)]
      have hlt2 : x < (n : ℝ) + 1 / 2 := by linarith [Int.lt_floor_add_one (x + 1 / 2)]
      exact (hc_poly n).continuousAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hlt1 hlt2)
          fun t ht ↦ (slalomH2D_eq_on_Icc n).2.2 ⟨ht.1.le, ht.2.le⟩)

/-- The piecewise periodic function `slalomH2` is three times continuously differentiable on `ℝ`. -/
theorem slalomH2_contDiff_three : ContDiff ℝ 3 slalomH2 :=
  slalomH2_deriv_package.1

/-- At every half-integer `x = n + 1 / 2`, `slalomH2` has a degenerate saddle point with
`h_2'(x) = 0`, `h_2''(x) = 0`, and nonzero third derivative `h_2'''(x) = 60`. -/
theorem slalomH2_saddle_at_half_int (n : ℤ) :
    deriv slalomH2 ((n : ℝ) + 1 / 2) = 0 ∧
      iteratedDeriv 2 slalomH2 ((n : ℝ) + 1 / 2) = 0 ∧
      iteratedDeriv 3 slalomH2 ((n : ℝ) + 1 / 2) = 60 := by
  have hfl : ⌊(n : ℝ) + 1 / 2 + 1 / 2⌋ = n + 1 := by
    rw [show (n : ℝ) + 1 / 2 + 1 / 2 = ((n + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
  rcases slalomH2_deriv_package with ⟨_, hd1, hd2, hd3⟩
  rw [hd1, hd2, hd3]
  simp only [slalomH2D1, slalomH2D2, slalomH2D3, hfl]
  push_cast
  rw [show (n : ℝ) + 1 / 2 + 1 / 2 - (n + 1) = 0 by ring]
  simp only [slalomHelperPolyD1, slalomHelperPolyD2, slalomHelperPolyD3]
  refine ⟨by ring, by ring, by ring⟩

/-- Septic polynomial `h_3(x) = -20 x ^ 7 + 70 x ^ 6 - 84 x ^ 5 + 35 x ^ 4` solving the Hermite
conditions for `z = 0`. -/
def slalomH3 (x : ℝ) : ℝ :=
  -20 * x ^ 7 + 70 * x ^ 6 - 84 * x ^ 5 + 35 * x ^ 4

lemma slalomH3_def (x : ℝ) :
    slalomH3 x = -20 * x ^ 7 + 70 * x ^ 6 - 84 * x ^ 5 + 35 * x ^ 4 := by
  rw [slalomH3]

/-- `slalomH3` coincides with `slalomHelperPoly 0`. -/
theorem slalomH3_eq_slalomHelperPoly (x : ℝ) :
    slalomH3 x = slalomHelperPoly 0 x := by
  rw [slalomH3_def, slalomHelperPoly_def]
  ring

/-- Smooth $C^3$ step transition on $\mathbb{R}$ vanishing for $u \le 0$, equal to
`slalomH3 u` on $[0, 1]$, and equal to $1$ for $u \ge 1$. -/
noncomputable def slalomStep01 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then slalomH3 u else 1

/-- Definitional unfolding of `slalomStep01`. -/
lemma slalomStep01_def (u : ℝ) :
    slalomStep01 u = if u ≤ 0 then 0 else if u ≤ 1 then slalomH3 u else 1 := by
  rw [slalomStep01]

private noncomputable def slalomStep01D1 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then slalomHelperPolyD1 0 u else 0

private noncomputable def slalomStep01D2 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then slalomHelperPolyD2 0 u else 0

private noncomputable def slalomStep01D3 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then slalomHelperPolyD3 0 u else 0

/-- `slalomStep01` is three times continuously differentiable on $\mathbb{R}$. -/
theorem slalomStep01_contDiff_three : ContDiff ℝ 3 slalomStep01 := by
  have h01_eq : EqOn slalomStep01 (slalomHelperPoly 0) (Icc 0 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simp [slalomStep01]
    · simp [slalomStep01, not_le.mpr hpos, hu.2, slalomH3_eq_slalomHelperPoly]
  have hd1_eq : EqOn slalomStep01D1 (slalomHelperPolyD1 0) (Icc 0 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simp [slalomStep01D1, slalomHelperPolyD1]
    · simp [slalomStep01D1, not_le.mpr hpos, hu.2]
  have hd2_eq : EqOn slalomStep01D2 (slalomHelperPolyD2 0) (Icc 0 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simp [slalomStep01D2, slalomHelperPolyD2]
    · simp [slalomStep01D2, not_le.mpr hpos, hu.2]
  have hd3_eq : EqOn slalomStep01D3 (slalomHelperPolyD3 0) (Icc 0 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simp [slalomStep01D3, slalomHelperPolyD3]
    · simp [slalomStep01D3, not_le.mpr hpos, hu.2]
  refine (contDiff_three_of_hasDerivAt (f₁ := slalomStep01D1)
    (f₂ := slalomStep01D2) (f₃ := slalomStep01D3) ?_ ?_ ?_ ?_).1
  · intro u
    rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
    · simp only [slalomStep01D1, hlt0.le, ↓reduceIte]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0)
          fun t ht ↦ by simp [slalomStep01, le_of_lt ht])
    · simp only [slalomStep01D1, le_refl, ↓reduceIte]
      apply hasDerivAt_of_Iic_Ici
      · exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := -1) (g := fun _ ↦ 0) (by norm_num)
          (fun t ht ↦ by simp [slalomStep01, ht.2]) (hasDerivAt_const 0 0)
      · exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := 1) (by norm_num) h01_eq
          (by simpa [slalomHelperPolyD1] using hasDerivAt_slalomHelperPoly 0 0)
    · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
      · simp only [slalomStep01D1, not_le.mpr hgt0, hlt1.le, ↓reduceIte]
        exact (hasDerivAt_slalomHelperPoly 0 u).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt0 hlt1)
            fun t ht ↦ h01_eq ⟨ht.1.le, ht.2.le⟩)
      · have hd1_1 : slalomStep01D1 1 = 0 := by norm_num [slalomStep01D1, slalomHelperPolyD1]
        rw [hd1_1]
        apply hasDerivAt_of_Iic_Ici
        · exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := 0) (by norm_num) h01_eq
            (by
              convert hasDerivAt_slalomHelperPoly 0 1 using 1
              norm_num [slalomHelperPolyD1])
        · exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := 2) (g := fun _ ↦ 1) (by norm_num)
            (fun t ht ↦ by
              rcases eq_or_lt_of_le ht.1 with rfl | hgt
              · norm_num [slalomStep01, slalomH3_def]
              · simp [slalomStep01, not_le.mpr (by linarith : (0 : ℝ) < t), not_le.mpr hgt])
            (hasDerivAt_const 1 1)
      · simp only [slalomStep01D1, not_le.mpr hgt0, not_le.mpr hgt1, ↓reduceIte]
        exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt1) fun t (ht : 1 < t) ↦ by
            simp [slalomStep01, not_le.mpr (by linarith : (0 : ℝ) < t), not_le.mpr ht])
  · intro u
    rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
    · simp only [slalomStep01D2, hlt0.le, ↓reduceIte]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0)
          fun t ht ↦ by simp [slalomStep01D1, le_of_lt ht])
    · simp only [slalomStep01D2, le_refl, ↓reduceIte]
      apply hasDerivAt_of_Iic_Ici
      · exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := -1) (g := fun _ ↦ 0) (by norm_num)
          (fun t ht ↦ by simp [slalomStep01D1, ht.2]) (hasDerivAt_const 0 0)
      · exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := 1) (by norm_num) hd1_eq
          (by simpa [slalomHelperPolyD2] using hasDerivAt_slalomHelperPolyD1 0 0)
    · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
      · simp only [slalomStep01D2, not_le.mpr hgt0, hlt1.le, ↓reduceIte]
        exact (hasDerivAt_slalomHelperPolyD1 0 u).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt0 hlt1)
            fun t ht ↦ hd1_eq ⟨ht.1.le, ht.2.le⟩)
      · have hd2_1 : slalomStep01D2 1 = 0 := by norm_num [slalomStep01D2, slalomHelperPolyD2]
        rw [hd2_1]
        apply hasDerivAt_of_Iic_Ici
        · exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := 0) (by norm_num) hd1_eq
            (by
              convert hasDerivAt_slalomHelperPolyD1 0 1 using 1
              norm_num [slalomHelperPolyD2])
        · exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := 2) (g := fun _ ↦ 0) (by norm_num)
            (fun t ht ↦ by
              rcases eq_or_lt_of_le ht.1 with rfl | hgt
              · norm_num [slalomStep01D1, slalomHelperPolyD1]
              · simp [slalomStep01D1, not_le.mpr (by linarith : (0 : ℝ) < t), not_le.mpr hgt])
            (hasDerivAt_const 1 0)
      · simp only [slalomStep01D2, not_le.mpr hgt0, not_le.mpr hgt1, ↓reduceIte]
        exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt1) fun t (ht : 1 < t) ↦ by
            simp [slalomStep01D1, not_le.mpr (by linarith : (0 : ℝ) < t), not_le.mpr ht])
  · intro u
    rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
    · simp only [slalomStep01D3, hlt0.le, ↓reduceIte]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0)
          fun t ht ↦ by simp [slalomStep01D2, le_of_lt ht])
    · simp only [slalomStep01D3, le_refl, ↓reduceIte]
      apply hasDerivAt_of_Iic_Ici
      · exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := -1) (g := fun _ ↦ 0) (by norm_num)
          (fun t ht ↦ by simp [slalomStep01D2, ht.2]) (hasDerivAt_const 0 0)
      · exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := 1) (by norm_num) hd2_eq
          (by simpa [slalomHelperPolyD3] using hasDerivAt_slalomHelperPolyD2 0 0)
    · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
      · simp only [slalomStep01D3, not_le.mpr hgt0, hlt1.le, ↓reduceIte]
        exact (hasDerivAt_slalomHelperPolyD2 0 u).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt0 hlt1)
            fun t ht ↦ hd2_eq ⟨ht.1.le, ht.2.le⟩)
      · have hd3_1 : slalomStep01D3 1 = 0 := by norm_num [slalomStep01D3, slalomHelperPolyD3]
        rw [hd3_1]
        apply hasDerivAt_of_Iic_Ici
        · exact hasDerivWithinAt_Iic_of_eqOn_Icc (b := 0) (by norm_num) hd2_eq
            (by
              convert hasDerivAt_slalomHelperPolyD2 0 1 using 1
              norm_num [slalomHelperPolyD3])
        · exact hasDerivWithinAt_Ici_of_eqOn_Icc (c := 2) (g := fun _ ↦ 0) (by norm_num)
            (fun t ht ↦ by
              rcases eq_or_lt_of_le ht.1 with rfl | hgt
              · norm_num [slalomStep01D2, slalomHelperPolyD2]
              · simp [slalomStep01D2, not_le.mpr (by linarith : (0 : ℝ) < t), not_le.mpr hgt])
            (hasDerivAt_const 1 0)
      · simp only [slalomStep01D3, not_le.mpr hgt0, not_le.mpr hgt1, ↓reduceIte]
        exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt1) fun t (ht : 1 < t) ↦ by
            simp [slalomStep01D2, not_le.mpr (by linarith : (0 : ℝ) < t), not_le.mpr ht])
  · have hc_poly : Continuous (slalomHelperPolyD3 0) := by
      unfold slalomHelperPolyD3
      fun_prop
    have hc0 : Continuous (fun _ : ℝ ↦ (0 : ℝ)) := continuous_const
    rw [continuous_iff_continuousAt]
    intro u
    rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
    · exact hc0.continuousAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0)
          fun t ht ↦ by simp [slalomStep01D3, le_of_lt ht])
    · apply continuousAt_of_Iic_Ici
      · exact hc0.continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Icc_mem_nhdsWithin_Iic (b := -1) (by norm_num))
            fun t ht ↦ by simp [slalomStep01D3, ht.2])
          (by simp [slalomStep01D3])
      · exact hc_poly.continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Icc_mem_nhdsWithin_Ici (c := 1) (by norm_num)) hd3_eq)
          (hd3_eq ⟨le_rfl, by norm_num⟩)
    · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
      · exact hc_poly.continuousAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt0 hlt1)
            fun t ht ↦ hd3_eq ⟨ht.1.le, ht.2.le⟩)
      · apply continuousAt_of_Iic_Ici
        · exact hc_poly.continuousWithinAt.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (Icc_mem_nhdsWithin_Iic (b := 0) (by norm_num)) hd3_eq)
            (hd3_eq ⟨by norm_num, le_rfl⟩)
        · exact hc0.continuousWithinAt.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (Icc_mem_nhdsWithin_Ici (c := 2) (by norm_num))
              fun t ht ↦ by
                rcases eq_or_lt_of_le ht.1 with rfl | hgt
                · norm_num [slalomStep01D3, slalomHelperPolyD3]
                · simp [slalomStep01D3, not_le.mpr (by linarith : (0 : ℝ) < t), not_le.mpr hgt])
            (by norm_num [slalomStep01D3, slalomHelperPolyD3])
      · exact hc0.continuousAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt1) fun t (ht : 1 < t) ↦ by
            simp [slalomStep01D3, not_le.mpr (by linarith : (0 : ℝ) < t), not_le.mpr ht])


end SlalomAndHairpin

end Papers.arxiv_2501_00404
