module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basheer Joudeh, Boris Škorić, "Numerical
   evaluation of Gaussian mixture entropy", arXiv:2503.14047 (v2),
   https://arxiv.org/abs/2503.14047. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# General Weighted Least-Squares Polynomial Approximation (Polyfit)

This module formalizes Section 2.3.1, Lemma 2, and Appendix D of Basheer Joudeh and Boris Škorić,
*Numerical evaluation of Gaussian mixture entropy* (`arXiv:2503.14047v2`):
* **General weighted Polyfit (Section 2.3.1, Lemma 2, Appendix D)**: `polyfitBasis`,
  `polyfitApprox`, `polyfitError`, `polyfitGramMatrix`, `polyfitMomentVec`, and
  `polyfitHessianMatrix`, with bridges to `MeasureTheory.l2Approx` and
  `MeasureTheory.l2ApproxError`, quadratic error expansion, first and second partial derivatives,
  positive-definiteness, and global optimality/uniqueness of `d = M_I⁻¹ *ᵥ z_I` under general
  interval-integrability hypotheses on the weight `w` and target `f` (covering singular weights
  such as `w(s) = s ^ r` on `(0, b]` for `r > -3`).
-/

public section

namespace Papers.arxiv_2503_14047

open Filter MeasureTheory Set
open scoped Matrix Polynomial Topology

/-! ### 1. General Weighted Polyfit Definitions and Basic Bridges -/

/-- The 1-indexed monomial basis `s ↦ s ^ ((i : ℕ) + 1)` (`i : Fin C`, Eq. (15)). -/
def polyfitBasis (C : ℕ) (i : Fin C) (s : ℝ) : ℝ := s ^ ((i : ℕ) + 1)

/-- Definitional expansion of `polyfitBasis`. -/
theorem polyfitBasis_def (C : ℕ) (i : Fin C) (s : ℝ) :
    polyfitBasis C i s = s ^ ((i : ℕ) + 1) := by rfl

@[simp, grind =] theorem polyfitBasis_apply (C : ℕ) (i : Fin C) (s : ℝ) :
    polyfitBasis C i s = s ^ ((i : ℕ) + 1) := by rfl

/-- Continuity of `polyfitBasis C i` on any set `s : Set ℝ`. -/
theorem continuousOn_polyfitBasis (C : ℕ) (i : Fin C) (s : Set ℝ) :
    ContinuousOn (polyfitBasis C i) s := continuousOn_pow ((i : ℕ) + 1)

/-- The degree-`C` polynomial estimator without constant term `\hat{f}(s) = ∑_{i=1}^C d_i s^i`
(Eq. (15)). -/
def polyfitApprox {C : ℕ} (d : Fin C → ℝ) (s : ℝ) : ℝ := ∑ i : Fin C, d i * s ^ ((i : ℕ) + 1)

/-- Definitional expansion of `polyfitApprox`. -/
theorem polyfitApprox_def {C : ℕ} (d : Fin C → ℝ) (s : ℝ) :
    polyfitApprox d s = ∑ i : Fin C, d i * s ^ ((i : ℕ) + 1) := by rfl

/-- Bridge identifying `polyfitApprox` with `MeasureTheory.l2Approx (polyfitBasis C)`. -/
theorem polyfitApprox_eq_l2Approx {C : ℕ} (d : Fin C → ℝ) (s : ℝ) :
    polyfitApprox d s = MeasureTheory.l2Approx (polyfitBasis C) d s := by
  rw [polyfitApprox_def, MeasureTheory.l2Approx_def]; rfl

@[simp, grind =] theorem polyfitApprox_zero {C : ℕ} (s : ℝ) :
    polyfitApprox (0 : Fin C → ℝ) s = 0 := by simp [polyfitApprox]

@[simp, grind =] theorem polyfitApprox_add {C : ℕ} (d₁ d₂ : Fin C → ℝ) (s : ℝ) :
    polyfitApprox (d₁ + d₂) s = polyfitApprox d₁ s + polyfitApprox d₂ s := by
  simp [polyfitApprox_eq_l2Approx]

@[simp, grind =] theorem polyfitApprox_sub {C : ℕ} (d₁ d₂ : Fin C → ℝ) (s : ℝ) :
    polyfitApprox (d₁ - d₂) s = polyfitApprox d₁ s - polyfitApprox d₂ s := by
  simp [polyfitApprox_eq_l2Approx]

@[simp, grind =] theorem polyfitApprox_smul {C : ℕ} (c : ℝ) (d : Fin C → ℝ) (s : ℝ) :
    polyfitApprox (c • d) s = c * polyfitApprox d s := by simp [polyfitApprox_eq_l2Approx]

/-- Continuity of `polyfitApprox d` on any set `s : Set ℝ`. -/
theorem continuousOn_polyfitApprox {C : ℕ} (d : Fin C → ℝ) (s : Set ℝ) :
    ContinuousOn (polyfitApprox d) s :=
  (MeasureTheory.continuousOn_l2Approx (fun i ↦ continuousOn_polyfitBasis C i s) d).congr
    fun x _ ↦ polyfitApprox_eq_l2Approx d x

/-- The weighted mean-squared Polyfit error functional (Eq. (16)). -/
noncomputable def polyfitError {C : ℕ} (a b : ℝ) (w f : ℝ → ℝ) (d : Fin C → ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ s in a..b, w s * (f s - polyfitApprox d s) ^ 2

/-- Definitional expansion of `polyfitError`. -/
theorem polyfitError_def {C : ℕ} (a b : ℝ) (w f : ℝ → ℝ) (d : Fin C → ℝ) :
    polyfitError a b w f d =
      (b - a)⁻¹ * ∫ s in a..b, w s * (f s - polyfitApprox d s) ^ 2 := by rfl

/-- When `w(s) = 1`, `polyfitError` reduces to `(b - a)⁻¹ * MeasureTheory.l2ApproxError`. -/
@[simp, grind =] theorem polyfitError_one_weight {C : ℕ} (a b : ℝ) (f : ℝ → ℝ) (d : Fin C → ℝ) :
    polyfitError a b (fun _ ↦ 1) f d =
      (b - a)⁻¹ * MeasureTheory.l2ApproxError a b f (polyfitBasis C) d := by
  simp [polyfitError, MeasureTheory.l2ApproxError_def, polyfitApprox_eq_l2Approx]

/-- Nonnegativity of `polyfitError` on `a ≤ b` for a weight function `w` nonnegative on `(a, b)`. -/
theorem polyfitError_nonneg {C : ℕ} {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : ∀ s ∈ Set.Ioo a b, 0 ≤ w s) (f : ℝ → ℝ) (d : Fin C → ℝ) :
    0 ≤ polyfitError a b w f d := by
  rw [polyfitError_def, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab))
    (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (hw s hs) (sq_nonneg _))

/-- The weighted Polyfit Gram matrix `(M_I)_{ij} = ∫ s in a..b, w s * s ^ ((i + 1) + (j + 1))`
(Lemma 2, Eq. (17)). -/
noncomputable def polyfitGramMatrix (a b : ℝ) (w : ℝ → ℝ) (C : ℕ) : Matrix (Fin C) (Fin C) ℝ :=
  Matrix.of fun i j ↦ ∫ s in a..b, w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))

/-- Definitional expansion of `polyfitGramMatrix`. -/
theorem polyfitGramMatrix_def (a b : ℝ) (w : ℝ → ℝ) (C : ℕ) :
    polyfitGramMatrix a b w C =
      Matrix.of fun i j : Fin C ↦ ∫ s in a..b, w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1)) := by rfl

@[simp, grind =] theorem polyfitGramMatrix_apply (a b : ℝ) (w : ℝ → ℝ) (C : ℕ) (i j : Fin C) :
    polyfitGramMatrix a b w C i j = ∫ s in a..b, w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1)) := by rfl

@[simp, grind =] theorem polyfitGramMatrix_transpose (a b : ℝ) (w : ℝ → ℝ) (C : ℕ) :
    (polyfitGramMatrix a b w C)ᵀ = polyfitGramMatrix a b w C := by
  ext i j; simp [polyfitGramMatrix_apply, add_comm]

/-- `polyfitGramMatrix a b w C` is symmetric (Hermitian over `ℝ`). -/
theorem polyfitGramMatrix_isHermitian (a b : ℝ) (w : ℝ → ℝ) (C : ℕ) :
    (polyfitGramMatrix a b w C).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact polyfitGramMatrix_transpose a b w C

/-- For `w = 1`, `polyfitGramMatrix` coincides with `MeasureTheory.gramMatrix` on `polyfitBasis`. -/
@[simp, grind =] theorem polyfitGramMatrix_one_weight (a b : ℝ) (C : ℕ) :
    polyfitGramMatrix a b (fun _ ↦ 1) C = MeasureTheory.gramMatrix a b (polyfitBasis C) := by
  ext i j; simp [polyfitGramMatrix_apply, MeasureTheory.gramMatrix_apply, polyfitBasis_apply,
    pow_add]

/-- The weighted Polyfit moment vector `(z_I)_i = ∫ s in a..b, w s * f s * s ^ (i + 1)`
(Lemma 2, Eq. (19)). -/
noncomputable def polyfitMomentVec (a b : ℝ) (w f : ℝ → ℝ) (C : ℕ) (i : Fin C) : ℝ :=
  ∫ s in a..b, w s * f s * s ^ ((i : ℕ) + 1)

/-- Definitional expansion of `polyfitMomentVec`. -/
theorem polyfitMomentVec_def (a b : ℝ) (w f : ℝ → ℝ) (C : ℕ) :
    polyfitMomentVec a b w f C =
      fun i : Fin C ↦ ∫ s in a..b, w s * f s * s ^ ((i : ℕ) + 1) := by rfl

@[simp, grind =] theorem polyfitMomentVec_apply (a b : ℝ) (w f : ℝ → ℝ) (C : ℕ) (i : Fin C) :
    polyfitMomentVec a b w f C i = ∫ s in a..b, w s * f s * s ^ ((i : ℕ) + 1) := by rfl

/-- For `w = 1`, `polyfitMomentVec` coincides with `MeasureTheory.momentVec` on `polyfitBasis`. -/
@[simp, grind =] theorem polyfitMomentVec_one_weight (a b : ℝ) (f : ℝ → ℝ) (C : ℕ) :
    polyfitMomentVec a b (fun _ ↦ 1) f C = MeasureTheory.momentVec a b f (polyfitBasis C) := by
  ext i; simp [polyfitMomentVec_apply, MeasureTheory.momentVec_apply, polyfitBasis_apply]

/-- The Hessian matrix `H = (2 / (b - a)) • M_I` of `polyfitError` (Appendix D, Eq. (48)). -/
noncomputable def polyfitHessianMatrix (a b : ℝ) (w : ℝ → ℝ) (C : ℕ) : Matrix (Fin C) (Fin C) ℝ :=
  (2 / (b - a)) • polyfitGramMatrix a b w C

/-- Definitional expansion of `polyfitHessianMatrix`. -/
theorem polyfitHessianMatrix_def (a b : ℝ) (w : ℝ → ℝ) (C : ℕ) :
    polyfitHessianMatrix a b w C = (2 / (b - a)) • polyfitGramMatrix a b w C := by rfl

@[simp, grind =] theorem polyfitHessianMatrix_apply (a b : ℝ) (w : ℝ → ℝ) (C : ℕ) (i j : Fin C) :
    polyfitHessianMatrix a b w C i j =
      (2 / (b - a)) * ∫ s in a..b, w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1)) := by rfl

@[simp, grind =] theorem polyfitHessianMatrix_transpose (a b : ℝ) (w : ℝ → ℝ) (C : ℕ) :
    (polyfitHessianMatrix a b w C)ᵀ = polyfitHessianMatrix a b w C := by
  ext i j; simp [polyfitHessianMatrix_apply, add_comm]

/-- `polyfitHessianMatrix a b w C` is symmetric (Hermitian over `ℝ`). -/
theorem polyfitHessianMatrix_isHermitian (a b : ℝ) (w : ℝ → ℝ) (C : ℕ) :
    (polyfitHessianMatrix a b w C).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact polyfitHessianMatrix_transpose a b w C

/-! ### 2. Lemma 2 and Appendix D under Interval-Integrability Hypotheses -/

section Lemma2
variable {C : ℕ} {a b : ℝ} {w f : ℝ → ℝ}

/-- Convenience lemma: continuity of `w` on `[a, b]` implies Gram-entry interval integrability. -/
theorem hw_gram_of_continuousOn (hab : a ≤ b) (hw : ContinuousOn w (Set.Icc a b)) (i j : Fin C) :
    IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b :=
  (hw.mul (continuousOn_pow _)).intervalIntegrable_of_Icc hab

/-- Convenience lemma: continuity of `w` and `f` on `[a, b]` implies moment-entry interval
integrability. -/
theorem hwf_of_continuousOn (hab : a ≤ b) (hw : ContinuousOn w (Set.Icc a b))
    (hf : ContinuousOn f (Set.Icc a b)) (i : Fin C) :
    IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b :=
  ((hw.mul hf).mul (continuousOn_pow _)).intervalIntegrable_of_Icc hab

/-- Convenience lemma: continuity of `w` and `f` on `[a, b]` implies `w * f ^ 2` interval
integrability. -/
theorem hwf2_of_continuousOn (hab : a ≤ b) (hw : ContinuousOn w (Set.Icc a b))
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b :=
  (hw.mul (hf.pow 2)).intervalIntegrable_of_Icc hab

private theorem intervalIntegrable_mul_polyfitApprox_mul
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (δ d : Fin C → ℝ) :
    IntervalIntegrable (fun s ↦ w s * (polyfitApprox δ s * polyfitApprox d s)) volume a b := by
  have heq : (fun s ↦ w s * (polyfitApprox δ s * polyfitApprox d s)) =
      fun s ↦ ∑ i : Fin C, ∑ j : Fin C,
        (δ i * d j) * (w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) := by
    ext s; rw [polyfitApprox_def, polyfitApprox_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  rw [heq]
  have hfn : (fun s ↦ ∑ i : Fin C, ∑ j : Fin C,
        (δ i * d j) * (w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1)))) =
      ∑ i : Fin C, ∑ j : Fin C,
        fun s ↦ (δ i * d j) * (w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) := by
    ext s; simp [Finset.sum_apply]
  rw [hfn]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun j _ ↦ (hw_gram i j).const_mul (δ i * d j)

private theorem intervalIntegrable_mul_polyfitApprox_sq
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (d : Fin C → ℝ) :
    IntervalIntegrable (fun s ↦ w s * (polyfitApprox d s) ^ 2) volume a b := by
  simpa only [sq] using intervalIntegrable_mul_polyfitApprox_mul hw_gram d d

private theorem intervalIntegrable_mul_f_mul_polyfitApprox
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (δ : Fin C → ℝ) :
    IntervalIntegrable (fun s ↦ w s * (f s * polyfitApprox δ s)) volume a b := by
  have heq : (fun s ↦ w s * (f s * polyfitApprox δ s)) =
      ∑ i : Fin C, fun s ↦ δ i * (w s * f s * s ^ ((i : ℕ) + 1)) := by
    ext s; simp only [polyfitApprox_def, Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦ (hwf i).const_mul (δ i)

private theorem intervalIntegrable_mul_sub_polyfitApprox_sq
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (hwf2 : IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b) (d : Fin C → ℝ) :
    IntervalIntegrable (fun s ↦ w s * (f s - polyfitApprox d s) ^ 2) volume a b := by
  have heq : (fun s ↦ w s * (f s - polyfitApprox d s) ^ 2) =
      fun s ↦ w s * (f s) ^ 2 - 2 * (w s * (f s * polyfitApprox d s)) +
        w s * (polyfitApprox d s) ^ 2 := by ext s; ring
  rw [heq]
  exact (hwf2.sub ((intervalIntegrable_mul_f_mul_polyfitApprox hwf d).const_mul 2)).add
    (intervalIntegrable_mul_polyfitApprox_sq hw_gram d)

/-- Bilinear form identity `δ ⬝ᵥ (polyfitGramMatrix a b w C *ᵥ d) =
∫ s in a..b, w s * (polyfitApprox δ s * polyfitApprox d s)`. -/
theorem dotProduct_polyfitGramMatrix_mulVec
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (δ d : Fin C → ℝ) :
    dotProduct δ (polyfitGramMatrix a b w C *ᵥ d) =
      ∫ s in a..b, w s * (polyfitApprox δ s * polyfitApprox d s) := by
  have hint (i j : Fin C) : IntervalIntegrable
      (fun s ↦ (δ i * d j) * (w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1)))) volume a b :=
    (hw_gram i j).const_mul (δ i * d j)
  have hsum (i : Fin C) : IntervalIntegrable
      (fun s ↦ ∑ j : Fin C, (δ i * d j) * (w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))))
      volume a b := by
    have hfn : (fun s ↦ ∑ j : Fin C,
          (δ i * d j) * (w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1)))) =
        ∑ j : Fin C, fun s ↦ (δ i * d j) * (w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) := by
      ext s; simp [Finset.sum_apply]
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j
  have heq : (fun s ↦ w s * (polyfitApprox δ s * polyfitApprox d s)) =
      fun s ↦ ∑ i : Fin C, ∑ j : Fin C,
        (δ i * d j) * (w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) := by
    ext s; rw [polyfitApprox_def, polyfitApprox_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  rw [heq, intervalIntegral.integral_finsetSum fun i _ ↦ hsum i]
  simp only [dotProduct, Matrix.mulVec, polyfitGramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint i j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul]; ring

/-- Quadratic form identity `d ⬝ᵥ (polyfitGramMatrix a b w C *ᵥ d) =
∫ s in a..b, w s * (polyfitApprox d s) ^ 2`. -/
theorem dotProduct_polyfitGramMatrix_mulVec_self
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (d : Fin C → ℝ) :
    dotProduct d (polyfitGramMatrix a b w C *ᵥ d) =
      ∫ s in a..b, w s * (polyfitApprox d s) ^ 2 := by
  simpa only [sq] using dotProduct_polyfitGramMatrix_mulVec hw_gram d d

/-- Linear pairing identity `δ ⬝ᵥ polyfitMomentVec a b w f C =
∫ s in a..b, w s * (f s * polyfitApprox δ s)`. -/
theorem dotProduct_polyfitMomentVec
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (δ : Fin C → ℝ) :
    dotProduct δ (polyfitMomentVec a b w f C) =
      ∫ s in a..b, w s * (f s * polyfitApprox δ s) := by
  have hint (i : Fin C) :
      IntervalIntegrable (fun s ↦ δ i * (w s * f s * s ^ ((i : ℕ) + 1))) volume a b :=
    (hwf i).const_mul (δ i)
  have heq : (fun s ↦ w s * (f s * polyfitApprox δ s)) =
      fun s ↦ ∑ i : Fin C, δ i * (w s * f s * s ^ ((i : ℕ) + 1)) := by
    ext s; simp only [polyfitApprox_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [polyfitMomentVec_apply, intervalIntegral.integral_const_mul]

/-- **Quadratic error expansion** for `polyfitError` under perturbation `d + δ`. -/
theorem polyfitError_add_sub
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (hwf2 : IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b) (d δ : Fin C → ℝ) :
    polyfitError a b w f (d + δ) - polyfitError a b w f d =
      (2 / (b - a)) * dotProduct δ (polyfitGramMatrix a b w C *ᵥ d - polyfitMomentVec a b w f C) +
        (b - a)⁻¹ * dotProduct δ (polyfitGramMatrix a b w C *ᵥ δ) := by
  have hfd := intervalIntegrable_mul_sub_polyfitApprox_sq hw_gram hwf hwf2 d
  have hfdδ := intervalIntegrable_mul_sub_polyfitApprox_sq hw_gram hwf hwf2 (d + δ)
  have hδd := intervalIntegrable_mul_polyfitApprox_mul hw_gram δ d
  have hfδ := intervalIntegrable_mul_f_mul_polyfitApprox hwf δ
  have hδ2 := intervalIntegrable_mul_polyfitApprox_sq hw_gram δ
  have hcross : IntervalIntegrable
      (fun s ↦ 2 * (w s * (polyfitApprox δ s * polyfitApprox d s) -
        w s * (f s * polyfitApprox δ s))) volume a b :=
    (hδd.sub hfδ).const_mul 2
  have hid : (fun s ↦ w s * (f s - polyfitApprox (d + δ) s) ^ 2 -
        w s * (f s - polyfitApprox d s) ^ 2) =
      fun s ↦ 2 * (w s * (polyfitApprox δ s * polyfitApprox d s) -
        w s * (f s * polyfitApprox δ s)) + w s * (polyfitApprox δ s) ^ 2 := by
    ext s; rw [polyfitApprox_add]; ring
  rw [polyfitError_def, polyfitError_def, ← mul_sub, ← intervalIntegral.integral_sub hfdδ hfd, hid,
    intervalIntegral.integral_add hcross hδ2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hδd hfδ, ← dotProduct_polyfitGramMatrix_mulVec hw_gram δ d,
    ← dotProduct_polyfitMomentVec hwf δ,
    ← dotProduct_polyfitGramMatrix_mulVec_self hw_gram δ, ← dotProduct_sub]; ring

/-- Quadratic dependence of `polyfitError` along a single coordinate update `d i ↦ t`. -/
theorem polyfitError_update
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (hwf2 : IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b)
    (d : Fin C → ℝ) (i : Fin C) (t : ℝ) :
    polyfitError a b w f (Function.update d i t) =
      polyfitError a b w f d +
        (2 / (b - a)) *
          ((polyfitGramMatrix a b w C *ᵥ d) i - polyfitMomentVec a b w f C i) * (t - d i) +
        (b - a)⁻¹ * polyfitGramMatrix a b w C i i * (t - d i) ^ 2 := by
  let δ : Fin C → ℝ := (t - d i) • Pi.single i (1 : ℝ)
  have hupd : Function.update d i t = d + δ := by ext j; by_cases hj : j = i <;> simp [δ, hj]
  have hdot (v : Fin C → ℝ) : dotProduct δ v = (t - d i) * v i := by
    simp [δ, dotProduct, Pi.single_apply]
  have hmul : (polyfitGramMatrix a b w C *ᵥ δ) i = (t - d i) * polyfitGramMatrix a b w C i i := by
    dsimp only [δ]; rw [Matrix.mulVec_smul]; simp
  have hdiff := polyfitError_add_sub hw_gram hwf hwf2 d δ
  rw [← hupd, hdot, hdot, Pi.sub_apply, hmul] at hdiff; linarith

/-- Coordinate partial derivative of `polyfitError` (Appendix D, Eq. (45)). -/
theorem hasDerivAt_polyfitError_update
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (hwf2 : IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b)
    (d : Fin C → ℝ) (i : Fin C) :
    HasDerivAt (fun t ↦ polyfitError a b w f (Function.update d i t))
      ((-2 / (b - a)) * (polyfitMomentVec a b w f C i - (polyfitGramMatrix a b w C *ᵥ d) i))
      (d i) := by
  let B := (-2 / (b - a)) * (polyfitMomentVec a b w f C i - (polyfitGramMatrix a b w C *ᵥ d) i)
  let A := (b - a)⁻¹ * polyfitGramMatrix a b w C i i
  have hlin : HasDerivAt (fun t ↦ t - d i) 1 (d i) := (hasDerivAt_id (d i)).sub_const (d i)
  have hquad : HasDerivAt (fun t ↦ A * (t - d i) ^ 2) 0 (d i) := by
    simpa [sub_self] using (hlin.pow 2).const_mul A
  have hpoly : HasDerivAt (fun t ↦ polyfitError a b w f d +
      (B * (t - d i) + A * (t - d i) ^ 2)) B (d i) := by
    simpa only [mul_one, add_zero] using
      ((hlin.const_mul B).fun_add hquad).const_add (polyfitError a b w f d)
  refine hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [A, B]; rw [polyfitError_update hw_gram hwf hwf2 d i t]; ring

/-- `deriv` form of the first coordinate partial derivative of `polyfitError` (Eq. (45)). -/
theorem deriv_polyfitError_update
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (hwf2 : IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b)
    (d : Fin C → ℝ) (i : Fin C) :
    deriv (fun t ↦ polyfitError a b w f (Function.update d i t)) (d i) =
      (-2 / (b - a)) * (polyfitMomentVec a b w f C i - (polyfitGramMatrix a b w C *ᵥ d) i) :=
  (hasDerivAt_polyfitError_update hw_gram hwf hwf2 d i).deriv

/-- Integral form of the first coordinate partial derivative of `polyfitError` (Eq. (45)). -/
theorem deriv_polyfitError_update_eq_integral
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (hwf2 : IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b)
    (d : Fin C → ℝ) (i : Fin C) :
    deriv (fun t ↦ polyfitError a b w f (Function.update d i t)) (d i) =
      (-2 / (b - a)) * ∫ s in a..b, w s * (f s - polyfitApprox d s) * s ^ ((i : ℕ) + 1) := by
  rw [deriv_polyfitError_update hw_gram hwf hwf2 d i]; congr 1
  have h1 : polyfitMomentVec a b w f C i =
      dotProduct (Pi.single i (1 : ℝ)) (polyfitMomentVec a b w f C) := by
    simp [dotProduct, Pi.single_apply]
  have h2 : (polyfitGramMatrix a b w C *ᵥ d) i =
      dotProduct (Pi.single i (1 : ℝ)) (polyfitGramMatrix a b w C *ᵥ d) := by
    simp [dotProduct, Pi.single_apply]
  have hs : ∀ s, polyfitApprox (Pi.single i (1 : ℝ)) s = s ^ ((i : ℕ) + 1) := fun s ↦ by
    simp [polyfitApprox, Pi.single_apply]
  have hint1 : IntervalIntegrable (fun s ↦ w s * (f s * s ^ ((i : ℕ) + 1))) volume a b := by
    simpa only [mul_assoc] using hwf i
  have hint2 : IntervalIntegrable
      (fun s ↦ w s * (s ^ ((i : ℕ) + 1) * polyfitApprox d s)) volume a b := by
    simpa only [hs] using intervalIntegrable_mul_polyfitApprox_mul hw_gram (Pi.single i (1 : ℝ)) d
  rw [h1, h2, dotProduct_polyfitMomentVec hwf, dotProduct_polyfitGramMatrix_mulVec hw_gram]
  simp_rw [hs]; rw [← intervalIntegral.integral_sub hint1 hint2]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Second partial derivative of `polyfitError` equals `polyfitHessianMatrix` (Eq. (48)). -/
theorem deriv_deriv_polyfitError_update_eq_polyfitHessianMatrix
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (hwf2 : IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b)
    (d : Fin C → ℝ) (i j : Fin C) :
    deriv (fun u ↦ deriv (fun t ↦
      polyfitError a b w f (Function.update (Function.update d j u) i t))
      (Function.update d j u i)) (d j) = polyfitHessianMatrix a b w C i j := by
  have hfun : (fun u ↦ deriv (fun t ↦
      polyfitError a b w f (Function.update (Function.update d j u) i t))
      (Function.update d j u i)) =
      fun u ↦ (-2 / (b - a)) *
        (polyfitMomentVec a b w f C i -
          ((polyfitGramMatrix a b w C *ᵥ d) i + polyfitGramMatrix a b w C i j * (u - d j))) := by
    ext u; rw [deriv_polyfitError_update hw_gram hwf hwf2 (Function.update d j u) i]
    have hupd : Function.update d j u = d + (u - d j) • Pi.single j (1 : ℝ) := by
      ext k; by_cases hk : k = j <;> simp [hk]
    have hmv : (polyfitGramMatrix a b w C *ᵥ Function.update d j u) i =
        (polyfitGramMatrix a b w C *ᵥ d) i + polyfitGramMatrix a b w C i j * (u - d j) := by
      rw [hupd, Matrix.mulVec_add, Matrix.mulVec_smul]; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hmv]
  rw [hfun]
  have hlin : HasDerivAt (fun u ↦ u - d j) 1 (d j) := (hasDerivAt_id (d j)).sub_const (d j)
  have hinner : HasDerivAt
      (fun u ↦ polyfitMomentVec a b w f C i -
        ((polyfitGramMatrix a b w C *ᵥ d) i + polyfitGramMatrix a b w C i j * (u - d j)))
      (-(polyfitGramMatrix a b w C i j * 1)) (d j) := by
    simpa using ((hlin.const_mul (polyfitGramMatrix a b w C i j)).const_add
      ((polyfitGramMatrix a b w C *ᵥ d) i)).const_sub (polyfitMomentVec a b w f C i)
  have houter := hinner.const_mul (-2 / (b - a))
  rw [houter.deriv, polyfitHessianMatrix_def]; simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- For `a ≤ b`, Gram-integrable `w`, and `0 ≤ w s` on `(a, b)`, `polyfitGramMatrix a b w C` is
positive semidefinite. -/
theorem posSemidef_polyfitGramMatrix (hab : a ≤ b)
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hw_nonneg : ∀ s ∈ Set.Ioo a b, 0 ≤ w s) :
    (polyfitGramMatrix a b w C).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (polyfitGramMatrix_isHermitian a b w C) fun d ↦ ?_
  rw [star_trivial, dotProduct_polyfitGramMatrix_mulVec_self hw_gram d,
    intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun s hs ↦
    mul_nonneg (hw_nonneg s hs) (sq_nonneg _)

private theorem exists_mem_Ioo_polyfitApprox_ne_zero (hab : a < b) {d : Fin C → ℝ} (hd : d ≠ 0) :
    ∃ s₀ ∈ Set.Ioo a b, polyfitApprox d s₀ ≠ 0 := by
  by_contra hnone; push Not at hnone
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  let p : ℝ[X] := ∑ j : Fin C, Polynomial.C (d j) * Polynomial.X ^ ((j : ℕ) + 1)
  have hinf : {s : ℝ | p.eval s = (0 : ℝ[X]).eval s}.Infinite :=
    (Set.Ioo_infinite hab).mono fun s hs ↦ by
      simpa [p, Polynomial.eval_finsetSum, polyfitApprox_def] using hnone s hs
  have hp0 := congrArg (fun q : ℝ[X] ↦ q.coeff ((i : ℕ) + 1))
    (Polynomial.eq_of_infinite_eval_eq p 0 hinf)
  exact hi (by simpa [p, Fin.val_inj] using hp0)

/-- For `a < b`, Gram-integrable `w` continuous and strictly positive on `(a, b)`,
`polyfitGramMatrix a b w C` is positive definite (Appendix D, lines 717–721). -/
theorem posDef_polyfitGramMatrix (hab : a < b)
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hw_cont : ContinuousOn w (Set.Ioo a b))
    (hw_pos : ∀ s ∈ Set.Ioo a b, 0 < w s) :
    (polyfitGramMatrix a b w C).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨polyfitGramMatrix_isHermitian a b w C, fun d hd ↦ ?_⟩
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := exists_mem_Ioo_polyfitApprox_ne_zero hab hd
  rw [star_trivial, dotProduct_polyfitGramMatrix_mulVec_self hw_gram d]
  let g : ℝ → ℝ := fun s ↦ w s * (polyfitApprox d s) ^ 2
  have hg_int : IntervalIntegrable g volume a b :=
    intervalIntegrable_mul_polyfitApprox_sq hw_gram d
  let c : ℝ := (a + s₀) / 2
  let e : ℝ := (s₀ + b) / 2
  have hac : a < c := by dsimp [c]; linarith [hs₀.1]
  have hcs₀ : c < s₀ := by dsimp [c]; linarith [hs₀.1]
  have hs₀e : s₀ < e := by dsimp [e]; linarith [hs₀.2]
  have heb : e < b := by dsimp [e]; linarith [hs₀.2]
  have hce : c < e := lt_trans hcs₀ hs₀e
  have hce_sub : Set.Icc c e ⊆ Set.Ioo a b := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg_ac : IntervalIntegrable g volume a c := hg_int.mono_set (by
    rw [Set.uIcc_of_le hac.le, Set.uIcc_of_le hab.le]
    exact Set.Icc_subset_Icc_right (by linarith))
  have hg_cb : IntervalIntegrable g volume c b := hg_int.mono_set (by
    rw [Set.uIcc_of_le (by linarith : c ≤ b), Set.uIcc_of_le hab.le]
    exact Set.Icc_subset_Icc_left hac.le)
  have hg_ce : IntervalIntegrable g volume c e := hg_int.mono_set (by
    rw [Set.uIcc_of_le hce.le, Set.uIcc_of_le hab.le]
    exact Set.Icc_subset_Icc hac.le heb.le)
  have hg_eb : IntervalIntegrable g volume e b := hg_int.mono_set (by
    rw [Set.uIcc_of_le heb.le, Set.uIcc_of_le hab.le]
    exact Set.Icc_subset_Icc_left (by linarith))
  have hsplit : ∫ s in a..b, g s =
      (∫ s in a..c, g s) + ((∫ s in c..e, g s) + (∫ s in e..b, g s)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hg_ce hg_eb,
      intervalIntegral.integral_add_adjacent_intervals hg_ac hg_cb]
  have hnonneg_ac : 0 ≤ ∫ s in a..c, g s := by
    rw [intervalIntegral.integral_of_le hac.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (hw_pos s ⟨hs.1, lt_trans hs.2 (by linarith)⟩).le (sq_nonneg _)
  have hnonneg_eb : 0 ≤ ∫ s in e..b, g s := by
    rw [intervalIntegral.integral_of_le heb.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (hw_pos s ⟨lt_trans (by linarith) hs.1, hs.2⟩).le (sq_nonneg _)
  have hpos_ce : 0 < ∫ s in c..e, g s :=
    intervalIntegral.integral_pos hce
      ((hw_cont.mono hce_sub).mul ((continuousOn_polyfitApprox d _).pow 2))
      (fun s hs ↦ mul_nonneg (hw_pos s (hce_sub (Set.Ioc_subset_Icc_self hs))).le (sq_nonneg _))
      ⟨s₀, ⟨hcs₀.le, hs₀e.le⟩, mul_pos (hw_pos s₀ hs₀) (sq_pos_of_ne_zero hs₀_ne)⟩
  change 0 < ∫ s in a..b, g s
  linarith

/-- For `a < b`, Gram-integrable `w` continuous and strictly positive on `(a, b)`,
`polyfitHessianMatrix a b w C` is positive definite (Appendix D, lines 717–721). -/
theorem posDef_polyfitHessianMatrix (hab : a < b)
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hw_cont : ContinuousOn w (Set.Ioo a b))
    (hw_pos : ∀ s ∈ Set.Ioo a b, 0 < w s) :
    (polyfitHessianMatrix a b w C).PosDef :=
  (posDef_polyfitGramMatrix hab hw_gram hw_cont hw_pos).smul (div_pos two_pos (sub_pos.mpr hab))

/-- For `a < b`, Gram-integrable `w` continuous and strictly positive on `(a, b)`,
`polyfitGramMatrix a b w C` is invertible (`IsUnit`). -/
theorem isUnit_polyfitGramMatrix (hab : a < b)
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hw_cont : ContinuousOn w (Set.Ioo a b))
    (hw_pos : ∀ s ∈ Set.Ioo a b, 0 < w s) :
    IsUnit (polyfitGramMatrix a b w C) :=
  (posDef_polyfitGramMatrix hab hw_gram hw_cont hw_pos).isUnit

/-- When `polyfitGramMatrix a b w C` is invertible, `d₀ = M_I⁻¹ *ᵥ z_I` solves `M_I *ᵥ d₀ = z_I`. -/
theorem polyfitGramMatrix_mulVec_inv_mulVec (hM : IsUnit (polyfitGramMatrix a b w C)) :
    polyfitGramMatrix a b w C *ᵥ
      ((polyfitGramMatrix a b w C)⁻¹ *ᵥ polyfitMomentVec a b w f C) =
      polyfitMomentVec a b w f C := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mulVec]

/-- **Lemma 2 exact quadratic excess decomposition** at `d₀ = M_I⁻¹ *ᵥ z_I`. -/
theorem polyfitError_eq_min_add_quad
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (hwf2 : IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b)
    (hM : IsUnit (polyfitGramMatrix a b w C)) (d : Fin C → ℝ) :
    let d₀ := (polyfitGramMatrix a b w C)⁻¹ *ᵥ polyfitMomentVec a b w f C
    polyfitError a b w f d =
      polyfitError a b w f d₀ +
        (b - a)⁻¹ * dotProduct (d - d₀) (polyfitGramMatrix a b w C *ᵥ (d - d₀)) := by
  intro d₀
  have hsub := polyfitError_add_sub hw_gram hwf hwf2 d₀ (d - d₀)
  rw [add_sub_cancel, polyfitGramMatrix_mulVec_inv_mulVec hM, sub_self, dotProduct_zero,
    mul_zero, zero_add] at hsub; linarith

/-- **Lemma 2 global optimality (`\label{generalpolyfitlemma}`)**: for `a ≤ b`, integrable
weight `w` nonnegative on `(a, b)`, integrable target `f`, and invertible `M_I`,
`d₀ = M_I⁻¹ *ᵥ z_I` globally minimizes `polyfitError a b w f`. -/
theorem polyfitError_inv_mulVec_le (hab : a ≤ b)
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hw_nonneg : ∀ s ∈ Set.Ioo a b, 0 ≤ w s)
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (hwf2 : IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b)
    (hM : IsUnit (polyfitGramMatrix a b w C)) (d : Fin C → ℝ) :
    polyfitError a b w f ((polyfitGramMatrix a b w C)⁻¹ *ᵥ polyfitMomentVec a b w f C) ≤
      polyfitError a b w f d := by
  rw [polyfitError_eq_min_add_quad hw_gram hwf hwf2 hM d]
  refine le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab)) ?_)
  rw [dotProduct_polyfitGramMatrix_mulVec_self hw_gram,
    intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun s hs ↦
    mul_nonneg (hw_nonneg s hs) (sq_nonneg _)

/-- **Lemma 2 uniqueness of the global minimizer (`\label{generalpolyfitlemma}`)**: when `a < b`,
the integrability hypotheses hold, and `(polyfitGramMatrix a b w C).PosDef`, `d` globally minimizes
`polyfitError a b w f` iff `d = (polyfitGramMatrix a b w C)⁻¹ *ᵥ polyfitMomentVec a b w f C`. -/
theorem isMin_polyfitError_iff_eq_inv_mulVec (hab : a < b)
    (hw_gram : ∀ i j : Fin C,
      IntervalIntegrable (fun s ↦ w s * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume a b)
    (hwf : ∀ i : Fin C, IntervalIntegrable (fun s ↦ w s * f s * s ^ ((i : ℕ) + 1)) volume a b)
    (hwf2 : IntervalIntegrable (fun s ↦ w s * (f s) ^ 2) volume a b)
    (hM : (polyfitGramMatrix a b w C).PosDef) (d : Fin C → ℝ) :
    (∀ d' : Fin C → ℝ, polyfitError a b w f d ≤ polyfitError a b w f d') ↔
      d = (polyfitGramMatrix a b w C)⁻¹ *ᵥ polyfitMomentVec a b w f C := by
  let d₀ := (polyfitGramMatrix a b w C)⁻¹ *ᵥ polyfitMomentVec a b w f C
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM
  have hunit : IsUnit (polyfitGramMatrix a b w C) :=
    (Matrix.posDef_iff_dotProduct_mulVec.mpr hM).isUnit
  constructor
  · intro hmin; by_contra hne
    have hle := hmin d₀
    rw [polyfitError_eq_min_add_quad hw_gram hwf hwf2 hunit d] at hle
    have hpos : 0 < (b - a)⁻¹ * dotProduct (d - d₀) (polyfitGramMatrix a b w C *ᵥ (d - d₀)) :=
      mul_pos (inv_pos.mpr (sub_pos.mpr hab))
        (by simpa only [star_trivial] using hM.2 (sub_ne_zero.mpr hne))
    linarith
  · rintro rfl d'
    rw [polyfitError_eq_min_add_quad hw_gram hwf hwf2 hunit d']
    refine le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab.le)) ?_)
    by_cases hne : d' - d₀ = 0
    · rw [show d' - (polyfitGramMatrix a b w C)⁻¹ *ᵥ polyfitMomentVec a b w f C = 0 from hne]; simp
    · exact le_of_lt (by simpa only [star_trivial] using hM.2 hne)

end Lemma2

end Papers.arxiv_2503_14047
