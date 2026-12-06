module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. García-Saldaña, A. Gasull,
   S. Rebollo-Perdomo, "A new family of integrable differential systems in arbitrary dimension",
   arXiv:2501.17946 (v1), https://arxiv.org/abs/2501.17946v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Defs
public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Pullback
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Monic

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Higher-Dimensional Integrable Systems via Adjugate Pullbacks

Formalization of Section 5 (higher-dimensional applications) from J. D. García-Saldaña, A. Gasull,
and S. Rebollo-Perdomo, "A new family of integrable differential systems in arbitrary dimension"
(`arXiv:2501.17946v1`):

1. **4D Kolmogorov systems**: the polynomial family `kolmogorov4DField l` (`1 ≤ l`) written as
   `adj(DΦ(x)) *ᵥ G(Φ(x))` with `kolmogorov4DPhi l` and `kolmogorov4DG l`, yielding local
   real-analytic complete integrability at `0` and global polynomial complete integrability on
   `Set.univ` with explicit first integrals `x₀ x₂`, `x₁ x₃`, and `∑ i, xᵢ ^ l`.
2. **4D nilpotent systems**: the polynomial nilpotent family `nilpotent4DField` written as
   `adj(DΦ(x)) *ᵥ G(Φ(x))` with `det(DΦ(x)) = 1`, nilpotency `(DF(x)) ^ 4 = 0` of its Jacobian
   matrix, explicit polynomial first integrals for the reduced system `nilpotent4DG` constructed via
   `polyInt`, global polynomial complete integrability of `nilpotent4DField` on `Set.univ` (and the
   nonvanishing-at-`0` specialization), and clarification of `Φ(0) ≠ 0` when `(a₁, a₂, a₃) ≠ 0`.
3. **`n`-dimensional Kolmogorov family**: the general map `kolmogorovFamilyPhi n`, exact closed-form
   determinant and adjugate `kolmogorovFamilyAdj n` for all `n : ℕ` and `x : Fin n → ℝ`, exact
   component formula for `kolmogorovFamilyField n G`, and local `C^r` complete integrability at `0`
   for `3 ≤ n` and `1 ≤ r`.

## Main declarations

- **Example 15 (4D Kolmogorov system)**: `kolmogorov4DPhi`, `kolmogorov4DG`, `kolmogorov4DField`,
  `kolmogorov4DFirstIntegrals`, `det_coordJacobianMatrix_kolmogorov4DPhi`,
  `adjugate_coordJacobianMatrix_kolmogorov4DPhi_mulVec`, `preservesDimensionOn_kolmogorov4DPhi`,
  `isLocallyCompletelyIntegrableAt_kolmogorov4DField`,
  `isPolynomiallyFirstIntegralOn_kolmogorov4DField`,
  `isPolynomiallyCompletelyIntegrableOn_kolmogorov4DField`.
- **Example 16 (4D nilpotent system)**: `nilpotent4DPhi`, `nilpotent4DG`, `nilpotent4DField`,
  `polyInt`, `nilpotent4DGFirstIntegrals`, `det_coordJacobianMatrix_nilpotent4DPhi`,
  `adjugate_coordJacobianMatrix_nilpotent4DPhi_mulVec`, `preservesDimensionOn_nilpotent4DPhi`,
  `nilpotent4DField_jacobian_nilpotent`, `isPolynomiallyFirstIntegralOn_nilpotent4DG`,
  `isPolynomiallyCompletelyIntegrableOn_nilpotent4DG`,
  `isPolynomiallyCompletelyIntegrableOn_nilpotent4DField`,
  `isPolynomiallyCompletelyIntegrableOn_nilpotent4DField_of_zero_ne_zero`,
  `nilpotent4DPhi_zero_ne_zero`, `nilpotent4DPhi_zero_eq_zero`.
- **Example 17 (`n`-dimensional Kolmogorov family)**: `kolmogorovFamilyPhi`, `kolmogorovFamilyP`,
  `kolmogorovFamilyAdj`, `kolmogorovFamilyG`, `kolmogorovFamilyField`,
  `det_coordJacobianMatrix_kolmogorovFamilyPhi`,
  `adjugate_coordJacobianMatrix_kolmogorovFamilyPhi`,
  `adjugate_coordJacobianMatrix_kolmogorovFamilyPhi_mulVec`,
  `kolmogorovFamilyField_apply_of_two_le`, `preservesDimensionOn_kolmogorovFamilyPhi`,
  `isLocallyCompletelyIntegrableAt_kolmogorovFamilyField`.

## Source correspondence

From `main.tex` (`arXiv:2501.17946v1`, Section 5, lines 1193–1347):
- Example 15 (lines 1200–1242): `kolmogorov4DPhi`, `kolmogorov4DG`,
  `kolmogorov4DField`, `kolmogorov4DFirstIntegrals`,
  `isLocallyCompletelyIntegrableAt_kolmogorov4DField`,
  `isPolynomiallyCompletelyIntegrableOn_kolmogorov4DField`.
- Example 16 (lines 1244–1278): `nilpotent4DPhi`, `nilpotent4DG`,
  `nilpotent4DField`, `nilpotent4DGFirstIntegrals`, `nilpotent4DField_jacobian_nilpotent`,
  `isPolynomiallyCompletelyIntegrableOn_nilpotent4DG`,
  `isPolynomiallyCompletelyIntegrableOn_nilpotent4DField`,
  `isPolynomiallyCompletelyIntegrableOn_nilpotent4DField_of_zero_ne_zero`,
  `nilpotent4DPhi_zero_ne_zero`.
- Example 17 (lines 1280–1346): `kolmogorovFamilyPhi`,
  `kolmogorovFamilyP`, `kolmogorovFamilyAdj`, `kolmogorovFamilyG`, `kolmogorovFamilyField`,
  `det_coordJacobianMatrix_kolmogorovFamilyPhi`,
  `adjugate_coordJacobianMatrix_kolmogorovFamilyPhi`,
  `isLocallyCompletelyIntegrableAt_kolmogorovFamilyField`,
  `isLocallyCompletelyIntegrableAt_kolmogorovFamilyField_two`.

## Formalization Notes

- In `arXiv:2501.17946v1` line 1275 (Example 16), the text asserts `Φ(0) = 0`; in fact
  `Φ(0) = (0, a₁, a₂ / d₂, a₃ / d₃) ≠ 0` whenever `a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0`
  (`nilpotent4DPhi_zero_ne_zero`). Global polynomial complete integrability on `ℝ⁴` still holds
  unconditionally (`isPolynomiallyCompletelyIntegrableOn_nilpotent4DField`).
- In `arXiv:2501.17946v1` line 1333 (Example 17), the second coordinate equation prints
  `P₂₂ (1 + G₁(Φ(x)))` instead of `P₂₂ (1 + G₂(Φ(x)))` (`kolmogorovFamilyField_apply_of_two_le`).
- In `arXiv:2501.17946v1` lines 1291 and 1337 (Example 17), the coordinates `1 + G₂(u), ...,
  1 + G_{n-1}(u)` and sum `∑_{j=2}^{n-1}` implicitly require `3 ≤ n` so that `G(0) ≠ 0` holds
  without constraining `G₁(0)` (`isLocallyCompletelyIntegrableAt_kolmogorovFamilyField`); for
  `n = 2`, local `C^r` complete integrability at `0` holds when `G₀(0) ≠ 0`
  (`isLocallyCompletelyIntegrableAt_kolmogorovFamilyField_two`).
-/

public section

namespace Papers.arxiv_2501_17946

open PaperLib.Dynamics MeasureTheory Set
open scoped ContDiff Matrix

/-! ### Shared coordinate calculus and polynomial derivative helpers -/

section Helpers

private lemma partialDeriv_coord_eq {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv j (fun y : Fin n → ℝ ↦ y i) x = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), partialDeriv_coord_self]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji), partialDeriv_coord_of_ne hji]

private lemma partialDeriv_coord_mul {n : ℕ} (a b j : Fin n) (x : Fin n → ℝ) :
    partialDeriv j (fun y : Fin n → ℝ ↦ y a * y b) x =
      (if j = a then 1 else 0) * x b + x a * (if j = b then 1 else 0) := by
  rw [partialDeriv_mul j (hasFDerivAt_apply (𝕜 := ℝ) a x).differentiableAt
    (hasFDerivAt_apply (𝕜 := ℝ) b x).differentiableAt,
    partialDeriv_coord_eq a j x, partialDeriv_coord_eq b j x]

private lemma partialDeriv_coord_pow {n : ℕ} (i j : Fin n) (l : ℕ) (x : Fin n → ℝ) :
    partialDeriv j (fun y : Fin n → ℝ ↦ y i ^ l) x =
      if j = i then (l : ℝ) * x i ^ (l - 1) else 0 := by
  have hcomp :
      (fun y : Fin n → ℝ ↦ y i ^ l) = (fun t : ℝ ↦ t ^ l) ∘ (fun y : Fin n → ℝ ↦ y i) := rfl
  have hpow : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ l) (x i) :=
    (hasDerivAt_pow l (x i)).differentiableAt
  have hcoord : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y i) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) i x).differentiableAt
  rw [hcomp, partialDeriv_comp_real j hpow hcoord, (hasDerivAt_pow l (x i)).deriv,
    partialDeriv_coord_eq]
  split_ifs <;> ring

private lemma partialDeriv_mvPolynomial_eval {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) x =
      MvPolynomial.eval x (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero]
    exact partialDeriv_const i a x
  | add p q hp hq =>
    have hp_diff : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) x :=
      ((contDiff_mvPolynomial_eval p).differentiable (by simp)) x
    have hq_diff : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y q) x :=
      ((contDiff_mvPolynomial_eval q).differentiable (by simp)) x
    simp only [map_add] at hp hq ⊢
    rw [partialDeriv_add i hp_diff hq_diff, hp, hq]
  | mul_X p j hp =>
    have hp_diff : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) x :=
      ((contDiff_mvPolynomial_eval p).differentiable (by simp)) x
    have hj_diff : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y j) x :=
      (hasFDerivAt_apply (𝕜 := ℝ) j x).differentiableAt
    have hfun :
        (fun y : Fin n → ℝ ↦ MvPolynomial.eval y (p * MvPolynomial.X j)) =
          fun y ↦ MvPolynomial.eval y p * y j := by
      ext y; simp
    rw [hfun, partialDeriv_mul i hp_diff hj_diff, hp, MvPolynomial.pderiv_mul]
    by_cases hji : j = i
    · subst hji; rw [partialDeriv_coord_self]; simp
    · rw [partialDeriv_coord_of_ne (Ne.symm hji)]; simp [MvPolynomial.pderiv_X_of_ne hji]

private lemma mkDerivation_eq_sum_mul_pderiv {n : ℕ} (v : Fin n → MvPolynomial (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.mkDerivation ℝ v p = ∑ i : Fin n, v i * MvPolynomial.pderiv i p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [Derivation.leibniz, MvPolynomial.mkDerivation_X, smul_eq_mul, smul_eq_mul, hp]
    simp_rw [MvPolynomial.pderiv_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    have h1 : (∑ i : Fin n, v i * MvPolynomial.pderiv i p * MvPolynomial.X j) =
        (∑ i : Fin n, v i * MvPolynomial.pderiv i p) * MvPolynomial.X j := by
      rw [Finset.sum_mul]
    have h2 : (∑ i : Fin n, v i * p * MvPolynomial.pderiv i (MvPolynomial.X j)) = p * v j := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h1, h2, add_comm, mul_comm (MvPolynomial.X j)]

private lemma dotProduct_grad_mvPolynomial_eval_eq_zero {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (v : Fin n → MvPolynomial (Fin n) ℝ)
    (hderiv : MvPolynomial.mkDerivation ℝ v p = 0) (x : Fin n → ℝ) :
    dotProduct (grad (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) x)
      (fun i ↦ MvPolynomial.eval x (v i)) = 0 := by
  have hsum :
      dotProduct (grad (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) x)
          (fun i ↦ MvPolynomial.eval x (v i)) =
        MvPolynomial.eval x (MvPolynomial.mkDerivation ℝ v p) := by
    rw [mkDerivation_eq_sum_mul_pderiv, map_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [grad_apply, partialDeriv_mvPolynomial_eval, MvPolynomial.eval_mul, mul_comm]
  rw [hsum, hderiv, map_zero]

private lemma analyticAt_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    AnalyticAt ℝ (fun y : Fin n → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).analyticAt x

private lemma isFullMeasureOpenOn_ne_zero_of_analyticOnNhd {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ x : Fin n → ℝ, f x ≠ 0) :
    IsFullMeasureOpenOn {x : Fin n → ℝ | f x ≠ 0} Set.univ := by
  have hcont : Continuous f := continuousOn_univ.mp hf.continuousOn
  refine ⟨hcont.isOpen_preimage _ isOpen_compl_singleton, subset_univ _, ?_⟩
  have hdiff : Set.univ \ {x : Fin n → ℝ | f x ≠ 0} = {x ∈ Set.univ | f x = 0} := by
    ext x; simp
  rw [hdiff]
  obtain ⟨x₀, hx₀⟩ := hne
  exact hf.volume_setOf_eq_zero_pi isPreconnected_univ ⟨x₀, mem_univ x₀, hx₀⟩

end Helpers

/-! ### Example 15: 4D completely integrable Kolmogorov system -/

section Example15

/-- Map `Φ(x) = (x₀, x₀ x₂, x₁ x₃, ∑ i, xᵢ ^ l)` for the 4D Kolmogorov system. -/
@[nolint defsWithUnderscore] def kolmogorov4DPhi (l : ℕ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0, x 0 * x 2, x 1 * x 3, ∑ i : Fin 4, x i ^ l]

/-- Reduced vector field `G(u) = (l⁻¹, 0, 0, 0)` for the 4D Kolmogorov system. -/
@[nolint defsWithUnderscore] noncomputable def kolmogorov4DG (l : ℕ) (_ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(l : ℝ)⁻¹, 0, 0, 0]

/-- 4D polynomial Kolmogorov vector field
`F(x) = (x₀(x₁^l - x₃^l), x₁(x₂^l - x₀^l), x₂(x₃^l - x₁^l), x₃(x₀^l - x₂^l))`. -/
@[nolint defsWithUnderscore] def kolmogorov4DField (l : ℕ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 * (x 1 ^ l - x 3 ^ l), x 1 * (x 2 ^ l - x 0 ^ l), x 2 * (x 3 ^ l - x 1 ^ l),
    x 3 * (x 0 ^ l - x 2 ^ l)]

/-- Explicit triple of polynomial first integrals `(X₀ X₂, X₁ X₃, ∑ i, Xᵢ ^ l)` for
`kolmogorov4DField l`. -/
@[nolint defsWithUnderscore]
noncomputable def kolmogorov4DFirstIntegrals (l : ℕ) : Fin 3 → MvPolynomial (Fin 4) ℝ :=
  ![MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 3,
    ∑ i : Fin 4, MvPolynomial.X i ^ l]

private lemma kolmogorov4DPhi_jacobian_eq (l : ℕ) (x : Fin 4 → ℝ) :
    coordJacobianMatrix (kolmogorov4DPhi l) x =
      Matrix.of fun i j : Fin 4 ↦
        if i = 0 then (if j = 0 then 1 else 0)
        else if i = 1 then (if j = 0 then x 2 else if j = 2 then x 0 else 0)
        else if i = 2 then (if j = 1 then x 3 else if j = 3 then x 1 else 0)
        else (l : ℝ) * x j ^ (l - 1) := by
  ext i j
  rw [coordJacobianMatrix_apply]
  fin_cases i
  · change partialDeriv j (fun y : Fin 4 → ℝ ↦ y 0) x = _
    rw [partialDeriv_coord_eq]; fin_cases j <;> simp
  · change partialDeriv j (fun y : Fin 4 → ℝ ↦ y 0 * y 2) x = _
    rw [partialDeriv_coord_mul]; fin_cases j <;> simp
  · change partialDeriv j (fun y : Fin 4 → ℝ ↦ y 1 * y 3) x = _
    rw [partialDeriv_coord_mul]; fin_cases j <;> simp
  · change partialDeriv j (fun y : Fin 4 → ℝ ↦ ∑ k : Fin 4, y k ^ l) x = _
    have hdiff : ∀ k : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y k ^ l) x := fun k ↦
      (hasDerivAt_pow l (x k)).differentiableAt.comp x
        (hasFDerivAt_apply (𝕜 := ℝ) k x).differentiableAt
    rw [partialDeriv_finset_sum Finset.univ j fun k _ ↦ hdiff k]
    simp_rw [partialDeriv_coord_pow]; simp

/-- Exact Jacobian determinant of `kolmogorov4DPhi l`. -/
theorem det_coordJacobianMatrix_kolmogorov4DPhi (l : ℕ) (x : Fin 4 → ℝ) :
    (coordJacobianMatrix (kolmogorov4DPhi l) x).det =
      (l : ℝ) * x 0 * (x 1 ^ l - x 3 ^ l) := by
  rw [kolmogorov4DPhi_jacobian_eq]
  set A : Matrix (Fin 4) (Fin 4) ℝ := _
  rw [Matrix.det_succ_row A 0, Fin.sum_univ_four]
  have h1 : A 0 0 = 1 := by simp [A]
  have h2 : A 0 1 = 0 := by simp [A]
  have h3 : A 0 2 = 0 := by simp [A]
  have h4 : A 0 3 = 0 := by simp [A]
  rw [h1, h2, h3, h4]
  simp only [Fin.isValue, Fin.val_zero, zero_add, pow_zero, one_mul, add_zero,
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  have hdet :
      (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
          A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) =
        (l : ℝ) * (x 0 * (x 1 * x 1 ^ (l - 1) - x 3 * x 3 ^ (l - 1))) := by
    simp [A]; ring
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.not_lt_zero, ↓reduceIte,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [hs2, hdet]
  rcases eq_or_ne l 0 with rfl | hl0
  · simp
  · have h1p : x 1 * x 1 ^ (l - 1) = x 1 ^ l := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0)]
    have h3p : x 3 * x 3 ^ (l - 1) = x 3 ^ l := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0)]
    rw [h1p, h3p]; ring

/-- Exact adjugate identity producing the 4D Kolmogorov system `kolmogorov4DField l` for `1 ≤ l`. -/
theorem adjugate_coordJacobianMatrix_kolmogorov4DPhi_mulVec {l : ℕ} (hl : 1 ≤ l)
    (x : Fin 4 → ℝ) :
    (coordJacobianMatrix (kolmogorov4DPhi l) x).adjugate *ᵥ
        kolmogorov4DG l (kolmogorov4DPhi l x) =
      kolmogorov4DField l x := by
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
  have hp : ∀ k : Fin 4, x k * x k ^ (l - 1) = x k ^ l := fun k ↦ by
    rw [← pow_succ', Nat.sub_add_cancel hl]
  have hadj : ∀ i : Fin 4,
      (coordJacobianMatrix (kolmogorov4DPhi l) x).adjugate i 0 =
        (l : ℝ) * kolmogorov4DField l x i := by
    intro i
    rw [kolmogorov4DPhi_jacobian_eq, Matrix.adjugate_fin_succ_eq_det_submatrix,
      Matrix.det_fin_three]
    have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
    have hsucc : Fin.succ (0 : Fin 3) = (1 : Fin 4) ∧ Fin.succ (1 : Fin 3) = (2 : Fin 4) :=
      ⟨rfl, rfl⟩
    fin_cases i
    · simp only [Fin.isValue, Fin.val_zero, add_zero, pow_zero, one_mul, Matrix.submatrix_apply,
        Fin.succAbove, Fin.lt_def, Nat.not_lt_zero, ↓reduceIte, hsucc.1, hsucc.2, hs2,
        Matrix.of_apply, kolmogorov4DField]
      norm_num; rw [← hp 1, ← hp 3]; ring
    · simp only [Fin.isValue, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, hsucc.1, hsucc.2,
        hs2, Matrix.of_apply, kolmogorov4DField]
      norm_num; rw [← hp 0, ← hp 2]; ring
    · simp only [Fin.isValue, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, hsucc.1, hsucc.2,
        hs2, Matrix.of_apply, kolmogorov4DField]
      norm_num; rw [← hp 1, ← hp 3]; ring
    · simp only [Fin.isValue, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, hsucc.1, hsucc.2,
        hs2, Matrix.of_apply, kolmogorov4DField]
      norm_num; rw [← hp 0, ← hp 2]; ring
  have hG : ∀ k : Fin 4, kolmogorov4DG l (kolmogorov4DPhi l x) k =
      if k = 0 then (l : ℝ)⁻¹ else 0 := fun k ↦ by fin_cases k <;> rfl
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [hG, Fin.isValue, ↓reduceIte, hadj i]
  norm_num
  field_simp [hl_ne]

private lemma analyticOnNhd_kolmogorov4DPhi (l : ℕ) :
    AnalyticOnNhd ℝ (kolmogorov4DPhi l) Set.univ := by
  intro x _
  refine AnalyticAt.pi fun i ↦ ?_
  fin_cases i
  · exact analyticAt_coord 0 x
  · exact (analyticAt_coord 0 x).mul (analyticAt_coord 2 x)
  · exact (analyticAt_coord 1 x).mul (analyticAt_coord 3 x)
  · exact Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ (analyticAt_coord k x).pow l

/-- `kolmogorov4DPhi l` preserves dimension on `Set.univ` whenever `1 ≤ l`. -/
theorem preservesDimensionOn_kolmogorov4DPhi {l : ℕ} (hl : 1 ≤ l) :
    PreservesDimensionOn (kolmogorov4DPhi l) Set.univ := by
  have hPhi : AnalyticOnNhd ℝ (kolmogorov4DPhi l) Set.univ := analyticOnNhd_kolmogorov4DPhi l
  have hdet_an : AnalyticOnNhd ℝ (fun x ↦ (coordJacobianMatrix (kolmogorov4DPhi l) x).det)
      Set.univ := analyticOnNhd_det_coordJacobianMatrix hPhi
  have hne : ∃ x : Fin 4 → ℝ, (coordJacobianMatrix (kolmogorov4DPhi l) x).det ≠ 0 := by
    refine ⟨![1, 1, 0, 0], ?_⟩
    rw [det_coordJacobianMatrix_kolmogorov4DPhi]
    have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
    simpa [one_pow, zero_pow (Nat.ne_of_gt hl)] using hl_ne
  have hW : IsFullMeasureOpenOn
      {x : Fin 4 → ℝ | (coordJacobianMatrix (kolmogorov4DPhi l) x).det ≠ 0} Set.univ :=
    isFullMeasureOpenOn_ne_zero_of_analyticOnNhd hdet_an hne
  exact preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero le_top
    (hPhi.contDiffOn isOpen_univ.uniqueDiffOn) hW fun _ hx ↦ hx

/-- Local `C^ω` complete integrability at `0` of `kolmogorov4DField l` (`1 ≤ l`) via the adjugate
pullback theorem. -/
theorem isLocallyCompletelyIntegrableAt_kolmogorov4DField {l : ℕ} (hl : 1 ≤ l) :
    IsLocallyCompletelyIntegrableAt ⊤ (kolmogorov4DField l) 0 := by
  have hPhi0 : kolmogorov4DPhi l 0 = 0 := by
    ext i; fin_cases i <;> simp [kolmogorov4DPhi, zero_pow (Nat.ne_of_gt hl)]
  have hG0 : kolmogorov4DG l 0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
    simp [kolmogorov4DG, hl_ne] at h0
  exact isLocallyCompletelyIntegrableAt_adjugate_of_analytic (R := fun _ ↦ (1 : ℝ)) le_top
    isOpen_univ isOpen_univ (mem_univ 0) (mem_univ 0) hPhi0 hG0 contDiffOn_const
    (analyticOnNhd_kolmogorov4DPhi l) (preservesDimensionOn_kolmogorov4DPhi hl)
    fun x _ ↦ by rw [one_smul, adjugate_coordJacobianMatrix_kolmogorov4DPhi_mulVec hl x]

private lemma kolmogorov4DFirstIntegrals_eq_comp (l : ℕ) (j : Fin 3) :
    (fun x : Fin 4 → ℝ ↦ MvPolynomial.eval x (kolmogorov4DFirstIntegrals l j)) =
      (fun u : Fin 4 → ℝ ↦ u j.succ) ∘ kolmogorov4DPhi l := by
  ext x; fin_cases j <;> simp [kolmogorov4DFirstIntegrals, kolmogorov4DPhi]

private lemma isCompletelyIntegrableOn_kolmogorov4DG {l : ℕ} :
    (∀ j : Fin 3, IsFirstIntegralOn ⊤ (kolmogorov4DG l) (fun u : Fin 4 → ℝ ↦ u j.succ) Set.univ) ∧
      IsFunctionallyIndependentOn (fun j (u : Fin 4 → ℝ) ↦ u j.succ) Set.univ := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [isFirstIntegralOn_pi_iff]
    refine ⟨le_top, (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) j.succ).contDiffOn, ?_, fun u _ ↦ ?_⟩
    · refine isLocallyNonconstantOn_of_grad_ne_zero_dense subset_closure fun u _ hgrad ↦ ?_
      have hval := congrFun hgrad j.succ
      rw [grad_coord, Pi.single_eq_same] at hval
      exact one_ne_zero hval
    · rw [grad_coord, dotProduct, Fin.sum_univ_four]
      fin_cases j <;> simp [kolmogorov4DG]
  · rw [isFunctionallyIndependentOn_pi_iff]
    refine ⟨Set.univ, isFullMeasureOpenOn_self isOpen_univ, fun u _ ↦ ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval := congrFun hc j.succ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, grad_coord, Pi.zero_apply] at hval
    have hsingle : (∑ k : Fin 3, c k * (Pi.single k.succ (1 : ℝ) : Fin 4 → ℝ) j.succ) = c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hne : j.succ ≠ k.succ := fun h ↦ hkj (Fin.succ_inj.mp h).symm
        simp [Pi.single_eq_of_ne hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    linarith

/-- Each component of `kolmogorov4DFirstIntegrals l` (`X₀ X₂`, `X₁ X₃`, `∑ i, Xᵢ ^ l`) is a
polynomial first integral of `kolmogorov4DField l` on `Set.univ`, and the family is functionally
independent on `Set.univ`. -/
theorem isPolynomiallyFirstIntegralOn_kolmogorov4DField {l : ℕ} (hl : 1 ≤ l) :
    (∀ j : Fin 3,
      IsPolynomiallyFirstIntegralOn (kolmogorov4DField l) (kolmogorov4DFirstIntegrals l j)
        Set.univ) ∧
      IsFunctionallyIndependentOn
        (fun j x ↦ MvPolynomial.eval x (kolmogorov4DFirstIntegrals l j)) Set.univ := by
  obtain ⟨hIfi, hIind⟩ := isCompletelyIntegrableOn_kolmogorov4DG (l := l)
  have hres := isFirstIntegralOn_family_and_functionallyIndependentOn_comp_adjugate_analytic
    (R := fun _ ↦ (1 : ℝ)) isOpen_univ isOpen_univ hIfi hIind (analyticOnNhd_kolmogorov4DPhi l)
    (preservesDimensionOn_kolmogorov4DPhi hl) (mapsTo_univ _ _)
    fun x _ ↦ by rw [one_smul, adjugate_coordJacobianMatrix_kolmogorov4DPhi_mulVec hl x]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [isPolynomiallyFirstIntegralOn_iff, kolmogorov4DFirstIntegrals_eq_comp l j]
    exact hres.1 j
  · have hfun :
        (fun j x ↦ MvPolynomial.eval x (kolmogorov4DFirstIntegrals l j)) =
          fun j ↦ (fun u : Fin 4 → ℝ ↦ u j.succ) ∘ kolmogorov4DPhi l := by
      ext j x; exact congrFun (kolmogorov4DFirstIntegrals_eq_comp l j) x
    rw [hfun]; exact hres.2

/-- Global polynomial complete integrability of `kolmogorov4DField l` on `Set.univ` (`1 ≤ l`),
witnessed by `H₀ = X 0 * X 2`, `H₁ = X 1 * X 3`, `H₂ = ∑ i : Fin 4, X i ^ l`. -/
theorem isPolynomiallyCompletelyIntegrableOn_kolmogorov4DField {l : ℕ} (hl : 1 ≤ l) :
    IsPolynomiallyCompletelyIntegrableOn (kolmogorov4DField l) Set.univ := by
  rw [isPolynomiallyCompletelyIntegrableOn_iff]
  exact ⟨kolmogorov4DFirstIntegrals l, isPolynomiallyFirstIntegralOn_kolmogorov4DField hl⟩

end Example15

/-! ### Example 16: 4D completely integrable nilpotent system -/

section Example16

/-- Affine map `Φ(x) = (x₀, x₁ + a₁ + b₁ x₀, x₂ + (a₂ + b₂ x₀)/d₂, x₃ + (a₃ + b₃ x₀)/d₃)`
for the 4D nilpotent system. -/
@[nolint defsWithUnderscore]
noncomputable def nilpotent4DPhi (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  ![x 0, x 1 + (a₁ + b₁ * x 0), x 2 + (a₂ + b₂ * x 0) / d₂, x 3 + (a₃ + b₃ * x 0) / d₃]

/-- Reduced polynomial vector field `G(u) = (P₁(u₁), P₂(u₂), P₃(u₃), 0)` for the 4D nilpotent
system. -/
@[nolint defsWithUnderscore]
def nilpotent4DG (P₁ P₂ P₃ : Polynomial ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![P₁.eval (u 1), P₂.eval (u 2), P₃.eval (u 3), 0]

/-- 4D polynomial nilpotent vector field matching the pulled-back system. -/
@[nolint defsWithUnderscore]
noncomputable def nilpotent4DField (P₁ P₂ P₃ : Polynomial ℝ) (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![P₁.eval (x 1 + (a₁ + b₁ * x 0)),
    P₂.eval (x 2 + (a₂ + b₂ * x 0) / d₂) - b₁ * P₁.eval (x 1 + (a₁ + b₁ * x 0)),
    P₃.eval (x 3 + (a₃ + b₃ * x 0) / d₃) - (b₂ / d₂) * P₁.eval (x 1 + (a₁ + b₁ * x 0)),
    -(b₃ / d₃) * P₁.eval (x 1 + (a₁ + b₁ * x 0))]

/-- Formal polynomial antiderivative `∫ P(s) ds = ∑ k ∈ P.support, (c_k / (k + 1)) s^(k+1)`. -/
@[nolint defsWithUnderscore] noncomputable def polyInt (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ P.support, Polynomial.C (P.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)

private lemma derivative_polyInt (P : Polynomial ℝ) : (polyInt P).derivative = P := by
  rw [polyInt, Polynomial.derivative_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans P.as_sum_support_C_mul_X_pow.symm
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow, Nat.cast_add, Nat.cast_one]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [← mul_assoc, ← map_mul Polynomial.C, div_mul_cancel₀ _ hk, Nat.add_sub_cancel]

/-- Explicit triple of polynomial first integrals `(I₀, I₁, I₂)` for the reduced 4D system
`nilpotent4DG P₁ P₂ P₃`. -/
@[nolint defsWithUnderscore]
noncomputable def nilpotent4DGFirstIntegrals (P₁ P₂ P₃ : Polynomial ℝ) :
    Fin 3 → MvPolynomial (Fin 4) ℝ :=
  let d₁ := P₁.natDegree
  let P₂Int := polyInt P₂
  let I₀ : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 3
  let I₁ : MvPolynomial (Fin 4) ℝ :=
    Polynomial.aeval (MvPolynomial.X 3) P₃ * MvPolynomial.X 1 -
      Polynomial.aeval (MvPolynomial.X 2) P₂Int
  let I₂ : MvPolynomial (Fin 4) ℝ :=
    Polynomial.aeval (MvPolynomial.X 3) P₃ ^ (d₁ + 1) * MvPolynomial.X 0 -
      ∑ j ∈ Finset.range (d₁ + 1),
        MvPolynomial.C (P₁.coeff j) * Polynomial.aeval (MvPolynomial.X 3) P₃ ^ (d₁ - j) *
          ∑ m ∈ Finset.range (j + 1),
            MvPolynomial.C (Nat.choose j m : ℝ) * I₁ ^ (j - m) *
              Polynomial.aeval (MvPolynomial.X 2) (polyInt (P₂Int ^ m))
  ![I₀, I₁, I₂]

private lemma partialDeriv_coord_add_affine (j k : Fin 4) (a b : ℝ) (x : Fin 4 → ℝ) :
    partialDeriv j (fun y : Fin 4 → ℝ ↦ y k + (a + b * y 0)) x =
      (if j = k then 1 else 0) + (if j = 0 then b else 0) := by
  have hlin : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ b * y 0) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) 0 x).differentiableAt.const_mul b
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ a + b * y 0) x :=
    (differentiableAt_const a).add hlin
  rw [partialDeriv_add j (hasFDerivAt_apply (𝕜 := ℝ) k x).differentiableAt hdiff,
    partialDeriv_add j (differentiableAt_const a) hlin, partialDeriv_const, zero_add,
    partialDeriv_const_mul, partialDeriv_coord_eq k j x, partialDeriv_coord_eq 0 j x]
  split_ifs <;> ring

private noncomputable def nilpotent4DPhiMat (d₂ d₃ b₁ b₂ b₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if j = 0 then (if i = 1 then b₁ else if i = 2 then b₂ / d₂ else b₃ / d₃)
    else 0

private lemma nilpotent4DPhi_coord_affine (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    (fun y : Fin 4 → ℝ ↦ nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ y 2) =
      (fun y ↦ y 2 + (a₂ / d₂ + (b₂ / d₂) * y 0)) ∧
    (fun y : Fin 4 → ℝ ↦ nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ y 3) =
      (fun y ↦ y 3 + (a₃ / d₃ + (b₃ / d₃) * y 0)) :=
  ⟨funext fun y ↦ by simp [nilpotent4DPhi]; ring,
   funext fun y ↦ by simp [nilpotent4DPhi]; ring⟩

private lemma nilpotent4DPhi_jacobian_eq (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (x : Fin 4 → ℝ) :
    coordJacobianMatrix (nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃) x =
      nilpotent4DPhiMat d₂ d₃ b₁ b₂ b₃ := by
  obtain ⟨h2, h3⟩ := nilpotent4DPhi_coord_affine d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃
  ext i j
  rw [coordJacobianMatrix_apply]
  fin_cases i
  · change partialDeriv j (fun y : Fin 4 → ℝ ↦ y 0) x = _
    rw [partialDeriv_coord_eq]; fin_cases j <;> simp [nilpotent4DPhiMat]
  · change partialDeriv j (fun y : Fin 4 → ℝ ↦ y 1 + (a₁ + b₁ * y 0)) x = _
    rw [partialDeriv_coord_add_affine]; fin_cases j <;> simp [nilpotent4DPhiMat]
  · change partialDeriv j (fun y : Fin 4 → ℝ ↦ nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ y 2) x = _
    rw [h2, partialDeriv_coord_add_affine]; fin_cases j <;> simp [nilpotent4DPhiMat]
  · change partialDeriv j (fun y : Fin 4 → ℝ ↦ nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ y 3) x = _
    rw [h3, partialDeriv_coord_add_affine]; fin_cases j <;> simp [nilpotent4DPhiMat]

private lemma nilpotent4DPhiMat_mul_inv (d₂ d₃ b₁ b₂ b₃ : ℝ) :
    nilpotent4DPhiMat d₂ d₃ b₁ b₂ b₃ * nilpotent4DPhiMat d₂ d₃ (-b₁) (-b₂) (-b₃) = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [nilpotent4DPhiMat, Fin.sum_univ_four, neg_div]

/-- Determinant of the Jacobian matrix of `nilpotent4DPhi` equals `1`. -/
theorem det_coordJacobianMatrix_nilpotent4DPhi (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (x : Fin 4 → ℝ) :
    (coordJacobianMatrix (nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃) x).det = 1 := by
  rw [nilpotent4DPhi_jacobian_eq]
  have hlower : (nilpotent4DPhiMat d₂ d₃ b₁ b₂ b₃).IsLowerTriangular := fun i j hij ↦ by
    have hne : i ≠ j := Fin.ne_of_lt hij
    have hj0 : j ≠ 0 := fun h ↦ by subst h; exact (Fin.not_lt_zero i) hij
    simp [nilpotent4DPhiMat, hne, hj0]
  rw [Matrix.det_of_isLowerTriangular _ hlower]; simp [nilpotent4DPhiMat]

private lemma adjugate_nilpotent4DPhiMat (d₂ d₃ b₁ b₂ b₃ : ℝ) :
    (nilpotent4DPhiMat d₂ d₃ b₁ b₂ b₃).adjugate = nilpotent4DPhiMat d₂ d₃ (-b₁) (-b₂) (-b₃) := by
  let A := nilpotent4DPhiMat d₂ d₃ b₁ b₂ b₃
  let B := nilpotent4DPhiMat d₂ d₃ (-b₁) (-b₂) (-b₃)
  have hdet : A.det = 1 := by
    simpa [nilpotent4DPhi_jacobian_eq] using
      det_coordJacobianMatrix_nilpotent4DPhi d₂ d₃ 0 b₁ 0 b₂ 0 b₃ 0
  calc A.adjugate
      = (A.adjugate * A) * A.adjugate := by
        rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
    _ = A.adjugate * (A * B) := by
        rw [Matrix.mul_assoc, Matrix.mul_adjugate, hdet, one_smul, nilpotent4DPhiMat_mul_inv]
    _ = B := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]

/-- Exact adjugate identity producing the 4D nilpotent system `nilpotent4DField`. -/
theorem adjugate_coordJacobianMatrix_nilpotent4DPhi_mulVec
    (P₁ P₂ P₃ : Polynomial ℝ) (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (x : Fin 4 → ℝ) :
    (coordJacobianMatrix (nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃) x).adjugate *ᵥ
        nilpotent4DG P₁ P₂ P₃ (nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ x) =
      nilpotent4DField P₁ P₂ P₃ d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ x := by
  rw [nilpotent4DPhi_jacobian_eq, adjugate_nilpotent4DPhiMat]
  ext i; fin_cases i <;>
    simp [nilpotent4DPhiMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, nilpotent4DG,
      nilpotent4DPhi, nilpotent4DField, neg_div] <;> ring

private lemma analyticOnNhd_nilpotent4DPhi (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    AnalyticOnNhd ℝ (nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃) Set.univ := by
  obtain ⟨h2, h3⟩ := nilpotent4DPhi_coord_affine d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃
  intro x _
  have haff (k : Fin 4) (c₁ c₂ : ℝ) :
      AnalyticAt ℝ (fun y : Fin 4 → ℝ ↦ y k + (c₁ + c₂ * y 0)) x :=
    (analyticAt_coord k x).add (analyticAt_const.add (analyticAt_const.mul (analyticAt_coord 0 x)))
  refine AnalyticAt.pi fun i ↦ ?_
  fin_cases i
  · exact analyticAt_coord 0 x
  · exact haff 1 a₁ b₁
  · change AnalyticAt ℝ (fun y ↦ nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ y 2) x
    rw [h2]; exact haff 2 (a₂ / d₂) (b₂ / d₂)
  · change AnalyticAt ℝ (fun y ↦ nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ y 3) x
    rw [h3]; exact haff 3 (a₃ / d₃) (b₃ / d₃)

/-- `nilpotent4DPhi` preserves dimension on `Set.univ`. -/
theorem preservesDimensionOn_nilpotent4DPhi (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    PreservesDimensionOn (nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃) Set.univ := by
  have hPhi : ContDiffOn ℝ 1 (nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃) Set.univ :=
    ((analyticOnNhd_nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃).contDiffOn
      isOpen_univ.uniqueDiffOn).of_le le_top
  exact preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero le_rfl hPhi
    (isFullMeasureOpenOn_self isOpen_univ) fun x _ ↦ by
      rw [det_coordJacobianMatrix_nilpotent4DPhi]; exact one_ne_zero

/-- The Jacobian matrix of `nilpotent4DField` is nilpotent of index at most `4` at every point
`x : Fin 4 → ℝ`. -/
theorem nilpotent4DField_jacobian_nilpotent (P₁ P₂ P₃ : Polynomial ℝ)
    (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (x : Fin 4 → ℝ) :
    (coordJacobianMatrix (nilpotent4DField P₁ P₂ P₃ d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃) x) ^ 4 = 0 := by
  let Φ := nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃
  let G := nilpotent4DG P₁ P₂ P₃
  let F := nilpotent4DField P₁ P₂ P₃ d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃
  let A := nilpotent4DPhiMat d₂ d₃ b₁ b₂ b₃
  let B := nilpotent4DPhiMat d₂ d₃ (-b₁) (-b₂) (-b₃)
  let DG := coordJacobianMatrix G (Φ x)
  have hF_eq : ∀ y, F y = B *ᵥ G (Φ y) := fun y ↦ by
    dsimp [F, B, G, Φ]
    rw [← adjugate_coordJacobianMatrix_nilpotent4DPhi_mulVec, nilpotent4DPhi_jacobian_eq,
      adjugate_nilpotent4DPhiMat]
  have hΦ_diff : DifferentiableAt ℝ Φ x :=
    (analyticOnNhd_nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ x (mem_univ x)).differentiableAt
  have hpoly_diff : ∀ (P : Polynomial ℝ) (m : Fin 4) (u : Fin 4 → ℝ),
      DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ P.eval (y m)) u := fun P m u ↦
    P.differentiable.differentiableAt.comp u (hasFDerivAt_apply (𝕜 := ℝ) m u).differentiableAt
  have hG_diff : ∀ k : Fin 4, DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ G u k) (Φ x) := fun k ↦ by
    fin_cases k
    · exact hpoly_diff P₁ 1 (Φ x)
    · exact hpoly_diff P₂ 2 (Φ x)
    · exact hpoly_diff P₃ 3 (Φ x)
    · exact differentiableAt_const 0
  have hJ : coordJacobianMatrix F x = B * DG * A := by
    ext i j
    rw [Matrix.mul_assoc, coordJacobianMatrix_apply, Matrix.mul_apply]
    have hFi : (fun y ↦ F y i) = fun y ↦ ∑ k : Fin 4, B i k * G (Φ y) k := by
      ext y; rw [hF_eq y, Matrix.mulVec, dotProduct]
    have hterm_diff : ∀ k ∈ Finset.univ,
        DifferentiableAt ℝ (fun y ↦ B i k * G (Φ y) k) x := fun k _ ↦
      ((hG_diff k).comp x hΦ_diff).const_mul (B i k)
    rw [hFi, partialDeriv_finset_sum Finset.univ j hterm_diff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialDeriv_const_mul, Matrix.mul_apply]
    dsimp only [DG, A]
    rw [← nilpotent4DPhi_jacobian_eq d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ x]
    exact congrArg (B i k * ·) (partialDeriv_comp_vec (hG_diff k) hΦ_diff j)
  have hpoly : ∀ (P : Polynomial ℝ) (m j : Fin 4), j ≠ m →
      partialDeriv j (fun u : Fin 4 → ℝ ↦ P.eval (u m)) (Φ x) = 0 := fun P m j hjm ↦ by
    rw [show (fun u : Fin 4 → ℝ ↦ P.eval (u m)) = P.eval ∘ (fun u ↦ u m) from rfl,
      partialDeriv_comp_real j P.differentiable.differentiableAt
        (hasFDerivAt_apply (𝕜 := ℝ) m (Φ x)).differentiableAt,
      partialDeriv_coord_of_ne hjm, mul_zero]
  have hDG : ∀ i j : Fin 4, i.val + 1 ≠ j.val → DG i j = 0 := fun i j hij ↦ by
    dsimp only [DG]; rw [coordJacobianMatrix_apply]
    fin_cases i
    · exact hpoly P₁ 1 j (fun h ↦ hij (by subst h; rfl))
    · exact hpoly P₂ 2 j (fun h ↦ hij (by subst h; rfl))
    · exact hpoly P₃ 3 j (fun h ↦ hij (by subst h; rfl))
    · exact partialDeriv_const j 0 (Φ x)
  have hDG_pow : ∀ (r : ℕ) (i j : Fin 4), i.val + r ≠ j.val → (DG ^ r) i j = 0 := fun r ↦ by
    induction r with
    | zero =>
      intro i j hij
      simp only [pow_zero, Matrix.one_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (by subst h; rfl) hij
    | succ r ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k.val + 1 = j.val
      · rw [ih i k (by omega), zero_mul]
      · rw [hDG k j hkj, mul_zero]
  have hDG4 : DG ^ 4 = 0 := by ext i j; exact hDG_pow 4 i j (by omega)
  have hAB : A * B = 1 := nilpotent4DPhiMat_mul_inv d₂ d₃ b₁ b₂ b₃
  have hconj_pow : ∀ r : ℕ, (B * DG * A) ^ (r + 1) = B * DG ^ (r + 1) * A := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ih]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A B, hAB, Matrix.one_mul, pow_succ DG (r + 1)]
      simp only [Matrix.mul_assoc]
  rw [hJ, hconj_pow 3, hDG4, Matrix.mul_zero, Matrix.zero_mul]

private lemma derivation_aeval_polynomial {A : Type*} [CommRing A] [Algebra ℝ A]
    (D : Derivation ℝ A A) (f : A) (Q : Polynomial ℝ) :
    D (Polynomial.aeval f Q) = Polynomial.aeval f Q.derivative * D f := by
  induction Q using Polynomial.induction_on with
  | C a => simp [Polynomial.aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, ih, Polynomial.aeval_X,
      Polynomial.derivative_mul (f := Polynomial.C a * Polynomial.X ^ n) (g := Polynomial.X),
      Polynomial.derivative_X, mul_one, map_add, map_mul (Polynomial.aeval f) _ Polynomial.X,
      Polynomial.aeval_X, smul_eq_mul]
    ring

private lemma eval_aeval_X {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (Q : Polynomial ℝ) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i) Q) = Q.eval (x i) := by
  induction Q using Polynomial.induction_on with
  | C a => simp [Polynomial.aeval_C]
  | add p q hp hq => simp [hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, MvPolynomial.eval_mul, ih,
      MvPolynomial.eval_X]; simp

private lemma pderiv_aeval_X_of_ne {n : ℕ} {i j : Fin n} (hij : j ≠ i) (Q : Polynomial ℝ) :
    MvPolynomial.pderiv (R := ℝ) i (Polynomial.aeval (MvPolynomial.X (R := ℝ) j) Q) = 0 := by
  rw [derivation_aeval_polynomial (MvPolynomial.pderiv (R := ℝ) i),
    MvPolynomial.pderiv_X_of_ne hij, mul_zero]

private lemma derivation_mvC {n : ℕ} (D : Derivation ℝ (MvPolynomial (Fin n) ℝ)
    (MvPolynomial (Fin n) ℝ)) (r : ℝ) : D (MvPolynomial.C r) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]; exact D.map_algebraMap r

private lemma nilpotent4DG_firstIntegrals_deriv_zero (P₁ P₂ P₃ : Polynomial ℝ) :
    let v : Fin 4 → MvPolynomial (Fin 4) ℝ :=
      ![Polynomial.aeval (MvPolynomial.X 1) P₁, Polynomial.aeval (MvPolynomial.X 2) P₂,
        Polynomial.aeval (MvPolynomial.X 3) P₃, 0]
    let D := MvPolynomial.mkDerivation ℝ v
    ∀ j : Fin 3, D (nilpotent4DGFirstIntegrals P₁ P₂ P₃ j) = 0 := by
  intro v D j
  have hD0 : D (MvPolynomial.X 0) = Polynomial.aeval (MvPolynomial.X 1) P₁ := by simp [D, v]
  have hD1 : D (MvPolynomial.X 1) = Polynomial.aeval (MvPolynomial.X 2) P₂ := by simp [D, v]
  have hD2 : D (MvPolynomial.X 2) = Polynomial.aeval (MvPolynomial.X 3) P₃ := by simp [D, v]
  have hD3 : D (MvPolynomial.X 3) = 0 := by simp [D, v]
  have hDP3 : D (Polynomial.aeval (MvPolynomial.X 3) P₃) = 0 := by
    rw [derivation_aeval_polynomial, hD3, mul_zero]
  set P₂Int := polyInt P₂
  set I₁ : MvPolynomial (Fin 4) ℝ :=
    Polynomial.aeval (MvPolynomial.X 3) P₃ * MvPolynomial.X 1 -
      Polynomial.aeval (MvPolynomial.X 2) P₂Int
  have hDI₁ : D I₁ = 0 := by
    dsimp [I₁]
    rw [map_sub, Derivation.leibniz, hDP3, smul_zero, add_zero, smul_eq_mul, hD1,
      derivation_aeval_polynomial, hD2, derivative_polyInt, mul_comm]
    exact sub_self _
  fin_cases j
  · simpa [nilpotent4DGFirstIntegrals] using hD3
  · exact hDI₁
  · dsimp [nilpotent4DGFirstIntegrals]
    have hDP3_pow : ∀ r : ℕ, D (Polynomial.aeval (MvPolynomial.X 3) P₃ ^ r) = 0 := fun r ↦ by
      rw [D.leibniz_pow, hDP3, smul_zero, smul_zero]
    have hDI₁_pow : ∀ r : ℕ, D (I₁ ^ r) = 0 := fun r ↦ by
      rw [D.leibniz_pow, hDI₁, smul_zero, smul_zero]
    rw [map_sub, Derivation.leibniz, hDP3_pow, smul_zero, add_zero, smul_eq_mul, hD0, sub_eq_zero,
      map_sum]
    symm
    trans ∑ k ∈ Finset.range (P₁.natDegree + 1),
        (MvPolynomial.C (P₁.coeff k) : MvPolynomial (Fin 4) ℝ) *
          Polynomial.aeval (MvPolynomial.X 3) P₃ ^ (P₁.natDegree + 1) * MvPolynomial.X 1 ^ k
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ P₁.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hDI₁_pow' : ∀ r : ℕ,
          D ((Polynomial.aeval (MvPolynomial.X 3) P₃ * MvPolynomial.X 1 -
            Polynomial.aeval (MvPolynomial.X 2) (polyInt P₂)) ^ r) = 0 := hDI₁_pow
      simp only [Derivation.leibniz, derivation_mvC, hDP3_pow, hDI₁_pow', mul_zero, add_zero,
        smul_eq_mul, map_sum, derivation_aeval_polynomial, hD2, derivative_polyInt]
      have hinner :
          ∑ m ∈ Finset.range (k + 1),
              MvPolynomial.C (Nat.choose k m : ℝ) * I₁ ^ (k - m) *
                (Polynomial.aeval (MvPolynomial.X 2) (polyInt P₂ ^ m) *
                  Polynomial.aeval (MvPolynomial.X 3) P₃) =
            Polynomial.aeval (MvPolynomial.X 3) P₃ *
              (I₁ + Polynomial.aeval (MvPolynomial.X 2) (polyInt P₂)) ^ k := by
        rw [add_pow, Finset.mul_sum, ← Finset.sum_flip]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [Nat.sub_sub_self hmk, Nat.choose_symm hmk, map_pow,
          ← map_natCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 4) ℝ) (Nat.choose k m)]
        ring
      have hsum_I₁ : I₁ + Polynomial.aeval (MvPolynomial.X 2) (polyInt P₂) =
          Polynomial.aeval (MvPolynomial.X 3) P₃ * MvPolynomial.X 1 := by dsimp [I₁]; ring
      have hexp :
          Polynomial.aeval (MvPolynomial.X (R := ℝ) (3 : Fin 4)) P₃ ^ (P₁.natDegree - k) *
              Polynomial.aeval (MvPolynomial.X (R := ℝ) (3 : Fin 4)) P₃ *
              Polynomial.aeval (MvPolynomial.X (R := ℝ) (3 : Fin 4)) P₃ ^ k =
            Polynomial.aeval (MvPolynomial.X (R := ℝ) (3 : Fin 4)) P₃ ^ (P₁.natDegree + 1) := by
        rw [← pow_succ, ← pow_add, show P₁.natDegree - k + 1 + k = P₁.natDegree + 1 by omega]
      have hre : ∀ a b c d e : MvPolynomial (Fin 4) ℝ,
          a * b * (c * (d * e)) = a * (b * c * d) * e := fun _ _ _ _ _ ↦ by ring
      dsimp only [I₁, P₂Int] at hinner hsum_I₁
      rw [hinner, hsum_I₁, mul_pow, hre, hexp]
    · symm
      conv_lhs => enter [2]; rw [P₁.as_sum_range_C_mul_X_pow]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Polynomial complete integrability of the reduced 4D system `nilpotent4DG P₁ P₂ P₃` on
`Set.univ`, witnessed explicitly by `nilpotent4DGFirstIntegrals P₁ P₂ P₃`. -/
theorem isPolynomiallyFirstIntegralOn_nilpotent4DG (P₁ P₂ P₃ : Polynomial ℝ)
    (hP₃ : P₃.natDegree ≠ 0) :
    (∀ j : Fin 3,
      IsPolynomiallyFirstIntegralOn (nilpotent4DG P₁ P₂ P₃)
        (nilpotent4DGFirstIntegrals P₁ P₂ P₃ j) Set.univ) ∧
      IsFunctionallyIndependentOn
        (fun j u ↦ MvPolynomial.eval u (nilpotent4DGFirstIntegrals P₁ P₂ P₃ j)) Set.univ := by
  have hP₃_ne : P₃ ≠ 0 := fun h ↦ hP₃ (by simp [h])
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, P₃.eval s₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP₃_ne (Polynomial.funext fun s ↦ by simpa using hall s)
  let f : (Fin 4 → ℝ) → ℝ := fun u ↦ P₃.eval (u 3)
  have hf_an : AnalyticOnNhd ℝ f Set.univ := fun u _ ↦ by
    have heq : (fun y : Fin 4 → ℝ ↦ Polynomial.aeval (y 3) P₃) = f := funext fun y ↦
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (y 3) P₃
    exact heq ▸ (analyticAt_coord 3 u).aeval_polynomial P₃
  have hW : IsFullMeasureOpenOn {u : Fin 4 → ℝ | P₃.eval (u 3) ≠ 0} Set.univ :=
    isFullMeasureOpenOn_ne_zero_of_analyticOnNhd hf_an ⟨fun _ ↦ s₀, hs₀⟩
  have hind : IsFunctionallyIndependentOn
      (fun j u ↦ MvPolynomial.eval u (nilpotent4DGFirstIntegrals P₁ P₂ P₃ j)) Set.univ := by
    rw [isFunctionallyIndependentOn_pi_iff]
    refine ⟨{u : Fin 4 → ℝ | P₃.eval (u 3) ≠ 0}, hW, fun u hu ↦ ?_⟩
    have hu3 : P₃.eval (u 3) ≠ 0 := hu
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let I₁P : MvPolynomial (Fin 4) ℝ :=
      Polynomial.aeval (MvPolynomial.X 3) P₃ * MvPolynomial.X 1 -
        Polynomial.aeval (MvPolynomial.X 2) (polyInt P₂)
    have h0_k : ∀ k : Fin 4,
        partialDeriv k (fun y ↦ MvPolynomial.eval y (nilpotent4DGFirstIntegrals P₁ P₂ P₃ 0)) u =
          if k = 3 then 1 else 0 := fun k ↦ by
      rw [partialDeriv_mvPolynomial_eval]
      change MvPolynomial.eval u (MvPolynomial.pderiv k (MvPolynomial.X 3)) = _
      fin_cases k <;> simp
    have hp0_P3 : MvPolynomial.pderiv (R := ℝ) (0 : Fin 4)
        (Polynomial.aeval (MvPolynomial.X (R := ℝ) (3 : Fin 4)) P₃) = 0 :=
      pderiv_aeval_X_of_ne (by decide : (3 : Fin 4) ≠ 0) P₃
    have hp0_I1 : MvPolynomial.pderiv 0 I₁P = 0 := by
      dsimp only [I₁P]
      rw [map_sub, MvPolynomial.pderiv_mul, hp0_P3,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 0),
        pderiv_aeval_X_of_ne (by decide : (2 : Fin 4) ≠ 0)]; simp
    have h1_0 : partialDeriv 0
        (fun y ↦ MvPolynomial.eval y (nilpotent4DGFirstIntegrals P₁ P₂ P₃ 1)) u = 0 := by
      rw [partialDeriv_mvPolynomial_eval]
      change MvPolynomial.eval u (MvPolynomial.pderiv 0 I₁P) = 0; rw [hp0_I1, map_zero]
    have h1_1 : partialDeriv 1
        (fun y ↦ MvPolynomial.eval y (nilpotent4DGFirstIntegrals P₁ P₂ P₃ 1)) u =
        P₃.eval (u 3) := by
      rw [partialDeriv_mvPolynomial_eval]
      change MvPolynomial.eval u (MvPolynomial.pderiv 1 I₁P) = P₃.eval (u 3)
      dsimp only [I₁P]
      rw [map_sub, MvPolynomial.pderiv_mul, pderiv_aeval_X_of_ne (by decide : (3 : Fin 4) ≠ 1),
        pderiv_aeval_X_of_ne (by decide : (2 : Fin 4) ≠ 1), MvPolynomial.pderiv_X_self]
      simp [eval_aeval_X]
    have hp0_P3_pow : ∀ r : ℕ, MvPolynomial.pderiv (R := ℝ) (0 : Fin 4)
        (Polynomial.aeval (MvPolynomial.X (R := ℝ) (3 : Fin 4)) P₃ ^ r) = 0 := fun r ↦ by
      rw [MvPolynomial.pderiv_pow, hp0_P3, mul_zero]
    have h2_0 : partialDeriv 0
        (fun y ↦ MvPolynomial.eval y (nilpotent4DGFirstIntegrals P₁ P₂ P₃ 2)) u =
        P₃.eval (u 3) ^ (P₁.natDegree + 1) := by
      rw [partialDeriv_mvPolynomial_eval]
      dsimp [nilpotent4DGFirstIntegrals]
      rw [map_sub, map_sum, Finset.sum_eq_zero fun k _ ↦ ?_, sub_zero,
        MvPolynomial.pderiv_mul, hp0_P3_pow, MvPolynomial.pderiv_X_self]
      · simp [eval_aeval_X]
      · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, hp0_P3_pow,
          map_sum]
        simp only [zero_mul, mul_zero, add_zero]
        rw [Finset.sum_eq_zero fun m _ ↦ ?_, mul_zero, add_zero]
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_pow, hp0_I1, pderiv_aeval_X_of_ne (by decide : (2 : Fin 4) ≠ 0)]
        simp
    have hcol : ∀ m : Fin 4,
        c 0 * partialDeriv m
            (fun y ↦ MvPolynomial.eval y (nilpotent4DGFirstIntegrals P₁ P₂ P₃ 0)) u +
          c 1 * partialDeriv m
            (fun y ↦ MvPolynomial.eval y (nilpotent4DGFirstIntegrals P₁ P₂ P₃ 1)) u +
          c 2 * partialDeriv m
            (fun y ↦ MvPolynomial.eval y (nilpotent4DGFirstIntegrals P₁ P₂ P₃ 2)) u = 0 :=
      fun m ↦ by
        simpa [Finset.sum_apply, Fin.sum_univ_three, grad_apply, add_assoc] using congrFun hc m
    have hc2_eq : c 2 = 0 := by
      have h := hcol 0; rw [h0_k 0, h1_0, h2_0] at h
      have hc0 : c 2 * P₃.eval (u 3) ^ (P₁.natDegree + 1) = 0 := by simpa using h
      exact (mul_eq_zero.mp hc0).resolve_right (pow_ne_zero _ hu3)
    have hc1_eq : c 1 = 0 := by
      have h := hcol 1; rw [h0_k 1, h1_1, hc2_eq] at h
      have hc1 : c 1 * P₃.eval (u 3) = 0 := by simpa using h
      exact (mul_eq_zero.mp hc1).resolve_right hu3
    have hc0_eq : c 0 = 0 := by
      have h := hcol 3; rw [h0_k 3, hc1_eq, hc2_eq] at h; simpa using h
    intro j; fin_cases j <;> assumption
  refine ⟨fun j ↦ ?_, hind⟩
  rw [isPolynomiallyFirstIntegralOn_iff_grad]
  refine ⟨hind.isLocallyNonconstantOn isOpen_univ j, fun u _ ↦ ?_⟩
  have hderiv := nilpotent4DG_firstIntegrals_deriv_zero P₁ P₂ P₃ j
  have hG_eq :
      (fun i : Fin 4 ↦ MvPolynomial.eval u
          (![Polynomial.aeval (MvPolynomial.X 1) P₁, Polynomial.aeval (MvPolynomial.X 2) P₂,
            Polynomial.aeval (MvPolynomial.X 3) P₃, 0] i)) = nilpotent4DG P₁ P₂ P₃ u :=
    funext fun i ↦ by fin_cases i <;> simp [nilpotent4DG, eval_aeval_X]
  rw [← hG_eq]
  exact dotProduct_grad_mvPolynomial_eval_eq_zero _ _ hderiv u

/-- Polynomial complete integrability of `nilpotent4DG P₁ P₂ P₃` on `Set.univ`. -/
theorem isPolynomiallyCompletelyIntegrableOn_nilpotent4DG (P₁ P₂ P₃ : Polynomial ℝ)
    (hP₃ : P₃.natDegree ≠ 0) :
    IsPolynomiallyCompletelyIntegrableOn (nilpotent4DG P₁ P₂ P₃) Set.univ := by
  rw [isPolynomiallyCompletelyIntegrableOn_iff]
  exact ⟨nilpotent4DGFirstIntegrals P₁ P₂ P₃,
    isPolynomiallyFirstIntegralOn_nilpotent4DG P₁ P₂ P₃ hP₃⟩

private noncomputable def nilpotent4DPhiMvPoly (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    Fin 4 → MvPolynomial (Fin 4) ℝ :=
  ![MvPolynomial.X 0,
    MvPolynomial.X 1 + MvPolynomial.C a₁ + MvPolynomial.C b₁ * MvPolynomial.X 0,
    MvPolynomial.X 2 + MvPolynomial.C (a₂ / d₂) + MvPolynomial.C (b₂ / d₂) * MvPolynomial.X 0,
    MvPolynomial.X 3 + MvPolynomial.C (a₃ / d₃) + MvPolynomial.C (b₃ / d₃) * MvPolynomial.X 0]

private lemma eval_bind₁_nilpotent4DPhi (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (p : MvPolynomial (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ (nilpotent4DPhiMvPoly d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃) p) =
      MvPolynomial.eval (nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ x) p := by
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) x
      (MvPolynomial.bind₁ (nilpotent4DPhiMvPoly d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃) p) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  refine congrArg (fun f : Fin 4 → ℝ ↦ MvPolynomial.eval f p) ?_
  ext i; fin_cases i <;> simp [nilpotent4DPhiMvPoly, nilpotent4DPhi] <;> ring

/-- Global polynomial complete integrability of `nilpotent4DField` on `Set.univ` whenever
`P₃.natDegree ≠ 0`. -/
theorem isPolynomiallyCompletelyIntegrableOn_nilpotent4DField
    (P₁ P₂ P₃ : Polynomial ℝ) (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (hP₃ : P₃.natDegree ≠ 0) :
    IsPolynomiallyCompletelyIntegrableOn
      (nilpotent4DField P₁ P₂ P₃ d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃) Set.univ := by
  obtain ⟨hIfi, hIind⟩ := isPolynomiallyFirstIntegralOn_nilpotent4DG P₁ P₂ P₃ hP₃
  let H : Fin 3 → MvPolynomial (Fin 4) ℝ := fun j ↦
    MvPolynomial.bind₁ (nilpotent4DPhiMvPoly d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃)
      (nilpotent4DGFirstIntegrals P₁ P₂ P₃ j)
  have hcomp : ∀ j : Fin 3,
      (fun x : Fin 4 → ℝ ↦ MvPolynomial.eval x (H j)) =
        (fun u ↦ MvPolynomial.eval u (nilpotent4DGFirstIntegrals P₁ P₂ P₃ j)) ∘
          nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ := fun j ↦ by
    ext x; exact eval_bind₁_nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ _ x
  have hres := isFirstIntegralOn_family_and_functionallyIndependentOn_comp_adjugate_analytic
    (R := fun _ ↦ (1 : ℝ)) isOpen_univ isOpen_univ (fun j ↦ (hIfi j).isFirstIntegralOn le_top)
    hIind (analyticOnNhd_nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃)
    (preservesDimensionOn_nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃)
    (mapsTo_univ _ _) fun x _ ↦ by
      rw [one_smul, adjugate_coordJacobianMatrix_nilpotent4DPhi_mulVec]
  rw [isPolynomiallyCompletelyIntegrableOn_iff]
  refine ⟨H, fun j ↦ ?_, ?_⟩
  · rw [isPolynomiallyFirstIntegralOn_iff, hcomp j]; exact hres.1 j
  · rw [show (fun j x ↦ MvPolynomial.eval x (H j)) =
      fun j ↦ (fun u ↦ MvPolynomial.eval u (nilpotent4DGFirstIntegrals P₁ P₂ P₃ j)) ∘
        nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ from funext hcomp]
    exact hres.2

/-- Specialization of `isPolynomiallyCompletelyIntegrableOn_nilpotent4DField` with nonvanishing
reduced field at `0`: `P₁(0)² + P₂(0)² + P₃(0)² ≠ 0` and `P₃.natDegree ≠ 0`. -/
theorem isPolynomiallyCompletelyIntegrableOn_nilpotent4DField_of_zero_ne_zero
    (P₁ P₂ P₃ : Polynomial ℝ) (d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hP₃ : P₃.natDegree ≠ 0)
    (hG0 : P₁.eval 0 ^ 2 + P₂.eval 0 ^ 2 + P₃.eval 0 ^ 2 ≠ 0) :
    nilpotent4DG P₁ P₂ P₃ 0 ≠ 0 ∧
      IsPolynomiallyCompletelyIntegrableOn
        (nilpotent4DField P₁ P₂ P₃ d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃) Set.univ := by
  refine ⟨fun h ↦ ?_,
    isPolynomiallyCompletelyIntegrableOn_nilpotent4DField P₁ P₂ P₃ d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ hP₃⟩
  have h0 : P₁.eval 0 = 0 := by simpa [nilpotent4DG] using congrFun h 0
  have h1 : P₂.eval 0 = 0 := by simpa [nilpotent4DG] using congrFun h 1
  have h2 : P₃.eval 0 = 0 := by simpa [nilpotent4DG] using congrFun h 2
  exact hG0 (by simp [h0, h1, h2])

/-- Clarification for `Φ(0)` in Example 16: `nilpotent4DPhi` vanishes at `0` when
`a₁ = a₂ = a₃ = 0`. -/
theorem nilpotent4DPhi_zero_eq_zero (d₂ d₃ b₁ b₂ b₃ : ℝ) :
    nilpotent4DPhi d₂ d₃ 0 b₁ 0 b₂ 0 b₃ 0 = 0 := by
  ext i; fin_cases i <;> simp [nilpotent4DPhi]

/-- Clarification for `Φ(0)` in Example 16: when `d₂ ≠ 0`, `d₃ ≠ 0`, and at least one constant
offset `a₁, a₂, a₃` is nonzero, `nilpotent4DPhi ... 0 ≠ 0`. -/
theorem nilpotent4DPhi_zero_ne_zero {d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0) (ha : a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0) :
    nilpotent4DPhi d₂ d₃ a₁ b₁ a₂ b₂ a₃ b₃ 0 ≠ 0 := by
  intro h
  rcases ha with ha₁ | ha₂ | ha₃
  · exact ha₁ (by simpa [nilpotent4DPhi] using congrFun h 1)
  · have h2 : a₂ / d₂ = 0 := by simpa [nilpotent4DPhi] using congrFun h 2
    exact ha₂ ((div_eq_zero_iff.mp h2).resolve_right hd₂)
  · have h3 : a₃ / d₃ = 0 := by simpa [nilpotent4DPhi] using congrFun h 3
    exact ha₃ ((div_eq_zero_iff.mp h3).resolve_right hd₃)

end Example16

/-! ### Example 17: `n`-dimensional family of Kolmogorov systems -/

section Example17

/-- Map `Φ(x) = (x₀, x₀ x₁, x₁ x₂, ..., x_{n-2} x_{n-1})` for the `n`-dimensional Kolmogorov
family. -/
@[nolint defsWithUnderscore] def kolmogorovFamilyPhi (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if h : i.val = 0 then x i else x ⟨i.val - 1, by omega⟩ * x i

/-- Sign-product factor `P_{ij} = (-1)^(i+j) (∏_{μ+1 < j} x_μ) (∏_{j < ν < n-1} x_ν)`. -/
@[nolint defsWithUnderscore] def kolmogorovFamilyP (n : ℕ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ((-1 : ℝ) ^ (i.val + j.val)) *
    (∏ μ ∈ Finset.univ.filter (fun μ : Fin n ↦ μ.val + 1 < j.val), x μ) *
    (∏ ν ∈ Finset.univ.filter (fun ν : Fin n ↦ j.val < ν.val ∧ ν.val + 1 < n), x ν)

/-- Closed-form adjugate matrix of `DΦ(x)` for the `n`-dimensional Kolmogorov family:
`0` for `i < j`, `xᵢ P_{ij}` for `j ≤ i` and `j + 1 < n`, and `P_{ij}` for `j + 1 = n` (`i = j`). -/
@[nolint defsWithUnderscore]
def kolmogorovFamilyAdj (n : ℕ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i < j then 0
    else if j.val + 1 < n then x i * kolmogorovFamilyP n x i j
    else kolmogorovFamilyP n x i j

/-- Reduced vector field `G̃(u) = (G₀(u), 1 + G₁(u), ..., 1 + G_{n-2}(u), 0)` for the
`n`-dimensional Kolmogorov family. -/
@[nolint defsWithUnderscore]
def kolmogorovFamilyG {n : ℕ} (G : Fin n → (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i.val + 1 < n then (if i.val = 0 then G i u else 1 + G i u) else 0

/-- Pulled-back `n`-dimensional Kolmogorov vector field `adj(DΦ(x)) *ᵥ G̃(Φ(x))`. -/
@[nolint defsWithUnderscore]
def kolmogorovFamilyField (n : ℕ) (G : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦
    x i * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ j.val + 1 < n),
      kolmogorovFamilyP n x i j * kolmogorovFamilyG G (kolmogorovFamilyPhi n x) j

private def kolmogorovMat {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if _ : i.val = 0 then (if j.val = 0 then 1 else 0)
    else if j.val + 1 = i.val then v i
    else if j = i then v ⟨i.val - 1, by omega⟩
    else 0

private def kolmogorovPPoly {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) (i j : Fin n) : R :=
  ((-1 : R) ^ (i.val + j.val)) *
    (∏ μ ∈ Finset.univ.filter (fun μ : Fin n ↦ μ.val + 1 < j.val), v μ) *
    (∏ ν ∈ Finset.univ.filter (fun ν : Fin n ↦ j.val < ν.val ∧ ν.val + 1 < n), v ν)

private def kolmogorovAdjPoly {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i < j then 0
    else if j.val + 1 < n then v i * kolmogorovPPoly n v i j
    else kolmogorovPPoly n v i j

private lemma coordJacobianMatrix_kolmogorovFamilyPhi_eq (n : ℕ) (x : Fin n → ℝ) :
    coordJacobianMatrix (kolmogorovFamilyPhi n) x = kolmogorovMat n x := by
  ext i j
  rw [coordJacobianMatrix_apply]
  by_cases hi0 : i.val = 0
  · have hfun : (fun y : Fin n → ℝ ↦ kolmogorovFamilyPhi n y i) = fun y ↦ y i := by
      ext y; simp [kolmogorovFamilyPhi, hi0]
    have hmat : kolmogorovMat n x i j = if j.val = 0 then 1 else 0 := by
      dsimp [kolmogorovMat]; simp [hi0]
    rw [hfun, hmat, partialDeriv_coord_eq]
    by_cases hj0 : j.val = 0
    · have hij : j = i := Fin.ext (hj0.trans hi0.symm)
      simp only [hi0, ↓reduceIte, hij]
    · have hij : j ≠ i := fun h ↦ hj0 (by rw [h, hi0])
      simp [hij, hj0]
  · let i' : Fin n := ⟨i.val - 1, by omega⟩
    have hfun : (fun y : Fin n → ℝ ↦ kolmogorovFamilyPhi n y i) = fun y ↦ y i' * y i := by
      ext y; simp [kolmogorovFamilyPhi, hi0, i']
    rw [hfun, partialDeriv_coord_mul]
    by_cases hji : j.val + 1 = i.val
    · have hji' : j = i' := Fin.ext (by dsimp [i']; omega)
      have hjne : j ≠ i := fun h ↦ by subst h; omega
      have hmat : kolmogorovMat n x i j = x i := by
        dsimp [kolmogorovMat]; simp [hi0, hji]
      rw [hmat, ite_eq_left_iff.mpr (fun h ↦ absurd hji' h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjne)]
      ring
    · have hjne' : j ≠ i' := fun h ↦ hji (by have hv := congrArg Fin.val h; dsimp [i'] at hv; omega)
      by_cases hji_eq : j = i
      · have hmat : kolmogorovMat n x i j = x i' := by
          dsimp [kolmogorovMat]; simp [hi0, hji_eq, i']
        rw [hmat, ite_eq_right_iff.mpr (fun h ↦ absurd h hjne'),
          ite_eq_left_iff.mpr (fun h ↦ absurd hji_eq h)]
        ring
      · have hmat : kolmogorovMat n x i j = 0 := by
          dsimp [kolmogorovMat]; simp [hi0, hji, hji_eq]
        rw [hmat, ite_eq_right_iff.mpr (fun h ↦ absurd h hjne'),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hji_eq)]
        ring

private lemma kolmogorovMat_isLowerTriangular {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) :
    (kolmogorovMat n v).IsLowerTriangular := by
  intro i j hij
  have hlt : i.val < j.val := hij
  have hne : j ≠ i := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
  dsimp [kolmogorovMat]
  by_cases hi0 : i.val = 0
  · have hj0 : j.val ≠ 0 := by omega
    simp [hi0, hj0]
  · have hji : j.val + 1 ≠ i.val := by omega
    simp [hi0, hji, hne]

private lemma kolmogorovMat_det {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) :
    (kolmogorovMat n v).det = ∏ k : Fin (n - 1), v ⟨k.val, by omega⟩ := by
  rw [Matrix.det_of_isLowerTriangular (kolmogorovMat n v) (kolmogorovMat_isLowerTriangular n v)]
  rcases n with _ | m
  · simp
  · rw [Fin.prod_univ_succ]
    have h0 : kolmogorovMat (m + 1) v 0 0 = 1 := by simp [kolmogorovMat]
    rw [h0, one_mul]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hkk : kolmogorovMat (m + 1) v k.succ k.succ = v ⟨k.val, by omega⟩ := by
      simp [kolmogorovMat]
    exact hkk

private lemma prod_filter_lt_sub_one {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) :
    (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val + 1 < n), v k) =
      ∏ k : Fin (n - 1), v ⟨k.val, by omega⟩ := by
  symm
  refine Finset.prod_bij (fun k _ ↦ ⟨k.val, by omega⟩) (fun k _ ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · exact Fin.ext (congrArg (Fin.val (n := n)) h)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma kolmogorovPPoly_pred_add {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R)
    {i j : Fin n} (hi : 0 < i.val) :
    kolmogorovPPoly n v ⟨i.val - 1, by omega⟩ j + kolmogorovPPoly n v i j = 0 := by
  dsimp [kolmogorovPPoly]
  have hexp : i.val + j.val = (i.val - 1 + j.val) + 1 := by omega
  rw [hexp, pow_succ, mul_neg_one]; ring

private lemma kolmogorovMat_mul_adjPoly {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) :
    kolmogorovMat n v * kolmogorovAdjPoly n v =
      (∏ k : Fin (n - 1), v ⟨k.val, by omega⟩) • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne), mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : i < k
    · rw [kolmogorovMat_isLowerTriangular n v hki, zero_mul]
    · have hkj : k < j := lt_of_le_of_lt (not_lt.mp hki) hij
      have hB : kolmogorovAdjPoly n v k j = 0 := by simp [kolmogorovAdjPoly, hkj]
      rw [hB, mul_zero]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, Finset.sum_eq_single i]
    · rw [← prod_filter_lt_sub_one n v]
      let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val + 1 < n)
      have hsign : (-1 : R) ^ (i.val + i.val) = 1 := by rw [← two_mul, pow_mul]; norm_num
      by_cases hi0 : i.val = 0
      · have hA : kolmogorovMat n v i i = 1 := by simp [kolmogorovMat, hi0]
        rw [hA, one_mul]
        have hleft : Finset.univ.filter (fun μ : Fin n ↦ μ.val + 1 < i.val) = ∅ := by
          ext μ; simp [hi0]
        by_cases hn1 : i.val + 1 < n
        · have hB : kolmogorovAdjPoly n v i i = v i * kolmogorovPPoly n v i i := by
            simp [kolmogorovAdjPoly, hn1]
          have hright :
              Finset.univ.filter (fun ν : Fin n ↦ i.val < ν.val ∧ ν.val + 1 < n) = S.erase i := by
            ext ν
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hi0]
            omega
          rw [hB, kolmogorovPPoly, hsign, hleft, Finset.prod_empty, mul_one, one_mul, hright]
          exact Finset.mul_prod_erase S v (by simp [S, hn1])
        · have hB : kolmogorovAdjPoly n v i i = kolmogorovPPoly n v i i := by
            simp [kolmogorovAdjPoly, hn1]
          have hright :
              Finset.univ.filter (fun ν : Fin n ↦ i.val < ν.val ∧ ν.val + 1 < n) = ∅ := by
            ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]; omega
          have hS : S = ∅ := by
            ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]; omega
          have hS_prod : ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val + 1 < n), v k = 1 := by
            change ∏ k ∈ S, v k = 1
            rw [hS, Finset.prod_empty]
          rw [hB, kolmogorovPPoly, hsign, hleft, hright, hS_prod, Finset.prod_empty, mul_one,
            mul_one]
      · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
        let i' : Fin n := ⟨i.val - 1, by omega⟩
        have hA : kolmogorovMat n v i i = v i' := by
          simp [kolmogorovMat, hi0, i']
        by_cases hn1 : i.val + 1 < n
        · have hB : kolmogorovAdjPoly n v i i = v i * kolmogorovPPoly n v i i := by
            simp [kolmogorovAdjPoly, hn1]
          have hiS : i ∈ S := by simp [S, hn1]
          have hi'S : i' ∈ S.erase i := by
            simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              ne_eq, Fin.ext_iff]
            dsimp only [i']
            omega
          have hsplit : (S.erase i).erase i' =
              Finset.univ.filter (fun μ : Fin n ↦ μ.val + 1 < i.val) ∪
                Finset.univ.filter (fun ν : Fin n ↦ i.val < ν.val ∧ ν.val + 1 < n) := by
            ext k
            simp only [S, Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and, ne_eq, Fin.ext_iff]
            dsimp only [i']
            omega
          have hdisj : Disjoint
              (Finset.univ.filter (fun μ : Fin n ↦ μ.val + 1 < i.val))
              (Finset.univ.filter (fun ν : Fin n ↦ i.val < ν.val ∧ ν.val + 1 < n)) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
          have hS_eq : ∏ k ∈ S, v k = v i * (v i' *
              ((∏ μ ∈ Finset.univ.filter (fun μ : Fin n ↦ μ.val + 1 < i.val), v μ) *
                (∏ ν ∈ Finset.univ.filter (fun ν : Fin n ↦ i.val < ν.val ∧ ν.val + 1 < n),
                  v ν))) := by
            rw [← Finset.prod_union hdisj, ← hsplit,
              Finset.mul_prod_erase (S.erase i) v hi'S, Finset.mul_prod_erase S v hiS]
          rw [hA, hB, kolmogorovPPoly, hsign, one_mul, hS_eq]; ring
        · have hB : kolmogorovAdjPoly n v i i = kolmogorovPPoly n v i i := by
            simp [kolmogorovAdjPoly, hn1]
          have hright :
              Finset.univ.filter (fun ν : Fin n ↦ i.val < ν.val ∧ ν.val + 1 < n) = ∅ := by
            ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]; omega
          have hi'S : i' ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [i']; omega
          have hleft : Finset.univ.filter (fun μ : Fin n ↦ μ.val + 1 < i.val) = S.erase i' := by
            ext μ
            simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              ne_eq, Fin.ext_iff]
            dsimp only [i']
            omega
          rw [hA, hB, kolmogorovPPoly, hsign, one_mul, hright, Finset.prod_empty, mul_one, hleft]
          exact Finset.mul_prod_erase S v hi'S
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · have hB : kolmogorovAdjPoly n v k i = 0 := by simp [kolmogorovAdjPoly, hlt]
        rw [hB, mul_zero]
      · rw [kolmogorovMat_isLowerTriangular n v hgt, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji.ne'), mul_zero]
    have hi_pos : 0 < i.val := lt_of_le_of_lt (Nat.zero_le j.val) hji
    let i' : Fin n := ⟨i.val - 1, by omega⟩
    have hi'_ne : i' ≠ i := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i'] at hv; omega
    have hi0 : i.val ≠ 0 := hi_pos.ne'
    have hsum :
        (∑ k : Fin n, kolmogorovMat n v i k * kolmogorovAdjPoly n v k j) =
          kolmogorovMat n v i i' * kolmogorovAdjPoly n v i' j +
            kolmogorovMat n v i i * kolmogorovAdjPoly n v i j := by
      have hzero : ∀ k : Fin n, k ≠ i' → k ≠ i →
          kolmogorovMat n v i k * kolmogorovAdjPoly n v k j = 0 := fun k hk1 hk2 ↦ by
        have h1 : k.val + 1 ≠ i.val := fun h ↦ hk1 (Fin.ext (by dsimp [i']; omega))
        simp [kolmogorovMat, hi0, h1, hk2]
      calc
        (∑ k : Fin n, kolmogorovMat n v i k * kolmogorovAdjPoly n v k j)
          = ∑ k ∈ ({i', i} : Finset (Fin n)),
              kolmogorovMat n v i k * kolmogorovAdjPoly n v k j := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              exact hzero k hk.1 hk.2
        _ = _ := Finset.sum_pair hi'_ne
    have hA1 : kolmogorovMat n v i i' = v i := by
      have h1 : i'.val + 1 = i.val := by dsimp [i']; omega
      simp [kolmogorovMat, hi0, h1]
    have hA2 : kolmogorovMat n v i i = v i' := by simp [kolmogorovMat, hi0, i']
    have hj_lt : j.val + 1 < n := by have h1 : j.val < i.val := hji; omega
    have hni'j : ¬ i' < j := by rw [Fin.lt_def]; dsimp [i']; have h1 : j.val < i.val := hji; omega
    have hnij : ¬ i < j := not_lt.mpr hji.le
    have hB1 : kolmogorovAdjPoly n v i' j = v i' * kolmogorovPPoly n v i' j := by
      simp [kolmogorovAdjPoly, hni'j, hj_lt]
    have hB2 : kolmogorovAdjPoly n v i j = v i * kolmogorovPPoly n v i j := by
      simp [kolmogorovAdjPoly, hnij, hj_lt]
    rw [hsum, hA1, hA2, hB1, hB2]
    have hcancel := kolmogorovPPoly_pred_add n v (i := i) (j := j) hi_pos
    calc
      v i * (v i' * kolmogorovPPoly n v i' j) + v i' * (v i * kolmogorovPPoly n v i j)
        = v i * v i' * (kolmogorovPPoly n v i' j + kolmogorovPPoly n v i j) := by ring
      _ = 0 := by rw [hcancel, mul_zero]

private lemma mapMatrix_kolmogorovMat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (v : Fin n → R) :
    f.mapMatrix (kolmogorovMat n v) = kolmogorovMat n (f ∘ v) := by
  ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply]; dsimp [kolmogorovMat]; split_ifs <;> simp

private lemma map_kolmogorovPPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (v : Fin n → R) (i j : Fin n) :
    f (kolmogorovPPoly n v i j) = kolmogorovPPoly n (f ∘ v) i j := by
  simp [kolmogorovPPoly]

private lemma mapMatrix_kolmogorovAdjPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (v : Fin n → R) :
    f.mapMatrix (kolmogorovAdjPoly n v) = kolmogorovAdjPoly n (f ∘ v) := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  dsimp [kolmogorovAdjPoly]
  split_ifs with hij hn
  · simp
  · rw [map_mul, map_kolmogorovPPoly]
  · rw [map_kolmogorovPPoly]

/-- Exact Jacobian determinant of `kolmogorovFamilyPhi n` for all `n : ℕ` and `x : Fin n → ℝ`. -/
theorem det_coordJacobianMatrix_kolmogorovFamilyPhi (n : ℕ) (x : Fin n → ℝ) :
    (coordJacobianMatrix (kolmogorovFamilyPhi n) x).det =
      ∏ k : Fin (n - 1), x ⟨k.val, by omega⟩ := by
  rw [coordJacobianMatrix_kolmogorovFamilyPhi_eq, kolmogorovMat_det]

/-- Exact closed-form adjugate matrix `(coordJacobianMatrix (kolmogorovFamilyPhi n) x).adjugate`
for all `n : ℕ` and `x : Fin n → ℝ`. -/
theorem adjugate_coordJacobianMatrix_kolmogorovFamilyPhi (n : ℕ) (x : Fin n → ℝ) :
    (coordJacobianMatrix (kolmogorovFamilyPhi n) x).adjugate = kolmogorovFamilyAdj n x := by
  let A' : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) := kolmogorovMat n MvPolynomial.X
  let B' : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) := kolmogorovAdjPoly n MvPolynomial.X
  have hmul : A' * B' = A'.det • (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ)) := by
    rw [kolmogorovMat_det]; exact kolmogorovMat_mul_adjPoly n MvPolynomial.X
  have hsmul : A'.det • A'.adjugate = A'.det • B' := by
    calc
      A'.det • A'.adjugate = (A'.adjugate * A') * A'.adjugate := by
        rw [Matrix.adjugate_mul, smul_mul_assoc, one_mul]
      _ = A'.adjugate * (A' * A'.adjugate) := Matrix.mul_assoc _ _ _
      _ = A'.adjugate * (A' * B') := by rw [Matrix.mul_adjugate, hmul]
      _ = (A'.adjugate * A') * B' := (Matrix.mul_assoc _ _ _).symm
      _ = A'.det • B' := by rw [Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  have hdet_ne : A'.det ≠ 0 := by
    rw [kolmogorovMat_det, Finset.prod_ne_zero_iff]
    intro k _; exact MvPolynomial.X_ne_zero _
  have hadj_poly : A'.adjugate = B' := by
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrFun (congrFun hsmul i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hdet_ne hij
  have hmap := congrArg (MvPolynomial.eval x).mapMatrix hadj_poly
  rw [RingHom.map_adjugate, mapMatrix_kolmogorovMat, mapMatrix_kolmogorovAdjPoly] at hmap
  have hcomp : ((MvPolynomial.eval x : MvPolynomial (Fin n) ℝ →+* ℝ) ∘ MvPolynomial.X) = x := by
    ext i; simp
  rw [hcomp] at hmap
  rw [coordJacobianMatrix_kolmogorovFamilyPhi_eq, hmap]
  rfl

/-- Exact component formula `(coordJacobianMatrix (kolmogorovFamilyPhi n) x).adjugate *ᵥ
kolmogorovFamilyG G (kolmogorovFamilyPhi n x) = kolmogorovFamilyField n G x` for all `n : ℕ`. -/
theorem adjugate_coordJacobianMatrix_kolmogorovFamilyPhi_mulVec
    (n : ℕ) (G : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    (coordJacobianMatrix (kolmogorovFamilyPhi n) x).adjugate *ᵥ
        kolmogorovFamilyG G (kolmogorovFamilyPhi n x) =
      kolmogorovFamilyField n G x := by
  rw [adjugate_coordJacobianMatrix_kolmogorovFamilyPhi]
  ext i
  rw [Matrix.mulVec, dotProduct, kolmogorovFamilyField, Finset.mul_sum]
  symm
  calc
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ j.val + 1 < n),
        x i * (kolmogorovFamilyP n x i j * kolmogorovFamilyG G (kolmogorovFamilyPhi n x) j)
      = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ j.val + 1 < n),
          kolmogorovFamilyAdj n x i j * kolmogorovFamilyG G (kolmogorovFamilyPhi n x) j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hnij : ¬ i < j := not_lt.mpr hj.1
          simp [kolmogorovFamilyAdj, hnij, hj.2, mul_assoc]
    _ = ∑ j : Fin n,
          kolmogorovFamilyAdj n x i j * kolmogorovFamilyG G (kolmogorovFamilyPhi n x) j := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj
          by_cases hij : j ≤ i
          · have hj_not : ¬ j.val + 1 < n := hj hij
            simp [kolmogorovFamilyG, hj_not]
          · have hlt : i < j := lt_of_not_ge hij
            simp [kolmogorovFamilyAdj, hlt]

/-- Expanded component formula for `kolmogorovFamilyField n G x` (`2 ≤ n`), separating `G₀` and
`1 + Gⱼ` (`1 ≤ j < n - 1`). -/
theorem kolmogorovFamilyField_apply_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (G : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    kolmogorovFamilyField n G x i =
      x i * (kolmogorovFamilyP n x i ⟨0, by omega⟩ * G ⟨0, by omega⟩ (kolmogorovFamilyPhi n x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j ≤ i ∧ j.val + 1 < n),
          kolmogorovFamilyP n x i j * (1 + G j (kolmogorovFamilyPhi n x))) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ j.val + 1 < n)
  let j0 : Fin n := ⟨0, by omega⟩
  have hj0 : j0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Fin.le_def.mpr (Nat.zero_le _), by dsimp [j0]; omega⟩
  have hS_erase : S.erase j0 =
      Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j ≤ i ∧ j.val + 1 < n) := by
    ext j
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hle, hlt⟩
      have hj0_ne : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      exact ⟨Nat.pos_of_ne_zero hj0_ne, hle, hlt⟩
    · rintro ⟨h1, hle, hlt⟩
      exact ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [j0] at hv; omega, hle, hlt⟩
  rw [kolmogorovFamilyField]
  congr 1
  rw [← Finset.add_sum_erase S _ hj0, hS_erase]
  have h0_term : kolmogorovFamilyG G (kolmogorovFamilyPhi n x) j0 =
      G j0 (kolmogorovFamilyPhi n x) := by
    have hlt : j0.val + 1 < n := by dsimp [j0]; omega
    simp [kolmogorovFamilyG, hlt, j0]
  rw [h0_term]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hj_ne : j.val ≠ 0 := by omega
  simp [kolmogorovFamilyG, hj.2.2, hj_ne]

private lemma analyticOnNhd_kolmogorovFamilyPhi (n : ℕ) :
    AnalyticOnNhd ℝ (kolmogorovFamilyPhi n) Set.univ := by
  intro x _
  refine AnalyticAt.pi fun i ↦ ?_
  by_cases hi : i.val = 0
  · have hfun : (fun y : Fin n → ℝ ↦ kolmogorovFamilyPhi n y i) = fun y ↦ y i := by
      ext y; simp [kolmogorovFamilyPhi, hi]
    rw [hfun]; exact analyticAt_coord i x
  · let i' : Fin n := ⟨i.val - 1, by omega⟩
    have hfun : (fun y : Fin n → ℝ ↦ kolmogorovFamilyPhi n y i) = fun y ↦ y i' * y i := by
      ext y; simp [kolmogorovFamilyPhi, hi, i']
    rw [hfun]; exact (analyticAt_coord i' x).mul (analyticAt_coord i x)

/-- `kolmogorovFamilyPhi n` preserves dimension on `Set.univ` for every `n : ℕ`. -/
theorem preservesDimensionOn_kolmogorovFamilyPhi (n : ℕ) :
    PreservesDimensionOn (kolmogorovFamilyPhi n) Set.univ := by
  have hPhi : AnalyticOnNhd ℝ (kolmogorovFamilyPhi n) Set.univ :=
    analyticOnNhd_kolmogorovFamilyPhi n
  have hdet_an : AnalyticOnNhd ℝ (fun x ↦ (coordJacobianMatrix (kolmogorovFamilyPhi n) x).det)
      Set.univ := analyticOnNhd_det_coordJacobianMatrix hPhi
  have hne : ∃ x : Fin n → ℝ, (coordJacobianMatrix (kolmogorovFamilyPhi n) x).det ≠ 0 :=
    ⟨fun _ ↦ 1, by rw [det_coordJacobianMatrix_kolmogorovFamilyPhi]; simp⟩
  have hW : IsFullMeasureOpenOn
      {x : Fin n → ℝ | (coordJacobianMatrix (kolmogorovFamilyPhi n) x).det ≠ 0} Set.univ :=
    isFullMeasureOpenOn_ne_zero_of_analyticOnNhd hdet_an hne
  exact preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero le_top
    (hPhi.contDiffOn isOpen_univ.uniqueDiffOn) hW fun _ hx ↦ hx

/-- Local `C^r` complete integrability at `0` of `kolmogorovFamilyField n G` whenever `3 ≤ n`,
`1 ≤ r`, `G` is `C^r` on an open neighborhood `Ω'` of `0`, and `G i 0 = 0` for `1 ≤ i < n - 1`. -/
theorem isLocallyCompletelyIntegrableAt_kolmogorovFamilyField {n : ℕ} {r : ℕ∞ω}
    (hn : 3 ≤ n) (hr : 1 ≤ r) {G : Fin n → (Fin n → ℝ) → ℝ} {Ω' : Set (Fin n → ℝ)}
    (hΩ' : IsOpen Ω') (h0 : (0 : Fin n → ℝ) ∈ Ω')
    (hG : ∀ i : Fin n, ContDiffOn ℝ r (G i) Ω')
    (hG_zero : ∀ i : Fin n, 1 ≤ i.val → i.val + 1 < n → G i 0 = 0) :
    IsLocallyCompletelyIntegrableAt r (kolmogorovFamilyField n G) 0 := by
  have hPhi0 : kolmogorovFamilyPhi n 0 = 0 := by
    ext i; by_cases hi : i.val = 0 <;> simp [kolmogorovFamilyPhi, hi]
  have hG0 : kolmogorovFamilyG G 0 ≠ 0 := by
    intro h
    let i1 : Fin n := ⟨1, by omega⟩
    have hval := congrFun h i1
    have hlt : i1.val + 1 < n := by dsimp [i1]; omega
    have hne0 : i1.val ≠ 0 := by dsimp [i1]; omega
    have hGi1 : G i1 0 = 0 := hG_zero i1 (by dsimp [i1]; omega) hlt
    simp [kolmogorovFamilyG, hlt, hne0, hGi1] at hval
  have hG_cont : ContDiffOn ℝ r (kolmogorovFamilyG G) Ω' := by
    rw [contDiffOn_pi]; intro i; by_cases hlt : i.val + 1 < n
    · by_cases hi0 : i.val = 0
      · exact (hG i).congr fun u _ ↦ by dsimp [kolmogorovFamilyG]; split_ifs; rfl
      · exact (contDiffOn_const.add (hG i)).congr fun u _ ↦ by
          dsimp [kolmogorovFamilyG]; split_ifs; rfl
    · exact contDiffOn_const.congr fun u _ ↦ by dsimp [kolmogorovFamilyG]; split_ifs; rfl
  exact isLocallyCompletelyIntegrableAt_adjugate_of_analytic (R := fun _ ↦ (1 : ℝ)) hr
    isOpen_univ hΩ' (mem_univ 0) h0 hPhi0 hG0 hG_cont (analyticOnNhd_kolmogorovFamilyPhi n)
    (preservesDimensionOn_kolmogorovFamilyPhi n) fun x _ ↦ by
      rw [one_smul, adjugate_coordJacobianMatrix_kolmogorovFamilyPhi_mulVec]

/-- Local `C^r` complete integrability at `0` of `kolmogorovFamilyField 2 G` when `1 ≤ r`, `G` is
`C^r` on an open neighborhood `Ω'` of `0`, and `G 0 0 ≠ 0`. -/
theorem isLocallyCompletelyIntegrableAt_kolmogorovFamilyField_two {r : ℕ∞ω}
    (hr : 1 ≤ r) {G : Fin 2 → (Fin 2 → ℝ) → ℝ} {Ω' : Set (Fin 2 → ℝ)}
    (hΩ' : IsOpen Ω') (h0 : (0 : Fin 2 → ℝ) ∈ Ω')
    (hG : ∀ i : Fin 2, ContDiffOn ℝ r (G i) Ω') (hG₀ : G 0 0 ≠ 0) :
    IsLocallyCompletelyIntegrableAt r (kolmogorovFamilyField 2 G) 0 := by
  have hPhi0 : kolmogorovFamilyPhi 2 0 = 0 := by
    ext i; by_cases hi : i.val = 0 <;> simp [kolmogorovFamilyPhi, hi]
  have hG0 : kolmogorovFamilyG G 0 ≠ 0 := fun h ↦ hG₀ <| by
    have hval := congrFun h 0; dsimp [kolmogorovFamilyG] at hval
    simpa only [Fin.val_zero, Nat.zero_add, Nat.one_lt_ofNat, ↓reduceIte] using hval
  have hG_cont : ContDiffOn ℝ r (kolmogorovFamilyG G) Ω' := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact (hG 0).congr fun u _ ↦ by dsimp [kolmogorovFamilyG]
    · exact contDiffOn_const.congr fun u _ ↦ by dsimp [kolmogorovFamilyG]
  exact isLocallyCompletelyIntegrableAt_adjugate_of_analytic (R := fun _ ↦ (1 : ℝ)) hr
    isOpen_univ hΩ' (mem_univ 0) h0 hPhi0 hG0 hG_cont (analyticOnNhd_kolmogorovFamilyPhi 2)
    (preservesDimensionOn_kolmogorovFamilyPhi 2) fun x _ ↦ by
      rw [one_smul, adjugate_coordJacobianMatrix_kolmogorovFamilyPhi_mulVec]

end Example17
end Papers.arxiv_2501_17946
