module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Fredes, Jean-François Marckert, "A
   combinatorial perspective on the Kemeny constant and more", arXiv:2510.26207,
   https://arxiv.org/abs/2510.26207. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26207.Eigenvalues

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Worked Example (`4 × 4` Chain), Joint Non-Vacuity, and Errata Witnesses (`arXiv:2510.26207`)

Formalizes Section 3 (`\label{sec:ae}`, lines 706–749) and Figure `courbe.png` of Luis Fredes and
Jean-François Marckert, *A combinatorial perspective on the Kemeny constant and more*
(`Main.tex`), together with genuine-carrier counterexamples for
compiled statement discrepancies documented in `README.md#formalization-notes`:

1. **The `4 × 4` example**: defines `exampleMatrix` ($\mathsf{M}$ on `Fin 4`),
   proves stochasticity (`isStochasticMatrix_exampleMatrix`) and irreducibility
   (`isIrreducible_exampleMatrix`), computes its stationary distribution `stationaryDetProb`
   ($\rho = \frac{1}{1376}(209, 396, 475, 296)$), all four minor polynomials $\pi_v(x)$, the
   characteristic determinant $\det(\mathrm{Id}_4 - x\mathsf{M}) = \frac{x-1}{216}(5x^3 - 15x^2 +
   54x - 216)$, the Kemeny polynomial $\mathbf{K}^{\ge 0}(x)$, and all sixteen entries of
   $G^{\ge 0}(x)$ via `adjugateOneSubPoly`, including the sign correction on the `(2, 3)`
   (1-indexed `(3, 4)`) numerator $x(-31 x^2 + 69 x + 36)$
   (`exampleMatrix_hittingPgf_2_3_repaired`).
2. **Sign-separation and curve witness (`courbe.png`, lines 616 and 746–749)**: proves positivity of
   all four polynomials $\pi_j(x)$ on $[0, 1]$, sign disagreement between `minorDet exampleMatrix 0`
   and `minorDet exampleMatrix 2` at $x = 3/2$ (`minorDet_exampleMatrix_sign_separation`), and
   witnesses that `stationaryHittingVar` depends on the starting state `u`
   (`stationaryHittingVar_exampleMatrix_ne`), confirming Remark `\label{eq:efdqs}` (line 521).
3. **Joint non-vacuity and compiled-source discrepancy counterexamples**: demonstrates joint
satisfaction
   of all standing hypotheses on `exampleMatrix` (`joint_nonvacuity_exampleMatrix`) and provides
   explicit irreducible Markov-chain counterexamples to the strict degree equalities
   $\deg \mathbf{K}^{\ge 0} = |V| - 1$, $\deg \pi_v = |V| - 1$, $\deg \mathbf{K}^{\ge 1} = |V|$,
   the missing factor $\mathbf{Z}$ in `\label{eq:geid3}`, the $u$-independence claim in lines
   509–511 (`n = 3`), and the `(3, 4)` numerator sign in Section 3.

## Main declarations

* `exampleMatrix`, `isStochasticMatrix_exampleMatrix`, `isIrreducible_exampleMatrix`,
  `stationaryDetMeasure_exampleMatrix`, `detPartitionSum_exampleMatrix`,
  `stationaryDetProb_exampleMatrix`.
* `minorDet_exampleMatrix_0`, `minorDet_exampleMatrix_1`,
  `minorDet_exampleMatrix_2`, `minorDet_exampleMatrix_3`,
  `det_one_sub_smul_exampleMatrix`, `exampleMatrix_kemenyPoly_eval`.
* `hittingPgf_zero_exampleMatrix_mul_minorDetC_eq`,
  `hittingPgf_zero_exampleMatrix_eq_adjugate_div`,
  `exampleMatrix_hittingPgf_all_entries`,
  `exampleMatrix_hittingPgf_2_3_repaired`,
  `minorDet_exampleMatrix_sign_separation`,
  `stationaryHittingVar_exampleMatrix_ne`,
  `joint_nonvacuity_exampleMatrix`.
* `counterexample_kemenyPoly_natDegree_lt`,
  `counterexample_minorDetPoly_natDegree_lt`,
  `counterexample_eq_geid3_missing_Z`,
  `counterexample_higher_degree_u_dependent`,
  `counterexample_exampleMatrix_G34_sign`.

## Source correspondence

Corresponds to `Main.tex`, Section 3 (`\label{sec:ae}`,
lines 706–749), Figure `courbe.png`, and Remark `\label{eq:efdqs}` (line 521).

## Formalization Notes

* In Section 3 (`Main.tex`, lines 733–734), the `(3, 4)` entry of $G^{\ge 0}(x)$ (0-indexed
  `(2, 3)`) is printed as $\frac{(-31x^2 - 69x - 36)x}{5x^3 + 69x^2 - 432x + 432}$, whereas the
  exact adjugate entry gives $\frac{(-31x^2 + 69x + 36)x}{5x^3 + 69x^2 - 432x + 432}$
  (`exampleMatrix_hittingPgf_2_3_repaired`, `counterexample_exampleMatrix_G34_sign`).
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2510_26207

private lemma hasDerivAt_eval_poly (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p.eval t) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun t : ℝ ↦ (p + q).eval t) = (fun t : ℝ ↦ p.eval t) + fun t : ℝ ↦ q.eval t :=
      funext fun t ↦ Polynomial.eval_add
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc] using
      (hasDerivAt_pow n x).const_mul a

private lemma deriv_eq_poly_deriv {f : ℝ → ℝ} (p : Polynomial ℝ)
    (hf : ∀ t : ℝ, f t = p.eval t) (x : ℝ) :
    deriv f x = p.derivative.eval x := by
  have heq : f = fun t ↦ p.eval t := funext hf
  rw [heq]
  exact (hasDerivAt_eval_poly p x).deriv

private lemma hasDerivAt_aeval_poly (p : Polynomial ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Polynomial.aeval w p) (Polynomial.aeval z p.derivative) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun w : ℂ ↦ Polynomial.aeval w (p + q)) =
        (fun w : ℂ ↦ Polynomial.aeval w p) + fun w : ℂ ↦ Polynomial.aeval w q :=
      funext fun w ↦ map_add _ _ _
    rw [hfun, Polynomial.derivative_add, map_add]
    exact hp.add hq
  | monomial n a =>
    have hfun : (fun w : ℂ ↦ Polynomial.aeval w (Polynomial.monomial n a)) =
        fun w : ℂ ↦ (a : ℂ) * w ^ n := funext fun w ↦ by simp [Polynomial.aeval_monomial]
    rw [hfun, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    simpa [mul_assoc] using ((hasDerivAt_pow n z).const_mul (a : ℂ))

private lemma deriv_aeval_poly (p : Polynomial ℝ) (z : ℂ) :
    deriv (fun w : ℂ ↦ Polynomial.aeval w p) z = Polynomial.aeval z p.derivative :=
  (hasDerivAt_aeval_poly p z).deriv

private lemma det_four_eq {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      ∑ j : Fin 4, (-1 : R) ^ (j : ℕ) * A 0 j * (A.submatrix Fin.succ j.succAbove).det :=
  Matrix.det_succ_row_zero A

/-! ### 1. The `4 × 4` example matrix, stochasticity, irreducibility, and stationary law -/

section ExampleSetup

/-- The `4 × 4` transition matrix $\mathsf{M}$ from Section 3 (`\label{sec:ae}`, lines 709–711)
of `Main.tex`. -/
noncomputable def exampleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 5 / 12 | 0, 1 => 2 / 12 | 0, 2 => 4 / 12 | 0, 3 => 1 / 12
    | 1, 0 => 1 / 12 | 1, 1 => 3 / 12 | 1, 2 => 3 / 12 | 1, 3 => 5 / 12
    | 2, 0 => 1 / 12 | 2, 1 => 6 / 12 | 2, 2 => 4 / 12 | 2, 3 => 1 / 12
    | 3, 0 => 2 / 12 | 3, 1 => 1 / 12 | 3, 2 => 6 / 12 | 3, 3 => 3 / 12

@[simp, grind =]
theorem exampleMatrix_apply (i j : Fin 4) :
    exampleMatrix i j =
      match i, j with
      | 0, 0 => 5 / 12 | 0, 1 => 2 / 12 | 0, 2 => 4 / 12 | 0, 3 => 1 / 12
      | 1, 0 => 1 / 12 | 1, 1 => 3 / 12 | 1, 2 => 3 / 12 | 1, 3 => 5 / 12
      | 2, 0 => 1 / 12 | 2, 1 => 6 / 12 | 2, 2 => 4 / 12 | 2, 3 => 1 / 12
      | 3, 0 => 2 / 12 | 3, 1 => 1 / 12 | 3, 2 => 6 / 12 | 3, 3 => 3 / 12 :=
  rfl

private lemma exampleMatrix_pos (i j : Fin 4) : 0 < exampleMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [exampleMatrix]

/-- `exampleMatrix` is row-stochastic. -/
theorem isStochasticMatrix_exampleMatrix : IsStochasticMatrix exampleMatrix := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ (exampleMatrix_pos i j).le, fun i ↦ ?_⟩
  fin_cases i <;> norm_num [Fin.sum_univ_four, exampleMatrix]

/-- `exampleMatrix` is irreducible (in fact, strictly positive entrywise). -/
theorem isIrreducible_exampleMatrix : exampleMatrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos
    isStochasticMatrix_exampleMatrix.nonneg]
  exact ⟨fun i j ↦ Relation.ReflTransGen.single (exampleMatrix_pos i j),
    fun i ↦ ⟨0, exampleMatrix_pos i 0⟩⟩

/-- Exact minor determinant $\pi_0(x)$ (line 715 of `Main.tex`). -/
theorem minorDet_exampleMatrix_0 (x : ℝ) :
    minorDet exampleMatrix 0 x = 1 - 5 / 6 * x + 1 / 36 * x ^ 2 - 127 / 1728 * x ^ 3 := by
  rw [minorDet_def]
  let e : Fin 3 ≃ {y : Fin 4 // y ≠ 0} :=
    ⟨fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩,
      fun y ↦ ⟨y.1.1 - 1, by have := y.2; omega⟩,
      fun i ↦ by ext; simp,
      fun y ↦ by ext; have := y.2; simp; omega⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
  simp [e, submatrixErase_def, exampleMatrix]
  ring

/-- Exact minor determinant $\pi_1(x)$ (line 716 of `Main.tex`). -/
theorem minorDet_exampleMatrix_1 (x : ℝ) :
    minorDet exampleMatrix 1 x = 1 - x + 35 / 144 * x ^ 2 - 1 / 72 * x ^ 3 := by
  rw [minorDet_def]
  let vals : Fin 3 → {y : Fin 4 // y ≠ 1} := ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  let inv : {y : Fin 4 // y ≠ 1} → Fin 3 := fun y ↦
    match y.1 with
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
  let e : Fin 3 ≃ {y : Fin 4 // y ≠ 1} := ⟨vals, inv,
    fun i ↦ by fin_cases i <;> rfl,
    fun ⟨y, hy⟩ ↦ by fin_cases y <;> first | exact absurd rfl hy | rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
  simp [e, vals, submatrixErase_def, exampleMatrix]
  ring

/-- Exact minor determinant $\pi_2(x)$ (line 717 of `Main.tex`). -/
theorem minorDet_exampleMatrix_2 (x : ℝ) :
    minorDet exampleMatrix 2 x = 1 - 11 / 12 * x + 5 / 24 * x ^ 2 - 29 / 1728 * x ^ 3 := by
  rw [minorDet_def]
  let vals : Fin 3 → {y : Fin 4 // y ≠ 2} := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]
  let inv : {y : Fin 4 // y ≠ 2} → Fin 3 := fun y ↦
    match y.1 with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 2
  let e : Fin 3 ≃ {y : Fin 4 // y ≠ 2} := ⟨vals, inv,
    fun i ↦ by fin_cases i <;> rfl,
    fun ⟨y, hy⟩ ↦ by fin_cases y <;> first | exact absurd rfl hy | rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
  simp [e, vals, submatrixErase_def, exampleMatrix]
  ring

/-- Exact minor determinant $\pi_3(x)$ (line 718 of `Main.tex`). -/
theorem minorDet_exampleMatrix_3 (x : ℝ) :
    minorDet exampleMatrix 3 x = 1 - x + 23 / 144 * x ^ 2 + 5 / 432 * x ^ 3 := by
  rw [minorDet_def]
  let vals : Fin 3 → {y : Fin 4 // y ≠ 3} := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  let inv : {y : Fin 4 // y ≠ 3} → Fin 3 := fun y ↦
    match y.1 with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 0
  let e : Fin 3 ≃ {y : Fin 4 // y ≠ 3} := ⟨vals, inv,
    fun i ↦ by fin_cases i <;> rfl,
    fun ⟨y, hy⟩ ↦ by fin_cases y <;> first | exact absurd rfl hy | rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
  simp [e, vals, submatrixErase_def, exampleMatrix]
  ring

/-- Exact values of `stationaryDetMeasure exampleMatrix`: `(209/1728, 11/48, 475/1728, 37/216)`. -/
theorem stationaryDetMeasure_exampleMatrix :
    stationaryDetMeasure exampleMatrix 0 = 209 / 1728 ∧
    stationaryDetMeasure exampleMatrix 1 = 11 / 48 ∧
    stationaryDetMeasure exampleMatrix 2 = 475 / 1728 ∧
    stationaryDetMeasure exampleMatrix 3 = 37 / 216 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stationaryDetMeasure_def, minorDet_exampleMatrix_0]; norm_num
  · rw [stationaryDetMeasure_def, minorDet_exampleMatrix_1]; norm_num
  · rw [stationaryDetMeasure_def, minorDet_exampleMatrix_2]; norm_num
  · rw [stationaryDetMeasure_def, minorDet_exampleMatrix_3]; norm_num

/-- Exact partition sum `detPartitionSum exampleMatrix = 43 / 54`. -/
theorem detPartitionSum_exampleMatrix :
    detPartitionSum exampleMatrix = 43 / 54 := by
  rw [detPartitionSum_def, Fin.sum_univ_four]
  rcases stationaryDetMeasure_exampleMatrix with ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  norm_num

/-- Exact invariant probability distribution (line 713):
`ρ = (1 / 1376) * [209, 396, 475, 296]`. -/
theorem stationaryDetProb_exampleMatrix :
    stationaryDetProb exampleMatrix 0 = 209 / 1376 ∧
    stationaryDetProb exampleMatrix 1 = 396 / 1376 ∧
    stationaryDetProb exampleMatrix 2 = 475 / 1376 ∧
    stationaryDetProb exampleMatrix 3 = 296 / 1376 := by
  rcases stationaryDetMeasure_exampleMatrix with ⟨h0, h1, h2, h3⟩
  have hZ := detPartitionSum_exampleMatrix
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [stationaryDetProb_def, hZ]
      first | rw [h0] | rw [h1] | rw [h2] | rw [h3]
      norm_num

end ExampleSetup

/-! ### 2. Characteristic determinant, Kemeny polynomial, and $G^{\ge 0}(x)$ entries -/

section ExamplePolynomialsAndPgf

private lemma det_four_fin_eq {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det -
      A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
      A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
      A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [det_four_eq, Fin.sum_univ_four]
  simp [Fin.isValue]
  ring

/-- Exact factorization of $\det(\mathrm{Id}_4 - x \mathsf{M})$ (line 742):
$\det(\mathrm{Id}_4 - x\mathsf{M}) = \frac{(-1 + x)(5x^3 - 15x^2 + 54x - 216)}{216}$. -/
theorem det_one_sub_smul_exampleMatrix (x : ℝ) :
    (1 - x • exampleMatrix).det = (-1 + x) * (5 * x ^ 3 - 15 * x ^ 2 + 54 * x - 216) / 216 := by
  rw [det_four_fin_eq]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, Fin.succAbove_zero]
  simp [Fin.succAbove, exampleMatrix]
  ring

/-- Complex characteristic determinant formula for `exampleMatrix`. -/
theorem det_one_sub_smul_exampleMatrix_complex (z : ℂ) :
    (1 - z • exampleMatrix.map Complex.ofReal).det =
      (-1 + z) * (5 * z ^ 3 - 15 * z ^ 2 + 54 * z - 216) / 216 := by
  rw [det_four_fin_eq]
  simp [Matrix.det_fin_three, Fin.succAbove, exampleMatrix]
  ring

/-- Exact formula for `kemenyPoly exampleMatrix`:
`K^{≥ 0}(x) = (-5x^3 + 15x^2 - 54x + 216) / 216`. -/
theorem exampleMatrix_kemenyPoly_eval (x : ℝ) :
    (kemenyPoly exampleMatrix).eval x = (-5 * x ^ 3 + 15 * x ^ 2 - 54 * x + 216) / 216 := by
  have h : (1 - x) * (kemenyPoly exampleMatrix).eval x =
      (detOneSubPoly exampleMatrix).eval x := by
    have hmul := congrArg (Polynomial.eval x)
      (one_sub_X_mul_kemenyPoly isStochasticMatrix_exampleMatrix)
    simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] using
      hmul
  rw [detOneSubPoly_eval, det_one_sub_smul_exampleMatrix x] at h
  by_cases hx : x = 1
  · subst hx
    rw [kemenyPoly_eval_one isStochasticMatrix_exampleMatrix, detPartitionSum_exampleMatrix]
    norm_num
  · have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    apply mul_left_cancel₀ h1x
    rw [h]
    ring

private lemma minorDetC_exampleMatrix_0 (x : ℂ) :
    minorDetC exampleMatrix 0 x = 1 - 5 / 6 * x + 1 / 36 * x ^ 2 - 127 / 1728 * x ^ 3 := by
  rw [minorDetC_def]
  let e : Fin 3 ≃ {y : Fin 4 // y ≠ 0} :=
    ⟨fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩,
      fun y ↦ ⟨y.1.1 - 1, by have := y.2; omega⟩,
      fun i ↦ by ext; simp,
      fun y ↦ by ext; have := y.2; simp; omega⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
  simp [e, submatrixErase_def, exampleMatrix]
  ring

private lemma minorDetC_exampleMatrix_1 (x : ℂ) :
    minorDetC exampleMatrix 1 x = 1 - x + 35 / 144 * x ^ 2 - 1 / 72 * x ^ 3 := by
  rw [minorDetC_def]
  let vals : Fin 3 → {y : Fin 4 // y ≠ 1} := ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  let inv : {y : Fin 4 // y ≠ 1} → Fin 3 := fun y ↦
    match y.1 with
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
  let e : Fin 3 ≃ {y : Fin 4 // y ≠ 1} := ⟨vals, inv,
    fun i ↦ by fin_cases i <;> rfl,
    fun ⟨y, hy⟩ ↦ by fin_cases y <;> first | exact absurd rfl hy | rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
  simp [e, vals, submatrixErase_def, exampleMatrix]
  ring

private lemma minorDetC_exampleMatrix_2 (x : ℂ) :
    minorDetC exampleMatrix 2 x = 1 - 11 / 12 * x + 5 / 24 * x ^ 2 - 29 / 1728 * x ^ 3 := by
  rw [minorDetC_def]
  let vals : Fin 3 → {y : Fin 4 // y ≠ 2} := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]
  let inv : {y : Fin 4 // y ≠ 2} → Fin 3 := fun y ↦
    match y.1 with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 2
  let e : Fin 3 ≃ {y : Fin 4 // y ≠ 2} := ⟨vals, inv,
    fun i ↦ by fin_cases i <;> rfl,
    fun ⟨y, hy⟩ ↦ by fin_cases y <;> first | exact absurd rfl hy | rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
  simp [e, vals, submatrixErase_def, exampleMatrix]
  ring

private lemma minorDetC_exampleMatrix_3 (x : ℂ) :
    minorDetC exampleMatrix 3 x = 1 - x + 23 / 144 * x ^ 2 + 5 / 432 * x ^ 3 := by
  rw [minorDetC_def]
  let vals : Fin 3 → {y : Fin 4 // y ≠ 3} := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  let inv : {y : Fin 4 // y ≠ 3} → Fin 3 := fun y ↦
    match y.1 with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 0
  let e : Fin 3 ≃ {y : Fin 4 // y ≠ 3} := ⟨vals, inv,
    fun i ↦ by fin_cases i <;> rfl,
    fun ⟨y, hy⟩ ↦ by fin_cases y <;> first | exact absurd rfl hy | rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
  simp [e, vals, submatrixErase_def, exampleMatrix]
  ring

/-- Exact complex adjugate polynomial relation (from Corollary `\label{cor:basic}`):
for every `u v : Fin 4` and `x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius ...)`,
`hittingPgf isStochasticMatrix_exampleMatrix 0 u v x * minorDetC exampleMatrix v x =
(adjugateOneSubPoly exampleMatrix u v).aeval x`. -/
theorem hittingPgf_zero_exampleMatrix_mul_minorDetC_eq (u v : Fin 4) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ)
      (hittingOpenRadius isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix)) :
    hittingPgf isStochasticMatrix_exampleMatrix 0 u v x * minorDetC exampleMatrix v x =
      (adjugateOneSubPoly exampleMatrix u v).aeval x := by
  rw [adjugateOneSubPoly_aeval]
  exact hittingPgf_mul_minorDetC_eq_adjugate_hittingOpenRadius
    isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix u v hx

/-- Whenever `x ∈ B(0, R_open)`, `G_{u,v}^{≥ 0}(x) = [Adj(Id_4 - x M)]_{u,v} / π_v(x)`. -/
theorem hittingPgf_zero_exampleMatrix_eq_adjugate_div (u v : Fin 4) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ)
      (hittingOpenRadius isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix)) :
    hittingPgf isStochasticMatrix_exampleMatrix 0 u v x =
      (adjugateOneSubPoly exampleMatrix u v).aeval x / minorDetC exampleMatrix v x := by
  have hpi : minorDetC exampleMatrix v x ≠ 0 :=
    minorDetC_ne_zero_of_mem_hittingOpenRadius
      isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix v hx
  exact eq_div_of_mul_eq hpi (hittingPgf_zero_exampleMatrix_mul_minorDetC_eq u v hx)

private lemma adjugate_fin4_entry_eq {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R)
    (u v : Fin 4) :
    A.adjugate u v = (A.updateRow v (Pi.single u 1)).det :=
  Matrix.adjugate_apply A u v

private lemma adjugate_one_sub_smul_exampleMatrix_entries (x : ℂ) :
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 0 1 =
        (x * (2 * x ^ 2 - 11 * x - 24)) / (-144) ∧
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 0 2 =
        (-x * (43 * x ^ 2 - 144 * x + 576)) / (-1728) ∧
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 0 3 =
        (x * (17 * x ^ 2 + 21 * x + 36)) / 432 ∧
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 1 0 =
        (x * (7 * x + 12) * (x - 12)) / (-1728) ∧
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 1 2 =
        ((7 * x + 12) * x * (-36 + 11 * x)) / (-1728) ∧
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 1 3 =
        ((17 * x ^ 2 - 123 * x + 180) * x) / 432 ∧
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 2 0 =
        (-x * (41 * x ^ 2 + 24 * x + 144)) / (-1728) ∧
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 2 1 =
        (-3 * (2 * x ^ 2 - 15 * x + 24) * x) / (-144) ∧
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 2 3 =
        (x * (-31 * x ^ 2 + 69 * x + 36)) / 432 ∧
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 3 0 =
        (-x * (-24 + 5 * x) * (x - 12)) / (-1728) ∧
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 3 1 =
        ((10 * x ^ 2 - 31 * x - 12) * x) / (-144) ∧
    (1 - x • exampleMatrix.map Complex.ofReal).adjugate 3 2 =
        (-x * (-36 + 11 * x) * (-24 + 5 * x)) / (-1728) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [adjugate_fin4_entry_eq, det_four_fin_eq]
      simp [Matrix.updateRow_apply, Matrix.det_fin_three, Fin.succAbove, exampleMatrix]
      ring

/-- Exact rational-function formulas for all sixteen entries of $G^{\ge 0}(x)$ on `B(0, 1)`
(lines 721–740 of `Main.tex`), with the `(2, 3)` (1-indexed `(3, 4)`) entry corrected to
`x * (-31 * x^2 + 69 * x + 36) / (5 * x^3 + 69 * x^2 - 432 * x + 432)`. -/
theorem exampleMatrix_hittingPgf_all_entries {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    (∀ u : Fin 4, hittingPgf isStochasticMatrix_exampleMatrix 0 u u x = 1) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 0 1 x =
      (x * (2 * x ^ 2 - 11 * x - 24)) / ((x - 12) * (-4 + x) * (2 * x - 3)) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 0 2 x =
      (-x * (43 * x ^ 2 - 144 * x + 576)) / (29 * x ^ 3 - 360 * x ^ 2 + 1584 * x - 1728) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 0 3 x =
      (x * (17 * x ^ 2 + 21 * x + 36)) / (5 * x ^ 3 + 69 * x ^ 2 - 432 * x + 432) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 1 0 x =
      (x * (7 * x + 12) * (x - 12)) / (127 * x ^ 3 - 48 * x ^ 2 + 1440 * x - 1728) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 1 2 x =
      ((7 * x + 12) * x * (-36 + 11 * x)) / (29 * x ^ 3 - 360 * x ^ 2 + 1584 * x - 1728) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 1 3 x =
      ((17 * x ^ 2 - 123 * x + 180) * x) / (5 * x ^ 3 + 69 * x ^ 2 - 432 * x + 432) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 2 0 x =
      (-x * (41 * x ^ 2 + 24 * x + 144)) / (127 * x ^ 3 - 48 * x ^ 2 + 1440 * x - 1728) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 2 1 x =
      (-3 * (2 * x ^ 2 - 15 * x + 24) * x) / ((x - 12) * (-4 + x) * (2 * x - 3)) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 2 3 x =
      (x * (-31 * x ^ 2 + 69 * x + 36)) / (5 * x ^ 3 + 69 * x ^ 2 - 432 * x + 432) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 3 0 x =
      (-x * (-24 + 5 * x) * (x - 12)) / (127 * x ^ 3 - 48 * x ^ 2 + 1440 * x - 1728) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 3 1 x =
      ((10 * x ^ 2 - 31 * x - 12) * x) / ((x - 12) * (-4 + x) * (2 * x - 3)) ∧
    hittingPgf isStochasticMatrix_exampleMatrix 0 3 2 x =
      (-x * (-36 + 11 * x) * (-24 + 5 * x)) / (29 * x ^ 3 - 360 * x ^ 2 + 1584 * x - 1728) := by
  have hx_open : x ∈ Metric.ball (0 : ℂ)
      (hittingOpenRadius isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix) :=
    Metric.ball_subset_ball
      (one_lt_hittingOpenRadius isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix).le
      hx
  have hne0 : 127 * x ^ 3 - 48 * x ^ 2 + 1440 * x - 1728 ≠ 0 := by
    have hpi := minorDetC_ne_zero_of_mem_hittingOpenRadius
      isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix 0 hx_open
    rw [minorDetC_exampleMatrix_0] at hpi
    intro hz; apply hpi; linear_combination hz / (-1728)
  have hne1 : (x - 12) * (-4 + x) * (2 * x - 3) ≠ 0 := by
    have hpi := minorDetC_ne_zero_of_mem_hittingOpenRadius
      isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix 1 hx_open
    rw [minorDetC_exampleMatrix_1] at hpi
    intro hz; apply hpi; linear_combination hz / (-144)
  have hne2 : 29 * x ^ 3 - 360 * x ^ 2 + 1584 * x - 1728 ≠ 0 := by
    have hpi := minorDetC_ne_zero_of_mem_hittingOpenRadius
      isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix 2 hx_open
    rw [minorDetC_exampleMatrix_2] at hpi
    intro hz; apply hpi; linear_combination hz / (-1728)
  have hne3 : 5 * x ^ 3 + 69 * x ^ 2 - 432 * x + 432 ≠ 0 := by
    have hpi := minorDetC_ne_zero_of_mem_hittingOpenRadius
      isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix 3 hx_open
    rw [minorDetC_exampleMatrix_3] at hpi
    intro hz; apply hpi; linear_combination hz / 432
  have hpi0 : minorDetC exampleMatrix 0 x =
      (127 * x ^ 3 - 48 * x ^ 2 + 1440 * x - 1728) / (-1728) := by
    rw [minorDetC_exampleMatrix_0]; ring
  have hpi1 : minorDetC exampleMatrix 1 x =
      ((x - 12) * (-4 + x) * (2 * x - 3)) / (-144) := by
    rw [minorDetC_exampleMatrix_1]; ring
  have hpi2 : minorDetC exampleMatrix 2 x =
      (29 * x ^ 3 - 360 * x ^ 2 + 1584 * x - 1728) / (-1728) := by
    rw [minorDetC_exampleMatrix_2]; ring
  have hpi3 : minorDetC exampleMatrix 3 x =
      (5 * x ^ 3 + 69 * x ^ 2 - 432 * x + 432) / 432 := by
    rw [minorDetC_exampleMatrix_3]; ring
  rcases adjugate_one_sub_smul_exampleMatrix_entries x with
    ⟨h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32⟩
  refine ⟨fun u ↦ hittingPgf_zero_self isStochasticMatrix_exampleMatrix u x,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 0 1 hx_open, adjugateOneSubPoly_aeval,
      h01, hpi1]; field_simp [hne1]
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 0 2 hx_open, adjugateOneSubPoly_aeval,
      h02, hpi2]; field_simp [hne2]
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 0 3 hx_open, adjugateOneSubPoly_aeval,
      h03, hpi3]; field_simp [hne3]
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 1 0 hx_open, adjugateOneSubPoly_aeval,
      h10, hpi0]; field_simp [hne0]
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 1 2 hx_open, adjugateOneSubPoly_aeval,
      h12, hpi2]; field_simp [hne2]
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 1 3 hx_open, adjugateOneSubPoly_aeval,
      h13, hpi3]; field_simp [hne3]
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 2 0 hx_open, adjugateOneSubPoly_aeval,
      h20, hpi0]; field_simp [hne0]
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 2 1 hx_open, adjugateOneSubPoly_aeval,
      h21, hpi1]; field_simp [hne1]
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 2 3 hx_open, adjugateOneSubPoly_aeval,
      h23, hpi3]; field_simp [hne3]
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 3 0 hx_open, adjugateOneSubPoly_aeval,
      h30, hpi0]; field_simp [hne0]
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 3 1 hx_open, adjugateOneSubPoly_aeval,
      h31, hpi1]; field_simp [hne1]
  · rw [hittingPgf_zero_exampleMatrix_eq_adjugate_div 3 2 hx_open, adjugateOneSubPoly_aeval,
      h32, hpi2]; field_simp [hne2]

/-- Repaired `(2, 3)` (1-indexed `(3, 4)`) entry of $G^{\ge 0}(x)$ on `B(0, 1)`. -/
theorem exampleMatrix_hittingPgf_2_3_repaired {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    hittingPgf isStochasticMatrix_exampleMatrix 0 2 3 x =
      (x * (-31 * x ^ 2 + 69 * x + 36)) / (5 * x ^ 3 + 69 * x ^ 2 - 432 * x + 432) :=
  (exampleMatrix_hittingPgf_all_entries hx).2.2.2.2.2.2.2.2.2.1

/-- Sign separation of $\pi_v(x)$ outside $[0, 1]$ (`courbe.png`, lines 616 and 746–749):
for `x ∈ [0, 1]`, every `minorDet exampleMatrix v x > 0`, whereas at `x = 3/2`,
`minorDet exampleMatrix 0 (3/2) < 0 < minorDet exampleMatrix 2 (3/2)` and
`minorDet exampleMatrix 1 (3/2) = 0`. -/
theorem minorDet_exampleMatrix_sign_separation :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ v : Fin 4, 0 < minorDet exampleMatrix v x) ∧
    minorDet exampleMatrix 0 (3 / 2) = -223 / 512 ∧
    minorDet exampleMatrix 1 (3 / 2) = 0 ∧
    minorDet exampleMatrix 2 (3 / 2) = 19 / 512 ∧
    minorDet exampleMatrix 3 (3 / 2) = -13 / 128 := by
  refine ⟨fun x hx v ↦ minorDet_pos_of_mem_Icc isStochasticMatrix_exampleMatrix
    isIrreducible_exampleMatrix x hx v, ?_, ?_, ?_, ?_⟩
  · rw [minorDet_exampleMatrix_0]; norm_num
  · rw [minorDet_exampleMatrix_1]; norm_num
  · rw [minorDet_exampleMatrix_2]; norm_num
  · rw [minorDet_exampleMatrix_3]; norm_num

end ExamplePolynomialsAndPgf

/-! ### 3. Joint non-vacuity and variance non-constancy on `exampleMatrix` -/

section NonVacuityAndVariance

private lemma minorDet_exampleMatrix_deriv_one :
    deriv (minorDet exampleMatrix 0) 1 = -575 / 576 ∧
    deriv (minorDet exampleMatrix 1) 1 = -5 / 9 ∧
    deriv (minorDet exampleMatrix 2) 1 = -317 / 576 ∧
    deriv (minorDet exampleMatrix 3) 1 = -31 / 48 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [deriv_eq_poly_deriv
      (Polynomial.C 1 - Polynomial.C (5 / 6) * Polynomial.X +
        Polynomial.C (1 / 36) * Polynomial.X ^ 2 - Polynomial.C (127 / 1728) * Polynomial.X ^ 3)
      (fun t ↦ by rw [minorDet_exampleMatrix_0]; simp) 1]
    simp; norm_num
  · rw [deriv_eq_poly_deriv
      (Polynomial.C 1 - Polynomial.X + Polynomial.C (35 / 144) * Polynomial.X ^ 2 -
        Polynomial.C (1 / 72) * Polynomial.X ^ 3)
      (fun t ↦ by rw [minorDet_exampleMatrix_1]; simp) 1]
    simp; norm_num
  · rw [deriv_eq_poly_deriv
      (Polynomial.C 1 - Polynomial.C (11 / 12) * Polynomial.X +
        Polynomial.C (5 / 24) * Polynomial.X ^ 2 - Polynomial.C (29 / 1728) * Polynomial.X ^ 3)
      (fun t ↦ by rw [minorDet_exampleMatrix_2]; simp) 1]
    simp; norm_num
  · rw [deriv_eq_poly_deriv
      (Polynomial.C 1 - Polynomial.X + Polynomial.C (23 / 144) * Polynomial.X ^ 2 +
        Polynomial.C (5 / 432) * Polynomial.X ^ 3)
      (fun t ↦ by rw [minorDet_exampleMatrix_3]; simp) 1]
    simp; norm_num

private lemma meanHittingTimeReal_eq_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) {u v : V} (huv : u ≠ v) :
    meanHittingTimeReal hM 1 u v * stationaryDetMeasure M v =
      (adjugateOneSubPoly M u v).derivative.eval 1 - deriv (minorDet M v) 1 := by
  have : Nonempty V := ⟨u⟩
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) := by
    simpa [Metric.mem_ball, dist_zero_right] using one_lt_hittingOpenRadius hM hIrr
  have hfun_eq : hittingPgf hM 1 u v * minorDetC M v =ᶠ[𝓝 (1 : ℂ)]
      fun z : ℂ ↦ Polynomial.aeval z (adjugateOneSubPoly M u v) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h1_mem] with z hz
    have heq_pgf : hittingPgf hM 1 u v z = hittingPgf hM 0 u v z := by
      have hu := hittingPgf_zero_eq_self_sub_add_one hM u v z
      simpa [huv] using hu.symm
    change hittingPgf hM 1 u v z * minorDetC M v z = (adjugateOneSubPoly M u v).aeval z
    rw [heq_pgf, adjugateOneSubPoly_aeval]
    exact hittingPgf_mul_minorDetC_eq_adjugate_hittingOpenRadius hM hIrr u v hz
  have hpgf_an : AnalyticAt ℂ (hittingPgf hM 1 u v) 1 :=
    analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr 1 u v 1 h1_mem
  have hpgf_d1 : deriv (hittingPgf hM 1 u v) 1 = (meanHittingTimeReal hM 1 u v : ℂ) := by
    have hfun : Combinatorics.Analytic.complexPgf (hittingLaw hM 1 u v) = hittingPgf hM 1 u v :=
      (funext (hittingPgf_def hM 1 u v)).symm
    have hc := Combinatorics.Analytic.deriv_complexPgf_one (μ := hittingLaw hM 1 u v)
      (hfun ▸ hpgf_an)
    exact Complex.ext (by rw [Complex.ofReal_re, meanHittingTimeReal_def, hc.2.1, hfun])
      (by rw [Complex.ofReal_im, ← hfun, hc.2.2])
  have hprod := hpgf_an.differentiableAt.hasDerivAt.mul (differentiable_minorDetC M v 1).hasDerivAt
  have hev_deriv : deriv (hittingPgf hM 1 u v * minorDetC M v) 1 =
      (Polynomial.aeval (1 : ℂ) (adjugateOneSubPoly M u v).derivative) := by
    rw [hfun_eq.deriv_eq, deriv_aeval_poly]
  rw [hprod.deriv, hpgf_d1, hittingPgf_one, one_mul,
    show minorDetC M v 1 = (stationaryDetMeasure M v : ℂ) by
      rw [stationaryDetMeasure_def, minorDet_ofReal, Complex.ofReal_one]] at hev_deriv
  have hre := congrArg Complex.re hev_deriv
  have hminor_re : (deriv (minorDetC M v) 1).re = deriv (minorDet M v) 1 := by
    have hm1 : minorDet M v = fun x : ℝ ↦ (minorDetPoly M v).eval x :=
      funext fun x ↦ (minorDetPoly_eval M v x).symm
    have hm2 : minorDetC M v = fun z : ℂ ↦ Polynomial.aeval z (minorDetPoly M v) :=
      funext fun z ↦ (minorDetPoly_aeval M v z).symm
    have hpoly_d : deriv (minorDetC M v) 1 =
        Polynomial.aeval (1 : ℂ) (minorDetPoly M v).derivative := by
      rw [hm2, deriv_aeval_poly]
    rw [hpoly_d, hm1, (hasDerivAt_eval_poly (minorDetPoly M v) 1).deriv, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    clear hm1 hm2 hpoly_d hre hev_deriv hprod hfun_eq
    induction ((minorDetPoly M v).derivative.natDegree + 1) with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_re, ih]
      simp
  have hadj_re : (Polynomial.aeval (1 : ℂ) (adjugateOneSubPoly M u v).derivative).re =
      (adjugateOneSubPoly M u v).derivative.eval 1 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    clear hre hminor_re hev_deriv hprod hfun_eq
    induction ((adjugateOneSubPoly M u v).derivative.natDegree + 1) with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_re, ih]
      simp
  rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re, hminor_re, hadj_re] at hre
  linarith

private lemma adjugate_deriv_one_of_eq_poly (u v : Fin 4) (p : Polynomial ℝ)
    (hp : ∀ t : ℝ, (1 - t • exampleMatrix).adjugate u v = p.eval t) :
    (adjugateOneSubPoly exampleMatrix u v).derivative.eval 1 = p.derivative.eval 1 := by
  have hfun : (fun t : ℝ ↦ (adjugateOneSubPoly exampleMatrix u v).eval t) =
      fun t : ℝ ↦ p.eval t := funext fun t ↦ by rw [adjugateOneSubPoly_eval, hp t]
  have hd := congrArg (fun f : ℝ → ℝ ↦ deriv f 1) hfun
  rwa [(hasDerivAt_eval_poly (adjugateOneSubPoly exampleMatrix u v) 1).deriv,
    (hasDerivAt_eval_poly p 1).deriv] at hd

private lemma adjugateOneSubPoly_deriv_one_exampleMatrix_0_and_2 :
    (adjugateOneSubPoly exampleMatrix 0 1).derivative.eval 1 = 5 / 18 ∧
    (adjugateOneSubPoly exampleMatrix 0 2).derivative.eval 1 = 139 / 576 ∧
    (adjugateOneSubPoly exampleMatrix 0 3).derivative.eval 1 = 43 / 144 ∧
    (adjugateOneSubPoly exampleMatrix 2 0).derivative.eval 1 = 35 / 192 ∧
    (adjugateOneSubPoly exampleMatrix 2 1).derivative.eval 1 = 0 ∧
    (adjugateOneSubPoly exampleMatrix 2 3).derivative.eval 1 = 3 / 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [adjugate_deriv_one_of_eq_poly 0 1
        (Polynomial.C (1 / 6) * Polynomial.X + Polynomial.C (11 / 144) * Polynomial.X ^ 2 -
          Polynomial.C (1 / 72) * Polynomial.X ^ 3)
        (fun t ↦ by
          rw [adjugate_fin4_entry_eq, det_four_fin_eq]
          simp [Matrix.updateRow_apply, Matrix.det_fin_three, Fin.succAbove, exampleMatrix]
          ring)]
    simp; ring
  · rw [adjugate_deriv_one_of_eq_poly 0 2
        (Polynomial.C (1 / 3) * Polynomial.X - Polynomial.C (1 / 12) * Polynomial.X ^ 2 +
          Polynomial.C (43 / 1728) * Polynomial.X ^ 3)
        (fun t ↦ by
          rw [adjugate_fin4_entry_eq, det_four_fin_eq]
          simp [Matrix.updateRow_apply, Matrix.det_fin_three, Fin.succAbove, exampleMatrix]
          ring)]
    simp; ring
  · rw [adjugate_deriv_one_of_eq_poly 0 3
        (Polynomial.C (1 / 12) * Polynomial.X + Polynomial.C (7 / 144) * Polynomial.X ^ 2 +
          Polynomial.C (17 / 432) * Polynomial.X ^ 3)
        (fun t ↦ by
          rw [adjugate_fin4_entry_eq, det_four_fin_eq]
          simp [Matrix.updateRow_apply, Matrix.det_fin_three, Fin.succAbove, exampleMatrix]
          ring)]
    simp; ring
  · rw [adjugate_deriv_one_of_eq_poly 2 0
        (Polynomial.C (1 / 12) * Polynomial.X + Polynomial.C (1 / 72) * Polynomial.X ^ 2 +
          Polynomial.C (41 / 1728) * Polynomial.X ^ 3)
        (fun t ↦ by
          rw [adjugate_fin4_entry_eq, det_four_fin_eq]
          simp [Matrix.updateRow_apply, Matrix.det_fin_three, Fin.succAbove, exampleMatrix]
          ring)]
    simp; ring
  · rw [adjugate_deriv_one_of_eq_poly 2 1
        (Polynomial.C (1 / 2) * Polynomial.X - Polynomial.C (5 / 16) * Polynomial.X ^ 2 +
          Polynomial.C (1 / 24) * Polynomial.X ^ 3)
        (fun t ↦ by
          rw [adjugate_fin4_entry_eq, det_four_fin_eq]
          simp [Matrix.updateRow_apply, Matrix.det_fin_three, Fin.succAbove, exampleMatrix]
          ring)]
    simp; ring
  · rw [adjugate_deriv_one_of_eq_poly 2 3
        (Polynomial.C (1 / 12) * Polynomial.X + Polynomial.C (23 / 144) * Polynomial.X ^ 2 -
          Polynomial.C (31 / 432) * Polynomial.X ^ 3)
        (fun t ↦ by
          rw [adjugate_fin4_entry_eq, det_four_fin_eq]
          simp [Matrix.updateRow_apply, Matrix.det_fin_three, Fin.succAbove, exampleMatrix]
          ring)]
    simp; ring

/-- Starting-state dependence of the variance in Remark `\label{eq:efdqs}` (line 521):
on `exampleMatrix`, `stationaryHittingVar ... 0 ≠ stationaryHittingVar ... 2`. -/
theorem stationaryHittingVar_exampleMatrix_ne :
    stationaryHittingVar isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix 0 ≠
      stationaryHittingVar isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix 2 := by
  rcases stationaryDetMeasure_exampleMatrix with ⟨hpi0, hpi1, hpi2, hpi3⟩
  rcases minorDet_exampleMatrix_deriv_one with ⟨hd0, hd1, hd2, hd3⟩
  rcases adjugateOneSubPoly_deriv_one_exampleMatrix_0_and_2 with
    ⟨ha01, ha02, ha03, ha20, ha21, ha23⟩
  have hkac0 : meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 0 0 = 1376 / 209 := by
    have hk := stationaryDetProb_eq_inv_meanHittingTimeReal
      isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix (0 : Fin 4)
    rw [stationaryDetProb_exampleMatrix.1] at hk
    have hpos : (meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 0 0) ≠ 0 := by
      intro hz; rw [hz, inv_zero] at hk; norm_num at hk
    rw [← inv_inv (meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 0 0), ← hk]
    norm_num
  have hkac2 : meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 2 2 = 1376 / 475 := by
    have hk := stationaryDetProb_eq_inv_meanHittingTimeReal
      isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix (2 : Fin 4)
    rw [stationaryDetProb_exampleMatrix.2.2.1] at hk
    have hpos : (meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 2 2) ≠ 0 := by
      intro hz; rw [hz, inv_zero] at hk; norm_num at hk
    rw [← inv_inv (meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 2 2), ← hk]
    norm_num
  have hm01 : meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 0 1 = 40 / 11 := by
    have h := meanHittingTimeReal_eq_of_ne isStochasticMatrix_exampleMatrix
      isIrreducible_exampleMatrix (by decide : (0 : Fin 4) ≠ 1)
    rw [hpi1, ha01, hd1] at h; linarith
  have hm02 : meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 0 2 = 72 / 25 := by
    have h := meanHittingTimeReal_eq_of_ne isStochasticMatrix_exampleMatrix
      isIrreducible_exampleMatrix (by decide : (0 : Fin 4) ≠ 2)
    rw [hpi2, ha02, hd2] at h; linarith
  have hm03 : meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 0 3 = 204 / 37 := by
    have h := meanHittingTimeReal_eq_of_ne isStochasticMatrix_exampleMatrix
      isIrreducible_exampleMatrix (by decide : (0 : Fin 4) ≠ 3)
    rw [hpi3, ha03, hd3] at h; linarith
  have hm20 : meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 2 0 = 2040 / 209 := by
    have h := meanHittingTimeReal_eq_of_ne isStochasticMatrix_exampleMatrix
      isIrreducible_exampleMatrix (by decide : (2 : Fin 4) ≠ 0)
    rw [hpi0, ha20, hd0] at h; linarith
  have hm21 : meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 2 1 = 80 / 33 := by
    have h := meanHittingTimeReal_eq_of_ne isStochasticMatrix_exampleMatrix
      isIrreducible_exampleMatrix (by decide : (2 : Fin 4) ≠ 1)
    rw [hpi1, ha21, hd1] at h; linarith
  have hm23 : meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 2 3 = 180 / 37 := by
    have h := meanHittingTimeReal_eq_of_ne isStochasticMatrix_exampleMatrix
      isIrreducible_exampleMatrix (by decide : (2 : Fin 4) ≠ 3)
    rw [hpi3, ha23, hd3] at h; linarith
  have hs0 : ∑ v : Fin 4, meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 0 v *
      deriv (minorDet exampleMatrix v) 1 = -63743033 / 4639800 := by
    rw [Fin.sum_univ_four, hkac0, hm01, hm02, hm03, hd0, hd1, hd2, hd3]
    norm_num
  have hs2 : ∑ v : Fin 4, meanHittingTimeReal isStochasticMatrix_exampleMatrix 1 2 v *
      deriv (minorDet exampleMatrix v) 1 = -660897929 / 41758200 := by
    rw [Fin.sum_univ_four, hm20, hm21, hkac2, hm23, hd0, hd1, hd2, hd3]
    norm_num
  obtain ⟨C, hC⟩ := exists_const_stationaryHittingVar_add
    isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix
    (by decide : 3 ≤ Fintype.card (Fin 4))
  have hC0 := hC 0
  have hC2 := hC 2
  rw [hs0, detPartitionSum_exampleMatrix] at hC0
  rw [hs2, detPartitionSum_exampleMatrix] at hC2
  intro heq
  rw [heq] at hC0
  linarith

/-- Joint non-vacuity witness on `exampleMatrix`: all hypotheses of the functional Kemeny theorem,
factorial moment identities, variance spread formula, tilted-matrix constancy, and eigenvalue
representation hold simultaneously on a non-degenerate `4 × 4` chain with `det M ≠ 0`. -/
theorem joint_nonvacuity_exampleMatrix :
    IsStochasticMatrix exampleMatrix ∧
    exampleMatrix.IsIrreducible ∧
    exampleMatrix.det ≠ 0 ∧
    (kemenyPoly exampleMatrix).natDegree = 3 ∧
    (∃ lam : Fin 4 → ℂ, IsEigenvalueEnum exampleMatrix lam ∧ lam 0 = 1) ∧
    kemenyWeightedSum isStochasticMatrix_exampleMatrix 1 0 /
      detPartitionSum exampleMatrix = 727 / 172 := by
  have hdet : exampleMatrix.det = 5 / 216 := by
    rw [det_four_fin_eq]
    simp [Matrix.det_fin_three, Fin.succAbove, exampleMatrix]
    norm_num
  refine ⟨isStochasticMatrix_exampleMatrix, isIrreducible_exampleMatrix, ?_, ?_,
    exists_eigenvalueEnum_zero_eq_one isStochasticMatrix_exampleMatrix, ?_⟩
  · rw [hdet]; norm_num
  · rw [show (3 : ℕ) = Fintype.card (Fin 4) - 1 by decide,
      natDegree_kemenyPoly_eq_iff isStochasticMatrix_exampleMatrix, hdet]
    norm_num
  · have hk_num : deriv (fun t : ℝ ↦ t * (kemenyPoly exampleMatrix).eval t) 1 = 133 / 216 := by
      rw [deriv_eq_poly_deriv
        (Polynomial.C (-5 / 216) * Polynomial.X ^ 4 + Polynomial.C (15 / 216) * Polynomial.X ^ 3 -
          Polynomial.C (54 / 216) * Polynomial.X ^ 2 + Polynomial.X)
        (fun t ↦ by rw [exampleMatrix_kemenyPoly_eval t]; simp; ring) 1]
      simp; ring
    have hcor := deriv_id_mul_kemenyPoly_one_eq
      isStochasticMatrix_exampleMatrix isIrreducible_exampleMatrix (0 : Fin 4)
    rcases minorDet_exampleMatrix_deriv_one with ⟨d0, d1, d2, d3⟩
    have hpi_d1 : ∑ v : Fin 4, deriv (minorDet exampleMatrix v) 1 = -11 / 4 := by
      rw [Fin.sum_univ_four, d0, d1, d2, d3]
      norm_num
    have hQ : kemenyWeightedSum isStochasticMatrix_exampleMatrix 1 0 = 727 / 216 := by
      linarith [hcor, hk_num, hpi_d1]
    rw [hQ, detPartitionSum_exampleMatrix]
    norm_num

end NonVacuityAndVariance

/-! ### 4. Genuine-carrier counterexamples for compiled-source discrepancies -/

section ErrataCounterexamples

/-- Counterexample for the strict degree claims at lines 380 (`deg K^{≥ 0} = |V| - 1`) and 507
(`deg K^{≥ 1} = |V|`) of `Main.tex`: on the irreducible `2 × 2` uniform chain
`M = [[1/2, 1/2], [1/2, 1/2]]`, `kemenyPoly M = 1` has degree `0 < 1 = |V| - 1` and
`Polynomial.X * kemenyPoly M` has degree `1 < 2 = |V|`. -/
theorem counterexample_kemenyPoly_natDegree_lt :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ),
      IsStochasticMatrix M ∧ M.IsIrreducible ∧
      (kemenyPoly M).natDegree < Fintype.card (Fin 2) - 1 ∧
      (Polynomial.X * kemenyPoly M).natDegree < Fintype.card (Fin 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1 / 2
  have hM : IsStochasticMatrix M :=
    (isStochasticMatrix_iff M).mpr ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp [M]⟩
  have hIrr : M.IsIrreducible :=
    (Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hM.nonneg).mpr
      ⟨fun i j ↦ Relation.ReflTransGen.single (show 0 < M i j by dsimp [M]; norm_num),
        fun _ ↦ ⟨0, by dsimp [M]; norm_num⟩⟩
  have hdet0 : M.det = 0 := by rw [Matrix.det_fin_two]; simp [M]
  have hk_ne : (kemenyPoly M).natDegree ≠ Fintype.card (Fin 2) - 1 :=
    mt (natDegree_kemenyPoly_eq_iff hM).mp (not_not.mpr hdet0)
  have hk_lt : (kemenyPoly M).natDegree < 1 :=
    lt_of_le_of_ne (natDegree_kemenyPoly_le hM) hk_ne
  have hxk_lt : (Polynomial.X * kemenyPoly M).natDegree < 2 :=
    lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X]; omega)
  exact ⟨M, hM, hIrr, hk_lt, hxk_lt⟩

private noncomputable def ceMatrix2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  match i, j with
  | 0, 0 => 0 | 0, 1 => 1
  | 1, 0 => 1 / 2 | 1, 1 => 1 / 2

private lemma isStochasticMatrix_ceMatrix2 : IsStochasticMatrix ceMatrix2 := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ceMatrix2]
  · fin_cases i <;> norm_num [Fin.sum_univ_two, ceMatrix2]

private lemma isIrreducible_ceMatrix2 : ceMatrix2.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos
    isStochasticMatrix_ceMatrix2.nonneg]
  have h01 : ceMatrix2.supportDigraph.Adj 0 1 := by change 0 < ceMatrix2 0 1; norm_num [ceMatrix2]
  have h10 : ceMatrix2.supportDigraph.Adj 1 0 := by change 0 < ceMatrix2 1 0; norm_num [ceMatrix2]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single h01
    · exact .single h10
    · exact .refl
  · fin_cases i
    · exact ⟨1, by norm_num [ceMatrix2]⟩
    · exact ⟨0, by norm_num [ceMatrix2]⟩

private lemma minorDet_ceMatrix2_0 (x : ℝ) : minorDet ceMatrix2 0 x = 1 - 1 / 2 * x := by
  rw [minorDet_def]
  let e : Fin 1 ≃ {y : Fin 2 // y ≠ 0} :=
    ⟨fun _ ↦ ⟨1, by decide⟩, fun _ ↦ 0,
      fun i ↦ Fin.ext (by omega),
      fun ⟨y, hy⟩ ↦ by fin_cases y <;> first | exact absurd rfl hy | rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_one]
  simp [e, submatrixErase_def, ceMatrix2]
  ring

private lemma minorDet_ceMatrix2_1 (x : ℝ) : minorDet ceMatrix2 1 x = 1 := by
  rw [minorDet_def]
  let e : Fin 1 ≃ {y : Fin 2 // y ≠ 1} :=
    ⟨fun _ ↦ ⟨0, by decide⟩, fun _ ↦ 0,
      fun i ↦ Fin.ext (by omega),
      fun ⟨y, hy⟩ ↦ by fin_cases y <;> first | exact absurd rfl hy | rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_one]
  simp [e, submatrixErase_def, ceMatrix2]

private lemma minorDetC_ceMatrix2_0 (z : ℂ) : minorDetC ceMatrix2 0 z = 1 - z / 2 := by
  rw [minorDetC_def]
  let e : Fin 1 ≃ {y : Fin 2 // y ≠ 0} :=
    ⟨fun _ ↦ ⟨1, by decide⟩, fun _ ↦ 0,
      fun i ↦ Fin.ext (by omega),
      fun ⟨y, hy⟩ ↦ by fin_cases y <;> first | exact absurd rfl hy | rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_one]
  simp [e, submatrixErase_def, ceMatrix2]
  ring

/-- Counterexample for the strict degree equality `deg π_v = |V| - 1` at line 472 of `Main.tex`:
on the irreducible `2 × 2` chain `M = [[0, 1], [1/2, 1/2]]`, deleting row and column `1` leaves
the zero scalar `M 0 0 = 0`, so `minorDetPoly M 1 = 1` has degree `0 < 1 = |V| - 1`. -/
theorem counterexample_minorDetPoly_natDegree_lt :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2),
      IsStochasticMatrix M ∧ M.IsIrreducible ∧
      (minorDetPoly M v).natDegree < Fintype.card (Fin 2) - 1 := by
  have hpi1 : minorDetPoly ceMatrix2 1 = 1 := Polynomial.funext fun x ↦ by
    rw [minorDetPoly_eval, minorDet_ceMatrix2_1, Polynomial.eval_one]
  exact ⟨ceMatrix2, 1, isStochasticMatrix_ceMatrix2, isIrreducible_ceMatrix2,
    by rw [hpi1, Polynomial.natDegree_one]; decide⟩

/-- Counterexample for the missing partition sum `Z` in `\label{eq:geid3}` (line 454 of `Main.tex`):
on the irreducible `2 × 2` chain `M = [[0, 1], [1/2, 1/2]]`, `detPartitionSum M = 3 / 2 ≠ 1`, so
`∑' m, m * kemenyCoeff hM 1 0 m ≠ stationaryHittingMean hM 1 0 + ∑ v, ∑ s ∈ Icc 1 1, ...`. -/
theorem counterexample_eq_geid3_missing_Z :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : IsStochasticMatrix M),
      M.IsIrreducible ∧
      ∑' m : ℕ, (m : ℝ) * kemenyCoeff hM 1 (0 : Fin 2) m ≠
        stationaryHittingMean hM 1 (0 : Fin 2) +
          ∑ v : Fin 2, ∑ s ∈ Finset.Icc 1 (Fintype.card (Fin 2) - 1),
            iteratedDeriv s (minorDet M v) 0 / ((s - 1).factorial : ℝ) := by
  have hM := isStochasticMatrix_ceMatrix2
  have hIrr := isIrreducible_ceMatrix2
  have hZ : detPartitionSum ceMatrix2 = 3 / 2 := by
    rw [detPartitionSum_def, Fin.sum_univ_two, stationaryDetMeasure_def, stationaryDetMeasure_def,
      minorDet_ceMatrix2_0 1, minorDet_ceMatrix2_1 1]
    norm_num
  have hk_pos : 0 < stationaryHittingMean hM 1 (0 : Fin 2) := by
    rw [stationaryHittingMean_def, Fin.sum_univ_two]
    have hm00 : 0 < meanHittingTimeReal hM 1 (0 : Fin 2) 0 := by
      have hkac := stationaryDetProb_eq_inv_meanHittingTimeReal hM hIrr (0 : Fin 2)
      have hp := stationaryDetProb_pos hM hIrr (0 : Fin 2)
      rw [hkac] at hp
      exact inv_pos.mp hp
    have hm01_nonneg : 0 ≤ meanHittingTimeReal hM 1 (0 : Fin 2) 1 := by
      rw [meanHittingTimeReal_def]
      exact integral_nonneg fun k ↦ Nat.cast_nonneg k
    have h0 : 0 < meanHittingTimeReal hM 1 (0 : Fin 2) 0 * stationaryDetProb ceMatrix2 0 :=
      mul_pos hm00 (stationaryDetProb_pos hM hIrr 0)
    have h1 : 0 ≤ meanHittingTimeReal hM 1 (0 : Fin 2) 1 * stationaryDetProb ceMatrix2 1 :=
      mul_nonneg hm01_nonneg (stationaryDetProb_pos hM hIrr 1).le
    linarith
  refine ⟨ceMatrix2, hM, hIrr, fun heq ↦ ?_⟩
  have hgeid := sum_mul_kemenyCoeff_one_eq hM hIrr (0 : Fin 2)
  rw [heq, hZ] at hgeid
  linarith

/-- Counterexample for the claimed `u`-independence in lines 509–511 of `Main.tex`
(`n ≥ |V| + 1`): on the irreducible `2 × 2` chain `M = [[0, 1], [1/2, 1/2]]` at `n = 3 = |V| + 1`,
the `s = 0` falling factorial moment sum evaluates to `2` at `u = 0` and `1` at `u = 1`. -/
theorem counterexample_higher_degree_u_dependent :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : IsStochasticMatrix M),
      M.IsIrreducible ∧
      (∑ v : Fin 2, ((∫ k : ℕ, (k.descFactorial 3 : ℝ) ∂(hittingLaw hM 1 (0 : Fin 2) v)) /
          ((3 : ℕ).factorial : ℝ)) * stationaryDetMeasure M v) ≠
        (∑ v : Fin 2, ((∫ k : ℕ, (k.descFactorial 3 : ℝ) ∂(hittingLaw hM 1 (1 : Fin 2) v)) /
          ((3 : ℕ).factorial : ℝ)) * stationaryDetMeasure M v) := by
  have hM := isStochasticMatrix_ceMatrix2
  have hIrr := isIrreducible_ceMatrix2
  have hd_pi0 : deriv (minorDet ceMatrix2 0) 1 = -1 / 2 := by
    rw [deriv_eq_poly_deriv (Polynomial.C 1 - Polynomial.C (1 / 2) * Polynomial.X)
      (fun t ↦ by rw [minorDet_ceMatrix2_0 t]; simp) 1]
    simp; norm_num
  have hd_pi1 : deriv (minorDet ceMatrix2 1) 1 = 0 := by
    rw [deriv_eq_poly_deriv 1 (fun t ↦ by rw [minorDet_ceMatrix2_1 t]; simp) 1]
    simp
  have hZ : detPartitionSum ceMatrix2 = 3 / 2 := by
    rw [detPartitionSum_def, Fin.sum_univ_two, stationaryDetMeasure_def, stationaryDetMeasure_def,
      minorDet_ceMatrix2_0 1, minorDet_ceMatrix2_1 1]
    norm_num
  have hmean00 : meanHittingTimeReal hM 1 (0 : Fin 2) 0 = 3 := by
    have hkac := stationaryDetProb_eq_inv_meanHittingTimeReal hM hIrr (0 : Fin 2)
    have hprob0 : stationaryDetProb ceMatrix2 0 = 1 / 3 := by
      rw [stationaryDetProb_def, stationaryDetMeasure_def, minorDet_ceMatrix2_0 1, hZ]; norm_num
    rw [hprob0] at hkac
    have hne : meanHittingTimeReal hM 1 (0 : Fin 2) 0 ≠ 0 := fun h ↦ by
      rw [h, inv_zero] at hkac; norm_num at hkac
    rw [← inv_inv (meanHittingTimeReal hM 1 (0 : Fin 2) 0), ← hkac]; norm_num
  have hmean10 : meanHittingTimeReal hM 1 (1 : Fin 2) 0 = 2 := by
    have hm := meanHittingTimeReal_eq_of_ne hM hIrr (by decide : (1 : Fin 2) ≠ 0)
    have hadj10 : (adjugateOneSubPoly ceMatrix2 1 0).derivative.eval 1 = 1 / 2 := by
      have hfun : (fun t : ℝ ↦ (adjugateOneSubPoly ceMatrix2 1 0).eval t) =
          fun t : ℝ ↦ (Polynomial.C (1 / 2 : ℝ) * Polynomial.X).eval t := by
        ext t; rw [adjugateOneSubPoly_eval, Matrix.adjugate_fin_two]; simp [ceMatrix2]; ring
      have hd := congrArg (fun f : ℝ → ℝ ↦ deriv f 1) hfun
      rw [(hasDerivAt_eval_poly (adjugateOneSubPoly ceMatrix2 1 0) 1).deriv,
        (hasDerivAt_eval_poly (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) 1).deriv] at hd
      simpa using hd
    rw [stationaryDetMeasure_def, minorDet_ceMatrix2_0 1, hd_pi0, hadj10] at hm
    linarith
  have hfac2_diff :
      (∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(hittingLaw hM 1 (0 : Fin 2) 0)) ≠
        (∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(hittingLaw hM 1 (1 : Fin 2) 0)) := by
    have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) := by
      simpa [Metric.mem_ball, dist_zero_right] using one_lt_hittingOpenRadius hM hIrr
    have hrel0 : (fun z : ℂ ↦ hittingPgf hM 1 0 0 z * minorDetC ceMatrix2 0 z) =ᶠ[𝓝 (1 : ℂ)]
        fun z : ℂ ↦ minorDetC ceMatrix2 0 z - (1 - z • ceMatrix2.map Complex.ofReal).det := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h1_mem] with z hz
      have hdet := one_sub_hittingPgf_self_mul_minorDetC_eq_det hM hIrr 0 hz
      linear_combination -hdet
    have hrel1 : (fun z : ℂ ↦ hittingPgf hM 1 1 0 z * minorDetC ceMatrix2 0 z) =ᶠ[𝓝 (1 : ℂ)]
        fun z : ℂ ↦ Polynomial.aeval z (adjugateOneSubPoly ceMatrix2 1 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h1_mem] with z hz
      have h01 := hittingPgf_zero_eq_self_sub_add_one hM 1 0 z
      have heq : hittingPgf hM 1 1 0 z = hittingPgf hM 0 1 0 z := by
        simpa using h01.symm
      rw [heq, adjugateOneSubPoly_aeval]
      exact hittingPgf_mul_minorDetC_eq_adjugate_hittingOpenRadius hM hIrr 1 0 hz
    have hdet_poly : ∀ z : ℂ, minorDetC ceMatrix2 0 z -
        (1 - z • ceMatrix2.map Complex.ofReal).det = z ^ 2 / 2 := fun z ↦ by
      rw [minorDetC_ceMatrix2_0 z, Matrix.det_fin_two]
      simp [ceMatrix2]
      ring
    have hadj_poly : ∀ z : ℂ, Polynomial.aeval z (adjugateOneSubPoly ceMatrix2 1 0) =
        z / 2 := fun z ↦ by
      rw [adjugateOneSubPoly_aeval, Matrix.adjugate_fin_two]
      simp [ceMatrix2]
      ring
    have hpi_poly := minorDetC_ceMatrix2_0
    have hdiff_it (u : Fin 2) :=
      iteratedDeriv_fun_mul (𝕜 := ℂ) (n := 2)
        ((analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr 1 u 0 1 h1_mem).contDiffAt.of_le
          le_top)
        ((analyticOnNhd_minorDetC ceMatrix2 0 1 (Set.mem_univ 1)).contDiffAt.of_le le_top)
    have hderiv_gf : ∀ u : Fin 2,
        deriv (hittingPgf hM 1 u 0) 1 = (meanHittingTimeReal hM 1 u 0 : ℂ) := fun u ↦ by
      have hfun : Combinatorics.Analytic.complexPgf (hittingLaw hM 1 u 0) =
          hittingPgf hM 1 u 0 := (funext (hittingPgf_def hM 1 u 0)).symm
      have han := analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr 1 u 0 1 h1_mem
      have hc := Combinatorics.Analytic.deriv_complexPgf_one (μ := hittingLaw hM 1 u 0)
        (hfun ▸ han)
      exact Complex.ext (by rw [Complex.ofReal_re, meanHittingTimeReal_def, hc.2.1, hfun])
        (by rw [Complex.ofReal_im, ← hfun, hc.2.2])
    have hpi_val1 : minorDetC ceMatrix2 0 1 = 1 / 2 := by rw [hpi_poly]; norm_num
    have hpi_d1 : deriv (minorDetC ceMatrix2 0) 1 = -1 / 2 := by
      have heq : minorDetC ceMatrix2 0 = fun z : ℂ ↦
          Polynomial.aeval z (1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X) := funext fun w ↦ by
        rw [hpi_poly w]; simp; ring
      rw [heq, deriv_aeval_poly]
      simp; norm_num
    have hpi_d2 : iteratedDeriv 2 (minorDetC ceMatrix2 0) 1 = 0 := by
      have heq : deriv (minorDetC ceMatrix2 0) = fun _ : ℂ ↦ -1 / 2 := funext fun w ↦ by
        have hw : minorDetC ceMatrix2 0 = fun z : ℂ ↦
            Polynomial.aeval z (1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X) := funext fun z ↦ by
          rw [hpi_poly z]; simp; ring
        rw [hw, deriv_aeval_poly]
        simp; norm_num
      rw [iteratedDeriv_succ, iteratedDeriv_one, heq, deriv_const]
    have h0_it2 :
        iteratedDeriv 2 (fun z : ℂ ↦ hittingPgf hM 1 0 0 z * minorDetC ceMatrix2 0 z) 1 = 1 := by
      have heq : (fun z : ℂ ↦ hittingPgf hM 1 0 0 z * minorDetC ceMatrix2 0 z) =ᶠ[𝓝 (1 : ℂ)]
          fun z : ℂ ↦ z ^ 2 / 2 := hrel0.trans (Eventually.of_forall hdet_poly)
      rw [heq.iteratedDeriv_eq]
      have hd1 : deriv (fun z : ℂ ↦ z ^ 2 / 2) = fun z : ℂ ↦ z := funext fun w ↦ by
        have hd := ((hasDerivAt_pow 2 w).div_const (2 : ℂ)).deriv
        change deriv (fun z : ℂ ↦ z ^ 2 / 2) w = ((2 : ℕ) : ℂ) * w ^ (2 - 1) / 2 at hd
        rw [hd]
        simp [mul_comm]
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_id'']
    have h1_it2 :
        iteratedDeriv 2 (fun z : ℂ ↦ hittingPgf hM 1 1 0 z * minorDetC ceMatrix2 0 z) 1 = 0 := by
      have heq : (fun z : ℂ ↦ hittingPgf hM 1 1 0 z * minorDetC ceMatrix2 0 z) =ᶠ[𝓝 (1 : ℂ)]
          fun z : ℂ ↦ z / 2 := hrel1.trans (Eventually.of_forall hadj_poly)
      rw [heq.iteratedDeriv_eq]
      have hd1 : deriv (fun z : ℂ ↦ z / 2) = fun _ : ℂ ↦ 1 / 2 := funext fun w ↦ by
        exact ((hasDerivAt_id w).div_const (2 : ℂ)).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
    have h0_eq := hdiff_it 0
    have h1_eq := hdiff_it 1
    rw [h0_it2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h0_eq
    rw [h1_it2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1_eq
    simp only [Nat.reduceSub, Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, one_mul, iteratedDeriv_zero, iteratedDeriv_one, hpi_val1, hpi_d1, hpi_d2,
      mul_zero, zero_add] at h0_eq h1_eq
    have hch : ((2 : ℕ).choose 1 : ℂ) = 2 := by norm_num
    rw [hch, hderiv_gf 0, hmean00] at h0_eq
    rw [hch, hderiv_gf 1, hmean10] at h1_eq
    rw [iteratedDeriv_hittingPgf_eq_integral_descFactorial hM hIrr 2 1 0 0] at h0_eq
    rw [iteratedDeriv_hittingPgf_eq_integral_descFactorial hM hIrr 2 1 1 0] at h1_eq
    push_cast at h0_eq h1_eq
    intro heq
    rw [heq] at h0_eq
    have hdiffC : (1 : ℂ) - 0 = 2 * ((3 : ℂ) * (-1 / 2)) - 2 * ((2 : ℂ) * (-1 / 2)) := by
      linear_combination h0_eq - h1_eq
    norm_num at hdiffC
  have hsum_eq := fun u : Fin 2 ↦
    sum_descFactorial_hittingLaw_eq_neg_sum hM hIrr (by decide : Fintype.card (Fin 2) + 1 ≤ 3) u
  have hIcc1 : Finset.Icc 1 (Fintype.card (Fin 2) - 1) = {1} := by decide
  refine ⟨ceMatrix2, hM, hIrr, ?_⟩
  intro heq
  have h0 := hsum_eq 0
  have h1 := hsum_eq 1
  rw [heq, h1] at h0
  simp only [hIcc1, Finset.sum_singleton, Fin.sum_univ_two, Nat.reduceSub, Nat.factorial_two,
    Nat.cast_ofNat, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, hd_pi0, hd_pi1,
    mul_zero, add_zero] at h0
  have hfac_eq :
      (∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(hittingLaw hM 1 (0 : Fin 2) 0)) =
        (∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(hittingLaw hM 1 (1 : Fin 2) 0)) := by
    linarith
  exact hfac2_diff hfac_eq

/-- Counterexample for the printed `(3, 4)` entry of $G^{\ge 0}(x)$ (0-indexed `(2, 3)`) at lines
733–734 of `Main.tex`: at `x = 1 / 2` (inside `B(0, 1)`), the printed numerator
`(-31 * x^2 - 69 * x - 36) * x` produces `-313 / 1871`, whereas
`hittingPgf isStochasticMatrix_exampleMatrix 0 2 3 (1 / 2) = 251 / 1871`. -/
theorem counterexample_exampleMatrix_G34_sign :
    hittingPgf isStochasticMatrix_exampleMatrix 0 2 3 (1 / 2 : ℂ) ≠
      (((-31 * (1 / 2 : ℂ) ^ 2 - 69 * (1 / 2 : ℂ) - 36) * (1 / 2 : ℂ)) /
        (5 * (1 / 2 : ℂ) ^ 3 + 69 * (1 / 2 : ℂ) ^ 2 - 432 * (1 / 2 : ℂ) + 432)) := by
  have hx : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  rw [exampleMatrix_hittingPgf_2_3_repaired hx]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2510_26207

