module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, "Operator
   $\ell^\infty \to \ell^\infty$ norm of products of random matrices", arXiv:2502.06711v2,
   https://arxiv.org/abs/2502.06711v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Foundational Matrix Norm Identities, Rectangular Products, and Balanced Convergence in Probability

This module develops the foundational matrix-norm identities, rectangular matrix product API,
random matrix product constructions, and balanced multi-index convergence in probability used to
study the $\ell^\infty \to \ell^\infty$ operator norm of products of random matrices with
independent and identically distributed entries.

All $\ell^\infty \to \ell^\infty$ matrix operator norms use Mathlib's canonical
`Matrix.Norms.Operator` norm `‖A‖` on `Matrix (Fin m) (Fin n) ℝ`.

## Main declarations

* `linfty_opNorm_eq_sSup_mulVec`, `linfty_opNorm_eq_sup'_sum_abs`,
  `linfty_opNorm_le_iff_of_nonneg`, `sum_abs_le_linfty_opNorm`: operator-supremum and
  row-wise $\ell^1$-norm characterizations of the $\ell^\infty \to \ell^\infty$ norm on
  `Matrix (Fin m) (Fin n) ℝ`.
* `ones`: the $m \times n$ all-ones real matrix $\mathbf{1}_{m,n}$, with algebraic and norm
  identities `ones_def`, `ones_apply`, `ones_transpose`,
  `ones_mul_ones`, `ones_mul_apply`, `mul_ones_apply`,
  `linfty_opNorm_ones`, `linfty_opNorm_ones_mul`,
  `linfty_opNorm_ones_mul_eq_of_pos`, `linfty_opNorm_mul_ones`,
  `inv_mul_linfty_opNorm_mul_ones`, `inv_mul_linfty_opNorm_mul_ones_eq_sup'`,
  `inv_mul_linfty_opNorm_mul_ones_eq_of_pos`, `ones_mul_mul_ones`,
  `linfty_opNorm_ones_mul_mul_ones`, and `linfty_opNorm_mul_ones_mul`.
* `rectProd` and `submatrixFin`: cast-free rectangular products of compatible chains
  of real matrices and finite top-left submatrices of infinite arrays, with `rectProd_def`,
  `rectProd_zero`, `rectProd_one`, `rectProd_succ`, `rectProd_cons`,
  `rectProd_transpose_apply`, `submatrixFin_def`, and `submatrixFin_apply`.
* `randomMatrixProd`: random rectangular matrix products extracted from a family
  of infinite random arrays, with `randomMatrixProd_def`,
  `randomMatrixProd_zero`, `randomMatrixProd_one`,
  `randomMatrixProd_succ`, `randomMatrixProd_cons`,
  `randomMatrixProd_transpose_apply`,
  `aemeasurable_randomMatrixProd_apply`, and
  `aemeasurable_randomMatrixProd`.
* `TendstoInProbBalanced`: convergence in probability along balanced multi-indices
  $n_0 \asymp \cdots \asymp n_{k-1} \to \infty$, together with
  `tendstoInProbBalanced_def`, `tendstoInProbBalanced_iff`,
  `TendstoInProbBalanced.const`, `TendstoInProbBalanced.add`,
  `TendstoInProbBalanced.neg`, `TendstoInProbBalanced.sub`,
  `TendstoInProbBalanced.mul_const`,
  `TendstoInProbBalanced.const_mul`,
  `TendstoInProbBalanced.congr_of_le`,
  `TendstoInProbBalanced.of_sub_zero`, and
  `tendstoInProbBalanced_zero_of_rpow_bound`.

## Source correspondence

Formalizes the foundational definitions and Section 1 algebraic/norm identities of
Jean-Christophe Mourrat, *Operator $\ell^\infty \to \ell^\infty$ norm of products of random
matrices with iid entries* (`arXiv:2502.06711`), `matrix_norms.tex` lines 223--362:

* Equation `\label{e.def.norm}` (lines 224--228): `linfty_opNorm_eq_sSup_mulVec`,
  `linfty_opNorm_eq_sup'_sum_abs`, `linfty_opNorm_le_iff_of_nonneg`,
  `sum_abs_le_linfty_opNorm`.
* Balanced multi-index convergence in probability (lines 246--257):
  `TendstoInProbBalanced` and its algebraic and Markov/Chebyshev API.
* All-ones matrices $\mathbf{1}_{m,n}$ (line 273) and `\label{e.elentary.11}` (line 331):
  `ones` and `ones_mul_ones`.
* Independence of $\|\mathbf{1}_{m,n_0} A\|_{\ell^\infty \to \ell^\infty}$ from $m$,
  `\label{r.triv}` (lines 286--289): `linfty_opNorm_ones_mul` and
  `linfty_opNorm_ones_mul_eq_of_pos`.
* Double all-ones sandwich identities (lines 292--296): `ones_mul_mul_ones` and
  `linfty_opNorm_ones_mul_mul_ones`.
* Independence of $m^{-1} \|A \mathbf{1}_{n_1,m}\|_{\ell^\infty \to \ell^\infty}$ from $m$
  (lines 326--328): `inv_mul_linfty_opNorm_mul_ones`,
  `inv_mul_linfty_opNorm_mul_ones_eq_sup'`, and
  `inv_mul_linfty_opNorm_mul_ones_eq_of_pos`.
* Decomposition of the operator norm across an internal all-ones factor, `\label{l.decomp}` and
  `\label{e.decomp1}` (lines 335--342): `linfty_opNorm_mul_ones_mul`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2502_06711

section LinftyOpNorm

open scoped Matrix.Norms.Operator

/-- The $\ell^\infty \to \ell^\infty$ operator norm of a real $m \times n$ matrix equals the
supremum of `‖A *ᵥ x‖` over all vectors `x : Fin n → ℝ` in the closed $\ell^\infty$ unit ball
`{x | ‖x‖ ≤ 1}`. -/
theorem linfty_opNorm_eq_sSup_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = sSup ((fun x : Fin n → ℝ ↦ ‖A *ᵥ x‖) '' {x | ‖x‖ ≤ 1}) := by
  have hball : ({x : Fin n → ℝ | ‖x‖ ≤ 1} : Set (Fin n → ℝ)) = Metric.closedBall 0 1 := by
    ext x
    simp
  rw [Matrix.linfty_opNorm_eq_opNorm, ← ContinuousLinearMap.sSup_unitClosedBall_eq_norm, hball]
  rfl

/-- For a nonnegative bound `r`, the $\ell^\infty \to \ell^\infty$ operator norm of `A` is at most
`r` if and only if every row $\ell^1$ sum `∑ j, |A i j|` is at most `r`. -/
theorem linfty_opNorm_le_iff_of_nonneg {m n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ≤ r ↔ ∀ i, ∑ j, |A i j| ≤ r := by
  lift r to ℝ≥0 using hr
  rw [Matrix.linfty_opNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp [← NNReal.coe_le_coe, NNReal.coe_sum]

/-- Every row $\ell^1$ sum `∑ j, |A i j|` of a real matrix `A` is bounded above by its
$\ell^\infty \to \ell^\infty$ operator norm `‖A‖`. -/
theorem sum_abs_le_linfty_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ∑ j, |A i j| ≤ ‖A‖ :=
  (linfty_opNorm_le_iff_of_nonneg (norm_nonneg A) A).mp le_rfl i

/-- For `1 ≤ m`, the $\ell^\infty \to \ell^\infty$ operator norm of `A : Matrix (Fin m) (Fin n) ℝ`
equals the maximum over `i : Fin m` of the $\ell^1$ row sum `∑ j, |A i j|`. -/
theorem linfty_opNorm_eq_sup'_sum_abs {m n : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (fun i ↦ ∑ j : Fin n, |A i j|) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun i _ ↦ sum_abs_le_linfty_opNorm A i)
  have hnn : 0 ≤ Finset.univ.sup' hne (fun i ↦ ∑ j : Fin n, |A i j|) :=
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ ∑ j : Fin n, |A i j|) (Finset.mem_univ ⟨0, hm⟩))
  rw [linfty_opNorm_le_iff_of_nonneg hnn]
  exact fun i ↦ Finset.le_sup' (fun i ↦ ∑ j : Fin n, |A i j|) (Finset.mem_univ i)

end LinftyOpNorm

section Ones

/-- The $m \times n$ real matrix $\mathbf{1}_{m,n}$ with all entries equal to `1`. -/
def ones (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1

theorem ones_def (m n : ℕ) : ones m n = Matrix.of fun _ _ ↦ 1 := by
  rfl

@[simp, grind =]
theorem ones_apply (m n : ℕ) (i : Fin m) (j : Fin n) : ones m n i j = 1 := by
  rfl

@[simp, grind =]
theorem ones_transpose (m n : ℕ) : (ones m n)ᵀ = ones n m := by
  ext i j
  simp

/-- Multiplying two compatible all-ones matrices scales the outer all-ones matrix by the shared
inner dimension: $\mathbf{1}_{n_0, n_1} \mathbf{1}_{n_1, n_2} = n_1 \mathbf{1}_{n_0, n_2}$. -/
@[simp, grind =]
theorem ones_mul_ones (n₀ n₁ n₂ : ℕ) :
    ones n₀ n₁ * ones n₁ n₂ = (n₁ : ℝ) • ones n₀ n₂ := by
  ext i j
  simp [Matrix.mul_apply]

/-- Left-multiplying `A` by `ones m n₀` replaces each entry in column `j` by the `j`-th
column sum of `A`. -/
@[simp, grind =]
theorem ones_mul_apply (m n₀ n₁ : ℕ) (A : Matrix (Fin n₀) (Fin n₁) ℝ) (i : Fin m) (j : Fin n₁) :
    (ones m n₀ * A) i j = ∑ k : Fin n₀, A k j := by
  simp [Matrix.mul_apply]

/-- Right-multiplying `A` by `ones n₁ m` replaces each entry in row `i` by the `i`-th row
sum of `A`. -/
@[simp, grind =]
theorem mul_ones_apply (n₀ n₁ m : ℕ) (A : Matrix (Fin n₀) (Fin n₁) ℝ) (i : Fin n₀) (j : Fin m) :
    (A * ones n₁ m) i j = ∑ k : Fin n₁, A i k := by
  simp [Matrix.mul_apply]

/-- Sandwiching a matrix `P` between two all-ones matrices yields the scalar multiple of
`ones n₀ n₃` by the sum of all entries of `P`. -/
theorem ones_mul_mul_ones (n₀ n₁ n₂ n₃ : ℕ) (P : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ones n₀ n₁ * P * ones n₂ n₃ =
      (∑ i : Fin n₁, ∑ j : Fin n₂, P i j) • ones n₀ n₃ := by
  ext i j
  simp [Finset.sum_comm]

section OnesNorm

open scoped Matrix.Norms.Operator

/-- For `1 ≤ m`, the $\ell^\infty \to \ell^\infty$ operator norm of `ones m n` equals `n`. -/
theorem linfty_opNorm_ones {m n : ℕ} (hm : 1 ≤ m) :
    ‖ones m n‖ = (n : ℝ) := by
  rw [linfty_opNorm_eq_sup'_sum_abs hm]
  simp

/-- For `1 ≤ m`, left-multiplying `A` by `ones m n₀` gives a matrix whose
$\ell^\infty \to \ell^\infty$ operator norm equals the sum of the absolute column sums of `A`,
independently of `m`. -/
theorem linfty_opNorm_ones_mul {m n₀ n₁ : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin n₀) (Fin n₁) ℝ) :
    ‖ones m n₀ * A‖ = ∑ j : Fin n₁, |∑ i : Fin n₀, A i j| := by
  rw [linfty_opNorm_eq_sup'_sum_abs hm]
  simp

/-- For `1 ≤ m` and `1 ≤ m'`, the $\ell^\infty \to \ell^\infty$ operator norm of
`ones m n₀ * A` does not depend on the outer row dimension `m`. -/
theorem linfty_opNorm_ones_mul_eq_of_pos {m m' n₀ n₁ : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (A : Matrix (Fin n₀) (Fin n₁) ℝ) :
    ‖ones m n₀ * A‖ = ‖ones m' n₀ * A‖ :=
  (linfty_opNorm_ones_mul hm A).trans (linfty_opNorm_ones_mul hm' A).symm

/-- Right-multiplying `A` by `ones n₁ m` yields an $\ell^\infty \to \ell^\infty$ operator
norm equal to `m` times the maximum absolute row sum of `A`. -/
theorem linfty_opNorm_mul_ones (n₀ n₁ m : ℕ) (A : Matrix (Fin n₀) (Fin n₁) ℝ) :
    ‖A * ones n₁ m‖ =
      (m : ℝ) * ((Finset.univ : Finset (Fin n₀)).sup fun i ↦ ‖∑ j : Fin n₁, A i j‖₊ : ℝ≥0) := by
  rw [Matrix.linfty_opNorm_def]
  have hrow : (Finset.univ : Finset (Fin n₀)).sup (fun i ↦ ∑ k : Fin m,
        ‖(A * ones n₁ m) i k‖₊) =
      (m : ℝ≥0) * (Finset.univ : Finset (Fin n₀)).sup (fun i ↦ ‖∑ j : Fin n₁, A i j‖₊) := by
    rw [NNReal.mul_finset_sup]
    congr 1 with i
    simp
  rw [hrow, NNReal.coe_mul, NNReal.coe_natCast]

/-- For `1 ≤ m`, multiplying `‖A * ones n₁ m‖` by `m⁻¹` recovers the maximum absolute row
sum of `A`, independently of `m`. -/
theorem inv_mul_linfty_opNorm_mul_ones {n₀ n₁ m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin n₀) (Fin n₁) ℝ) :
    (m : ℝ)⁻¹ * ‖A * ones n₁ m‖ =
      ((Finset.univ : Finset (Fin n₀)).sup fun i ↦ ‖∑ j : Fin n₁, A i j‖₊ : ℝ≥0) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [linfty_opNorm_mul_ones, inv_mul_cancel_left₀ hm0]

/-- When `1 ≤ n₀` and `1 ≤ m`, `(m : ℝ)⁻¹ * ‖A * ones n₁ m‖` equals the `Finset.sup'` over
rows `i : Fin n₀` of the absolute row sum `|∑ j, A i j|`. -/
theorem inv_mul_linfty_opNorm_mul_ones_eq_sup' {n₀ n₁ m : ℕ} (hn₀ : 1 ≤ n₀) (hm : 1 ≤ m)
    (A : Matrix (Fin n₀) (Fin n₁) ℝ) :
    (m : ℝ)⁻¹ * ‖A * ones n₁ m‖ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn₀⟩⟩)
        (fun i ↦ |∑ j : Fin n₁, A i j|) := by
  have hne : (Finset.univ : Finset (Fin n₀)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn₀⟩⟩
  rw [inv_mul_linfty_opNorm_mul_ones hm]
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun i hi ↦ ?_)
  · have hnn : 0 ≤ Finset.univ.sup' hne (fun i ↦ |∑ j : Fin n₁, A i j|) :=
      (abs_nonneg _).trans
        (Finset.le_sup' (fun i ↦ |∑ j : Fin n₁, A i j|) (Finset.mem_univ ⟨0, hn₀⟩))
    lift Finset.univ.sup' hne (fun i ↦ |∑ j : Fin n₁, A i j|) to ℝ≥0 using hnn with s hs
    rw [NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i hi
    rw [← NNReal.coe_le_coe, hs, coe_nnNorm, Real.norm_eq_abs]
    exact Finset.le_sup' (fun i ↦ |∑ j : Fin n₁, A i j|) hi
  · rw [← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun i : Fin n₀ ↦ ‖∑ j : Fin n₁, A i j‖₊) hi

/-- For `1 ≤ m` and `1 ≤ m'`, the normalized operator norm `(m : ℝ)⁻¹ * ‖A * ones n₁ m‖` is
independent of the outer column dimension `m`. -/
theorem inv_mul_linfty_opNorm_mul_ones_eq_of_pos {n₀ n₁ m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (A : Matrix (Fin n₀) (Fin n₁) ℝ) :
    (m : ℝ)⁻¹ * ‖A * ones n₁ m‖ = (m' : ℝ)⁻¹ * ‖A * ones n₁ m'‖ :=
  (inv_mul_linfty_opNorm_mul_ones hm A).trans (inv_mul_linfty_opNorm_mul_ones hm' A).symm

/-- For `1 ≤ n₀`, the $\ell^\infty \to \ell^\infty$ operator norm of
`ones n₀ n₁ * P * ones n₂ n₃` equals `n₃` times the absolute value of the sum of all
entries of `P`. -/
theorem linfty_opNorm_ones_mul_mul_ones {n₀ n₁ n₂ n₃ : ℕ} (hn₀ : 1 ≤ n₀)
    (P : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ‖ones n₀ n₁ * P * ones n₂ n₃‖ =
      (n₃ : ℝ) * |∑ i : Fin n₁, ∑ j : Fin n₂, P i j| := by
  rw [ones_mul_mul_ones, norm_smul, Real.norm_eq_abs, linfty_opNorm_ones hn₀, mul_comm]

/-- Decomposition of the $\ell^\infty \to \ell^\infty$ operator norm across an internal all-ones
factor: for `1 ≤ n₂`,
`‖A * ones n₁ n₂ * B‖ = n₂⁻¹ * ‖A * ones n₁ n₂‖ * ‖ones n₂ n₂ * B‖`. -/
theorem linfty_opNorm_mul_ones_mul {n₀ n₁ n₂ n₃ : ℕ} (hn₂ : 1 ≤ n₂)
    (A : Matrix (Fin n₀) (Fin n₁) ℝ) (B : Matrix (Fin n₂) (Fin n₃) ℝ) :
    ‖A * ones n₁ n₂ * B‖ =
      (n₂ : ℝ)⁻¹ * ‖A * ones n₁ n₂‖ * ‖ones n₂ n₂ * B‖ := by
  have hentry (i : Fin n₀) (l : Fin n₃) :
      (A * ones n₁ n₂ * B) i l =
        (∑ j : Fin n₁, A i j) * (∑ k : Fin n₂, B k l) := by
    simp [Matrix.mul_apply, Finset.mul_sum]
  have hBnn : (‖ones n₂ n₂ * B‖₊ : ℝ) = ∑ l : Fin n₃, |∑ k : Fin n₂, B k l| := by
    simpa only [coe_nnNorm] using linfty_opNorm_ones_mul hn₂ B
  have hsup : ((Finset.univ : Finset (Fin n₀)).sup fun i ↦
        ∑ l : Fin n₃, ‖(A * ones n₁ n₂ * B) i l‖₊) =
      ((Finset.univ : Finset (Fin n₀)).sup fun i ↦ ‖∑ j : Fin n₁, A i j‖₊) *
        ‖ones n₂ n₂ * B‖₊ := by
    symm
    rw [NNReal.finset_sup_mul]
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    rw [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_sum, hBnn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs, hentry, abs_mul]
  rw [Matrix.linfty_opNorm_def, hsup, NNReal.coe_mul,
    ← inv_mul_linfty_opNorm_mul_ones hn₂ A, coe_nnNorm]

end OnesNorm

end Ones

section RectProd

/-- Cast-free product $M_0 M_1 \cdots M_{p-1}$ of a chain of `p` rectangular real matrices with
dimension sequence `dims : Fin (p + 1) → ℕ`. -/
def rectProd : {p : ℕ} → {dims : Fin (p + 1) → ℕ} →
    ((r : Fin p) → Matrix (Fin (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩))
      (Fin (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)) ℝ) →
    Matrix (Fin (dims ⟨0, Nat.zero_lt_succ p⟩)) (Fin (dims ⟨p, Nat.lt_succ_self p⟩)) ℝ
  | 0, _, _ => 1
  | p + 1, dims, M =>
      rectProd (dims := fun q ↦ dims ⟨q.1, Nat.lt_succ_of_lt q.2⟩)
        (fun r ↦ M ⟨r.1, Nat.lt_succ_of_lt r.2⟩) *
      M ⟨p, Nat.lt_succ_self p⟩

theorem rectProd_def {p : ℕ} {dims : Fin (p + 1) → ℕ}
    (M : (r : Fin p) → Matrix (Fin (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩))
      (Fin (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)) ℝ) :
    rectProd M =
      match p, dims, M with
      | 0, _, _ => 1
      | p + 1, dims, M =>
          rectProd (dims := fun q ↦ dims ⟨q.1, Nat.lt_succ_of_lt q.2⟩)
            (fun r ↦ M ⟨r.1, Nat.lt_succ_of_lt r.2⟩) *
          M ⟨p, Nat.lt_succ_self p⟩ := by
  cases p <;> rfl

@[simp, grind =]
theorem rectProd_zero {dims : Fin 1 → ℕ}
    (M : (r : Fin 0) → Matrix (Fin (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩))
      (Fin (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)) ℝ) :
    rectProd M = 1 := by
  rfl

@[simp, grind =]
theorem rectProd_one {dims : Fin 2 → ℕ}
    (M : (r : Fin 1) → Matrix (Fin (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩))
      (Fin (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)) ℝ) :
    rectProd M = M ⟨0, Nat.zero_lt_succ 0⟩ := by
  exact Matrix.one_mul _

/-- Right-splitting recursion for `rectProd`: a product of `p + 1` matrices factors as the
product of the first `p` matrices times the last matrix. -/
theorem rectProd_succ {p : ℕ} {dims : Fin (p + 2) → ℕ}
    (M : (r : Fin (p + 1)) → Matrix (Fin (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩))
      (Fin (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)) ℝ) :
    rectProd M =
      rectProd (dims := fun q ↦ dims ⟨q.1, Nat.lt_succ_of_lt q.2⟩)
        (fun r ↦ M ⟨r.1, Nat.lt_succ_of_lt r.2⟩) *
      M ⟨p, Nat.lt_succ_self p⟩ := by
  rfl

/-- Left-splitting recursion for `rectProd`: a product of `p + 1` matrices factors as the
first matrix times the product of the remaining `p` matrices. -/
theorem rectProd_cons :
    {p : ℕ} → {dims : Fin (p + 2) → ℕ} →
    (M : (r : Fin (p + 1)) → Matrix (Fin (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩))
      (Fin (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)) ℝ) →
    rectProd M =
      M ⟨0, Nat.zero_lt_succ p⟩ *
      rectProd (dims := fun q ↦ dims ⟨q.1 + 1, Nat.succ_lt_succ q.2⟩)
        (fun r ↦ M ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)
  | 0, _, M => by simp
  | p + 1, dims, M =>
      (congrArg (· * M ⟨p + 1, Nat.lt_succ_self (p + 1)⟩)
        (rectProd_cons (p := p) (dims := fun q ↦ dims ⟨q.1, Nat.lt_succ_of_lt q.2⟩)
          (fun r ↦ M ⟨r.1, Nat.lt_succ_of_lt r.2⟩))).trans
        (Matrix.mul_assoc _ _ _)

private lemma rectProd_congr_apply {p : ℕ} {dims₁ dims₂ : Fin (p + 1) → ℕ} (hdims : dims₁ = dims₂)
    {M₁ : (r : Fin p) → Matrix (Fin (dims₁ ⟨r.1, Nat.lt_succ_of_lt r.2⟩))
      (Fin (dims₁ ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)) ℝ}
    {M₂ : (r : Fin p) → Matrix (Fin (dims₂ ⟨r.1, Nat.lt_succ_of_lt r.2⟩))
      (Fin (dims₂ ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)) ℝ}
    (hM : ∀ (r : Fin p) (a : ℕ) (ha₁ : a < dims₁ ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
      (ha₂ : a < dims₂ ⟨r.1, Nat.lt_succ_of_lt r.2⟩) (b : ℕ)
      (hb₁ : b < dims₁ ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)
      (hb₂ : b < dims₂ ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩),
      M₁ r ⟨a, ha₁⟩ ⟨b, hb₁⟩ = M₂ r ⟨a, ha₂⟩ ⟨b, hb₂⟩)
    {i₁ : Fin (dims₁ ⟨0, Nat.zero_lt_succ p⟩)} {i₂ : Fin (dims₂ ⟨0, Nat.zero_lt_succ p⟩)}
    (hi : i₁.1 = i₂.1)
    {j₁ : Fin (dims₁ ⟨p, Nat.lt_succ_self p⟩)} {j₂ : Fin (dims₂ ⟨p, Nat.lt_succ_self p⟩)}
    (hj : j₁.1 = j₂.1) :
    rectProd M₁ i₁ j₁ = rectProd M₂ i₂ j₂ := by
  subst hdims
  obtain rfl : i₁ = i₂ := Fin.ext hi
  obtain rfl : j₁ = j₂ := Fin.ext hj
  have hMeq : M₁ = M₂ := by
    funext r
    ext a b
    exact hM r a.1 a.2 a.2 b.1 b.2 b.2
  rw [hMeq]

private lemma matrix_chain_entry_congr {m : ℕ} {dims : Fin (m + 1) → ℕ}
    (M : (r : Fin m) → Matrix (Fin (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩))
      (Fin (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)) ℝ)
    {r₁ r₂ : Fin m} (hr : r₁.1 = r₂.1) {a b : ℕ}
    (hb₁ : b < dims ⟨r₁.1, Nat.lt_succ_of_lt r₁.2⟩)
    (hb₂ : b < dims ⟨r₂.1, Nat.lt_succ_of_lt r₂.2⟩)
    (ha₁ : a < dims ⟨r₁.1 + 1, Nat.succ_lt_succ r₁.2⟩)
    (ha₂ : a < dims ⟨r₂.1 + 1, Nat.succ_lt_succ r₂.2⟩) :
    M r₁ ⟨b, hb₁⟩ ⟨a, ha₁⟩ = M r₂ ⟨b, hb₂⟩ ⟨a, ha₂⟩ := by
  obtain rfl : r₁ = r₂ := Fin.ext hr
  rfl

/-- Entrywise transpose identity for `rectProd`: the `(j, i)` entry of `(rectProd M)ᵀ`
equals the `(j, i)` entry of the `rectProd` of the reversed chain of transposed factor matrices. -/
theorem rectProd_transpose_apply :
    {p : ℕ} → {dims : Fin (p + 1) → ℕ} →
    (M : (r : Fin p) → Matrix (Fin (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩))
      (Fin (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)) ℝ) →
    (i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩)) →
    (j : Fin (dims ⟨p, Nat.lt_succ_self p⟩)) →
    (rectProd M)ᵀ j i =
      rectProd (p := p) (dims := fun q : Fin (p + 1) ↦ dims ⟨p - q.1, by omega⟩)
        (fun r : Fin p ↦ Matrix.of fun a b ↦
          M ⟨p - 1 - r.1, by omega⟩
            ⟨b.1, by convert b.2 using 2; ext; simp only; omega⟩
            ⟨a.1, by convert a.2 using 2; ext; simp only; omega⟩)
        j ⟨i.1, by convert i.2 using 2; ext; simp only; omega⟩
  | 0, _, M, i, j => by
      rw [rectProd_zero, Matrix.transpose_one]
      rfl
  | p + 1, dims, M, i, j => by
      rw [rectProd_succ, Matrix.transpose_mul, Matrix.mul_apply,
        rectProd_cons (p := p) (dims := fun q : Fin (p + 2) ↦ dims ⟨p + 1 - q.1, by omega⟩),
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg₂ (· * ·) rfl ?_
      refine (rectProd_transpose_apply
        (dims := fun q ↦ dims ⟨q.1, Nat.lt_succ_of_lt q.2⟩)
        (fun r ↦ M ⟨r.1, Nat.lt_succ_of_lt r.2⟩) i k).trans ?_
      refine rectProd_congr_apply ?_ ?_ (by rfl) (by rfl)
      · funext q
        congr 1
        ext
        simp only
        omega
      · intro r a ha₁ ha₂ b hb₁ hb₂
        simp only [Matrix.of_apply]
        exact matrix_chain_entry_congr M (by simp only; omega) _ _ _ _

/-- Top-left $m \times n$ finite submatrix extracted from an infinite real array `A : ℕ → ℕ → ℝ`. -/
def submatrixFin (A : ℕ → ℕ → ℝ) (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i.1 j.1

theorem submatrixFin_def (A : ℕ → ℕ → ℝ) (m n : ℕ) :
    submatrixFin A m n = Matrix.of fun i j ↦ A i.1 j.1 := by
  rfl

@[simp, grind =]
theorem submatrixFin_apply (A : ℕ → ℕ → ℝ) (m n : ℕ) (i : Fin m) (j : Fin n) :
    submatrixFin A m n i j = A i.1 j.1 := by
  rfl

end RectProd


section RandomMatrixProd

/-- Realization-wise rectangular product $A^{(0)}(\omega) \cdots A^{(p-1)}(\omega)$ of top-left
finite submatrices of `p` infinite random arrays `A : Fin p → ℕ → ℕ → Ω → ℝ` with dimension
sequence `dims : Fin (p + 1) → ℕ`. -/
def randomMatrixProd {Ω : Type*} {p : ℕ} (A : Fin p → ℕ → ℕ → Ω → ℝ)
    (dims : Fin (p + 1) → ℕ) (ω : Ω) :
    Matrix (Fin (dims ⟨0, Nat.zero_lt_succ p⟩)) (Fin (dims ⟨p, Nat.lt_succ_self p⟩)) ℝ :=
  rectProd fun r ↦ Matrix.of fun i j ↦ A r i.1 j.1 ω

theorem randomMatrixProd_def {Ω : Type*} {p : ℕ} (A : Fin p → ℕ → ℕ → Ω → ℝ)
    (dims : Fin (p + 1) → ℕ) (ω : Ω) :
    randomMatrixProd A dims ω =
      rectProd fun r ↦ Matrix.of fun i j ↦ A r i.1 j.1 ω := by
  rfl

@[simp, grind =]
theorem randomMatrixProd_zero {Ω : Type*} (A : Fin 0 → ℕ → ℕ → Ω → ℝ)
    (dims : Fin 1 → ℕ) (ω : Ω) :
    randomMatrixProd A dims ω = 1 := by
  rfl

@[simp, grind =]
theorem randomMatrixProd_one {Ω : Type*} (A : Fin 1 → ℕ → ℕ → Ω → ℝ)
    (dims : Fin 2 → ℕ) (ω : Ω) :
    randomMatrixProd A dims ω = Matrix.of fun i j ↦ A 0 i.1 j.1 ω :=
  rectProd_one _

/-- Right-splitting recursion for `randomMatrixProd`. -/
theorem randomMatrixProd_succ {Ω : Type*} {p : ℕ} (A : Fin (p + 1) → ℕ → ℕ → Ω → ℝ)
    (dims : Fin (p + 2) → ℕ) (ω : Ω) :
    randomMatrixProd A dims ω =
      randomMatrixProd (fun r ↦ A ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
        (fun q ↦ dims ⟨q.1, Nat.lt_succ_of_lt q.2⟩) ω *
      Matrix.of fun i j ↦ A ⟨p, Nat.lt_succ_self p⟩ i.1 j.1 ω := by
  rfl

/-- Left-splitting recursion for `randomMatrixProd`. -/
theorem randomMatrixProd_cons {Ω : Type*} {p : ℕ} (A : Fin (p + 1) → ℕ → ℕ → Ω → ℝ)
    (dims : Fin (p + 2) → ℕ) (ω : Ω) :
    randomMatrixProd A dims ω =
      (Matrix.of fun i j ↦ A ⟨0, Nat.zero_lt_succ p⟩ i.1 j.1 ω) *
      randomMatrixProd (fun r ↦ A ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)
        (fun q ↦ dims ⟨q.1 + 1, Nat.succ_lt_succ q.2⟩) ω :=
  rectProd_cons _

/-- Entrywise transpose identity for `randomMatrixProd`: transposing the product
reverses the order of the random arrays and swaps the row and column indices of each array. -/
theorem randomMatrixProd_transpose_apply {Ω : Type*} {p : ℕ} (A : Fin p → ℕ → ℕ → Ω → ℝ)
    (dims : Fin (p + 1) → ℕ) (ω : Ω)
    (i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩))
    (j : Fin (dims ⟨p, Nat.lt_succ_self p⟩)) :
    (randomMatrixProd A dims ω)ᵀ j i =
      randomMatrixProd (p := p) (fun r : Fin p ↦ fun a b ω' ↦ A ⟨p - 1 - r.1, by omega⟩ b a ω')
        (fun q : Fin (p + 1) ↦ dims ⟨p - q.1, by omega⟩) ω
        j ⟨i.1, by convert i.2 using 2; ext; simp only; omega⟩ := by
  simpa only [randomMatrixProd_def, Matrix.of_apply] using
    rectProd_transpose_apply (fun r ↦ Matrix.of fun a b ↦ A r a.1 b.1 ω) i j

/-- If every entry of `A` is `μ`-a.e. measurable, then each `(i, j)` entry of
`randomMatrixProd A dims` is `μ`-a.e. measurable. -/
theorem aemeasurable_randomMatrixProd_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} :
    {p : ℕ} → {A : Fin p → ℕ → ℕ → Ω → ℝ} → (dims : Fin (p + 1) → ℕ) →
    (∀ r i j, AEMeasurable (A r i j) μ) →
    (i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩)) →
    (j : Fin (dims ⟨p, Nat.lt_succ_self p⟩)) →
    AEMeasurable (fun ω ↦ randomMatrixProd A dims ω i j) μ
  | 0, _, _, _, i, j => by
      simp only [randomMatrixProd_zero]
      exact aemeasurable_const
  | p + 1, A, dims, hA, i, j => by
      simp only [randomMatrixProd_succ, Matrix.mul_apply, Matrix.of_apply]
      exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
        (aemeasurable_randomMatrixProd_apply
          (fun q ↦ dims ⟨q.1, Nat.lt_succ_of_lt q.2⟩)
          (fun r a b ↦ hA ⟨r.1, Nat.lt_succ_of_lt r.2⟩ a b) i k).mul
          (hA ⟨p, Nat.lt_succ_self p⟩ k.1 j.1)

/-- If every entry of `A` is `μ`-a.e. measurable, then the matrix-valued random variable
`randomMatrixProd A dims` is `μ`-a.e. measurable. -/
theorem aemeasurable_randomMatrixProd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {A : Fin p → ℕ → ℕ → Ω → ℝ} (dims : Fin (p + 1) → ℕ)
    (hA : ∀ r i j, AEMeasurable (A r i j) μ) :
    AEMeasurable (randomMatrixProd A dims) μ := by
  have hfun : AEMeasurable (fun ω i j ↦ randomMatrixProd A dims ω i j) μ :=
    aemeasurable_pi_iff.mpr fun i ↦
      aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_randomMatrixProd_apply dims hA i j
  exact (Matrix.measurable_of _ _ ℝ).comp_aemeasurable hfun

end RandomMatrixProd

section TendstoInProbBalanced

/-- Convergence in probability of a multi-indexed family `U : (Fin k → ℕ) → Ω → ℝ` to `X : Ω → ℝ`
along balanced dimension regimes $n_0 \asymp \cdots \asymp n_{k-1} \to \infty$: for every ratio
bound `C : ℝ` and tolerances `ε > 0`, `δ > 0`, there exists `N : ℕ` such that whenever `N ≤ n q`
and `(n q : ℝ) ≤ C * (n q' : ℝ)` for all `q, q'`, the tail measure
`μ.real {ω | ε ≤ |U n ω - X ω|}` is at most `δ`. -/
def TendstoInProbBalanced {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k : ℕ}
    (U : (Fin k → ℕ) → Ω → ℝ) (X : Ω → ℝ) : Prop :=
  ∀ (C : ℝ), ∀ ε > 0, ∀ δ > 0, ∃ N : ℕ, ∀ n : Fin k → ℕ,
    (∀ q, N ≤ n q) → (∀ q q', (n q : ℝ) ≤ C * (n q' : ℝ)) →
      μ.real {ω | ε ≤ |U n ω - X ω|} ≤ δ

theorem tendstoInProbBalanced_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k : ℕ}
    (U : (Fin k → ℕ) → Ω → ℝ) (X : Ω → ℝ) :
    TendstoInProbBalanced μ U X =
      ∀ (C : ℝ), ∀ ε > 0, ∀ δ > 0, ∃ N : ℕ, ∀ n : Fin k → ℕ,
        (∀ q, N ≤ n q) → (∀ q q', (n q : ℝ) ≤ C * (n q' : ℝ)) →
          μ.real {ω | ε ≤ |U n ω - X ω|} ≤ δ := by
  rfl

@[simp, grind =]
theorem tendstoInProbBalanced_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k : ℕ}
    (U : (Fin k → ℕ) → Ω → ℝ) (X : Ω → ℝ) :
    TendstoInProbBalanced μ U X ↔
      ∀ (C : ℝ), ∀ ε > 0, ∀ δ > 0, ∃ N : ℕ, ∀ n : Fin k → ℕ,
        (∀ q, N ≤ n q) → (∀ q q', (n q : ℝ) ≤ C * (n q' : ℝ)) →
          μ.real {ω | ε ≤ |U n ω - X ω|} ≤ δ := by
  rfl

/-- Constant multi-indexed families converge in probability to themselves along balanced regimes. -/
theorem TendstoInProbBalanced.const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k : ℕ}
    (X : Ω → ℝ) :
    TendstoInProbBalanced μ (fun _ : Fin k → ℕ ↦ X) X := by
  intro _ ε hε _ hδ
  refine ⟨0, fun _ _ _ ↦ ?_⟩
  have hempty : {ω : Ω | ε ≤ |X ω - X ω|} = ∅ := by
    ext ω
    simp [hε.not_ge]
  rw [hempty, measureReal_empty]
  exact hδ.le

/-- Balanced convergence in probability is preserved under pointwise addition on finite measure
spaces. -/
theorem TendstoInProbBalanced.add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {k : ℕ} {U V : (Fin k → ℕ) → Ω → ℝ} {X Y : Ω → ℝ}
    (hU : TendstoInProbBalanced μ U X) (hV : TendstoInProbBalanced μ V Y) :
    TendstoInProbBalanced μ (fun n ω ↦ U n ω + V n ω) (fun ω ↦ X ω + Y ω) := by
  intro C ε hε δ hδ
  obtain ⟨N₁, hN₁⟩ := hU C (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := hV C (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun n hn hbal ↦ ?_⟩
  have hsub : {ω : Ω | ε ≤ |(U n ω + V n ω) - (X ω + Y ω)|} ⊆
      {ω : Ω | ε / 2 ≤ |U n ω - X ω|} ∪ {ω : Ω | ε / 2 ≤ |V n ω - Y ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    have htri : |(U n ω + V n ω) - (X ω + Y ω)| ≤ |U n ω - X ω| + |V n ω - Y ω| := by
      have heq : (U n ω + V n ω) - (X ω + Y ω) = (U n ω - X ω) + (V n ω - Y ω) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith [hlt.1, hlt.2]
  calc
    μ.real {ω | ε ≤ |(U n ω + V n ω) - (X ω + Y ω)|}
      ≤ μ.real ({ω | ε / 2 ≤ |U n ω - X ω|} ∪ {ω | ε / 2 ≤ |V n ω - Y ω|}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | ε / 2 ≤ |U n ω - X ω|} + μ.real {ω | ε / 2 ≤ |V n ω - Y ω|} :=
        measureReal_union_le _ _
    _ ≤ δ / 2 + δ / 2 :=
        add_le_add
          (hN₁ n (fun q ↦ (le_max_left _ _).trans (hn q)) hbal)
          (hN₂ n (fun q ↦ (le_max_right _ _).trans (hn q)) hbal)
    _ = δ := add_halves δ

/-- Balanced convergence in probability is preserved under right multiplication by a real
constant. -/
theorem TendstoInProbBalanced.mul_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {U : (Fin k → ℕ) → Ω → ℝ} {X : Ω → ℝ}
    (hU : TendstoInProbBalanced μ U X) (c : ℝ) :
    TendstoInProbBalanced μ (fun n ω ↦ U n ω * c) (fun ω ↦ X ω * c) := by
  by_cases hc : c = 0
  · subst hc
    simpa only [mul_zero] using TendstoInProbBalanced.const μ (k := k) (fun _ ↦ 0)
  · intro C ε hε δ hδ
    have hcp : 0 < |c| := abs_pos.mpr hc
    obtain ⟨N, hN⟩ := hU C (ε / |c|) (div_pos hε hcp) δ hδ
    refine ⟨N, fun n hn hbal ↦ ?_⟩
    have hset : {ω : Ω | ε ≤ |U n ω * c - X ω * c|} = {ω : Ω | ε / |c| ≤ |U n ω - X ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ← sub_mul, abs_mul, div_le_iff₀ hcp]
    rw [hset]
    exact hN n hn hbal

/-- Balanced convergence in probability is preserved under left multiplication by a real
constant. -/
theorem TendstoInProbBalanced.const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {U : (Fin k → ℕ) → Ω → ℝ} {X : Ω → ℝ}
    (hU : TendstoInProbBalanced μ U X) (c : ℝ) :
    TendstoInProbBalanced μ (fun n ω ↦ c * U n ω) (fun ω ↦ c * X ω) := by
  simpa only [mul_comm _ c] using hU.mul_const c

/-- Balanced convergence in probability is preserved under pointwise negation. -/
theorem TendstoInProbBalanced.neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {U : (Fin k → ℕ) → Ω → ℝ} {X : Ω → ℝ}
    (hU : TendstoInProbBalanced μ U X) :
    TendstoInProbBalanced μ (fun n ω ↦ -U n ω) (fun ω ↦ -X ω) := by
  simpa only [mul_neg_one] using hU.mul_const (-1)

/-- Balanced convergence in probability is preserved under pointwise subtraction on finite measure
spaces. -/
theorem TendstoInProbBalanced.sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {k : ℕ} {U V : (Fin k → ℕ) → Ω → ℝ} {X Y : Ω → ℝ}
    (hU : TendstoInProbBalanced μ U X) (hV : TendstoInProbBalanced μ V Y) :
    TendstoInProbBalanced μ (fun n ω ↦ U n ω - V n ω) (fun ω ↦ X ω - Y ω) := by
  simpa only [sub_eq_add_neg] using hU.add hV.neg

/-- Balanced convergence in probability is invariant under modifying `U n` once all coordinates of
`n` exceed a fixed threshold `N₀`. -/
theorem TendstoInProbBalanced.congr_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {U V : (Fin k → ℕ) → Ω → ℝ} {X : Ω → ℝ}
    (hU : TendstoInProbBalanced μ U X) {N₀ : ℕ}
    (hUV : ∀ n : Fin k → ℕ, (∀ q, N₀ ≤ n q) → U n = V n) :
    TendstoInProbBalanced μ V X := by
  intro C ε hε δ hδ
  obtain ⟨N, hN⟩ := hU C ε hε δ hδ
  refine ⟨max N N₀, fun n hn hbal ↦ ?_⟩
  rw [← hUV n fun q ↦ (le_max_right _ _).trans (hn q)]
  exact hN n (fun q ↦ (le_max_left _ _).trans (hn q)) hbal

/-- If `U n - V n` converges to `0` in probability along balanced regimes and `V n` converges to
`X`, then `U n` converges to `X`. -/
theorem TendstoInProbBalanced.of_sub_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {k : ℕ} {U V : (Fin k → ℕ) → Ω → ℝ} {X : Ω → ℝ}
    (hsub : TendstoInProbBalanced μ (fun n ω ↦ U n ω - V n ω) (fun _ ↦ 0))
    (hV : TendstoInProbBalanced μ V X) :
    TendstoInProbBalanced μ U X := by
  simpa only [sub_add_cancel, zero_add] using hsub.add hV

/-- Markov/Chebyshev criterion for balanced convergence in probability to `0`: if for every ratio
bound `C`, the `r`-th absolute moment `∫ ω, |U n ω| ^ r ∂μ` (`0 < r`) decays at least as fast as
`M * (n q₀ : ℝ) ^ (-γ)` (`0 < γ`) for large balanced `n`, then `U` converges to `0` in probability
along balanced regimes. -/
theorem tendstoInProbBalanced_zero_of_rpow_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {U : (Fin k → ℕ) → Ω → ℝ} (q₀ : Fin k) {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hbound : ∀ C : ℝ, ∃ M : ℝ, ∃ N₀ : ℕ, ∀ n : Fin k → ℕ,
      (∀ q, N₀ ≤ n q) → (∀ q q', (n q : ℝ) ≤ C * (n q' : ℝ)) →
        Integrable (fun ω ↦ |U n ω| ^ r) μ ∧
          ∫ ω, |U n ω| ^ r ∂μ ≤ M * (n q₀ : ℝ) ^ (-γ)) :
    TendstoInProbBalanced μ U (fun _ ↦ 0) := by
  intro C ε hε δ hδ
  obtain ⟨M, N₀, hM⟩ := hbound C
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hεr : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  have htend : Filter.Tendsto (fun m : ℕ ↦ M' / ε ^ r * (m : ℝ) ^ (-γ))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul (M' / ε ^ r)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 δ hδ)
  refine ⟨max (max N₀ N₁) 1, fun n hn hbal ↦ ?_⟩
  have hn₀ : ∀ q, N₀ ≤ n q := fun q ↦
    ((le_max_left N₀ N₁).trans (le_max_left _ 1)).trans (hn q)
  have hn₁ : N₁ ≤ n q₀ :=
    ((le_max_right N₀ N₁).trans (le_max_left _ 1)).trans (hn q₀)
  obtain ⟨hint, hint_le⟩ := hM n hn₀ hbal
  have hset : {ω : Ω | ε ≤ |U n ω - 0|} = {ω : Ω | ε ^ r ≤ |U n ω| ^ r} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_zero, Real.rpow_le_rpow_iff hε.le (abs_nonneg _) hr]
  have hmarkov : ε ^ r * μ.real {ω | ε ^ r ≤ |U n ω| ^ r} ≤ ∫ ω, |U n ω| ^ r ∂μ :=
    mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) r) hint (ε ^ r)
  have hrpow_nonneg : 0 ≤ (n q₀ : ℝ) ^ (-γ) := Real.rpow_nonneg (Nat.cast_nonneg _) (-γ)
  have hle_M' : M * (n q₀ : ℝ) ^ (-γ) ≤ M' * (n q₀ : ℝ) ^ (-γ) :=
    mul_le_mul_of_nonneg_right (le_max_left M 1) hrpow_nonneg
  have hprob : μ.real {ω | ε ≤ |U n ω - 0|} ≤ M' / ε ^ r * (n q₀ : ℝ) ^ (-γ) := by
    rw [hset, div_mul_eq_mul_div, le_div_iff₀ hεr, mul_comm]
    exact hmarkov.trans (hint_le.trans hle_M')
  exact hprob.trans (hN₁ (n q₀) hn₁).le

end TendstoInProbBalanced

end Papers.arxiv_2502_06711
