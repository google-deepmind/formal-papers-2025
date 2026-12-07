module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Sun, Alex Markham, Pratik Misra,
   Carsten Marr, "Addressing pitfalls in implicit unobserved confounding synthesis using
   explicit block hierarchical ancestral sampling", arXiv:2503.09194 (v2),
   https://arxiv.org/abs/2503.09194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Spectral Bounds for Diagonally Dominant Covariance and Precision Matrices

Formalization of Sections 3.1--3.3 (with Appendix E proofs) of *Addressing pitfalls in implicit
unobserved confounding synthesis using explicit block hierarchical ancestral sampling*
(`arXiv:2503.09194v2`) under standard Lean axioms.

## Main declarations

- **Section 3.1**: `rowDomMargin_real_eq`, `isRowDiagDominant_real_iff`, `HasUnitMarginDiagDom`
  & `HasUnitMarginDiagDom.posDef` (Corollary 2), `nonDiagDomPosDefCounterexample`,
  `exists_posDef_offDiag_ne_zero_not_isRowDiagDominant` (Remark 5), `corrScaleDiag`, `corrMatrix`,
  `isRowDiagDominant_corrMatrix_of_const_diag` &
  `isStrictlyRowDiagDominant_corrMatrix_of_const_diag` (Proposition 6).
- **Section 3.2**: `hasEigenvalue_of_mulVec_eq_smul`, `exists_eigenvector_of_hasEigenvalue`,
  `hasEigenvalue_isHermitian_eigenvalues`, `dotProduct_self_pos_of_ne_zero`,
  `abs_eigenvalue_le_two_mul_sup_diag_of_isRowDiagDominant` &
  `pos_and_sup_abs_eigenvalues_le_two_mul_sup_diag` (Lemma 2),
  `abs_eigenvalue_le_two_of_isRowDiagDominant_corr` &
  `pos_and_sup_abs_eigenvalues_le_two_of_corr` (Corollary 3), `sum_eigenvalues_eq_card_of_corr`,
  `eigenvalues_mem_Icc_zero_card_of_posSemidef_corr`, `allOnesCorrMatrix` (Remark 6).
- **Section 3.3 (Lemma 3, Remark 7, Remark 9, Rayleigh)**:
  `abs_eigenvalue_inv_le_of_pos_le_rowDomMargin`, `abs_eigenvalue_inv_le_sup_inv_rowDomMargin`,
  `abs_eigenvalue_inv_lt_one_of_one_lt_rowDomMargin`,
  `unitMarginDiagDom_inv_eigenvalue_eq_one_witness` (Lemma 3),
  `abs_sub_eigenvalue_le_sqrt_two_mul_card` (Remark 7),
  `diag_congruence_strictlyRowDiagDominant_fin2`, `posSemidef_congruence`,
  `posDef_congruence_of_isUnit`, `exists_isRowDiagDominant_congruent_not_isRowDiagDominant`,
  `diagPowMatrix`, `diagPowMatrix_congruence_isStrictlyRowDiagDominant_iff`,
  `exists_diagPowMatrix_congruence_strictlyRowDiagDominant`, `nonDiagDomFin3Witness`,
  `nonDiagDomFin3Witness_diagPowMatrix_congruence` (Remark 9), Rayleigh bounds
  `isHermitian_rayleigh_le_of_eigenvalues_le`, `isHermitian_le_rayleigh_of_le_eigenvalues`,
  `exists_eigenvalue_ge_rayleigh`, `exists_hasEigenvalue_ge_rayleigh`, `posDef_inv_rayleigh_bounds`,
  `posDef_rayleigh_le_two_mul_sup_diag`, `posDef_inv_rayleigh_ge_inv_two_mul_sup_diag`,
  `posDef_inv_rayleigh_le_sup_inv_rowDomMargin`.
- **Section 3.3 (Remark 8 / Hillar--Lin--Wibisono)**: `hillarBound`, `hillarBound_pos`,
  `inv_mul_card_sub_two_lt_hillarBound`, `hillarExtremalMatrix`, `hillarExtremalMatrix_inv`,
  `hillarExtremalMatrix_inv_rowSum_abs_eq`, `sub_hillarExtremalMatrix_posSemidef`,
  `quadForm_ge_of_isRowDiagDominant_pos_entries`, `posDef_of_isRowDiagDominant_pos_entries`,
  `isUnit_of_isRowDiagDominant_pos_entries`, `eigenvalue_inv_lt_hillarBound_of_pos_entries`,
  `eigenvalue_inv_mem_Icc_hillarBound_of_pos_entries`,
  `dotProduct_mulVec_eq_rowDomMargin_add_offDiag`,
  `inv_abs_lt_diag_of_isRowDiagDominant_pos_entries`, `inv_rowSum_abs_le_hillarBound_of_sign_split`,
  `inv_rowSum_abs_le_hillarBound_of_card_eq_three`, `inv_rowSum_abs_le_hillarBound_of_card_eq_four`,
  `abs_eigenvalue_le_of_rowSum_abs_le`, `eigenvalue_inv_mem_Icc_hillarBound_of_infNorm_bound`.

## Source correspondence

- `sem_diag_dom_construct.tex`: Corollary 2, Definition 7, Remark 5, Definition 8,
  Proposition 6.
- `previous_dgp_sem.tex` & `app_proof.tex`: Lemma 2, Corollary 3, Remark 6, Lemma 3, Remark 7,
  Remark 8, Remark 9.
-/

public section

namespace Papers.arxiv_2503_09194

open Matrix

/-! ### Section 3.1: Construction of a diagonally dominant covariance matrix $\Omega$ -/

section DiagDomConstruct

variable {n : Type*}

/-- For a real square matrix $\Omega$, `Ω.rowDomMargin i` equals
$|\Omega_{i,i}| - \sum_{j \neq i} |\Omega_{i,j}|$ (Definition 7). -/
theorem rowDomMargin_real_eq [Fintype n] [DecidableEq n] (Ω : Matrix n n ℝ) (i : n) :
    Ω.rowDomMargin i = |Ω i i| - ∑ j ∈ Finset.univ.erase i, |Ω i j| := by
  simp [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def, Real.norm_eq_abs]

/-- Row diagonal dominance (Definition 7) for a real square matrix $\Omega$. -/
theorem isRowDiagDominant_real_iff [Fintype n] [DecidableEq n] (Ω : Matrix n n ℝ) :
    Ω.IsRowDiagDominant ↔ ∀ i : n, 0 ≤ |Ω i i| - ∑ j ∈ Finset.univ.erase i, |Ω i j| := by
  rw [Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg]
  exact forall_congr' fun i ↦ by rw [rowDomMargin_real_eq]

/-- Unit-margin diagonal dominance of Corollary 2: symmetric with
$\Omega_{i,i} = 1 + \sum_{j \neq i} |\Omega_{i,j}|$ for every $i$. -/
@[expose] def HasUnitMarginDiagDom [Fintype n] [DecidableEq n] (Ω : Matrix n n ℝ) : Prop :=
  Ω.IsSymm ∧ ∀ i : n, Ω i i = 1 + Ω.offDiagRowSum i

/-- Definitional expansion of `HasUnitMarginDiagDom`. -/
theorem hasUnitMarginDiagDom_def [Fintype n] [DecidableEq n] (Ω : Matrix n n ℝ) :
    HasUnitMarginDiagDom Ω ↔ Ω.IsSymm ∧ ∀ i : n, Ω i i = 1 + Ω.offDiagRowSum i := Iff.rfl

/-- Characterization of `HasUnitMarginDiagDom`. -/
@[simp, grind =] theorem hasUnitMarginDiagDom_iff [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ} :
    HasUnitMarginDiagDom Ω ↔ Ω.IsSymm ∧ ∀ i : n, Ω i i = 1 + Ω.offDiagRowSum i := Iff.rfl

/-- A matrix satisfying `HasUnitMarginDiagDom` is symmetric. -/
theorem HasUnitMarginDiagDom.isSymm [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (h : HasUnitMarginDiagDom Ω) : Ω.IsSymm := h.1

/-- A matrix satisfying `HasUnitMarginDiagDom` is Hermitian over `ℝ`. -/
theorem HasUnitMarginDiagDom.isHermitian [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (h : HasUnitMarginDiagDom Ω) : Ω.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact h.1

/-- Every diagonal entry of a matrix satisfying `HasUnitMarginDiagDom` is at least `1`. -/
theorem HasUnitMarginDiagDom.one_le_diag [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (h : HasUnitMarginDiagDom Ω) (i : n) : 1 ≤ Ω i i := by
  rw [h.2 i]; linarith [Ω.offDiagRowSum_nonneg i]

/-- Every diagonal entry of a matrix satisfying `HasUnitMarginDiagDom` is strictly positive. -/
theorem HasUnitMarginDiagDom.diag_pos [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (h : HasUnitMarginDiagDom Ω) (i : n) : 0 < Ω i i := zero_lt_one.trans_le (h.one_le_diag i)

/-- Every row diagonal dominance margin of a matrix satisfying `HasUnitMarginDiagDom` equals `1`. -/
theorem HasUnitMarginDiagDom.rowDomMargin_eq_one [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (h : HasUnitMarginDiagDom Ω) (i : n) : Ω.rowDomMargin i = 1 := by
  rw [Matrix.rowDomMargin_def, Real.norm_eq_abs, abs_of_pos (h.diag_pos i), h.2 i]; ring

/-- A matrix satisfying `HasUnitMarginDiagDom` is strictly row diagonally dominant. -/
theorem HasUnitMarginDiagDom.isStrictlyRowDiagDominant [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} (h : HasUnitMarginDiagDom Ω) : Ω.IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦ by
    rw [h.rowDomMargin_eq_one i]; exact zero_lt_one

/-- A matrix satisfying `HasUnitMarginDiagDom` is weakly row diagonally dominant. -/
theorem HasUnitMarginDiagDom.isRowDiagDominant [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (h : HasUnitMarginDiagDom Ω) : Ω.IsRowDiagDominant :=
  h.isStrictlyRowDiagDominant.isRowDiagDominant

/-- **Corollary 2**: Any symmetric real matrix $\Omega$ constructed via
$\Omega_{i,i} = 1 + \sum_{j \neq i} |\Omega_{i,j}|$ is positive definite. -/
theorem HasUnitMarginDiagDom.posDef [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (h : HasUnitMarginDiagDom Ω) : Ω.PosDef :=
  h.isHermitian.posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ (h.diag_pos i).le) h.isStrictlyRowDiagDominant

/-- The $2 \times 2$ covariance matrix $\begin{pmatrix} 1/10 & 1/5 \\ 1/5 & 10 \end{pmatrix}$,
positive definite but not row diagonally dominant. -/
noncomputable def nonDiagDomPosDefCounterexample : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ) / 10, 1 / 5], ![1 / 5, 10]]

/-- Definitional expansion of `nonDiagDomPosDefCounterexample`. -/
theorem nonDiagDomPosDefCounterexample_def :
    nonDiagDomPosDefCounterexample = Matrix.of ![![(1 : ℝ) / 10, 1 / 5], ![1 / 5, 10]] := by rfl

/-- `nonDiagDomPosDefCounterexample` is symmetric. -/
theorem nonDiagDomPosDefCounterexample_isSymm : nonDiagDomPosDefCounterexample.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `nonDiagDomPosDefCounterexample` has nonzero off-diagonal entries. -/
theorem nonDiagDomPosDefCounterexample_offDiag_ne_zero :
    nonDiagDomPosDefCounterexample 0 1 ≠ 0 := by change ((1 : ℝ) / 5) ≠ 0; norm_num

/-- `nonDiagDomPosDefCounterexample` is positive definite. -/
theorem nonDiagDomPosDefCounterexample_posDef : nonDiagDomPosDefCounterexample.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact nonDiagDomPosDefCounterexample_isSymm) fun x hx ↦ ?_
  rw [show star x ⬝ᵥ (nonDiagDomPosDefCounterexample *ᵥ x) =
      (1 / 10 : ℝ) * (x 0 + 2 * x 1) ^ 2 + (48 / 5 : ℝ) * (x 1) ^ 2 by
    simp [nonDiagDomPosDefCounterexample, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [hx1]; nlinarith [sq_pos_of_ne_zero hx0]
  · nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0 + 2 * x 1)]

private lemma offDiagRowSum_fin2_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.offDiagRowSum 0 = |A 0 1| := by
  rw [Matrix.offDiagRowSum_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    Finset.sum_singleton, Real.norm_eq_abs]

private lemma offDiagRowSum_fin2_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.offDiagRowSum 1 = |A 1 0| := by
  rw [Matrix.offDiagRowSum_def, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
    Finset.sum_singleton, Real.norm_eq_abs]

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := fun i ↦ by
  fin_cases i; exacts [h0, h1]

/-- `nonDiagDomPosDefCounterexample` is not row diagonally dominant. -/
theorem nonDiagDomPosDefCounterexample_not_isRowDiagDominant :
    ¬ nonDiagDomPosDefCounterexample.IsRowDiagDominant := fun hdom ↦ by
  have h0 := hdom 0; rw [offDiagRowSum_fin2_zero, Real.norm_eq_abs] at h0
  change |(1 : ℝ) / 5| ≤ |(1 : ℝ) / 10| at h0; norm_num at h0

/-- **Remark 5**: Diagonally dominant matrices form a strict subset of the bidirected positive
definite cone. -/
theorem exists_posDef_offDiag_ne_zero_not_isRowDiagDominant :
    ∃ Ω : Matrix (Fin 2) (Fin 2) ℝ,
      Ω.IsSymm ∧ Ω.PosDef ∧ Ω 0 1 ≠ 0 ∧ ¬ Ω.IsRowDiagDominant :=
  ⟨nonDiagDomPosDefCounterexample, nonDiagDomPosDefCounterexample_isSymm,
    nonDiagDomPosDefCounterexample_posDef, nonDiagDomPosDefCounterexample_offDiag_ne_zero,
    nonDiagDomPosDefCounterexample_not_isRowDiagDominant⟩

/-- The diagonal scaling matrix $\mathrm{diag}((\sqrt{\Omega_{i,i}})^{-1})$ (Definition 8). -/
noncomputable def corrScaleDiag [DecidableEq n] (Ω : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (Ω i i))⁻¹

/-- Definitional expansion of `corrScaleDiag`. -/
theorem corrScaleDiag_def [DecidableEq n] (Ω : Matrix n n ℝ) :
    corrScaleDiag Ω = Matrix.diagonal fun i ↦ (Real.sqrt (Ω i i))⁻¹ := by rfl

/-- `corrScaleDiag Ω` is symmetric. -/
@[simp, grind =] theorem corrScaleDiag_transpose [DecidableEq n] (Ω : Matrix n n ℝ) :
    (corrScaleDiag Ω)ᵀ = corrScaleDiag Ω := by simp [corrScaleDiag]

/-- The correlation matrix $R_\Omega = \mathrm{diag}(\Omega)^{-1/2} \Omega
\mathrm{diag}(\Omega)^{-1/2}$ (Definition 8). -/
noncomputable def corrMatrix [Fintype n] [DecidableEq n] (Ω : Matrix n n ℝ) : Matrix n n ℝ :=
  corrScaleDiag Ω * Ω * corrScaleDiag Ω

/-- Definitional expansion of `corrMatrix`. -/
theorem corrMatrix_def [Fintype n] [DecidableEq n] (Ω : Matrix n n ℝ) :
    corrMatrix Ω = corrScaleDiag Ω * Ω * corrScaleDiag Ω := by rfl

/-- Entrywise formula for `corrMatrix`. -/
@[simp, grind =] theorem corrMatrix_apply [Fintype n] [DecidableEq n] (Ω : Matrix n n ℝ)
    (i j : n) : corrMatrix Ω i j = Ω i j / (Real.sqrt (Ω i i) * Real.sqrt (Ω j j)) := by
  simp only [corrMatrix, corrScaleDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_inv_mul]
  ring

/-- When $\Omega_{i,i} > 0$, the $i$-th diagonal entry of `corrMatrix Ω` is `1`. -/
theorem corrMatrix_diag [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ} {i : n} (h : 0 < Ω i i) :
    corrMatrix Ω i i = 1 := by rw [corrMatrix_apply, Real.mul_self_sqrt h.le, div_self h.ne']

/-- If $\Omega$ is symmetric, then `corrMatrix Ω` is symmetric. -/
theorem corrMatrix_isSymm [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ} (h : Ω.IsSymm) :
    (corrMatrix Ω).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, corrMatrix_apply, corrMatrix_apply,
    show Ω j i = Ω i j from congr_fun (congr_fun h i) j, mul_comm (Real.sqrt (Ω j j))]

/-- With positive diagonal entries, `corrMatrix Ω` preserves the nonzero support of $\Omega$. -/
theorem corrMatrix_apply_ne_zero_iff [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (h : ∀ k : n, 0 < Ω k k) (i j : n) : corrMatrix Ω i j ≠ 0 ↔ Ω i j ≠ 0 := by
  rw [corrMatrix_apply, div_ne_zero_iff]
  exact and_iff_left (mul_ne_zero (Real.sqrt_pos.mpr (h i)).ne' (Real.sqrt_pos.mpr (h j)).ne')

/-- If $\Omega$ has constant positive diagonal $c > 0$, then `corrMatrix Ω = c⁻¹ • Ω`. -/
theorem corrMatrix_eq_smul_of_const_diag [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ} {c : ℝ}
    (hc : 0 < c) (hdiag : ∀ i : n, Ω i i = c) : corrMatrix Ω = c⁻¹ • Ω := by
  ext i j; rw [corrMatrix_apply, hdiag i, hdiag j, Real.mul_self_sqrt hc.le, Matrix.smul_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- Row dominance margin of `corrMatrix Ω` under constant positive diagonal $c > 0$. -/
theorem rowDomMargin_corrMatrix_of_const_diag [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    {c : ℝ} (hc : 0 < c) (hdiag : ∀ i : n, Ω i i = c) (i : n) :
    (corrMatrix Ω).rowDomMargin i = c⁻¹ * Ω.rowDomMargin i := by
  rw [show corrMatrix Ω = Matrix.diagonal (fun _ : n ↦ c⁻¹) * Ω by
      rw [corrMatrix_eq_smul_of_const_diag hc hdiag]; ext r s; simp,
    Matrix.rowDomMargin_diagonal_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]

/-- **Proposition 6**: A row diagonally dominant matrix with constant positive diagonal has a row
diagonally dominant correlation matrix. -/
theorem isRowDiagDominant_corrMatrix_of_const_diag [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    {c : ℝ} (hc : 0 < c) (hdiag : ∀ i : n, Ω i i = c) (hdom : Ω.IsRowDiagDominant) :
    (corrMatrix Ω).IsRowDiagDominant :=
  Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg.mpr fun i ↦ by
    rw [rowDomMargin_corrMatrix_of_const_diag hc hdiag i]
    exact mul_nonneg (inv_nonneg.mpr hc.le)
      (Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg.mp hdom i)

/-- **Proposition 6 (strict variant)**: A strictly row diagonally dominant matrix with constant
positive diagonal has a strictly row diagonally dominant correlation matrix. -/
theorem isStrictlyRowDiagDominant_corrMatrix_of_const_diag [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} {c : ℝ} (hc : 0 < c) (hdiag : ∀ i : n, Ω i i = c)
    (hdom : Ω.IsStrictlyRowDiagDominant) : (corrMatrix Ω).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦ by
    rw [rowDomMargin_corrMatrix_of_const_diag hc hdiag i]
    exact mul_pos (inv_pos.mpr hc) (Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mp hdom i)

end DiagDomConstruct

/-! ### Section 3.2: Spectrum restrictions due to a diagonally dominant $\Omega$ matrix -/

section SpectrumRestrictions

variable {n : Type*}

/-- If $v \neq 0$ satisfies $A v = \mu v$, then $\mu$ is an eigenvalue of `Matrix.toLin' A`. -/
theorem hasEigenvalue_of_mulVec_eq_smul [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0) (heq : A *ᵥ v = μ • v) :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
  Module.End.hasEigenvalue_iff.mpr fun hbot ↦ hv <| by
    have hmem : v ∈ Module.End.eigenspace (Matrix.toLin' A) μ := by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, heq]
    rwa [hbot, Submodule.mem_bot] at hmem

/-- Every eigenvalue $\mu$ of `Matrix.toLin' A` admits a nonzero eigenvector $v$. -/
theorem exists_eigenvector_of_hasEigenvalue [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  obtain ⟨v, hv⟩ := hμ.exists_hasUnifEigenvector; exact ⟨v, hv.2, hv.apply_eq_smul⟩

/-- Every spectral-theorem eigenvalue `hA.eigenvalues i` is an eigenvalue of `Matrix.toLin' A`. -/
theorem hasEigenvalue_isHermitian_eigenvalues [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i) := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
  exact hA.eigenvalues_mem_spectrum_real i

/-- Every nonzero real vector $v \in \mathbb{R}^n$ satisfies $v \cdot v > 0$. -/
theorem dotProduct_self_pos_of_ne_zero [Fintype n] {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩

/-- For row diagonally dominant $\Omega$, any $\mu$ in the $i$-th Gershgorin disc satisfies
$|\mu| \le 2 |\Omega_{i,i}|$ (Lemma 2 step). -/
theorem abs_le_two_mul_abs_diag_of_mem_gershgorinDisc [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} (hdom : Ω.IsRowDiagDominant) {i : n} {μ : ℝ}
    (hμ : μ ∈ Ω.gershgorinDisc i) : |μ| ≤ 2 * |Ω i i| := by
  rw [Matrix.mem_gershgorinDisc_iff, Real.norm_eq_abs] at hμ
  have hdi : Ω.offDiagRowSum i ≤ |Ω i i| := by simpa [Real.norm_eq_abs] using hdom i
  linarith [show |μ| ≤ |μ - Ω i i| + |Ω i i| by simpa using abs_add_le (μ - Ω i i) (Ω i i)]

/-- **Lemma 2 (eigenvalue form)**: Every real eigenvalue $\mu$ of row diagonally dominant $\Omega$
satisfies $|\mu| \le 2 \max_i |\Omega_{i,i}|$. -/
theorem abs_eigenvalue_le_two_mul_sup_diag_of_isRowDiagDominant [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} (hdom : Ω.IsRowDiagDominant) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' Ω) μ)
    (hne : (Finset.univ : Finset n).Nonempty) :
    |μ| ≤ 2 * Finset.univ.sup' hne fun i ↦ |Ω i i| := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinDisc_of_hasEigenvalue hμ
  linarith [abs_le_two_mul_abs_diag_of_mem_gershgorinDisc hdom hi,
    Finset.le_sup' (fun k ↦ |Ω k k|) (Finset.mem_univ i)]

/-- **Lemma 2**: For positive definite row diagonally dominant $\Omega$, the spectral radius
satisfies $0 < \rho(\Omega) \le 2 \max_i |\Omega_{i,i}|$. -/
theorem pos_and_sup_abs_eigenvalues_le_two_mul_sup_diag [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} (hΩ : Ω.PosDef) (hdom : Ω.IsRowDiagDominant)
    (hne : (Finset.univ : Finset n).Nonempty) :
    0 < (Finset.univ.sup' hne fun i ↦ |hΩ.isHermitian.eigenvalues i|) ∧
      (Finset.univ.sup' hne fun i ↦ |hΩ.isHermitian.eigenvalues i|) ≤
        2 * Finset.univ.sup' hne fun i ↦ |Ω i i| :=
  ⟨let ⟨i₀, hi₀⟩ := hne
   (abs_pos.mpr (hΩ.eigenvalues_pos i₀).ne').trans_le
     (Finset.le_sup' (fun i ↦ |hΩ.isHermitian.eigenvalues i|) hi₀),
   Finset.sup'_le hne _ fun i _ ↦ abs_eigenvalue_le_two_mul_sup_diag_of_isRowDiagDominant hdom
     (hasEigenvalue_isHermitian_eigenvalues hΩ.isHermitian i) hne⟩

/-- **Corollary 3 (eigenvalue form)**: Every real eigenvalue $\mu$ of a row diagonally dominant
correlation matrix ($R_{i,i} = 1$) satisfies $|\mu| \le 2$. -/
theorem abs_eigenvalue_le_two_of_isRowDiagDominant_corr [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hdom : R.IsRowDiagDominant) (hdiag : ∀ i : n, R i i = 1) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' R) μ) : |μ| ≤ 2 := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinDisc_of_hasEigenvalue hμ
  simpa [hdiag i] using abs_le_two_mul_abs_diag_of_mem_gershgorinDisc hdom hi

/-- **Corollary 3**: A positive definite row diagonally dominant correlation matrix satisfies
$0 < \rho(R) \le 2$. -/
theorem pos_and_sup_abs_eigenvalues_le_two_of_corr [Fintype n] [DecidableEq n] {R : Matrix n n ℝ}
    (hR : R.PosDef) (hdom : R.IsRowDiagDominant) (hdiag : ∀ i : n, R i i = 1)
    (hne : (Finset.univ : Finset n).Nonempty) :
    0 < (Finset.univ.sup' hne fun i ↦ |hR.isHermitian.eigenvalues i|) ∧
      (Finset.univ.sup' hne fun i ↦ |hR.isHermitian.eigenvalues i|) ≤ 2 := by
  obtain ⟨hpos, hle⟩ := pos_and_sup_abs_eigenvalues_le_two_mul_sup_diag hR hdom hne
  have hsup : (Finset.univ.sup' hne fun i ↦ |R i i|) = 1 := by simp [hdiag]
  exact ⟨hpos, by linarith⟩

/-- **Remark 6**: The eigenvalues of a Hermitian correlation matrix sum to $|V|$. -/
theorem sum_eigenvalues_eq_card_of_corr [Fintype n] [DecidableEq n] {R : Matrix n n ℝ}
    (hR : R.IsHermitian) (hdiag : ∀ i : n, R i i = 1) :
    ∑ i : n, hR.eigenvalues i = Fintype.card n := by
  have htr : R.trace = Fintype.card n := by simp [Matrix.trace, Matrix.diag, hdiag]
  rw [← htr, hR.trace_eq_sum_eigenvalues]; simp

/-- **Remark 6**: Every eigenvalue of a positive semidefinite correlation matrix lies in
$[0, |V|]$. -/
theorem eigenvalues_mem_Icc_zero_card_of_posSemidef_corr [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosSemidef) (hdiag : ∀ i : n, R i i = 1) (i : n) :
    0 ≤ hR.isHermitian.eigenvalues i ∧ hR.isHermitian.eigenvalues i ≤ Fintype.card n := by
  refine ⟨hR.eigenvalues_nonneg i, ?_⟩
  rw [← sum_eigenvalues_eq_card_of_corr hR.isHermitian hdiag]
  exact Finset.single_le_sum (fun j _ ↦ hR.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- All-ones correlation matrix $J \in \mathbb{R}^{n \times n}$ with $J_{i,j} = 1$ (Remark 6). -/
def allOnesCorrMatrix (n : Type*) : Matrix n n ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `allOnesCorrMatrix`. -/
theorem allOnesCorrMatrix_def (n : Type*) :
    allOnesCorrMatrix n = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `allOnesCorrMatrix`. -/
@[simp, grind =] theorem allOnesCorrMatrix_apply (i j : n) :
    allOnesCorrMatrix n i j = 1 := by rfl

/-- `allOnesCorrMatrix n` is positive semidefinite. -/
theorem allOnesCorrMatrix_posSemidef : (allOnesCorrMatrix n).PosSemidef := by
  refine ⟨by ext i j; rfl, fun x ↦ ?_⟩
  have hsq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * allOnesCorrMatrix n i j * xj) =
      (x.sum fun i xi ↦ xi) ^ 2 := by
    simp only [allOnesCorrMatrix_apply, RCLike.star_def, conj_trivial, mul_one, sq,
      Finsupp.sum_mul, Finsupp.mul_sum]; simp_rw [mul_comm]
  rw [hsq]; exact sq_nonneg _

/-- Over a nonempty finite type $n$, `allOnesCorrMatrix n` has eigenvalue $|V|$. -/
theorem allOnesCorrMatrix_hasEigenvalue_card [Fintype n] [DecidableEq n] [Nonempty n] :
    Module.End.HasEigenvalue (Matrix.toLin' (allOnesCorrMatrix n)) (Fintype.card n : ℝ) := by
  refine hasEigenvalue_of_mulVec_eq_smul (v := fun _ : n ↦ (1 : ℝ)) ?_
    (by ext i; simp [mulVec, dotProduct])
  obtain ⟨i₀⟩ := ‹Nonempty n›; exact fun h0 ↦ one_ne_zero (congr_fun h0 i₀)

/-- When $|V| \ge 3$, `allOnesCorrMatrix n` is not row diagonally dominant. -/
theorem allOnesCorrMatrix_not_isRowDiagDominant [Fintype n] [DecidableEq n]
    (hcard : 3 ≤ Fintype.card n) : ¬ (allOnesCorrMatrix n).IsRowDiagDominant := fun hdom ↦ by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card n)
  have hi₀ := hdom i₀; rw [Matrix.offDiagRowSum_def] at hi₀
  simp only [allOnesCorrMatrix_apply, norm_one, Finset.sum_const, Finset.mem_univ,
    Finset.card_erase_of_mem, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card n), Nat.cast_one] at hi₀
  have h3 : (3 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
  linarith

end SpectrumRestrictions

/-! ### Section 3.3: Varah precision bounds, Zhan spread bound, and diagonal congruence -/

section PrecisionAndCongruence

variable {n : Type*}

/-- **Lemma 3 (Varah spectral bound for $\Omega^{-1}$)**: if every row dominance margin is at least
$\delta > 0$, every real eigenvalue $\mu$ of $\Omega^{-1}$ satisfies $|\mu| \le \delta^{-1}$. -/
theorem abs_eigenvalue_inv_le_of_pos_le_rowDomMargin [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ i : n, δ ≤ Ω.rowDomMargin i) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' Ω⁻¹) μ) : |μ| ≤ δ⁻¹ := by
  obtain ⟨v, hv_ne, hv_eq⟩ := exists_eigenvector_of_hasEigenvalue hμ
  have hvarah := Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin hδ hmargin v
  rw [hv_eq, norm_smul, Real.norm_eq_abs] at hvarah
  exact le_of_mul_le_mul_right hvarah (norm_pos_iff.mpr hv_ne)

/-- **Lemma 3 (general weak Varah bound)**: if $\Delta_i(\Omega) > 0$ for all $i$, then every real
eigenvalue $\mu$ of $\Omega^{-1}$ satisfies $|\mu| \le \max_i (\Delta_i(\Omega))^{-1}$. -/
theorem abs_eigenvalue_inv_le_sup_inv_rowDomMargin [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} (hpos : ∀ i : n, 0 < Ω.rowDomMargin i) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' Ω⁻¹) μ)
    (hne : (Finset.univ : Finset n).Nonempty) :
    |μ| ≤ Finset.univ.sup' hne fun i ↦ (Ω.rowDomMargin i)⁻¹ := by
  obtain ⟨i₀, hi₀, hδ_eq⟩ := Finset.exists_mem_eq_inf' hne Ω.rowDomMargin
  refine (abs_eigenvalue_inv_le_of_pos_le_rowDomMargin
    ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hpos i)
    (fun i ↦ Finset.inf'_le Ω.rowDomMargin (Finset.mem_univ i)) hμ).trans ?_
  rw [hδ_eq]; exact Finset.le_sup' (fun i ↦ (Ω.rowDomMargin i)⁻¹) hi₀

/-- **Lemma 3 (strict `< 1` regime)**: if $\Delta_i(\Omega) > 1$ for all $i$, then every real
eigenvalue $\mu$ of $\Omega^{-1}$ satisfies $|\mu| < 1$. -/
theorem abs_eigenvalue_inv_lt_one_of_one_lt_rowDomMargin [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} (hmargin : ∀ i : n, 1 < Ω.rowDomMargin i) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' Ω⁻¹) μ) : |μ| < 1 := by
  obtain ⟨v, hv_ne, -⟩ := exists_eigenvector_of_hasEigenvalue hμ
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hv_ne
  have hne : (Finset.univ : Finset n).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  have hδ1 : 1 < Finset.univ.inf' hne Ω.rowDomMargin :=
    (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hmargin i
  exact (abs_eigenvalue_inv_le_of_pos_le_rowDomMargin (zero_lt_one.trans hδ1)
    (fun i ↦ Finset.inf'_le Ω.rowDomMargin (Finset.mem_univ i)) hμ).trans_lt
    (inv_lt_one_of_one_lt₀ hδ1)

/-- **Lemma 3 boundary counterexample**: $\Omega = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$
has `HasUnitMarginDiagDom Ω` ($\Delta_i(\Omega) = 1$), yet $\Omega^{-1}$ has eigenvalue $1$. -/
theorem unitMarginDiagDom_inv_eigenvalue_eq_one_witness :
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    HasUnitMarginDiagDom Ω ∧ Ω.PosDef ∧ Ω 0 1 ≠ 0 ∧
      (∀ i : Fin 2, Ω.rowDomMargin i = 1) ∧
      Module.End.HasEigenvalue (Matrix.toLin' Ω⁻¹) 1 := by
  dsimp only; let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hunit : HasUnitMarginDiagDom Ω :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
     forall_fin2 (by rw [offDiagRowSum_fin2_zero]; change (2 : ℝ) = 1 + |(1 : ℝ)|; norm_num)
       (by rw [offDiagRowSum_fin2_one]; change (2 : ℝ) = 1 + |(1 : ℝ)|; norm_num)⟩
  refine ⟨hunit, hunit.posDef, by change (1 : ℝ) ≠ 0; norm_num, hunit.rowDomMargin_eq_one, ?_⟩
  let v : Fin 2 → ℝ := ![1, -1]
  have hΩv : Ω *ᵥ v = v := by
    ext i; fin_cases i <;> simp [Ω, v, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  refine hasEigenvalue_of_mulVec_eq_smul (v := v)
    (fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v] using congr_fun h0 0)) ?_
  rw [one_smul, ← hΩv, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hunit.posDef.det_pos.ne'), one_mulVec, hΩv]

/-- **Remark 7 (Zhan's eigenvalue spread bound)**: for $A \in \mathbb{R}^{n \times n}$ with
$|A_{i,j}| \le a$ ($a \ge 0$) and orthogonal unit vectors $u, v \in \mathbb{R}^n$,
$|u^T A u - v^T A v| \le \sqrt{2}\, a\, |V|$. -/
theorem abs_sub_eigenvalue_le_sqrt_two_mul_card [Fintype n] {A : Matrix n n ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hA : ∀ i j : n, |A i j| ≤ a) {u v : n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    |u ⬝ᵥ (A *ᵥ u) - v ⬝ᵥ (A *ᵥ v)| ≤ Real.sqrt 2 * a * (Fintype.card n : ℝ) := by
  let f : n × n → ℝ := fun p ↦ A p.1 p.2
  let g : n × n → ℝ := fun p ↦ u p.1 * u p.2 - v p.1 * v p.2
  have hdiff : u ⬝ᵥ (A *ᵥ u) - v ⬝ᵥ (A *ᵥ v) = ∑ p : n × n, f p * g p := by
    simp only [dotProduct, Matrix.mulVec, f, g, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hf_sum : (∑ p : n × n, f p ^ 2) ≤ ((Fintype.card n : ℝ) * a) ^ 2 :=
    (Finset.sum_le_sum fun p _ ↦ sq_le_sq.mpr (by rw [abs_of_nonneg ha]; exact hA p.1 p.2)).trans_eq
      (by simp [Fintype.card_prod, Nat.cast_mul]; ring)
  have hg_sum : (∑ p : n × n, g p ^ 2) = 2 := by
    simp_rw [show ∀ p : n × n, g p ^ 2 = (u p.1 ^ 2 * u p.2 ^ 2 -
        2 * ((u p.1 * v p.1) * (u p.2 * v p.2))) + v p.1 ^ 2 * v p.2 ^ 2 from
      fun _ ↦ by dsimp [g]; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [show (∑ i : n, u i ^ 2) = 1 by simpa [dotProduct, sq] using hu,
      show (∑ i : n, v i ^ 2) = 1 by simpa [dotProduct, sq] using hv,
      show (∑ i : n, u i * v i) = 0 by simpa [dotProduct] using huv]; ring
  have hsq : (u ⬝ᵥ (A *ᵥ u) - v ⬝ᵥ (A *ᵥ v)) ^ 2 ≤
      (Real.sqrt 2 * a * (Fintype.card n : ℝ)) ^ 2 := by
    rw [hdiff]; refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans ?_; rw [hg_sum]
    refine (mul_le_mul_of_nonneg_right hf_sum (by norm_num)).trans_eq ?_
    linear_combination -a ^ 2 * (Fintype.card n : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simpa [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 * a * (Fintype.card n : ℝ))] using
    sq_le_sq.mp hsq

/-- **Remark 9 ($2 \times 2$ diagonal congruence recovery)**: if $|S_{0,1}| |\rho| < |S_{0,0}|$
and $|S_{1,0}| |\rho| < |S_{1,1}| \rho^2$, then $D^T S D$ ($D = \mathrm{diag}(1, \rho)$) is
strictly row diagonally dominant. -/
theorem diag_congruence_strictlyRowDiagDominant_fin2 {S : Matrix (Fin 2) (Fin 2) ℝ} {ρ : ℝ}
    (h0 : |S 0 1| * |ρ| < |S 0 0|) (h1 : |S 1 0| * |ρ| < |S 1 1| * ρ ^ 2) :
    ((Matrix.diagonal ![1, ρ])ᵀ * S * Matrix.diagonal ![1, ρ]).IsStrictlyRowDiagDominant := by
  refine forall_fin2 ?_ ?_
  · rw [offDiagRowSum_fin2_zero]
    simpa [diagonal_transpose, diagonal_mul, mul_diagonal, Real.norm_eq_abs, abs_mul] using h0
  · rw [offDiagRowSum_fin2_one]
    have hdiag : ‖((Matrix.diagonal ![1, ρ])ᵀ * S * Matrix.diagonal ![1, ρ]) 1 1‖ =
        |S 1 1| * ρ ^ 2 := by
      simp only [diagonal_transpose, diagonal_mul, mul_diagonal, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, abs_mul]; rw [← sq_abs]; ring
    rw [hdiag]; simpa [diagonal_transpose, diagonal_mul, mul_diagonal, Real.norm_eq_abs,
      abs_mul, mul_comm] using h1

/-- Concrete instance of Remark 9 diagonal congruence recovery on `nonDiagDomPosDefCounterexample`
using $D = \mathrm{diag}(1, 1/3)$. -/
theorem nonDiagDomCounterexample_diag_congruence_strictlyRowDiagDominant :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 3]
    (Dᵀ * nonDiagDomPosDefCounterexample * D).IsStrictlyRowDiagDominant :=
  diag_congruence_strictlyRowDiagDominant_fin2
    (by change |(1 : ℝ) / 5| * |(1 : ℝ) / 3| < |(1 : ℝ) / 10|; norm_num)
    (by change |(1 : ℝ) / 5| * |(1 : ℝ) / 3| < |(10 : ℝ)| * (1 / 3) ^ 2; norm_num)

/-- **Remark 9 (congruence preserves positive semidefiniteness)**: if $S$ is real positive
semidefinite and $C$ is any real square matrix, then $C^T S C$ is positive semidefinite. -/
theorem posSemidef_congruence [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (C : Matrix n n ℝ) : (Cᵀ * S * C).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial C]; exact hS.conjTranspose_mul_mul_same C

/-- **Remark 9 (invertible congruence preserves positive definiteness)**: if $S$ is real positive
definite and $C$ is invertible (`IsUnit C`), then $C^T S C$ is positive definite. -/
theorem posDef_congruence_of_isUnit [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {C : Matrix n n ℝ} (hC : IsUnit C) : (Cᵀ * S * C).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_congruence hS.posSemidef C).isHermitian fun x hx ↦ ?_
  have hCx : C *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    obtain ⟨U, rfl⟩ := hC
    simpa [Matrix.mulVec_mulVec] using congrArg ((↑U⁻¹ : Matrix n n ℝ) *ᵥ ·) h0
  simpa only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose] using hS.dotProduct_mulVec_pos hCx

/-- **Remark 9 (congruence need not preserve diagonal dominance)**: there exist a symmetric,
positive definite, strictly row diagonally dominant matrix $\Omega$ and an invertible diagonal
matrix $D$ such that $D^T \Omega D$ is not row diagonally dominant. -/
theorem exists_isRowDiagDominant_congruent_not_isRowDiagDominant :
    ∃ (Ω D : Matrix (Fin 2) (Fin 2) ℝ),
      Ω.IsSymm ∧ Ω.PosDef ∧ Ω.IsStrictlyRowDiagDominant ∧
      (∃ d : Fin 2 → ℝ, D = Matrix.diagonal d) ∧ IsUnit D ∧
      ¬ (Dᵀ * Ω * D).IsRowDiagDominant := by
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let d : Fin 2 → ℝ := ![1, 3]
  have hunitΩ : HasUnitMarginDiagDom Ω :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
     forall_fin2 (by rw [offDiagRowSum_fin2_zero]; change (2 : ℝ) = 1 + |(1 : ℝ)|; norm_num)
       (by rw [offDiagRowSum_fin2_one]; change (2 : ℝ) = 1 + |(1 : ℝ)|; norm_num)⟩
  refine ⟨Ω, Matrix.diagonal d, hunitΩ.isSymm, hunitΩ.posDef, hunitΩ.isStrictlyRowDiagDominant,
    ⟨d, rfl⟩, ((isStrictlyRowDiagDominant_diagonal_iff d).mpr
      (forall_fin2 (by simp [d]) (by simp [d]))).isUnit, fun hdom ↦ ?_⟩
  have h0 := hdom 0; rw [offDiagRowSum_fin2_zero, Real.norm_eq_abs] at h0
  simp only [d, Ω, diagonal_transpose, diagonal_mul, mul_diagonal, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0; norm_num at h0

/-- The geometric-progression diagonal scaling matrix
$D(\rho) = \mathrm{diag}(1, \rho, \rho^2, \ldots, \rho^{m-1})$ of Remark 9. -/
def diagPowMatrix {m : ℕ} (ρ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i : Fin m ↦ ρ ^ (i : ℕ)

/-- Definitional expansion of `diagPowMatrix`. -/
theorem diagPowMatrix_def {m : ℕ} (ρ : ℝ) :
    diagPowMatrix (m := m) ρ = Matrix.diagonal fun i : Fin m ↦ ρ ^ (i : ℕ) := by rfl

/-- Entrywise evaluation of `diagPowMatrix`. -/
@[simp, grind =] theorem diagPowMatrix_apply {m : ℕ} (ρ : ℝ) (i j : Fin m) :
    diagPowMatrix ρ i j = if i = j then ρ ^ (i : ℕ) else 0 := by
  simp [diagPowMatrix, Matrix.diagonal_apply]

/-- `diagPowMatrix ρ` is symmetric. -/
@[simp, grind =] theorem diagPowMatrix_transpose {m : ℕ} (ρ : ℝ) :
    (diagPowMatrix (m := m) ρ)ᵀ = diagPowMatrix ρ := by simp [diagPowMatrix]

/-- `diagPowMatrix ρ` is invertible whenever $\rho \neq 0$. -/
theorem diagPowMatrix_isUnit {m : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsUnit (diagPowMatrix (m := m) ρ) := by
  rw [diagPowMatrix_def]
  exact ((Matrix.isStrictlyRowDiagDominant_diagonal_iff _).mpr fun i ↦ pow_ne_zero _ hρ).isUnit

/-- **Remark 9 (characterization of strict row diagonal dominance under $D(\rho)$-congruence)**:
for $\rho > 0$, $D(\rho)^T S D(\rho)$ is strictly row diagonally dominant iff
$\sum_{j \neq i} \rho^j |S_{i,j}| < \rho^i |S_{i,i}|$ for every $i$. -/
theorem diagPowMatrix_congruence_isStrictlyRowDiagDominant_iff {m : ℕ}
    (S : Matrix (Fin m) (Fin m) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((diagPowMatrix ρ)ᵀ * S * diagPowMatrix ρ).IsStrictlyRowDiagDominant ↔
      ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, ρ ^ (j : ℕ) * |S i j| <
        ρ ^ (i : ℕ) * |S i i| := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]; refine forall_congr' fun i ↦ ?_
  let M : Matrix (Fin m) (Fin m) ℝ := (diagPowMatrix ρ)ᵀ * S * diagPowMatrix ρ
  have hentry : ∀ r s : Fin m, ‖M r s‖ = ρ ^ (r : ℕ) * (ρ ^ (s : ℕ) * |S r s|) := fun r s ↦ by
    rw [Real.norm_eq_abs]; dsimp [M]
    rw [diagPowMatrix_transpose, diagPowMatrix_def, mul_diagonal, diagonal_mul, abs_mul, abs_mul,
      abs_of_pos (pow_pos hρ _), abs_of_pos (pow_pos hρ _)]; ring
  change M.offDiagRowSum i < ‖M i i‖ ↔ _
  rw [Matrix.offDiagRowSum_def, hentry i i]
  simp_rw [hentry i]; rw [← Finset.mul_sum, mul_lt_mul_iff_right₀ (pow_pos hρ _)]

/-- **Remark 9 (arbitrary-dimension diagonal congruence recovery)**: for any dimension $m$ and
$S \in \mathbb{R}^{m \times m}$ with nonzero diagonal growing fast enough at ratio
$R = 2 + 2 \sum_i \sum_{j > i} |S_{i,j}| / |S_{i,i}|$, choosing $\rho = R^{-1} > 0$ makes
$D(\rho)^T S D(\rho)$ strictly row diagonally dominant. -/
theorem exists_diagPowMatrix_congruence_strictlyRowDiagDominant {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hdiag : ∀ i : Fin m, S i i ≠ 0)
    (hgrow :
      let R : ℝ := 2 + 2 * ∑ i : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), |S i j| / |S i i|
      ∀ i : Fin m,
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i),
          R ^ ((i : ℕ) - (j : ℕ)) * |S i j| ≤ |S i i|) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ((diagPowMatrix ρ)ᵀ * S * diagPowMatrix ρ).IsStrictlyRowDiagDominant := by
  set R : ℝ := 2 + 2 * ∑ i : Fin m,
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), |S i j| / |S i i|
  have hsum_nn : ∀ k : Fin m,
      0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k < j), |S k j| / |S k k| :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR_ge : (2 : ℝ) ≤ R := by
    dsimp [R]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hsum_nn k]
  have hR_pos : 0 < R := by linarith
  have hρ_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  refine ⟨R⁻¹, hρ_pos,
    (diagPowMatrix_congruence_isStrictlyRowDiagDominant_iff S hρ_pos).mpr fun i ↦ ?_⟩
  suffices hmul : R ^ (i : ℕ) * ∑ j ∈ Finset.univ.erase i, (R⁻¹) ^ (j : ℕ) * |S i j| <
      R ^ (i : ℕ) * ((R⁻¹) ^ (i : ℕ) * |S i i|) from
    (mul_lt_mul_iff_right₀ (pow_pos hR_pos _)).mp hmul
  rw [show R ^ (i : ℕ) * ((R⁻¹) ^ (i : ℕ) * |S i i|) = |S i i| by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hR_pos.ne', one_pow, one_mul], Finset.mul_sum]
  set Slt : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j < i
  set Sgt : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ i < j
  rw [show Finset.univ.erase i = Slt ∪ Sgt by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and, Slt, Sgt]; exact ne_iff_lt_or_gt,
    Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
  have hlt_bound : ∑ j ∈ Slt, R ^ (i : ℕ) * ((R⁻¹) ^ (j : ℕ) * |S i j|) ≤ |S i i| / 2 := by
    rw [Finset.sum_congr rfl fun (j : Fin m) hj ↦ (by
      rw [← mul_assoc]; congr 1
      conv_lhs => rw [← Nat.sub_add_cancel (le_of_lt (Finset.mem_filter.mp hj).2), pow_add,
        mul_assoc, ← mul_pow, mul_inv_cancel₀ hR_pos.ne', one_pow, mul_one] :
      R ^ (i : ℕ) * ((R⁻¹) ^ (j : ℕ) * |S i j|) = R ^ ((i : ℕ) - (j : ℕ)) * |S i j|)]
    linarith [hgrow i]
  have hgt_bound : ∑ j ∈ Sgt, R ^ (i : ℕ) * ((R⁻¹) ^ (j : ℕ) * |S i j|) < |S i i| / 2 := by
    have hstep1 : ∑ j ∈ Sgt, R ^ (i : ℕ) * ((R⁻¹) ^ (j : ℕ) * |S i j|) ≤
        R⁻¹ * ∑ j ∈ Sgt, |S i j| := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hij : (i : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
      rw [← mul_assoc, show R ^ (i : ℕ) * (R⁻¹) ^ (j : ℕ) = (R⁻¹) ^ ((j : ℕ) - (i : ℕ)) by
        conv_lhs => rw [← Nat.add_sub_cancel' (le_of_lt hij), pow_add, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hR_pos.ne', one_pow, one_mul]]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one hρ_pos.le
        (inv_le_one_of_one_le₀ (by linarith)) (by omega)).trans_eq (pow_one _)) (abs_nonneg _)
    have hSii_pos : 0 < |S i i| := abs_pos.mpr (hdiag i)
    have hratio_lt : 2 * ∑ j ∈ Sgt, |S i j| / |S i i| < R := by
      have := Finset.single_le_sum (fun k _ ↦ hsum_nn k) (Finset.mem_univ i)
      dsimp [R, Sgt] at this ⊢; linarith
    have hsum_eq : ∑ j ∈ Sgt, |S i j| = |S i i| * ∑ j ∈ Sgt, |S i j| / |S i i| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_cancel₀ _ hSii_pos.ne').symm
    have hhalf : R⁻¹ * ∑ j ∈ Sgt, |S i j| / |S i i| < 1 / 2 := by
      rw [inv_mul_eq_div, div_lt_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    nlinarith [hstep1, hsum_eq]
  linarith

/-- Concrete $3 \times 3$ symmetric positive definite matrix that is not row diagonally dominant
(Remark 9 witness). -/
noncomputable def nonDiagDomFin3Witness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 1], ![1, 20, 10], ![1, 10, 250]]

/-- Definitional expansion of `nonDiagDomFin3Witness`. -/
theorem nonDiagDomFin3Witness_def :
    nonDiagDomFin3Witness = Matrix.of ![![1, 1, 1], ![1, 20, 10], ![1, 10, 250]] := by rfl

/-- **Remark 9 ($3 \times 3$ witness)**: `nonDiagDomFin3Witness` is symmetric, positive definite,
and not row diagonally dominant, yet admits $\rho > 0$ (via
`exists_diagPowMatrix_congruence_strictlyRowDiagDominant`) making $D(\rho)^T S D(\rho)$ strictly
row diagonally dominant. -/
theorem nonDiagDomFin3Witness_diagPowMatrix_congruence :
    nonDiagDomFin3Witness.IsSymm ∧ nonDiagDomFin3Witness.PosDef ∧
      ¬ nonDiagDomFin3Witness.IsRowDiagDominant ∧
      ∃ ρ : ℝ, 0 < ρ ∧
        ((diagPowMatrix ρ)ᵀ * nonDiagDomFin3Witness * diagPowMatrix ρ).IsStrictlyRowDiagDominant :=
  by
  have hsymm : nonDiagDomFin3Witness.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hpd : nonDiagDomFin3Witness.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm)
    fun x hx ↦ by
      rw [show star x ⬝ᵥ (nonDiagDomFin3Witness *ᵥ x) = (x 0 + x 1 + x 2) ^ 2 +
          19 * (x 1 + (9 / 19 : ℝ) * x 2) ^ 2 + (4650 / 19 : ℝ) * (x 2) ^ 2 by
        simp [nonDiagDomFin3Witness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring]
      have hne : x 0 + x 1 + x 2 ≠ 0 ∨ x 1 + (9 / 19 : ℝ) * x 2 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra h; push Not at h
        exact hx (by ext i; fin_cases i <;> simp <;> linarith [h.1, h.2.1, h.2.2])
      rcases hne with h | h | h <;> nlinarith [sq_pos_of_ne_zero h,
        sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 1 + (9 / 19 : ℝ) * x 2), sq_nonneg (x 2)]
  have hnotdom : ¬ nonDiagDomFin3Witness.IsRowDiagDominant := fun hdom ↦ by
    have h0 := hdom 0
    rw [Matrix.offDiagRowSum_def, Real.norm_eq_abs,
      show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide] at h0
    simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Real.norm_eq_abs,
      nonDiagDomFin3Witness, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h0; norm_num at h0
  refine ⟨hsymm, hpd, hnotdom, exists_diagPowMatrix_congruence_strictlyRowDiagDominant
    (fun i ↦ by fin_cases i <;> simp [nonDiagDomFin3Witness]) ?_⟩
  intro R
  rw [show R = 7 by
    dsimp [R]; simp [Finset.sum_filter, Fin.sum_univ_three, nonDiagDomFin3Witness]; norm_num]
  intro i; fin_cases i <;>
    simp [Finset.sum_filter, Fin.sum_univ_three, nonDiagDomFin3Witness] <;> norm_num

end PrecisionAndCongruence

/-! ### Hermitian spectral Rayleigh-quotient bounds -/

section HermitianRayleigh

variable {n : Type*}

private lemma isHermitian_quadForm_eq_sum_eigenvalues [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    let y : n → ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x
    x ⬝ᵥ (A *ᵥ x) = ∑ i : n, hA.eigenvalues i * (y i) ^ 2 ∧ x ⬝ᵥ x = ∑ i : n, (y i) ^ 2 := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary; let y : n → ℝ := Uᵀ *ᵥ x
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : U * Uᵀ = 1 := by rw [← hstar]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, hstar, Function.comp_def] using hs
  have hxy : x ᵥ* U = y := (Matrix.mulVec_transpose U x).symm
  refine ⟨?_, ?_⟩
  · rw [show x ⬝ᵥ (A *ᵥ x) = y ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y) by
      conv_lhs => rw [hspec]
      simp only [y, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hxy]]
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [show x ⬝ᵥ x = y ⬝ᵥ y by
      conv_lhs => enter [2]; rw [← Matrix.one_mulVec x, ← hUU]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hxy]]
    simp only [dotProduct, sq, y, U]

/-- **Hermitian Rayleigh upper bound**: if every eigenvalue of real Hermitian $A$ is at most $M$,
then $x^T A x \le M (x^T x)$. -/
theorem isHermitian_rayleigh_le_of_eigenvalues_le [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {M : ℝ} (hM : ∀ i : n, hA.eigenvalues i ≤ M)
    (x : n → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ M * (x ⬝ᵥ x) := by
  obtain ⟨hquad, hnorm⟩ := isHermitian_quadForm_eq_sum_eigenvalues hA x
  rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)

/-- **Hermitian Rayleigh lower bound**: if every eigenvalue of real Hermitian $A$ is at least $m$,
then $m (x^T x) \le x^T A x$. -/
theorem isHermitian_le_rayleigh_of_le_eigenvalues [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {m : ℝ} (hm : ∀ i : n, m ≤ hA.eigenvalues i)
    (x : n → ℝ) : m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  obtain ⟨hquad, hnorm⟩ := isHermitian_quadForm_eq_sum_eigenvalues hA x
  rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)

/-- **Rayleigh witness for a large eigenvalue**: for real Hermitian $A$ and $x \neq 0$, there
exists $i$ with $x^T A x \le \lambda_i(A) (x^T x)$. -/
theorem exists_eigenvalue_ge_rayleigh [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {x : n → ℝ} (hx : x ≠ 0) :
    ∃ i : n, x ⬝ᵥ (A *ᵥ x) ≤ hA.eigenvalues i * (x ⬝ᵥ x) := by
  obtain ⟨i₁, -⟩ := Function.ne_iff.mp hx
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨i₁, Finset.mem_univ i₁⟩ hA.eigenvalues
  exact ⟨i₀, isHermitian_rayleigh_le_of_eigenvalues_le hA
    (fun j ↦ hi₀ ▸ Finset.le_sup' hA.eigenvalues (Finset.mem_univ j)) x⟩

/-- **Eigenvalue witness from a Rayleigh quotient**: for real Hermitian $A$ and $x \neq 0$, there
exists an eigenvalue $\mu$ of `Matrix.toLin' A` with $x^T A x \le \mu (x^T x)$. -/
theorem exists_hasEigenvalue_ge_rayleigh [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {x : n → ℝ} (hx : x ≠ 0) :
    ∃ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' A) μ ∧
      x ⬝ᵥ (A *ᵥ x) ≤ μ * (x ⬝ᵥ x) := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_ge_rayleigh hA hx
  exact ⟨hA.eigenvalues i, hasEigenvalue_isHermitian_eigenvalues hA i, hi⟩

private lemma posDef_inv_eigenvalue_pos_and_mulVec [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (hΩ : Ω.PosDef) {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' Ω⁻¹) μ) :
    0 < μ ∧ ∃ v : n → ℝ, v ≠ 0 ∧ Ω *ᵥ v = μ⁻¹ • v := by
  obtain ⟨v, hv_ne, hv_eq⟩ := exists_eigenvector_of_hasEigenvalue hμ
  have hμ_pos : 0 < μ := by
    have hq : 0 < v ⬝ᵥ (Ω⁻¹ *ᵥ v) := by
      simpa [star_trivial] using hΩ.inv.dotProduct_mulVec_pos hv_ne
    rw [hv_eq, dotProduct_smul, smul_eq_mul] at hq
    exact (mul_pos_iff_of_pos_right (dotProduct_self_pos_of_ne_zero hv_ne)).mp hq
  refine ⟨hμ_pos, v, hv_ne, ?_⟩
  have h1 : v = μ • (Ω *ᵥ v) := by
    rw [← Matrix.mulVec_smul, ← hv_eq, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'), one_mulVec]
  simpa [smul_smul, inv_mul_cancel₀ hμ_pos.ne'] using congrArg (μ⁻¹ • ·) h1.symm

/-- **Inverse Rayleigh lower bound for positive definite matrices**: if $\Omega \succ 0$ and every
eigenvalue of $\Omega$ is at most $c > 0$, then $c^{-1} (y^T y) \le y^T \Omega^{-1} y$. -/
theorem posDef_inv_rayleigh_bounds [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (hΩ : Ω.PosDef) {c : ℝ} (hc : 0 < c) (hle : ∀ i : n, hΩ.isHermitian.eigenvalues i ≤ c)
    (y : n → ℝ) : c⁻¹ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Ω⁻¹ *ᵥ y) := by
  refine isHermitian_le_rayleigh_of_le_eigenvalues hΩ.inv.isHermitian (fun i ↦ ?_) y
  obtain ⟨hμ_pos, v, hv_ne, hΩv⟩ := posDef_inv_eigenvalue_pos_and_mulVec hΩ
    (hasEigenvalue_isHermitian_eigenvalues hΩ.inv.isHermitian i)
  have hq := isHermitian_rayleigh_le_of_eigenvalues_le hΩ.isHermitian hle v
  rw [hΩv, dotProduct_smul, smul_eq_mul] at hq
  exact (inv_le_comm₀ hμ_pos hc).mp
    (le_of_mul_le_mul_right hq (dotProduct_self_pos_of_ne_zero hv_ne))

/-- **Rayleigh upper bound for diagonally dominant PD matrices (Lemma 2)**:
$y^T \Omega y \le (2 \max_i |\Omega_{i,i}|) (y^T y)$. -/
theorem posDef_rayleigh_le_two_mul_sup_diag [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (hΩ : Ω.PosDef) (hdom : Ω.IsRowDiagDominant) (hne : (Finset.univ : Finset n).Nonempty)
    (y : n → ℝ) :
    y ⬝ᵥ (Ω *ᵥ y) ≤ (2 * Finset.univ.sup' hne fun i ↦ |Ω i i|) * (y ⬝ᵥ y) :=
  isHermitian_rayleigh_le_of_eigenvalues_le hΩ.isHermitian (fun i ↦ (le_abs_self _).trans
    (abs_eigenvalue_le_two_mul_sup_diag_of_isRowDiagDominant hdom
      (hasEigenvalue_isHermitian_eigenvalues hΩ.isHermitian i) hne)) y

/-- **Inverse Rayleigh lower bound for diagonally dominant PD matrices**:
$(2 \max_i |\Omega_{i,i}|)^{-1} (y^T y) \le y^T \Omega^{-1} y$. -/
theorem posDef_inv_rayleigh_ge_inv_two_mul_sup_diag [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} (hΩ : Ω.PosDef) (hdom : Ω.IsRowDiagDominant)
    (hne : (Finset.univ : Finset n).Nonempty) (y : n → ℝ) :
    (2 * Finset.univ.sup' hne fun i ↦ |Ω i i|)⁻¹ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Ω⁻¹ *ᵥ y) := by
  have ⟨i₀, hi₀⟩ := hne
  have hsup_pos : 0 < Finset.univ.sup' hne fun i ↦ |Ω i i| :=
    (abs_pos.mpr (hΩ.diag_pos (i := i₀)).ne').trans_le (Finset.le_sup' (fun i ↦ |Ω i i|) hi₀)
  exact posDef_inv_rayleigh_bounds hΩ (by positivity) (fun i ↦ (le_abs_self _).trans
    (abs_eigenvalue_le_two_mul_sup_diag_of_isRowDiagDominant hdom
      (hasEigenvalue_isHermitian_eigenvalues hΩ.isHermitian i) hne)) y

/-- **Varah Rayleigh upper bound for $\Omega^{-1}$ (Lemma 3)**:
$y^T \Omega^{-1} y \le (\max_i \Delta_i(\Omega)^{-1}) (y^T y)$. -/
theorem posDef_inv_rayleigh_le_sup_inv_rowDomMargin [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} (hΩ : Ω.PosDef) (hpos : ∀ i : n, 0 < Ω.rowDomMargin i)
    (hne : (Finset.univ : Finset n).Nonempty) (y : n → ℝ) :
    y ⬝ᵥ (Ω⁻¹ *ᵥ y) ≤ (Finset.univ.sup' hne fun i ↦ (Ω.rowDomMargin i)⁻¹) * (y ⬝ᵥ y) :=
  isHermitian_rayleigh_le_of_eigenvalues_le hΩ.inv.isHermitian (fun i ↦ (le_abs_self _).trans
    (abs_eigenvalue_inv_le_sup_inv_rowDomMargin hpos
      (hasEigenvalue_isHermitian_eigenvalues hΩ.inv.isHermitian i) hne)) y

end HermitianRayleigh

/-! ### Section 3.3 (Remark 8): Hillar--Lin--Wibisono precision bounds -/

section HillarBounds

variable {n : Type*}

/-- The Remark 8 bound $B(V) = (3 |V| - 4) / (2 \ell (|V| - 2)(|V| - 1))$ of
Hillar, Lin, and Wibisono (`arXiv:1203.6812`). -/
noncomputable def hillarBound (N : ℕ) (ℓ : ℝ) : ℝ :=
  (3 * (N : ℝ) - 4) / (2 * ℓ * ((N : ℝ) - 2) * ((N : ℝ) - 1))

/-- Definitional expansion of `hillarBound`. -/
theorem hillarBound_def (N : ℕ) (ℓ : ℝ) :
    hillarBound N ℓ = (3 * (N : ℝ) - 4) / (2 * ℓ * ((N : ℝ) - 2) * ((N : ℝ) - 1)) := by rfl

/-- `hillarBound N ℓ` is strictly positive whenever $N \ge 3$ and $\ell > 0$. -/
theorem hillarBound_pos {N : ℕ} {ℓ : ℝ} (hN : 3 ≤ N) (hℓ : 0 < ℓ) : 0 < hillarBound N ℓ := by
  have hN' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [hillarBound_def]
  exact div_pos (by linarith) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))

/-- For $N \ge 3$ and $\ell > 0$, $(\ell (N - 2))^{-1} < B(N, \ell)$. -/
theorem inv_mul_card_sub_two_lt_hillarBound {N : ℕ} {ℓ : ℝ} (hN : 3 ≤ N) (hℓ : 0 < ℓ) :
    (ℓ * ((N : ℝ) - 2))⁻¹ < hillarBound N ℓ := by
  have hN' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [hillarBound_def]
  have hdiff : (3 * (N : ℝ) - 4) / (2 * ℓ * ((N : ℝ) - 2) * ((N : ℝ) - 1)) -
      (ℓ * ((N : ℝ) - 2))⁻¹ = (2 * ℓ * ((N : ℝ) - 1))⁻¹ := by
    field_simp [hℓ.ne', show (N : ℝ) - 2 ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith]; ring
  linarith [inv_pos.mpr (show 0 < 2 * ℓ * ((N : ℝ) - 1) by nlinarith)]

/-- The extremal matrix $E_n(\ell) = \ell ((|V| - 2) I + J)$ attaining equality in the
Hillar--Lin--Wibisono $\ell_\infty$-norm bound for every $N = |V| \ge 3$. -/
def hillarExtremalMatrix (n : Type*) [Fintype n] [DecidableEq n] (ℓ : ℝ) : Matrix n n ℝ :=
  ℓ • (((Fintype.card n : ℝ) - 2) • (1 : Matrix n n ℝ) + allOnesCorrMatrix n)

/-- Definitional expansion of `hillarExtremalMatrix`. -/
theorem hillarExtremalMatrix_def (n : Type*) [Fintype n] [DecidableEq n] (ℓ : ℝ) :
    hillarExtremalMatrix n ℓ =
      ℓ • (((Fintype.card n : ℝ) - 2) • (1 : Matrix n n ℝ) + allOnesCorrMatrix n) := by rfl

/-- Entrywise evaluation of `hillarExtremalMatrix`. -/
@[simp, grind =] theorem hillarExtremalMatrix_apply [Fintype n] [DecidableEq n] (ℓ : ℝ)
    (i j : n) :
    hillarExtremalMatrix n ℓ i j = if i = j then ℓ * ((Fintype.card n : ℝ) - 1) else ℓ := by
  rw [hillarExtremalMatrix_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, allOnesCorrMatrix_apply,
    smul_eq_mul]; split_ifs <;> ring

/-- `hillarExtremalMatrix n ℓ` is symmetric. -/
theorem hillarExtremalMatrix_isSymm [Fintype n] [DecidableEq n] (ℓ : ℝ) :
    (hillarExtremalMatrix n ℓ).IsSymm := by ext i j; simp [hillarExtremalMatrix_apply, eq_comm]

/-- Every entry of `hillarExtremalMatrix n ℓ` is at least $\ell$ when $|V| \ge 2$, $\ell \ge 0$. -/
theorem hillarExtremalMatrix_le_entry [Fintype n] [DecidableEq n] {ℓ : ℝ}
    (hcard : 2 ≤ Fintype.card n) (hℓ : 0 ≤ ℓ) (i j : n) :
    ℓ ≤ hillarExtremalMatrix n ℓ i j := by
  have : (2 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
  rw [hillarExtremalMatrix_apply]; split_ifs <;> nlinarith

/-- Every row diagonal dominance margin of `hillarExtremalMatrix n ℓ` is `0` ($|V| \ge 1$). -/
theorem hillarExtremalMatrix_rowDomMargin_eq_zero [Fintype n] [DecidableEq n] {ℓ : ℝ}
    (hcard : 1 ≤ Fintype.card n) (hℓ : 0 ≤ ℓ) (i : n) :
    (hillarExtremalMatrix n ℓ).rowDomMargin i = 0 := by
  have h1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
  rw [rowDomMargin_real_eq, hillarExtremalMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Finset.sum_congr rfl fun j hj ↦ (by
      simp [hillarExtremalMatrix_apply, (Finset.mem_erase.mp hj).1.symm, abs_of_nonneg hℓ] :
      |hillarExtremalMatrix n ℓ i j| = ℓ),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one, abs_of_nonneg (mul_nonneg hℓ (by linarith))]; ring

/-- `hillarExtremalMatrix n ℓ` is row diagonally dominant when $|V| \ge 1$ and $\ell \ge 0$. -/
theorem hillarExtremalMatrix_isRowDiagDominant [Fintype n] [DecidableEq n] {ℓ : ℝ}
    (hcard : 1 ≤ Fintype.card n) (hℓ : 0 ≤ ℓ) : (hillarExtremalMatrix n ℓ).IsRowDiagDominant :=
  Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg.mpr fun i ↦ by
    rw [hillarExtremalMatrix_rowDomMargin_eq_zero hcard hℓ i]

/-- Explicit closed-form inverse of `hillarExtremalMatrix n ℓ` for $|V| \ge 3$ and $\ell > 0$. -/
theorem hillarExtremalMatrix_inv [Fintype n] [DecidableEq n] {ℓ : ℝ}
    (hcard : 3 ≤ Fintype.card n) (hℓ : 0 < ℓ) :
    (hillarExtremalMatrix n ℓ)⁻¹ = (ℓ * ((Fintype.card n : ℝ) - 2))⁻¹ •
      ((1 : Matrix n n ℝ) - (2 * ((Fintype.card n : ℝ) - 1))⁻¹ • allOnesCorrMatrix n) := by
  apply Matrix.inv_eq_right_inv
  have hN3 : (3 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
  have hJ2 : allOnesCorrMatrix n * allOnesCorrMatrix n =
      (Fintype.card n : ℝ) • allOnesCorrMatrix n := by ext i j; simp [Matrix.mul_apply]
  rw [hillarExtremalMatrix_def]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hJ2, smul_smul, smul_sub, smul_add]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    allOnesCorrMatrix_apply, smul_eq_mul]
  split_ifs <;> (field_simp [hℓ.ne', show (Fintype.card n : ℝ) - 2 ≠ 0 by linarith,
    show (Fintype.card n : ℝ) - 1 ≠ 0 by linarith]; ring)

/-- **Remark 8 (extremal sharpness for every $N \ge 3$)**: every row of
`(hillarExtremalMatrix n ℓ)⁻¹` has $\ell_1$-norm identically equal to `hillarBound N ℓ`. -/
theorem hillarExtremalMatrix_inv_rowSum_abs_eq [Fintype n] [DecidableEq n] {ℓ : ℝ}
    (hcard : 3 ≤ Fintype.card n) (hℓ : 0 < ℓ) (i : n) :
    ∑ j : n, |(hillarExtremalMatrix n ℓ)⁻¹ i j| = hillarBound (Fintype.card n) ℓ := by
  have hN3 : (3 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
  have hN2 : (0 : ℝ) < (Fintype.card n : ℝ) - 2 := by linarith
  have hN1 : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hillarExtremalMatrix_inv hcard hℓ]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, allOnesCorrMatrix_apply,
    smul_eq_mul, mul_one]
  rw [abs_of_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))),
    Finset.sum_congr rfl fun j hj ↦ by rw [Matrix.one_apply_ne (Finset.mem_erase.mp hj).1.symm,
      zero_sub, mul_neg, abs_neg, abs_of_nonneg (by positivity)],
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one, hillarBound_def]
  field_simp [hℓ.ne', hN2.ne', hN1.ne']; ring

/-- **Remark 8 (Loewner comparison)**: under the Remark 8 hypotheses ($N \ge 3$),
$\Omega - E_n(\ell)$ is symmetric, row diagonally dominant with nonnegative diagonal, hence PSD. -/
theorem sub_hillarExtremalMatrix_posSemidef [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    {ℓ : ℝ} (hcard : 3 ≤ Fintype.card n) (hSymm : Ω.IsSymm) (hdom : Ω.IsRowDiagDominant)
    (hℓ : 0 < ℓ) (hlow : ∀ i j : n, ℓ ≤ Ω i j) : (Ω - hillarExtremalMatrix n ℓ).PosSemidef := by
  let M : Matrix n n ℝ := Ω - hillarExtremalMatrix n ℓ
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [M, hSymm.eq, (hillarExtremalMatrix_isSymm ℓ).eq]
  have hM_diag : ∀ i : n, 0 ≤ M i i ∧ M.offDiagRowSum i ≤ M i i := fun i ↦ by
    have hM_off : M.offDiagRowSum i = Ω.offDiagRowSum i - ((Fintype.card n : ℝ) - 1) * ℓ := by
      rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def, Finset.sum_congr rfl fun j hj ↦ (by
          simp only [M, Matrix.sub_apply, hillarExtremalMatrix_apply,
            (Finset.mem_erase.mp hj).1.symm, ↓reduceIte, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hlow i j)), abs_of_pos (hℓ.trans_le (hlow i j))] :
          ‖M i j‖ = ‖Ω i j‖ - ℓ), Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hΩii := hdom i; rw [Real.norm_eq_abs, abs_of_pos (hℓ.trans_le (hlow i i))] at hΩii
    have hle : M.offDiagRowSum i ≤ M i i := by
      rw [hM_off, show M i i = Ω i i - ℓ * ((Fintype.card n : ℝ) - 1) by
        simp [M, hillarExtremalMatrix_apply]]; linarith
    exact ⟨(M.offDiagRowSum_nonneg i).trans hle, hle⟩
  exact hM_herm.posSemidef_of_isRowDiagDominant (fun i ↦ (hM_diag i).1) fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hM_diag i).1]; exact (hM_diag i).2

/-- **Remark 8 (quadratic-form coercivity)**: under the Remark 8 hypotheses ($N \ge 3$),
$\ell (|V| - 2) (x^T x) \le x^T \Omega x$ for all $x \in \mathbb{R}^n$. -/
theorem quadForm_ge_of_isRowDiagDominant_pos_entries [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} {ℓ : ℝ} (hcard : 3 ≤ Fintype.card n) (hSymm : Ω.IsSymm)
    (hdom : Ω.IsRowDiagDominant) (hℓ : 0 < ℓ) (hlow : ∀ i j : n, ℓ ≤ Ω i j) (x : n → ℝ) :
    (ℓ * ((Fintype.card n : ℝ) - 2)) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Ω *ᵥ x) := by
  have hsub : 0 ≤ x ⬝ᵥ ((Ω - hillarExtremalMatrix n ℓ) *ᵥ x) := by simpa [star_trivial] using
    (sub_hillarExtremalMatrix_posSemidef hcard hSymm hdom hℓ hlow).dotProduct_mulVec_nonneg x
  have hJ : 0 ≤ x ⬝ᵥ (allOnesCorrMatrix n *ᵥ x) := by
    simpa [star_trivial] using (allOnesCorrMatrix_posSemidef (n := n)).dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, dotProduct_sub, hillarExtremalMatrix_def, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul] at hsub
  nlinarith

/-- **Remark 8 (unconditional positive definiteness)**: any symmetric row diagonally dominant
matrix $\Omega$ of size $N \ge 3$ with all entries at least $\ell > 0$ is positive definite. -/
theorem posDef_of_isRowDiagDominant_pos_entries [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    {ℓ : ℝ} (hcard : 3 ≤ Fintype.card n) (hSymm : Ω.IsSymm) (hdom : Ω.IsRowDiagDominant)
    (hℓ : 0 < ℓ) (hlow : ∀ i j : n, ℓ ≤ Ω i j) : Ω.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSymm)
    fun x hx ↦ ?_
  have hN3 : (3 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
  simpa [star_trivial] using (mul_pos (mul_pos hℓ (by linarith : (0 : ℝ) < (Fintype.card n : ℝ) -
    2))
    (dotProduct_self_pos_of_ne_zero hx)).trans_le
    (quadForm_ge_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow x)

/-- **Remark 8 (unconditional invertibility)**: any symmetric row diagonally dominant matrix
$\Omega$ of size $N \ge 3$ with all entries at least $\ell > 0$ is invertible. -/
theorem isUnit_of_isRowDiagDominant_pos_entries [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    {ℓ : ℝ} (hcard : 3 ≤ Fintype.card n) (hSymm : Ω.IsSymm) (hdom : Ω.IsRowDiagDominant)
    (hℓ : 0 < ℓ) (hlow : ∀ i j : n, ℓ ≤ Ω i j) : IsUnit Ω :=
  Ω.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr
    (posDef_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow).det_pos.ne')

/-- **Remark 8 (unconditional general-$n$ spectral bound)**: irrespective of $\Delta_i(\Omega)$,
every real eigenvalue $\mu$ of $\Omega^{-1}$ satisfies
$0 < \mu \le (\ell (N - 2))^{-1} < B(N, \ell)$. -/
theorem eigenvalue_inv_lt_hillarBound_of_pos_entries [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} {ℓ : ℝ} (hcard : 3 ≤ Fintype.card n) (hSymm : Ω.IsSymm)
    (hdom : Ω.IsRowDiagDominant) (hℓ : 0 < ℓ) (hlow : ∀ i j : n, ℓ ≤ Ω i j) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' Ω⁻¹) μ) :
    0 < μ ∧ μ ≤ (ℓ * ((Fintype.card n : ℝ) - 2))⁻¹ ∧ μ < hillarBound (Fintype.card n) ℓ := by
  obtain ⟨hμ_pos, v, hv_ne, hΩv⟩ := posDef_inv_eigenvalue_pos_and_mulVec
    (posDef_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow) hμ
  have hq := quadForm_ge_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow v
  rw [hΩv, dotProduct_smul, smul_eq_mul] at hq
  have hN3 : (3 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
  have hμ_le : μ ≤ (ℓ * ((Fintype.card n : ℝ) - 2))⁻¹ :=
    (le_inv_comm₀ (mul_pos hℓ (by linarith)) hμ_pos).mp
      (le_of_mul_le_mul_right hq (dotProduct_self_pos_of_ne_zero hv_ne))
  exact ⟨hμ_pos, hμ_le, hμ_le.trans_lt (inv_mul_card_sub_two_lt_hillarBound hcard hℓ)⟩

/-- **Remark 8 (unconditional spectral interval $[0, B(V)]$)**: every real eigenvalue $\mu$ of
$\Omega^{-1}$ lies in $[0, B(V)]$. -/
theorem eigenvalue_inv_mem_Icc_hillarBound_of_pos_entries [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} {ℓ : ℝ} (hcard : 3 ≤ Fintype.card n) (hSymm : Ω.IsSymm)
    (hdom : Ω.IsRowDiagDominant) (hℓ : 0 < ℓ) (hlow : ∀ i j : n, ℓ ≤ Ω i j) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' Ω⁻¹) μ) :
    μ ∈ Set.Icc 0 (hillarBound (Fintype.card n) ℓ) :=
  let ⟨hpos, _, hlt⟩ := eigenvalue_inv_lt_hillarBound_of_pos_entries hcard hSymm hdom hℓ hlow hμ
  ⟨hpos.le, hlt.le⟩

/-- **Bilinear row-dominance decomposition**: for symmetric $\Omega \ge 0$,
$u^T \Omega v = \sum_i \Delta_i(\Omega) u_i v_i +
\frac{1}{2} \sum_{i \neq j} \Omega_{i,j} (u_i + u_j)(v_i + v_j)$. -/
theorem dotProduct_mulVec_eq_rowDomMargin_add_offDiag [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} (hSymm : Ω.IsSymm) (hnonneg : ∀ i j : n, 0 ≤ Ω i j) (u v : n → ℝ) :
    u ⬝ᵥ (Ω *ᵥ v) = (∑ i : n, Ω.rowDomMargin i * u i * v i) +
      (1 / 2 : ℝ) * ∑ i : n, ∑ j ∈ Finset.univ.erase i, Ω i j * (u i + u j) * (v i + v j) := by
  have hswapΩ : ∀ g : n → n → ℝ, (∑ i : n, ∑ j ∈ Finset.univ.erase i, Ω i j * g j i) =
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, Ω i j * g i j := fun g ↦ by
    have hr : ∀ f : n → n → ℝ, (∑ i : n, ∑ j ∈ Finset.univ.erase i, f i j) =
        ∑ i : n, ∑ j : n, if j ≠ i then f i j else 0 := fun f ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [Finset.mem_erase]) fun _ _ ↦ rfl
    rw [hr, hr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ne_eq, not_false_eq_true, ↓reduceIte]
      exact congrArg (· * g i j) (congr_fun (congr_fun hSymm i) j)
  have hpair : (∑ i : n, ∑ j ∈ Finset.univ.erase i, Ω i j * (u i + u j) * (v i + v j)) =
      2 * (∑ i : n, ∑ j ∈ Finset.univ.erase i, Ω i j * (u i * v i)) +
        2 * (∑ i : n, ∑ j ∈ Finset.univ.erase i, Ω i j * (u i * v j)) := by
    simp_rw [show ∀ i j : n, Ω i j * (u i + u j) * (v i + v j) = (Ω i j * (u i * v i) +
      Ω i j * (u j * v j)) + (Ω i j * (u i * v j) + Ω i j * (u j * v i)) from fun _ _ ↦ by ring,
      Finset.sum_add_distrib]
    rw [hswapΩ (fun i _ ↦ u i * v i), hswapΩ (fun i j ↦ u i * v j)]; ring
  have hmargin : ∑ i : n, Ω.rowDomMargin i * u i * v i =
      (∑ i : n, Ω i i * u i * v i) - ∑ i : n, ∑ j ∈ Finset.univ.erase i, Ω i j * (u i * v i) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowDomMargin_real_eq, abs_of_nonneg (hnonneg i i), Finset.sum_congr rfl fun j _ ↦
      abs_of_nonneg (hnonneg i j), sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hlhs : u ⬝ᵥ (Ω *ᵥ v) = (∑ i : n, Ω i i * u i * v i) +
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, Ω i j * (u i * v j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hlhs, hpair, hmargin]; ring

private lemma inv_col_mulVec_single [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ}
    (hSymm : Ω.IsSymm) (hUnit : IsUnit Ω) (i₀ : n) :
    Ω *ᵥ (fun j : n ↦ Ω⁻¹ i₀ j) = Pi.single i₀ 1 := by
  have hinvSymm : Ω⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]
  rw [show (fun j : n ↦ Ω⁻¹ i₀ j) = fun j : n ↦ Ω⁻¹ j i₀ from
    funext fun j ↦ (congr_fun (congr_fun hinvSymm i₀) j).symm]
  ext k; change (Ω * Ω⁻¹) k i₀ = (Pi.single i₀ (1 : ℝ) : n → ℝ) k
  rw [Matrix.mul_nonsing_inv _ (Ω.isUnit_iff_isUnit_det.mp hUnit), Matrix.one_apply,
    Pi.single_apply]

/-- **Strict off-diagonal decay of $\Omega^{-1}$**: under the Remark 8 hypotheses ($N \ge 3$),
$|(\Omega^{-1})_{i,j}| < (\Omega^{-1})_{i,i}$ for all $j \neq i$. -/
theorem inv_abs_lt_diag_of_isRowDiagDominant_pos_entries [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} {ℓ : ℝ} (hcard : 3 ≤ Fintype.card n) (hSymm : Ω.IsSymm)
    (hdom : Ω.IsRowDiagDominant) (hℓ : 0 < ℓ) (hlow : ∀ i j : n, ℓ ≤ Ω i j) {i₀ j : n}
    (hji : j ≠ i₀) : |Ω⁻¹ i₀ j| < Ω⁻¹ i₀ i₀ := by
  let x : n → ℝ := fun k ↦ Ω⁻¹ i₀ k
  have hx_eq : Ω *ᵥ x = Pi.single i₀ 1 := inv_col_mulVec_single hSymm
    (isUnit_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow) i₀
  have hx0_pos : 0 < x i₀ :=
    (posDef_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow).inv.diag_pos
  have hne : (Finset.univ : Finset n).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let M : ℝ := Finset.univ.sup' hne fun k ↦ |x k|
  have hleM : ∀ k : n, |x k| ≤ M := fun k ↦ Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ k)
  have hM_pos : 0 < M := hx0_pos.trans_le ((le_abs_self _).trans (hleM i₀))
  have hΩ_pos : ∀ r s : n, 0 < Ω r s := fun r s ↦ hℓ.trans_le (hlow r s)
  have hdom_row : ∀ k : n, ∑ r ∈ Finset.univ.erase k, Ω k r ≤ Ω k k := fun k ↦ by
    simpa [Matrix.offDiagRowSum_def, Real.norm_eq_abs, abs_of_pos (hΩ_pos k _)] using hdom k
  have hzero_elim : ∀ (k : n) (f : n → ℝ), (∀ r ∈ Finset.univ.erase k, 0 ≤ f r) →
      (∑ r ∈ Finset.univ.erase k, Ω k r * f r = 0) → ∀ r ∈ Finset.univ.erase k, f r = 0 :=
    fun k f hnn hz r hr ↦ ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun s hs ↦
      mul_nonneg (hΩ_pos k s).le (hnn s hs)).mp hz r hr)).resolve_left (hΩ_pos k r).ne')
  have hstrict : ∀ k : n, k ≠ i₀ → |x k| < M := fun k hki ↦ by
    by_contra hge; have hkM : |x k| = M := le_antisymm (hleM k) (not_lt.mp hge)
    have hrowk : Ω k k * x k + ∑ r ∈ Finset.univ.erase k, Ω k r * x r = 0 := by
      have h0 : (Ω *ᵥ x) k = 0 := by rw [hx_eq, Pi.single_eq_of_ne hki]
      rwa [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h0
    have hchain1 : Ω k k * M ≤ ∑ r ∈ Finset.univ.erase k, Ω k r * |x r| := by
      rw [show Ω k k * M = |-(∑ r ∈ Finset.univ.erase k, Ω k r * x r)| by
        rw [← hkM, ← abs_of_pos (hΩ_pos k k), ← abs_mul]; exact congrArg abs (by linarith), abs_neg]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun r _ ↦ by rw [abs_mul, abs_of_pos (hΩ_pos k r)])
    have hchain2 : ∑ r ∈ Finset.univ.erase k, Ω k r * |x r| ≤
        (∑ r ∈ Finset.univ.erase k, Ω k r) * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hleM r) (hΩ_pos k r).le
    have hdom_eq : Ω k k = ∑ r ∈ Finset.univ.erase k, Ω k r := mul_right_cancel₀ hM_pos.ne'
      (le_antisymm (by linarith) (mul_le_mul_of_nonneg_right (hdom_row k) hM_pos.le))
    have hi0_mem : i₀ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i₀⟩
    have hxi0_eq : x i₀ = M := by
      have := hzero_elim k (fun r ↦ M - |x r|) (fun r _ ↦ sub_nonneg.mpr (hleM r))
        (by simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            rw [← hdom_eq] at hchain2 ⊢; linarith) i₀ hi0_mem
      linarith [abs_of_pos hx0_pos]
    rcases eq_or_eq_neg_of_abs_eq hkM with hxk | hxk
    · rw [hxk] at hrowk
      have hpos : 0 < ∑ r ∈ Finset.univ.erase k, Ω k r * (M + x r) := Finset.sum_pos'
        (fun r _ ↦ mul_nonneg (hΩ_pos k r).le (by linarith [neg_abs_le (x r), hleM r]))
        ⟨i₀, hi0_mem, mul_pos (hΩ_pos k i₀) (by linarith)⟩
      have hzero : ∑ r ∈ Finset.univ.erase k, Ω k r * (M + x r) = 0 := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hdom_eq]; linarith
      linarith
    · rw [hxk] at hrowk
      have hallpos : ∀ r ∈ Finset.univ.erase k, x r = M := fun r hr ↦ (sub_eq_zero.mp
        (hzero_elim k (fun s ↦ M - x s) (fun s _ ↦ by linarith [le_abs_self (x s), hleM s])
          (by simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hdom_eq]; linarith)
          r hr)).symm
      obtain ⟨m, hm⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ.erase i₀).erase k).card by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]; omega)
      have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
      have hmi0 : m ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      have hrowm : (Ω *ᵥ x) m = 0 := by rw [hx_eq, Pi.single_eq_of_ne hmi0]
      have hdomm : Ω m k + ∑ r ∈ (Finset.univ.erase m).erase k, Ω m r ≤ Ω m m := by
        simpa [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hmk.symm, Finset.mem_univ k⟩)]
          using hdom_row m
      have hsum_pos : 0 < ∑ r ∈ (Finset.univ.erase m).erase k, Ω m r := Finset.sum_pos'
        (fun r _ ↦ (hΩ_pos m r).le) ⟨i₀, Finset.mem_erase.mpr ⟨hki.symm,
          Finset.mem_erase.mpr ⟨hmi0.symm, Finset.mem_univ _⟩⟩, hΩ_pos m i₀⟩
      rw [show (Ω *ᵥ x) m = (Ω m m - Ω m k + ∑ r ∈ (Finset.univ.erase m).erase k, Ω m r) * M by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hmk.symm, Finset.mem_univ k⟩),
          hallpos m (Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩), hxk, Finset.sum_congr rfl
            fun r hr ↦ by rw [hallpos r (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,
              Finset.mem_univ r⟩)], ← Finset.sum_mul]; ring] at hrowm; nlinarith
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' hne fun k ↦ |x k|
  have hk₀_eq : k₀ = i₀ := by by_contra hne0; exact absurd hk₀.symm (hstrict k₀ hne0).ne
  change |x j| < x i₀
  rw [← show M = x i₀ by dsimp [M]; rw [hk₀, hk₀_eq, abs_of_pos hx0_pos]]; exact hstrict j hji

private lemma sum_erase_add_eq [DecidableEq n] (T : Finset n) (f : n → ℝ) :
    ∑ i ∈ T, ∑ j ∈ T.erase i, (f i + f j) = 2 * ((T.card : ℝ) - 1) * ∑ i ∈ T, f i := by
  rw [Finset.sum_congr rfl fun i hi ↦ (by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul,
      Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one, Finset.sum_erase_eq_sub hi] :
    ∑ j ∈ T.erase i, (f i + f j) = ((T.card : ℝ) - 1) * f i + ((∑ j ∈ T, f j) - f i)),
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]; ring

private lemma sum_univ_erase_ite_mem [Fintype n] [DecidableEq n] (T : Finset n) (g : n → n → ℝ) :
    ∑ i : n, ∑ j ∈ Finset.univ.erase i, (if i ∈ T ∧ j ∈ T then g i j else 0) =
      ∑ i ∈ T, ∑ j ∈ T.erase i, g i j := by
  simp_rw [show ∀ i : n, ∑ j ∈ Finset.univ.erase i, (if i ∈ T ∧ j ∈ T then g i j else 0) =
    if i ∈ T then ∑ j ∈ T.erase i, g i j else 0 from fun i ↦ by
      split_ifs with hi
      · simp_rw [hi, true_and, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
      · simp [hi], ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma inv_sign_split_ineq [Fintype n] [DecidableEq n] {Ω : Matrix n n ℝ} {ℓ : ℝ}
    (hcard : 3 ≤ Fintype.card n) (hSymm : Ω.IsSymm) (hdom : Ω.IsRowDiagDominant) (hℓ : 0 < ℓ)
    (hlow : ∀ i j : n, ℓ ≤ Ω i j) (i₀ : n) :
    2 * ℓ * ((((Finset.univ.filter fun j : n ↦ 0 ≤ Ω⁻¹ i₀ j).card : ℝ) - 1) *
        (∑ j ∈ Finset.univ.filter fun j : n ↦ 0 ≤ Ω⁻¹ i₀ j, |Ω⁻¹ i₀ j|) +
      (((Finset.univ.filter fun j : n ↦ Ω⁻¹ i₀ j < 0).card : ℝ) - 1) *
        (∑ j ∈ Finset.univ.filter fun j : n ↦ Ω⁻¹ i₀ j < 0, |Ω⁻¹ i₀ j|)) ≤ 1 := by
  set x : n → ℝ := fun j ↦ Ω⁻¹ i₀ j
  set P : Finset n := Finset.univ.filter fun j : n ↦ 0 ≤ x j
  set Q : Finset n := Finset.univ.filter fun j : n ↦ x j < 0
  let s : n → ℝ := fun i ↦ if 0 ≤ x i then 1 else -1
  have hx0 : 0 ≤ x i₀ :=
    (posDef_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow).inv.diag_pos.le
  have hdot : s ⬝ᵥ (Ω *ᵥ x) = 1 := by
    rw [inv_col_mulVec_single hSymm
      (isUnit_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow) i₀]
    simp [dotProduct, Pi.single_apply, s, hx0]
  have hdecomp := dotProduct_mulVec_eq_rowDomMargin_add_offDiag hSymm
    (fun i j ↦ hℓ.le.trans (hlow i j)) s x
  have hdiag_nn : 0 ≤ ∑ i : n, Ω.rowDomMargin i * s i * x i := Finset.sum_nonneg fun i _ ↦ by
    rw [mul_assoc]; exact mul_nonneg (Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg.mp hdom i)
      (by dsimp [s]; split_ifs <;> linarith)
  have hterm : ∀ i j : n, (s i + s j) * (x i + x j) =
      (if i ∈ P ∧ j ∈ P then 2 * (|x i| + |x j|) else 0) +
        (if i ∈ Q ∧ j ∈ Q then 2 * (|x i| + |x j|) else 0) := fun i j ↦ by
    simp only [s, P, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : 0 ≤ x i <;> by_cases hj : 0 ≤ x j
    · simp only [hi, hj, not_lt.mpr hi, not_lt.mpr hj, and_self, ↓reduceIte, abs_of_nonneg hi,
        abs_of_nonneg hj]; ring
    · simp [hi, hj, not_lt.mpr hi, lt_of_not_ge hj]
    · simp [hi, hj, lt_of_not_ge hi, not_lt.mpr hj]
    · simp only [hi, hj, lt_of_not_ge hi, lt_of_not_ge hj, and_self, ↓reduceIte,
        abs_of_neg (lt_of_not_ge hi), abs_of_neg (lt_of_not_ge hj)]; ring
  have hoff_ge : ℓ * ∑ i : n, ∑ j ∈ Finset.univ.erase i, (s i + s j) * (x i + x j) ≤
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, Ω i j * (s i + s j) * (x i + x j) := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hlow i j) (by rw [hterm]; positivity)
  rw [show ∑ i : n, ∑ j ∈ Finset.univ.erase i, (s i + s j) * (x i + x j) =
      4 * (((P.card : ℝ) - 1) * ∑ j ∈ P, |x j| + ((Q.card : ℝ) - 1) * ∑ j ∈ Q, |x j|) by
    simp_rw [hterm, Finset.sum_add_distrib, sum_univ_erase_ite_mem, ← Finset.mul_sum,
      sum_erase_add_eq]; ring] at hoff_ge; linarith

private lemma sign_partition_props [Fintype n] [DecidableEq n] (x : n → ℝ) :
    let P := Finset.univ.filter fun j : n ↦ 0 ≤ x j
    let Q := Finset.univ.filter fun j : n ↦ x j < 0
    Disjoint P Q ∧ P ∪ Q = Finset.univ ∧ P.card + Q.card = Fintype.card n ∧
      ∑ j : n, |x j| = (∑ j ∈ P, |x j|) + ∑ j ∈ Q, |x j| := by
  intro P Q
  have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith
  have hunion : P ∪ Q = Finset.univ := by ext j; simp [P, Q, le_or_gt]
  exact ⟨hdisj, hunion, by rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ],
    by rw [← Finset.sum_union hdisj, hunion]⟩

/-- **Remark 8 (unconditional $\ell_\infty$-norm bound for extremal/near-extremal sign patterns)**:
for any $N \ge 3$, if row $i_0$ of $\Omega^{-1}$ has $p = 1$ or $q \le 1$, then
$\sum_j |(\Omega^{-1})_{i_0,j}| \le B(N, \ell)$. -/
theorem inv_rowSum_abs_le_hillarBound_of_sign_split [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} {ℓ : ℝ} (hcard : 3 ≤ Fintype.card n) (hSymm : Ω.IsSymm)
    (hdom : Ω.IsRowDiagDominant) (hℓ : 0 < ℓ) (hlow : ∀ i j : n, ℓ ≤ Ω i j) (i₀ : n)
    (hsplit : (Finset.univ.filter fun j : n ↦ 0 ≤ Ω⁻¹ i₀ j).card = 1 ∨
      (Finset.univ.filter fun j : n ↦ Ω⁻¹ i₀ j < 0).card ≤ 1) :
    ∑ j : n, |Ω⁻¹ i₀ j| ≤ hillarBound (Fintype.card n) ℓ := by
  set x : n → ℝ := fun j ↦ Ω⁻¹ i₀ j
  set P : Finset n := Finset.univ.filter fun j : n ↦ 0 ≤ x j
  set Q : Finset n := Finset.univ.filter fun j : n ↦ x j < 0
  have hx0_pos : 0 < x i₀ :=
    (posDef_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow).inv.diag_pos
  have hi0P : i₀ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hx0_pos.le⟩
  obtain ⟨hdisj, hunion, hcard_sum, hsum_split⟩ : Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
      P.card + Q.card = Fintype.card n ∧ ∑ j : n, |x j| = (∑ j ∈ P, |x j|) + ∑ j ∈ Q, |x j| :=
    sign_partition_props x
  have hineq1 : 2 * ℓ * (((P.card : ℝ) - 1) * ∑ j ∈ P, |x j| +
      ((Q.card : ℝ) - 1) * ∑ j ∈ Q, |x j|) ≤ 1 := inv_sign_split_ineq hcard hSymm hdom hℓ hlow i₀
  change P.card = 1 ∨ Q.card ≤ 1 at hsplit
  have hN3 : (3 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
  have hden : 0 < 2 * ℓ * ((Fintype.card n : ℝ) - 2) * ((Fintype.card n : ℝ) - 1) :=
    mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  change ∑ j : n, |x j| ≤ _; rw [hsum_split, hillarBound_def, le_div_iff₀ hden]
  rcases hsplit with hp1 | hq1
  · have hPeq : P = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi0P, fun j hj ↦ by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hp1
      exact (Finset.mem_singleton.mp (ha ▸ hj)).trans (Finset.mem_singleton.mp (ha ▸ hi0P)).symm⟩
    have hQeq : Q = Finset.univ.erase i₀ := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hj hjeq ↦ (Finset.disjoint_left.mp hdisj hi0P (hjeq ▸ hj)).elim, fun hne ↦
        (Finset.mem_union.mp (hunion ▸ Finset.mem_univ j)).resolve_left
          fun hP ↦ hne (Finset.mem_singleton.mp (hPeq ▸ hP))⟩
    have hSQ_le : 2 * ℓ * ((Fintype.card n : ℝ) - 2) * ∑ j ∈ Q, |x j| ≤ 1 := by
      rw [show (P.card : ℝ) = 1 by exact_mod_cast hp1,
        show (Q.card : ℝ) = (Fintype.card n : ℝ) - 1 by
          rw [show Q.card = Fintype.card n - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]]
        at hineq1; linarith
    have hrow0 : ℓ * (((Fintype.card n : ℝ) - 1) * x i₀ - ∑ j ∈ Q, |x j|) ≤ 1 := by
      have hexp : 1 = Ω.rowDomMargin i₀ * x i₀ +
          ∑ j ∈ Finset.univ.erase i₀, Ω i₀ j * (x i₀ + x j) := by
        rw [← show (Ω *ᵥ x) i₀ = 1 by rw [inv_col_mulVec_single hSymm
          (isUnit_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow) i₀, Pi.single_eq_same]]
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          show Ω i₀ i₀ = Ω.rowDomMargin i₀ + ∑ j ∈ Finset.univ.erase i₀, Ω i₀ j by
            rw [rowDomMargin_real_eq, abs_of_pos (hℓ.trans_le (hlow i₀ i₀)),
              Finset.sum_congr rfl fun j _ ↦ abs_of_pos (hℓ.trans_le (hlow i₀ j))]; ring,
          add_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
        exact congrArg (Ω.rowDomMargin i₀ * x i₀ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      have hsum_ge : ℓ * (((Fintype.card n : ℝ) - 1) * x i₀ - ∑ j ∈ Q, |x j|) ≤
          ∑ j ∈ Finset.univ.erase i₀, Ω i₀ j * (x i₀ + x j) := by
        rw [← show ∑ j ∈ Finset.univ.erase i₀, (x i₀ + x j) =
            ((Fintype.card n : ℝ) - 1) * x i₀ - ∑ j ∈ Q, |x j| by
          rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, nsmul_eq_mul,
            Nat.cast_sub (by omega), Nat.cast_one, ← hQeq, show ∑ j ∈ Q, x j = -∑ j ∈ Q, |x j| by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
                rw [abs_of_neg (Finset.mem_filter.mp hj).2, neg_neg]]; ring, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hlow i₀ j) ?_
        linarith [inv_abs_lt_diag_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow
          (Finset.mem_erase.mp hj).1, neg_abs_le (x j)]
      linarith [mul_nonneg (Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg.mp hdom i₀) hx0_pos.le]
    rw [hPeq, Finset.sum_singleton, abs_of_pos hx0_pos]; nlinarith [hrow0, hSQ_le]
  · rcases (by omega : Q.card = 0 ∨ Q.card = 1) with hq0 | hq1'
    · have hSQ0 : ∑ j ∈ Q, |x j| = 0 := by rw [Finset.card_eq_zero.mp hq0, Finset.sum_empty]
      rw [show (P.card : ℝ) = (Fintype.card n : ℝ) by
          exact_mod_cast (by omega : P.card = Fintype.card n),
        hSQ0, mul_zero, add_zero] at hineq1; rw [hSQ0, add_zero]; nlinarith
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hq1'
      have hSQ_le_SP : ∑ j ∈ Q, |x j| ≤ ∑ j ∈ P, |x j| := by
        rw [hk, Finset.sum_singleton]
        have hki0 : k ≠ i₀ := fun h ↦
          (Finset.disjoint_left.mp hdisj hi0P (hk ▸ Finset.mem_singleton.mpr h.symm)).elim
        linarith [inv_abs_lt_diag_of_isRowDiagDominant_pos_entries hcard hSymm hdom hℓ hlow hki0,
          Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) hi0P,
          abs_of_pos hx0_pos]
      rw [show (P.card : ℝ) = (Fintype.card n : ℝ) - 1 by
          rw [show P.card = Fintype.card n - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one],
        show (Q.card : ℝ) = 1 by exact_mod_cast hq1'] at hineq1; nlinarith

/-- **Remark 8 (unconditional $\ell_\infty$-norm bound for $|V| = 3$)**:
$\|\Omega^{-1}\|_\infty \le B(3, \ell) = 5 / (4 \ell)$. -/
theorem inv_rowSum_abs_le_hillarBound_of_card_eq_three [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} {ℓ : ℝ} (hcard : Fintype.card n = 3) (hSymm : Ω.IsSymm)
    (hdom : Ω.IsRowDiagDominant) (hℓ : 0 < ℓ) (hlow : ∀ i j : n, ℓ ≤ Ω i j) (i₀ : n) :
    ∑ j : n, |Ω⁻¹ i₀ j| ≤ hillarBound (Fintype.card n) ℓ := by
  have h3 : 3 ≤ Fintype.card n := by omega
  obtain ⟨-, -, hsum, -⟩ := sign_partition_props (fun j : n ↦ Ω⁻¹ i₀ j)
  have hPpos : 1 ≤ (Finset.univ.filter fun j : n ↦ 0 ≤ Ω⁻¹ i₀ j).card := Finset.card_pos.mpr
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
      (posDef_of_isRowDiagDominant_pos_entries h3 hSymm hdom hℓ hlow).inv.diag_pos.le⟩⟩
  exact inv_rowSum_abs_le_hillarBound_of_sign_split h3 hSymm hdom hℓ hlow i₀ (by omega)

/-- **Remark 8 (unconditional $\ell_\infty$-norm bound for $|V| = 4$)**:
$\|\Omega^{-1}\|_\infty \le B(4, \ell) = 2 / (3 \ell)$. -/
theorem inv_rowSum_abs_le_hillarBound_of_card_eq_four [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} {ℓ : ℝ} (hcard : Fintype.card n = 4) (hSymm : Ω.IsSymm)
    (hdom : Ω.IsRowDiagDominant) (hℓ : 0 < ℓ) (hlow : ∀ i j : n, ℓ ≤ Ω i j) (i₀ : n) :
    ∑ j : n, |Ω⁻¹ i₀ j| ≤ hillarBound (Fintype.card n) ℓ := by
  have h3 : 3 ≤ Fintype.card n := by omega
  set P : Finset n := Finset.univ.filter fun j : n ↦ 0 ≤ Ω⁻¹ i₀ j
  set Q : Finset n := Finset.univ.filter fun j : n ↦ Ω⁻¹ i₀ j < 0
  obtain ⟨-, -, hsum, hsum_split⟩ : Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
      P.card + Q.card = Fintype.card n ∧
      ∑ j : n, |Ω⁻¹ i₀ j| = (∑ j ∈ P, |Ω⁻¹ i₀ j|) + ∑ j ∈ Q, |Ω⁻¹ i₀ j| :=
    sign_partition_props (fun j : n ↦ Ω⁻¹ i₀ j)
  have hPpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
    (posDef_of_isRowDiagDominant_pos_entries h3 hSymm hdom hℓ hlow).inv.diag_pos.le⟩⟩
  by_cases hsplit : P.card = 1 ∨ Q.card ≤ 1
  · exact inv_rowSum_abs_le_hillarBound_of_sign_split h3 hSymm hdom hℓ hlow i₀ hsplit
  · have hineq1 : 2 * ℓ * (((P.card : ℝ) - 1) * ∑ j ∈ P, |Ω⁻¹ i₀ j| +
        ((Q.card : ℝ) - 1) * ∑ j ∈ Q, |Ω⁻¹ i₀ j|) ≤ 1 :=
      inv_sign_split_ineq h3 hSymm hdom hℓ hlow i₀
    rw [show (P.card : ℝ) = 2 by exact_mod_cast (by omega : P.card = 2),
      show (Q.card : ℝ) = 2 by exact_mod_cast (by omega : Q.card = 2)] at hineq1
    rw [hsum_split, hillarBound_def, hcard,
      le_div_iff₀ (by positivity : 0 < 2 * ℓ * (((4 : ℕ) : ℝ) - 2) * (((4 : ℕ) : ℝ) - 1))]
    norm_num at hineq1 ⊢; linarith

/-- **Spectral radius bound from matrix $\ell_\infty$-norm**: if every row of $A$ has $\ell_1$-norm
at most $B$, then every real eigenvalue $\mu$ of `Matrix.toLin' A` satisfies $|\mu| \le B$. -/
theorem abs_eigenvalue_le_of_rowSum_abs_le [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {B : ℝ}
    (hrow : ∀ i : n, ∑ j : n, |A i j| ≤ B) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : |μ| ≤ B := by
  obtain ⟨v, hv_ne, hv_eq⟩ := exists_eigenvector_of_hasEigenvalue hμ
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hv_ne
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨i₁, Finset.mem_univ i₁⟩ fun i ↦ |v i|
  have hv_le : ∀ j : n, |v j| ≤ |v i₀| := fun j ↦ hi₀ ▸ Finset.le_sup' (fun i ↦ |v i|) (by simp)
  have hvi0 : 0 < |v i₀| := (abs_pos.mpr hi₁).trans_le (hv_le i₁)
  refine le_of_mul_le_mul_right ?_ hvi0
  calc |μ| * |v i₀| = |(A *ᵥ v) i₀| := by rw [hv_eq, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ ∑ j : n, |A i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ j : n, |A i₀ j|) * |v i₀| := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le j) (abs_nonneg _)
    _ ≤ B * |v i₀| := mul_le_mul_of_nonneg_right (hrow i₀) hvi0.le

/-- **Remark 8 (inf-norm derivation of $[0, B(V)]$)**: mirroring Remark 8's argument, any
$\ell_\infty$-norm bound $\|\Omega^{-1}\|_\infty \le B(V)$ on $\Omega \succ 0$ gives
$\mu \in [0, B(V)]$ (compare `eigenvalue_inv_lt_hillarBound_of_pos_entries`). -/
theorem eigenvalue_inv_mem_Icc_hillarBound_of_infNorm_bound [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℝ} {ℓ : ℝ} (hΩ : Ω.PosDef)
    (hinf : ∀ i : n, ∑ j : n, |Ω⁻¹ i j| ≤ hillarBound (Fintype.card n) ℓ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' Ω⁻¹) μ) :
    μ ∈ Set.Icc 0 (hillarBound (Fintype.card n) ℓ) :=
  ⟨(posDef_inv_eigenvalue_pos_and_mulVec hΩ hμ).1.le,
    (le_abs_self μ).trans (abs_eigenvalue_le_of_rowSum_abs_le hinf hμ)⟩

end HillarBounds

end Papers.arxiv_2503_09194
