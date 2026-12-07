module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v4), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Finite Condition Number, Matrix Sparsity, System Size, and Padding Invariance

This module formalizes Definitions II.1–II.3 and Supplemental Material Section S.4 scaling and
block-diagonal padding properties from Shetty et al., *"Do quantum linear solvers offer advantage
for networks-based system of linear equations?"* (`arXiv:2509.00913v4`).

## Main declarations

- `Papers.arxiv_2509_00913.nonzeroAbsSpectrum`,
  `Papers.arxiv_2509_00913.maxAbsEigenvalue`,
  `Papers.arxiv_2509_00913.minAbsNonzeroEigenvalue`,
  `Papers.arxiv_2509_00913.finiteConditionNumber`,
  `Papers.arxiv_2509_00913.one_le_finiteConditionNumber`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_eq_div_of_bounds`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_eq_one_of_eq`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_smul`:
  finite condition number $\kappa(A)$, extremal characterizations, and nonzero scaling invariance.
- `Papers.arxiv_2509_00913.rowNonzeros`,
  `Papers.arxiv_2509_00913.matrixSparsity`,
  `Papers.arxiv_2509_00913.matrixSparsity_smul`:
  row nonzero counts, matrix sparsity $s(A)$, and nonzero scaling invariance.
- `Papers.arxiv_2509_00913.padWithScalar`,
  `Papers.arxiv_2509_00913.isHermitian_padWithScalar`,
  `Papers.arxiv_2509_00913.matrixSparsity_padWithScalar_eq`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_padWithScalar_eq`,
  `Papers.arxiv_2509_00913.mulVec_padWithScalar_elim_zero`,
  `Papers.arxiv_2509_00913.systemSize`,
  `Papers.arxiv_2509_00913.systemSize_padWithScalar`:
  block-diagonal scalar padding preserving sparsity, finite condition number (when $d \neq 0$ lies
  within the nonzero spectral radius bounds), Hermitian structure, and linear system solutions.

## Source correspondence

- Definition II.1 (finite condition number $\kappa$):
  `nonzeroAbsSpectrum`, `maxAbsEigenvalue`, `minAbsNonzeroEigenvalue`, `finiteConditionNumber`.
- Definition II.2 (matrix sparsity $s$): `rowNonzeros`, `matrixSparsity`.
- Definition II.3 (system size $\mathcal{N}$): `systemSize`.
- Section S.4 (uniform edge-weight scaling and matrix padding):
  `finiteConditionNumber_smul`, `matrixSparsity_smul`, `padWithScalar`,
  `isHermitian_padWithScalar`, `matrixSparsity_padWithScalar_eq`,
  `finiteConditionNumber_padWithScalar_eq`, `mulVec_padWithScalar_elim_zero`,
  `systemSize_padWithScalar`.
-/

public section

namespace Papers.arxiv_2509_00913

/-! ### 1. Finite Condition Number $\kappa(A)$ and Scaling Invariance -/

section ConditionNumber

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The set of absolute values of the nonzero real eigenvalues of a square real matrix `A`. -/
@[expose, nolint defsWithUnderscore] def nonzeroAbsSpectrum (A : Matrix n n ℝ) : Set ℝ :=
  abs '' (spectrum ℝ A \ {0})

/-- Definitional expansion of `nonzeroAbsSpectrum`. -/
theorem nonzeroAbsSpectrum_def (A : Matrix n n ℝ) :
    nonzeroAbsSpectrum A = abs '' (spectrum ℝ A \ {0}) := rfl

/-- The supremum of the absolute values of the nonzero real eigenvalues of `A`. -/
@[expose, nolint defsWithUnderscore] noncomputable def maxAbsEigenvalue (A : Matrix n n ℝ) : ℝ :=
  sSup (nonzeroAbsSpectrum A)

/-- Definitional expansion of `maxAbsEigenvalue`. -/
theorem maxAbsEigenvalue_def (A : Matrix n n ℝ) :
    maxAbsEigenvalue A = sSup (nonzeroAbsSpectrum A) := rfl

/-- The infimum of the absolute values of the nonzero real eigenvalues of `A`. -/
@[expose, nolint defsWithUnderscore] noncomputable def minAbsNonzeroEigenvalue
    (A : Matrix n n ℝ) : ℝ :=
  sInf (nonzeroAbsSpectrum A)

/-- Definitional expansion of `minAbsNonzeroEigenvalue`. -/
theorem minAbsNonzeroEigenvalue_def (A : Matrix n n ℝ) :
    minAbsNonzeroEigenvalue A = sInf (nonzeroAbsSpectrum A) := rfl

/-- The finite condition number $\kappa(A) = \max_{\lambda \neq 0} |\lambda| /
\min_{\lambda \neq 0} |\lambda|$ of a square real matrix `A`, defined as the ratio of the largest
to the smallest absolute value among its nonzero real eigenvalues. -/
@[expose, nolint defsWithUnderscore] noncomputable def finiteConditionNumber
    (A : Matrix n n ℝ) : ℝ :=
  maxAbsEigenvalue A / minAbsNonzeroEigenvalue A

/-- Definitional expansion of `finiteConditionNumber`. -/
theorem finiteConditionNumber_def (A : Matrix n n ℝ) :
    finiteConditionNumber A = maxAbsEigenvalue A / minAbsNonzeroEigenvalue A := rfl

/-- The set `nonzeroAbsSpectrum A` of absolute values of nonzero real eigenvalues of a finite
square matrix `A` is finite. -/
theorem finite_nonzeroAbsSpectrum (A : Matrix n n ℝ) :
    (nonzeroAbsSpectrum A).Finite :=
  (A.finite_real_spectrum.sdiff).image abs

/-- The set `nonzeroAbsSpectrum A` is bounded above. -/
theorem bddAbove_nonzeroAbsSpectrum (A : Matrix n n ℝ) :
    BddAbove (nonzeroAbsSpectrum A) :=
  (finite_nonzeroAbsSpectrum A).bddAbove

/-- The set `nonzeroAbsSpectrum A` is bounded below. -/
theorem bddBelow_nonzeroAbsSpectrum (A : Matrix n n ℝ) :
    BddBelow (nonzeroAbsSpectrum A) :=
  (finite_nonzeroAbsSpectrum A).bddBelow

/-- Every element of `nonzeroAbsSpectrum A` is strictly positive. -/
theorem pos_of_mem_nonzeroAbsSpectrum {A : Matrix n n ℝ} {x : ℝ}
    (hx : x ∈ nonzeroAbsSpectrum A) : 0 < x := by
  rcases hx with ⟨μ, ⟨_, hμ0⟩, rfl⟩
  exact abs_pos.mpr hμ0

/-- The absolute value of any nonzero real spectral value of `A` belongs to
`nonzeroAbsSpectrum A`. -/
theorem abs_mem_nonzeroAbsSpectrum {A : Matrix n n ℝ} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ A) (hμ0 : μ ≠ 0) : |μ| ∈ nonzeroAbsSpectrum A :=
  ⟨μ, ⟨hμ, hμ0⟩, rfl⟩

/-- The minimum nonzero absolute eigenvalue `minAbsNonzeroEigenvalue A` is a lower bound for
`|μ|` whenever `μ ∈ spectrum ℝ A` and `μ ≠ 0`. -/
theorem minAbsNonzeroEigenvalue_le_abs {A : Matrix n n ℝ} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ A) (hμ0 : μ ≠ 0) :
    minAbsNonzeroEigenvalue A ≤ |μ| :=
  csInf_le (bddBelow_nonzeroAbsSpectrum A) (abs_mem_nonzeroAbsSpectrum hμ hμ0)

/-- The maximum absolute eigenvalue `maxAbsEigenvalue A` is an upper bound for `|μ|` whenever
`μ ∈ spectrum ℝ A` and `μ ≠ 0`. -/
theorem abs_le_maxAbsEigenvalue {A : Matrix n n ℝ} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ A) (hμ0 : μ ≠ 0) :
    |μ| ≤ maxAbsEigenvalue A :=
  le_csSup (bddAbove_nonzeroAbsSpectrum A) (abs_mem_nonzeroAbsSpectrum hμ hμ0)

/-- When `A` has at least one nonzero real spectral value, `nonzeroAbsSpectrum A` is nonempty. -/
theorem nonempty_nonzeroAbsSpectrum {A : Matrix n n ℝ}
    (h : (spectrum ℝ A \ {0}).Nonempty) : (nonzeroAbsSpectrum A).Nonempty :=
  h.image abs

/-- When `A` has at least one nonzero real spectral value, `minAbsNonzeroEigenvalue A` is
attained in `nonzeroAbsSpectrum A`. -/
theorem minAbsNonzeroEigenvalue_mem {A : Matrix n n ℝ}
    (h : (spectrum ℝ A \ {0}).Nonempty) :
    minAbsNonzeroEigenvalue A ∈ nonzeroAbsSpectrum A :=
  (finite_nonzeroAbsSpectrum A).isClosed.csInf_mem
    (nonempty_nonzeroAbsSpectrum h) (bddBelow_nonzeroAbsSpectrum A)

/-- When `A` has at least one nonzero real spectral value, `maxAbsEigenvalue A` is attained in
`nonzeroAbsSpectrum A`. -/
theorem maxAbsEigenvalue_mem {A : Matrix n n ℝ}
    (h : (spectrum ℝ A \ {0}).Nonempty) :
    maxAbsEigenvalue A ∈ nonzeroAbsSpectrum A :=
  (finite_nonzeroAbsSpectrum A).isClosed.csSup_mem
    (nonempty_nonzeroAbsSpectrum h) (bddAbove_nonzeroAbsSpectrum A)

/-- When `A` has at least one nonzero real spectral value, `minAbsNonzeroEigenvalue A` is
strictly positive. -/
theorem minAbsNonzeroEigenvalue_pos {A : Matrix n n ℝ}
    (h : (spectrum ℝ A \ {0}).Nonempty) :
    0 < minAbsNonzeroEigenvalue A :=
  pos_of_mem_nonzeroAbsSpectrum (minAbsNonzeroEigenvalue_mem h)

/-- When `A` has at least one nonzero real spectral value, `maxAbsEigenvalue A` is strictly
positive. -/
theorem maxAbsEigenvalue_pos {A : Matrix n n ℝ}
    (h : (spectrum ℝ A \ {0}).Nonempty) :
    0 < maxAbsEigenvalue A :=
  pos_of_mem_nonzeroAbsSpectrum (maxAbsEigenvalue_mem h)

/-- When `A` has at least one nonzero real spectral value,
`minAbsNonzeroEigenvalue A ≤ maxAbsEigenvalue A`. -/
theorem minAbsNonzeroEigenvalue_le_maxAbsEigenvalue {A : Matrix n n ℝ}
    (h : (spectrum ℝ A \ {0}).Nonempty) :
    minAbsNonzeroEigenvalue A ≤ maxAbsEigenvalue A :=
  csInf_le (bddBelow_nonzeroAbsSpectrum A) (maxAbsEigenvalue_mem h)

/-- When `A` has at least one nonzero real spectral value, its finite condition number satisfies
`1 ≤ finiteConditionNumber A`. -/
theorem one_le_finiteConditionNumber {A : Matrix n n ℝ}
    (h : (spectrum ℝ A \ {0}).Nonempty) :
    1 ≤ finiteConditionNumber A :=
  (one_le_div (minAbsNonzeroEigenvalue_pos h)).mpr
    (minAbsNonzeroEigenvalue_le_maxAbsEigenvalue h)

/-- When `A` has at least one nonzero real spectral value, its finite condition number is
strictly positive. -/
theorem finiteConditionNumber_pos {A : Matrix n n ℝ}
    (h : (spectrum ℝ A \ {0}).Nonempty) :
    0 < finiteConditionNumber A :=
  lt_of_lt_of_le zero_lt_one (one_le_finiteConditionNumber h)

/-- If `m ∈ nonzeroAbsSpectrum A` is a lower bound for all elements of `nonzeroAbsSpectrum A`,
then `minAbsNonzeroEigenvalue A = m`. -/
theorem minAbsNonzeroEigenvalue_eq_of_bounds {A : Matrix n n ℝ} {m : ℝ}
    (hm : m ∈ nonzeroAbsSpectrum A) (hlow : ∀ x ∈ nonzeroAbsSpectrum A, m ≤ x) :
    minAbsNonzeroEigenvalue A = m :=
  le_antisymm (csInf_le (bddBelow_nonzeroAbsSpectrum A) hm)
    (le_csInf ⟨m, hm⟩ hlow)

/-- If `M ∈ nonzeroAbsSpectrum A` is an upper bound for all elements of `nonzeroAbsSpectrum A`,
then `maxAbsEigenvalue A = M`. -/
theorem maxAbsEigenvalue_eq_of_bounds {A : Matrix n n ℝ} {M : ℝ}
    (hM : M ∈ nonzeroAbsSpectrum A) (hhigh : ∀ x ∈ nonzeroAbsSpectrum A, x ≤ M) :
    maxAbsEigenvalue A = M :=
  le_antisymm (csSup_le ⟨M, hM⟩ hhigh)
    (le_csSup (bddAbove_nonzeroAbsSpectrum A) hM)

/-- If `m` and `M` belong to `nonzeroAbsSpectrum A` and bound every element of
`nonzeroAbsSpectrum A` from below and above respectively, then
`finiteConditionNumber A = M / m`. -/
theorem finiteConditionNumber_eq_div_of_bounds {A : Matrix n n ℝ} {m M : ℝ}
    (hm : m ∈ nonzeroAbsSpectrum A) (hM : M ∈ nonzeroAbsSpectrum A)
    (hb : ∀ x ∈ nonzeroAbsSpectrum A, m ≤ x ∧ x ≤ M) :
    finiteConditionNumber A = M / m := by
  rw [finiteConditionNumber_def,
    maxAbsEigenvalue_eq_of_bounds hM (fun x hx ↦ (hb x hx).2),
    minAbsNonzeroEigenvalue_eq_of_bounds hm (fun x hx ↦ (hb x hx).1)]

/-- If every element of `nonzeroAbsSpectrum A` equals a single value `c ∈ nonzeroAbsSpectrum A`,
then `finiteConditionNumber A = 1`. -/
theorem finiteConditionNumber_eq_one_of_eq {A : Matrix n n ℝ} {c : ℝ}
    (hc : c ∈ nonzeroAbsSpectrum A) (heq : ∀ x ∈ nonzeroAbsSpectrum A, x = c) :
    finiteConditionNumber A = 1 := by
  have hdiv : finiteConditionNumber A = c / c :=
    finiteConditionNumber_eq_div_of_bounds hc hc
      (fun x hx ↦ ⟨(heq x hx).ge, (heq x hx).le⟩)
  rw [hdiv, div_self (pos_of_mem_nonzeroAbsSpectrum hc).ne']

/-- Scaling a matrix `A` by a nonzero real scalar `c ≠ 0` scales its real spectrum by `c`. -/
theorem mem_spectrum_smul_iff {c : ℝ} (hc : c ≠ 0) (A : Matrix n n ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ (c • A) ↔ c⁻¹ * μ ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero, not_ne_iff, not_ne_iff]
  have hid : algebraMap ℝ (Matrix n n ℝ) (c⁻¹ * μ) - A =
      c⁻¹ • (algebraMap ℝ (Matrix n n ℝ) μ - c • A) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hid, Matrix.det_smul, mul_eq_zero]
  simp [hc]

/-- Scaling `A` by a nonzero scalar `c ≠ 0` scales `nonzeroAbsSpectrum A` by `|c|`. -/
theorem nonzeroAbsSpectrum_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix n n ℝ) :
    nonzeroAbsSpectrum (c • A) = (fun x : ℝ ↦ |c| * x) '' nonzeroAbsSpectrum A := by
  ext y
  simp only [nonzeroAbsSpectrum, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨μ, ⟨hμ, hμ0⟩, rfl⟩
    refine ⟨|c⁻¹ * μ|, ⟨c⁻¹ * μ, ⟨(mem_spectrum_smul_iff hc A μ).mp hμ,
      mul_ne_zero (inv_ne_zero hc) hμ0⟩, rfl⟩, ?_⟩
    rw [abs_mul, abs_inv, mul_inv_cancel_left₀ (abs_ne_zero.mpr hc)]
  · rintro ⟨x, ⟨μ, ⟨hμ, hμ0⟩, rfl⟩, rfl⟩
    refine ⟨c * μ, ⟨(mem_spectrum_smul_iff hc A (c * μ)).mpr ?_, mul_ne_zero hc hμ0⟩,
      abs_mul c μ⟩
    simpa [← mul_assoc, inv_mul_cancel₀ hc] using hμ

/-- Scaling a matrix `A` by `c ≠ 0` multiplies `maxAbsEigenvalue A` by `|c|`. -/
theorem maxAbsEigenvalue_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix n n ℝ) :
    maxAbsEigenvalue (c • A) = |c| * maxAbsEigenvalue A := by
  rw [maxAbsEigenvalue_def, maxAbsEigenvalue_def, nonzeroAbsSpectrum_smul hc]
  by_cases hne : (nonzeroAbsSpectrum A).Nonempty
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro y ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_nonzeroAbsSpectrum A) hx) hc_pos.le
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le hne fun x hx ↦ ?_
      rw [le_div_iff₀' hc_pos]
      refine le_csSup ?_ ⟨x, hx, rfl⟩
      simpa [← nonzeroAbsSpectrum_smul hc A] using bddAbove_nonzeroAbsSpectrum (c • A)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Scaling a matrix `A` by `c ≠ 0` multiplies `minAbsNonzeroEigenvalue A` by `|c|`. -/
theorem minAbsNonzeroEigenvalue_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix n n ℝ) :
    minAbsNonzeroEigenvalue (c • A) = |c| * minAbsNonzeroEigenvalue A := by
  rw [minAbsNonzeroEigenvalue_def, minAbsNonzeroEigenvalue_def, nonzeroAbsSpectrum_smul hc]
  by_cases hne : (nonzeroAbsSpectrum A).Nonempty
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hc_pos]
      refine le_csInf hne fun x hx ↦ ?_
      rw [div_le_iff₀' hc_pos]
      refine csInf_le ?_ ⟨x, hx, rfl⟩
      simpa [← nonzeroAbsSpectrum_smul hc A] using bddBelow_nonzeroAbsSpectrum (c • A)
    · refine le_csInf (hne.image _) ?_
      rintro y ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le (bddBelow_nonzeroAbsSpectrum A) hx) hc_pos.le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- **Scalar invariance of the finite condition number** (Section S.4): scaling every entry of a
square real matrix `A` by any nonzero scalar `c ≠ 0` (such as changing uniform edge conductances
across a network) leaves `finiteConditionNumber` unchanged. -/
theorem finiteConditionNumber_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix n n ℝ) :
    finiteConditionNumber (c • A) = finiteConditionNumber A := by
  rw [finiteConditionNumber_def, maxAbsEigenvalue_smul hc, minAbsNonzeroEigenvalue_smul hc,
    finiteConditionNumber_def, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

end ConditionNumber

/-! ### 2. Matrix Sparsity $s(A)$ and Block-Diagonal Scalar Padding -/

section Sparsity

variable {m n R : Type*}

section RowNonzeros

variable [Fintype n] [Zero R]

/-- The number of nonzero entries in row `i` of a matrix `A : Matrix m n R`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rowNonzeros (A : Matrix m n R) (i : m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : n ↦ A i j ≠ 0)).card

/-- Explicit formula for `rowNonzeros` when `R` has decidable equality. -/
theorem rowNonzeros_def [DecidableEq R] (A : Matrix m n R) (i : m) :
    rowNonzeros A i = (Finset.univ.filter (fun j : n ↦ A i j ≠ 0)).card := by
  unfold rowNonzeros
  convert rfl

/-- The number of nonzero entries in row `i` is at most the number of columns `Fintype.card n`. -/
theorem rowNonzeros_le_card_col (A : Matrix m n R) (i : m) :
    rowNonzeros A i ≤ Fintype.card n := by
  classical
  rw [rowNonzeros_def]
  exact Finset.card_filter_le _ _

@[simp]
theorem rowNonzeros_zero (i : m) : rowNonzeros (0 : Matrix m n R) i = 0 := by
  classical
  rw [rowNonzeros_def]
  simp

end RowNonzeros

section MatrixSparsity

variable [Fintype m] [Fintype n] [Zero R]

/-- The sparsity $s(A)$ of a matrix `A : Matrix m n R`, defined as the maximum number of nonzero
entries in any row of `A`. -/
@[expose, nolint defsWithUnderscore] noncomputable def matrixSparsity (A : Matrix m n R) : ℕ :=
  Finset.univ.sup (rowNonzeros A)

/-- Definitional expansion of `matrixSparsity`. -/
theorem matrixSparsity_def (A : Matrix m n R) :
    matrixSparsity A = Finset.univ.sup (rowNonzeros A) := rfl

/-- The number of nonzero entries in any row `i` is bounded above by `matrixSparsity A`. -/
theorem rowNonzeros_le_matrixSparsity (A : Matrix m n R) (i : m) :
    rowNonzeros A i ≤ matrixSparsity A :=
  Finset.le_sup (Finset.mem_univ i)

/-- The matrix sparsity `matrixSparsity A` is at most `k` if and only if every row has at most
`k` nonzero entries. -/
theorem matrixSparsity_le_iff (A : Matrix m n R) {k : ℕ} :
    matrixSparsity A ≤ k ↔ ∀ i : m, rowNonzeros A i ≤ k := by
  simp [matrixSparsity]

/-- If there exists a row index `i` with `k ≤ rowNonzeros A i`, then `k ≤ matrixSparsity A`. -/
theorem le_matrixSparsity_of_exists (A : Matrix m n R) {k : ℕ}
    (h : ∃ i : m, k ≤ rowNonzeros A i) : k ≤ matrixSparsity A := by
  obtain ⟨i, hi⟩ := h
  exact hi.trans (rowNonzeros_le_matrixSparsity A i)

/-- If a matrix `A` over a nonempty row index type has exactly `d` nonzero entries in every row,
then `matrixSparsity A = d`. -/
theorem matrixSparsity_eq_of_const [Nonempty m] (A : Matrix m n R) {d : ℕ}
    (h : ∀ i : m, rowNonzeros A i = d) : matrixSparsity A = d := by
  refine le_antisymm ?_ ?_
  · rw [matrixSparsity_le_iff]
    intro i
    exact (h i).le
  · obtain ⟨i₀⟩ := ‹Nonempty m›
    rw [← h i₀]
    exact rowNonzeros_le_matrixSparsity A i₀

/-- The sparsity of `A` is at most the number of columns `Fintype.card n`. -/
theorem matrixSparsity_le_card_col (A : Matrix m n R) :
    matrixSparsity A ≤ Fintype.card n := by
  rw [matrixSparsity_le_iff]
  exact rowNonzeros_le_card_col A

@[simp]
theorem matrixSparsity_zero : matrixSparsity (0 : Matrix m n R) = 0 := by
  simp [matrixSparsity]

end MatrixSparsity

section Smul

variable [Fintype n] [Semiring R] [NoZeroDivisors R]

/-- Scaling a matrix `A` by a nonzero scalar `c ≠ 0` in a domain preserves the number of nonzero
entries in every row. -/
theorem rowNonzeros_smul {c : R} (hc : c ≠ 0) (A : Matrix m n R) (i : m) :
    rowNonzeros (c • A) i = rowNonzeros A i := by
  classical
  rw [rowNonzeros_def, rowNonzeros_def]
  congr 1
  ext j
  simp [Matrix.smul_apply, hc]

/-- Scaling a matrix `A` by a nonzero scalar `c ≠ 0` in a domain preserves `matrixSparsity`. -/
theorem matrixSparsity_smul [Fintype m] {c : R} (hc : c ≠ 0) (A : Matrix m n R) :
    matrixSparsity (c • A) = matrixSparsity A := by
  rw [matrixSparsity_def, matrixSparsity_def]
  congr 1
  ext i
  exact rowNonzeros_smul hc A i

end Smul

section Padding

/-- Block-diagonal padding of a square matrix `A : Matrix m m R` with a scalar diagonal block
$\mathcal{D} = d I_k$, producing $\begin{pmatrix} A & 0 \\ 0 & d I_k \end{pmatrix}$. -/
@[expose, nolint defsWithUnderscore]
def padWithScalar [Zero R] (A : Matrix m m R) (k : Type*) [DecidableEq k] (d : R) :
    Matrix (m ⊕ k) (m ⊕ k) R :=
  Matrix.fromBlocks A 0 0 (Matrix.diagonal (fun _ : k ↦ d))

/-- Definitional expansion of `padWithScalar`. -/
theorem padWithScalar_def [Zero R] (A : Matrix m m R) (k : Type*) [DecidableEq k] (d : R) :
    padWithScalar A k d = Matrix.fromBlocks A 0 0 (Matrix.diagonal (fun _ : k ↦ d)) := rfl

/-- If `A` is Hermitian over `ℝ` (symmetric), then `padWithScalar A k d` is Hermitian. -/
theorem isHermitian_padWithScalar (A : Matrix m m ℝ) (k : Type*) [DecidableEq k] (d : ℝ)
    (hA : A.IsHermitian) : (padWithScalar A k d).IsHermitian := by
  rw [padWithScalar_def]
  refine Matrix.IsHermitian.fromBlocks hA (by simp) ?_
  ext i j
  by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]

variable {k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- For any row `Sum.inl i` belonging to the original block, `padWithScalar A k d` has the same
number of nonzero entries as row `i` of `A`. -/
theorem rowNonzeros_padWithScalar_inl [Zero R] (A : Matrix m m R) (d : R) (i : m) :
    rowNonzeros (padWithScalar A k d) (Sum.inl i) = rowNonzeros A i := by
  classical
  rw [rowNonzeros_def, rowNonzeros_def]
  have hmap :
      Finset.univ.filter (fun j : m ⊕ k ↦ padWithScalar A k d (Sum.inl i) j ≠ 0) =
        (Finset.univ.filter (fun j : m ↦ A i j ≠ 0)).map
          ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (j | j) <;> rw [Finset.mem_filter] <;> simp [padWithScalar]
  rw [hmap, Finset.card_map]

/-- For any padded row `Sum.inr j`, `padWithScalar A k d` has at most one nonzero entry. -/
theorem rowNonzeros_padWithScalar_inr_le_one [Zero R] (A : Matrix m m R) (d : R) (j : k) :
    rowNonzeros (padWithScalar A k d) (Sum.inr j) ≤ 1 := by
  classical
  rw [rowNonzeros_def]
  have hsub :
      Finset.univ.filter (fun col : m ⊕ k ↦ padWithScalar A k d (Sum.inr j) col ≠ 0) ⊆
        {Sum.inr j} := by
    intro col hcol
    rw [Finset.mem_filter] at hcol
    rw [Finset.mem_singleton]
    rcases col with col | col
    · exfalso
      exact hcol.2 (by simp [padWithScalar, Matrix.fromBlocks_apply₂₁])
    · by_contra hne
      have hne' : j ≠ col := fun h ↦ hne (congrArg Sum.inr h.symm)
      exact hcol.2 (by simp [padWithScalar, Matrix.fromBlocks_apply₂₂,
        Matrix.diagonal_apply_ne _ hne'])
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Block-diagonal scalar padding preserves matrix sparsity whenever `1 ≤ matrixSparsity A`. -/
theorem matrixSparsity_padWithScalar_eq [Zero R] (A : Matrix m m R) (d : R)
    (hs : 1 ≤ matrixSparsity A) :
    matrixSparsity (padWithScalar A k d) = matrixSparsity A := by
  refine le_antisymm ?_ ?_
  · rw [matrixSparsity_le_iff]
    rintro (i | j)
    · rw [rowNonzeros_padWithScalar_inl]
      exact rowNonzeros_le_matrixSparsity A i
    · exact (rowNonzeros_padWithScalar_inr_le_one A d j).trans hs
  · rw [matrixSparsity_le_iff]
    intro i
    rw [← rowNonzeros_padWithScalar_inl A (k := k) d i]
    exact rowNonzeros_le_matrixSparsity (padWithScalar A k d) (Sum.inl i)

/-- The padded block-diagonal linear system
$\begin{pmatrix} A & 0 \\ 0 & d I_k \end{pmatrix} \begin{pmatrix} x \\ 0 \end{pmatrix} =
\begin{pmatrix} b \\ 0 \end{pmatrix}$ holds if and only if $A x = b$. -/
theorem mulVec_padWithScalar_elim_zero [Semiring R] (A : Matrix m m R) (d : R) (x b : m → R) :
    (padWithScalar A k d).mulVec (Sum.elim x 0) = Sum.elim b 0 ↔ A.mulVec x = b := by
  rw [padWithScalar_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Matrix.mulVec_zero,
    add_zero]
  constructor
  · intro h
    ext i
    exact congrFun h (Sum.inl i)
  · intro h
    rw [h]

private lemma mem_spectrum_matrix_iff_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ M ↔ (algebraMap ℝ (Matrix ι ι ℝ) μ - M).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff]

private lemma algebraMap_sub_padWithScalar [DecidableEq m] (A : Matrix m m ℝ) (d μ : ℝ) :
    algebraMap ℝ (Matrix (m ⊕ k) (m ⊕ k) ℝ) μ - padWithScalar A k d =
      Matrix.fromBlocks (algebraMap ℝ (Matrix m m ℝ) μ - A) 0 0
        (Matrix.diagonal (fun _ : k ↦ μ - d)) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, padWithScalar_def]
  ext (i | i) (j | j) <;> simp [Matrix.smul_one_eq_diagonal, Matrix.diagonal_apply]
  split_ifs <;> ring

/-- Real spectrum of a scalar-padded block matrix `padWithScalar A k d`: when `k` is nonempty,
it equals `(spectrum ℝ A) ∪ {d}`. -/
theorem mem_spectrum_padWithScalar_of_nonempty [DecidableEq m] [Nonempty k]
    (A : Matrix m m ℝ) (d μ : ℝ) :
    μ ∈ spectrum ℝ (padWithScalar A k d) ↔ μ ∈ spectrum ℝ A ∨ μ = d := by
  rw [mem_spectrum_matrix_iff_det_eq_zero, mem_spectrum_matrix_iff_det_eq_zero,
    algebraMap_sub_padWithScalar, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal,
    Finset.prod_const, Finset.card_univ, mul_eq_zero,
    pow_eq_zero_iff Fintype.card_ne_zero, sub_eq_zero]

/-- Real spectrum of a scalar-padded block matrix `padWithScalar A k d` when `k` is empty. -/
theorem mem_spectrum_padWithScalar_of_isEmpty [DecidableEq m] [IsEmpty k]
    (A : Matrix m m ℝ) (d μ : ℝ) :
    μ ∈ spectrum ℝ (padWithScalar A k d) ↔ μ ∈ spectrum ℝ A := by
  rw [mem_spectrum_matrix_iff_det_eq_zero, mem_spectrum_matrix_iff_det_eq_zero,
    algebraMap_sub_padWithScalar, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_isEmpty (A := Matrix.diagonal fun _ : k ↦ μ - d), mul_one]

/-- **Condition-number invariance under scalar block padding** (Section S.4): padding a matrix `A`
with `d ≠ 0` such that `minAbsNonzeroEigenvalue A ≤ |d| ≤ maxAbsEigenvalue A` preserves
`finiteConditionNumber`. -/
theorem finiteConditionNumber_padWithScalar_eq [DecidableEq m] (A : Matrix m m ℝ) {d : ℝ}
    (hd0 : d ≠ 0) (hlow : minAbsNonzeroEigenvalue A ≤ |d|)
    (hhigh : |d| ≤ maxAbsEigenvalue A) :
    finiteConditionNumber (padWithScalar A k d) = finiteConditionNumber A := by
  by_cases hA_ne : (nonzeroAbsSpectrum A).Nonempty
  · by_cases hk : Nonempty k
    · have hspec : nonzeroAbsSpectrum (padWithScalar A k d) =
          insert |d| (nonzeroAbsSpectrum A) := by
        ext x
        simp only [nonzeroAbsSpectrum, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_insert_iff]
        constructor
        · rintro ⟨μ, ⟨hμ, hμ0⟩, rfl⟩
          rcases (mem_spectrum_padWithScalar_of_nonempty A d μ).mp hμ with hA | rfl
          · exact Or.inr ⟨μ, ⟨hA, hμ0⟩, rfl⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨μ, ⟨hμ, hμ0⟩, rfl⟩)
          · exact ⟨d, ⟨(mem_spectrum_padWithScalar_of_nonempty A d d).mpr (Or.inr rfl), hd0⟩,
              rfl⟩
          · exact ⟨μ, ⟨(mem_spectrum_padWithScalar_of_nonempty A d μ).mpr (Or.inl hμ), hμ0⟩,
              rfl⟩
      have hm : minAbsNonzeroEigenvalue A ∈ nonzeroAbsSpectrum A :=
        (finite_nonzeroAbsSpectrum A).isClosed.csInf_mem hA_ne (bddBelow_nonzeroAbsSpectrum A)
      have hM : maxAbsEigenvalue A ∈ nonzeroAbsSpectrum A :=
        (finite_nonzeroAbsSpectrum A).isClosed.csSup_mem hA_ne (bddAbove_nonzeroAbsSpectrum A)
      refine (finiteConditionNumber_eq_div_of_bounds ?_ ?_ ?_).trans
        (finiteConditionNumber_def A).symm
      · rw [hspec]; exact Or.inr hm
      · rw [hspec]; exact Or.inr hM
      · intro x hx
        rw [hspec, Set.mem_insert_iff] at hx
        rcases hx with rfl | hx
        · exact ⟨hlow, hhigh⟩
        · exact ⟨csInf_le (bddBelow_nonzeroAbsSpectrum A) hx,
            le_csSup (bddAbove_nonzeroAbsSpectrum A) hx⟩
    · rw [not_nonempty_iff] at hk
      have hspec : nonzeroAbsSpectrum (padWithScalar A k d) = nonzeroAbsSpectrum A := by
        ext x
        simp only [nonzeroAbsSpectrum, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨μ, ⟨hμ, hμ0⟩, rfl⟩
          exact ⟨μ, ⟨(mem_spectrum_padWithScalar_of_isEmpty A d μ).mp hμ, hμ0⟩, rfl⟩
        · rintro ⟨μ, ⟨hμ, hμ0⟩, rfl⟩
          exact ⟨μ, ⟨(mem_spectrum_padWithScalar_of_isEmpty A d μ).mpr hμ, hμ0⟩, rfl⟩
      rw [finiteConditionNumber_def, finiteConditionNumber_def,
        maxAbsEigenvalue_def, maxAbsEigenvalue_def,
        minAbsNonzeroEigenvalue_def, minAbsNonzeroEigenvalue_def, hspec]
  · rw [Set.not_nonempty_iff_eq_empty] at hA_ne
    exfalso
    have h0' : maxAbsEigenvalue A = 0 := by simp [maxAbsEigenvalue_def, hA_ne]
    rw [h0'] at hhigh
    exact abs_ne_zero.mpr hd0 (le_antisymm hhigh (abs_nonneg d))

end Padding

end Sparsity

/-! ### 3. System Size $\mathcal{N}(A)$ -/

section SystemSize

variable {m n R : Type*} [Fintype m]

/-- The system size $\mathcal{N}(A)$ of a matrix `A : Matrix m n R`, defined as its number of
rows `Fintype.card m`. -/
@[expose, nolint defsWithUnderscore] def systemSize (_ : Matrix m n R) : ℕ :=
  Fintype.card m

/-- Definitional expansion of `systemSize`. -/
theorem systemSize_def (A : Matrix m n R) :
    systemSize A = Fintype.card m := rfl

@[simp]
theorem systemSize_eq_card (A : Matrix m n R) :
    systemSize A = Fintype.card m := rfl

/-- Block-diagonal scalar padding adds the size of the padding index type `k` to `systemSize`. -/
theorem systemSize_padWithScalar [Zero R] (A : Matrix m m R) (k : Type*) [Fintype k]
    [DecidableEq k] (d : R) :
    systemSize (padWithScalar A k d) = Fintype.card m + Fintype.card k :=
  Fintype.card_sum

end SystemSize

end Papers.arxiv_2509_00913

end
