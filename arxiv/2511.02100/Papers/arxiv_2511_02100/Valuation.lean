module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Mendoza-Smith, "Geometric Data
   Valuation via Leverage Scores", arXiv:2511.02100 (v1), https://arxiv.org/abs/2511.02100.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.RidgeLeverage
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Leverage and Ridge-Leverage Data Valuation Functions

This module formalizes the geometric data valuation definitions and structural properties from
Section 1 of Rodrigo Mendoza-Smith, *Geometric Data Valuation via Leverage Scores*
(`arXiv:2511.02100v1`):

- **Unregularized leverage scores and normalized valuation**: for a data matrix
  `X : Matrix n d ℝ`, the leverage score `leverageValuationScore X i = x_iᵀ (Xᵀ X)⁻¹ x_i`
  (Eq. (6), `main.tex:211-214`) and normalized valuation
  `leverageValuation X i = ℓ_i / ∑ j, ℓ_j` (Eq. (7), `main.tex:222-225`), together with their
  orthonormal-basis polar representation when `X.rank = Fintype.card d`, proving
  `∑ i, ℓ_i = Fintype.card d`, `0 ≤ ℓ_i ≤ 1`, and `∑ i, π_i = 1`.
- **Ridge leverage scores and normalized ridge valuation**: for `lam > 0`, the ridge leverage
  score `ridgeLeverageScore X lam i = x_iᵀ (Xᵀ X + lam • I)⁻¹ x_i`, statistical dimension
  `statDim X lam = ∑ i, ℓ_i^{(lam)}`, and normalized ridge valuation
  `ridgeLeverageValuation X lam i = ℓ_i^{(lam)} / statDim X lam` (Eq. (9), `main.tex:256-261`),
  including the strict interval bounds `ℓ_i^{(lam)} ∈ (0, 1)` for nonzero rows and
  `0 < statDim X lam < Fintype.card d`.
- **Coalition utility functions and optimal experimental design**: subspace-span utility
  `spanUtility X S = Submodule.span ℝ (X '' S)`, normalized dimension `normalizedSpanUtility`,
  D-optimality `dOptimalUtility X lam S = Real.log (X_Sᵀ X_S + lam • I).det`,
  A-optimality `aOptimalUtility X lam S = -(X_Sᵀ X_S + lam • I)⁻¹.trace`, their
  surplus-normalized forms, and exact rank-one marginal gains in terms of ridge leverage.

## Main declarations
- `Papers.arxiv_2511_02100.leverageValuationScore`, `leverageValuationScore_def`,
  `leverageValuationScore_zero`, `leverageValuation`
- `Papers.arxiv_2511_02100.posDef_transpose_mul_self_of_rank_eq`,
  `sum_leverageValuationScore_eq_card`, `leverageValuationScore_le_one`,
  `leverageValuation_eq_div_card`, `sum_leverageValuation_eq_one`
- `Papers.arxiv_2511_02100.ridgeLeverageValuation`, `ridgeLeverageValuation_def`,
  `ridgeLeverageValuation_zero`, `sum_ridgeLeverageValuation_eq_one`,
  `ridgeLeverageScore_mem_Ioo`, `statDim_mem_Ioo`
- `Papers.arxiv_2511_02100.spanUtility`, `normalizedSpanUtility`, `coalitionGram`,
  `dOptimalUtility`, `aOptimalUtility`, `normalizedDOptimalUtility`, `normalizedAOptimalUtility`
- `Papers.arxiv_2511_02100.dOptimalUtility_insert_sub`, `dOptimalUtility_insert_sub_pos`,
  `dOptimalUtility_le_insert`, `dOptimalUtility_empty_le`, `dOptimalUtility_univ_sub_empty_pos`,
  `aOptimalUtility_insert_sub`, `aOptimalUtility_insert_sub_pos`,
  `aOptimalUtility_le_insert`, `aOptimalUtility_empty_le`, `aOptimalUtility_univ_sub_empty_pos`

## Source correspondence
`main.tex` (`arXiv:2511.02100v1`):
- Eq. (6) (`main.tex:211-214`): `leverageValuationScore`
- Eq. (7) (`main.tex:222-225`): `leverageValuation`
- Eq. (9) (`main.tex:256-261`): `Matrix.ridgeLeverageScore`, `ridgeLeverageValuation`
- Section 1 D- and A-optimality rank-one identities (`main.tex:263-297`):
  `dOptimalUtility_insert_sub`, `dOptimalUtility_insert_sub_pos`,
  `aOptimalUtility_insert_sub`, `aOptimalUtility_insert_sub_pos`

## Formalization notes
None in this module; see `Papers/arxiv_2511_02100/README.md` (`## Formalization Notes`) for global
source notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02100

open Matrix
open scoped MatrixOrder

/-! ### 1. Unregularized Leverage Scores and Normalized Valuation -/

section UnregularizedLeverage

variable {n d : Type*} [Fintype n] [Fintype d]

/-- The unregularized statistical leverage score `ℓ_i = x_iᵀ (Xᵀ X)⁻¹ x_i` of the `i`-th row of
`X : Matrix n d ℝ`. -/
def leverageValuationScore [DecidableEq d] (X : Matrix n d ℝ) (i : n) : ℝ :=
  Matrix.ridgeLeverageScore X 0 i

/-- Definitional unfolding of `leverageValuationScore`. -/
lemma leverageValuationScore_def [DecidableEq d] (X : Matrix n d ℝ) (i : n) :
    leverageValuationScore X i = X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) := by
  simp [leverageValuationScore, Matrix.ridgeLeverageScore_def, Matrix.ridgeGram_def]

@[simp, grind =]
lemma leverageValuationScore_zero [DecidableEq d] (i : n) :
    leverageValuationScore (0 : Matrix n d ℝ) i = 0 := by
  simp [leverageValuationScore]

/-- Leverage scores are nonnegative for every real matrix `X` and row `i`. -/
theorem leverageValuationScore_nonneg [DecidableEq d] (X : Matrix n d ℝ) (i : n) :
    0 ≤ leverageValuationScore X i :=
  Matrix.ridgeLeverageScore_nonneg X le_rfl i

/-- The normalized leverage-based data valuation `π_i = ℓ_i / ∑ j, ℓ_j`. -/
def leverageValuation [DecidableEq d] (X : Matrix n d ℝ) (i : n) : ℝ :=
  leverageValuationScore X i / ∑ j : n, leverageValuationScore X j

/-- Definitional unfolding of `leverageValuation`. -/
lemma leverageValuation_def [DecidableEq d] (X : Matrix n d ℝ) (i : n) :
    leverageValuation X i = leverageValuationScore X i / ∑ j : n, leverageValuationScore X j := by
  rfl

@[simp, grind =]
lemma leverageValuation_zero [DecidableEq d] (i : n) :
    leverageValuation (0 : Matrix n d ℝ) i = 0 := by
  simp [leverageValuation]

omit [Fintype n] in
/-- Full column rank `X.rank = Fintype.card d` implies injectivity of `X.mulVec`. -/
theorem injective_mulVec_of_rank_eq {X : Matrix n d ℝ} (hrank : X.rank = Fintype.card d) :
    Function.Injective X.mulVec := by
  have hrk := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_pi ℝ] at hrk
  have hker0 : Module.finrank ℝ (LinearMap.ker X.mulVecLin) = 0 := by
    change X.rank + Module.finrank ℝ (LinearMap.ker X.mulVecLin) = Fintype.card d at hrk
    omega
  have hkerBot : LinearMap.ker X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
  exact LinearMap.ker_eq_bot.mp hkerBot

/-- When `X : Matrix n d ℝ` has full column rank `X.rank = Fintype.card d`, the Gram matrix
`Xᵀ * X` is positive definite. -/
theorem posDef_transpose_mul_self_of_rank_eq {X : Matrix n d ℝ} (hrank : X.rank = Fintype.card d) :
    (Xᵀ * X).PosDef := by
  have hinj := injective_mulVec_of_rank_eq hrank
  refine PosDef.of_dotProduct_mulVec_pos (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self X)
    fun x hx ↦ ?_
  have hXx : X *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (h0.trans (mulVec_zero X).symm))
  have hdot : star x ⬝ᵥ ((Xᵀ * X) *ᵥ x) = (X *ᵥ x) ⬝ᵥ (X *ᵥ x) := by
    rw [star_trivial, ← mulVec_mulVec]
    exact dotProduct_transpose_mulVec X x (X *ᵥ x)
  rw [hdot]
  obtain ⟨i, hi⟩ : ∃ i : n, (X *ᵥ x) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hXx (funext hall)
  exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg ((X *ᵥ x) k))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma exists_orthonormal_polar_factor [DecidableEq d] {X : Matrix n d ℝ}
    (hrank : X.rank = Fintype.card d) :
    ∃ Q : Matrix n d ℝ, Qᵀ * Q = 1 ∧
      ∀ i : n, leverageValuationScore X i = Matrix.leverageScore Q i := by
  have hG : (Xᵀ * X).PosDef := posDef_transpose_mul_self_of_rank_eq hrank
  set H : Matrix d d ℝ := CFC.sqrt (Xᵀ * X)
  have hHpsd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᵀ * X))
  have hHsymm : Hᵀ = H := isHermitian_iff_isSymm.mp hHpsd.isHermitian
  have hHH : H * H = Xᵀ * X := CFC.sqrt_mul_sqrt_self (Xᵀ * X) hG.posSemidef.nonneg
  have hHdet : H.det ≠ 0 := fun h0 ↦ by
    have hpos := hG.det_pos
    rw [← hHH, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hH_inv : H * H⁻¹ = 1 := mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hHdet)
  have hinv_H : H⁻¹ * H = 1 := nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hHdet)
  have hinv_symm : (H⁻¹)ᵀ = H⁻¹ := by rw [Matrix.transpose_nonsing_inv, hHsymm]
  have hinv_sq : H⁻¹ * H⁻¹ = (Xᵀ * X)⁻¹ := calc
    H⁻¹ * H⁻¹ = (H⁻¹ * H⁻¹) * ((Xᵀ * X) * (Xᵀ * X)⁻¹) := by
          rw [mul_nonsing_inv (Xᵀ * X) (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), Matrix.mul_one]
      _ = (H⁻¹ * (H⁻¹ * H)) * H * (Xᵀ * X)⁻¹ := by rw [← hHH]; simp only [Matrix.mul_assoc]
      _ = 1 * (Xᵀ * X)⁻¹ := by rw [hinv_H, Matrix.mul_one, hinv_H]
      _ = (Xᵀ * X)⁻¹ := Matrix.one_mul _
  refine ⟨X * H⁻¹, ?_, fun i ↦ ?_⟩
  · calc (X * H⁻¹)ᵀ * (X * H⁻¹)
        = H⁻¹ * (Xᵀ * X) * H⁻¹ := by
            rw [transpose_mul, hinv_symm, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X H⁻¹,
              ← Matrix.mul_assoc H⁻¹ (Xᵀ * X) H⁻¹]
      _ = H⁻¹ * (H * H) * H⁻¹ := by rw [hHH]
      _ = (H⁻¹ * H) * (H * H⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_H, hH_inv, Matrix.mul_one]
  · rw [leverageValuationScore_def, Matrix.leverageScore_def]
    have hrow (j : d) : (X * H⁻¹) i j = (H⁻¹ *ᵥ X i) j := by
      rw [Matrix.mul_apply, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, show H⁻¹ k j = (H⁻¹)ᵀ j k from rfl, hinv_symm]
    have hsum_row : ∑ j : d, ‖(X * H⁻¹) i j‖ ^ 2 = ∑ j : d, (H⁻¹ *ᵥ X i) j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hrow j, Real.norm_eq_abs, sq_abs]
    rw [hsum_row]
    calc X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i)
        = X i ⬝ᵥ ((H⁻¹ * H⁻¹) *ᵥ X i) := by rw [hinv_sq]
      _ = X i ⬝ᵥ ((H⁻¹)ᵀ *ᵥ (H⁻¹ *ᵥ X i)) := by rw [hinv_symm, mulVec_mulVec]
      _ = (H⁻¹ *ᵥ X i) ⬝ᵥ (H⁻¹ *ᵥ X i) :=
          dotProduct_transpose_mulVec H⁻¹ (X i) (H⁻¹ *ᵥ X i)
      _ = ∑ j : d, (H⁻¹ *ᵥ X i) j ^ 2 := by simp [dotProduct, sq]

/-- For full column rank `X.rank = Fintype.card d`, the sum of unregularized leverage scores equals
the ambient feature dimension `Fintype.card d` (`Tr(H) = d`). -/
theorem sum_leverageValuationScore_eq_card [DecidableEq d] {X : Matrix n d ℝ}
    (hrank : X.rank = Fintype.card d) :
    ∑ i : n, leverageValuationScore X i = (Fintype.card d : ℝ) := by
  obtain ⟨Q, hQ, hlev⟩ := exists_orthonormal_polar_factor hrank
  simp_rw [hlev]
  exact Matrix.sum_leverageScore_eq_card
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ)

/-- For full column rank `X.rank = Fintype.card d`, every leverage score satisfies `ℓ_i ≤ 1`. -/
theorem leverageValuationScore_le_one [DecidableEq d] {X : Matrix n d ℝ}
    (hrank : X.rank = Fintype.card d) (i : n) :
    leverageValuationScore X i ≤ 1 := by
  obtain ⟨Q, hQ, hlev⟩ := exists_orthonormal_polar_factor hrank
  rw [hlev]
  exact Matrix.leverageScore_le_one
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ) i

/-- For full column rank `X.rank = Fintype.card d`, `leverageValuationScore X i = 0` if and only if
the `i`-th row `X i` is zero. -/
theorem leverageValuationScore_eq_zero_iff [DecidableEq d] {X : Matrix n d ℝ}
    (hrank : X.rank = Fintype.card d) (i : n) :
    leverageValuationScore X i = 0 ↔ X i = 0 := by
  have hGinv : (Xᵀ * X)⁻¹.PosDef := (posDef_transpose_mul_self_of_rank_eq hrank).inv
  constructor
  · intro h0
    rw [leverageValuationScore_def] at h0
    by_contra hne
    exact (hGinv.re_dotProduct_pos hne).ne' (by simpa using h0)
  · intro h0
    rw [leverageValuationScore_def, h0, mulVec_zero, dotProduct_zero]

/-- For full column rank `X.rank = Fintype.card d`,
`leverageValuation X i = ℓ_i / Fintype.card d`. -/
theorem leverageValuation_eq_div_card [DecidableEq d] {X : Matrix n d ℝ}
    (hrank : X.rank = Fintype.card d) (i : n) :
    leverageValuation X i = leverageValuationScore X i / (Fintype.card d : ℝ) := by
  rw [leverageValuation_def, sum_leverageValuationScore_eq_card hrank]

/-- For full column rank `X.rank = Fintype.card d` and nonempty feature space `[Nonempty d]`,
the normalized leverage valuations sum to `1`. -/
theorem sum_leverageValuation_eq_one [DecidableEq d] {X : Matrix n d ℝ} [Nonempty d]
    (hrank : X.rank = Fintype.card d) :
    ∑ i : n, leverageValuation X i = 1 := by
  simp_rw [leverageValuation_eq_div_card hrank, ← Finset.sum_div,
    sum_leverageValuationScore_eq_card hrank]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end UnregularizedLeverage

/-! ### 2. Normalized Ridge Leverage Valuation -/

section RidgeValuation

/-- The normalized ridge-leverage valuation
`π_i^{(lam)} = ℓ_i^{(lam)} / ∑ j, ℓ_j^{(lam)} = ridgeLeverageScore X lam i / statDim X lam`. -/
def ridgeLeverageValuation {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (i : n) : ℝ :=
  Matrix.ridgeLeverageScore X lam i / Matrix.statDim X lam

/-- Definitional unfolding of `ridgeLeverageValuation`. -/
lemma ridgeLeverageValuation_def {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (i : n) :
    ridgeLeverageValuation X lam i =
      Matrix.ridgeLeverageScore X lam i / Matrix.statDim X lam := by
  rfl

@[simp, grind =]
lemma ridgeLeverageValuation_zero {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (lam : ℝ) (i : n) :
    ridgeLeverageValuation (0 : Matrix n d ℝ) lam i = 0 := by
  simp [ridgeLeverageValuation]

/-- For `lam ≥ 0`, every normalized ridge leverage score is nonnegative. -/
theorem ridgeLeverageValuation_nonneg {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (i : n) :
    0 ≤ ridgeLeverageValuation X lam i :=
  div_nonneg (Matrix.ridgeLeverageScore_nonneg X hlam i) (Matrix.statDim_nonneg X hlam)

/-- For `X ≠ 0` and `lam > 0`, `ridgeLeverageValuation X lam i` agrees with the real mass of
`Matrix.ridgeLeveragePMF X lam hX hlam i`. -/
theorem ridgeLeverageValuation_eq_pmf_toReal {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam) (i : n) :
    ridgeLeverageValuation X lam i = (Matrix.ridgeLeveragePMF X lam hX hlam i).toReal :=
  (Matrix.ridgeLeveragePMF_toReal X lam hX hlam i).symm

/-- For `X ≠ 0` and `lam > 0`, the normalized ridge leverage valuations sum to `1`. -/
theorem sum_ridgeLeverageValuation_eq_one {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hX : X ≠ 0) (hlam : 0 < lam) :
    ∑ i : n, ridgeLeverageValuation X lam i = 1 := by
  simp_rw [ridgeLeverageValuation_def, ← Finset.sum_div, ← Matrix.statDim_def]
  exact div_self ((Matrix.statDim_pos_iff X hlam).mpr hX).ne'

/-- When `X` has full column rank `X.rank = Fintype.card d` and `[Nonempty d]`, `X ≠ 0`. -/
theorem ne_zero_of_rank_eq {n d : Type*} [Fintype d] [Nonempty d] {X : Matrix n d ℝ}
    (hrank : X.rank = Fintype.card d) :
    X ≠ 0 := by
  intro h0
  rw [h0, Matrix.rank_zero] at hrank
  exact Fintype.card_ne_zero hrank.symm

/-- For `lam > 0` and any nonzero row `X i ≠ 0`, the ridge leverage score lies strictly in
`(0, 1)`. -/
theorem ridgeLeverageScore_mem_Ioo {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) {i : n} (hXi : X i ≠ 0) :
    Matrix.ridgeLeverageScore X lam i ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(Matrix.ridgeLeverageScore_pos_iff X hlam i).mpr hXi, Matrix.ridgeLeverageScore_lt_one X hlam i⟩

/-- For `X ≠ 0`, `lam > 0`, and `[Nonempty d]`, the statistical dimension lies strictly in
`(0, Fintype.card d)`. -/
theorem statDim_mem_Ioo {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d] [Nonempty d]
    (X : Matrix n d ℝ) {lam : ℝ} (hX : X ≠ 0) (hlam : 0 < lam) :
    Matrix.statDim X lam ∈ Set.Ioo (0 : ℝ) (Fintype.card d : ℝ) :=
  ⟨(Matrix.statDim_pos_iff X hlam).mpr hX, Matrix.statDim_lt_card X hlam⟩

end RidgeValuation

/-! ### 3. Coalition Utilities and Optimal Experimental Design Criteria -/

section CoalitionUtilities

/-- The subspace-span coalition utility `U(S) = span {x_i : i ∈ S}` (Theorem 1, `main.tex:237`). -/
def spanUtility {n d : Type*} (X : Matrix n d ℝ) (S : Finset n) : Submodule ℝ (d → ℝ) :=
  Submodule.span ℝ ((fun i : n ↦ X i) '' (S : Set n))

/-- Definitional unfolding of `spanUtility`. -/
lemma spanUtility_def {n d : Type*} (X : Matrix n d ℝ) (S : Finset n) :
    spanUtility X S = Submodule.span ℝ ((fun i : n ↦ X i) '' (S : Set n)) := by
  rfl

@[simp, grind =]
lemma spanUtility_empty {n d : Type*} (X : Matrix n d ℝ) :
    spanUtility X ∅ = ⊥ := by
  simp [spanUtility]

/-- Scalarized normalized-dimension utility `S ↦ finrank ℝ (spanUtility X S) / Fintype.card d`. -/
def normalizedSpanUtility {n d : Type*} [Fintype d] (X : Matrix n d ℝ) (S : Finset n) : ℝ :=
  (Module.finrank ℝ (spanUtility X S) : ℝ) / (Fintype.card d : ℝ)

/-- Definitional unfolding of `normalizedSpanUtility`. -/
lemma normalizedSpanUtility_def {n d : Type*} [Fintype d] (X : Matrix n d ℝ) (S : Finset n) :
    normalizedSpanUtility X S =
      (Module.finrank ℝ (spanUtility X S) : ℝ) / (Fintype.card d : ℝ) := by
  rfl

@[simp, grind =]
lemma normalizedSpanUtility_empty {n d : Type*} [Fintype d] (X : Matrix n d ℝ) :
    normalizedSpanUtility X ∅ = 0 := by
  simp [normalizedSpanUtility]

/-- For full column rank `X.rank = Fintype.card d`, the grand coalition spans all of `d → ℝ`. -/
theorem spanUtility_univ_eq_top {n d : Type*} [Fintype n] [Fintype d] {X : Matrix n d ℝ}
    (hrank : X.rank = Fintype.card d) :
    spanUtility X Finset.univ = ⊤ := by
  have hcol : Set.range Xᵀ.col = Set.range (fun i : n ↦ X i) := rfl
  have hspan_range : spanUtility X Finset.univ = LinearMap.range Xᵀ.mulVecLin := by
    rw [spanUtility_def, Finset.coe_univ, Set.image_univ, Matrix.range_mulVecLin Xᵀ, hcol]
  have hT_rank : Xᵀ.rank = Fintype.card d := by
    rw [Matrix.rank_transpose, hrank]
  exact hspan_range.trans (Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_pi ℝ]
    exact hT_rank))

/-- For full column rank `X.rank = Fintype.card d` and `[Nonempty d]`,
`normalizedSpanUtility X Finset.univ = 1`. -/
theorem normalizedSpanUtility_univ_eq_one {n d : Type*} [Fintype n] [Fintype d] [Nonempty d]
    {X : Matrix n d ℝ} (hrank : X.rank = Fintype.card d) :
    normalizedSpanUtility X Finset.univ = 1 := by
  rw [normalizedSpanUtility_def, spanUtility_univ_eq_top hrank, finrank_top, Module.finrank_pi ℝ]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The coalition ridge-regularized Gram matrix `X_Sᵀ X_S + lam • I_d` for `S : Finset n`. -/
def coalitionGram {n d : Type*} [DecidableEq d] (X : Matrix n d ℝ) (lam : ℝ) (S : Finset n) :
    Matrix d d ℝ :=
  (∑ k ∈ S, vecMulVec (X k) (X k)) + lam • (1 : Matrix d d ℝ)

/-- Definitional unfolding of `coalitionGram`. -/
lemma coalitionGram_def {n d : Type*} [DecidableEq d] (X : Matrix n d ℝ) (lam : ℝ) (S : Finset n) :
    coalitionGram X lam S = (∑ k ∈ S, vecMulVec (X k) (X k)) + lam • (1 : Matrix d d ℝ) := by
  rfl

@[simp, grind =]
lemma coalitionGram_empty {n d : Type*} [DecidableEq d] (X : Matrix n d ℝ) (lam : ℝ) :
    coalitionGram X lam ∅ = lam • (1 : Matrix d d ℝ) := by
  simp [coalitionGram]

/-- On the grand coalition `Finset.univ`, `coalitionGram` equals `Matrix.ridgeGram`. -/
theorem coalitionGram_univ {n d : Type*} [Fintype n] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) :
    coalitionGram X lam Finset.univ = Matrix.ridgeGram X lam := by
  rw [coalitionGram_def, Matrix.ridgeGram_def]
  congr 1
  ext a b
  simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- On `Finset.univ.erase i`, `coalitionGram` equals `Matrix.ridgeGramExcept`. -/
theorem coalitionGram_erase {n d : Type*} [Fintype n] [DecidableEq n] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (i : n) :
    coalitionGram X lam (Finset.univ.erase i) = Matrix.ridgeGramExcept X lam i := by
  rw [coalitionGram_def, Matrix.ridgeGramExcept_def]

/-- Adding an element `i ∉ S` adds the rank-one outer product `vecMulVec (X i) (X i)` to
`coalitionGram X lam S`. -/
theorem coalitionGram_insert {n d : Type*} [DecidableEq n] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) {S : Finset n} {i : n} (hi : i ∉ S) :
    coalitionGram X lam (insert i S) = coalitionGram X lam S + vecMulVec (X i) (X i) := by
  rw [coalitionGram_def, Finset.sum_insert hi, coalitionGram_def]
  abel

/-- For `lam > 0`, `coalitionGram X lam S` is positive definite for every coalition `S`. -/
theorem posDef_coalitionGram {n d : Type*} [Finite d] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) (S : Finset n) :
    (coalitionGram X lam S).PosDef := by
  let _ : Fintype d := Fintype.ofFinite d
  rw [coalitionGram_def, add_comm]
  refine (PosDef.one.smul hlam).add_posSemidef ?_
  exact Finset.sum_induction (fun k ↦ vecMulVec (X k) (X k)) PosSemidef
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero fun k _ ↦ by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (X k)

/-- The D-optimality utility `U_D(S) = log det(X_Sᵀ X_S + lam • I_d)`. -/
def dOptimalUtility {n d : Type*} [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (S : Finset n) : ℝ :=
  Real.log (coalitionGram X lam S).det

/-- Definitional unfolding of `dOptimalUtility`. -/
lemma dOptimalUtility_def {n d : Type*} [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (S : Finset n) :
    dOptimalUtility X lam S = Real.log (coalitionGram X lam S).det := by
  rfl

/-- The A-optimality utility `U_A(S) = -Tr((X_Sᵀ X_S + lam • I_d)⁻¹)`. -/
def aOptimalUtility {n d : Type*} [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (S : Finset n) : ℝ :=
  -(coalitionGram X lam S)⁻¹.trace

/-- Definitional unfolding of `aOptimalUtility`. -/
lemma aOptimalUtility_def {n d : Type*} [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (S : Finset n) :
    aOptimalUtility X lam S = -(coalitionGram X lam S)⁻¹.trace := by
  rfl

/-- Surplus-normalized D-optimality utility `(U_D(S) - U_D(∅)) / (U_D(univ) - U_D(∅))`. -/
def normalizedDOptimalUtility {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (S : Finset n) : ℝ :=
  (dOptimalUtility X lam S - dOptimalUtility X lam ∅) /
    (dOptimalUtility X lam Finset.univ - dOptimalUtility X lam ∅)

/-- Definitional unfolding of `normalizedDOptimalUtility`. -/
lemma normalizedDOptimalUtility_def {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (S : Finset n) :
    normalizedDOptimalUtility X lam S =
      (dOptimalUtility X lam S - dOptimalUtility X lam ∅) /
        (dOptimalUtility X lam Finset.univ - dOptimalUtility X lam ∅) := by
  rfl

/-- Surplus-normalized A-optimality utility `(U_A(S) - U_A(∅)) / (U_A(univ) - U_A(∅))`. -/
def normalizedAOptimalUtility {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (S : Finset n) : ℝ :=
  (aOptimalUtility X lam S - aOptimalUtility X lam ∅) /
    (aOptimalUtility X lam Finset.univ - aOptimalUtility X lam ∅)

/-- Definitional unfolding of `normalizedAOptimalUtility`. -/
lemma normalizedAOptimalUtility_def {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) (lam : ℝ) (S : Finset n) :
    normalizedAOptimalUtility X lam S =
      (aOptimalUtility X lam S - aOptimalUtility X lam ∅) /
        (aOptimalUtility X lam Finset.univ - aOptimalUtility X lam ∅) := by
  rfl

/-- **D-optimality rank-one marginal gain identity**: for `lam > 0` and `i ∉ S`,
`U_D(S ∪ {i}) - U_D(S) = Real.log (1 + x_iᵀ (coalitionGram X lam S)⁻¹ x_i)`. -/
theorem dOptimalUtility_insert_sub {n d : Type*} [Fintype d] [DecidableEq n] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) {S : Finset n} {i : n} (hi : i ∉ S) :
    dOptimalUtility X lam (insert i S) - dOptimalUtility X lam S =
      Real.log (1 + X i ⬝ᵥ ((coalitionGram X lam S)⁻¹ *ᵥ X i)) := by
  rw [dOptimalUtility_def, dOptimalUtility_def, coalitionGram_insert X lam hi]
  exact Matrix.log_det_add_vecMulVec_sub (posDef_coalitionGram X hlam S) (X i)

/-- Every nonzero row `X i ≠ 0` gives strictly positive D-optimality marginal gain (`lam > 0`). -/
theorem dOptimalUtility_insert_sub_pos {n d : Type*} [Fintype d] [DecidableEq n] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) {S : Finset n} {i : n} (hi : i ∉ S)
    (hXi : X i ≠ 0) :
    0 < dOptimalUtility X lam (insert i S) - dOptimalUtility X lam S := by
  rw [dOptimalUtility_def, dOptimalUtility_def, coalitionGram_insert X lam hi]
  exact Matrix.log_det_add_vecMulVec_sub_pos (posDef_coalitionGram X hlam S) hXi

/-- D-optimality utility is monotone under adding a new data point (`lam > 0`). -/
theorem dOptimalUtility_le_insert {n d : Type*} [Fintype d] [DecidableEq n] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) {S : Finset n} {i : n} (hi : i ∉ S) :
    dOptimalUtility X lam S ≤ dOptimalUtility X lam (insert i S) := by
  have hsub : 0 ≤ dOptimalUtility X lam (insert i S) - dOptimalUtility X lam S := by
    rw [dOptimalUtility_def, dOptimalUtility_def, coalitionGram_insert X lam hi]
    exact Matrix.log_det_add_vecMulVec_sub_nonneg (posDef_coalitionGram X hlam S) (X i)
  linarith

/-- Every coalition has D-optimality utility at least that of the empty coalition (`lam > 0`). -/
theorem dOptimalUtility_empty_le {n d : Type*} [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) (S : Finset n) :
    dOptimalUtility X lam ∅ ≤ dOptimalUtility X lam S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | @insert i S hi ih => exact ih.trans (dOptimalUtility_le_insert X hlam hi)

/-- For any nonzero matrix `X ≠ 0` and `lam > 0`, the grand coalition has strictly larger
D-optimality utility than the empty coalition. -/
theorem dOptimalUtility_univ_sub_empty_pos {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hX : X ≠ 0) (hlam : 0 < lam) :
    0 < dOptimalUtility X lam Finset.univ - dOptimalUtility X lam ∅ := by
  classical
  obtain ⟨i, hXi⟩ : ∃ i : n, X i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX (funext hall)
  have huniv : Finset.univ = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  have hle := dOptimalUtility_empty_le X hlam (Finset.univ.erase i)
  have hpos := dOptimalUtility_insert_sub_pos X hlam (Finset.notMem_erase i Finset.univ) hXi
  rw [huniv]
  linarith

/-- **A-optimality rank-one marginal gain identity**: for `lam > 0` and `i ∉ S`,
`U_A(S ∪ {i}) - U_A(S) =
  ‖(coalitionGram X lam S)⁻¹ x_i‖₂² / (1 + x_iᵀ (coalitionGram X lam S)⁻¹ x_i)`. -/
theorem aOptimalUtility_insert_sub {n d : Type*} [Fintype d] [DecidableEq n] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) {S : Finset n} {i : n} (hi : i ∉ S) :
    aOptimalUtility X lam (insert i S) - aOptimalUtility X lam S =
      (((coalitionGram X lam S)⁻¹ *ᵥ X i) ⬝ᵥ ((coalitionGram X lam S)⁻¹ *ᵥ X i)) /
        (1 + X i ⬝ᵥ ((coalitionGram X lam S)⁻¹ *ᵥ X i)) := by
  rw [aOptimalUtility_def, aOptimalUtility_def, coalitionGram_insert X lam hi]
  have htr := Matrix.trace_inv_add_vecMulVec_sub (posDef_coalitionGram X hlam S) (X i)
  linarith

/-- Every nonzero row `X i ≠ 0` gives strictly positive A-optimality marginal gain (`lam > 0`). -/
theorem aOptimalUtility_insert_sub_pos {n d : Type*} [Fintype d] [DecidableEq n] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) {S : Finset n} {i : n} (hi : i ∉ S)
    (hXi : X i ≠ 0) :
    0 < aOptimalUtility X lam (insert i S) - aOptimalUtility X lam S := by
  rw [aOptimalUtility_def, aOptimalUtility_def, coalitionGram_insert X lam hi]
  have htr := Matrix.trace_inv_add_vecMulVec_sub_neg (posDef_coalitionGram X hlam S) hXi
  linarith

/-- A-optimality utility is monotone under adding a new data point (`lam > 0`). -/
theorem aOptimalUtility_le_insert {n d : Type*} [Fintype d] [DecidableEq n] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) {S : Finset n} {i : n} (hi : i ∉ S) :
    aOptimalUtility X lam S ≤ aOptimalUtility X lam (insert i S) := by
  rw [aOptimalUtility_def, aOptimalUtility_def, coalitionGram_insert X lam hi]
  have htr := Matrix.trace_inv_add_vecMulVec_sub_nonpos (posDef_coalitionGram X hlam S) (X i)
  linarith

/-- Every coalition has A-optimality utility at least that of the empty coalition (`lam > 0`). -/
theorem aOptimalUtility_empty_le {n d : Type*} [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) (S : Finset n) :
    aOptimalUtility X lam ∅ ≤ aOptimalUtility X lam S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | @insert i S hi ih => exact ih.trans (aOptimalUtility_le_insert X hlam hi)

/-- For any nonzero matrix `X ≠ 0` and `lam > 0`, the grand coalition has strictly larger
A-optimality utility than the empty coalition. -/
theorem aOptimalUtility_univ_sub_empty_pos {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (X : Matrix n d ℝ) {lam : ℝ} (hX : X ≠ 0) (hlam : 0 < lam) :
    0 < aOptimalUtility X lam Finset.univ - aOptimalUtility X lam ∅ := by
  classical
  obtain ⟨i, hXi⟩ : ∃ i : n, X i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX (funext hall)
  have huniv : Finset.univ = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  have hle := aOptimalUtility_empty_le X hlam (Finset.univ.erase i)
  have hpos := aOptimalUtility_insert_sub_pos X hlam (Finset.notMem_erase i Finset.univ) hXi
  rw [huniv]
  linarith

end CoalitionUtilities

end Papers.arxiv_2511_02100
