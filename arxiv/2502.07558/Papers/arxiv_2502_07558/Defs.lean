module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Savostianov, Michael T. Schaub,
   Nicola Guglielmi, Francesco Tudisco, "Efficient Sparsification of Simplicial Complexes via
   Local Densities of States", arXiv:2502.07558 (v2), https://arxiv.org/abs/2502.07558. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Core Definitions: Weighted Simplicial Hodge Laplacians, GER, and Local Densities of States

Foundational definitions, operator identities, and concrete complex witnesses for the formalization
of `arXiv:2502.07558v2` (Savostianov, Schaub, Guglielmi, Tudisco, *Efficient Sparsification of
Simplicial Complexes via Local Densities of States*):

1. **Loewner order & spectral $\varepsilon$-closeness** (Section 2.1): canonical `MatrixOrder` `≤`
   (`Matrix.le_iff`), `IsSpectrallyClose`, reflexivity, symmetry, quadratic-form bounds, and kernel
   preservation.
2. **Simplicial boundary matrices & weighted Hodge Laplacians** (Sections 2.2–2.3):
   `AbstractSimplicialComplex.faceCount`, `boundaryMatrix`, `boundaryMatrix_mul_succ_eq_zero`,
   `downLaplacianMatrix`, `upLaplacianMatrix`, `hodgeLaplacianMatrix`, `SimplexWeight`,
   `AbstractSimplicialComplex.IsPositiveSimplicialWeight`, `weightDiagMatrix`,
   `weightedBoundaryMatrix`, `weightedUpLaplacian`, `weightedDownLaplacian`,
   `weightedHodgeLaplacian`, `finrank_ker_weightedHodgeLaplacian_eq_bettiNumber`, and
   `restrictSimplexWeight`.
3. **Generalized Effective Resistance via `Matrix.pinv`** (Section 3):
   `Matrix.pinv` projection identities, `weightedGER`, `rawGER`, and `gerSamplingProb`.
4. **Spectral density, Local Density of States (LDoS), and symmetrized LDoS** (Section 4):
   `spectralDensityMeasure`, `localDensityOfStates`, `integral_localDensityOfStates`,
   `symmetrizedLDoSPos`, `symmetrizedLDoSNeg`, and `integral_symmetrizedLDoS`.
5. **Oriented 5-vertex witness complex** (`fig2Complex`, Figure 2): explicit face counts, Betti
   numbers, and `B_2` boundary evaluations on `[1, 2, 3]` and `[1, 3, 4]`.

## Main declarations

- `Papers.«arxiv-2502.07558».IsSpectrallyClose`
- `Papers.«arxiv-2502.07558».card_realizationCell_eq_faceCount`,
  `Papers.«arxiv-2502.07558».boundaryMatrix`,
  `Papers.«arxiv-2502.07558».boundaryMatrix_mul_succ_eq_zero`,
  `Papers.«arxiv-2502.07558».weightedBoundaryMatrix`,
  `Papers.«arxiv-2502.07558».weightedUpLaplacian`,
  `Papers.«arxiv-2502.07558».weightedDownLaplacian`,
  `Papers.«arxiv-2502.07558».weightedHodgeLaplacian`,
  `Papers.«arxiv-2502.07558».finrank_ker_weightedHodgeLaplacian_eq_bettiNumber`
- `Papers.«arxiv-2502.07558».weightedGER`,
  `Papers.«arxiv-2502.07558».rawGER`, `Papers.«arxiv-2502.07558».gerSamplingProb`
- `Papers.«arxiv-2502.07558».spectralDensityMeasure`,
  `Papers.«arxiv-2502.07558».localDensityOfStates`,
  `Papers.«arxiv-2502.07558».integral_localDensityOfStates`,
  `Papers.«arxiv-2502.07558».symmetrizedLDoSPos`,
  `Papers.«arxiv-2502.07558».symmetrizedLDoSNeg`,
  `Papers.«arxiv-2502.07558».integral_symmetrizedLDoS`
- `Papers.«arxiv-2502.07558».fig2Complex`

## Source correspondence

- `ex_article.tex`: Section 2 (`\label{sec:SC}`, Definitions 2.1
  and 2.2, Eq. `\eqref{eq:hodge_decomposition}`), Section 3 (`\label{sec:sparse}`, GER and
  sampling measure), Section 4.1–4.2 (`\label{sec:KID}`, Definition 4.1, symmetrized LDoS).
- `figures/simplicialcomplex.tex`:
  Figure 2 (`\label{fig:orientation}`).

## Formalization notes

- In Section 3 (`ex_article.tex`, line 244), `r` is defined without `W_{k+1}` (`rawGER`), whereas
  Section 4 (Theorem 4.2 proof, line 351; Lemma 4.4, line 529; Theorem 4.5 proof, line 561)
  defines `r` with `W_{k+1}` (`weightedGER`). Both are defined here; see `README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open Finset Matrix MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2502_07558

/-! ### 1. Loewner Order and Spectral Closeness -/

/-- Canonical `Fintype` instance on `k`-cells of a finite simplicial complex `K`. -/
noncomputable scoped instance instFintypeRealizationCell
    {ι : Type*} {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    Fintype (K.RealizationCell k) :=
  Fintype.ofFinite (K.RealizationCell k)

attribute [local instance] instFintypeRealizationCell

section LoewnerOrder

variable {n : Type*}

/-- Spectral `ε`-closeness `A ≈_ε B` of two symmetric matrices: `(1 - ε) • B ≤ A ≤ (1 + ε) • B`
in the Loewner order (`MatrixOrder`). -/
def IsSpectrallyClose (ε : ℝ) (A B : Matrix n n ℝ) : Prop :=
  (1 - ε) • B ≤ A ∧ A ≤ (1 + ε) • B

/-- Definitional characterization of `IsSpectrallyClose`. -/
theorem isSpectrallyClose_def (ε : ℝ) (A B : Matrix n n ℝ) :
    IsSpectrallyClose ε A B ↔
      (1 - ε) • B ≤ A ∧ A ≤ (1 + ε) • B := by rfl

/-- Unfolding simp lemma for `IsSpectrallyClose`. -/
@[simp, grind =]
theorem isSpectrallyClose_iff (ε : ℝ) (A B : Matrix n n ℝ) :
    IsSpectrallyClose ε A B ↔
      (1 - ε) • B ≤ A ∧ A ≤ (1 + ε) • B := by rfl

/-- Every positive semidefinite matrix is spectrally `ε`-close to itself for `0 ≤ ε`. -/
theorem isSpectrallyClose_self {B : Matrix n n ℝ} (hB : B.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    IsSpectrallyClose ε B B := by
  rw [isSpectrallyClose_iff, Matrix.le_iff, Matrix.le_iff]
  have h1 : B - (1 - ε) • B = ε • B := by
    rw [sub_smul, one_smul]; abel
  have h2 : (1 + ε) • B - B = ε • B := by
    rw [add_smul, one_smul]; abel
  rw [h1, h2]
  exact ⟨hB.smul hε, hB.smul hε⟩

/-- Congruence preserves spectral `ε`-closeness. -/
theorem isSpectrallyClose_conj {m : Type*} [Finite m] [Fintype n] {ε : ℝ} {A B : Matrix n n ℝ}
    (h : IsSpectrallyClose ε A B) (X : Matrix m n ℝ) :
    IsSpectrallyClose ε (X * A * Xᵀ) (X * B * Xᵀ) := by
  rw [isSpectrallyClose_iff] at h ⊢
  rw [Matrix.le_iff, Matrix.le_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · have hsub : X * A * Xᵀ - (1 - ε) • (X * B * Xᵀ) =
        X * (A - (1 - ε) • B) * Xᵀ := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact h.1.mul_mul_conjTranspose_same X
  · have hsub : (1 + ε) • (X * B * Xᵀ) - X * A * Xᵀ =
        X * ((1 + ε) • B - A) * Xᵀ := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact h.2.mul_mul_conjTranspose_same X

/-- Quadratic-form two-sided bound from spectral `ε`-closeness. -/
theorem quadForm_bounds_of_isSpectrallyClose [Fintype n] {ε : ℝ} {A B : Matrix n n ℝ}
    (h : IsSpectrallyClose ε A B) (x : n → ℝ) :
    (1 - ε) * (x ⬝ᵥ B *ᵥ x) ≤ x ⬝ᵥ A *ᵥ x ∧
      x ⬝ᵥ A *ᵥ x ≤ (1 + ε) * (x ⬝ᵥ B *ᵥ x) := by
  have h1 := (Matrix.le_iff.mp h.1).dotProduct_mulVec_nonneg x
  have h2 := (Matrix.le_iff.mp h.2).dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- Approximate symmetry of spectral closeness: if `A ≈_ε B` with `0 ≤ ε < 1`, then
`B ≈_{ε / (1 - ε)} A`. -/
theorem isSpectrallyClose_symm {ε : ℝ} {A B : Matrix n n ℝ}
    (h : IsSpectrallyClose ε A B) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsSpectrallyClose (ε / (1 - ε)) B A := by
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · rw [zero_div, isSpectrallyClose_iff, Matrix.le_iff, Matrix.le_iff]
    rw [isSpectrallyClose_iff, Matrix.le_iff, Matrix.le_iff] at h
    simp only [sub_zero, add_zero, one_smul] at h ⊢
    exact ⟨h.2, h.1⟩
  · have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    have hlo : 1 - ε / (1 - ε) ≤ (1 + ε)⁻¹ := by
      have h1p : 0 < 1 + ε := by linarith
      rw [← one_div, le_div_iff₀ h1p]
      have hmul : (1 - ε / (1 - ε)) * (1 + ε) = (1 - ε - 2 * ε ^ 2) / (1 - ε) := by
        field_simp [h1ε.ne']; ring
      rw [hmul, div_le_one h1ε]
      nlinarith [sq_nonneg ε]
    have hhi : (1 - ε)⁻¹ = 1 + ε / (1 - ε) := by
      field_simp [h1ε.ne']; ring
    have hB : B.PosSemidef := by
      have h1 := Matrix.le_iff.mp h.1
      have h2 := Matrix.le_iff.mp h.2
      have hsum := h1.add h2
      have heq : (A - (1 - ε) • B) + ((1 + ε) • B - A) = (2 * ε) • B := by
        rw [sub_smul, add_smul, one_smul]; ext i j; simp; ring
      rw [heq] at hsum
      have h2ε : 0 < (2 * ε)⁻¹ := by positivity
      have hsm := hsum.smul h2ε.le
      rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at hsm
    rw [isSpectrallyClose_iff]
    refine ⟨?_, ?_⟩
    · have h0B : (0 : Matrix n n ℝ) ≤ (1 - ε) • B := by
        rw [Matrix.le_iff, sub_zero]
        exact hB.smul h1ε.le
      have hA_pos : A.PosSemidef := by
        have h0A := le_trans h0B h.1
        rwa [Matrix.le_iff, sub_zero] at h0A
      have hsub1 : B - (1 - ε / (1 - ε)) • A =
          ((1 + ε)⁻¹ • ((1 + ε) • B - A)) + ((1 + ε)⁻¹ - (1 - ε / (1 - ε))) • A := by
        have h1p : (1 + ε) ≠ 0 := by linarith
        ext i j; simp; field_simp [h1p, h1ε.ne']; ring
      rw [Matrix.le_iff, hsub1]
      exact ((Matrix.le_iff.mp h.2).smul (by positivity)).add (hA_pos.smul (sub_nonneg.mpr hlo))
    · rw [Matrix.le_iff, ← hhi]
      have hsub2 : (1 - ε)⁻¹ • A - B = (1 - ε)⁻¹ • (A - (1 - ε) • B) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ h1ε.ne', one_smul]
      rw [hsub2]
      exact (Matrix.le_iff.mp h.1).smul (by positivity)

private lemma mulVec_eq_zero_of_dotProduct_mulVec_eq_zero [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {x : n → ℝ} (hx : x ⬝ᵥ M *ᵥ x = 0) : M *ᵥ x = 0 := by
  have hsymm : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM.isHermitian
  set y : n → ℝ := M *ᵥ x
  set c : ℝ := y ⬝ᵥ M *ᵥ x
  set d : ℝ := y ⬝ᵥ M *ᵥ y
  have hd_nonneg : 0 ≤ d := hM.dotProduct_mulVec_nonneg y
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * c + t ^ 2 * d := by
    intro t
    have hnn := hM.dotProduct_mulVec_nonneg (x + t • y)
    have hxy : x ⬝ᵥ M *ᵥ y = c := by
      calc x ⬝ᵥ M *ᵥ y = x ⬝ᵥ Mᵀ *ᵥ y := by rw [hsymm]
        _ = (M *ᵥ x) ⬝ᵥ y := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = y ⬝ᵥ M *ᵥ x := dotProduct_comm _ _
    have hnn' : 0 ≤ (x + t • y) ⬝ᵥ (M *ᵥ x + t • (M *ᵥ y)) := by
      simpa only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul] using hnn
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hxy] at hnn'
    have hx' : x ⬝ᵥ (M *ᵥ x) = 0 := hx
    linarith
  have hc0 : c = 0 := by
    have ht := hquad (-c / (d + 1))
    have hd1 : (0 : ℝ) < d + 1 := by linarith
    have hmul : (2 * (-c / (d + 1)) * c + (-c / (d + 1)) ^ 2 * d) * (d + 1) ^ 2 =
        -(c ^ 2 * (d + 2)) := by
      field_simp [hd1.ne']; ring
    have hnonpos : -(c ^ 2 * (d + 2)) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hnonneg : 0 ≤ -(c ^ 2 * (d + 2)) := by
      rw [← hmul]
      exact mul_nonneg ht (sq_nonneg _)
    have hprod : c ^ 2 * (d + 2) = 0 := by linarith
    have hd2 : (d + 2 : ℝ) ≠ 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_right hd2)
  ext i
  rw [Pi.zero_apply]
  by_contra hi
  have hsum_pos : 0 < ∑ j : n, y j * y j :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (y j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hceq : c = ∑ j : n, y j * y j := rfl
  linarith

/-- Spectral `ε`-closeness with `ε < 1` between positive semidefinite matrices preserves kernels. -/
theorem mulVec_eq_zero_iff_of_isSpectrallyClose [Fintype n] {ε : ℝ} {A B : Matrix n n ℝ}
    (h : IsSpectrallyClose ε A B) (hB : B.PosSemidef) (hε : ε < 1) (x : n → ℝ) :
    A *ᵥ x = 0 ↔ B *ᵥ x = 0 := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  have hA : A.PosSemidef := by
    have h0B : (0 : Matrix n n ℝ) ≤ (1 - ε) • B := by
      rw [Matrix.le_iff, sub_zero]
      exact hB.smul h1ε.le
    have h0A := le_trans h0B h.1
    rwa [Matrix.le_iff, sub_zero] at h0A
  obtain ⟨hlo, hhi⟩ := quadForm_bounds_of_isSpectrallyClose h x
  have hnnB : 0 ≤ x ⬝ᵥ B *ᵥ x := hB.dotProduct_mulVec_nonneg x
  have hnnA : 0 ≤ x ⬝ᵥ A *ᵥ x := hA.dotProduct_mulVec_nonneg x
  constructor
  · intro h0
    have hqA : x ⬝ᵥ A *ᵥ x = 0 := by rw [h0, dotProduct_zero]
    rw [hqA] at hlo
    have hqB : x ⬝ᵥ B *ᵥ x = 0 := by nlinarith
    exact mulVec_eq_zero_of_dotProduct_mulVec_eq_zero hB hqB
  · intro h0
    have hqB : x ⬝ᵥ B *ᵥ x = 0 := by rw [h0, dotProduct_zero]
    rw [hqB, mul_zero] at hlo hhi
    have hqA : x ⬝ᵥ A *ᵥ x = 0 := by linarith
    exact mulVec_eq_zero_of_dotProduct_mulVec_eq_zero hA hqA

end LoewnerOrder

/-! ### 2. Boundary Matrices, Positive Weights, and Weighted Hodge Laplacians -/

section SimplicialHodgeMatrices

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- Cardinality of `K.RealizationCell k` equals `K.faceCount k`. -/
theorem card_realizationCell_eq_faceCount [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    Fintype.card (K.RealizationCell k) = K.faceCount k := by
  rw [← Nat.card_eq_fintype_card, K.natCard_realizationCell_eq_faceCount k]

/-- Matrix representation `B_{k+1} : ℝ^{V_k(K) × V_{k+1}(K)}` of the ordered simplicial boundary
map `∂_k : C_{k+1}(K; ℝ) → C_k(K; ℝ)`. -/
def boundaryMatrix [LinearOrder ι] (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell (k + 1)) ℝ :=
  Matrix.of fun τ σ ↦ TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k (.single σ 1) τ

/-- Definitional entry formula for `boundaryMatrix`. -/
theorem boundaryMatrix_def [LinearOrder ι] (k : ℕ) :
    boundaryMatrix K k =
      Matrix.of fun τ σ ↦
        TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k (.single σ 1) τ := by rfl

/-- Entry evaluation of `boundaryMatrix`. -/
@[simp, grind =]
theorem boundaryMatrix_apply [LinearOrder ι] (k : ℕ) (τ : K.RealizationCell k)
    (σ : K.RealizationCell (k + 1)) :
    boundaryMatrix K k τ σ =
      TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k (.single σ 1) τ := by rfl

/-- Simplicial weight assignment `w_k : V_k(K) → ℝ` across all dimensions `k : ℕ`. -/
abbrev SimplexWeight (K : AbstractSimplicialComplex ι) : Type _ :=
  ∀ k : ℕ, K.RealizationCell k → ℝ

/-- Diagonal square-root weight matrix `W_k` with `[W_k]_{σσ} = √(w_k(σ))`. -/
def weightDiagMatrix [DecidableEq ι] (w : SimplexWeight K) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  Matrix.diagonal fun σ ↦ Real.sqrt (w k σ)

/-- Definitional formula for `weightDiagMatrix`. -/
theorem weightDiagMatrix_def [DecidableEq ι] (w : SimplexWeight K) (k : ℕ) :
    weightDiagMatrix K w k = Matrix.diagonal fun σ ↦ Real.sqrt (w k σ) := by rfl

/-- `weightDiagMatrix K w k` is symmetric. -/
@[simp]
theorem transpose_weightDiagMatrix [DecidableEq ι] (w : SimplexWeight K) (k : ℕ) :
    (weightDiagMatrix K w k)ᵀ = weightDiagMatrix K w k :=
  Matrix.diagonal_transpose _

/-- Restricting a simplicial weight `w` on `K` along a subcomplex inclusion `L ≤ K`. -/
def restrictSimplexWeight (L : AbstractSimplicialComplex ι) (hLK : L ≤ K)
    (w : SimplexWeight K) : SimplexWeight L :=
  fun k σ ↦ w k ⟨⟨σ.1.1, hLK σ.1.2⟩, σ.2⟩

/-- Evaluation of `restrictSimplexWeight`. -/
@[simp, grind =]
theorem restrictSimplexWeight_apply (L : AbstractSimplicialComplex ι) (hLK : L ≤ K)
    (w : SimplexWeight K) (k : ℕ) (σ : L.RealizationCell k) :
    restrictSimplexWeight K L hLK w k σ = w k ⟨⟨σ.1.1, hLK σ.1.2⟩, σ.2⟩ := by rfl

/-- Restricting a positive simplicial weight preserves positivity. -/
theorem isPositiveSimplicialWeight_restrictSimplexWeight (L : AbstractSimplicialComplex ι)
    (hLK : L ≤ K) {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w) :
    L.IsPositiveSimplicialWeight (restrictSimplexWeight K L hLK w) := by
  rw [L.isPositiveSimplicialWeight_iff]
  intro k σ
  exact K.isPositiveSimplicialWeight_iff.mp hw k ⟨⟨σ.1.1, hLK σ.1.2⟩, σ.2⟩

section FiniteComplex

variable [Finite (TauCeti.SetLike.Face K)]

/-- Square of `weightDiagMatrix K w k` equals `Matrix.diagonal (w k)` when `w` is positive. -/
theorem weightDiagMatrix_sq [DecidableEq ι] {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    weightDiagMatrix K w k * weightDiagMatrix K w k = Matrix.diagonal (w k) := by
  rw [weightDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext σ
  exact Real.mul_self_sqrt (K.isPositiveSimplicialWeight_iff.mp hw k σ).le

/-- Inverse of `weightDiagMatrix K w k` is `Matrix.diagonal (fun σ ↦ (√(w k σ))⁻¹)` when `w` is
positive. -/
theorem weightDiagMatrix_inv [DecidableEq ι] {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    (weightDiagMatrix K w k)⁻¹ = Matrix.diagonal fun σ ↦ (Real.sqrt (w k σ))⁻¹ := by
  rw [Matrix.inv_eq_right_inv]
  rw [weightDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with σ
  have hpos : Real.sqrt (w k σ) ≠ 0 :=
    (Real.sqrt_pos.mpr (K.isPositiveSimplicialWeight_iff.mp hw k σ)).ne'
  exact mul_inv_cancel₀ hpos

variable [LinearOrder ι]

/-- Matrix-vector multiplication by `boundaryMatrix K k` agrees with
`OrderedSimplicialChain.boundary`. -/
theorem mulVec_boundaryMatrix_eq (k : ℕ) (x : K.RealizationCell (k + 1) → ℝ)
    (τ : K.RealizationCell k) :
    (boundaryMatrix K k *ᵥ x) τ =
      TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k
        (∑ σ : K.RealizationCell (k + 1), x σ • .single σ 1) τ := by
  simp only [Matrix.mulVec, dotProduct, boundaryMatrix_apply, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Fundamental lemma of homology in matrix form: `B_{k+1} * B_{k+2} = 0`. -/
@[simp]
theorem boundaryMatrix_mul_succ_eq_zero (k : ℕ) :
    boundaryMatrix K k * boundaryMatrix K (k + 1) = 0 := by
  ext τ ρ
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hcomp := LinearMap.congr_fun
    (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) ℝ k) (.single ρ 1)
  rw [LinearMap.comp_apply, LinearMap.zero_apply, TauCeti.OrderedSimplicialChain.boundary_single]
    at hcomp
  have hτ := DFunLike.congr_fun hcomp τ
  simp only [Finsupp.zero_apply, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hτ
  rw [← hτ]
  simp only [boundaryMatrix_apply, TauCeti.OrderedSimplicialChain.boundary_single,
    Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (ρ.face j)]
  · simp [mul_comm, Finset.mul_sum]
  · intro σ _ hne
    simp [hne]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

/-- Unweighted down-Laplacian matrix `L_k^↓ = B_kᵀ * B_k` (`0` for `k = 0`). -/
def downLaplacianMatrix : (k : ℕ) → Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ
  | 0 => 0
  | m + 1 => (boundaryMatrix K m)ᵀ * boundaryMatrix K m

/-- `downLaplacianMatrix` in degree `0` is `0`. -/
@[simp, grind =]
theorem downLaplacianMatrix_zero : downLaplacianMatrix K 0 = 0 := by rfl

/-- `downLaplacianMatrix` in positive degree `m + 1` is `B_{m+1}ᵀ * B_{m+1}`. -/
theorem downLaplacianMatrix_succ (m : ℕ) :
    downLaplacianMatrix K (m + 1) = (boundaryMatrix K m)ᵀ * boundaryMatrix K m := by rfl

/-- Unweighted up-Laplacian matrix `L_k^↑ = B_{k+1} * B_{k+1}ᵀ`. -/
def upLaplacianMatrix (k : ℕ) : Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  boundaryMatrix K k * (boundaryMatrix K k)ᵀ

/-- Definitional formula for `upLaplacianMatrix`. -/
theorem upLaplacianMatrix_def (k : ℕ) :
    upLaplacianMatrix K k = boundaryMatrix K k * (boundaryMatrix K k)ᵀ := by rfl

/-- Unweighted `k`-th Hodge Laplacian matrix `L_k = L_k^↓ + L_k^↑`. -/
def hodgeLaplacianMatrix (k : ℕ) : Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  downLaplacianMatrix K k + upLaplacianMatrix K k

/-- Definitional formula for `hodgeLaplacianMatrix`. -/
theorem hodgeLaplacianMatrix_def (k : ℕ) :
    hodgeLaplacianMatrix K k = downLaplacianMatrix K k + upLaplacianMatrix K k := by rfl

/-- Weighted boundary matrix `W_k⁻¹ * B_{k+1} * W_{k+1}`. -/
def weightedBoundaryMatrix (w : SimplexWeight K) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell (k + 1)) ℝ :=
  (weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k * weightDiagMatrix K w (k + 1)

/-- Definitional formula for `weightedBoundaryMatrix`. -/
theorem weightedBoundaryMatrix_def (w : SimplexWeight K) (k : ℕ) :
    weightedBoundaryMatrix K w k =
      (weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k * weightDiagMatrix K w (k + 1) := by rfl

/-- Weighted boundary composition vanishes:
`(W_k⁻¹ B_{k+1} W_{k+1})(W_{k+1}⁻¹ B_{k+2} W_{k+2}) = 0`. -/
theorem weightedBoundaryMatrix_mul_succ_eq_zero {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    weightedBoundaryMatrix K w k * weightedBoundaryMatrix K w (k + 1) = 0 := by
  have hcancel : weightDiagMatrix K w (k + 1) * (weightDiagMatrix K w (k + 1))⁻¹ = 1 := by
    rw [weightDiagMatrix_inv K hw (k + 1), weightDiagMatrix_def, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with σ
    exact mul_inv_cancel₀
      (Real.sqrt_pos.mpr (K.isPositiveSimplicialWeight_iff.mp hw (k + 1) σ)).ne'
  calc weightedBoundaryMatrix K w k * weightedBoundaryMatrix K w (k + 1)
      = (weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k *
          (weightDiagMatrix K w (k + 1) * (weightDiagMatrix K w (k + 1))⁻¹) *
          boundaryMatrix K (k + 1) * weightDiagMatrix K w (k + 2) := by
          simp only [weightedBoundaryMatrix_def, Matrix.mul_assoc]
    _ = (weightDiagMatrix K w k)⁻¹ * (boundaryMatrix K k * boundaryMatrix K (k + 1)) *
          weightDiagMatrix K w (k + 2) := by
          rw [hcancel, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [boundaryMatrix_mul_succ_eq_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- Weighted `k`-th up-Laplacian `L_k^↑ = (W_k⁻¹ B_{k+1} W_{k+1}) (W_k⁻¹ B_{k+1} W_{k+1})ᵀ`. -/
def weightedUpLaplacian (w : SimplexWeight K) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  weightedBoundaryMatrix K w k * (weightedBoundaryMatrix K w k)ᵀ

/-- Definitional formula for `weightedUpLaplacian`. -/
theorem weightedUpLaplacian_def (w : SimplexWeight K) (k : ℕ) :
    weightedUpLaplacian K w k =
      weightedBoundaryMatrix K w k * (weightedBoundaryMatrix K w k)ᵀ := by rfl

/-- `weightedUpLaplacian K w k` is symmetric and positive semidefinite. -/
theorem posSemidef_weightedUpLaplacian (w : SimplexWeight K) (k : ℕ) :
    (weightedUpLaplacian K w k).PosSemidef := by
  rw [weightedUpLaplacian_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    Matrix.posSemidef_conjTranspose_mul_self (weightedBoundaryMatrix K w k)ᵀ

/-- Explicit rank-one sum decomposition
`L_k^↑ = ∑_{σ ∈ V_{k+1}(K)} w_{k+1}(σ) (W_k⁻¹ b_σ)(W_k⁻¹ b_σ)ᵀ`. -/
theorem weightedUpLaplacian_eq_sum_col {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    weightedUpLaplacian K w k =
      ∑ σ : K.RealizationCell (k + 1),
        w (k + 1) σ • Matrix.vecMulVec
          (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ)
          (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ) := by
  rw [weightedUpLaplacian_def, weightedBoundaryMatrix_def, Matrix.transpose_mul,
    transpose_weightDiagMatrix, Matrix.mul_assoc, ← Matrix.mul_assoc (weightDiagMatrix K w (k + 1)),
    weightDiagMatrix_sq K hw (k + 1)]
  ext τ₁ τ₂
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- When `k`-simplices have unit weight (`w k = fun _ ↦ 1`), `weightedUpLaplacian K w k` reduces
to `B_{k+1} * W_{k+1}² * B_{k+1}ᵀ`. -/
theorem weightedUpLaplacian_unitLower_eq {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (hwk : ∀ τ, w k τ = 1) :
    weightedUpLaplacian K w k =
      boundaryMatrix K k * Matrix.diagonal (w (k + 1)) * (boundaryMatrix K k)ᵀ := by
  have hWk : weightDiagMatrix K w k = 1 := by
    rw [weightDiagMatrix_def]
    convert Matrix.diagonal_one with τ
    simp [hwk τ]
  rw [weightedUpLaplacian_def, weightedBoundaryMatrix_def, hWk, inv_one, Matrix.one_mul,
    Matrix.transpose_mul, transpose_weightDiagMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc (weightDiagMatrix K w (k + 1)), weightDiagMatrix_sq K hw (k + 1),
    Matrix.mul_assoc]

/-- Weighted `k`-th down-Laplacian `L_k^↓` (`0` for `k = 0`, and `(W_{m}⁻¹ B_{m+1} W_{m+1})ᵀ *
(W_{m}⁻¹ B_{m+1} W_{m+1})` for `k = m + 1`). -/
def weightedDownLaplacian (w : SimplexWeight K) :
    (k : ℕ) → Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ
  | 0 => 0
  | m + 1 => (weightedBoundaryMatrix K w m)ᵀ * weightedBoundaryMatrix K w m

/-- `weightedDownLaplacian` in degree `0` is `0`. -/
@[simp, grind =]
theorem weightedDownLaplacian_zero (w : SimplexWeight K) :
    weightedDownLaplacian K w 0 = 0 := by rfl

/-- Definitional formula for `weightedDownLaplacian` in positive degree `m + 1`. -/
theorem weightedDownLaplacian_succ (w : SimplexWeight K) (m : ℕ) :
    weightedDownLaplacian K w (m + 1) =
      (weightedBoundaryMatrix K w m)ᵀ * weightedBoundaryMatrix K w m := by rfl

/-- `weightedDownLaplacian K w k` is positive semidefinite for every `k`. -/
theorem posSemidef_weightedDownLaplacian (w : SimplexWeight K) :
    ∀ k : ℕ, (weightedDownLaplacian K w k).PosSemidef
  | 0 => PosSemidef.zero
  | m + 1 => Matrix.posSemidef_conjTranspose_mul_self (weightedBoundaryMatrix K w m)

/-- When `m`-simplices have unit weight (`w m = fun _ ↦ 1`), `weightedDownLaplacian K w (m + 1)`
reduces to `W_{m+1} * B_{m+1}ᵀ * B_{m+1} * W_{m+1}`. -/
theorem weightedDownLaplacian_succ_unitLower_eq (w : SimplexWeight K) (m : ℕ)
    (hwm : ∀ τ, w m τ = 1) :
    weightedDownLaplacian K w (m + 1) =
      weightDiagMatrix K w (m + 1) * (boundaryMatrix K m)ᵀ *
        boundaryMatrix K m * weightDiagMatrix K w (m + 1) := by
  have hWm : weightDiagMatrix K w m = 1 := by
    rw [weightDiagMatrix_def]
    convert Matrix.diagonal_one with τ
    simp [hwm τ]
  rw [weightedDownLaplacian_succ, weightedBoundaryMatrix_def, hWm, inv_one, Matrix.one_mul]
  simp only [Matrix.transpose_mul, transpose_weightDiagMatrix, Matrix.mul_assoc]

/-- Weighted `k`-th Hodge Laplacian `L_k = L_k^↓ + L_k^↑`. -/
def weightedHodgeLaplacian (w : SimplexWeight K) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  weightedDownLaplacian K w k + weightedUpLaplacian K w k

/-- Definitional formula for `weightedHodgeLaplacian`. -/
theorem weightedHodgeLaplacian_def (w : SimplexWeight K) (k : ℕ) :
    weightedHodgeLaplacian K w k =
      weightedDownLaplacian K w k + weightedUpLaplacian K w k := by rfl

/-- `weightedHodgeLaplacian K w k` is positive semidefinite. -/
theorem posSemidef_weightedHodgeLaplacian (w : SimplexWeight K) (k : ℕ) :
    (weightedHodgeLaplacian K w k).PosSemidef :=
  (posSemidef_weightedDownLaplacian K w k).add (posSemidef_weightedUpLaplacian K w k)

/-- Orthogonality of up- and down-Laplacians: `L_k^↓ * L_k^↑ = 0`. -/
theorem weightedDownLaplacian_mul_weightedUpLaplacian {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) :
    ∀ k : ℕ, weightedDownLaplacian K w k * weightedUpLaplacian K w k = 0
  | 0 => Matrix.zero_mul _
  | m + 1 => by
    rw [weightedDownLaplacian_succ, weightedUpLaplacian_def]
    calc (weightedBoundaryMatrix K w m)ᵀ * weightedBoundaryMatrix K w m *
          (weightedBoundaryMatrix K w (m + 1) * (weightedBoundaryMatrix K w (m + 1))ᵀ)
        = (weightedBoundaryMatrix K w m)ᵀ *
            (weightedBoundaryMatrix K w m * weightedBoundaryMatrix K w (m + 1)) *
            (weightedBoundaryMatrix K w (m + 1))ᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [weightedBoundaryMatrix_mul_succ_eq_zero K hw m, Matrix.mul_zero,
          Matrix.zero_mul]

/-- Bridge to `PaperLib.AlgebraicTopology.SimplicialComplex.Hodge`:
`weightedBoundaryMatrix K w k` corresponds under `EuclideanSpace` to `K.weightedBoundary` for the
reciprocal weight `w⁻¹`, so `finrank ℝ (ker (weightedHodgeLaplacian K w k).toEuclideanLin) =
K.bettiNumber ℝ k`. -/
theorem finrank_ker_weightedHodgeLaplacian_eq_bettiNumber {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    Module.finrank ℝ (LinearMap.ker (weightedHodgeLaplacian K w k).toEuclideanLin) =
      K.bettiNumber ℝ k := by
  let wInv : SimplexWeight K := fun n σ ↦ (w n σ)⁻¹
  have hwInv : K.IsPositiveSimplicialWeight wInv :=
    fun n σ ↦ inv_pos.mpr (K.isPositiveSimplicialWeight_iff.mp hw n σ)
  let e (n : ℕ) : EuclideanSpace ℝ (K.RealizationCell n) ≃ₗ[ℝ] K.HilbertChain n :=
    { toFun := fun x ↦ ⟨x.ofLp, Memℓp.all _⟩
      invFun := fun y ↦ WithLp.toLp 2 fun σ ↦ y σ
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by ext σ; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have he_adj (n : ℕ) (x : EuclideanSpace ℝ (K.RealizationCell n)) (y : K.HilbertChain n) :
      ⟪e n x, y⟫_ℝ = ⟪x, (e n).symm y⟫_ℝ := by
    rw [lp.inner_eq_tsum, tsum_fintype, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    rfl
  have hB (n : ℕ) (x : EuclideanSpace ℝ (K.RealizationCell (n + 1))) :
      e n ((weightedBoundaryMatrix K w n).toEuclideanLin x) =
        K.weightedBoundary hwInv n (e (n + 1) x) := by
    ext τ
    change ((weightedBoundaryMatrix K w n) *ᵥ x.ofLp) τ =
      (K.weightScaleEquiv hwInv n).symm
        (TauCeti.OrderedSimplicialChain.boundary ℝ n
          (K.weightScaleEquiv hwInv (n + 1) (e (n + 1) x))) τ
    rw [K.weightScaleEquiv_symm_apply]
    have hchain : K.weightScaleEquiv hwInv (n + 1) (e (n + 1) x) =
        ∑ σ : K.RealizationCell (n + 1),
          (Real.sqrt (w (n + 1) σ) * x.ofLp σ) • Finsupp.single σ (1 : ℝ) := by
      ext σ
      rw [K.weightScaleEquiv_apply, Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, wInv, Real.sqrt_inv, inv_inv]
      rfl
    have hdiag_x : (Matrix.diagonal fun σ ↦ Real.sqrt (w (n + 1) σ)) *ᵥ x.ofLp =
        fun σ ↦ Real.sqrt (w (n + 1) σ) * x.ofLp σ := by
      ext σ; exact Matrix.mulVec_diagonal _ _ _
    rw [hchain, ← mulVec_boundaryMatrix_eq, weightedBoundaryMatrix_def, weightDiagMatrix_inv K hw n,
      weightDiagMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal, hdiag_x]
    simp only [Matrix.mulVec, dotProduct, wInv, Real.sqrt_inv, Finset.mul_sum]
  have hBT (n : ℕ) (y : EuclideanSpace ℝ (K.RealizationCell n)) :
      e (n + 1) (((weightedBoundaryMatrix K w n)ᵀ).toEuclideanLin y) =
        ContinuousLinearMap.adjoint (K.weightedBoundary hwInv n) (e n y) := by
    refine ext_inner_right ℝ fun z ↦ ?_
    obtain ⟨x, rfl⟩ := (e (n + 1)).surjective z
    rw [ContinuousLinearMap.adjoint_inner_left, ← hB n x, he_adj, he_adj,
      (e (n + 1)).symm_apply_apply, (e n).symm_apply_apply,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hL (x : EuclideanSpace ℝ (K.RealizationCell k)) :
      e k ((weightedHodgeLaplacian K w k).toEuclideanLin x) =
        K.hodgeLaplacian hwInv k (e k x) := by
    rw [weightedHodgeLaplacian_def, map_add, LinearMap.add_apply, map_add]
    cases k with
    | zero =>
      simp only [weightedDownLaplacian, map_zero, LinearMap.zero_apply, zero_add,
        weightedUpLaplacian_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        hB 0, hBT 0, K.hodgeLaplacian_zero]
      rfl
    | succ m =>
      have hs := DFunLike.congr_fun (K.hodgeLaplacian_succ hwInv m) (e (m + 1) x)
      rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hs
      rw [weightedDownLaplacian_succ, weightedUpLaplacian_def, Matrix.toLpLin_mul_same,
        Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
        hBT m, hB m, hB (m + 1), hBT (m + 1), hs]
      exact add_comm _ _
  have hker : LinearMap.ker (weightedHodgeLaplacian K w k).toEuclideanLin ≃ₗ[ℝ]
      K.harmonicSubspace hwInv k :=
    { toFun := fun x ↦ ⟨e k x.1, (K.mem_harmonicSubspace_iff hwInv k).mpr
        (by rw [← hL, LinearMap.mem_ker.mp x.2, map_zero])⟩
      invFun := fun y ↦ ⟨(e k).symm y.1, LinearMap.mem_ker.mpr ((e k).injective (by
        rw [hL, (e k).apply_symm_apply, (K.mem_harmonicSubspace_iff hwInv k).mp y.2, map_zero]))⟩
      left_inv := fun x ↦ Subtype.ext ((e k).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((e k).apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (e k) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (e k) _ _) }
  rw [hker.finrank_eq, K.finrank_harmonicSubspace hwInv k]

end FiniteComplex

end SimplicialHodgeMatrices

/-! ### 3. Generalized Effective Resistance via `Matrix.pinv` -/

section MoorePenroseGER

/-- Gram identity `Mᵀ * (M * Mᵀ).pinv * M = M.pinv * M` for any real matrix `M : Matrix m n ℝ`.
-/
theorem transpose_mul_pinv_mul_self_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    Mᵀ * (M * Mᵀ).pinv * M = M.pinv * M := by
  let := Classical.decEq m
  set S : Matrix m m ℝ := M * Mᵀ
  set P : Matrix m m ℝ := S * S.pinv
  set G : Matrix n m ℝ := Mᵀ * S.pinv
  have hPS : (P - 1) * S = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, show P * S = S * S.pinv * S from rfl,
      Matrix.mul_pinv_mul_self, sub_self]
  have hPM : P * M = M := by
    set W : Matrix m n ℝ := P * M - M
    have hW_eq : W = (P - 1) * M := by rw [Matrix.sub_mul, Matrix.one_mul]
    have hWW : W * Wᵀ = 0 := by
      calc W * Wᵀ = ((P - 1) * M) * ((P - 1) * M)ᵀ := by rw [hW_eq]
        _ = ((P - 1) * S) * (P - 1)ᵀ := by
            rw [Matrix.transpose_mul]; simp only [S, Matrix.mul_assoc]
        _ = 0 := by rw [hPS, Matrix.zero_mul]
    have hW0 : W = 0 := by
      ext i j
      have hrow : ∑ k : n, W i k * W i k = 0 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using
          congrFun (congrFun hWW i) i
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_self_nonneg (W i k)).mp hrow j (Finset.mem_univ j))
    exact sub_eq_zero.mp hW0
  have hMG : M * G = P := by simp only [G, P, S, Matrix.mul_assoc]
  have hMP : M.IsMoorePenroseInverse G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hMG, hPM]
    · calc G * M * G = Mᵀ * S.pinv * (M * Mᵀ * S.pinv) := by
            simp only [G, S, Matrix.mul_assoc]
        _ = Mᵀ * (S.pinv * S * S.pinv) := by simp only [S, Matrix.mul_assoc]
        _ = G := by rw [Matrix.pinv_mul_self_mul_pinv]
    · rw [hMG]
      exact Matrix.isHermitian_mul_pinv S
    · change (G * M)ᴴ = G * M
      have hS_herm : S.IsHermitian := by
        change (M * Mᵀ)ᴴ = M * Mᵀ
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      calc (G * M)ᴴ = Mᴴ * (Mᵀ * S.pinv)ᴴ := by
            simp only [G, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Mᴴ * (S.pinvᴴ * (Mᵀ)ᴴ) := by rw [Matrix.conjTranspose_mul]
        _ = Mᵀ * S.pinv * M := by
            rw [← Matrix.pinv_conjTranspose, hS_herm.eq]
            simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
              Matrix.mul_assoc]
        _ = G * M := by simp only [G, Matrix.mul_assoc]
  rw [← hMP.eq_pinv]

/-- Diagonal entries of `M.pinv * M` are nonnegative. -/
theorem diag_pinv_mul_self_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (σ : n) :
    0 ≤ (M.pinv * M) σ σ := by
  set P := M.pinv * M
  have hP_sq : P * P = P := by
    calc P * P = M.pinv * (M * M.pinv * M) := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [Matrix.mul_pinv_mul_self]
  have hidemp : Pᴴ * P = P := by
    rw [(Matrix.isHermitian_pinv_mul M).eq, hP_sq]
  have hpsd : P.PosSemidef := by
    rw [← hidemp]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  exact hpsd.diag_nonneg

/-- Diagonal entries of `M.pinv * M` are at most `1`. -/
theorem diag_pinv_mul_self_le_one {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (σ : n) :
    (M.pinv * M) σ σ ≤ 1 := by
  let := Classical.decEq n
  set P := M.pinv * M
  have hP_herm : Pᴴ = P := (Matrix.isHermitian_pinv_mul M).eq
  have hP_sq : P * P = P := by
    calc P * P = M.pinv * (M * M.pinv * M) := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [Matrix.mul_pinv_mul_self]
  have heq : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP_sq]; abel
  have hIP : (1 - P).PosSemidef := by
    rw [← heq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have hdiag : 0 ≤ (1 - P) σ σ := hIP.diag_nonneg
  rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_nonneg] at hdiag
  exact hdiag

/-- Trace of `M.pinv * M` equals the rank of `M * Mᵀ` (as a real number). -/
theorem trace_pinv_mul_self_eq_rank_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    (M.pinv * M).trace = ((M * Mᵀ).rank : ℝ) := by
  let := Classical.decEq n
  set P := M.pinv * M
  set f := P.toEuclideanLin
  have hP_sq : P * P = P := by
    calc P * P = M.pinv * (M * M.pinv * M) := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [Matrix.mul_pinv_mul_self]
  have hidemp : IsIdempotentElem (f : Module.End ℝ (EuclideanSpace ℝ n)) := by
    change f ∘ₗ f = f
    rw [← Matrix.toLpLin_mul_same, hP_sq]
  have htr_f : LinearMap.trace ℝ (EuclideanSpace ℝ n) f =
      (Module.finrank ℝ (LinearMap.range f) : ℝ) :=
    LinearMap.trace_eq_finrank_range_of_isIdempotentElem hidemp
  have htr_P : P.trace = LinearMap.trace ℝ (EuclideanSpace ℝ n) f := by
    rw [← Matrix.trace_toLin'_eq P]
    exact (LinearMap.trace_conj' P.toLin' (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm).symm
  have hrank_eq : P.rank = M.rank :=
    le_antisymm (Matrix.rank_mul_le_right M.pinv M) (by
      simpa only [P, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self] using
        Matrix.rank_mul_le_right M P)
  rw [htr_P, htr_f, ← Matrix.rank_eq_finrank_range_toEuclideanLin P, hrank_eq,
    Matrix.rank_self_mul_transpose]

section ComplexGER

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Weighted Generalized Effective Resistance (leverage score) vector
`r(σ) = [W_{k+1} B_{k+1}ᵀ W_k⁻¹ (L_k^↑)⁺ W_k⁻¹ B_{k+1} W_{k+1}]_{σσ}` on `(k + 1)`-simplices. -/
def weightedGER (w : SimplexWeight K) (k : ℕ) : K.RealizationCell (k + 1) → ℝ :=
  fun σ ↦ ((weightedBoundaryMatrix K w k)ᵀ * (weightedUpLaplacian K w k).pinv *
    weightedBoundaryMatrix K w k) σ σ

/-- Definitional formula for `weightedGER`. -/
theorem weightedGER_def (w : SimplexWeight K) (k : ℕ) (σ : K.RealizationCell (k + 1)) :
    weightedGER K w k σ =
      ((weightedBoundaryMatrix K w k)ᵀ * (weightedUpLaplacian K w k).pinv *
        weightedBoundaryMatrix K w k) σ σ := by rfl

/-- Raw (unweighted-inner) Generalized Effective Resistance vector
`r_raw(σ) = [B_{k+1}ᵀ (L_k^↑)⁺ B_{k+1}]_{σσ}` from Section 3 (`ex_article.tex`, line 244). -/
def rawGER (w : SimplexWeight K) (k : ℕ) : K.RealizationCell (k + 1) → ℝ :=
  fun σ ↦ ((boundaryMatrix K k)ᵀ * (weightedUpLaplacian K w k).pinv *
    boundaryMatrix K k) σ σ

/-- Definitional formula for `rawGER`. -/
theorem rawGER_def (w : SimplexWeight K) (k : ℕ) (σ : K.RealizationCell (k + 1)) :
    rawGER K w k σ =
      ((boundaryMatrix K k)ᵀ * (weightedUpLaplacian K w k).pinv *
        boundaryMatrix K k) σ σ := by rfl

/-- Relation between `weightedGER` and `rawGER` when `w_k = 1`:
`weightedGER K w k σ = w_{k+1}(σ) * rawGER K w k σ`. -/
theorem weightedGER_eq_weight_mul_rawGER {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w)
    (k : ℕ) (hwk : ∀ τ, w k τ = 1) (σ : K.RealizationCell (k + 1)) :
    weightedGER K w k σ = w (k + 1) σ * rawGER K w k σ := by
  have hWk : weightDiagMatrix K w k = 1 := by
    rw [weightDiagMatrix_def]
    convert Matrix.diagonal_one with τ
    simp [hwk τ]
  rw [weightedGER_def, rawGER_def, weightedBoundaryMatrix_def, hWk, inv_one, Matrix.one_mul,
    Matrix.transpose_mul, transpose_weightDiagMatrix]
  set M := (boundaryMatrix K k)ᵀ * (weightedUpLaplacian K w k).pinv * boundaryMatrix K k
  have hmul : weightDiagMatrix K w (k + 1) * (boundaryMatrix K k)ᵀ *
      (weightedUpLaplacian K w k).pinv *
      (boundaryMatrix K k * weightDiagMatrix K w (k + 1)) =
      weightDiagMatrix K w (k + 1) * M * weightDiagMatrix K w (k + 1) := by
    simp only [M, Matrix.mul_assoc]
  rw [hmul]
  simp only [weightDiagMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hsq : Real.sqrt (w (k + 1) σ) * Real.sqrt (w (k + 1) σ) = w (k + 1) σ :=
    Real.mul_self_sqrt (K.isPositiveSimplicialWeight_iff.mp hw (k + 1) σ).le
  calc Real.sqrt (w (k + 1) σ) * M σ σ * Real.sqrt (w (k + 1) σ)
      = (Real.sqrt (w (k + 1) σ) * Real.sqrt (w (k + 1) σ)) * M σ σ := by ring
    _ = w (k + 1) σ * M σ σ := by rw [hsq]

/-- Sparsification sampling distribution `p(σ) = weightedGER K w k σ / ∑ τ, weightedGER K w k τ`. -/
def gerSamplingProb (w : SimplexWeight K) (k : ℕ) : K.RealizationCell (k + 1) → ℝ :=
  fun σ ↦ weightedGER K w k σ / ∑ τ : K.RealizationCell (k + 1), weightedGER K w k τ

/-- Definitional formula for `gerSamplingProb`. -/
theorem gerSamplingProb_def (w : SimplexWeight K) (k : ℕ) (σ : K.RealizationCell (k + 1)) :
    gerSamplingProb K w k σ =
      weightedGER K w k σ / ∑ τ : K.RealizationCell (k + 1), weightedGER K w k τ := by rfl

/-- When `w_k = 1`, `gerSamplingProb` equals the normalized `w_{k+1} * rawGER` distribution from
Algorithm 1. -/
theorem gerSamplingProb_eq_raw {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w)
    (k : ℕ) (hwk : ∀ τ, w k τ = 1) (σ : K.RealizationCell (k + 1)) :
    gerSamplingProb K w k σ =
      (w (k + 1) σ * rawGER K w k σ) /
        ∑ τ : K.RealizationCell (k + 1), w (k + 1) τ * rawGER K w k τ := by
  simp_rw [gerSamplingProb_def, weightedGER_eq_weight_mul_rawGER K hw k hwk]

/-- `weightedGER K w k σ` is nonnegative for every `(k + 1)`-simplex `σ`. -/
theorem weightedGER_nonneg (w : SimplexWeight K) (k : ℕ) (σ : K.RealizationCell (k + 1)) :
    0 ≤ weightedGER K w k σ := by
  rw [weightedGER_def, weightedUpLaplacian_def, transpose_mul_pinv_mul_self_mul]
  exact diag_pinv_mul_self_nonneg (weightedBoundaryMatrix K w k) σ

/-- `weightedGER K w k σ ≤ 1` for every `(k + 1)`-simplex `σ`. -/
theorem weightedGER_le_one (w : SimplexWeight K) (k : ℕ) (σ : K.RealizationCell (k + 1)) :
    weightedGER K w k σ ≤ 1 := by
  rw [weightedGER_def, weightedUpLaplacian_def, transpose_mul_pinv_mul_self_mul]
  exact diag_pinv_mul_self_le_one (weightedBoundaryMatrix K w k) σ

/-- Sum of `weightedGER K w k` over all `(k + 1)`-simplices equals the rank of
`weightedUpLaplacian K w k` (as a real number). -/
theorem sum_weightedGER_eq_rank (w : SimplexWeight K) (k : ℕ) :
    ∑ σ : K.RealizationCell (k + 1), weightedGER K w k σ =
      ((weightedUpLaplacian K w k).rank : ℝ) := by
  simp_rw [weightedGER_def, weightedUpLaplacian_def, transpose_mul_pinv_mul_self_mul]
  exact trace_pinv_mul_self_eq_rank_mul_transpose (weightedBoundaryMatrix K w k)

/-- When `weightedUpLaplacian K w k ≠ 0`, `gerSamplingProb K w k` is a genuine probability
distribution (`0 ≤ p σ` and `∑ σ, p σ = 1`). -/
theorem sum_gerSamplingProb_eq_one {w : SimplexWeight K} (k : ℕ)
    (hne : weightedUpLaplacian K w k ≠ 0) :
    ∑ σ : K.RealizationCell (k + 1), gerSamplingProb K w k σ = 1 := by
  have hpos : 0 < ∑ σ : K.RealizationCell (k + 1), weightedGER K w k σ := by
    rw [sum_weightedGER_eq_rank, Nat.cast_pos, pos_iff_ne_zero]
    intro hr
    apply hne
    apply Matrix.toEuclideanLin.injective
    rw [map_zero, ← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hr
  simp_rw [gerSamplingProb_def, ← Finset.sum_div]
  exact div_self hpos.ne'

end ComplexGER

end MoorePenroseGER

/-! ### 4. Spectral Density, Local Density of States, and Symmetrized LDoS -/

section LocalDensityOfStates

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral density (density of states) measure `μ(· | A) = (1 / |n|) ∑ᵢ δ_{λᵢ}` on `ℝ` for a
real matrix `A` (zero measure if `A` is not Hermitian or `n` is empty). -/
def spectralDensityMeasure (A : Matrix n n ℝ) : Measure ℝ :=
  if hA : A.IsHermitian then
    ((Fintype.card n : ℝ≥0∞)⁻¹) • ∑ i : n, Measure.dirac (hA.eigenvalues i)
  else 0

/-- Definitional formula for `spectralDensityMeasure`. -/
theorem spectralDensityMeasure_def (A : Matrix n n ℝ) :
    spectralDensityMeasure A =
      if hA : A.IsHermitian then
        ((Fintype.card n : ℝ≥0∞)⁻¹) • ∑ i : n, Measure.dirac (hA.eigenvalues i)
      else 0 := by rfl

/-- Local density of states (LDoS) measure `μ_j(· | A) = ∑ᵢ |⟨e_j, qᵢ⟩|² δ_{λᵢ}` on `ℝ` for a real
matrix `A` and index `j : n`. -/
def localDensityOfStates (A : Matrix n n ℝ) (j : n) : Measure ℝ :=
  if hA : A.IsHermitian then
    ∑ i : n, ENNReal.ofReal ((hA.eigenvectorUnitary : Matrix n n ℝ) j i ^ 2) •
      Measure.dirac (hA.eigenvalues i)
  else 0

/-- Definitional formula for `localDensityOfStates`. -/
theorem localDensityOfStates_def (A : Matrix n n ℝ) (j : n) :
    localDensityOfStates A j =
      if hA : A.IsHermitian then
        ∑ i : n, ENNReal.ofReal ((hA.eigenvectorUnitary : Matrix n n ℝ) j i ^ 2) •
          Measure.dirac (hA.eigenvalues i)
      else 0 := by rfl

omit [DecidableEq n] in
private lemma sum_smul_dirac_eq_measureSum (g : n → ℝ≥0∞) (lam : n → ℝ) :
    (∑ i : n, g i • Measure.dirac (lam i)) =
      Measure.sum (fun i : ↥(Finset.univ : Finset n) ↦ g i • Measure.dirac (lam i)) :=
  (Measure.sum_coe_finset (Finset.univ : Finset n)
    (fun i : n ↦ g i • Measure.dirac (lam i))).symm

/-- `localDensityOfStates A j` is a finite measure on `ℝ`. -/
instance instIsFiniteMeasureLocalDensityOfStates (A : Matrix n n ℝ) (j : n) :
    IsFiniteMeasure (localDensityOfStates A j) := by
  rw [localDensityOfStates_def]
  split_ifs with hA
  · rw [sum_smul_dirac_eq_measureSum]
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  · infer_instance

/-- Every function `f : ℝ → ℝ` is integrable against `localDensityOfStates A j`. -/
theorem integrable_localDensityOfStates (A : Matrix n n ℝ) (j : n) (f : ℝ → ℝ) :
    Integrable f (localDensityOfStates A j) := by
  rw [localDensityOfStates_def]
  split_ifs with hA
  · rw [sum_smul_dirac_eq_measureSum]
    exact MeasureTheory.integrable_sum_measure
      (fun i ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      Summable.of_finite
  · exact integrable_zero_measure

/-- Functional-calculus diagonal identity for LDoS: for every symmetric matrix `A`, index `j`, and
function `f : ℝ → ℝ`, `∫ λ, f λ ∂(localDensityOfStates A j) = (cfc f A) j j`. In particular,
`localDensityOfStates A j` is independent of the choice of orthonormal eigenbasis. -/
theorem integral_localDensityOfStates {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : n)
    (f : ℝ → ℝ) :
    ∫ x, f x ∂(localDensityOfStates A j) = (cfc f A) j j := by
  simp only [localDensityOfStates_def, hA, ↓reduceDIte, sum_smul_dirac_eq_measureSum]
  have hint : Integrable f (Measure.sum fun i : ↥(Finset.univ : Finset n) ↦
      ENNReal.ofReal ((hA.eigenvectorUnitary : Matrix n n ℝ) j i ^ 2) •
        Measure.dirac (hA.eigenvalues i)) :=
    MeasureTheory.integrable_sum_measure
      (fun i ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      Summable.of_finite
  rw [MeasureTheory.integral_sum_measure hint, tsum_fintype]
  simp_rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
    MeasureTheory.integral_dirac, smul_eq_mul]
  rw [Finset.sum_coe_sort (Finset.univ : Finset n) fun i ↦
    ((hA.eigenvectorUnitary : Matrix n n ℝ) j i ^ 2) * f (hA.eigenvalues i)]
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix n n ℝ := ↑hA.eigenvectorUnitary
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, RCLike.star_def,
    conj_trivial, Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, RCLike.ofReal_real_eq_id, id_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Total mass of `localDensityOfStates A j` equals `1` for every symmetric matrix `A`. -/
theorem integral_localDensityOfStates_one {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : n) :
    ∫ _x, (1 : ℝ) ∂(localDensityOfStates A j) = 1 := by
  rw [integral_localDensityOfStates hA j (fun _ ↦ 1),
    cfc_const (1 : ℝ) A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  simp

/-- Positive-frequency part of the symmetrized LDoS `μ̃_j(· | H)` on `(0, ∞)`. -/
def symmetrizedLDoSPos (H : Matrix n n ℝ) (j : n) : Measure ℝ :=
  (localDensityOfStates H j).restrict (Set.Ioi 0)

/-- Definitional formula for `symmetrizedLDoSPos`. -/
theorem symmetrizedLDoSPos_def (H : Matrix n n ℝ) (j : n) :
    symmetrizedLDoSPos H j = (localDensityOfStates H j).restrict (Set.Ioi 0) := by rfl

/-- Negative-frequency reflection part of the symmetrized LDoS `μ̃_j(· | H)`. -/
def symmetrizedLDoSNeg (H : Matrix n n ℝ) (j : n) : Measure ℝ :=
  Measure.map Neg.neg (symmetrizedLDoSPos H j)

/-- Definitional formula for `symmetrizedLDoSNeg`. -/
theorem symmetrizedLDoSNeg_def (H : Matrix n n ℝ) (j : n) :
    symmetrizedLDoSNeg H j = Measure.map Neg.neg (symmetrizedLDoSPos H j) := by rfl

/-- Integration against the symmetrized LDoS `μ̃_j(· | H) = μ_j|_{(0,∞)} - (-·)_*(μ_j|_{(0,∞)})`:
`∫ f dμ̃_j = ∫_{x > 0} (f(x) - f(-x)) dμ_j(x | H)`. -/
theorem integral_symmetrizedLDoS (H : Matrix n n ℝ) (j : n) (f : ℝ → ℝ) :
    (∫ x, f x ∂(symmetrizedLDoSPos H j)) - (∫ x, f x ∂(symmetrizedLDoSNeg H j)) =
      ∫ x in Set.Ioi (0 : ℝ), (f x - f (-x)) ∂(localDensityOfStates H j) := by
  have hint_pos : Integrable f (symmetrizedLDoSPos H j) :=
    (integrable_localDensityOfStates H j f).restrict
  have hint_neg : Integrable (fun x ↦ f (-x)) (symmetrizedLDoSPos H j) :=
    (integrable_localDensityOfStates H j (fun x ↦ f (-x))).restrict
  have hmap : ∫ x, f x ∂(symmetrizedLDoSNeg H j) =
      ∫ x, f (-x) ∂(symmetrizedLDoSPos H j) := by
    change ∫ x, f x ∂Measure.map (Homeomorph.neg ℝ).toMeasurableEquiv (symmetrizedLDoSPos H j) =
      ∫ x, f (-x) ∂(symmetrizedLDoSPos H j)
    rw [MeasureTheory.integral_map_equiv]
    rfl
  rw [hmap, ← MeasureTheory.integral_sub hint_pos hint_neg]
  rfl

end LocalDensityOfStates

/-! ### 5. Concrete Witness Complex (Figure 2, 5 Vertices, 7 Edges, 2 Triangles) -/

section Fig2Witness

/-- Finite face set of the 5-vertex simplicial complex in Figure 2 (`\label{fig:orientation}`). -/
def fig2Faces : Finset (Finset (Fin 5)) :=
  { {0}, {1}, {2}, {3}, {4},
    {0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 3}, {2, 4}, {3, 4},
    {0, 1, 2}, {0, 2, 3} }

/-- Concrete 5-vertex simplicial complex from Figure 2 (`\label{fig:orientation}`):
vertices `{1..5}` (0-based `Fin 5`), 7 edges, and 2 triangles `[1, 2, 3]` and `[1, 3, 4]`. -/
def fig2Complex : AbstractSimplicialComplex (Fin 5) where
  faces := fig2Faces
  isRelLowerSet_faces := by
    have h1 : ∀ σ ∈ fig2Faces, σ.Nonempty := by decide
    have h2 : ∀ σ ∈ fig2Faces, ∀ τ ∈ σ.powerset, τ.Nonempty → τ ∈ fig2Faces := by decide
    intro σ hσ
    exact ⟨h1 σ hσ, fun τ hτσ hne ↦ h2 σ hσ τ (Finset.mem_powerset.mpr hτσ) hne⟩
  singleton_mem := by
    have h : ∀ v : Fin 5, ({v} : Finset (Fin 5)) ∈ fig2Faces := by decide
    exact h

/-- Membership in `fig2Complex` is decidable via `fig2Faces`. -/
theorem mem_fig2Complex_iff (σ : Finset (Fin 5)) :
    σ ∈ fig2Complex ↔ σ ∈ fig2Faces := by rfl

private def fig2FaceCountDec (k : ℕ) : ℕ :=
  (fig2Faces.filter fun σ ↦ σ.card = k + 1).card

private lemma faceCount_fig2Complex_eq (k : ℕ) :
    fig2Complex.faceCount k = fig2FaceCountDec k := by
  rw [← card_realizationCell_eq_faceCount, fig2FaceCountDec, ← Fintype.card_coe]
  refine Fintype.card_congr (α := fig2Complex.RealizationCell k)
    (β := ↥(fig2Faces.filter fun σ ↦ σ.card = k + 1)) ?_
  exact
    { toFun := fun c ↦ ⟨c.1.1, Finset.mem_filter.mpr ⟨c.1.2, c.2⟩⟩
      invFun := fun s ↦
        ⟨⟨s.1, (Finset.mem_filter.mp s.2).1⟩, (Finset.mem_filter.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Face counts of `fig2Complex`: `m_0 = 5`, `m_1 = 7`, `m_2 = 2`, and `m_3 = 0`. -/
theorem faceCount_fig2Complex :
    fig2Complex.faceCount 0 = 5 ∧
    fig2Complex.faceCount 1 = 7 ∧
    fig2Complex.faceCount 2 = 2 ∧
    fig2Complex.faceCount 3 = 0 := by
  simp_rw [faceCount_fig2Complex_eq]
  decide

private lemma fig2_cell2_vertices (c : fig2Complex.RealizationCell 2)
    {v₀ v₁ v₂ : Fin 5} (hc : c.1.1 = ({v₀, v₁, v₂} : Finset (Fin 5)))
    (h01 : v₀ < v₁) (h12 : v₁ < v₂) :
    c.vertexEmbedding 0 = v₀ ∧ c.vertexEmbedding 1 = v₁ ∧ c.vertexEmbedding 2 = v₂ := by
  have hm := fun j ↦ hc ▸ c.vertexEmbedding_mem j
  have hs := c.strictMono_vertexEmbedding
  have hlt01 : (c.vertexEmbedding 0 : ℕ) < c.vertexEmbedding 1 := hs (by decide)
  have hlt12 : (c.vertexEmbedding 1 : ℕ) < c.vertexEmbedding 2 := hs (by decide)
  have hmem0 := hm 0
  have hmem1 := hm 1
  have hmem2 := hm 2
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem0 hmem1 hmem2 ⊢
  omega

private lemma fig2_cell1_ne_of_not_mem (a b : fig2Complex.RealizationCell 1) (v : Fin 5)
    (ha : v ∈ a.1.1) (hb : v ∉ b.1.1) : a ≠ b :=
  fun h ↦ hb (congrArg (fun c ↦ c.1.1) h ▸ ha)

private lemma fig2_face_eq (t : fig2Complex.RealizationCell 2) (j : Fin 3) {v : Fin 5}
    (hv : t.vertexEmbedding j = v) (e : fig2Complex.RealizationCell 1)
    (he : t.1.1.erase v = e.1.1) : t.face j = e := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val, hv, he]

/-- Boundary action on triangle `[1, 2, 3]` (0-based `{0, 1, 2}`) in Figure 2:
`B_2 [1, 2, 3] = +[1, 2] - [1, 3] + [2, 3]`. -/
theorem boundaryMatrix_fig2Complex_triangle1 :
    let t : fig2Complex.RealizationCell 2 :=
      ⟨⟨({0, 1, 2} : Finset (Fin 5)), (mem_fig2Complex_iff _).mpr (by decide)⟩, by decide⟩
    let e12 : fig2Complex.RealizationCell 1 :=
      ⟨⟨({0, 1} : Finset (Fin 5)), (mem_fig2Complex_iff _).mpr (by decide)⟩, by decide⟩
    let e13 : fig2Complex.RealizationCell 1 :=
      ⟨⟨({0, 2} : Finset (Fin 5)), (mem_fig2Complex_iff _).mpr (by decide)⟩, by decide⟩
    let e23 : fig2Complex.RealizationCell 1 :=
      ⟨⟨({1, 2} : Finset (Fin 5)), (mem_fig2Complex_iff _).mpr (by decide)⟩, by decide⟩
    let e34 : fig2Complex.RealizationCell 1 :=
      ⟨⟨({2, 3} : Finset (Fin 5)), (mem_fig2Complex_iff _).mpr (by decide)⟩, by decide⟩
    boundaryMatrix fig2Complex 1 e12 t = 1 ∧
    boundaryMatrix fig2Complex 1 e13 t = -1 ∧
    boundaryMatrix fig2Complex 1 e23 t = 1 ∧
    boundaryMatrix fig2Complex 1 e34 t = 0 := by
  intro t e12 e13 e23 e34
  obtain ⟨hv0, hv1, hv2⟩ := fig2_cell2_vertices t rfl (by decide) (by decide)
  have hf0 : t.face 0 = e23 := fig2_face_eq t 0 hv0 e23 (by decide)
  have hf1 : t.face 1 = e13 := fig2_face_eq t 1 hv1 e13 (by decide)
  have hf2 : t.face 2 = e12 := fig2_face_eq t 2 hv2 e12 (by decide)
  have hne12_23 : e23 ≠ e12 := fig2_cell1_ne_of_not_mem e23 e12 2 (by decide) (by decide)
  have hne12_13 : e13 ≠ e12 := fig2_cell1_ne_of_not_mem e13 e12 2 (by decide) (by decide)
  have hne13_23 : e23 ≠ e13 := fig2_cell1_ne_of_not_mem e23 e13 1 (by decide) (by decide)
  have hne34_23 : e23 ≠ e34 := fig2_cell1_ne_of_not_mem e23 e34 1 (by decide) (by decide)
  have hne34_13 : e13 ≠ e34 := fig2_cell1_ne_of_not_mem e13 e34 0 (by decide) (by decide)
  have hne34_12 : e12 ≠ e34 := fig2_cell1_ne_of_not_mem e12 e34 0 (by decide) (by decide)
  simp only [boundaryMatrix_apply, TauCeti.OrderedSimplicialChain.boundary_single,
    Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Fin.sum_univ_three, hf0, hf1, hf2]
  · simp [hne12_23, hne12_13]
  · simp [hne13_23, hne12_13.symm]
  · simp [hne12_23.symm, hne13_23.symm]
  · simp [hne34_23, hne34_13, hne34_12]

/-- Boundary action on triangle `[1, 3, 4]` (0-based `{0, 2, 3}`) in Figure 2:
`B_2 [1, 3, 4] = +[1, 3] - [1, 4] + [3, 4]`. -/
theorem boundaryMatrix_fig2Complex_triangle2 :
    let t : fig2Complex.RealizationCell 2 :=
      ⟨⟨({0, 2, 3} : Finset (Fin 5)), (mem_fig2Complex_iff _).mpr (by decide)⟩, by decide⟩
    let e13 : fig2Complex.RealizationCell 1 :=
      ⟨⟨({0, 2} : Finset (Fin 5)), (mem_fig2Complex_iff _).mpr (by decide)⟩, by decide⟩
    let e14 : fig2Complex.RealizationCell 1 :=
      ⟨⟨({0, 3} : Finset (Fin 5)), (mem_fig2Complex_iff _).mpr (by decide)⟩, by decide⟩
    let e34 : fig2Complex.RealizationCell 1 :=
      ⟨⟨({2, 3} : Finset (Fin 5)), (mem_fig2Complex_iff _).mpr (by decide)⟩, by decide⟩
    let e12 : fig2Complex.RealizationCell 1 :=
      ⟨⟨({0, 1} : Finset (Fin 5)), (mem_fig2Complex_iff _).mpr (by decide)⟩, by decide⟩
    boundaryMatrix fig2Complex 1 e13 t = 1 ∧
    boundaryMatrix fig2Complex 1 e14 t = -1 ∧
    boundaryMatrix fig2Complex 1 e34 t = 1 ∧
    boundaryMatrix fig2Complex 1 e12 t = 0 := by
  intro t e13 e14 e34 e12
  obtain ⟨hv0, hv1, hv2⟩ := fig2_cell2_vertices t rfl (by decide) (by decide)
  have hf0 : t.face 0 = e34 := fig2_face_eq t 0 hv0 e34 (by decide)
  have hf1 : t.face 1 = e14 := fig2_face_eq t 1 hv1 e14 (by decide)
  have hf2 : t.face 2 = e13 := fig2_face_eq t 2 hv2 e13 (by decide)
  have hne13_34 : e34 ≠ e13 := fig2_cell1_ne_of_not_mem e34 e13 3 (by decide) (by decide)
  have hne13_14 : e14 ≠ e13 := fig2_cell1_ne_of_not_mem e14 e13 3 (by decide) (by decide)
  have hne14_34 : e34 ≠ e14 := fig2_cell1_ne_of_not_mem e34 e14 2 (by decide) (by decide)
  have hne12_34 : e34 ≠ e12 := fig2_cell1_ne_of_not_mem e34 e12 3 (by decide) (by decide)
  have hne12_14 : e14 ≠ e12 := fig2_cell1_ne_of_not_mem e14 e12 3 (by decide) (by decide)
  have hne12_13 : e13 ≠ e12 := fig2_cell1_ne_of_not_mem e13 e12 2 (by decide) (by decide)
  simp only [boundaryMatrix_apply, TauCeti.OrderedSimplicialChain.boundary_single,
    Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Fin.sum_univ_three, hf0, hf1, hf2]
  · simp [hne13_34, hne13_14]
  · simp [hne14_34, hne13_14.symm]
  · simp [hne13_34.symm, hne14_34.symm]
  · simp [hne12_34, hne12_14, hne12_13]

end Fig2Witness

end Papers.arxiv_2502_07558
