module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dubbs, "Test Set Sizing for the
   Ridge Regression", arXiv:2504.19231 (v2), https://arxiv.org/abs/2504.19231. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Wishart.Agreement
public import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Inverse-Wishart Trace Moments and Preliminaries (Section 2, Part 1)

Formalizes Proposition 1 and Lemmas 2, 3, and 4 of Alexander Dubbs,
*Test Set Sizing for the Ridge Regression* (`arXiv:2504.19231v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.19231».HasGaussianRows`, `Papers.«arxiv-2504.19231».gaussianMatrixMeasure`:
  random `p × n` matrices with independent centered Gaussian rows of covariance `S`.
* `Papers.«arxiv-2504.19231».lemma2_trace_mul_le`,
  `Papers.«arxiv-2504.19231».trace_mul_le_of_posSemidef`: Lemma 2 (`tr(S T) ≤ tr(S) tr(T)`).
* `Papers.«arxiv-2504.19231».lemma3_trace_inv_one_add_smul_gram_le`,
  `Papers.«arxiv-2504.19231».lemma3_trace_inv_gram_add_smul_one_le`: Lemma 3
  (`tr((I + α Xᵀ X)⁻¹) ≤ n` and `tr((Xᵀ X + α I)⁻¹) ≤ n / α`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_19231

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability Unitary
open scoped Asymptotics ENNReal NNReal MatrixOrder RealInnerProductSpace Topology

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev SymMat (n : ℕ) := selfAdjoint.submodule ℝ (Mat n)

/-! ### 1. Gaussian row-matrix model and Gram law -/

/-- Converts a family of `p` Euclidean vectors in `ℝ^n` into a `p × n` matrix by placing vector
`r` in row `r`. -/
def rowsToMatrix {p n : ℕ} (X : Fin p → EuclideanSpace ℝ (Fin n)) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun r j ↦ (X r).ofLp j

/-- Definitional unfolding of `rowsToMatrix`. -/
theorem rowsToMatrix_def {p n : ℕ} (X : Fin p → EuclideanSpace ℝ (Fin n)) :
    rowsToMatrix X = Matrix.of fun r j ↦ (X r).ofLp j := rfl

/-- Entrywise evaluation of `rowsToMatrix`. -/
@[simp]
theorem rowsToMatrix_apply {p n : ℕ} (X : Fin p → EuclideanSpace ℝ (Fin n)) (r : Fin p)
    (j : Fin n) : rowsToMatrix X r j = (X r).ofLp j := rfl

/-- Extracting row `r` of a `p × n` matrix as a vector in `EuclideanSpace ℝ (Fin n)`. -/
def matrixRow {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℝ) (r : Fin p) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (M r)

/-- Definitional unfolding of `matrixRow`. -/
theorem matrixRow_def {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℝ) (r : Fin p) :
    matrixRow M r = WithLp.toLp 2 (M r) := rfl

@[simp]
theorem matrixRow_rowsToMatrix {p n : ℕ} (X : Fin p → EuclideanSpace ℝ (Fin n)) (r : Fin p) :
    matrixRow (rowsToMatrix X) r = X r := by
  ext j
  rfl

@[fun_prop]
theorem continuous_rowsToMatrix {p n : ℕ} :
    Continuous (rowsToMatrix (p := p) (n := n)) :=
  continuous_matrix fun r j ↦ (PiLp.continuous_apply 2 _ j).comp (continuous_apply r)

@[fun_prop]
theorem measurable_rowsToMatrix {p n : ℕ} :
    Measurable (rowsToMatrix (p := p) (n := n)) :=
  continuous_rowsToMatrix.measurable

@[fun_prop]
theorem continuous_matrixRow {p n : ℕ} (r : Fin p) :
    Continuous (fun M : Matrix (Fin p) (Fin n) ℝ ↦ matrixRow M r) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_apply r)

@[fun_prop]
theorem measurable_matrixRow {p n : ℕ} (r : Fin p) :
    Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ matrixRow M r) :=
  (continuous_matrixRow r).measurable

/-- The underlying matrix of `wishartGram` applied to the rows of `M` is `Mᵀ * M`. -/
theorem coe_wishartGram_matrixRow {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℝ) :
    (wishartGram (matrixRow M) : Matrix (Fin n) (Fin n) ℝ) = Mᵀ * M := by
  ext i j
  simp [coe_wishartGram, matrixRow, Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- A random `p × n` matrix `X` has independent centered Gaussian rows with covariance `S` under
`P` when each row `matrixRow (X ω) r` has law `multivariateGaussian 0 S` and the `p` rows are
mutually independent. -/
def HasGaussianRows {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    (X : Ω → Matrix (Fin p) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ r : Fin p, HasLaw (fun ω ↦ matrixRow (X ω) r) (multivariateGaussian 0 S) P) ∧
    iIndepFun (fun (r : Fin p) ω ↦ matrixRow (X ω) r) P

/-- Definitional unfolding of `HasGaussianRows`. -/
theorem hasGaussianRows_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    (X : Ω → Matrix (Fin p) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    HasGaussianRows P X S ↔
      (∀ r : Fin p, HasLaw (fun ω ↦ matrixRow (X ω) r) (multivariateGaussian 0 S) P) ∧
        iIndepFun (fun (r : Fin p) ω ↦ matrixRow (X ω) r) P :=
  Iff.rfl

/-- Canonical probability measure on `Matrix (Fin p) (Fin n) ℝ` for a `p × n` Gaussian matrix with
independent centered rows of covariance `S`. -/
def gaussianMatrixMeasure (p : ℕ) {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Measure (Matrix (Fin p) (Fin n) ℝ) :=
  (Measure.pi fun _ : Fin p ↦ multivariateGaussian 0 S).map rowsToMatrix

/-- Definitional unfolding of `gaussianMatrixMeasure`. -/
theorem gaussianMatrixMeasure_def (p : ℕ) {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    gaussianMatrixMeasure p S =
      (Measure.pi fun _ : Fin p ↦ multivariateGaussian 0 S).map rowsToMatrix :=
  rfl

instance isProbabilityMeasure_gaussianMatrixMeasure (p : ℕ) {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (gaussianMatrixMeasure p S) := by
  rw [gaussianMatrixMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_rowsToMatrix.aemeasurable).2 inferInstance

/-- The identity map on `Matrix (Fin p) (Fin n) ℝ` has Gaussian rows with covariance `S` under
`gaussianMatrixMeasure p S`. -/
theorem hasGaussianRows_id_gaussianMatrixMeasure (p : ℕ) {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) :
    HasGaussianRows (gaussianMatrixMeasure p S) id S := by
  have hrow : ∀ r : Fin p, HasLaw (fun M : Matrix (Fin p) (Fin n) ℝ ↦ matrixRow M r)
      (multivariateGaussian 0 S) (gaussianMatrixMeasure p S) := fun r ↦
    { aemeasurable := (measurable_matrixRow r).aemeasurable
      map_eq := by
        rw [gaussianMatrixMeasure_def,
          Measure.map_map (measurable_matrixRow r) measurable_rowsToMatrix]
        exact (measurePreserving_eval (fun _ : Fin p ↦ multivariateGaussian 0 S) r).map_eq }
  have hind : iIndepFun (fun (r : Fin p) (M : Matrix (Fin p) (Fin n) ℝ) ↦ matrixRow M r)
      (gaussianMatrixMeasure p S) := by
    rw [iIndepFun_iff_hasLaw_pi_pi hrow]
    refine ⟨(measurable_pi_iff.2 fun r ↦ measurable_matrixRow r).aemeasurable, ?_⟩
    rw [gaussianMatrixMeasure_def,
      Measure.map_map (measurable_pi_iff.2 fun r ↦ measurable_matrixRow r) measurable_rowsToMatrix]
    have hcomp : ((fun (M : Matrix (Fin p) (Fin n) ℝ) (r : Fin p) ↦ matrixRow M r) ∘
        rowsToMatrix) = id := by
      ext X r j
      rfl
    rw [hcomp, Measure.map_id]
  exact ⟨hrow, hind⟩

/-- Under `HasGaussianRows P X S`, the bundled Gram matrix `wishartGram (matrixRow (X ω))` has
law `wishartGramMeasure p S`. -/
theorem HasGaussianRows.hasLaw_wishartGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hX : HasGaussianRows P X S) :
    HasLaw (fun ω ↦ wishartGram (matrixRow (X ω))) (wishartGramMeasure p S) P :=
  hasLaw_wishartGram_gaussian hX.1 hX.2

/-- Under `HasGaussianRows P X S` with `S.PosDef` and `n ≤ p`, the bundled Gram matrix has law
`nonsingularWishartMeasure p S`. -/
theorem HasGaussianRows.hasLaw_nonsingularWishartMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hX : HasGaussianRows P X S) (hS : S.PosDef) (hp : n ≤ p) :
    HasLaw (fun ω ↦ wishartGram (matrixRow (X ω))) (nonsingularWishartMeasure (p : ℝ) S) P :=
  hasLaw_wishartGram_gaussian_nonsingularWishartMeasure hS hp hX.1 hX.2

/-- Under `HasGaussianRows P X S` with `S.PosDef` and `n ≤ p`, the symmetric inverse of the Gram
matrix has law `inverseWishartMeasure p S⁻¹`. -/
theorem HasGaussianRows.hasLaw_inverseWishartMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hX : HasGaussianRows P X S) (hS : S.PosDef) (hp : n ≤ p) :
    HasLaw (fun ω ↦ symmetricInv (wishartGram (matrixRow (X ω))))
      (inverseWishartMeasure (p : ℝ) S⁻¹) P := by
  have hW := hX.hasLaw_nonsingularWishartMeasure hS hp
  have hmap := (hasLaw_map measurable_symmetricInv.aemeasurable).comp hW
  rw [inverseWishartMeasure_def,
    Matrix.nonsing_inv_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]
  exact hmap

/-! ### 2. Lemma 2: Trace inequality for positive-definite and positive-semidefinite matrices -/

/-- For positive-semidefinite real matrices `S` and `T`, `(S * T).trace` equals the sum of the
eigenvalues of `S` weighted by the diagonal entries of `Uᴴ * T * U`, where `U` is the eigenvector
unitary of `S`. -/
private lemma trace_mul_eq_sum_eigenvalues_mul_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (S * T).trace =
      ∑ i : ι, hS.isHermitian.eigenvalues i *
        ((hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ * T *
          (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)) i i := by
  set U : Matrix ι ι ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  set D : Matrix ι ι ℝ := diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues)
  have hspec : S = U * D * Uᴴ := by
    have h0 := hS.isHermitian.spectral_theorem
    rw [conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h0
    exact h0
  have hST : (S * T).trace = (D * (Uᴴ * T) * U).trace := by
    rw [hspec, Matrix.mul_assoc (U * D) Uᴴ T, Matrix.mul_assoc U D (Uᴴ * T),
      Matrix.trace_mul_comm U (D * (Uᴴ * T))]
  rw [hST, Matrix.mul_assoc D (Uᴴ * T) U]
  simp only [D, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq]

/-- The trace of a product of two real positive-semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    0 ≤ (S * T).trace := by
  classical
  rw [trace_mul_eq_sum_eigenvalues_mul_diag hS]
  set U : Matrix ι ι ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hT' : (Uᴴ * T * U).PosSemidef := hT.conjTranspose_mul_mul_same U
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hS.eigenvalues_nonneg i) hT'.diag_nonneg

/-- For real positive-semidefinite matrices `S` and `T`, `(S * T).trace ≤ S.trace * T.trace`. -/
theorem trace_mul_le_of_posSemidef {ι : Type*} [Fintype ι]
    {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (S * T).trace ≤ S.trace * T.trace := by
  classical
  set U : Matrix ι ι ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  set T' : Matrix ι ι ℝ := Uᴴ * T * U
  have hT' : T'.PosSemidef := hT.conjTranspose_mul_mul_same U
  have hUU : U * Uᴴ = 1 :=
    Unitary.mul_star_self_of_mem hS.isHermitian.eigenvectorUnitary.2
  have hT'_tr : T'.trace = T.trace := by
    dsimp only [T']
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have hdiag_le (i : ι) : T' i i ≤ T.trace := by
    rw [← hT'_tr, Matrix.trace]
    exact Finset.single_le_sum (f := fun j : ι ↦ T' j j)
      (fun j _ ↦ hT'.diag_nonneg) (Finset.mem_univ i)
  rw [trace_mul_eq_sum_eigenvalues_mul_diag hS, hS.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  calc ∑ i : ι, hS.isHermitian.eigenvalues i * T' i i
      ≤ ∑ i : ι, hS.isHermitian.eigenvalues i * T.trace :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hdiag_le i) (hS.eigenvalues_nonneg i)
    _ = (∑ i : ι, hS.isHermitian.eigenvalues i) * T.trace := (Finset.sum_mul _ _ _).symm

/-- **Lemma 2** (`sn-article.tex` lines 157–159): If `S` and `T` are positive-definite matrices,
`tr(S T) ≤ tr(S) tr(T)`. -/
theorem lemma2_trace_mul_le {ι : Type*} [Fintype ι]
    {S T : Matrix ι ι ℝ} (hS : S.PosDef) (hT : T.PosDef) :
    (S * T).trace ≤ S.trace * T.trace :=
  trace_mul_le_of_posSemidef hS.posSemidef hT.posSemidef

/-- If `D` is positive semidefinite with all eigenvalues bounded above by `lam`, then
`D.trace ≤ card(ι) * lam`. -/
theorem trace_le_card_mul_of_eigenvalues_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.PosSemidef) {lam : ℝ}
    (hlam : ∀ i : ι, hD.isHermitian.eigenvalues i ≤ lam) :
    D.trace ≤ (Fintype.card ι : ℝ) * lam := by
  rw [hD.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  calc ∑ i : ι, hD.isHermitian.eigenvalues i
      ≤ ∑ _i : ι, lam := Finset.sum_le_sum fun i _ ↦ hlam i
    _ = (Fintype.card ι : ℝ) * lam := by simp

/-! ### 3. Lemma 3: Eigenvalue trace bounds for ridge resolvents -/

/-- A negative real number `-α` (`0 < α`) is not in the spectrum of a positive-semidefinite
matrix `W`. -/
theorem neg_notMem_spectrum_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) {α : ℝ} (hα : 0 < α) :
    -α ∉ spectrum ℝ W := by
  rw [hW.isHermitian.spectrum_eq_image_range]
  rintro ⟨_, ⟨j, rfl⟩, h⟩
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  linarith [hW.eigenvalues_nonneg j]

/-- Zero is not in the spectrum of a positive-definite matrix `W`. -/
theorem zero_notMem_spectrum_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    (0 : ℝ) ∉ spectrum ℝ W := by
  rw [hW.isHermitian.spectrum_eq_image_range]
  rintro ⟨_, ⟨j, rfl⟩, h⟩
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  linarith [hW.eigenvalues_pos j]

/-- For a positive-semidefinite matrix `W` and `0 < α`, the trace of `(W + α • 1)⁻¹` equals the
sum of `(λ_j + α)⁻¹` over the eigenvalues `λ_j` of `W`. -/
theorem trace_inv_add_smul_one_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (W + α • (1 : Matrix ι ι ℝ))⁻¹.trace =
      ∑ j : ι, (hW.isHermitian.eigenvalues j + α)⁻¹ := by
  have hrw : W + α • (1 : Matrix ι ι ℝ) = W - (-α) • (1 : Matrix ι ι ℝ) := by
    rw [neg_smul, sub_neg_eq_add]
  rw [hrw, hW.isHermitian.trace_inv_sub_smul_one (neg_notMem_spectrum_of_posSemidef hW hα)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sub_neg_eq_add]

/-- For a positive-semidefinite matrix `W` and `0 < α`, `(W + α • 1)⁻¹.trace ≤ card(ι) / α`. -/
theorem trace_inv_add_smul_one_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (W + α • (1 : Matrix ι ι ℝ))⁻¹.trace ≤ (Fintype.card ι : ℝ) / α := by
  rw [trace_inv_add_smul_one_of_posSemidef hW hα, div_eq_mul_inv]
  calc ∑ j : ι, (hW.isHermitian.eigenvalues j + α)⁻¹
      ≤ ∑ _j : ι, α⁻¹ := Finset.sum_le_sum fun j _ ↦
        inv_anti₀ hα (by linarith [hW.eigenvalues_nonneg j])
    _ = (Fintype.card ι : ℝ) * α⁻¹ := by simp

/-- For a positive-semidefinite matrix `W` and `0 < α`, `((1 : Matrix ι ι ℝ) + α • W)⁻¹.trace ≤
card(ι)`. -/
theorem trace_inv_one_add_smul_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) {α : ℝ} (hα : 0 < α) :
    ((1 : Matrix ι ι ℝ) + α • W)⁻¹.trace ≤ Fintype.card ι := by
  have hαW : (α • W).PosSemidef := hW.smul hα.le
  have hrw : (1 : Matrix ι ι ℝ) + α • W = α • W + (1 : ℝ) • (1 : Matrix ι ι ℝ) := by
    rw [one_smul, add_comm]
  rw [hrw]
  simpa using trace_inv_add_smul_one_le_of_posSemidef hαW zero_lt_one

/-- For a positive-definite matrix `W` and `0 < α`, `(W + α • 1)⁻¹.trace ≤ W⁻¹.trace`. -/
theorem trace_inv_add_smul_one_le_trace_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    (W + α • (1 : Matrix ι ι ℝ))⁻¹.trace ≤ W⁻¹.trace := by
  rw [trace_inv_add_smul_one_of_posSemidef hW.posSemidef hα]
  have h0 : W⁻¹ = (W - (0 : ℝ) • (1 : Matrix ι ι ℝ))⁻¹ := by simp
  rw [h0, hW.isHermitian.trace_inv_sub_smul_one (zero_notMem_spectrum_of_posDef hW)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq, sub_zero]
  exact inv_anti₀ (hW.eigenvalues_pos j) (by linarith)

/-- **Lemma 3, first inequality** (`sn-article.tex` line 161): For any `a × n` design matrix `X`
and `0 < α`, `tr((I + α Xᵀ X)⁻¹) ≤ n`. -/
theorem lemma3_trace_inv_one_add_smul_gram_le {a n : ℕ} (X : Matrix (Fin a) (Fin n) ℝ)
    {α : ℝ} (hα : 0 < α) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + α • (Xᵀ * X))⁻¹.trace ≤ n := by
  have hgram : (Xᵀ * X).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  simpa using trace_inv_one_add_smul_le_of_posSemidef hgram hα

/-- **Lemma 3, second inequality** (`sn-article.tex` line 162): For any `a × n` design matrix `X`
and `0 < α`, `tr((Xᵀ X + α I)⁻¹) ≤ n / α`. -/
theorem lemma3_trace_inv_gram_add_smul_one_le {a n : ℕ} (X : Matrix (Fin a) (Fin n) ℝ)
    {α : ℝ} (hα : 0 < α) :
    (Xᵀ * X + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.trace ≤ (n : ℝ) / α := by
  have hgram : (Xᵀ * X).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  simpa using trace_inv_add_smul_one_le_of_posSemidef hgram hα

/-! ### 4. Proposition 1 (Equation 2) and Lemma 4: Inverse-Wishart trace moments -/

/-- If `C * Cᵀ = S⁻¹` for `C : GL(Fin n, ℝ)`, then `Cᵀ * S * C = 1`. -/
private lemma transpose_mul_mul_eq_one_of_mul_transpose_eq_inv {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {C : Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hC : (C : Matrix (Fin n) (Fin n) ℝ) * (C : Matrix (Fin n) (Fin n) ℝ)ᵀ = S⁻¹) :
    (C : Matrix (Fin n) (Fin n) ℝ)ᵀ * S * (C : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  set M : Matrix (Fin n) (Fin n) ℝ := (C : Matrix (Fin n) (Fin n) ℝ)
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.2 (Matrix.GeneralLinearGroup.det_ne_zero C)
  have hMt : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSeq : S = (M * Mᵀ)⁻¹ := by
    rw [hC, Matrix.nonsing_inv_nonsing_inv S hSdet]
  rw [hSeq, Matrix.mul_inv_rev, ← Matrix.mul_assoc Mᵀ (Mᵀ)⁻¹ M⁻¹,
    Matrix.mul_nonsing_inv Mᵀ hMt, Matrix.one_mul, Matrix.nonsing_inv_mul M hMdet]

/-- Under `C * Cᵀ = S⁻¹`, congruence `B = C * B₀ * Cᵀ` preserves `(S * B).trace = B₀.trace`. -/
private lemma trace_mul_symmetricCongruence_eq {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {C : Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hC : (C : Matrix (Fin n) (Fin n) ℝ) * (C : Matrix (Fin n) (Fin n) ℝ)ᵀ = S⁻¹)
    (B₀ : SymMat n) :
    (S * (Matrix.GeneralLinearGroup.symmetricCongruence C B₀ : Mat n)).trace =
      (B₀ : Mat n).trace := by
  have h1 := transpose_mul_mul_eq_one_of_mul_transpose_eq_inv hS hC
  rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
    ← Matrix.mul_assoc S, Matrix.trace_mul_cycle S, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- Under `C * Cᵀ = S⁻¹`, congruence `B = C * B₀ * Cᵀ` preserves
`((S * B) ^ 2).trace = ((B₀ : Mat n) ^ 2).trace`. -/
private lemma trace_sq_mul_symmetricCongruence_eq {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {C : Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hC : (C : Matrix (Fin n) (Fin n) ℝ) * (C : Matrix (Fin n) (Fin n) ℝ)ᵀ = S⁻¹)
    (B₀ : SymMat n) :
    ((S * (Matrix.GeneralLinearGroup.symmetricCongruence C B₀ : Mat n)) ^ 2).trace =
      ((B₀ : Mat n) ^ 2).trace := by
  set M : Mat n := (C : Mat n)
  have h1 : Mᵀ * S * M = 1 := transpose_mul_mul_eq_one_of_mul_transpose_eq_inv hS hC
  rw [sq, sq, Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply]
  have hmid : (S * (M * (B₀ : Mat n) * Mᵀ)) * (S * (M * (B₀ : Mat n) * Mᵀ)) =
      S * M * ((B₀ : Mat n) * (Mᵀ * S * M) * (B₀ : Mat n) * Mᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [hmid, h1, Matrix.mul_one, Matrix.trace_mul_comm (S * M),
    Matrix.mul_assoc ((B₀ : Mat n) * (B₀ : Mat n)) Mᵀ (S * M),
    ← Matrix.mul_assoc Mᵀ S M, h1, Matrix.mul_one]

/-- **Proposition 1, Equation (2)** (`sn-article.tex` line 148): For a `p × n` matrix `X` of
centered Gaussians with independent rows of positive-definite covariance `S` and `n + 1 < p`,
`E[tr(S (Xᵀ X)⁻¹)] = n / (p - n - 1)`. -/
theorem prop1_eq2_expect_trace_cov_mul_inv_gram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hX : HasGaussianRows P X S) (hS : S.PosDef) (hp : n + 1 < p) :
    ∫ ω, (S * ((X ω)ᵀ * X ω)⁻¹).trace ∂P = (n : ℝ) / ((p : ℝ) - n - 1) := by
  have hnp : n ≤ p := by omega
  have hpR : (n : ℝ) + 1 < p := by exact_mod_cast hp
  have hlaw := hX.hasLaw_inverseWishartMeasure hS hnp
  let trS : SymMat n →L[ℝ] ℝ :=
    ((Matrix.traceLinearMap (Fin n) ℝ ℝ).comp
      (LinearMap.mulLeft ℝ S ∘ₗ (SymMat n).subtype)).toContinuousLinearMap
  have hfun : (fun ω ↦ (S * ((X ω)ᵀ * X ω)⁻¹).trace) =
      trS ∘ fun ω ↦ symmetricInv (wishartGram (matrixRow (X ω))) := by
    ext ω
    simp only [Function.comp_apply, trS, LinearMap.coe_toContinuousLinearMap',
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.mulLeft_apply,
      Matrix.traceLinearMap_apply, coe_symmetricInv, coe_wishartGram_matrixRow]
  rw [hfun, hlaw.integral_comp trS.continuous.aestronglyMeasurable,
    trS.integral_comp_comm (integrable_id_inverseWishartMeasure hS.inv hpR),
    integral_id_inverseWishartMeasure hS.inv hpR]
  simp only [trS, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    Submodule.subtype_apply, Submodule.coe_smul, LinearMap.mulLeft_apply,
    Matrix.traceLinearMap_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  rw [Matrix.mul_nonsing_inv S hdet, Matrix.trace_one, Fintype.card_fin, inv_mul_eq_div]

/-- Inductive Gamma ratio bound `Γ(a - k) / Γ(a) ≤ ((a - k) ^ k)⁻¹` for `(k : ℝ) < a`. -/
private lemma Gamma_sub_div_Gamma_le (a : ℝ) :
    ∀ k : ℕ, (k : ℝ) < a → Real.Gamma (a - k) / Real.Gamma a ≤ ((a - k) ^ k)⁻¹
  | 0, hk => by
      have ha : 0 < a := by simpa using hk
      simp [(Real.Gamma_pos_of_pos ha).ne']
  | k + 1, hk => by
      have hk' : (k : ℝ) < a := by push_cast at hk; linarith
      have hpos : 0 < a - ((k + 1 : ℕ) : ℝ) := by linarith
      have hshift : a - (k : ℝ) = (a - ((k + 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
      have hG : Real.Gamma (a - (k : ℝ)) =
          (a - ((k + 1 : ℕ) : ℝ)) * Real.Gamma (a - ((k + 1 : ℕ) : ℝ)) := by
        rw [hshift, Real.Gamma_add_one hpos.ne']
      have hdiv : Real.Gamma (a - ((k + 1 : ℕ) : ℝ)) / Real.Gamma a =
          (a - ((k + 1 : ℕ) : ℝ))⁻¹ * (Real.Gamma (a - (k : ℝ)) / Real.Gamma a) := by
        rw [hG]
        field_simp [hpos.ne']
      rw [hdiv, pow_succ', mul_inv]
      refine mul_le_mul_of_nonneg_left ((Gamma_sub_div_Gamma_le a k hk').trans ?_)
        (inv_nonneg.2 hpos.le)
      exact inv_anti₀ (pow_pos hpos k) (pow_le_pow_left₀ hpos.le (by push_cast; linarith) k)

/-- For nonnegative terms `x i ≥ 0` and `1 ≤ k`, `(∑ i, x i) ^ k ≤ card(ι) ^ k * ∑ i, x i ^ k`. -/
private lemma sum_pow_le_card_pow_mul_sum_pow {ι : Type*} [Fintype ι]
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i : ι, x i) ^ k ≤ (Fintype.card ι : ℝ) ^ k * ∑ i : ι, x i ^ k := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp [Nat.ne_of_gt hk]
  · obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have hsum_le : ∑ i : ι, x i ≤ (Fintype.card ι : ℝ) * x m := by
      calc ∑ i : ι, x i
          ≤ ∑ _i : ι, x m := Finset.sum_le_sum fun i hi ↦ hm i hi
        _ = (Fintype.card ι : ℝ) * x m := by simp
    have hpow_le : (∑ i : ι, x i) ^ k ≤ (Fintype.card ι : ℝ) ^ k * x m ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hx i) hsum_le k
    refine hpow_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.single_le_sum (f := fun i : ι ↦ x i ^ k)
      (fun i _ ↦ pow_nonneg (hx i) k) (Finset.mem_univ m)

/-- For `(n : ℝ) + 2 * k - 1 < p`, the `k`-th power of a diagonal entry of the standard
inverse-Wishart matrix is integrable and its expectation is at most
`((p - n + 1 - 2 * k) ^ k)⁻¹`. -/
private lemma integrable_and_integral_diag_pow_inverseWishartMeasure_one {n : ℕ} {p : ℝ} {k : ℕ}
    (hp : (n : ℝ) + 2 * (k : ℝ) - 1 < p) (i : Fin n) :
    Integrable (fun B₀ : SymMat n ↦ ((B₀ : Mat n) i i) ^ k) (inverseWishartMeasure p 1) ∧
      (∫ B₀ : SymMat n, ((B₀ : Mat n) i i) ^ k ∂inverseWishartMeasure p 1) ≤
        ((p - (n : ℝ) + 1 - 2 * (k : ℝ)) ^ k)⁻¹ := by
  have hn : (n : ℝ) - 1 < p := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmap := map_coe_apply_inverseWishartMeasure_one hn i
  set a : ℝ := (p - (n : ℝ) + 1) / 2
  have hka : (k : ℝ) < a := by simp only [a]; linarith
  have ha : 0 < a := lt_of_le_of_lt (Nat.cast_nonneg k) hka
  have hint_ig : Integrable (fun x : ℝ ↦ x ^ k) (inverseGammaMeasure a (1 / 2)) :=
    (integrable_pow_inverseGammaMeasure_iff ha (by norm_num) k).2 hka
  have hmeas_pow : Measurable fun x : ℝ ↦ x ^ k := measurable_id.pow_const k
  have hint : Integrable (fun B₀ : SymMat n ↦ ((B₀ : Mat n) i i) ^ k)
      (inverseWishartMeasure p 1) := by
    rw [← hmap] at hint_ig
    exact (integrable_map_measure hmeas_pow.aestronglyMeasurable
      (selfAdjoint.measurable_coe_apply i i).aemeasurable).1 hint_ig
  refine ⟨hint, ?_⟩
  have heq : (∫ B₀ : SymMat n, ((B₀ : Mat n) i i) ^ k ∂inverseWishartMeasure p 1) =
      ∫ x : ℝ, x ^ k ∂inverseGammaMeasure a (1 / 2) := by
    rw [← hmap, integral_map (selfAdjoint.measurable_coe_apply i i).aemeasurable
      hmeas_pow.aestronglyMeasurable]
  rw [heq, integral_pow_inverseGammaMeasure (by norm_num) k hka, mul_div_assoc]
  have hsub : 2 * (a - (k : ℝ)) = p - (n : ℝ) + 1 - 2 * (k : ℝ) := by simp only [a]; ring
  calc (1 / 2 : ℝ) ^ k * (Real.Gamma (a - (k : ℝ)) / Real.Gamma a)
      ≤ (1 / 2 : ℝ) ^ k * ((a - (k : ℝ)) ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_left (Gamma_sub_div_Gamma_le a k hka) (by positivity)
    _ = ((p - (n : ℝ) + 1 - 2 * (k : ℝ)) ^ k)⁻¹ := by
        rw [← hsub, mul_pow, mul_inv, one_div, inv_pow]

/-- For `(n : ℝ) + 2 * k - 1 < p` and `hS : S.PosDef`, `(B : Mat n).trace ^ k` is integrable under
`inverseWishartMeasure p S⁻¹` and its expectation is bounded by
`(S⁻¹.trace) ^ k * n ^ k * (n + 1) / (p - n + 1 - 2 * k) ^ k`. -/
theorem integrable_and_integral_trace_pow_inverseWishartMeasure {n : ℕ} {p : ℝ} {k : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hp : (n : ℝ) + 2 * (k : ℝ) - 1 < p) :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        ((B : Matrix (Fin n) (Fin n) ℝ).trace) ^ k) (inverseWishartMeasure p S⁻¹) ∧
      (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
          ((B : Matrix (Fin n) (Fin n) ℝ).trace) ^ k ∂inverseWishartMeasure p S⁻¹) ≤
        (S⁻¹.trace) ^ k * (n : ℝ) ^ k * ((n : ℝ) + 1) /
          (p - (n : ℝ) + 1 - 2 * (k : ℝ)) ^ k := by
  have hn : (n : ℝ) - 1 < p := by linarith [Nat.cast_nonneg (α := ℝ) k]
  let _ := isProbabilityMeasure_inverseWishartMeasure hS.inv hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, div_one, one_mul]
    refine ⟨integrable_const (1 : ℝ), ?_⟩
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)
  · obtain ⟨C, hC⟩ := hS.inv.exists_generalLinearGroup_mul_transpose_eq
    have hmap : inverseWishartMeasure p S⁻¹ =
        (inverseWishartMeasure p (1 : Mat n)).map
          (Matrix.GeneralLinearGroup.symmetricCongruence C) := by
      rw [map_symmetricCongruence_inverseWishartMeasure, Matrix.mul_one, hC]
    have hmeas_tr : Measurable fun B : SymMat n ↦ ((B : Mat n).trace) ^ k :=
      (Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i).pow_const k
    have hmeasC : Measurable (Matrix.GeneralLinearGroup.symmetricCongruence C) :=
      (Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable
    have hSinv_nn : 0 ≤ S⁻¹.trace := by
      simpa only [Matrix.one_mul] using trace_mul_nonneg_of_posSemidef
        Matrix.PosSemidef.one hS.inv.posSemidef
    have hdom_int : Integrable
        (fun B₀ : SymMat n ↦
          (S⁻¹.trace) ^ k * ((n : ℝ) ^ k * ∑ i : Fin n, ((B₀ : Mat n) i i) ^ k))
        (inverseWishartMeasure p 1) :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_and_integral_diag_pow_inverseWishartMeasure_one hp i).1).const_mul
          ((n : ℝ) ^ k) |>.const_mul ((S⁻¹.trace) ^ k)
    have hae : ∀ᵐ B₀ : SymMat n ∂inverseWishartMeasure p 1,
        0 ≤ ((Matrix.GeneralLinearGroup.symmetricCongruence C B₀ : Mat n).trace) ^ k ∧
          ((Matrix.GeneralLinearGroup.symmetricCongruence C B₀ : Mat n).trace) ^ k ≤
            (S⁻¹.trace) ^ k * ((n : ℝ) ^ k * ∑ i : Fin n, ((B₀ : Mat n) i i) ^ k) := by
      filter_upwards [ae_posDef_inverseWishartMeasure p (1 : Mat n)] with B₀ hB₀
      set M : Mat n := (C : Mat n)
      have hCB₀_psd : (Matrix.GeneralLinearGroup.symmetricCongruence C B₀ : Mat n).PosSemidef := by
        rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
          ← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hB₀.posSemidef.mul_mul_conjTranspose_same M
      have hCB₀_tr_nn : 0 ≤ (Matrix.GeneralLinearGroup.symmetricCongruence C B₀ : Mat n).trace := by
        simpa only [Matrix.one_mul] using
          trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one hCB₀_psd
      have hM_psd : (Mᵀ * M).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
      have hMM_tr : (Mᵀ * M).trace = S⁻¹.trace := by
        rw [Matrix.trace_mul_comm Mᵀ M, hC]
      have htr_le : (Matrix.GeneralLinearGroup.symmetricCongruence C B₀ : Mat n).trace ≤
          S⁻¹.trace * (B₀ : Mat n).trace := by
        rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
          Matrix.trace_mul_comm (M * (B₀ : Mat n)) Mᵀ, ← Matrix.mul_assoc Mᵀ M, ← hMM_tr]
        exact trace_mul_le_of_posSemidef hM_psd hB₀.posSemidef
      have hpow1 : ((Matrix.GeneralLinearGroup.symmetricCongruence C B₀ : Mat n).trace) ^ k ≤
          (S⁻¹.trace) ^ k * ((B₀ : Mat n).trace) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hCB₀_tr_nn htr_le k
      have hpow2 : ((B₀ : Mat n).trace) ^ k ≤
          (n : ℝ) ^ k * ∑ i : Fin n, ((B₀ : Mat n) i i) ^ k := by
        have hsum := sum_pow_le_card_pow_mul_sum_pow (ι := Fin n)
          (x := fun i : Fin n ↦ (B₀ : Mat n) i i) (fun i ↦ hB₀.posSemidef.diag_nonneg) hk
        simpa only [Matrix.trace, Matrix.diag, Fintype.card_fin] using hsum
      exact ⟨pow_nonneg hCB₀_tr_nn k,
        hpow1.trans (mul_le_mul_of_nonneg_left hpow2 (pow_nonneg hSinv_nn k))⟩
    have hint_comp : Integrable
        (fun B₀ : SymMat n ↦
          ((Matrix.GeneralLinearGroup.symmetricCongruence C B₀ : Mat n).trace) ^ k)
        (inverseWishartMeasure p 1) := by
      refine hdom_int.mono' (hmeas_tr.comp hmeasC).aestronglyMeasurable ?_
      filter_upwards [hae] with B₀ hB₀
      rw [Real.norm_eq_abs, abs_of_nonneg hB₀.1]
      exact hB₀.2
    have hint : Integrable (fun B : SymMat n ↦ ((B : Mat n).trace) ^ k)
        (inverseWishartMeasure p S⁻¹) := by
      rw [hmap]
      exact (integrable_map_measure hmeas_tr.aestronglyMeasurable hmeasC.aemeasurable).2 hint_comp
    refine ⟨hint, ?_⟩
    have hsub_pos : 0 < p - (n : ℝ) + 1 - 2 * (k : ℝ) := by linarith
    rw [hmap, integral_map hmeasC.aemeasurable hmeas_tr.aestronglyMeasurable]
    calc (∫ B₀ : SymMat n, ((Matrix.GeneralLinearGroup.symmetricCongruence C B₀ : Mat n).trace) ^ k
            ∂inverseWishartMeasure p 1)
        ≤ ∫ B₀ : SymMat n, (S⁻¹.trace) ^ k * ((n : ℝ) ^ k * ∑ i : Fin n, ((B₀ : Mat n) i i) ^ k)
            ∂inverseWishartMeasure p 1 :=
          integral_mono_ae hint_comp hdom_int (hae.mono fun _ h ↦ h.2)
      _ = (S⁻¹.trace) ^ k * ((n : ℝ) ^ k *
            ∑ i : Fin n, ∫ B₀ : SymMat n, ((B₀ : Mat n) i i) ^ k ∂inverseWishartMeasure p 1) := by
          rw [integral_const_mul, integral_const_mul,
            integral_finsetSum Finset.univ fun i _ ↦
              (integrable_and_integral_diag_pow_inverseWishartMeasure_one hp i).1]
      _ ≤ (S⁻¹.trace) ^ k * ((n : ℝ) ^ k *
            ∑ _i : Fin n, ((p - (n : ℝ) + 1 - 2 * (k : ℝ)) ^ k)⁻¹) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦
              (integrable_and_integral_diag_pow_inverseWishartMeasure_one hp i).2)
            (by positivity)) (pow_nonneg hSinv_nn k)
      _ = (S⁻¹.trace) ^ k * (n : ℝ) ^ k * (n : ℝ) / (p - (n : ℝ) + 1 - 2 * (k : ℝ)) ^ k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            div_eq_mul_inv]
          ring
      _ ≤ (S⁻¹.trace) ^ k * (n : ℝ) ^ k * ((n : ℝ) + 1) /
            (p - (n : ℝ) + 1 - 2 * (k : ℝ)) ^ k := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Under `HasGaussianRows P X S` with `hS : S.PosDef` and `n + 2 * k ≤ p`, the `k`-th power of
`((X ω)ᵀ * X ω)⁻¹.trace` is integrable and its expectation is at most
`(S⁻¹.trace) ^ k * n ^ k * (n + 1) / (p - n + 1 - 2 * k) ^ k`. -/
theorem integrable_and_expect_trace_inv_gram_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n k : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hX : HasGaussianRows P X S) (hS : S.PosDef)
    (hp : n + 2 * k ≤ p) :
    Integrable (fun ω ↦ (((X ω)ᵀ * X ω)⁻¹.trace) ^ k) P ∧
      (∫ ω, (((X ω)ᵀ * X ω)⁻¹.trace) ^ k ∂P) ≤
        (S⁻¹.trace) ^ k * (n : ℝ) ^ k * ((n : ℝ) + 1) / ((p : ℝ) - n + 1 - 2 * k) ^ k := by
  have hnp : n ≤ p := by omega
  have hpR : (n : ℝ) + 2 * (k : ℝ) - 1 < p := by
    have : (n : ℝ) + 2 * (k : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hlaw := hX.hasLaw_inverseWishartMeasure hS hnp
  have hmeas : Measurable fun B : SymMat n ↦ ((B : Mat n).trace) ^ k :=
    (Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i).pow_const k
  have ⟨hintB, hleB⟩ := integrable_and_integral_trace_pow_inverseWishartMeasure hS hpR
  have hfun : (fun ω ↦ (((X ω)ᵀ * X ω)⁻¹.trace) ^ k) =
      (fun B : SymMat n ↦ ((B : Mat n).trace) ^ k) ∘
        fun ω ↦ symmetricInv (wishartGram (matrixRow (X ω))) := by
    ext ω
    simp only [Function.comp_apply, coe_symmetricInv, coe_wishartGram_matrixRow]
  rw [hfun]
  refine ⟨?_, ?_⟩
  · rw [← hlaw.map_eq] at hintB
    exact (integrable_map_measure hmeas.aestronglyMeasurable hlaw.aemeasurable).1 hintB
  · rw [hlaw.integral_comp hmeas.aestronglyMeasurable]
    exact hleB

/-- Almost-sure nonnegativity of `(((X ω)ᵀ * X ω)⁻¹.trace) ^ k` under `HasGaussianRows P X S`
with `S.PosDef` and `n ≤ p`. -/
private lemma ae_trace_inv_gram_pow_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} (k : ℕ) {X : Ω → Matrix (Fin p) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hX : HasGaussianRows P X S) (hS : S.PosDef) (hp : n ≤ p) :
    ∀ᵐ ω ∂P, 0 ≤ (((X ω)ᵀ * X ω)⁻¹.trace) ^ k := by
  have hlaw := hX.hasLaw_inverseWishartMeasure hS hp
  have hmeas_tr : Measurable fun B : SymMat n ↦ ((B : Mat n).trace) ^ k :=
    (Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i).pow_const k
  have haeB : ∀ᵐ B : SymMat n ∂inverseWishartMeasure (p : ℝ) S⁻¹, 0 ≤ ((B : Mat n).trace) ^ k := by
    filter_upwards [ae_posDef_inverseWishartMeasure (p : ℝ) S⁻¹] with B hB
    have htr_nn : 0 ≤ (B : Mat n).trace := by
      simpa only [Matrix.one_mul] using
        trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one hB.posSemidef
    exact pow_nonneg htr_nn k
  have hset : MeasurableSet {B : SymMat n | 0 ≤ ((B : Mat n).trace) ^ k} :=
    measurableSet_Ici.preimage hmeas_tr
  rw [← hlaw.map_eq, ae_map_iff hlaw.aemeasurable hset] at haeB
  filter_upwards [haeB] with ω hω
  simpa only [Set.mem_preimage, Set.mem_Ici, coe_symmetricInv, coe_wishartGram_matrixRow] using hω

/-- For a sequence of `p × n` Gaussian design matrices `X p` with row covariance `S` (`S.PosDef`),
`E[tr((Xᵀ X)⁻¹)^k] = O(p ^ (-k))` as `p → ∞`. -/
theorem isBigO_expect_trace_inv_gram_pow {n : ℕ} (k : ℕ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ}
    (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (fun p : ℕ ↦ ∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k ∂P p) =O[atTop]
      (fun p : ℕ ↦ ((p : ℝ) ^ k)⁻¹) := by
  have hSinv_nn : 0 ≤ S⁻¹.trace := by
    simpa only [Matrix.one_mul] using trace_mul_nonneg_of_posSemidef
      Matrix.PosSemidef.one hS.inv.posSemidef
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 : ℝ) ^ k * ((S⁻¹.trace) ^ k * (n : ℝ) ^ k * ((n : ℝ) + 1)), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (n + 2 * k) + 1)] with p hp
  have hp_ge : n + 2 * k ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have hhalf : (p : ℝ) / 2 ≤ (p : ℝ) - n + 1 - 2 * k := by
    have : (2 * (n + 2 * k) : ℝ) ≤ p := by exact_mod_cast (show 2 * (n + 2 * k) ≤ p by omega)
    linarith
  have hnonneg : 0 ≤ ∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k ∂P p :=
    integral_nonneg_of_ae (ae_trace_inv_gram_pow_nonneg k (hX p) hS (by omega))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  have hle := (integrable_and_expect_trace_inv_gram_pow_le (hX p) hS hp_ge).2
  refine hle.trans ?_
  have hpow : ((p : ℝ) / 2) ^ k ≤ ((p : ℝ) - n + 1 - 2 * k) ^ k :=
    pow_le_pow_left₀ (by positivity) hhalf k
  calc (S⁻¹.trace) ^ k * (n : ℝ) ^ k * ((n : ℝ) + 1) / ((p : ℝ) - n + 1 - 2 * k) ^ k
      ≤ (S⁻¹.trace) ^ k * (n : ℝ) ^ k * ((n : ℝ) + 1) / ((p : ℝ) / 2) ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = (2 : ℝ) ^ k * ((S⁻¹.trace) ^ k * (n : ℝ) ^ k * ((n : ℝ) + 1)) * ((p : ℝ) ^ k)⁻¹ := by
        rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]
        ring

/-- **Lemma 4, pointwise expectation bound** (`sn-article.tex` line 170): If `X` has centered
Gaussian rows with covariance `S` (`S.PosDef`), `n + 2 * k ≤ p`, and `D` is a positive-semidefinite
random matrix with all eigenvalues bounded by `lam` almost surely, then
`p^k E[tr((Xᵀ X)⁻¹)^k tr(D)] ≤ n p^k lam E[tr((Xᵀ X)⁻¹)^k]`. -/
theorem lemma4_pow_mul_expect_trace_inv_gram_pow_mul_trace_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n k : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} {D : Ω → Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hX : HasGaussianRows P X S) (hS : S.PosDef) (hp : n + 2 * k ≤ p)
    (hD_meas : AEStronglyMeasurable (fun ω ↦ (D ω).trace) P)
    (hD : ∀ᵐ ω ∂P, ∃ hDω : (D ω).PosSemidef, ∀ i : Fin n, hDω.isHermitian.eigenvalues i ≤ lam) :
    (p : ℝ) ^ k * (∫ ω, (((X ω)ᵀ * X ω)⁻¹.trace) ^ k * (D ω).trace ∂P) ≤
      (n : ℝ) * (p : ℝ) ^ k * lam * ∫ ω, (((X ω)ᵀ * X ω)⁻¹.trace) ^ k ∂P := by
  have hint_tr := (integrable_and_expect_trace_inv_gram_pow_le hX hS hp).1
  have hW_pos : ∀ᵐ ω ∂P, 0 ≤ (((X ω)ᵀ * X ω)⁻¹.trace) ^ k :=
    ae_trace_inv_gram_pow_nonneg k hX hS (by omega)
  have hD_le : ∀ᵐ ω ∂P, 0 ≤ (D ω).trace ∧ (D ω).trace ≤ (n : ℝ) * lam := by
    filter_upwards [hD] with ω ⟨hDω, hlamω⟩
    refine ⟨?_, ?_⟩
    · simpa only [Matrix.one_mul] using
        trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one hDω
    · simpa using trace_le_card_mul_of_eigenvalues_le hDω hlamω
  have hint_prod : Integrable (fun ω ↦ (((X ω)ᵀ * X ω)⁻¹.trace) ^ k * (D ω).trace) P := by
    refine (hint_tr.mul_const ((n : ℝ) * lam)).mono'
      (hint_tr.aestronglyMeasurable.mul hD_meas) ?_
    filter_upwards [hW_pos, hD_le] with ω hWω hDω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hWω hDω.1)]
    exact mul_le_mul_of_nonneg_left hDω.2 hWω
  have hle_int : (∫ ω, (((X ω)ᵀ * X ω)⁻¹.trace) ^ k * (D ω).trace ∂P) ≤
      ((n : ℝ) * lam) * ∫ ω, (((X ω)ᵀ * X ω)⁻¹.trace) ^ k ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae hint_prod (hint_tr.const_mul ((n : ℝ) * lam)) ?_
    filter_upwards [hW_pos, hD_le] with ω hWω hDω
    rw [mul_comm ((n : ℝ) * lam)]
    exact mul_le_mul_of_nonneg_left hDω.2 hWω
  calc (p : ℝ) ^ k * (∫ ω, (((X ω)ᵀ * X ω)⁻¹.trace) ^ k * (D ω).trace ∂P)
      ≤ (p : ℝ) ^ k * (((n : ℝ) * lam) * ∫ ω, (((X ω)ᵀ * X ω)⁻¹.trace) ^ k ∂P) :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = (n : ℝ) * (p : ℝ) ^ k * lam * ∫ ω, (((X ω)ᵀ * X ω)⁻¹.trace) ^ k ∂P := by ring

/-- **Lemma 4** (`sn-article.tex` lines 164–172): For a sequence of `p × n` Gaussian design
matrices `X p` with row covariance `S` (`S.PosDef`) and possibly correlated positive-definite (or
positive-semidefinite) random matrices `D p` with maximum eigenvalue bounded by `lam`,
`p^k E[tr((Xᵀ X)⁻¹)^k tr(D)] = O(1)` as `p → ∞`. -/
theorem lemma4_isBigO_pow_mul_expect_trace_inv_gram_pow_mul_trace {n : ℕ} (k : ℕ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {lam : ℝ}
    {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ} {D : ∀ p, Ω p → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ p, HasGaussianRows (P p) (X p) S)
    (hD_meas : ∀ p, AEStronglyMeasurable (fun ω ↦ (D p ω).trace) (P p))
    (hD : ∀ p, ∀ᵐ ω ∂P p, ∃ hDω : (D p ω).PosSemidef,
      ∀ i : Fin n, hDω.isHermitian.eigenvalues i ≤ lam) :
    (fun p : ℕ ↦ (p : ℝ) ^ k * ∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k * (D p ω).trace ∂P p)
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := (isBigO_expect_trace_inv_gram_pow k hS hX).bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨(n : ℝ) * max lam 0 * |C|, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (n + 2 * k + 1)] with p hpC hp_ge
  have hp_pos : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have hnonneg : 0 ≤ (p : ℝ) ^ k *
      ∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k * (D p ω).trace ∂P p := by
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_trace_inv_gram_pow_nonneg k (hX p) hS (by omega), hD p] with ω h1 ⟨hDω, _⟩
    have h2 : 0 ≤ (D p ω).trace := by
      simpa only [Matrix.one_mul] using
        trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one hDω
    exact mul_nonneg h1 h2
  have hint_nn : 0 ≤ ∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k ∂P p :=
    integral_nonneg_of_ae (ae_trace_inv_gram_pow_nonneg k (hX p) hS (by omega))
  rw [Real.norm_of_nonneg hnonneg, norm_one, mul_one]
  have hstep := lemma4_pow_mul_expect_trace_inv_gram_pow_mul_trace_le (k := k) (hX p) hS
    (by omega) (hD_meas p) (hD p)
  have htr_le : ∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k ∂P p ≤ |C| * ((p : ℝ) ^ k)⁻¹ := by
    calc ∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k ∂P p
        ≤ ‖∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k ∂P p‖ := le_abs_self _
      _ ≤ C * ‖((p : ℝ) ^ k)⁻¹‖ := hpC
      _ ≤ |C| * ((p : ℝ) ^ k)⁻¹ := by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hlam_max : (n : ℝ) * (p : ℝ) ^ k * lam ≤ (n : ℝ) * (p : ℝ) ^ k * max lam 0 :=
    mul_le_mul_of_nonneg_left (le_max_left lam 0) (by positivity)
  calc (p : ℝ) ^ k * ∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k * (D p ω).trace ∂P p
      ≤ (n : ℝ) * (p : ℝ) ^ k * lam * ∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k ∂P p := hstep
    _ ≤ (n : ℝ) * (p : ℝ) ^ k * max lam 0 * ∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k ∂P p :=
        mul_le_mul_of_nonneg_right hlam_max hint_nn
    _ ≤ (n : ℝ) * (p : ℝ) ^ k * max lam 0 * (|C| * ((p : ℝ) ^ k)⁻¹) :=
        mul_le_mul_of_nonneg_left htr_le (by positivity)
    _ = (n : ℝ) * max lam 0 * |C| := by
        field_simp [(pow_pos hp_pos k).ne']

end Papers.arxiv_2504_19231
