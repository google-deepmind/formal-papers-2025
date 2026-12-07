module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Besson, "Covariance matrix
   estimation in the singular case using regularized Cholesky factor", arXiv:2505.16302,
   https://arxiv.org/abs/2505.16302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16302.SteinLoss
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.MatrixNormal.Basic
public import TauCeti.Probability.Distributions.Wishart.Bartlett
public import TauCeti.Probability.Distributions.Wishart.Basic

import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.MatrixNormal.Rank
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Rank
import TauCeti.Topology.Instances.Matrix

/-!
# Singular Wishart Bartlett Decomposition and Oracle Augmented Cholesky Estimator

This module formalizes Section 2.3 (equations (13)–(16)) of Olivier Besson, *"Covariance matrix
estimation in the singular case using regularized Cholesky factor"* (`arXiv:2505.16302v2`),
under standard Lean axioms.

When `n ≤ p` independent centered Gaussian samples of dimension `p` with covariance `Σ = L Lᵀ`
are drawn, the sample scatter matrix satisfies `S =ᵈ L W̄ Lᵀ` where `W̄ = Ḡ Ḡᵀ` follows a standard
singular Wishart distribution of degree `n`. By Srivastava's singular Bartlett decomposition, the
on-or-below-diagonal entries of the `p × n` partial Cholesky factor `Ḡ = [Ḡ₁₁; Ḡ₂₁]` are mutually
independent, with `Ḡᵢⱼ ~ N(0, 1)` for `i > j` and `Ḡⱼⱼ² ~ χ²_{n - j}` (0-based `j`).
Substituting `G = L Ḡ` into Stein's loss yields the exact risk formula (equation (16)) and
establishes that `d₁,ⱼ = (p + n - 2j - 1)⁻¹` (0-based `j`) together with
`G̃₂₂ D₂ G̃₂₂ᵀ = L₂₂ L₂₂ᵀ` uniquely minimizes Stein's risk.

## Main declarations

* `Papers.«arxiv-2505.16302».matrixNormalMeasure_eq_map_mul_cholesky`,
  `Papers.«arxiv-2505.16302».wishartGramMeasure_eq_congruence_cholesky`,
  `Papers.«arxiv-2505.16302».ae_rank_le_wishartGramMeasure_of_le`: singular Gaussian and Wishart
  congruence `S =ᵈ L W̄ Lᵀ` and rank bound `rank(S) ≤ n`.
* `Papers.«arxiv-2505.16302».singularBartlettMeasure`,
  `Papers.«arxiv-2505.16302».singularBartlettMeasure_coord_laws`,
  `Papers.«arxiv-2505.16302».partialCholeskyGram`,
  `Papers.«arxiv-2505.16302».map_partialCholeskyGram_singularBartlettMeasure`: Srivastava's
  singular Wishart Bartlett law on `(Ḡ₁₁, Ḡ₂₁)`, coordinate laws, and `Ḡ Ḡᵀ ~ W_p(n, I_p)`.
* `Papers.«arxiv-2505.16302».steinLoss_augmentedCholeskyEstimator_congruence`: Stein's loss
  evaluated at `G = L Ḡ` (equation (13)).
* `Papers.«arxiv-2505.16302».integral_trace_partialCholeskyFactor_diag`,
  `Papers.«arxiv-2505.16302».integrable_log_chiSquaredMeasure`,
  `Papers.«arxiv-2505.16302».logChiSqExpectation`,
  `Papers.«arxiv-2505.16302».integral_log_det_bartlett`,
  `Papers.«arxiv-2505.16302».samplePartialCholesky`, `Papers.«arxiv-2505.16302».steinRisk`,
  `Papers.«arxiv-2505.16302».steinRisk_augmentedCholeskyEstimator`: expected quadratic trace,
  expected log-determinant, and Stein's risk decomposition (equations (14)–(16)).
* `Papers.«arxiv-2505.16302».oracleDiag₁`, `Papers.«arxiv-2505.16302».oracleDiag`,
  `Papers.«arxiv-2505.16302».steinRisk_oracle_le`,
  `Papers.«arxiv-2505.16302».steinRisk_eq_oracle_iff`: Oracle estimator weights and global risk
  optimality and uniqueness theorem.

## Source correspondence

Corresponds to `reg_chol_singular_arxiv.tex` (`arXiv:2505.16302v2`),
Section 2.3 (`\subsection{Oracle estimator}`), equations (13)–(16).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix

namespace Papers.arxiv_2505_16302

/-! ### 0. Shared Matrix Measurability and Block Helpers -/

section Helpers
private def identityPosDiagLower (n : ℕ) : PosDiagLowerTriangular n :=
  ⟨1, fun _ _ hij ↦ Matrix.one_apply_ne (Fin.ne_of_lt (OrderDual.toDual_lt_toDual.1 hij)),
    fun _ ↦ by simp⟩
private theorem measurable_mk_selfAdjoint {α : Type*} {m : ℕ} [MeasurableSpace α]
    {f : α → Matrix (Fin m) (Fin m) ℝ} (hf : Measurable f)
    (hsa : ∀ a, f a ∈ selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    Measurable fun a ↦ (⟨f a, hsa a⟩ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
  hf.subtype_mk
private def selfAdjointGram {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) := ⟨M * Mᵀ, by
    have h := Matrix.isHermitian_mul_conjTranspose_self M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact Matrix.isHermitian_iff_isSelfAdjoint.mp h⟩
private theorem measurable_selfAdjointGram (m k : ℕ) :
    Measurable (selfAdjointGram (m := m) (k := k)) :=
  measurable_mk_selfAdjoint (continuous_id.matrix_mul continuous_id.matrix_transpose).measurable _
private theorem measurable_of_matrix_entry {α m n : Type*} [MeasurableSpace α]
    {f : α → Matrix m n ℝ} (h : ∀ i j, Measurable fun a ↦ f a i j) : Measurable f :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ h i j
private theorem measurable_matrix_mul {α m k n : Type*} [MeasurableSpace α] [Fintype k]
    {f : α → Matrix m k ℝ} {g : α → Matrix k n ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ f a * g a := by
  refine measurable_of_matrix_entry fun i j ↦ ?_; simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun r _ ↦
    ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp hf)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp hg))
private theorem measurable_matrix_transpose {α m n : Type*} [MeasurableSpace α]
    {f : α → Matrix m n ℝ} (hf : Measurable f) : Measurable fun a ↦ (f a)ᵀ :=
  measurable_of_matrix_entry fun j i ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)
private theorem integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
private theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [MeasureTheory.integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum_finset s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
private theorem assembleBlocks_apply {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ) (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ)
    (i j : Fin p) :
    assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂ i j =
      Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ ((splitEquiv hnp).symm i) ((splitEquiv hnp).symm j) := by
  have h := congrFun (congrFun (assembleBlocks_submatrix hnp A₁₁ A₁₂ A₂₁ A₂₂)
    ((splitEquiv hnp).symm i)) ((splitEquiv hnp).symm j)
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using h
private theorem block₁₁_apply {n p : ℕ} (hnp : n ≤ p) (A : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin n) :
    block₁₁ hnp A i j = A (splitEquiv hnp (Sum.inl i)) (splitEquiv hnp (Sum.inl j)) := by
  conv_rhs => rw [← assembleBlocks_blocks hnp A]
  rw [assembleBlocks_apply]; simp
private theorem block₂₁_apply {n p : ℕ} (hnp : n ≤ p) (A : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin (p - n)) (j : Fin n) :
    block₂₁ hnp A k j = A (splitEquiv hnp (Sum.inr k)) (splitEquiv hnp (Sum.inl j)) := by
  conv_rhs => rw [← assembleBlocks_blocks hnp A]
  rw [assembleBlocks_apply]; simp
private theorem cholesky_eq_one_of_mul_transpose_eq_one {m : ℕ}
    (M : PosDiagLowerTriangular m) (hM : 1 = M.1 * M.1ᵀ) : M.1 = 1 := by
  let I_sa : PosDefMatrix m := ⟨⟨1, selfAdjoint.mem_iff.2 (by simp)⟩, Matrix.PosDef.one⟩
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) =
      (identityPosDiagLower m).1 * (identityPosDiagLower m).1ᵀ := by
    have hid : (identityPosDiagLower m).1 = 1 := rfl; rw [hid, Matrix.transpose_one, Matrix.mul_one]
  exact congrArg Subtype.val ((eq_cholesky_of_mul_transpose_self_eq I_sa M hM.symm).trans
    (eq_cholesky_of_mul_transpose_self_eq I_sa (identityPosDiagLower m) h1.symm).symm)
private theorem lowerBlocks_identity {n p : ℕ} (hnp : n ≤ p) : let L := identityPosDiagLower p
    (lowerBlock₁₁ hnp L).1 = 1 ∧ lowerBlock₂₁ hnp L = 0 ∧ (lowerBlock₂₂ hnp L).1 = 1 := by
  dsimp only; set L := identityPosDiagLower p
  have hL : L.1 * L.1ᵀ = 1 := by
    have h1 : L.1 = 1 := rfl; rw [h1, Matrix.transpose_one, Matrix.mul_one]
  have hblocks := cholesky_mul_transpose_blocks hnp L
  rw [hL, ← assembleBlocks_one hnp] at hblocks
  have hb₁₁ := congrArg (block₁₁ hnp) hblocks; have hb₁₂ := congrArg (block₁₂ hnp) hblocks
  have hb₂₂ := congrArg (block₂₂ hnp) hblocks
  simp only [block₁₁_assembleBlocks, block₁₂_assembleBlocks,
    block₂₂_assembleBlocks] at hb₁₁ hb₁₂ hb₂₂
  have h11 : (lowerBlock₁₁ hnp L).1 = 1 :=
    cholesky_eq_one_of_mul_transpose_eq_one (lowerBlock₁₁ hnp L) hb₁₁
  have h21 : lowerBlock₂₁ hnp L = 0 := by
    rw [h11, Matrix.one_mul] at hb₁₂; simpa using congrArg Matrix.transpose hb₁₂.symm
  rw [h21, Matrix.zero_mul, zero_add] at hb₂₂
  exact ⟨h11, h21, cholesky_eq_one_of_mul_transpose_eq_one (lowerBlock₂₂ hnp L) hb₂₂⟩
private theorem partialCholeskyFactor_eq_fromRows {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n) (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    partialCholeskyFactor hnp G₁₁ G₂₁ =
      (Matrix.fromRows G₁₁.1 G₂₁).submatrix (splitEquiv hnp).symm id := by
  have h := inv_cholesky_mul_partialCholeskyFactor hnp G₁₁ G₂₁ (identityPosDiagLower p)
  dsimp only at h; obtain ⟨h11, h21, h22⟩ := lowerBlocks_identity hnp
  have hL : (identityPosDiagLower p).1 = 1 := rfl
  rw [hL, inv_one, Matrix.one_mul, h11, h21, h22, inv_one, inv_one,
    Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, sub_zero, Matrix.one_mul] at h
  exact h
private theorem partialCholeskyFactor_apply_castLE {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n) (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) (i j : Fin n) :
    partialCholeskyFactor hnp G₁₁ G₂₁ (Fin.castLE hnp i) j = G₁₁.1 i j := by
  rw [partialCholeskyFactor_eq_fromRows]; simp
private theorem partialCholeskyFactor_apply_add {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n) (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (k : Fin (p - n)) (hk : n + k.1 < p) (j : Fin n) :
    partialCholeskyFactor hnp G₁₁ G₂₁ ⟨n + k.1, hk⟩ j = G₂₁ k j := by
  rw [partialCholeskyFactor_eq_fromRows]; simp

end Helpers

/-! ### 1. Gaussian Sample Matrix and Singular Wishart Congruence -/

section SingularWishartCongruence

/-- Left multiplication by the population Cholesky factor `L` maps a standard `p × n` matrix
normal sample `X̄ ~ CN_{p,n}(0, I_p, I_n)` to `X ~ CN_{p,n}(0, L Lᵀ, I_n)` (Section 2.3). -/
theorem matrixNormalMeasure_eq_map_mul_cholesky {n p : ℕ} (L : PosDiagLowerTriangular p) :
    (matrixNormalMeasure (0 : Matrix (Fin p) (Fin n) ℝ) 1 1).map (fun X ↦ L.1 * X) =
      matrixNormalMeasure 0 (L.1 * L.1ᵀ) 1 := by
  have h := map_mul_mul_add_matrixNormalMeasure
    (0 : Matrix (Fin p) (Fin n) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one
    L.1 (1 : Matrix (Fin n) (Fin n) ℝ) 0
  simpa only [Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.transpose_one] using h

/-- Congruence by the population Cholesky factor `L` carries the standard singular Wishart
distribution `W_p(n, I_p)` to `W_p(n, L Lᵀ)` (`S =ᵈ L W̄ Lᵀ`, Section 2.3). -/
theorem wishartGramMeasure_eq_congruence_cholesky {n p : ℕ} (L : PosDiagLowerTriangular p) :
    (wishartGramMeasure n 1).map (Matrix.symmetricCongruenceLinearMap L.1) =
      wishartGramMeasure n (L.1 * L.1ᵀ) := by
  rw [map_symmetricCongruenceLinearMap_wishartGramMeasure n L.1 Matrix.PosSemidef.one,
    Matrix.mul_one]

/-- When `n ≤ p`, a Gaussian-Gram Wishart matrix of degree `n` has rank at most `n` almost
surely. -/
theorem ae_rank_le_wishartGramMeasure_of_le {n p : ℕ} (hnp : n ≤ p)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ∂wishartGramMeasure n S,
      (A : Matrix (Fin p) (Fin p) ℝ).rank ≤ n := by
  filter_upwards [ae_rank_le_wishartGramMeasure n S] with A hA
  exact (hA.trans (min_le_min_left n (Matrix.rank_le_card_height S))).trans_eq
    (by simpa using min_eq_left hnp)

end SingularWishartCongruence

/-! ### 2. Singular Wishart Bartlett Decomposition -/

section SingularBartlett
private def lowerTriangleToPosDiag (n : ℕ) (x : lowerTriangle n → ℝ) :
    PosDiagLowerTriangular n := by
  classical
  exact if hx : x ∈ posDiagLowerRegion n then
    (lowerTriangleCoordinatesHomeomorph n).symm ⟨x, (mem_posDiagLowerRegion n).1 hx⟩
  else identityPosDiagLower n
private theorem measurable_lowerTriangleToPosDiag (n : ℕ) :
    Measurable (lowerTriangleToPosDiag n) := by
  classical
  refine Measurable.dite (f := fun x : posDiagLowerRegion n ↦
      (lowerTriangleCoordinatesHomeomorph n).symm ⟨x.1, (mem_posDiagLowerRegion n).1 x.2⟩)
    (g := fun _ ↦ identityPosDiagLower n) ?_ measurable_const (measurableSet_posDiagLowerRegion n)
  exact ((lowerTriangleCoordinatesHomeomorph n).symm.continuous.comp
    (Continuous.subtype_mk continuous_subtype_val fun x ↦
      (mem_posDiagLowerRegion n).1 x.2)).measurable
private theorem lowerTriangleToPosDiag_apply_of_mem {n : ℕ} {x : lowerTriangle n → ℝ}
    (hx : x ∈ posDiagLowerRegion n) (ij : lowerTriangle n) :
    (lowerTriangleToPosDiag n x).1 ij.1.1 ij.1.2 = x ij := by
  classical
  simp only [lowerTriangleToPosDiag, dite_eq_left hx,
    lowerTriangleCoordinatesHomeomorph_symm_apply_coe, lowerTriangleMatrix_apply_of_le x ij.2]
private def toRectMatrix (m n : ℕ) (y : Fin m × Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun k j ↦ y (k, j)
private theorem measurable_toRectMatrix (m n : ℕ) : Measurable (toRectMatrix m n) := by
  unfold toRectMatrix; fun_prop

/-- Srivastava's singular Bartlett law on pairs `(Ḡ₁₁, Ḡ₂₁)` for `n ≤ p`, constructed as the
pushforward of independent Bartlett coordinates on the `n × n` lower triangle and i.i.d.
standard Gaussians on the `(p - n) × n` rectangular block. -/
def singularBartlettMeasure {n p : ℕ} (_hnp : n ≤ p) :
    Measure (PosDiagLowerTriangular n × Matrix (Fin (p - n)) (Fin n) ℝ) :=
  ((Measure.pi (bartlettCoordinateMeasure (p := n) n)).prod
    (Measure.pi fun _ : Fin (p - n) × Fin n ↦ gaussianReal 0 1)).map
    (Prod.map (lowerTriangleToPosDiag n) (toRectMatrix (p - n) n))
private theorem isProbabilityMeasure_pi_bartlett (n : ℕ) :
    IsProbabilityMeasure (Measure.pi (bartlettCoordinateMeasure (p := n) n)) := by
  have _ (ij : lowerTriangle n) : IsProbabilityMeasure (bartlettCoordinateMeasure (p := n) n ij) :=
    isProbabilityMeasure_bartlettCoordinateMeasure (sub_one_lt (n : ℝ)) ij
  infer_instance

instance isProbabilityMeasure_singularBartlettMeasure {n p : ℕ} (hnp : n ≤ p) :
    IsProbabilityMeasure (singularBartlettMeasure hnp) := by
  refine ⟨?_⟩
  rw [singularBartlettMeasure, Measure.map_apply ((measurable_lowerTriangleToPosDiag n).prodMap
      (measurable_toRectMatrix (p - n) n)) MeasurableSet.univ, Set.preimage_univ]
  have _ := isProbabilityMeasure_pi_bartlett n; exact measure_univ
private def partialLowerEquiv {n p : ℕ} (_hnp : n ≤ p) :
    {ij : Fin p × Fin n // ij.2.1 ≤ ij.1.1} ≃ lowerTriangle n ⊕ (Fin (p - n) × Fin n) where
  toFun ij := if h : ij.1.1.1 < n then Sum.inl ⟨(⟨ij.1.1.1, h⟩, ij.1.2), Fin.le_def.mpr ij.2⟩
    else Sum.inr (⟨ij.1.1.1 - n, by omega⟩, ij.1.2)
  invFun
    | Sum.inl ab => ⟨(⟨ab.1.1.1, by omega⟩, ab.1.2), ab.2⟩
    | Sum.inr kj =>
      ⟨(⟨n + kj.1.1, by omega⟩, kj.2), Nat.le_add_right_of_le (Nat.le_of_lt kj.2.isLt)⟩
  left_inv := by
    rintro ⟨⟨i, j⟩, hij⟩; dsimp only; split_ifs with h
    · ext <;> simp
    · ext <;> simp [Nat.add_sub_of_le (not_lt.1 h)]
  right_inv := by
    rintro (ab | kj)
    · simp [ab.1.1.isLt]
    · simp
private theorem partialLowerEquiv_apply_castLE {n p : ℕ} (hnp : n ≤ p)
    (i₁ j : Fin n) (hji : j ≤ i₁) :
    partialLowerEquiv hnp ⟨(Fin.castLE hnp i₁, j), hji⟩ = Sum.inl ⟨(i₁, j), hji⟩ := by
  apply (partialLowerEquiv hnp).symm.injective; rw [Equiv.symm_apply_apply]; rfl
private theorem partialLowerEquiv_apply_add {n p : ℕ} (hnp : n ≤ p)
    (k : Fin (p - n)) (hk : n + k.1 < p) (j : Fin n) (hji : j.1 ≤ n + k.1) :
    partialLowerEquiv hnp ⟨(⟨n + k.1, hk⟩, j), hji⟩ = Sum.inr (k, j) := by
  apply (partialLowerEquiv hnp).symm.injective; rw [Equiv.symm_apply_apply]; rfl
private theorem partialCholeskyFactor_eq_elim_of_mem {n p : ℕ} (hnp : n ≤ p)
    {x : lowerTriangle n → ℝ} (hx : x ∈ posDiagLowerRegion n) (y : Fin (p - n) × Fin n → ℝ)
    (ij : {ij : Fin p × Fin n // ij.2.1 ≤ ij.1.1}) :
    partialCholeskyFactor hnp (lowerTriangleToPosDiag n x) (toRectMatrix (p - n) n y)
        ij.1.1 ij.1.2 = Sum.elim x y (partialLowerEquiv hnp ij) := by
  rcases ij with ⟨⟨⟨iv, hiv⟩, j⟩, hij⟩; dsimp only
  rcases h : (splitEquiv hnp).symm ⟨iv, hiv⟩ with i₁ | k
  · have hi : (⟨iv, hiv⟩ : Fin p) = Fin.castLE hnp i₁ := by simpa using (Equiv.symm_apply_eq _).mp h
    have hiv_eq : iv = i₁.1 := congrArg Fin.val hi; subst hiv_eq
    change partialCholeskyFactor hnp (lowerTriangleToPosDiag n x) (toRectMatrix (p - n) n y)
        (Fin.castLE hnp i₁) j = Sum.elim x y (partialLowerEquiv hnp ⟨(Fin.castLE hnp i₁, j), hij⟩)
    rw [partialCholeskyFactor_apply_castLE, partialLowerEquiv_apply_castLE hnp i₁ j hij,
      Sum.elim_inl]
    exact lowerTriangleToPosDiag_apply_of_mem hx ⟨(i₁, j), hij⟩
  · have hi : (⟨iv, hiv⟩ : Fin p) = ⟨n + k.1, by omega⟩ := by
      simpa using (Equiv.symm_apply_eq _).mp h
    have hiv_eq : iv = n + k.1 := congrArg Fin.val hi; subst hiv_eq
    rw [partialCholeskyFactor_apply_add, partialLowerEquiv_apply_add hnp k _ j hij, Sum.elim_inr]
    simp [toRectMatrix]

/-- **Srivastava's singular Wishart Bartlett coordinate laws**: under `singularBartlettMeasure hnp`,
the on-or-below-diagonal entries of `Ḡ = partialCholeskyFactor hnp ω.1 ω.2` are mutually
independent, every strictly lower entry `(i, j)` with `j.1 < i.1` is standard Gaussian `N(0, 1)`,
and every diagonal square `(ω.1.1 j j) ^ 2` is chi-squared with `n - j` degrees of freedom
(Section 2.3). -/
theorem singularBartlettMeasure_coord_laws {n p : ℕ} (hnp : n ≤ p) : iIndepFun
        (fun (ij : {ij : Fin p × Fin n // ij.2.1 ≤ ij.1.1})
          (ω : PosDiagLowerTriangular n × Matrix (Fin (p - n)) (Fin n) ℝ) ↦
          partialCholeskyFactor hnp ω.1 ω.2 ij.1.1 ij.1.2)
        (singularBartlettMeasure hnp) ∧ (∀ (i : Fin p) (j : Fin n), j.1 < i.1 →
        HasLaw (fun ω : PosDiagLowerTriangular n × Matrix (Fin (p - n)) (Fin n) ℝ ↦
            partialCholeskyFactor hnp ω.1 ω.2 i j)
          (gaussianReal 0 1) (singularBartlettMeasure hnp)) ∧ (∀ j : Fin n,
        HasLaw (fun ω : PosDiagLowerTriangular n × Matrix (Fin (p - n)) (Fin n) ℝ ↦ ω.1.1 j j ^ 2)
          (chiSquaredMeasure (n - j.1)) (singularBartlettMeasure hnp)) := by
  classical
  let μ₁ := Measure.pi (bartlettCoordinateMeasure (p := n) n)
  let μ₂ := Measure.pi fun _ : Fin (p - n) × Fin n ↦ (gaussianReal 0 1 : Measure ℝ)
  have _ := isProbabilityMeasure_pi_bartlett n
  have _ (ij : lowerTriangle n) : IsProbabilityMeasure (bartlettCoordinateMeasure (p := n) n ij) :=
    isProbabilityMeasure_bartlettCoordinateMeasure (sub_one_lt (n : ℝ)) ij
  let ψ := Prod.map (lowerTriangleToPosDiag n) (toRectMatrix (p - n) n)
  have hψ : Measurable ψ :=
    (measurable_lowerTriangleToPosDiag n).prodMap (measurable_toRectMatrix (p - n) n)
  let μsum := Sum.elim (bartlettCoordinateMeasure (p := n) n)
    (fun _ : Fin (p - n) × Fin n ↦ (gaussianReal 0 1 : Measure ℝ))
  have _ (s : lowerTriangle n ⊕ (Fin (p - n) × Fin n)) : IsProbabilityMeasure (μsum s) := by
    rcases s with ab | kj <;> dsimp [μsum] <;> infer_instance
  let e := partialLowerEquiv hnp
  let φ := fun (q : (lowerTriangle n → ℝ) × (Fin (p - n) × Fin n → ℝ)) ij ↦ Sum.elim q.1 q.2 (e ij)
  have hφ_law : HasLaw φ (Measure.pi fun ij ↦ μsum (e ij)) (μ₁.prod μ₂) := by
    have hsum_mp : MeasurePreserving
        (fun q : (lowerTriangle n → ℝ) × (Fin (p - n) × Fin n → ℝ) ↦ Sum.elim q.1 q.2)
        (μ₁.prod μ₂) (Measure.pi μsum) :=
      (MeasureTheory.measurePreserving_sumPiEquivProdPi μsum).symm
        (MeasurableEquiv.sumPiEquivProdPi _)
    have hcongr_mp : MeasurePreserving
        (fun z : lowerTriangle n ⊕ (Fin (p - n) × Fin n) → ℝ ↦ fun ij ↦ z (e ij))
        (Measure.pi μsum) (Measure.pi fun ij ↦ μsum (e ij)) :=
      (measurePreserving_piCongrLeft μsum e).symm (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
    exact (hcongr_mp.comp hsum_mp).hasLaw
  have hae_region : ∀ᵐ q ∂(μ₁.prod μ₂), q.1 ∈ posDiagLowerRegion n := by
    rw [ae_iff]
    have hpre : {q : (lowerTriangle n → ℝ) × (Fin (p - n) × Fin n → ℝ) |
        q.1 ∉ posDiagLowerRegion n} = (posDiagLowerRegion n)ᶜ ×ˢ Set.univ := by ext q; simp
    rw [hpre, Measure.prod_prod, pi_bartlettCoordinateMeasure_compl_posDiagLowerRegion, zero_mul]
  let X := fun (ij : {ij : Fin p × Fin n // ij.2.1 ≤ ij.1.1})
      (ω : PosDiagLowerTriangular n × Matrix (Fin (p - n)) (Fin n) ℝ) ↦
    partialCholeskyFactor hnp ω.1 ω.2 ij.1.1 ij.1.2
  have hX_meas (ij : {ij : Fin p × Fin n // ij.2.1 ≤ ij.1.1}) : Measurable (X ij) := by
    simp only [X, partialCholeskyFactor_eq_fromRows, Matrix.submatrix_apply, id_eq]
    rcases (splitEquiv hnp).symm ij.1.1 with i₁ | k
    · simp only [Matrix.fromRows_apply_inl]
      exact ((continuous_subtype_val.comp continuous_fst).matrix_elem i₁ ij.1.2).measurable
    · simp only [Matrix.fromRows_apply_inr]
      exact (continuous_snd.matrix_elem k ij.1.2).measurable
  have hX_law : HasLaw (fun ω ↦ fun ij ↦ X ij ω) (Measure.pi fun ij ↦ μsum (e ij))
      (singularBartlettMeasure hnp) := by
    refine ⟨(Measurable.of_eval hX_meas).aemeasurable, ?_⟩
    rw [singularBartlettMeasure, Measure.map_map (Measurable.of_eval hX_meas) hψ]
    have hae_eq : ((fun ω ↦ fun ij ↦ X ij ω) ∘ ψ) =ᵐ[μ₁.prod μ₂] φ := by
      filter_upwards [hae_region] with q hq; funext ij
      exact partialCholeskyFactor_eq_elim_of_mem hnp hq q.2 ij
    rw [Measure.map_congr hae_eq, hφ_law.map_eq]
  have hX_coord (ij : {ij : Fin p × Fin n // ij.2.1 ≤ ij.1.1}) :
      HasLaw (X ij) (μsum (e ij)) (singularBartlettMeasure hnp) :=
    ((measurePreserving_eval (fun ij ↦ μsum (e ij)) ij).hasLaw).fun_comp hX_law
  refine ⟨(iIndepFun_iff_hasLaw_pi_pi hX_coord).2 hX_law, fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · let ij : {ij : Fin p × Fin n // ij.2.1 ≤ ij.1.1} := ⟨(i, j), Nat.le_of_lt hij⟩
    have he_val : μsum (e ij) = gaussianReal 0 1 := by
      rcases h : (splitEquiv hnp).symm i with i₁ | k
      · have hi : i = Fin.castLE hnp i₁ := by simpa using (Equiv.symm_apply_eq _).mp h
        have hij' : j ≤ i₁ := by
          have : i.1 = i₁.1 := congrArg Fin.val hi; exact Fin.le_def.mpr (by omega)
        have hij_eq : ij = ⟨(Fin.castLE hnp i₁, j), hij'⟩ := Subtype.ext (Prod.ext hi rfl)
        rw [hij_eq]; dsimp only [e]; rw [partialLowerEquiv_apply_castLE hnp i₁ j hij']
        simp only [μsum, Sum.elim_inl]
        have hne : i₁ ≠ j := by
          intro h_eq; subst h_eq; have : i.1 = i₁.1 := congrArg Fin.val hi; omega
        exact bartlettCoordinateMeasure_of_ne (n : ℝ) hne
      · have hi : i = ⟨n + k.1, by omega⟩ := by simpa using (Equiv.symm_apply_eq _).mp h
        have hij_le : j.1 ≤ n + k.1 := by omega
        have hij_eq : ij = ⟨(⟨n + k.1, by omega⟩, j), hij_le⟩ := Subtype.ext (Prod.ext hi rfl)
        rw [hij_eq]; dsimp only [e]; rw [partialLowerEquiv_apply_add hnp k _ j hij_le]; simp [μsum]
    simpa [X, ij, he_val] using hX_coord ij
  · let ij : {ij : Fin p × Fin n // ij.2.1 ≤ ij.1.1} := ⟨(Fin.castLE hnp j, j), le_rfl⟩
    have hdiag_eq : (fun ω : PosDiagLowerTriangular n × Matrix (Fin (p - n)) (Fin n) ℝ ↦
        ω.1.1 j j ^ 2) = fun ω ↦ X ij ω ^ 2 := by
      funext ω; simp [X, ij, partialCholeskyFactor_apply_castLE]
    have he_diag : μsum (e ij) = bartlettCoordinateMeasure (p := n) n ⟨(j, j), le_rfl⟩ := by
      dsimp only [e, ij]; rw [partialLowerEquiv_apply_castLE hnp j j le_rfl]; simp [μsum]
    rw [hdiag_eq]
    have hlaw_ij := hX_coord ij; rw [he_diag] at hlaw_ij
    exact HasLaw.fun_comp ⟨by fun_prop,
      map_sq_bartlettCoordinateMeasure_of_eq (sub_one_lt (n : ℝ)) (ij := ⟨(j, j), le_rfl⟩) rfl⟩
      hlaw_ij

/-- Symmetric `p × p` outer product `Ḡ Ḡᵀ` of a partial Cholesky sample `(Ḡ₁₁, Ḡ₂₁)`. -/
def partialCholeskyGram {n p : ℕ} (hnp : n ≤ p)
    (ω : PosDiagLowerTriangular n × Matrix (Fin (p - n)) (Fin n) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  selfAdjointGram (partialCholeskyFactor hnp ω.1 ω.2)

@[simp]
theorem coe_partialCholeskyGram {n p : ℕ} (hnp : n ≤ p)
    (ω : PosDiagLowerTriangular n × Matrix (Fin (p - n)) (Fin n) ℝ) :
    (partialCholeskyGram hnp ω : Matrix (Fin p) (Fin p) ℝ) =
      partialCholeskyFactor hnp ω.1 ω.2 * (partialCholeskyFactor hnp ω.1 ω.2)ᵀ := by
  rw [partialCholeskyGram, selfAdjointGram]
private theorem measurable_partialCholeskyGram {n p : ℕ} (hnp : n ≤ p) :
    Measurable (partialCholeskyGram hnp) := by
  have hG : Measurable fun ω : PosDiagLowerTriangular n × Matrix (Fin (p - n)) (Fin n) ℝ ↦
      partialCholeskyFactor hnp ω.1 ω.2 := by
    refine measurable_of_matrix_entry fun i j ↦ ?_
    simp only [partialCholeskyFactor_eq_fromRows, Matrix.submatrix_apply, id_eq]
    rcases (splitEquiv hnp).symm i with i₁ | k
    · simp only [Matrix.fromRows_apply_inl]
      exact ((continuous_subtype_val.comp continuous_fst).matrix_elem i₁ j).measurable
    · simp only [Matrix.fromRows_apply_inr]; exact (continuous_snd.matrix_elem k j).measurable
  exact measurable_mk_selfAdjoint (measurable_matrix_mul hG (measurable_matrix_transpose hG)) _
private def stdMatEquiv (m k : ℕ) : (Fin k × Fin m → ℝ) ≃ᵐ Matrix (Fin m) (Fin k) ℝ :=
  (MeasurableEquiv.toLp 2 (Fin k × Fin m → ℝ)).trans (matrixVecMeasurableEquiv 2).symm
private theorem measurePreserving_stdMatEquiv (m k : ℕ) :
    MeasurePreserving (stdMatEquiv m k) (Measure.pi fun _ : Fin k × Fin m ↦ gaussianReal 0 1)
      (matrixNormalMeasure (0 : Matrix (Fin m) (Fin k) ℝ) 1 1) := by
  let μ := Measure.pi fun _ : Fin k × Fin m ↦ (gaussianReal 0 1 : Measure ℝ)
  rw [matrixNormalMeasure_of_posSemidef 0 Matrix.PosSemidef.one Matrix.PosSemidef.one,
    Matrix.one_kronecker_one, Matrix.vec_zero, WithLp.toLp_zero,
    multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
  exact ((matrixVecMeasurableEquiv 2).symm.measurable.measurePreserving
    (μ.map (WithLp.toLp 2))).comp
    ((MeasurableEquiv.toLp 2 (Fin k × Fin m → ℝ)).measurable.measurePreserving μ)
private theorem wishartGramMeasure_one_eq_map_matrixNormal (n p : ℕ) :
    wishartGramMeasure n (1 : Matrix (Fin p) (Fin p) ℝ) =
      (matrixNormalMeasure (0 : Matrix (Fin p) (Fin n) ℝ) 1 1).map
        (selfAdjointGram (m := p) (k := n)) := by
  classical
  rw [wishartGramMeasure_eq_map_pi]
  simp_rw [multivariateGaussian_one_eq_map_pi, WithLp.ofLp_zero, Pi.zero_apply]
  rw [← Measure.pi_map_pi (fun _ : Fin n ↦ (by fun_prop :
    AEMeasurable (WithLp.toLp 2) (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)))]
  rw [Measure.map_map measurable_wishartGram (by fun_prop),
    ← (measurePreserving_stdMatEquiv p n).map_eq,
    Measure.map_map (measurable_selfAdjointGram p n) (MeasurableEquiv.measurable _)]
  have hc := TauCeti.measurePreserving_piCurry
    (fun _ : Fin n ↦ fun _ : Fin p ↦ (gaussianReal 0 1 : Measure ℝ))
  let e : Fin n × Fin p ≃ (Σ _ : Fin n, Fin p) := (Equiv.sigmaEquivProd (Fin n) (Fin p)).symm
  have hp := measurePreserving_piCongrLeft
    (fun _ : (Σ _ : Fin n, Fin p) ↦ (gaussianReal 0 1 : Measure ℝ)) e
  rw [← (hc.comp hp).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext z; apply Subtype.ext; ext i j
  simp only [Function.comp_apply, selfAdjointGram, coe_wishartGram, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, stdMatEquiv,
    MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp, MeasurableEquiv.coe_piCurry,
    Sigma.curry, matrixVecMeasurableEquiv_symm_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (Σ _ : Fin n, Fin p) ↦ ℝ) e z (r, i)
  have h2 := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (Σ _ : Fin n, Fin p) ↦ ℝ) e z (r, j)
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e) z (e (r, i)) *
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e) z (e (r, j)) = z (r, i) * z (r, j)
  exact congrArg₂ (· * ·) h1 h2
private def splitRowsMatrix {n p : ℕ} (hnp : n ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin (p - n)) (Fin n) ℝ :=
  (Z.submatrix (Fin.castLE hnp) id, Z.submatrix (fun k : Fin (p - n) ↦ ⟨n + k.1, by omega⟩) id)
private def joinRowsMatrix {n p : ℕ} (hnp : n ≤ p)
    (q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin (p - n)) (Fin n) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (Matrix.fromRows q.1 q.2).submatrix (splitEquiv hnp).symm id
private theorem joinRowsMatrix_splitRowsMatrix {n p : ℕ} (hnp : n ≤ p)
    (Z : Matrix (Fin p) (Fin n) ℝ) :
    joinRowsMatrix hnp (splitRowsMatrix hnp Z) = Z := by
  ext i j; simp only [joinRowsMatrix, splitRowsMatrix, Matrix.submatrix_apply, id_eq]
  rcases h : (splitEquiv hnp).symm i with i₁ | k
  · have hi : i = Fin.castLE hnp i₁ := by simpa using (Equiv.symm_apply_eq _).mp h
    simp [hi]
  · have hi : i = ⟨n + k.1, by omega⟩ := by simpa using (Equiv.symm_apply_eq _).mp h
    simp [hi]
private theorem map_splitRowsMatrix_matrixNormal {n p : ℕ} (hnp : n ≤ p) :
    (matrixNormalMeasure (0 : Matrix (Fin p) (Fin n) ℝ) 1 1).map (splitRowsMatrix hnp) =
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin n) ℝ) 1 1).prod
        (matrixNormalMeasure (0 : Matrix (Fin (p - n)) (Fin n) ℝ) 1 1) := by
  classical
  have hmp_p := (measurePreserving_stdMatEquiv p n).symm (stdMatEquiv p n)
  let e_idx := (Equiv.prodSumDistrib (Fin n) (Fin n) (Fin (p - n))).symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin n)) (splitEquiv hnp))
  let μsum : (Fin n × Fin n) ⊕ (Fin n × Fin (p - n)) → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hmp_reidx := (measurePreserving_piCongrLeft
    (fun _ : Fin n × Fin p ↦ (gaussianReal 0 1 : Measure ℝ)) e_idx).symm
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_idx)
  have hmp_split := MeasureTheory.measurePreserving_sumPiEquivProdPi μsum
  have hcomp_mp := ((measurePreserving_stdMatEquiv n n).prod
    (measurePreserving_stdMatEquiv (p - n) n)).comp (hmp_split.comp (hmp_reidx.comp hmp_p))
  rw [← hcomp_mp.map_eq]; congr 1; funext Z
  ext i j <;>
    simp only [Function.comp_apply, Prod.map_apply, splitRowsMatrix, Matrix.submatrix_apply, id_eq,
      stdMatEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply,
      matrixVecMeasurableEquiv_symm_apply]
  · change Z (Fin.castLE hnp i) j = ((MeasurableEquiv.toLp 2 (Fin n × Fin p → ℝ)).trans
        (matrixVecMeasurableEquiv 2).symm).symm Z (e_idx (Sum.inl (j, i)))
    simp [e_idx, MeasurableEquiv.trans_symm, matrixVecMeasurableEquiv_apply, Matrix.vec]
  · change Z ⟨n + i.1, _⟩ j = ((MeasurableEquiv.toLp 2 (Fin n × Fin p → ℝ)).trans
        (matrixVecMeasurableEquiv 2).symm).symm Z (e_idx (Sum.inr (j, i)))
    simp [e_idx, MeasurableEquiv.trans_symm, matrixVecMeasurableEquiv_apply, Matrix.vec]
private theorem gram_posDef_of_det_ne_zero {n : ℕ} {Z₁ : Matrix (Fin n) (Fin n) ℝ}
    (hdet : Z₁.det ≠ 0) : (Z₁ * Z₁ᵀ).PosDef := by
  have hinj := Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det Z₁).mpr (isUnit_iff_ne_zero.mpr hdet))
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self Z₁ hinj
private def squareCholeskyFactor {n : ℕ} (Z₁ : Matrix (Fin n) (Fin n) ℝ) :
    PosDiagLowerTriangular n := by
  classical
  exact if hdet : Z₁.det ≠ 0 then cholesky ⟨selfAdjointGram Z₁, gram_posDef_of_det_ne_zero hdet⟩
  else identityPosDiagLower n
private theorem measurable_squareCholeskyFactor (n : ℕ) : Measurable (@squareCholeskyFactor n) := by
  classical
  refine Measurable.dite (f := fun Z₁ : {Z₁ : Matrix (Fin n) (Fin n) ℝ | Z₁.det ≠ 0} ↦
      cholesky ⟨selfAdjointGram Z₁.1, gram_posDef_of_det_ne_zero Z₁.2⟩)
    (g := fun _ ↦ identityPosDiagLower n) ?_ measurable_const
    ((isOpen_ne (X := ℝ)).preimage
      (continuous_id (X := Matrix (Fin n) (Fin n) ℝ)).matrix_det).measurableSet
  exact measurable_cholesky.comp
    ((measurable_selfAdjointGram n n).comp continuous_subtype_val.measurable).subtype_mk
private def squareOrthogonalFactor {n : ℕ} (Z₁ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (squareCholeskyFactor Z₁).1⁻¹ * Z₁
private theorem squareCholeskyFactor_mul_orthogonal {n : ℕ} (Z₁ : Matrix (Fin n) (Fin n) ℝ) :
    (squareCholeskyFactor Z₁).1 * squareOrthogonalFactor Z₁ = Z₁ := by
  rw [squareOrthogonalFactor, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (posDiagLower_isUnit_det _), Matrix.one_mul]
private theorem squareOrthogonalFactor_mul_transpose {n : ℕ} {Z₁ : Matrix (Fin n) (Fin n) ℝ}
    (hdet : Z₁.det ≠ 0) : squareOrthogonalFactor Z₁ * (squareOrthogonalFactor Z₁)ᵀ = 1 := by
  classical
  have hG₁₁ : squareCholeskyFactor Z₁ =
      cholesky ⟨selfAdjointGram Z₁, gram_posDef_of_det_ne_zero hdet⟩ := by
    rw [squareCholeskyFactor, dite_eq_left hdet]
  have hgram : (squareCholeskyFactor Z₁).1 * (squareCholeskyFactor Z₁).1ᵀ = Z₁ * Z₁ᵀ := by
    rw [hG₁₁]; exact cholesky_mul_transpose _
  have hunit := posDiagLower_isUnit_det (squareCholeskyFactor Z₁)
  calc squareOrthogonalFactor Z₁ * (squareOrthogonalFactor Z₁)ᵀ
      = (squareCholeskyFactor Z₁).1⁻¹ * (Z₁ * Z₁ᵀ) * ((squareCholeskyFactor Z₁).1⁻¹)ᵀ := by
        simp only [squareOrthogonalFactor, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((squareCholeskyFactor Z₁).1⁻¹ * (squareCholeskyFactor Z₁).1) *
          ((squareCholeskyFactor Z₁).1ᵀ * ((squareCholeskyFactor Z₁).1⁻¹)ᵀ) := by
        rw [← hgram]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ hunit, ← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul _ hunit, Matrix.transpose_one, Matrix.mul_one]
private theorem squareOrthogonalFactor_transpose_mul {n : ℕ} {Z₁ : Matrix (Fin n) (Fin n) ℝ}
    (hdet : Z₁.det ≠ 0) : (squareOrthogonalFactor Z₁)ᵀ * squareOrthogonalFactor Z₁ = 1 :=
  mul_eq_one_comm.mp (squareOrthogonalFactor_mul_transpose hdet)
private theorem ae_det_ne_zero_matrixNormal (n : ℕ) :
    ∀ᵐ Z₁ ∂matrixNormalMeasure (0 : Matrix (Fin n) (Fin n) ℝ) 1 1, Z₁.det ≠ 0 := by
  have hae_pd := ae_posDef_wishartGramMeasure (ν := n) (S := (1 : Matrix (Fin n) (Fin n) ℝ))
    Matrix.PosDef.one le_rfl
  rw [wishartGramMeasure_one_eq_map_matrixNormal n n] at hae_pd
  filter_upwards [ae_of_ae_map (measurable_selfAdjointGram n n).aemeasurable hae_pd] with Z₁ hZ₁
  have hpos : 0 < (Z₁ * Z₁ᵀ).det := hZ₁.det_pos
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at hpos
  exact pow_ne_zero_iff two_ne_zero |>.1 hpos.ne'
private theorem map_squareCholeskyFactor_matrixNormal (n : ℕ) :
    (matrixNormalMeasure (0 : Matrix (Fin n) (Fin n) ℝ) 1 1).map squareCholeskyFactor =
      (Measure.pi (bartlettCoordinateMeasure (p := n) n)).map (lowerTriangleToPosDiag n) := by
  classical
  let μ₁ := matrixNormalMeasure (0 : Matrix (Fin n) (Fin n) ℝ) 1 1
  have hwish : μ₁.map (selfAdjointGram (m := n) (k := n)) =
      nonsingularWishartMeasure (n : ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← wishartGramMeasure_one_eq_map_matrixNormal n n,
      wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one le_rfl]
  have hbart := map_choleskyLowerCoordinates_comap_nonsingularWishartMeasure
    (p := n) (sub_one_lt (n : ℝ))
  rw [← hwish] at hbart
  have hemb : MeasurableEmbedding
      (Subtype.val : PosDefMatrix n → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :=
    MeasurableEmbedding.subtype_coe (measurableSet_posDefMatrix n)
  let toPD : Matrix (Fin n) (Fin n) ℝ → PosDefMatrix n := fun Z₁ ↦
    if hdet : Z₁.det ≠ 0 then ⟨selfAdjointGram Z₁, gram_posDef_of_det_ne_zero hdet⟩
    else ⟨⟨1, selfAdjoint.mem_iff.2 (by simp)⟩, Matrix.PosDef.one⟩
  have htoPD_meas : Measurable toPD := by
    refine Measurable.dite (β := PosDefMatrix n)
      (f := fun Z₁ : {Z₁ : Matrix (Fin n) (Fin n) ℝ | Z₁.det ≠ 0} ↦
        ⟨selfAdjointGram Z₁.1, gram_posDef_of_det_ne_zero Z₁.2⟩)
      (g := fun _ ↦ ⟨⟨1, selfAdjoint.mem_iff.2 (by simp)⟩, Matrix.PosDef.one⟩) ?_
      measurable_const ((isOpen_ne (X := ℝ)).preimage continuous_id.matrix_det).measurableSet
    exact ((measurable_selfAdjointGram n n).comp continuous_subtype_val.measurable).subtype_mk
  have hcomap_eq : (μ₁.map (selfAdjointGram (m := n) (k := n))).comap Subtype.val =
      μ₁.map toPD := by
    ext s hs
    rw [hemb.comap_apply, Measure.map_apply (measurable_selfAdjointGram n n)
      (hemb.measurableSet_image.2 hs), Measure.map_apply htoPD_meas hs]
    refine measure_congr ?_
    filter_upwards [ae_det_ne_zero_matrixNormal n] with Z₁ hdet
    simp only [Set.mem_preimage, Set.mem_image, toPD, dite_eq_left hdet]
    refine ⟨?_, fun hZs ↦ ⟨⟨selfAdjointGram Z₁, gram_posDef_of_det_ne_zero hdet⟩, hZs, rfl⟩⟩
    rintro ⟨A, hAs, hA⟩
    have hAeq : A = ⟨selfAdjointGram Z₁, gram_posDef_of_det_ne_zero hdet⟩ := Subtype.ext hA
    simpa [hAeq] using hAs
  rw [hcomap_eq, Measure.map_map (measurable_choleskyLowerCoordinates n) htoPD_meas] at hbart
  have hmap_coord := congrArg (Measure.map (lowerTriangleToPosDiag n)) hbart
  rw [Measure.map_map (measurable_lowerTriangleToPosDiag n)
    ((measurable_choleskyLowerCoordinates n).comp htoPD_meas)] at hmap_coord
  rw [← hmap_coord]; refine Measure.map_congr ?_
  filter_upwards [ae_det_ne_zero_matrixNormal n] with Z₁ hdet
  simp only [Function.comp_apply, squareCholeskyFactor, toPD, dite_eq_left hdet]
  set A : PosDefMatrix n := ⟨selfAdjointGram Z₁, gram_posDef_of_det_ne_zero hdet⟩
  have hmem := choleskyLowerCoordinates_mem_posDiagLowerRegion n A
  apply Subtype.ext; ext i j; by_cases hji : j ≤ i
  · rw [lowerTriangleToPosDiag_apply_of_mem hmem ⟨(i, j), hji⟩, choleskyLowerCoordinates_apply]
  · rw [(lowerTriangleToPosDiag n _).2.1 (by simpa using not_le.1 hji),
      (cholesky A).2.1 (by simpa using not_le.1 hji)]

/-- **Srivastava's singular Wishart representation**: pushing `singularBartlettMeasure hnp`
forward under the partial Cholesky outer product `ω ↦ Ḡ Ḡᵀ` yields the standard singular
Wishart law `wishartGramMeasure n I_p` for every `n ≤ p` (Section 2.3). -/
theorem map_partialCholeskyGram_singularBartlettMeasure {n p : ℕ} (hnp : n ≤ p) :
    (singularBartlettMeasure hnp).map (partialCholeskyGram hnp) =
      wishartGramMeasure n (1 : Matrix (Fin p) (Fin p) ℝ) := by
  classical
  let μ₁ := matrixNormalMeasure (0 : Matrix (Fin n) (Fin n) ℝ) 1 1
  let μ₂ := matrixNormalMeasure (0 : Matrix (Fin (p - n)) (Fin n) ℝ) 1 1
  let Φ := fun (q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin (p - n)) (Fin n) ℝ) ↦
    (squareCholeskyFactor q.1, q.2 * (squareOrthogonalFactor q.1)ᵀ)
  have hΦ_meas : Measurable Φ := by
    refine Measurable.prodMk ((measurable_squareCholeskyFactor n).comp measurable_fst) ?_
    have horth : Measurable fun Z₁ : Matrix (Fin n) (Fin n) ℝ ↦ squareOrthogonalFactor Z₁ :=
      measurable_matrix_mul (measurable_matrix_inv.comp
        (continuous_subtype_val.measurable.comp (measurable_squareCholeskyFactor n))) measurable_id
    exact measurable_matrix_mul measurable_snd
      (measurable_matrix_transpose (horth.comp measurable_fst))
  have hmap_Φ : (μ₁.prod μ₂).map Φ = singularBartlettMeasure hnp := by
    have hprod_eq : (μ₁.map squareCholeskyFactor).prod μ₂ = singularBartlettMeasure hnp := by
      rw [map_squareCholeskyFactor_matrixNormal n, singularBartlettMeasure]
      have hcomm := measurePreserving_piCongrLeft
        (fun _ : Fin n × Fin (p - n) ↦ (gaussianReal 0 1 : Measure ℝ))
        (Equiv.prodComm (Fin (p - n)) (Fin n))
      have hμ₂_eq : (Measure.pi fun _ : Fin (p - n) × Fin n ↦ gaussianReal 0 1).map
          (toRectMatrix (p - n) n) = μ₂ := by
        change Measure.map (toRectMatrix (p - n) n) _ =
          matrixNormalMeasure (0 : Matrix (Fin (p - n)) (Fin n) ℝ) 1 1
        rw [← ((measurePreserving_stdMatEquiv (p - n) n).comp hcomm).map_eq]
        congr 1; funext u; ext k j
        simp only [Function.comp_apply, toRectMatrix, Matrix.of_apply, stdMatEquiv,
          MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
          matrixVecMeasurableEquiv_symm_apply]; rfl
      rw [← hμ₂_eq, Measure.map_prod_map _ _ (measurable_lowerTriangleToPosDiag n)
        (measurable_toRectMatrix (p - n) n)]
    rw [← hprod_eq]
    have _ : IsProbabilityMeasure ((μ₁.prod μ₂).map Φ) :=
      ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hΦ_meas (hs.prod ht), Measure.prod_apply (hΦ_meas (hs.prod ht)),
      Measure.map_apply (measurable_squareCholeskyFactor n) hs, mul_comm,
      ← lintegral_indicator_const (measurable_squareCholeskyFactor n hs) (μ₂ t)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_det_ne_zero_matrixNormal n] with Z₁ hdet
    have horth_inv : (μ₂.map fun Z₂ ↦ Z₂ * (squareOrthogonalFactor Z₁)ᵀ) = μ₂ := by
      have h := map_mul_mul_add_matrixNormalMeasure
        (0 : Matrix (Fin (p - n)) (Fin n) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one
        (1 : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) (squareOrthogonalFactor Z₁)ᵀ 0
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.one_mul, Matrix.mul_one,
        Matrix.transpose_one, Matrix.transpose_transpose] at h
      rwa [squareOrthogonalFactor_mul_transpose hdet] at h
    have hmeas_slice : Measurable fun Z₂ : Matrix (Fin (p - n)) (Fin n) ℝ ↦
        Z₂ * (squareOrthogonalFactor Z₁)ᵀ := (continuous_id.matrix_mul continuous_const).measurable
    by_cases hZ₁s : squareCholeskyFactor Z₁ ∈ s
    · have hpre : Prod.mk Z₁ ⁻¹' (Φ ⁻¹' (s ×ˢ t)) =
          (fun Z₂ ↦ Z₂ * (squareOrthogonalFactor Z₁)ᵀ) ⁻¹' t := by ext Z₂; simp [Φ, hZ₁s]
      rw [hpre, ← Measure.map_apply hmeas_slice ht, horth_inv,
        Set.indicator_of_mem (show Z₁ ∈ squareCholeskyFactor ⁻¹' s from hZ₁s)]
    · have hpre : Prod.mk Z₁ ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = ∅ := by ext Z₂; simp [Φ, hZ₁s]
      rw [hpre, measure_empty,
        Set.indicator_of_notMem (show Z₁ ∉ squareCholeskyFactor ⁻¹' s from hZ₁s)]
  have hsplit_meas : Measurable (splitRowsMatrix hnp) := by unfold splitRowsMatrix; fun_prop
  have hrhs : (matrixNormalMeasure (0 : Matrix (Fin p) (Fin n) ℝ) 1 1).map
      (selfAdjointGram (m := p) (k := n)) =
    (μ₁.prod μ₂).map ((selfAdjointGram (m := p) (k := n)) ∘ joinRowsMatrix hnp) := by
    have hcomp_fn : (selfAdjointGram (m := p) (k := n)) =
        ((selfAdjointGram (m := p) (k := n)) ∘ joinRowsMatrix hnp) ∘ splitRowsMatrix hnp := by
      funext Z; simp [joinRowsMatrix_splitRowsMatrix]
    have hjoin_meas : Measurable ((selfAdjointGram (m := p) (k := n)) ∘ joinRowsMatrix hnp) := by
      refine (measurable_selfAdjointGram p n).comp (measurable_of_matrix_entry fun i j ↦ ?_)
      simp only [joinRowsMatrix, Matrix.submatrix_apply, id_eq]
      rcases (splitEquiv hnp).symm i with i₁ | k
      · simp only [Matrix.fromRows_apply_inl]
        exact ((measurable_pi_apply j).comp ((measurable_pi_apply i₁).comp measurable_fst))
      · simp only [Matrix.fromRows_apply_inr]
        exact ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd))
    conv_lhs => rw [hcomp_fn]
    rw [← Measure.map_map hjoin_meas hsplit_meas, map_splitRowsMatrix_matrixNormal hnp]
  rw [← hmap_Φ, Measure.map_map (measurable_partialCholeskyGram hnp) hΦ_meas,
    wishartGramMeasure_one_eq_map_matrixNormal n p, hrhs]
  refine Measure.map_congr ?_
  have hae_pair : ∀ᵐ q ∂(μ₁.prod μ₂), q.1.det ≠ 0 := by
    rw [ae_iff]
    have hpre : {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin (p - n)) (Fin n) ℝ |
        ¬ q.1.det ≠ 0} = {Z₁ | ¬ Z₁.det ≠ 0} ×ˢ Set.univ := by ext q; simp
    rw [hpre, Measure.prod_prod, (ae_iff.1 (ae_det_ne_zero_matrixNormal n)), zero_mul]
  filter_upwards [hae_pair] with q hdet
  simp only [Function.comp_apply]; apply Subtype.ext; rw [coe_partialCholeskyGram]
  have hG_eq : partialCholeskyFactor hnp (Φ q).1 (Φ q).2 =
      joinRowsMatrix hnp q * (squareOrthogonalFactor q.1)ᵀ := by
    rw [partialCholeskyFactor_eq_fromRows]; ext i j
    simp only [joinRowsMatrix, Φ, Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
    rcases (splitEquiv hnp).symm i with i₁ | k
    · simp only [Matrix.fromRows_apply_inl]
      have hmul1 : q.1 * (squareOrthogonalFactor q.1)ᵀ = (squareCholeskyFactor q.1).1 := by
        have hgram : (squareCholeskyFactor q.1).1 * (squareCholeskyFactor q.1).1ᵀ = q.1 * q.1ᵀ := by
          have hG : squareCholeskyFactor q.1 =
              cholesky ⟨selfAdjointGram q.1, gram_posDef_of_det_ne_zero hdet⟩ := by
            rw [squareCholeskyFactor, dite_eq_left hdet]
          rw [hG]; exact cholesky_mul_transpose _
        calc q.1 * (squareOrthogonalFactor q.1)ᵀ
            = (q.1 * q.1ᵀ) * ((squareCholeskyFactor q.1).1⁻¹)ᵀ := by
              simp only [squareOrthogonalFactor, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (squareCholeskyFactor q.1).1 *
                ((squareCholeskyFactor q.1).1ᵀ * ((squareCholeskyFactor q.1).1⁻¹)ᵀ) := by
              rw [← hgram]; simp only [Matrix.mul_assoc]
          _ = (squareCholeskyFactor q.1).1 := by
              rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (posDiagLower_isUnit_det _),
                Matrix.transpose_one, Matrix.mul_one]
      have hentry := congrFun (congrFun hmul1 i₁) j
      simp only [Matrix.mul_apply] at hentry; exact hentry.symm
    · simp only [Matrix.fromRows_apply_inr, Matrix.mul_apply]
  rw [hG_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc joinRowsMatrix hnp q * (squareOrthogonalFactor q.1)ᵀ *
        (squareOrthogonalFactor q.1 * (joinRowsMatrix hnp q)ᵀ)
      = joinRowsMatrix hnp q * ((squareOrthogonalFactor q.1)ᵀ * squareOrthogonalFactor q.1) *
          (joinRowsMatrix hnp q)ᵀ := by simp only [Matrix.mul_assoc]
    _ = joinRowsMatrix hnp q * (joinRowsMatrix hnp q)ᵀ := by
        rw [squareOrthogonalFactor_transpose_mul hdet, Matrix.mul_one]

end SingularBartlett

/-! ### 3. Stein's Loss Evaluated at `G = L Ḡ` (Equation (13)) -/

section SteinLossCongruence

/-- **Stein's loss under `G = L Ḡ`**: when the sample partial Cholesky factor `G = [G₁₁; G₂₁]`
factors through the population Cholesky factor `L = [L₁₁ 0; L₂₁ L₂₂]` as `G₁₁ = L₁₁ Ḡ₁₁` and
`G₂₁ = L₂₁ Ḡ₁₁ + L₂₂ Ḡ₂₁`, Stein's loss `L(G̃ D G̃ᵀ, L Lᵀ)` reduces to equation (13). -/
theorem steinLoss_augmentedCholeskyEstimator_congruence {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n) (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n)) {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (L : PosDiagLowerTriangular p) (Gbar₁₁ : PosDiagLowerTriangular n)
    (Gbar₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (hG₁₁ : G₁₁.1 = (lowerBlock₁₁ hnp L).1 * Gbar₁₁.1)
    (hG₂₁ : G₂₁ = lowerBlock₂₁ hnp L * Gbar₁₁.1 + (lowerBlock₂₂ hnp L).1 * Gbar₂₁) :
    let d₁ : Fin n → ℝ := fun j ↦ d (Fin.castLE hnp j)
    let d₂ : Fin (p - n) → ℝ := fun k ↦ d ⟨n + k.1, by omega⟩
    let Gbar := partialCholeskyFactor hnp Gbar₁₁ Gbar₂₁
    let L₂₂ := lowerBlock₂₂ hnp L
    steinLoss (augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ d) (L.1 * L.1ᵀ) =
      (Gbar * Matrix.diagonal d₁ * Gbarᵀ).trace - Real.log (Matrix.diagonal d₁).det -
        Real.log (Gbar₁₁.1 * Gbar₁₁.1ᵀ).det +
        steinLoss (Gtilde₂₂.1 * Matrix.diagonal d₂ * Gtilde₂₂.1ᵀ) (L₂₂.1 * L₂₂.1ᵀ) := by
  dsimp only; set L₁₁ := lowerBlock₁₁ hnp L; set L₂₁ := lowerBlock₂₁ hnp L
  set L₂₂ := lowerBlock₂₂ hnp L
  have hblock₁₁ : L₁₁.1⁻¹ * G₁₁.1 = Gbar₁₁.1 := by
    rw [hG₁₁, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (posDiagLower_isUnit_det L₁₁),
      Matrix.one_mul]
  have hblock₂₁ : L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1) = Gbar₂₁ := by
    have hsub : G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1 = L₂₂.1 * Gbar₂₁ := by
      rw [hG₂₁, Matrix.mul_assoc L₂₁, hblock₁₁, add_sub_cancel_left]
    rw [hsub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (posDiagLower_isUnit_det L₂₂),
      Matrix.one_mul]
  have hLG : L.1⁻¹ * partialCholeskyFactor hnp G₁₁ G₂₁ =
      partialCholeskyFactor hnp Gbar₁₁ Gbar₂₁ := by
    have h := inv_cholesky_mul_partialCholeskyFactor hnp G₁₁ G₂₁ L
    dsimp only at h; rw [h, hblock₁₁, hblock₂₁, partialCholeskyFactor_eq_fromRows]
  have hdet_block : L₁₁.1⁻¹ * G₁₁.1 * G₁₁.1ᵀ * L₁₁.1⁻¹ᵀ = Gbar₁₁.1 * Gbar₁₁.1ᵀ := by
    calc L₁₁.1⁻¹ * G₁₁.1 * G₁₁.1ᵀ * L₁₁.1⁻¹ᵀ = (L₁₁.1⁻¹ * G₁₁.1) * (L₁₁.1⁻¹ * G₁₁.1)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Gbar₁₁.1 * Gbar₁₁.1ᵀ := by rw [hblock₁₁]
  have hloss := steinLoss_augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ hd L
  dsimp only at hloss; rw [hloss, hLG, hdet_block]

end SteinLossCongruence

/-! ### 4. Expected Trace, Expected Log-Determinant, and Stein's Risk (Equations (14)–(16)) -/

section RiskExpectations
private theorem trace_partialCholesky_diag_eq_sum {n p : ℕ} (hnp : n ≤ p)
    (Gbar₁₁ : PosDiagLowerTriangular n) (Gbar₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (d₁ : Fin n → ℝ) :
    (partialCholeskyFactor hnp Gbar₁₁ Gbar₂₁ * Matrix.diagonal d₁ *
        (partialCholeskyFactor hnp Gbar₁₁ Gbar₂₁)ᵀ).trace =
      ∑ j : Fin n, d₁ j * (Gbar₁₁.1 j j ^ 2 +
        (∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁), Gbar₁₁.1 i₁ j ^ 2) +
        ∑ k : Fin (p - n), Gbar₂₁ k j ^ 2) := by
  set Gbar := partialCholeskyFactor hnp Gbar₁₁ Gbar₂₁
  have htr : (Gbar * Matrix.diagonal d₁ * Gbarᵀ).trace =
      ∑ j : Fin n, d₁ j * ∑ i : Fin p, Gbar i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum, sq]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [htr]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [← Equiv.sum_comp (splitEquiv hnp) fun i ↦ Gbar i j ^ 2, Fintype.sum_sum_type]
  have hinl : ∑ i₁ : Fin n, Gbar (splitEquiv hnp (Sum.inl i₁)) j ^ 2 = Gbar₁₁.1 j j ^ 2 +
        ∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁), Gbar₁₁.1 i₁ j ^ 2 := by
    have hsplit : ∑ i₁ : Fin n, Gbar₁₁.1 i₁ j ^ 2 =
        (∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j = i₁), Gbar₁₁.1 i₁ j ^ 2) +
          (∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁), Gbar₁₁.1 i₁ j ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i₁ : Fin n ↦ j ≤ i₁)]
      have hzero :
          ∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ ¬ j ≤ i₁), Gbar₁₁.1 i₁ j ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i₁ hi₁ ↦ ?_
        rw [Gbar₁₁.2.1 (OrderDual.toDual_lt_toDual.2 (not_le.1 (Finset.mem_filter.1 hi₁).2)),
          sq, zero_mul]
      rw [hzero, add_zero, ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun i₁ : Fin n ↦ j ≤ i₁)) (fun i₁ : Fin n ↦ j = i₁)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨le_of_eq h, h⟩⟩
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨le_of_lt hlt, ne_of_lt hlt⟩⟩
    have hdiag_sum : ∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j = i₁), Gbar₁₁.1 i₁ j ^ 2 =
          Gbar₁₁.1 j j ^ 2 := by
      rw [Finset.sum_eq_single j]
      · intro i₁ hi₁ hne; exact absurd (Finset.mem_filter.1 hi₁).2.symm hne
      · simp
    calc ∑ i₁ : Fin n, Gbar (splitEquiv hnp (Sum.inl i₁)) j ^ 2
        = ∑ i₁ : Fin n, Gbar₁₁.1 i₁ j ^ 2 := Finset.sum_congr rfl fun i₁ _ ↦ by
            dsimp only [Gbar]; rw [splitEquiv_apply_inl, partialCholeskyFactor_apply_castLE]
      _ = Gbar₁₁.1 j j ^ 2 +
            ∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁), Gbar₁₁.1 i₁ j ^ 2 := by
          rw [hsplit, hdiag_sum]
  have hinr : ∑ k : Fin (p - n), Gbar (splitEquiv hnp (Sum.inr k)) j ^ 2 =
      ∑ k : Fin (p - n), Gbar₂₁ k j ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [Gbar]; rw [splitEquiv_apply_inr, partialCholeskyFactor_apply_add]
  rw [hinl, hinr, add_assoc]
private theorem integrable_sq_gaussianReal : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
private theorem integral_sq_gaussianReal : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
  simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, NNReal.coe_one] at hvar
  exact hvar
private abbrev BartlettOmega (n p : ℕ) :=
  PosDiagLowerTriangular n × Matrix (Fin (p - n)) (Fin n) ℝ
private theorem card_filter_fin_gt {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁)).card = n - 1 - j.1 := by
  have h : Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁) = Finset.Ioi j := by ext i₁; simp
  rw [h, Fin.card_Ioi]
private theorem hasLaw_bartlett_sub {n p : ℕ} (hnp : n ≤ p) (j i₁ : Fin n) (hij : j < i₁) :
    HasLaw (fun ω : BartlettOmega n p ↦ ω.1.1 i₁ j)
      (gaussianReal 0 1) (singularBartlettMeasure hnp) := by
  have h := (singularBartlettMeasure_coord_laws hnp).2.1 (Fin.castLE hnp i₁) j hij
  simp_rw [partialCholeskyFactor_apply_castLE] at h; exact h
private theorem hasLaw_bartlett_rect {n p : ℕ} (hnp : n ≤ p) (j : Fin n) (k : Fin (p - n)) :
    HasLaw (fun ω : BartlettOmega n p ↦ ω.2 k j)
      (gaussianReal 0 1) (singularBartlettMeasure hnp) := by
  have hij : j.1 < (⟨n + k.1, by omega⟩ : Fin p).1 := by
    simp only; have hj : j.1 < n := j.2; omega
  have h := (singularBartlettMeasure_coord_laws hnp).2.1 ⟨n + k.1, by omega⟩ j hij
  simp_rw [partialCholeskyFactor_apply_add] at h; exact h
private theorem integrable_bartlett_diag_sq {n p : ℕ} (hnp : n ≤ p) (j : Fin n) :
    Integrable (fun ω : BartlettOmega n p ↦ ω.1.1 j j ^ 2) (singularBartlettMeasure hnp) := by
  have hk : 0 < ((n - j.1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt j.2)
  have hint_chi : Integrable id (chiSquaredMeasure ((n - j.1 : ℕ) : ℝ)) :=
    ((integrable_rpow_chiSquaredMeasure_iff hk 1).2 (by linarith)).congr
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_one x)
  rw [Nat.cast_sub j.2.le] at hint_chi
  exact ((singularBartlettMeasure_coord_laws hnp).2.2 j).integrable_fun_comp hint_chi
private theorem integrable_bartlett_sub_sq {n p : ℕ} (hnp : n ≤ p) (j i₁ : Fin n) (hij : j < i₁) :
    Integrable (fun ω : BartlettOmega n p ↦ ω.1.1 i₁ j ^ 2) (singularBartlettMeasure hnp) :=
  (hasLaw_bartlett_sub hnp j i₁ hij).integrable_fun_comp integrable_sq_gaussianReal
private theorem integrable_bartlett_rect_sq {n p : ℕ} (hnp : n ≤ p) (j : Fin n) (k : Fin (p - n)) :
    Integrable (fun ω : BartlettOmega n p ↦ ω.2 k j ^ 2) (singularBartlettMeasure hnp) :=
  (hasLaw_bartlett_rect hnp j k).integrable_fun_comp integrable_sq_gaussianReal
private theorem integrable_bartlett_col_sq_sum {n p : ℕ} (hnp : n ≤ p) (j : Fin n) :
    Integrable (fun ω : BartlettOmega n p ↦ ω.1.1 j j ^ 2 +
      (∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁), ω.1.1 i₁ j ^ 2) +
      ∑ k : Fin (p - n), ω.2 k j ^ 2) (singularBartlettMeasure hnp) :=
  ((integrable_bartlett_diag_sq hnp j).add (integrable_sum_finset _ fun i₁ hi₁ ↦
    integrable_bartlett_sub_sq hnp j i₁ (Finset.mem_filter.1 hi₁).2)).add
    (integrable_sum_finset _ fun k _ ↦ integrable_bartlett_rect_sq hnp j k)
private theorem integrable_trace_partialCholeskyFactor_diag {n p : ℕ} (hnp : n ≤ p)
    (d₁ : Fin n → ℝ) :
    Integrable (fun ω ↦ (partialCholeskyFactor hnp ω.1 ω.2 * Matrix.diagonal d₁ *
        (partialCholeskyFactor hnp ω.1 ω.2)ᵀ).trace) (singularBartlettMeasure hnp) :=
  (integrable_sum_finset Finset.univ fun j _ ↦
    (integrable_bartlett_col_sq_sum hnp j).const_mul (d₁ j)).congr
    (Filter.Eventually.of_forall fun ω ↦ (trace_partialCholesky_diag_eq_sum hnp ω.1 ω.2 d₁).symm)
private lemma integral_bartlett_col_sq_sum {n p : ℕ} (hnp : n ≤ p) (j : Fin n) :
    ∫ ω : BartlettOmega n p, (ω.1.1 j j ^ 2 +
      (∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁), ω.1.1 i₁ j ^ 2) +
      ∑ k : Fin (p - n), ω.2 k j ^ 2) ∂(singularBartlettMeasure hnp) =
      ((p + n - 2 * j.1 - 1 : ℕ) : ℝ) := by
  have hi1 := integrable_bartlett_diag_sq hnp j
  have hi2 : Integrable (fun ω : BartlettOmega n p ↦
      ∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁), ω.1.1 i₁ j ^ 2)
      (singularBartlettMeasure hnp) := integrable_sum_finset _ fun i₁ hi₁ ↦
      integrable_bartlett_sub_sq hnp j i₁ (Finset.mem_filter.1 hi₁).2
  have hi3 : Integrable (fun ω : BartlettOmega n p ↦ ∑ k : Fin (p - n), ω.2 k j ^ 2)
      (singularBartlettMeasure hnp) :=
    integrable_sum_finset _ fun k _ ↦ integrable_bartlett_rect_sq hnp j k
  have hsplit : (∫ ω : BartlettOmega n p, (ω.1.1 j j ^ 2 +
        (∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁), ω.1.1 i₁ j ^ 2) +
        ∑ k : Fin (p - n), ω.2 k j ^ 2) ∂(singularBartlettMeasure hnp)) =
      (∫ ω : BartlettOmega n p, ω.1.1 j j ^ 2 ∂(singularBartlettMeasure hnp)) +
        (∫ ω : BartlettOmega n p,
          (∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁), ω.1.1 i₁ j ^ 2)
          ∂(singularBartlettMeasure hnp)) +
        (∫ ω : BartlettOmega n p, (∑ k : Fin (p - n), ω.2 k j ^ 2)
          ∂(singularBartlettMeasure hnp)) :=
    (MeasureTheory.integral_add (hi1.add hi2) hi3).trans
      (congrArg (· + _) (MeasureTheory.integral_add hi1 hi2))
  have heval_diag : ∫ ω : BartlettOmega n p, ω.1.1 j j ^ 2 ∂(singularBartlettMeasure hnp) =
        ((n - j.1 : ℕ) : ℝ) := by
    have h := ((singularBartlettMeasure_coord_laws hnp).2.2 j).integral_comp
      (f := id) aestronglyMeasurable_id
    dsimp only [Function.comp_apply, id_eq] at h
    rw [h, integral_id_chiSquaredMeasure (sub_nonneg.2 (Nat.cast_le.2 j.2.le)),
      Nat.cast_sub j.2.le]
  have heval_sub : ∫ ω : BartlettOmega n p,
        (∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁), ω.1.1 i₁ j ^ 2)
        ∂(singularBartlettMeasure hnp) = ((n - 1 - j.1 : ℕ) : ℝ) := by
    rw [integral_sum_finset _ fun i₁ hi₁ ↦
      integrable_bartlett_sub_sq hnp j i₁ (Finset.mem_filter.1 hi₁).2]
    have hterm : ∀ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n ↦ j < i₁),
        ∫ ω : BartlettOmega n p, ω.1.1 i₁ j ^ 2 ∂(singularBartlettMeasure hnp) = 1 := by
      intro i₁ hi₁
      have h := (hasLaw_bartlett_sub hnp j i₁ (Finset.mem_filter.1 hi₁).2).integral_comp
        (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      dsimp only [Function.comp_apply] at h; rw [h, integral_sq_gaussianReal]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_fin_gt j, nsmul_eq_mul, mul_one]
  have heval_rect : ∫ ω : BartlettOmega n p, (∑ k : Fin (p - n), ω.2 k j ^ 2)
        ∂(singularBartlettMeasure hnp) = ((p - n : ℕ) : ℝ) := by
    rw [integral_sum_finset Finset.univ fun k _ ↦ integrable_bartlett_rect_sq hnp j k]
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (p - n))),
        ∫ ω : BartlettOmega n p, ω.2 k j ^ 2 ∂(singularBartlettMeasure hnp) = 1 := by
      intro k _
      have h := (hasLaw_bartlett_rect hnp j k).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      dsimp only [Function.comp_apply] at h; rw [h, integral_sq_gaussianReal]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hj : j.1 < n := j.2
  have hnat : (n - j.1) + (n - 1 - j.1) + (p - n) = p + n - 2 * j.1 - 1 := by omega
  have hcast : (((n - j.1) + (n - 1 - j.1) + (p - n) : ℕ) : ℝ) =
      ((p + n - 2 * j.1 - 1 : ℕ) : ℝ) := congrArg Nat.cast hnat
  push_cast at hcast
  exact hsplit.trans ((congrArg₂ (· + ·) (congrArg₂ (· + ·) heval_diag heval_sub) heval_rect).trans
    hcast)

/-- **Expected quadratic trace under the singular Bartlett distribution (equation (14))**:
`E[tr(Ḡ D₁ Ḡᵀ)] = ∑ j, (p + n - 2j - 1) * d₁ j` (0-based `j : Fin n`). -/
theorem integral_trace_partialCholeskyFactor_diag {n p : ℕ} (hnp : n ≤ p) (d₁ : Fin n → ℝ) :
    ∫ ω, (partialCholeskyFactor hnp ω.1 ω.2 * Matrix.diagonal d₁ *
        (partialCholeskyFactor hnp ω.1 ω.2)ᵀ).trace ∂(singularBartlettMeasure hnp) =
      ∑ j : Fin n, ((p + n - 2 * j.1 - 1 : ℕ) : ℝ) * d₁ j := by
  refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω : BartlettOmega n p ↦
      trace_partialCholesky_diag_eq_sum hnp ω.1 ω.2 d₁)).trans ?_
  rw [integral_sum_finset Finset.univ fun j _ ↦
    (integrable_bartlett_col_sq_sum hnp j).const_mul (d₁ j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_bartlett_col_sq_sum hnp j, mul_comm]

/-- For every strictly positive degrees-of-freedom parameter `k > 0`, `Real.log` is integrable
with respect to `chiSquaredMeasure k`. -/
theorem integrable_log_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    Integrable Real.log (chiSquaredMeasure k) := by
  let q : ℝ := k / 4; have hq : 0 < q := by positivity
  have h1 := (integrable_rpow_chiSquaredMeasure_iff hk 1).2 (by linarith : -(k / 2) < (1 : ℝ))
  have h2 := (integrable_rpow_chiSquaredMeasure_iff hk (-q)).2 (by dsimp [q]; linarith)
  refine (h1.add (h2.const_mul q⁻¹)).mono' Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [ae_pos_chiSquaredMeasure hk] with x hx
  simp only [Real.norm_eq_abs, Pi.add_apply, Real.rpow_one]
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]
    have hlog_le := (Real.log_le_sub_one_of_pos hx).trans (by linarith : x - 1 ≤ x)
    have hnn : 0 ≤ q⁻¹ * x ^ (-q) := by positivity
    linarith
  · rw [abs_of_nonpos (Real.log_nonpos hx.le hx1.le), ← Real.log_inv]
    have hxinv : 0 < x⁻¹ := inv_pos.mpr hx
    have hinv_eq : (x⁻¹) ^ q = x ^ (-q) := by rw [Real.inv_rpow hx.le q, Real.rpow_neg hx.le q]
    have hbound : q * Real.log (x⁻¹) ≤ x ^ (-q) := by
      rw [← Real.log_rpow hxinv q, hinv_eq]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-q))).trans
        (sub_le_self _ zero_le_one)
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hq.le)
    rw [inv_mul_cancel_left₀ hq.ne'] at hmul; linarith

/-- Expected log-chi-squared value `E[log χ²_k]` for degrees of freedom `k`. -/
def logChiSqExpectation (k : ℝ) : ℝ := ∫ x, Real.log x ∂(chiSquaredMeasure k)

/-- Definitional unfolding of `logChiSqExpectation`. -/
theorem logChiSqExpectation_def (k : ℝ) :
    logChiSqExpectation k = ∫ x, Real.log x ∂(chiSquaredMeasure k) := by rw [logChiSqExpectation]
private theorem log_det_posDiag_mul_transpose {n : ℕ} (G₁₁ : PosDiagLowerTriangular n) :
    Real.log (G₁₁.1 * G₁₁.1ᵀ).det = ∑ j : Fin n, Real.log (G₁₁.1 j j ^ 2) := by
  have hdet : (G₁₁.1 * G₁₁.1ᵀ).det = ∏ j : Fin n, G₁₁.1 j j ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular G₁₁.1 G₁₁.2.1,
      ← sq, Finset.prod_pow]
  rw [hdet, Real.log_prod fun j _ ↦ (sq_pos_of_pos (G₁₁.2.2 j)).ne']
private theorem integrable_log_bartlett_diag {n p : ℕ} (hnp : n ≤ p) (j : Fin n) :
    Integrable (fun ω : BartlettOmega n p ↦ Real.log (ω.1.1 j j ^ 2))
      (singularBartlettMeasure hnp) := by
  have hk : 0 < (n : ℝ) - j.1 := by
    rw [← Nat.cast_sub j.2.le]; exact Nat.cast_pos.2 (Nat.sub_pos_of_lt j.2)
  exact ((singularBartlettMeasure_coord_laws hnp).2.2 j).integrable_fun_comp
    (integrable_log_chiSquaredMeasure hk)
private theorem integrable_log_det_bartlett {n p : ℕ} (hnp : n ≤ p) :
    Integrable (fun ω : BartlettOmega n p ↦ Real.log (ω.1.1 * ω.1.1ᵀ).det)
      (singularBartlettMeasure hnp) :=
  (integrable_sum_finset Finset.univ fun j _ ↦ integrable_log_bartlett_diag hnp j).congr
    (Filter.Eventually.of_forall fun ω ↦ (log_det_posDiag_mul_transpose ω.1).symm)

/-- **Expected log-determinant under the singular Bartlett distribution (equation (15))**:
`E[log det(Ḡ₁₁ Ḡ₁₁ᵀ)] = ∑ j, E[log χ²_{n - j}]` (0-based `j : Fin n`). -/
theorem integral_log_det_bartlett {n p : ℕ} (hnp : n ≤ p) :
    ∫ ω, Real.log (ω.1.1 * ω.1.1ᵀ).det ∂(singularBartlettMeasure hnp) =
      ∑ j : Fin n, logChiSqExpectation (n - j.1) := by
  have hsum_int : (∫ ω : BartlettOmega n p, ∑ j : Fin n, Real.log (ω.1.1 j j ^ 2)
          ∂(singularBartlettMeasure hnp)) =
        ∑ j : Fin n, ∫ ω : BartlettOmega n p, Real.log (ω.1.1 j j ^ 2)
          ∂(singularBartlettMeasure hnp) :=
    integral_sum_finset Finset.univ fun j _ ↦ integrable_log_bartlett_diag hnp j
  refine (MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ω : BartlettOmega n p ↦
        log_det_posDiag_mul_transpose ω.1)).trans ?_
  rw [hsum_int]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := ((singularBartlettMeasure_coord_laws hnp).2.2 j).integral_comp
    (f := Real.log) Real.measurable_log.aestronglyMeasurable
  dsimp only [Function.comp_apply] at h; rw [h, logChiSqExpectation_def]

/-- Canonical extraction of the sample partial Cholesky factor `(G₁₁, G₂₁)` from a `p × p`
sample scatter matrix `A`, using the Cholesky factor of `block₁₁ hnp A` when positive definite
and a default `(I_n, 0)` otherwise. -/
def samplePartialCholesky {n p : ℕ} (hnp : n ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) :
    PosDiagLowerTriangular n × Matrix (Fin (p - n)) (Fin n) ℝ := by
  classical
  exact if hpd : (block₁₁ hnp A).PosDef then
    let G₁₁ := cholesky ⟨⟨block₁₁ hnp A, Matrix.isHermitian_iff_isSelfAdjoint.1 hpd.1⟩, hpd⟩
    (G₁₁, block₂₁ hnp A * (G₁₁.1⁻¹)ᵀ)
  else (identityPosDiagLower n, 0)
private theorem samplePartialCholesky_of_partialCholesky {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n) (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    samplePartialCholesky hnp
        (partialCholeskyFactor hnp G₁₁ G₂₁ * (partialCholeskyFactor hnp G₁₁ G₂₁)ᵀ) =
      (G₁₁, G₂₁) := by
  classical
  set A := partialCholeskyFactor hnp G₁₁ G₂₁ * (partialCholeskyFactor hnp G₁₁ G₂₁)ᵀ
  have hA : A = assembleBlocks hnp (G₁₁.1 * G₁₁.1ᵀ) (G₁₁.1 * G₂₁ᵀ) (G₂₁ * G₁₁.1ᵀ) (G₂₁ * G₂₁ᵀ) :=
    partialCholeskyFactor_mul_transpose hnp G₁₁ G₂₁
  have hb₁₁ : block₁₁ hnp A = G₁₁.1 * G₁₁.1ᵀ := by rw [hA, block₁₁_assembleBlocks]
  have hb₂₁ : block₂₁ hnp A = G₂₁ * G₁₁.1ᵀ := by rw [hA, block₂₁_assembleBlocks]
  have hpd : (block₁₁ hnp A).PosDef := by rw [hb₁₁]; exact posDiagLower_mul_transpose_posDef G₁₁
  have hch : cholesky ⟨⟨block₁₁ hnp A, Matrix.isHermitian_iff_isSelfAdjoint.1 hpd.1⟩, hpd⟩ = G₁₁ :=
    (eq_cholesky_of_mul_transpose_self_eq _ G₁₁ hb₁₁.symm).symm
  have hg₂₁ : block₂₁ hnp A * (G₁₁.1⁻¹)ᵀ = G₂₁ := by
    rw [hb₂₁, Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul G₁₁.1 (posDiagLower_isUnit_det G₁₁), Matrix.transpose_one,
      Matrix.mul_one]
  simp only [samplePartialCholesky, dite_eq_left hpd, hch, hg₂₁]
private theorem measurableSet_posDef_matrix (n : ℕ) :
    MeasurableSet {B : Matrix (Fin n) (Fin n) ℝ | B.PosDef} := by
  have hclosed : MeasurableSet (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :
      Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have hset : (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :
        Set (Matrix (Fin n) (Fin n) ℝ)) = {M | star M = M} := by ext M; exact selfAdjoint.mem_iff
    rw [hset]; exact (isClosed_eq continuous_star continuous_id).measurableSet
  have hemb : MeasurableEmbedding
      (Subtype.val : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) →
        Matrix (Fin n) (Fin n) ℝ) := MeasurableEmbedding.subtype_coe hclosed
  have heq : {B : Matrix (Fin n) (Fin n) ℝ | B.PosDef} =
      Subtype.val '' {A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
        (A : Matrix (Fin n) (Fin n) ℝ).PosDef} := by
    ext B; simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun h ↦ ⟨selfAdjoint.mem_iff.2 ?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
    have h1 := h.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, h1]
  rw [heq]; exact hemb.measurableSet_image.2 (measurableSet_posDefMatrix n)
private theorem measurable_samplePartialCholesky {n p : ℕ} (hnp : n ≤ p) :
    Measurable (samplePartialCholesky hnp) := by
  classical
  have hb₁₁_cont : Continuous (block₁₁ hnp) := continuous_matrix fun i j ↦ by
    simp_rw [block₁₁_apply hnp]; exact continuous_apply_apply _ _
  have hb₂₁_cont : Continuous (block₂₁ hnp) := continuous_matrix fun k j ↦ by
    simp_rw [block₂₁_apply hnp]; exact continuous_apply_apply _ _
  refine Measurable.dite (f := fun A : {A : Matrix (Fin p) (Fin p) ℝ | (block₁₁ hnp A).PosDef} ↦
      let G₁₁ := cholesky ⟨⟨block₁₁ hnp A.1, Matrix.isHermitian_iff_isSelfAdjoint.1 A.2.1⟩, A.2⟩
      (G₁₁, block₂₁ hnp A.1 * (G₁₁.1⁻¹)ᵀ))
    (g := fun _ ↦ (identityPosDiagLower n, 0)) ?_ measurable_const
    ((measurableSet_posDef_matrix n).preimage hb₁₁_cont.measurable)
  have hG₁₁ : Measurable fun A : {A : Matrix (Fin p) (Fin p) ℝ | (block₁₁ hnp A).PosDef} ↦
      cholesky ⟨⟨block₁₁ hnp A.1, Matrix.isHermitian_iff_isSelfAdjoint.1 A.2.1⟩, A.2⟩ :=
    measurable_cholesky.comp
      (measurable_mk_selfAdjoint (hb₁₁_cont.comp continuous_subtype_val).measurable
        fun A ↦ Matrix.isHermitian_iff_isSelfAdjoint.1 A.2.1).subtype_mk
  exact Measurable.prodMk hG₁₁ (measurable_matrix_mul
    (hb₂₁_cont.comp continuous_subtype_val).measurable
    (measurable_matrix_transpose
      (measurable_matrix_inv.comp (continuous_subtype_val.measurable.comp hG₁₁))))

/-- Stein's risk `R(Σ̂, Σ) = E_{S ~ W_p(n, Σ)}[L(Σ̂(S), Σ)]` of a covariance estimator `Σ̂`
under the degree-`n` Gaussian-Gram Wishart law with scale `Σ` (Section 2.3). -/
def steinRisk {n p : ℕ} (Shat : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
    steinLoss (Shat (A : Matrix (Fin p) (Fin p) ℝ)) S ∂(wishartGramMeasure n S)

/-- Definitional unfolding of `steinRisk`. -/
theorem steinRisk_def {n p : ℕ} (Shat : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    steinRisk (n := n) Shat S = ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        steinLoss (Shat (A : Matrix (Fin p) (Fin p) ℝ)) S ∂(wishartGramMeasure n S) := by
  rw [steinRisk]
private def mulPosDiagLower {n : ℕ} (A B : PosDiagLowerTriangular n) : PosDiagLowerTriangular n :=
  ⟨A.1 * B.1, A.2.1.mul B.2.1, fun i ↦ by
    rw [Matrix.mul_apply_diag_of_isLowerTriangular A.2.1 B.2.1 i]
    exact mul_pos (A.2.2 i) (B.2.2 i)⟩
private theorem mul_partialCholeskyFactor {n p : ℕ} (hnp : n ≤ p) (L : PosDiagLowerTriangular p)
    (Gbar₁₁ : PosDiagLowerTriangular n) (Gbar₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    L.1 * partialCholeskyFactor hnp Gbar₁₁ Gbar₂₁ =
      partialCholeskyFactor hnp (mulPosDiagLower (lowerBlock₁₁ hnp L) Gbar₁₁)
        (lowerBlock₂₁ hnp L * Gbar₁₁.1 + (lowerBlock₂₂ hnp L).1 * Gbar₂₁) := by
  rw [eq_assembleBlocks_lowerBlocks hnp L, partialCholeskyFactor_eq_fromRows,
    partialCholeskyFactor_eq_fromRows]
  ext i c; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, mulPosDiagLower]
  refine (Fintype.sum_equiv (splitEquiv hnp) (fun s : Fin n ⊕ Fin (p - n) ↦
      assembleBlocks hnp (lowerBlock₁₁ hnp L).1 0 (lowerBlock₂₁ hnp L)
        (lowerBlock₂₂ hnp L).1 i (splitEquiv hnp s) * Matrix.fromRows Gbar₁₁.1 Gbar₂₁ s c)
    (fun j : Fin p ↦ assembleBlocks hnp (lowerBlock₁₁ hnp L).1 0 (lowerBlock₂₁ hnp L)
        (lowerBlock₂₂ hnp L).1 i j *
      Matrix.fromRows Gbar₁₁.1 Gbar₂₁ ((splitEquiv hnp).symm j) c)
    fun s ↦ by simp only [Equiv.symm_apply_apply]).symm.trans ?_
  simp only [assembleBlocks_apply, Equiv.symm_apply_apply]
  rcases (splitEquiv hnp).symm i with i₁ | k <;> simp [Fintype.sum_sum_type, Matrix.mul_apply]
private theorem steinLoss_eq_of_cholesky {p : ℕ} (Shat : Matrix (Fin p) (Fin p) ℝ)
    (L : PosDiagLowerTriangular p) :
    steinLoss Shat (L.1 * L.1ᵀ) =
      (Shat * (L.1 * L.1ᵀ)⁻¹).trace - Real.log (Shat * (L.1 * L.1ᵀ)⁻¹).det := by
  have hL_unit := posDiagLower_isUnit_det L
  have hL_inv_unit : IsUnit L.1⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact hL_unit.inv
  have hS_inv : (L.1 * L.1ᵀ)⁻¹ = (L.1⁻¹)ᵀ * L.1⁻¹ := by
    rw [Matrix.mul_inv_rev, (Matrix.transpose_nonsing_inv L.1).symm]
  have hconj : L.1⁻¹ * (L.1 * L.1ᵀ) * (L.1⁻¹)ᵀ = 1 := by
    calc L.1⁻¹ * (L.1 * L.1ᵀ) * (L.1⁻¹)ᵀ
        = (L.1⁻¹ * L.1) * (L.1ᵀ * (L.1⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul L.1 hL_unit, ← Matrix.transpose_mul,
            Matrix.nonsing_inv_mul L.1 hL_unit, Matrix.transpose_one, Matrix.mul_one]
  have htr : (L.1⁻¹ * Shat * (L.1⁻¹)ᵀ).trace = (Shat * (L.1 * L.1ᵀ)⁻¹).trace := by
    rw [Matrix.trace_mul_comm (L.1⁻¹ * Shat) (L.1⁻¹)ᵀ,
      ← Matrix.mul_assoc (L.1⁻¹)ᵀ L.1⁻¹ Shat, ← hS_inv, Matrix.trace_mul_comm]
  have hdet : (L.1⁻¹ * Shat * (L.1⁻¹)ᵀ).det = (Shat * (L.1 * L.1ᵀ)⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', hS_inv, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; ring
  rw [← steinLoss_congruence hL_inv_unit Shat (L.1 * L.1ᵀ), hconj,
    steinLoss_eq_trace_sub_log_det_one, htr, hdet]

/-- **Closed-form Stein's risk of the regularized Cholesky estimator (equation (16))**:
for `n ≤ p` and `Σ = L Lᵀ`, `R(G̃ D G̃ᵀ, Σ)` decomposes into the expected log-determinant term,
the linear trace term `∑ j, (p + n - 2j - 1) * d₁ j`, `- ∑ j, log d₁ j`, and the Schur-complement
Stein loss `L(G̃₂₂ D₂ G̃₂₂ᵀ, L₂₂ L₂₂ᵀ)` (0-based `j : Fin n`). -/
theorem steinRisk_augmentedCholeskyEstimator {n p : ℕ} (hnp : n ≤ p)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n)) {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (L : PosDiagLowerTriangular p) :
    let d₁ : Fin n → ℝ := fun j ↦ d (Fin.castLE hnp j)
    let d₂ : Fin (p - n) → ℝ := fun k ↦ d ⟨n + k.1, by omega⟩
    let L₂₂ := lowerBlock₂₂ hnp L
    steinRisk (n := n) (fun A ↦ augmentedCholeskyEstimator hnp
          (samplePartialCholesky hnp A).1 (samplePartialCholesky hnp A).2 Gtilde₂₂ d)
        (L.1 * L.1ᵀ) = -(∑ j : Fin n, logChiSqExpectation (n - j.1)) +
        (∑ j : Fin n, ((p + n - 2 * j.1 - 1 : ℕ) : ℝ) * d₁ j) - (∑ j : Fin n, Real.log (d₁ j)) +
        steinLoss (Gtilde₂₂.1 * Matrix.diagonal d₂ * Gtilde₂₂.1ᵀ) (L₂₂.1 * L₂₂.1ᵀ) := by
  dsimp only
  set d₁ : Fin n → ℝ := fun j ↦ d (Fin.castLE hnp j)
  set d₂ : Fin (p - n) → ℝ := fun k ↦ d ⟨n + k.1, by omega⟩
  set L₂₂ := lowerBlock₂₂ hnp L
  let pushMap := fun ω : BartlettOmega n p ↦
    Matrix.symmetricCongruenceLinearMap L.1 (partialCholeskyGram hnp ω)
  have hpush_meas : Measurable pushMap :=
    (LinearMap.continuous_of_finiteDimensional _).measurable.comp
      (measurable_partialCholeskyGram hnp)
  have hwish_eq : wishartGramMeasure n (L.1 * L.1ᵀ) =
      (singularBartlettMeasure hnp).map pushMap := by
    rw [← wishartGramMeasure_eq_congruence_cholesky L,
      ← map_partialCholeskyGram_singularBartlettMeasure hnp,
      Measure.map_map (LinearMap.continuous_of_finiteDimensional _).measurable
        (measurable_partialCholeskyGram hnp)]
    rfl
  let est := fun A : Matrix (Fin p) (Fin p) ℝ ↦ augmentedCholeskyEstimator hnp
    (samplePartialCholesky hnp A).1 (samplePartialCholesky hnp A).2 Gtilde₂₂ d
  change steinRisk (n := n) est (L.1 * L.1ᵀ) = _
  have haes : AEStronglyMeasurable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        steinLoss (est (A : Matrix (Fin p) (Fin p) ℝ)) (L.1 * L.1ᵀ))
      (wishartGramMeasure n (L.1 * L.1ᵀ)) := by
    refine Measurable.aestronglyMeasurable ?_
    have hval : Measurable (Subtype.val :
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → Matrix (Fin p) (Fin p) ℝ) :=
      continuous_subtype_val.measurable
    have hsp := (measurable_samplePartialCholesky hnp).comp hval
    have hGtilde : Measurable fun q : BartlettOmega n p ↦
        (augmentedCholeskyFactor hnp q.1 q.2 Gtilde₂₂).1 := by
      refine measurable_of_matrix_entry fun i j ↦ ?_
      simp only [augmentedCholeskyFactor_coe, assembleBlocks_apply]
      rcases (splitEquiv hnp).symm i with i₁ | k₁ <;>
        rcases (splitEquiv hnp).symm j with j₁ | k₂
      · exact ((continuous_subtype_val.comp continuous_fst).matrix_elem i₁ j₁).measurable
      · exact measurable_const
      · exact (continuous_snd.matrix_elem k₁ j₁).measurable
      · exact measurable_const
    have hest : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        est (A : Matrix (Fin p) (Fin p) ℝ) := by
      simp only [est, augmentedCholeskyEstimator_def]; exact measurable_matrix_mul
        (measurable_matrix_mul (hGtilde.comp hsp) (measurable_const (a := Matrix.diagonal d)))
        (measurable_matrix_transpose (hGtilde.comp hsp))
    simp_rw [steinLoss_eq_of_cholesky _ L]
    have hprod_meas := measurable_matrix_mul hest (measurable_const (a := (L.1 * L.1ᵀ)⁻¹))
    exact (continuous_id.matrix_trace.measurable.comp hprod_meas).sub
      (Real.measurable_log.comp (continuous_id.matrix_det.measurable.comp hprod_meas))
  rw [steinRisk_def, hwish_eq,
    MeasureTheory.integral_map hpush_meas.aemeasurable (hwish_eq ▸ haes)]
  let f₁ (ω : BartlettOmega n p) := (partialCholeskyFactor hnp ω.1 ω.2 * Matrix.diagonal d₁ *
    (partialCholeskyFactor hnp ω.1 ω.2)ᵀ).trace
  let f₂ (_ : BartlettOmega n p) := Real.log (Matrix.diagonal d₁).det
  let f₃ (ω : BartlettOmega n p) := Real.log (ω.1.1 * ω.1.1ᵀ).det
  let f₄ (_ : BartlettOmega n p) :=
    steinLoss (Gtilde₂₂.1 * Matrix.diagonal d₂ * Gtilde₂₂.1ᵀ) (L₂₂.1 * L₂₂.1ᵀ)
  have hpointwise : ∀ ω : BartlettOmega n p,
      steinLoss (est (pushMap ω : Matrix (Fin p) (Fin p) ℝ)) (L.1 * L.1ᵀ) =
        f₁ ω - f₂ ω - f₃ ω + f₄ ω := by
    intro ω
    set G₁₁ : PosDiagLowerTriangular n := mulPosDiagLower (lowerBlock₁₁ hnp L) ω.1
    set G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ :=
      lowerBlock₂₁ hnp L * ω.1.1 + (lowerBlock₂₂ hnp L).1 * ω.2
    have hmat_eq : (pushMap ω : Matrix (Fin p) (Fin p) ℝ) =
        partialCholeskyFactor hnp G₁₁ G₂₁ * (partialCholeskyFactor hnp G₁₁ G₂₁)ᵀ := by
      dsimp only [pushMap]
      rw [Matrix.coe_symmetricCongruenceLinearMap_apply, coe_partialCholeskyGram]
      calc L.1 * (partialCholeskyFactor hnp ω.1 ω.2 *
              (partialCholeskyFactor hnp ω.1 ω.2)ᵀ) * L.1ᵀ
          = (L.1 * partialCholeskyFactor hnp ω.1 ω.2) *
              (L.1 * partialCholeskyFactor hnp ω.1 ω.2)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = partialCholeskyFactor hnp G₁₁ G₂₁ * (partialCholeskyFactor hnp G₁₁ G₂₁)ᵀ := by
            rw [mul_partialCholeskyFactor hnp L ω.1 ω.2]
    dsimp only [est]; rw [hmat_eq, samplePartialCholesky_of_partialCholesky hnp G₁₁ G₂₁]
    exact steinLoss_augmentedCholeskyEstimator_congruence hnp G₁₁ G₂₁ Gtilde₂₂ hd L
      ω.1 ω.2 rfl rfl
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpointwise)]
  have hint₁ := integrable_trace_partialCholeskyFactor_diag hnp d₁
  have hint₂ : Integrable f₂ (singularBartlettMeasure hnp) := integrable_const _
  have hint₃ := integrable_log_det_bartlett hnp
  have hint₄ : Integrable f₄ (singularBartlettMeasure hnp) := integrable_const _
  rw [MeasureTheory.integral_add (f := fun ω ↦ f₁ ω - f₂ ω - f₃ ω) (g := f₄)
      ((hint₁.sub hint₂).sub hint₃) hint₄,
    MeasureTheory.integral_sub (f := fun ω ↦ f₁ ω - f₂ ω) (g := f₃) (hint₁.sub hint₂) hint₃,
    MeasureTheory.integral_sub (f := f₁) (g := f₂) hint₁ hint₂]
  dsimp only [f₁, f₂, f₃, f₄]
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul,
    integral_trace_partialCholeskyFactor_diag hnp d₁, integral_log_det_bartlett hnp]
  have hlog_d₁ : Real.log (Matrix.diagonal d₁).det = ∑ j : Fin n, Real.log (d₁ j) := by
    rw [Matrix.det_diagonal, Real.log_prod fun j _ ↦ (hd (Fin.castLE hnp j)).ne']
  rw [hlog_d₁]; ring

end RiskExpectations

/-! ### 5. Oracle Estimator and Global Risk Minimization -/

section OracleEstimator

/-- Oracle first-block diagonal weight `d₁,ⱼ = (p + n - 2j - 1)⁻¹` for `j : Fin n` (0-based),
minimizing Stein's risk over `D₁` (Section 2.3). -/
def oracleDiag₁ (n p : ℕ) (j : Fin n) : ℝ := ((p + n - 2 * j.1 - 1 : ℕ) : ℝ)⁻¹

/-- Definitional unfolding of `oracleDiag₁`. -/
theorem oracleDiag₁_def (n p : ℕ) (j : Fin n) :
    oracleDiag₁ n p j = ((p + n - 2 * j.1 - 1 : ℕ) : ℝ)⁻¹ := by rw [oracleDiag₁]

/-- For `n ≤ p`, every Oracle first-block weight `oracleDiag₁ n p j` is strictly positive. -/
theorem oracleDiag₁_pos {n p : ℕ} (hnp : n ≤ p) (j : Fin n) : 0 < oracleDiag₁ n p j := by
  rw [oracleDiag₁_def]; have hj : j.1 < n := j.2; exact inv_pos.mpr (Nat.cast_pos.2 (by omega))

/-- Combined Oracle diagonal weight vector `d* : Fin p → ℝ` taking values `oracleDiag₁ n p` on
the first `n` coordinates and `1` on the remaining `p - n` coordinates (Section 2.3). -/
def oracleDiag {n p : ℕ} (_hnp : n ≤ p) : Fin p → ℝ :=
  fun i ↦ if hi : i.1 < n then oracleDiag₁ n p ⟨i.1, hi⟩ else 1

/-- Definitional unfolding of `oracleDiag`. -/
theorem oracleDiag_def {n p : ℕ} (hnp : n ≤ p) :
    oracleDiag hnp = fun i ↦ if hi : i.1 < n then oracleDiag₁ n p ⟨i.1, hi⟩ else 1 :=
  funext fun i ↦ by rw [oracleDiag]

@[simp]
theorem oracleDiag_apply_castLE {n p : ℕ} (hnp : n ≤ p) (j : Fin n) :
    oracleDiag hnp (Fin.castLE hnp j) = oracleDiag₁ n p j := by simp [oracleDiag_def, j.2]

@[simp]
theorem oracleDiag_apply_add {n p : ℕ} (hnp : n ≤ p) (k : Fin (p - n)) (hk : n + k.1 < p) :
    oracleDiag hnp ⟨n + k.1, hk⟩ = 1 := by simp [oracleDiag_def]

/-- For `n ≤ p`, every entry of `oracleDiag hnp` is strictly positive. -/
theorem oracleDiag_pos {n p : ℕ} (hnp : n ≤ p) (i : Fin p) : 0 < oracleDiag hnp i := by
  rw [oracleDiag_def]; by_cases hi : i.1 < n
  · simpa [hi] using oracleDiag₁_pos hnp ⟨i.1, hi⟩
  · simp [hi]
private lemma posDef_mul_diagonal_transpose {m : ℕ} (G : PosDiagLowerTriangular m)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) : (G.1 * Matrix.diagonal d * G.1ᵀ).PosDef := by
  have hU : IsUnit G.1 := (Matrix.isUnit_iff_isUnit_det G.1).mpr (posDiagLower_isUnit_det G)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hd).mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hU)
private lemma oracle_scalar_stein_nonneg {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 ≤ (c * x - Real.log x) - (c * c⁻¹ - Real.log c⁻¹) := by
  have hlog_bound := Real.log_le_sub_one_of_pos (mul_pos hc hx)
  rw [Real.log_mul hc.ne' hx.ne'] at hlog_bound
  rw [mul_inv_cancel₀ hc.ne', Real.log_inv]; linarith
private lemma oracle_scalar_stein_eq_zero_iff {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    (c * x - Real.log x) - (c * c⁻¹ - Real.log c⁻¹) = 0 ↔ x = c⁻¹ := by
  have hcx : 0 < c * x := mul_pos hc hx
  rw [mul_inv_cancel₀ hc.ne', Real.log_inv]
  have hid : (c * x - Real.log x) - (1 - -Real.log c) = (c * x - 1) - Real.log (c * x) := by
    rw [Real.log_mul hc.ne' hx.ne']; ring
  rw [hid, sub_eq_zero]
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rw [mul_inv_cancel₀ hc.ne', Real.log_one, sub_self]⟩
  by_contra hne
  have hcx_ne : c * x ≠ 1 := fun h1 ↦ hne (eq_inv_of_mul_eq_one_right h1)
  have hexp := Real.add_one_lt_exp (sub_ne_zero.mpr hcx_ne)
  rw [sub_add_cancel] at hexp
  have hlt := Real.log_lt_log hcx hexp
  rw [Real.log_exp] at hlt; linarith
private lemma steinRisk_sub_oracle_eq {n p : ℕ} (hnp : n ≤ p)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n)) {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (L : PosDiagLowerTriangular p) :
    let d₁ : Fin n → ℝ := fun j ↦ d (Fin.castLE hnp j)
    let d₂ : Fin (p - n) → ℝ := fun k ↦ d ⟨n + k.1, by omega⟩
    let d₁Opt : Fin n → ℝ := oracleDiag₁ n p
    let L₂₂ := lowerBlock₂₂ hnp L
    let c : Fin n → ℝ := fun j ↦ ((p + n - 2 * j.1 - 1 : ℕ) : ℝ)
    steinRisk (n := n) (fun A ↦ augmentedCholeskyEstimator hnp
          (samplePartialCholesky hnp A).1 (samplePartialCholesky hnp A).2 Gtilde₂₂ d)
        (L.1 * L.1ᵀ) - steinRisk (n := n) (fun A ↦ augmentedCholeskyEstimator hnp
          (samplePartialCholesky hnp A).1 (samplePartialCholesky hnp A).2
          (lowerBlock₂₂ hnp L) (oracleDiag hnp))
        (L.1 * L.1ᵀ) =
      (∑ j : Fin n, ((c j * d₁ j - Real.log (d₁ j)) - (c j * d₁Opt j - Real.log (d₁Opt j)))) +
        (steinLoss (Gtilde₂₂.1 * Matrix.diagonal d₂ * Gtilde₂₂.1ᵀ) (L₂₂.1 * L₂₂.1ᵀ) -
          ((p - n : ℕ) : ℝ)) := by
  dsimp only
  have hL₂₂_pd := posDiagLower_mul_transpose_posDef (lowerBlock₂₂ hnp L)
  have hrisk₁ := steinRisk_augmentedCholeskyEstimator hnp Gtilde₂₂ hd L
  have hrisk₂ :=
    steinRisk_augmentedCholeskyEstimator hnp (lowerBlock₂₂ hnp L) (oracleDiag_pos hnp) L
  have hopt_tail : steinLoss ((lowerBlock₂₂ hnp L).1 * Matrix.diagonal (fun k : Fin (p - n) ↦
          oracleDiag hnp ⟨n + k.1, by omega⟩) * (lowerBlock₂₂ hnp L).1ᵀ)
        ((lowerBlock₂₂ hnp L).1 * (lowerBlock₂₂ hnp L).1ᵀ) = ((p - n : ℕ) : ℝ) := by
    have hdiag1 : Matrix.diagonal (fun k : Fin (p - n) ↦
        oracleDiag hnp ⟨n + k.1, by omega⟩) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [hdiag1, Matrix.mul_one, (steinLoss_eq_card_iff hL₂₂_pd hL₂₂_pd).mpr rfl]
  dsimp only at hrisk₁ hrisk₂; simp_rw [oracleDiag_apply_castLE] at hrisk₂
  rw [hrisk₁, hrisk₂, hopt_tail]; simp only [Finset.sum_sub_distrib]; ring

/-- **Oracle global risk optimality bound**: for any `n ≤ p`, population covariance
`Σ = L Lᵀ`, positive diagonal vector `d : Fin p → ℝ`, and `G̃₂₂ : PosDiagLowerTriangular (p - n)`,
Stein's risk `R(G̃ D G̃ᵀ, Σ)` is minimized by setting `d₁,ⱼ = (p + n - 2j - 1)⁻¹` and
`(G̃₂₂, d₂) = (L₂₂, 1)` (Section 2.3). -/
theorem steinRisk_oracle_le {n p : ℕ} (hnp : n ≤ p)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n)) {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (L : PosDiagLowerTriangular p) :
    steinRisk (n := n) (fun A ↦ augmentedCholeskyEstimator hnp
          (samplePartialCholesky hnp A).1 (samplePartialCholesky hnp A).2
          (lowerBlock₂₂ hnp L) (oracleDiag hnp))
        (L.1 * L.1ᵀ) ≤
      steinRisk (n := n) (fun A ↦ augmentedCholeskyEstimator hnp
          (samplePartialCholesky hnp A).1 (samplePartialCholesky hnp A).2 Gtilde₂₂ d)
        (L.1 * L.1ᵀ) := by
  have hdiff := steinRisk_sub_oracle_eq hnp Gtilde₂₂ hd L; dsimp only at hdiff
  simp only [oracleDiag₁_def] at hdiff
  have hsum_nn : (0 : ℝ) ≤ ∑ j : Fin n, _ := Finset.sum_nonneg fun j _ ↦
    oracle_scalar_stein_nonneg (inv_pos.mp (oracleDiag₁_pos hnp j)) (hd (Fin.castLE hnp j))
  have htail_nn : (0 : ℝ) ≤ _ := sub_nonneg.mpr (card_le_steinLoss
    (posDef_mul_diagonal_transpose Gtilde₂₂ fun k ↦ hd ⟨n + k.1, by omega⟩)
    (posDiagLower_mul_transpose_posDef (lowerBlock₂₂ hnp L)))
  linarith

/-- **Uniqueness characterization of the Oracle estimator**: equality in `steinRisk_oracle_le`
holds if and only if `d j = (p + n - 2j - 1)⁻¹` for every `j : Fin n` and
`G̃₂₂ D₂ G̃₂₂ᵀ = L₂₂ L₂₂ᵀ = Σ₂₂ - Σ₂₁ Σ₁₁⁻¹ Σ₁₂` (Section 2.3). -/
theorem steinRisk_eq_oracle_iff {n p : ℕ} (hnp : n ≤ p)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n)) {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (L : PosDiagLowerTriangular p) :
    steinRisk (n := n) (fun A ↦ augmentedCholeskyEstimator hnp
          (samplePartialCholesky hnp A).1 (samplePartialCholesky hnp A).2
          (lowerBlock₂₂ hnp L) (oracleDiag hnp))
        (L.1 * L.1ᵀ) = steinRisk (n := n) (fun A ↦ augmentedCholeskyEstimator hnp
          (samplePartialCholesky hnp A).1 (samplePartialCholesky hnp A).2 Gtilde₂₂ d)
        (L.1 * L.1ᵀ) ↔ (∀ j : Fin n, d (Fin.castLE hnp j) = oracleDiag₁ n p j) ∧
        Gtilde₂₂.1 * Matrix.diagonal (fun k : Fin (p - n) ↦ d ⟨n + k.1, by omega⟩) *
          Gtilde₂₂.1ᵀ = (lowerBlock₂₂ hnp L).1 * (lowerBlock₂₂ hnp L).1ᵀ := by
  have hL₂₂_pd := posDiagLower_mul_transpose_posDef (lowerBlock₂₂ hnp L)
  have hS₂_pd := posDef_mul_diagonal_transpose Gtilde₂₂ fun k ↦ hd ⟨n + k.1, by omega⟩
  have hdiff := steinRisk_sub_oracle_eq hnp Gtilde₂₂ hd L; dsimp only at hdiff
  simp only [oracleDiag₁_def] at hdiff
  have hterm_nn := fun j : Fin n ↦
    oracle_scalar_stein_nonneg (inv_pos.mp (oracleDiag₁_pos hnp j)) (hd (Fin.castLE hnp j))
  have hsum_nn : (0 : ℝ) ≤ ∑ j : Fin n, _ := Finset.sum_nonneg fun j _ ↦ hterm_nn j
  have htail_nn : (0 : ℝ) ≤ _ := sub_nonneg.mpr (card_le_steinLoss hS₂_pd hL₂₂_pd)
  rw [eq_comm, ← sub_eq_zero, hdiff, add_eq_zero_iff_of_nonneg hsum_nn htail_nn,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j, sub_eq_zero,
    steinLoss_eq_card_iff hS₂_pd hL₂₂_pd]
  simp only [Finset.mem_univ, forall_true_left]
  refine and_congr (forall_congr' fun j ↦ ?_) Iff.rfl
  simpa only [← oracleDiag₁_def] using
    oracle_scalar_stein_eq_zero_iff (inv_pos.mp (oracleDiag₁_pos hnp j)) (hd (Fin.castLE hnp j))

end OracleEstimator

end Papers.arxiv_2505_16302
