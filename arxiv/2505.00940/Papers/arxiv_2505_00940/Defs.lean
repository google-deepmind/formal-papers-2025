module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
public import PaperLib.Statistics.Whitening.PCAOptimality
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# StablePCA Core Definitions, Rank-`k` Projectors, Classical PCA, and Condition 1

Formalizes Sections 1.3, 2.1, and 4.1 (Condition 1) of Wang, Liu, Lei, Bach, and Guo
(`arXiv:2505.00940v3`):
1. **Trace inner product**: `traceInner` via `Matrix.Norms.Frobenius` (`⟪A, B⟫_ℝ`).
2. **Rank-`k` projectors & PCA (Equations (1)–(2))**:
   `rankKProjectors` (`Matrix.IsOrthonormalCols`), `topKDiag`, `topKProjector`, `vecReconErrorSq`,
   `expectedReconError`, `explainedVariance`, and variational equivalence.
3. **Uncentered `ψ₂` norm**: `MemSubgaussianPsi2`, `subgaussianPsi2Norm`, `HasSubgaussianMGF`.
4. **Condition 1 (Sub-Gaussian features)**: `SubgaussianSourceSamples` (`Matrix.spectralNorm`).
-/

public section

namespace Papers.arxiv_2505_00940

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix NNReal

/-! ### 1. Trace Inner Product -/

section TraceInner

open scoped Matrix.Norms.Frobenius

section
variable {ι : Type*} [Fintype ι]

/-- Trace inner product `⟨A, B⟩ = Tr(Aᵀ * B)` on square real matrices via
`Matrix.Norms.Frobenius`. -/
noncomputable abbrev traceInner (A B : Matrix ι ι ℝ) : ℝ :=
  open scoped Matrix.Norms.Frobenius in ⟪A, B⟫_ℝ

theorem traceInner_def (A B : Matrix ι ι ℝ) : traceInner A B = ⟪A, B⟫_ℝ := rfl
theorem traceInner_eq_trace_transpose_mul (A B : Matrix ι ι ℝ) :
    traceInner A B = (Aᵀ * B).trace := by
  rw [traceInner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
@[grind =] theorem traceInner_apply (A B : Matrix ι ι ℝ) :
    traceInner A B = ∑ i, ∑ j, A i j * B i j := by
  rw [traceInner_def, Matrix.frobenius_real_inner_eq_sum_mul]
theorem traceInner_comm (A B : Matrix ι ι ℝ) : traceInner A B = traceInner B A := by
  simp only [traceInner_apply, mul_comm]
theorem traceInner_zero_left (B : Matrix ι ι ℝ) : traceInner 0 B = 0 := inner_zero_left B
theorem traceInner_zero_right (A : Matrix ι ι ℝ) : traceInner A 0 = 0 := inner_zero_right A
theorem traceInner_add_left (A₁ A₂ B : Matrix ι ι ℝ) :
    traceInner (A₁ + A₂) B = traceInner A₁ B + traceInner A₂ B := inner_add_left A₁ A₂ B
theorem traceInner_add_right (A B₁ B₂ : Matrix ι ι ℝ) :
    traceInner A (B₁ + B₂) = traceInner A B₁ + traceInner A B₂ := inner_add_right A B₁ B₂
theorem traceInner_smul_left (c : ℝ) (A B : Matrix ι ι ℝ) :
    traceInner (c • A) B = c * traceInner A B := by
  rw [traceInner_def, traceInner_def, Matrix.frobenius_inner_smul_left, conj_trivial]
theorem traceInner_smul_right (c : ℝ) (A B : Matrix ι ι ℝ) :
    traceInner A (c • B) = c * traceInner A B := by
  rw [traceInner_comm, traceInner_smul_left, traceInner_comm]
theorem traceInner_neg_left (A B : Matrix ι ι ℝ) :
    traceInner (-A) B = -traceInner A B := inner_neg_left A B
theorem traceInner_neg_right (A B : Matrix ι ι ℝ) :
    traceInner A (-B) = -traceInner A B := inner_neg_right A B
theorem traceInner_sub_left (A₁ A₂ B : Matrix ι ι ℝ) :
    traceInner (A₁ - A₂) B = traceInner A₁ B - traceInner A₂ B := inner_sub_left A₁ A₂ B
theorem traceInner_sub_right (A B₁ B₂ : Matrix ι ι ℝ) :
    traceInner A (B₁ - B₂) = traceInner A B₁ - traceInner A B₂ := inner_sub_right A B₁ B₂
theorem traceInner_eq_trace_mul_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (B : Matrix ι ι ℝ) : traceInner A B = (A * B).trace := by
  rw [traceInner_eq_trace_transpose_mul, hA.eq]
theorem traceInner_self_nonneg (A : Matrix ι ι ℝ) : 0 ≤ traceInner A A := real_inner_self_nonneg

/-- The trace inner product of two positive-semidefinite matrices is nonnegative. -/
theorem traceInner_nonneg_of_posSemidef {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ traceInner A B := by
  classical
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let lam : ι → ℝ := hA.isHermitian.eigenvalues
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.spectral_theorem
  rw [traceInner_eq_trace_mul_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) B,
    hspec, show U * Matrix.diagonal lam * Uᵀ * B = U * (Matrix.diagonal lam * Uᵀ * B) by
      simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm U (Matrix.diagonal lam * Uᵀ * B), Matrix.trace]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hdiag : (Matrix.diagonal lam * Uᵀ * B * U) k k =
      lam k * dotProduct (fun i ↦ U i k) (B *ᵥ fun j ↦ U j k) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul]; rfl
  rw [Matrix.diag_apply, hdiag]
  exact mul_nonneg (hA.eigenvalues_nonneg k)
    (by simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg (fun i ↦ U i k))

theorem abs_traceInner_le_norm_mul (A B : Matrix ι ι ℝ) :
    |traceInner A B| ≤ ‖A‖ * ‖B‖ := abs_real_inner_le_norm A B

end

theorem traceInner_sum_left {ι α : Type*} [Fintype ι] (s : Finset α)
    (f : α → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) :
    traceInner (∑ a ∈ s, f a) B = ∑ a ∈ s, traceInner (f a) B := sum_inner s f B
theorem traceInner_sum_right {ι α : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (s : Finset α) (f : α → Matrix ι ι ℝ) :
    traceInner A (∑ a ∈ s, f a) = ∑ a ∈ s, traceInner A (f a) := by
  rw [traceInner_comm, traceInner_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ traceInner_comm _ _

end TraceInner

/-! ### 2. Rank-`k` Projectors and Classical PCA -/

section RankKProjectorsAndClassicalPCA

/-- Rank-`k` orthogonal projectors $\mathcal{P}^k = \{V V^\top : V^\top V = I_k\}$. -/
@[expose] def rankKProjectors (d k : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {P | ∃ V : Matrix (Fin d) (Fin k) ℝ, V.IsOrthonormalCols ∧ P = V * Vᵀ}

theorem rankKProjectors_def (d k : ℕ) : rankKProjectors d k =
    {P | ∃ V : Matrix (Fin d) (Fin k) ℝ, V.IsOrthonormalCols ∧ P = V * Vᵀ} := rfl
@[simp, grind =] theorem mem_rankKProjectors_iff {d k : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} :
    P ∈ rankKProjectors d k ↔
      ∃ V : Matrix (Fin d) (Fin k) ℝ, V.IsOrthonormalCols ∧ P = V * Vᵀ := Iff.rfl
section
variable {d k : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}

theorem isSymm_of_mem_rankKProjectors (hP : P ∈ rankKProjectors d k) : P.IsSymm := by
  rcases hP with ⟨V, _, rfl⟩; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
theorem isHermitian_of_mem_rankKProjectors (hP : P ∈ rankKProjectors d k) : P.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_of_mem_rankKProjectors hP)
theorem mul_self_of_mem_rankKProjectors (hP : P ∈ rankKProjectors d k) : P * P = P := by
  rcases hP with ⟨V, hV, rfl⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mul]
theorem posSemidef_of_mem_rankKProjectors (hP : P ∈ rankKProjectors d k) : P.PosSemidef := by
  rcases hP with ⟨V, _, rfl⟩; simpa using Matrix.posSemidef_self_mul_conjTranspose V
theorem one_sub_posSemidef_of_mem_rankKProjectors (hP : P ∈ rankKProjectors d k) :
    (1 - P).PosSemidef := by
  have hsq : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      (isSymm_of_mem_rankKProjectors hP).eq, sub_mul, one_mul, mul_sub, mul_one,
      mul_self_of_mem_rankKProjectors hP, sub_self, sub_zero]
  rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
theorem trace_of_mem_rankKProjectors (hP : P ∈ rankKProjectors d k) : P.trace = (k : ℝ) := by
  rcases hP with ⟨V, hV, rfl⟩
  rw [Matrix.trace_mul_comm V Vᵀ, Matrix.isOrthonormalCols_iff.mp hV, Matrix.trace_one,
    Fintype.card_fin]
open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_sq_of_mem_rankKProjectors (hP : P ∈ rankKProjectors d k) :
    ‖P‖ ^ 2 = (k : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, ← traceInner_def P P,
    traceInner_eq_trace_mul_of_isSymm (isSymm_of_mem_rankKProjectors hP),
    mul_self_of_mem_rankKProjectors hP, trace_of_mem_rankKProjectors hP]
end

/-- Diagonal `d × d` matrix with `1` in the first `k` positions and `0` elsewhere. -/
@[expose] def topKDiag (d k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i : Fin d ↦ if (i : ℕ) < k then (1 : ℝ) else 0)
theorem topKDiag_def (d k : ℕ) : topKDiag d k =
    Matrix.diagonal (fun i : Fin d ↦ if (i : ℕ) < k then (1 : ℝ) else 0) := rfl
/-- Rank-`k` orthogonal projection onto the span of the first `k` columns of `U`. -/
@[expose] def topKProjector {d : ℕ} (k : ℕ) (U : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := U * topKDiag d k * Uᵀ
theorem topKProjector_def {d : ℕ} (k : ℕ) (U : Matrix (Fin d) (Fin d) ℝ) :
    topKProjector k U = U * topKDiag d k * Uᵀ := rfl

private def firstColsOne {d k : ℕ} (hk : k ≤ d) : Matrix (Fin d) (Fin k) ℝ :=
  fun i j ↦ if i = Fin.castLE hk j then 1 else 0

private lemma firstColsOne_isOrthonormalCols {d k : ℕ} (hk : k ≤ d) :
    (firstColsOne hk).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, firstColsOne, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castLE hk j₁)]
  · simp only [(Fin.castLE_injective hk).eq_iff, ↓reduceIte, mul_ite, mul_one, mul_zero]
  · intro i _ hi; simp only [hi, ↓reduceIte, zero_mul]
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

private lemma firstColsOne_mul_transpose {d k : ℕ} (hk : k ≤ d) :
    firstColsOne hk * (firstColsOne hk)ᵀ = topKDiag d k := by
  ext r s; simp only [Matrix.mul_apply, Matrix.transpose_apply, firstColsOne, topKDiag_def]
  by_cases hrs : r = s
  · subst hrs; simp only [Matrix.diagonal_apply_eq]
    by_cases hr : (r : ℕ) < k
    · simp only [hr, ↓reduceIte]; rw [Finset.sum_eq_single ⟨r.1, hr⟩]
      · simp only [Fin.castLE_mk, Fin.eta, ↓reduceIte, mul_one]
      · intro j _ hj; simp [show r ≠ Fin.castLE hk j from
          fun h ↦ hj (Fin.ext (congrArg Fin.val h).symm)]
      · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
    · simp only [hr, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show r ≠
        Fin.castLE hk j from fun h ↦ hr (h ▸ j.2)]
  · simp only [Matrix.diagonal_apply_ne _ hrs]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hr : r = Fin.castLE hk j
    · simp [show s ≠ Fin.castLE hk j from fun h ↦ hrs (hr.trans h.symm)]
    · simp [hr]

/-- For `k ≤ d` and orthogonal `U`, `topKProjector k U ∈ rankKProjectors d k`. -/
theorem topKProjector_mem_rankKProjectors {d k : ℕ} (hk : k ≤ d)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    topKProjector k U ∈ rankKProjectors d k := by
  let B₀ := firstColsOne hk
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  refine ⟨U * B₀, ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
      hUtU, Matrix.one_mul, Matrix.isOrthonormalCols_iff.mp (firstColsOne_isOrthonormalCols hk)]
  · rw [topKProjector_def, ← firstColsOne_mul_transpose hk, Matrix.transpose_mul]
    simp only [B₀, Matrix.mul_assoc]

/-- Every orthonormal-column matrix `V` extends to an orthogonal `U` with
`V * Vᵀ = topKProjector k U`. -/
theorem exists_orthogonal_topKProjector_of_isOrthonormalCols {d k : ℕ}
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V.IsOrthonormalCols) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin d) ℝ, V * Vᵀ = topKProjector k U := by
  have hk : k ≤ d := hV.le_of_fin; let B₀ := firstColsOne hk
  have hgram : B₀ᴴ * B₀ = Vᴴ * V := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.isOrthonormalCols_iff.mp (firstColsOne_isOrthonormalCols hk),
      Matrix.isOrthonormalCols_iff.mp hV]
  obtain ⟨U, hU⟩ := TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul.mp hgram
  refine ⟨(U : Matrix (Fin d) (Fin d) ℝ), U.2, ?_⟩
  rw [hU, Matrix.transpose_mul, topKProjector_def, ← firstColsOne_mul_transpose hk]
  simp only [B₀, Matrix.mul_assoc]

theorem mem_rankKProjectors_iff_exists_orthogonal_topKProjector {d k : ℕ} (hk : k ≤ d)
    {P : Matrix (Fin d) (Fin d) ℝ} : P ∈ rankKProjectors d k ↔
      ∃ U ∈ Matrix.orthogonalGroup (Fin d) ℝ, P = topKProjector k U :=
  ⟨fun ⟨_, hV, hP⟩ ↦ hP ▸ exists_orthogonal_topKProjector_of_isOrthonormalCols hV,
    fun ⟨_, hU, hP⟩ ↦ hP ▸ topKProjector_mem_rankKProjectors hk hU⟩

theorem rankKProjectors_nonempty_iff (d k : ℕ) : (rankKProjectors d k).Nonempty ↔ k ≤ d :=
  ⟨fun ⟨_, _, hV, _⟩ ↦ hV.le_of_fin, fun hk ↦
    ⟨firstColsOne hk * (firstColsOne hk)ᵀ, firstColsOne hk,
      firstColsOne_isOrthonormalCols hk, rfl⟩⟩

/-- Squared Euclidean reconstruction error `‖x - P x‖₂²` of projection `P` on `x`. -/
@[expose] def vecReconErrorSq {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i - (P *ᵥ x) i) ^ 2
theorem vecReconErrorSq_def {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    vecReconErrorSq P x = ∑ i : Fin d, (x i - (P *ᵥ x) i) ^ 2 := rfl

/-- Pointwise identity (`\label{eq: standardPCA alter}`): `‖x‖₂² - ‖x - P x‖₂² = ⟨x xᵀ, P⟩`. -/
theorem dotProduct_sub_vecReconErrorSq_eq_traceInner {d k : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) (x : Fin d → ℝ) :
    dotProduct x x - vecReconErrorSq P x = traceInner (Matrix.vecMulVec x x) P := by
  have hquad : dotProduct (P *ᵥ x) (P *ᵥ x) = dotProduct x (P *ᵥ x) := by
    calc dotProduct (P *ᵥ x) (P *ᵥ x) = dotProduct (x ᵥ* Pᵀ) (P *ᵥ x) := by
          rw [Matrix.vecMul_transpose]
      _ = dotProduct x (P *ᵥ x) := by
          rw [← Matrix.dotProduct_mulVec, (isSymm_of_mem_rankKProjectors hP).eq,
            Matrix.mulVec_mulVec, mul_self_of_mem_rankKProjectors hP]
  have hsum : vecReconErrorSq P x =
      dotProduct x x - 2 * dotProduct x (P *ᵥ x) + dotProduct (P *ᵥ x) (P *ᵥ x) := by
    simp only [vecReconErrorSq_def, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [dotProduct, sq, mul_assoc, ← Finset.mul_sum]
  have htr : traceInner (Matrix.vecMulVec x x) P = dotProduct x (P *ᵥ x) := by
    simp only [traceInner_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, hquad, htr]; ring

/-- Expected squared reconstruction error `Tr((I - P) Σ (I - P))`. -/
@[expose] def expectedReconError {d : ℕ} (Sigma P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ((1 - P) * Sigma * (1 - P)).trace
theorem expectedReconError_def {d : ℕ} (Sigma P : Matrix (Fin d) (Fin d) ℝ) :
    expectedReconError Sigma P = ((1 - P) * Sigma * (1 - P)).trace := rfl
/-- Explained variance `⟨Σ, P⟩` of projection matrix `P` under second-moment matrix `Σ`. -/
@[expose] noncomputable def explainedVariance {d : ℕ} (Sigma P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  traceInner Sigma P
theorem explainedVariance_def {d : ℕ} (Sigma P : Matrix (Fin d) (Fin d) ℝ) :
    explainedVariance Sigma P = traceInner Sigma P := rfl

/-- Single-source PCA duality (`\label{eq: standardPCA alter}`). -/
theorem expectedReconError_eq_trace_sub_explainedVariance {d k : ℕ}
    {Sigma P : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.IsSymm) (hP : P ∈ rankKProjectors d k) :
    expectedReconError Sigma P = Sigma.trace - explainedVariance Sigma P := by
  have h1P : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, mul_self_of_mem_rankKProjectors hP, sub_self, sub_zero]
  rw [expectedReconError_def, explainedVariance_def, traceInner_eq_trace_mul_of_isSymm hSigma]
  change ((1 - P) * Sigma * (1 - P)).trace = Sigma.trace - (Sigma * P).trace
  rw [Matrix.trace_mul_comm ((1 - P) * Sigma) (1 - P), ← Matrix.mul_assoc, h1P,
    Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_mul_comm P Sigma]

/-- Classical PCA variational equivalence (`\label{eq: standardPCA}` ↔ `\label{eq: standardPCA
alter}`). -/
theorem isMinOn_expectedReconError_iff_isMaxOn_explainedVariance {d k : ℕ}
    {Sigma P : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.IsSymm) (hP : P ∈ rankKProjectors d k) :
    IsMinOn (expectedReconError Sigma) (rankKProjectors d k) P ↔
      IsMaxOn (explainedVariance Sigma) (rankKProjectors d k) P := by
  refine ⟨fun hmin Q hQ ↦ ?_, fun hmax Q hQ ↦ ?_⟩
  · have h1 : expectedReconError Sigma P ≤ expectedReconError Sigma Q := hmin hQ
    rw [expectedReconError_eq_trace_sub_explainedVariance hSigma hP,
      expectedReconError_eq_trace_sub_explainedVariance hSigma hQ] at h1
    change explainedVariance Sigma Q ≤ explainedVariance Sigma P; linarith
  · have h1 : explainedVariance Sigma Q ≤ explainedVariance Sigma P := hmax hQ
    change expectedReconError Sigma P ≤ expectedReconError Sigma Q
    rw [expectedReconError_eq_trace_sub_explainedVariance hSigma hP,
      expectedReconError_eq_trace_sub_explainedVariance hSigma hQ]; linarith

end RankKProjectorsAndClassicalPCA

/-! ### 3. Uncentered Vershynin `ψ₂` Orlicz Norm

`MemSubgaussianPsi2` and `subgaussianPsi2Norm` formalize Vershynin's uncentered $\psi_2$-Orlicz
membership and norm via Bochner exponential integrability `∫ ω, Real.exp ((Z ω / t) ^ 2) ∂μ ≤ 2`,
together with an explicit bridge from Mathlib's `ProbabilityTheory.HasSubgaussianMGF`. -/

section SubgaussianPsi2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Uncentered Vershynin `ψ₂` Orlicz membership: `∃ t > 0, ∫ exp ((Z / t) ^ 2) ∂μ ≤ 2`. -/
@[expose] def MemSubgaussianPsi2 (Z : Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∃ t : ℝ, 0 < t ∧ Integrable (fun ω ↦ Real.exp ((Z ω / t) ^ 2)) μ ∧
    ∫ ω, Real.exp ((Z ω / t) ^ 2) ∂μ ≤ 2
/-- Uncentered Vershynin `ψ₂` Orlicz norm `‖Z‖_{ψ₂} = inf {t > 0 | ∫ exp ((Z / t)²) ∂μ ≤ 2}`. -/
@[expose] noncomputable def subgaussianPsi2Norm (Z : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ Integrable (fun ω ↦ Real.exp ((Z ω / t) ^ 2)) μ ∧
    ∫ ω, Real.exp ((Z ω / t) ^ 2) ∂μ ≤ 2}

theorem memSubgaussianPsi2_def (Z : Ω → ℝ) (μ : Measure Ω) : MemSubgaussianPsi2 Z μ =
    (∃ t : ℝ, 0 < t ∧ Integrable (fun ω ↦ Real.exp ((Z ω / t) ^ 2)) μ ∧
      ∫ ω, Real.exp ((Z ω / t) ^ 2) ∂μ ≤ 2) := rfl
theorem memSubgaussianPsi2_iff {Z : Ω → ℝ} {μ : Measure Ω} : MemSubgaussianPsi2 Z μ ↔
    ∃ t : ℝ, 0 < t ∧ Integrable (fun ω ↦ Real.exp ((Z ω / t) ^ 2)) μ ∧
      ∫ ω, Real.exp ((Z ω / t) ^ 2) ∂μ ≤ 2 := Iff.rfl
theorem subgaussianPsi2Norm_def (Z : Ω → ℝ) (μ : Measure Ω) : subgaussianPsi2Norm Z μ =
    sInf {t : ℝ | 0 < t ∧ Integrable (fun ω ↦ Real.exp ((Z ω / t) ^ 2)) μ ∧
      ∫ ω, Real.exp ((Z ω / t) ^ 2) ∂μ ≤ 2} := rfl

private lemma psi2Set_bddBelow (Z : Ω → ℝ) (μ : Measure Ω) :
    BddBelow {t : ℝ | 0 < t ∧ Integrable (fun ω ↦ Real.exp ((Z ω / t) ^ 2)) μ ∧
      ∫ ω, Real.exp ((Z ω / t) ^ 2) ∂μ ≤ 2} := ⟨0, fun _ hx ↦ hx.1.le⟩

private lemma psi2_exp_mono {Z : Ω → ℝ} {μ : Measure Ω} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂)
    (hint : Integrable (fun ω ↦ Real.exp ((Z ω / t₁) ^ 2)) μ)
    (hint_le : ∫ ω, Real.exp ((Z ω / t₁) ^ 2) ∂μ ≤ 2) :
    Integrable (fun ω ↦ Real.exp ((Z ω / t₂) ^ 2)) μ ∧
      ∫ ω, Real.exp ((Z ω / t₂) ^ 2) ∂μ ≤ 2 := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ hle
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp ((Z ω / t₂) ^ 2)) μ := by
    rw [show (fun ω ↦ Real.exp ((Z ω / t₂) ^ 2)) = (fun y : ℝ ↦ Real.exp ((t₁ / t₂) ^ 2 *
        Real.log y)) ∘ (fun ω ↦ Real.exp ((Z ω / t₁) ^ 2)) from funext fun ω ↦ by
      rw [Function.comp_apply, Real.log_exp]; congr 1; field_simp [ht₁.ne', ht₂.ne']]
    exact (Measurable.comp (by fun_prop) (by fun_prop)).aestronglyMeasurable.comp_aemeasurable
      hint.aemeasurable
  have hpt : ∀ ω, (Z ω / t₂) ^ 2 ≤ (Z ω / t₁) ^ 2 := fun ω ↦ sq_le_sq.mpr <| by
    rw [div_eq_mul_inv, div_eq_mul_inv, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht₂),
      abs_of_pos (inv_pos.mpr ht₁)]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ ht₂ ht₁).mpr hle) (abs_nonneg (Z ω))
  have hint₂ : Integrable (fun ω ↦ Real.exp ((Z ω / t₂) ^ 2)) μ := hint.mono' hmeas
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (hpt ω))
  exact ⟨hint₂, (integral_mono hint₂ hint fun ω ↦ Real.exp_le_exp.mpr (hpt ω)).trans hint_le⟩

theorem memSubgaussianPsi2_zero (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MemSubgaussianPsi2 (0 : Ω → ℝ) μ := by refine ⟨1, one_pos, ?_, ?_⟩ <;> simp

theorem subgaussianPsi2Norm_zero (μ : Measure Ω) [IsProbabilityMeasure μ] :
    subgaussianPsi2Norm (0 : Ω → ℝ) μ = 0 := by
  rw [subgaussianPsi2Norm_def]; refine le_antisymm ?_ (Real.sInf_nonneg fun _ hx ↦ hx.1.le)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_; rw [zero_add]
  have hmem : (ε / 2) ∈ {t : ℝ | 0 < t ∧ Integrable (fun ω ↦ Real.exp (((0 : Ω → ℝ) ω / t) ^ 2)) μ
      ∧ ∫ ω, Real.exp (((0 : Ω → ℝ) ω / t) ^ 2) ∂μ ≤ 2} := by simp [half_pos hε]
  exact (csInf_le (psi2Set_bddBelow (0 : Ω → ℝ) μ) hmem).trans_lt (half_lt_self hε)

theorem subgaussianPsi2Norm_nonneg (Z : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ subgaussianPsi2Norm Z μ := Real.sInf_nonneg fun _ ht ↦ ht.1.le

omit [MeasurableSpace Ω] in
private lemma exp_const_mul_div_abs_eq (c s : ℝ) (hc : c ≠ 0) (hs : s ≠ 0) (Z : Ω → ℝ) :
    (fun ω ↦ Real.exp ((c * Z ω / (|c| * s)) ^ 2)) = fun ω ↦ Real.exp ((Z ω / s) ^ 2) := by
  ext ω; congr 1; rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]; field_simp [hc, hs]

theorem MemSubgaussianPsi2.const_mul {Z : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hZ : MemSubgaussianPsi2 Z μ) (c : ℝ) : MemSubgaussianPsi2 (fun ω ↦ c * Z ω) μ := by
  by_cases hc : c = 0
  · subst hc; rw [show (fun ω ↦ (0 : ℝ) * Z ω) = (0 : Ω → ℝ) from funext fun _ ↦ zero_mul _]
    exact memSubgaussianPsi2_zero μ
  · obtain ⟨t, ht, hint, hint_le⟩ := hZ
    refine ⟨|c| * t, mul_pos (abs_pos.mpr hc) ht, ?_, ?_⟩ <;>
      rwa [exp_const_mul_div_abs_eq c t hc ht.ne' Z]

theorem subgaussianPsi2Norm_const_mul {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ)
    (Z : Ω → ℝ) : subgaussianPsi2Norm (fun ω ↦ c * Z ω) μ = |c| * subgaussianPsi2Norm Z μ := by
  by_cases hc : c = 0
  · subst hc; rw [show (fun ω ↦ (0 : ℝ) * Z ω) = (0 : Ω → ℝ) from funext fun _ ↦ zero_mul _,
      subgaussianPsi2Norm_zero, abs_zero, zero_mul]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc; rw [subgaussianPsi2Norm_def, subgaussianPsi2Norm_def]
    let S := {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((Z ω / s) ^ 2)) μ ∧
      ∫ ω, Real.exp ((Z ω / s) ^ 2) ∂μ ≤ 2}
    let T := {t : ℝ | 0 < t ∧ Integrable (fun ω ↦ Real.exp ((c * Z ω / t) ^ 2)) μ ∧
      ∫ ω, Real.exp ((c * Z ω / t) ^ 2) ∂μ ≤ 2}
    have hbij : ∀ t : ℝ, t ∈ T ↔ t / |c| ∈ S := fun t ↦ by
      have hfun (ht : 0 < t) : (fun ω ↦ Real.exp ((Z ω / (t / |c|)) ^ 2)) =
          fun ω ↦ Real.exp ((c * Z ω / t) ^ 2) := by
        simpa [mul_div_cancel₀ t hc_pos.ne'] using
          (exp_const_mul_div_abs_eq c (t / |c|) hc (div_pos ht hc_pos).ne' Z).symm
      refine ⟨fun ⟨ht, hint, hle⟩ ↦ ⟨div_pos ht hc_pos, by rwa [hfun ht], by rwa [hfun ht]⟩, ?_⟩
      rintro ⟨hs, hint, hle⟩
      have ht : 0 < t := by have h := mul_pos hs hc_pos; rwa [div_mul_cancel₀ t hc_pos.ne'] at h
      exact ⟨ht, by rwa [← hfun ht], by rwa [← hfun ht]⟩
    by_cases hS : S.Nonempty
    · obtain ⟨s₀, hs₀⟩ := hS
      refine le_antisymm ?_ ?_
      · rw [mul_comm |c|, ← div_le_iff₀ hc_pos]
        exact le_csInf ⟨s₀, hs₀⟩ fun s hs ↦ (div_le_iff₀ hc_pos).mpr <| csInf_le
          (psi2Set_bddBelow _ _)
            ((hbij (s * |c|)).mpr (by rwa [mul_div_cancel_right₀ s hc_pos.ne']))
      · refine le_csInf ⟨s₀ * |c|, (hbij _).mpr (by simpa [hc_pos.ne'] using hs₀)⟩ fun t ht ↦ ?_
        rw [mul_comm |c|, ← le_div_iff₀ hc_pos]
        exact csInf_le (psi2Set_bddBelow Z μ) ((hbij t).mp ht)
    · change sInf T = |c| * sInf S
      rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.eq_empty_iff_forall_notMem.mpr
        fun t ht ↦ hS ⟨t / |c|, (hbij t).mp ht⟩, Real.sInf_empty, mul_zero]

theorem MemSubgaussianPsi2.integrable_sq {Z : Ω → ℝ} {μ : Measure Ω}
    (hZ : MemSubgaussianPsi2 Z μ) : Integrable (fun ω ↦ Z ω ^ 2) μ := by
  obtain ⟨t, ht, hint, _⟩ := hZ
  have hmeas : AEStronglyMeasurable (fun ω ↦ Z ω ^ 2) μ := by
    rw [show (fun ω ↦ Z ω ^ 2) = (fun y : ℝ ↦ t ^ 2 * Real.log y) ∘
        (fun ω ↦ Real.exp ((Z ω / t) ^ 2)) from funext fun ω ↦ by
      rw [Function.comp_apply, Real.log_exp]; field_simp [ht.ne']]
    exact (Measurable.comp (by fun_prop) (by fun_prop)).aestronglyMeasurable.comp_aemeasurable
      hint.aemeasurable
  refine (hint.const_mul (t ^ 2)).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), show Z ω ^ 2 =
    t ^ 2 * (Z ω / t) ^ 2 by field_simp [ht.ne']]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((Z ω / t) ^ 2)]) (sq_nonneg t)

theorem MemSubgaussianPsi2.memLp_two {Z : Ω → ℝ} {μ : Measure Ω}
    (hZm : AEStronglyMeasurable Z μ) (hZ : MemSubgaussianPsi2 Z μ) :
    MemLp Z 2 μ := (memLp_two_iff_integrable_sq hZm).mpr hZ.integrable_sq

theorem MemSubgaussianPsi2.exists_exp_integral_le_two {Z : Ω → ℝ} {μ : Measure Ω}
    (hZ : MemSubgaussianPsi2 Z μ) {t : ℝ} (ht : subgaussianPsi2Norm Z μ < t) :
    Integrable (fun ω ↦ Real.exp ((Z ω / t) ^ 2)) μ ∧
      ∫ ω, Real.exp ((Z ω / t) ^ 2) ∂μ ≤ 2 := by
  obtain ⟨s, hs_mem, hs_lt⟩ := (csInf_lt_iff (psi2Set_bddBelow Z μ) hZ).mp ht
  exact psi2_exp_mono hs_mem.1 hs_lt.le hs_mem.2.1 hs_mem.2.2

theorem MemSubgaussianPsi2.integral_sq_le {Z : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hZ : MemSubgaussianPsi2 Z μ) {K : ℝ} (hK : subgaussianPsi2Norm Z μ ≤ K) :
    ∫ ω, Z ω ^ 2 ∂μ ≤ K ^ 2 := by
  have hK_nn : 0 ≤ K := (subgaussianPsi2Norm_nonneg Z μ).trans hK
  have hint_sq : Integrable (fun ω ↦ Z ω ^ 2) μ := hZ.integrable_sq
  have hstep : ∀ ε : ℝ, 0 < ε → ∫ ω, Z ω ^ 2 ∂μ ≤ (K + ε) ^ 2 := fun ε hε ↦ by
    obtain ⟨hint_exp, hint_le⟩ :=
      hZ.exists_exp_integral_le_two (lt_of_le_of_lt hK (lt_add_of_pos_right K hε))
    have hfun : (fun ω ↦ (Z ω / (K + ε)) ^ 2 + 1) = fun ω ↦ Z ω ^ 2 / (K + ε) ^ 2 + 1 :=
      funext fun ω ↦ by rw [div_pow]
    have hmono := integral_mono (by rw [hfun]; exact (hint_sq.div_const _).add (integrable_const 1))
      hint_exp fun ω ↦ Real.add_one_le_exp ((Z ω / (K + ε)) ^ 2)
    rw [hfun, integral_add (hint_sq.div_const _) (integrable_const 1), integral_div,
      integral_const, probReal_univ, smul_eq_mul, mul_one] at hmono
    exact (div_le_one (sq_pos_of_pos (add_pos_of_nonneg_of_pos hK_nn hε))).mp (by linarith)
  by_contra hgt; push Not at hgt
  set I := ∫ ω, Z ω ^ 2 ∂μ; set ε := min 1 ((I - K ^ 2) / (2 * (2 * K + 1)))
  have h2K1 : 0 < 2 * K + 1 := by linarith
  have hε_pos : 0 < ε := lt_min one_pos (div_pos (sub_pos.mpr hgt) (mul_pos two_pos h2K1))
  have h2 : ε * (2 * (2 * K + 1)) ≤ I - K ^ 2 :=
    (le_div_iff₀ (mul_pos two_pos h2K1)).mp (min_le_right 1 ((I - K ^ 2) / (2 * (2 * K + 1))))
  nlinarith [hstep ε hε_pos, mul_le_mul_of_nonneg_left (min_le_left 1
    ((I - K ^ 2) / (2 * (2 * K + 1)))) hε_pos.le]

theorem MemSubgaussianPsi2.ae_eq_zero_of_norm_eq_zero {Z : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hZ : MemSubgaussianPsi2 Z μ) (h0 : subgaussianPsi2Norm Z μ = 0) :
    Z =ᵐ[μ] 0 := by
  have hint0 : ∫ ω, Z ω ^ 2 ∂μ = 0 :=
    le_antisymm (by simpa [h0] using hZ.integral_sq_le h0.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hZ.integrable_sq).mp hint0).mono fun _ hω ↦ sq_eq_zero_iff.mp hω

private lemma gaussianReal_zero_one_integral_exp_div_six_le_two :
    ∫⁻ g, ENNReal.ofReal (Real.exp (g ^ 2 / 6)) ∂(ProbabilityTheory.gaussianReal 0 1) ≤
      ENNReal.ofReal 2 := by
  let f : ℝ → ℝ := fun g ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 3 : ℝ) * g ^ 2)
  have hf_eq (g : ℝ) : ProbabilityTheory.gaussianPDFReal 0 1 g * Real.exp (g ^ 2 / 6) = f g := by
    simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, f]
    rw [mul_assoc, ← Real.exp_add, show -g ^ 2 / 2 + g ^ 2 / 6 = -(1 / 3 : ℝ) * g ^ 2 by ring]
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume
      (ProbabilityTheory.measurable_gaussianPDF 0 1) (by fun_prop),
    show (fun g ↦ (ProbabilityTheory.gaussianPDF 0 1 *
        fun g ↦ ENNReal.ofReal (Real.exp (g ^ 2 / 6))) g) = fun g ↦ ENNReal.ofReal (f g) from
      funext fun g ↦ by rw [Pi.mul_apply, ProbabilityTheory.gaussianPDF_def,
        ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 g), hf_eq g],
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 3)).const_mul _)
      (ae_of_all _ fun g ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hval : ∫ g, f g = Real.sqrt (3 / 2 : ℝ) := by
    simp only [f, integral_const_mul, integral_gaussian (1 / 3 : ℝ)]
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (mul_nonneg two_pos.le Real.pi_pos.le))]
    congr 1; field_simp [Real.pi_pos.ne']
  rw [hval]
  simpa only [Real.sqrt_sq zero_le_two] using Real.sqrt_le_sqrt (by norm_num : (3 / 2 : ℝ) ≤ 2 ^ 2)

private lemma hasSubgaussianMGF_exp_div_sqrt_mem {Z : Ω → ℝ} {c : ℝ≥0} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hZ : ProbabilityTheory.HasSubgaussianMGF Z c μ) (hc : 0 < (c : ℝ)) :
    Integrable (fun ω ↦ Real.exp ((Z ω / Real.sqrt (6 * (c : ℝ))) ^ 2)) μ ∧
      ∫ ω, Real.exp ((Z ω / Real.sqrt (6 * (c : ℝ))) ^ 2) ∂μ ≤ 2 := by
  let t : ℝ := Real.sqrt (6 * (c : ℝ)); let a : ℝ := Real.sqrt 2 / t
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hexp_eq (ω : Ω) : Real.exp ((Z ω / t) ^ 2) = ∫ g, Real.exp ((a * Z ω) * g) ∂γ := by
    have hsq : (Z ω / t) ^ 2 = 0 * (a * Z ω) + ((1 : ℝ≥0) : ℝ) * (a * Z ω) ^ 2 / 2 := by
      simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]; dsimp only [a, t]
      rw [mul_pow, div_pow, div_pow, Real.sq_sqrt zero_le_two]; ring
    rw [hsq]
    exact (congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (a * Z ω)).symm
  have hofReal_eq (ω : Ω) : ENNReal.ofReal (Real.exp ((Z ω / t) ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp ((a * g) * Z ω)) ∂γ := by
    rw [hexp_eq ω, MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (ProbabilityTheory.integrable_exp_mul_gaussianReal (a * Z ω)) (ae_of_all _ fun _ ↦
        (Real.exp_pos _).le)]
    exact lintegral_congr_ae (ae_of_all _ fun g ↦ by dsimp only; rw [mul_right_comm a (Z ω) g])
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp ((Z ω / t) ^ 2)) ∂μ ≤ ENNReal.ofReal 2 := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((Z ω / t) ^ 2)) ∂μ
      _ = ∫⁻ ω, (∫⁻ g, ENNReal.ofReal (Real.exp ((a * g) * Z ω)) ∂γ) ∂μ :=
        lintegral_congr_ae (ae_of_all _ hofReal_eq)
      _ = ∫⁻ g, (∫⁻ ω, ENNReal.ofReal (Real.exp ((a * g) * Z ω)) ∂μ) ∂γ :=
        lintegral_lintegral_swap <| ((AEMeasurable.const_mul measurable_snd.aemeasurable a).mul
          (hZ.aemeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)).exp.ennreal_ofReal
      _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (g ^ 2 / 6)) ∂γ := lintegral_mono fun g ↦ by
        rw [(MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hZ.integrable_exp_mul (a * g))
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm]
        refine ENNReal.ofReal_le_ofReal ((hZ.mgf_le (a * g)).trans_eq ?_)
        congr 1; dsimp only [a, t]
        rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
        field_simp [hc.ne']
      _ ≤ ENNReal.ofReal 2 := gaussianReal_zero_one_integral_exp_div_six_le_two
  have hint : Integrable (fun ω ↦ Real.exp ((Z ω / t) ^ 2)) μ :=
    ⟨(((hZ.aemeasurable.div_const t).pow_const 2).exp).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun ω ↦ ‖Real.exp ((Z ω / t) ^ 2)‖ₑ) =
          fun ω ↦ ENNReal.ofReal (Real.exp ((Z ω / t) ^ 2)) from funext fun ω ↦ by
        simp [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff zero_le_two).mp ?_⟩
  rwa [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦
    (Real.exp_pos _).le)]

private lemma hasSubgaussianMGF_zero_mem {Z : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hZ : ProbabilityTheory.HasSubgaussianMGF Z 0 μ) {t : ℝ} :
    Integrable (fun ω ↦ Real.exp ((Z ω / t) ^ 2)) μ ∧
      ∫ ω, Real.exp ((Z ω / t) ^ 2) ∂μ ≤ 2 := by
  have hae : (fun ω ↦ Real.exp ((Z ω / t) ^ 2)) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
    hZ.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun ω hω ↦ by simp [hω]
  refine ⟨(integrable_const (1 : ℝ)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]; norm_num

/-- Every centered sub-Gaussian MGF variable satisfies `MemSubgaussianPsi2 Z μ`. -/
theorem HasSubgaussianMGF.memSubgaussianPsi2 {Z : Ω → ℝ} {c : ℝ≥0} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hZ : ProbabilityTheory.HasSubgaussianMGF Z c μ) :
    MemSubgaussianPsi2 Z μ := by
  by_cases hc : c = 0
  · subst hc; exact ⟨1, one_pos, hasSubgaussianMGF_zero_mem (t := 1) hZ⟩
  · have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    exact ⟨Real.sqrt (6 * (c : ℝ)), Real.sqrt_pos.mpr (mul_pos (by norm_num) hc_pos),
      hasSubgaussianMGF_exp_div_sqrt_mem hZ hc_pos⟩

/-- Centered sub-Gaussian MGF bound implies `subgaussianPsi2Norm Z μ ≤ Real.sqrt (6 * c)`. -/
theorem HasSubgaussianMGF.subgaussianPsi2Norm_le {Z : Ω → ℝ} {c : ℝ≥0} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hZ : ProbabilityTheory.HasSubgaussianMGF Z c μ) :
    subgaussianPsi2Norm Z μ ≤ Real.sqrt (6 * (c : ℝ)) := by
  by_cases hc : c = 0
  · subst hc; rw [NNReal.coe_zero, mul_zero, Real.sqrt_zero, subgaussianPsi2Norm_def]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_; rw [zero_add]
    exact (csInf_le (psi2Set_bddBelow Z μ)
      ⟨half_pos hε, hasSubgaussianMGF_zero_mem (t := ε / 2) hZ⟩).trans_lt (half_lt_self hε)
  · have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    rw [subgaussianPsi2Norm_def]
    exact csInf_le (psi2Set_bddBelow Z μ) ⟨Real.sqrt_pos.mpr (mul_pos (by norm_num) hc_pos),
      hasSubgaussianMGF_exp_div_sqrt_mem hZ hc_pos⟩

end SubgaussianPsi2

/-! ### 4. Condition 1 (`SubgaussianSourceSamples`) and Second-Moment Helpers -/

section ConditionOne

/-- Multi-source sub-Gaussian sample assumption (`\label{cond: subgauss}`, uncentered;
`main.tex:409, 725–733`) with scale-consistent `√(Matrix.spectralNorm (Sigma l))` normalization. -/
structure SubgaussianSourceSamples {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L d : ℕ} (n : Fin L → ℕ) (X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) : Prop where
  sigma_nonneg : 0 ≤ σ
  sigma_symm : ∀ l : Fin L, (Sigma l).IsSymm
  measurable_samples : ∀ l : Fin L, ∀ i : Fin (n l), Measurable (X l i)
  indep_samples : ∀ l : Fin L, ProbabilityTheory.iIndepFun (X l) μ
  identDistrib_samples : ∀ l : Fin L, ∀ i j : Fin (n l),
    ProbabilityTheory.IdentDistrib (X l i) (X l j) μ μ
  second_moment : ∀ l : Fin L, ∀ i : Fin (n l), ∀ a b : Fin d,
    ∫ ω, X l i ω a * X l i ω b ∂μ = Sigma l a b
  subgaussian_proj : ∀ l : Fin L, ∀ i : Fin (n l), ∀ u : Fin d → ℝ,
    dotProduct u u = 1 →
      MemSubgaussianPsi2 (fun ω ↦ dotProduct (X l i ω) u) μ ∧
      subgaussianPsi2Norm (fun ω ↦ dotProduct (X l i ω) u) μ ≤
        σ * Real.sqrt (Matrix.spectralNorm (Sigma l))

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L d : ℕ} {n : Fin L → ℕ}
  {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
  {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}

theorem SubgaussianSourceSamples.isProbabilityMeasure
    (h : SubgaussianSourceSamples μ n X Sigma σ) (hL : 0 < L) : IsProbabilityMeasure μ :=
  (h.indep_samples ⟨0, hL⟩).isProbabilityMeasure

private lemma dotProduct_single_one_eq_coord (x : Fin d → ℝ) (a : Fin d) :
    dotProduct x (Pi.single a (1 : ℝ)) = x a := by
  simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

theorem SubgaussianSourceSamples.memSubgaussianPsi2_coord
    (h : SubgaussianSourceSamples μ n X Sigma σ) (l : Fin L) (i : Fin (n l)) (a : Fin d) :
    MemSubgaussianPsi2 (fun ω ↦ X l i ω a) μ := by
  simpa only [dotProduct_single_one_eq_coord] using (h.subgaussian_proj l i (Pi.single a 1) (by
    simp only [dotProduct_single_one_eq_coord, Pi.single_eq_same])).1

theorem SubgaussianSourceSamples.integrable_mul_coord
    (h : SubgaussianSourceSamples μ n X Sigma σ) (l : Fin L) (i : Fin (n l)) (a b : Fin d) :
    Integrable (fun ω ↦ X l i ω a * X l i ω b) μ :=
  ((h.memSubgaussianPsi2_coord l i a).memLp_two
    ((measurable_pi_apply a).comp (h.measurable_samples l i)).aestronglyMeasurable).integrable_mul
    ((h.memSubgaussianPsi2_coord l i b).memLp_two
      ((measurable_pi_apply b).comp (h.measurable_samples l i)).aestronglyMeasurable)

theorem SubgaussianSourceSamples.integral_dotProduct_sq_eq
    (h : SubgaussianSourceSamples μ n X Sigma σ) (l : Fin L) (i : Fin (n l)) (u : Fin d → ℝ) :
    ∫ ω, (dotProduct (X l i ω) u) ^ 2 ∂μ = dotProduct u (Sigma l *ᵥ u) := by
  have hpt : (fun ω ↦ (dotProduct (X l i ω) u) ^ 2) =
      fun ω ↦ ∑ a : Fin d, ∑ b : Fin d, (u a * u b) * (X l i ω a * X l i ω b) := funext fun ω ↦ by
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hint (a b : Fin d) := (h.integrable_mul_coord l i a b).const_mul (u a * u b)
  rw [hpt, integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      hint a b, show dotProduct u (Sigma l *ᵥ u) = ∑ a, ∑ b, (u a * u b) * Sigma l a b by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦ hint a b]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [integral_const_mul, h.second_moment l i a b]

theorem SubgaussianSourceSamples.posSemidef_of_pos
    (h : SubgaussianSourceSamples μ n X Sigma σ) (l : Fin L) (hn : 0 < n l) :
    (Sigma l).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (h.sigma_symm l), fun u ↦ ?_⟩
  simp only [star_trivial]; rw [← h.integral_dotProduct_sq_eq l ⟨0, hn⟩ u]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma dotProduct_unit_scale {u : Fin d → ℝ} (hu0 : u ≠ 0) :
    let r : ℝ := Real.sqrt (dotProduct u u); 0 < r ∧ dotProduct (r⁻¹ • u) (r⁻¹ • u) = 1 := by
  have hu_pos : 0 < dotProduct u u := lt_of_le_of_ne (Finset.sum_nonneg fun a _ ↦
    mul_self_nonneg (u a)) (Ne.symm (mt dotProduct_self_eq_zero.mp hu0))
  refine ⟨Real.sqrt_pos.mpr hu_pos, ?_⟩
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hu_pos.le, inv_mul_cancel₀ hu_pos.ne']

private lemma dotProduct_scale_eq {r : ℝ} (hr : r ≠ 0) (x u : Fin d → ℝ) :
    dotProduct x u = r * dotProduct x (r⁻¹ • u) := by
  rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]

theorem SubgaussianSourceSamples.memSubgaussianPsi2_dotProduct
    (h : SubgaussianSourceSamples μ n X Sigma σ) (l : Fin L) (i : Fin (n l)) (u : Fin d → ℝ) :
    MemSubgaussianPsi2 (fun ω ↦ dotProduct (X l i ω) u) μ := by
  have _ : IsProbabilityMeasure μ := (h.indep_samples l).isProbabilityMeasure
  by_cases hu0 : u = 0
  · subst hu0; rw [show (fun ω ↦ dotProduct (X l i ω) (0 : Fin d → ℝ)) = (0 : Ω → ℝ) from
      funext fun _ ↦ dotProduct_zero _]; exact memSubgaussianPsi2_zero μ
  · obtain ⟨hr_pos, hv_dot⟩ := dotProduct_unit_scale hu0
    let r : ℝ := Real.sqrt (dotProduct u u)
    rw [show (fun ω ↦ dotProduct (X l i ω) u) = fun ω ↦ r * dotProduct (X l i ω) (r⁻¹ • u) from
      funext fun ω ↦ dotProduct_scale_eq hr_pos.ne' (X l i ω) u]
    exact (h.subgaussian_proj l i (r⁻¹ • u) hv_dot).1.const_mul r

theorem SubgaussianSourceSamples.subgaussianPsi2Norm_dotProduct_le
    (h : SubgaussianSourceSamples μ n X Sigma σ) (l : Fin L) (i : Fin (n l)) (u : Fin d → ℝ) :
    subgaussianPsi2Norm (fun ω ↦ dotProduct (X l i ω) u) μ ≤
      Real.sqrt (dotProduct u u) * (σ * Real.sqrt (Matrix.spectralNorm (Sigma l))) := by
  have _ : IsProbabilityMeasure μ := (h.indep_samples l).isProbabilityMeasure
  by_cases hu0 : u = 0
  · subst hu0; rw [show (fun ω ↦ dotProduct (X l i ω) (0 : Fin d → ℝ)) = (0 : Ω → ℝ) from
      funext fun _ ↦ dotProduct_zero _, subgaussianPsi2Norm_zero, dotProduct_zero,
      Real.sqrt_zero, zero_mul]
  · obtain ⟨hr_pos, hv_dot⟩ := dotProduct_unit_scale hu0
    let r : ℝ := Real.sqrt (dotProduct u u)
    rw [show (fun ω ↦ dotProduct (X l i ω) u) = fun ω ↦ r * dotProduct (X l i ω) (r⁻¹ • u) from
      funext fun ω ↦ dotProduct_scale_eq hr_pos.ne' (X l i ω) u,
      subgaussianPsi2Norm_const_mul r, abs_of_pos hr_pos]
    exact mul_le_mul_of_nonneg_left (h.subgaussian_proj l i (r⁻¹ • u) hv_dot).2 hr_pos.le

private lemma isSymm_spectralNorm_le_of_forall_abs_dotProduct {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : ι → ℝ, |dotProduct u (A *ᵥ u)| ≤ c * dotProduct u u) :
    Matrix.spectralNorm A ≤ c := by
  have hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm, hAh.l2_opNorm_eq_norm_eigenvalues,
    pi_norm_le_iff_of_nonneg hc]
  intro i; let u : EuclideanSpace ℝ ι := hAh.eigenvectorBasis i
  have hdot1 : dotProduct u.ofLp u.ofLp = 1 := by
    rw [← show ‖u‖ ^ 2 = dotProduct u.ofLp u.ofLp by rw [← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
      hAh.eigenvectorBasis.norm_eq_one i, one_pow]
  have heig : dotProduct u.ofLp (A *ᵥ u.ofLp) = hAh.eigenvalues i := by
    rw [show A *ᵥ u.ofLp = hAh.eigenvalues i • u.ofLp from by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hAh.mulVec_eigenvectorBasis i,
      dotProduct_smul, smul_eq_mul, hdot1, mul_one]
  simpa only [Real.norm_eq_abs, ← heig, hdot1, mul_one] using h u.ofLp

/-- Second-moment lower bound on `σ`: whenever `0 < n l`,
`Matrix.spectralNorm (Sigma l) ≤ σ ^ 2 * Matrix.spectralNorm (Sigma l)`. -/
theorem SubgaussianSourceSamples.spectralNorm_le_sigma_sq_mul
    (h : SubgaussianSourceSamples μ n X Sigma σ) (l : Fin L) (hn : 0 < n l) :
    Matrix.spectralNorm (Sigma l) ≤ σ ^ 2 * Matrix.spectralNorm (Sigma l) := by
  have _ : IsProbabilityMeasure μ := (h.indep_samples l).isProbabilityMeasure
  refine isSymm_spectralNorm_le_of_forall_abs_dotProduct (h.sigma_symm l)
    (mul_nonneg (sq_nonneg σ) (Matrix.spectralNorm_nonneg (Sigma l))) fun u ↦ ?_
  have hquad := (h.integral_dotProduct_sq_eq l ⟨0, hn⟩ u).symm
  rw [abs_of_nonneg (by rw [hquad]; exact integral_nonneg fun _ ↦ sq_nonneg _), hquad]
  have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (u a)
  refine ((h.memSubgaussianPsi2_dotProduct l ⟨0, hn⟩ u).integral_sq_le
    (h.subgaussianPsi2Norm_dotProduct_le l ⟨0, hn⟩ u)).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hu_nn, Real.sq_sqrt (Matrix.spectralNorm_nonneg (Sigma l))]
  ring

end Helpers

end ConditionOne

end Papers.arxiv_2505_00940
