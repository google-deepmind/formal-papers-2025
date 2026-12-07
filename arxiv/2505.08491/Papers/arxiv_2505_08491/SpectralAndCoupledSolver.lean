module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Nicola Rares Franco, Paolo
   Zunino, "Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner",
   arXiv:2505.08491 (v1), https://arxiv.org/abs/2505.08491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Papers.arxiv_2505_08491.FlexibleGMRESTraining
public import Papers.arxiv_2505_08491.UNetArchitecture
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Topology.Order.Compact
import Papers.arxiv_2505_08491.OperatorPreconditioning

/-!
# Empirical Risk Scaling, Jacobi Smoothing, Spectral Diagnostics, and Coupled 3D-1D Solver

Empirical risk normalization, Jacobi pre- and post-smoothing, singular-vector nullspace and
multidimensional DFT spectral analysis, runtime/batching scaling laws, and inexact two-step block
upper-triangular preconditioning from Sections 5 and 6 of Dimola, Franco, and Zunino
(`arXiv:2505.08491v1`):

1. **Diagonal-RMS normalization, $\alpha$-scaled empirical risk, and Jacobi smoothing**:
   diagonal root-mean-square norm $N_h^{-1/2} \|\mathrm{diag}(C)\|_2$ (`diagRMSNorm`,
   `meanDiagRMSNorm`), $\alpha$-scaled unsupervised empirical risk (`scaledEmpiricalRisk`,
   `exists_isLeast_scaledEmpiricalRisk_u3PrecondAtRes`, and finite-dimensional $\mathbb{R}^t$ /
   unconstrained coercive and regularized variants
   `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes`,
   `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_closedBall`,
   `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_univ_of_tendsto`,
   `exists_isLeast_regularizedScaledEmpiricalRisk_u3PrecondVecAtRes_univ`), and multi-step Jacobi
   pre- and post-smoothing (`jacobiSmooth`, `prePostSmoothedPrecond`).
2. **SVD nullspace characterization, multidimensional DFT, and centered spectrum**:
   nullspace span by right singular vectors with $\sigma_i = 0$
   (`ker_toEuclideanLin_eq_span_rightSingularBasis_zero`), positive-semidefinite quadratic-form
   kernel characterization and intersection $\ker(K + c M) = \ker K \cap \ker M$
   (`mem_ker_posSemidef_iff_dotProduct_eq_zero`, `ker_toEuclideanLin_add_smul_posSemidef`,
   `ker_decoupled3DMatrix_eq_inf`), $d$-dimensional DFT Parseval identity (`multidimDFT`,
   `sum_norm_sq_multidimDFT`), and centered-spectrum magnitude invariance (`centeredMultidimDFT`,
   `norm_centeredMultidimDFT`).
3. **Logarithmic solver runtime scaling, batched ensemble stacking, and coupled 3D-1D solver**:
   runtime law $\log(N_h^p (c N_h)) = \log c + (p + 1) \log N_h$ (`log_totalSolverTime`,
   `log_totalSolverTime_ne_add_const`), batched ensemble tensor isomorphism and forward pass
   (`batchStackEquiv`, `batchEvalPrecond`, `continuous_batchEvalPrecond_u3AtRes`,
   `continuous_batchEvalPrecond_u3VecAtRes`, `batchedSpeedup`), and two-step back-substitution block
   right preconditioning (`blockUpperTriMatrix`, `coupledUpperTriPart_eq_blockUpperTriMatrix`,
   `inexactBlockRightPrecond`, `sub_blockUpperTriMatrix_mulVec_inexactBlockRightPrecond`,
   `inexactBlockRightPrecond_eq_inv_mulVec`, `coupled_inexactBlockRightPrecond_u3_fgmres`,
   `coupled_inexactBlockRightPrecond_u3Vec_fgmres`).

## Main declarations

- `diagRMSNorm`, `diagRMSNorm_pos_of_posDef`, `meanDiagRMSNorm`, `meanDiagRMSNorm_pos`,
  `scaledEmpiricalRisk`, `scaledEmpiricalRisk_nonneg`, `scaledEmpiricalRisk_eq_zero_of_scaled_inv`,
  `exists_isLeast_scaledEmpiricalRisk_u3PrecondAtRes`,
  `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes`,
  `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_closedBall`,
  `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_univ_of_tendsto`,
  `exists_isLeast_regularizedScaledEmpiricalRisk_u3PrecondVecAtRes_univ`.
- `jacobiSmooth`, `jacobiSmooth_inv_mulVec`, `prePostSmoothedPrecond`,
  `prePostSmoothedPrecond_inv_mulVec`.
- `mem_ker_toEuclideanLin_iff_mulVec_eq_zero`,
  `ker_toEuclideanLin_eq_span_rightSingularBasis_zero`,
  `mem_ker_posSemidef_iff_dotProduct_eq_zero`, `ker_toEuclideanLin_add_smul_posSemidef`,
  `ker_decoupled3DMatrix_eq_inf`, `multidimDFT`, `multidimDFT_zero_mode`,
  `sum_norm_sq_multidimDFT`, `centeredMultidimDFT`, `norm_centeredMultidimDFT`.
- `totalSolverTime`, `log_totalSolverTime`, `log_totalSolverTime_ne_add_const`,
  `batchStackEquiv`, `batchEvalPrecond`, `continuous_batchEvalPrecond_u3AtRes`,
  `continuous_batchEvalPrecond_u3VecAtRes`, `batchedSpeedup`, `batchedSpeedup_fin_one`,
  `one_lt_batchedSpeedup_iff`.
- `blockUpperTriMatrix`, `coupledUpperTriPart_eq_blockUpperTriMatrix`,
  `isUnit_blockUpperTriMatrix`, `inexactBlockRightPrecond`,
  `sub_blockUpperTriMatrix_mulVec_inexactBlockRightPrecond`,
  `inexactBlockRightPrecond_eq_inv_mulVec`, `coupled_inexactBlockRightPrecond_u3_fgmres`,
  `coupled_inexactBlockRightPrecond_u3Vec_fgmres`.

## Source correspondence

- `preprint.tex` (`arXiv:2505.08491v1`):
  - Section 5.1 (lines 586–593): `diagRMSNorm`, `diagRMSNorm_pos_of_posDef`, `meanDiagRMSNorm`,
    `meanDiagRMSNorm_pos`, `scaledEmpiricalRisk`, `scaledEmpiricalRisk_nonneg`,
    `scaledEmpiricalRisk_eq_zero_of_scaled_inv`,
    `exists_isLeast_scaledEmpiricalRisk_u3PrecondAtRes`,
    `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes`,
    `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_closedBall`,
    `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_univ_of_tendsto`,
    `exists_isLeast_regularizedScaledEmpiricalRisk_u3PrecondVecAtRes_univ`.
  - Section 5.4 (lines 694–699): `jacobiSmooth`,
    `jacobiSmooth_inv_mulVec`, `prePostSmoothedPrecond`, `prePostSmoothedPrecond_inv_mulVec`.
  - Section 5.5 (lines 728–757, Fig. 6):
    `mem_ker_toEuclideanLin_iff_mulVec_eq_zero`,
    `ker_toEuclideanLin_eq_span_rightSingularBasis_zero`,
    `mem_ker_posSemidef_iff_dotProduct_eq_zero`, `ker_toEuclideanLin_add_smul_posSemidef`,
    `ker_decoupled3DMatrix_eq_inf`, `multidimDFT`, `multidimDFT_zero_mode`,
    `sum_norm_sq_multidimDFT`, `centeredMultidimDFT`, `norm_centeredMultidimDFT`.
  - Sections 5.6 and 5.7 (lines 865, 1272–1295): `totalSolverTime`, `log_totalSolverTime`,
    `log_totalSolverTime_ne_add_const`, `batchStackEquiv`, `batchEvalPrecond`,
    `continuous_batchEvalPrecond_u3AtRes`, `continuous_batchEvalPrecond_u3VecAtRes`,
    `batchedSpeedup`, `batchedSpeedup_fin_one`, `one_lt_batchedSpeedup_iff`.
  - Section 6 (Eq. (8), lines 258–287, 1426–1437):
    `blockUpperTriMatrix`, `coupledUpperTriPart_eq_blockUpperTriMatrix`,
    `isUnit_blockUpperTriMatrix`, `inexactBlockRightPrecond`,
    `sub_blockUpperTriMatrix_mulVec_inexactBlockRightPrecond`,
    `inexactBlockRightPrecond_eq_inv_mulVec`, `coupled_inexactBlockRightPrecond_u3_fgmres`,
    `coupled_inexactBlockRightPrecond_u3Vec_fgmres`.
-/

public section

namespace Papers.arxiv_2505_08491

open scoped Matrix InnerProductSpace

/-! ### 1. Diagonal-RMS Normalization, Scaled Empirical Risk, and Jacobi Smoothing
(Section 5.4) -/

section EmpiricalRiskAndSmoothing
open Matrix
/-- Root-mean-square norm $N_h^{-1/2} \|\mathrm{diag}(C)\|_2$ of the diagonal of `C`. -/
noncomputable def diagRMSNorm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * Real.sqrt (∑ i : Fin n, (C i i) ^ 2)
theorem diagRMSNorm_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    diagRMSNorm C = (Real.sqrt n)⁻¹ * Real.sqrt (∑ i : Fin n, (C i i) ^ 2) := by rfl
@[simp, grind =] theorem diagRMSNorm_zero {n : ℕ} :
    diagRMSNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [diagRMSNorm_def]
@[simp] theorem diagRMSNorm_one {n : ℕ} (hn : 0 < n) :
    diagRMSNorm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have hpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  simp [diagRMSNorm_def, inv_mul_cancel₀ hpos.ne']
/-- Non-negativity of `diagRMSNorm`. -/
theorem diagRMSNorm_nonneg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ diagRMSNorm C := by
  rw [diagRMSNorm_def]; positivity
/-- For `0 < n`, every positive-definite matrix `C` has strictly positive `diagRMSNorm C`. -/
theorem diagRMSNorm_pos_of_posDef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hC : C.PosDef) : 0 < diagRMSNorm C := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have he : e ≠ 0 := fun h0 ↦ one_ne_zero (α := ℝ) (by simpa [e] using congr_fun h0 i₀)
  have hpos : 0 < star e ⬝ᵥ (C *ᵥ e) := (posDef_iff_dotProduct_mulVec.mp hC).2 he
  have hquad : star e ⬝ᵥ (C *ᵥ e) = C i₀ i₀ := by
    simp only [dotProduct, mulVec, star_trivial]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [e, hi]) (by simp)]
    simp only [e, ↓reduceIte, one_mul]
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
  have hdiag : 0 < C i₀ i₀ := hquad ▸ hpos
  have hsum : 0 < ∑ i : Fin n, (C i i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hdiag)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (C i i)) (Finset.mem_univ i₀))
  rw [diagRMSNorm_def]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) (Real.sqrt_pos.mpr hsum)
/-- Ensemble mean diagonal root-mean-square normalizing constant
$\alpha = m^{-1} \sum_{j=0}^{m-1} n^{-1/2} \|\mathrm{diag}(C_j)\|_2$. -/
noncomputable def meanDiagRMSNorm {m n : ℕ} (C : Fin m → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, diagRMSNorm (C j)
theorem meanDiagRMSNorm_def {m n : ℕ} (C : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    meanDiagRMSNorm C = (m : ℝ)⁻¹ * ∑ j : Fin m, diagRMSNorm (C j) := by rfl
/-- Non-negativity of `meanDiagRMSNorm`. -/
theorem meanDiagRMSNorm_nonneg {m n : ℕ} (C : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ meanDiagRMSNorm C := by
  rw [meanDiagRMSNorm_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun j _ ↦ diagRMSNorm_nonneg (C j))
/-- Strict positivity of `meanDiagRMSNorm C` for positive-definite ensembles (`0 < m`, `0 < n`). -/
theorem meanDiagRMSNorm_pos {m n : ℕ} {C : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hm : 0 < m) (hn : 0 < n) (hC : ∀ j : Fin m, (C j).PosDef) : 0 < meanDiagRMSNorm C := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [meanDiagRMSNorm_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm))
    (Finset.sum_pos (fun j _ ↦ diagRMSNorm_pos_of_posDef hn (hC j)) hne)
/-- Unsupervised $\alpha$-scaled squared-$L^2$ empirical risk functional
$m^{-1} \sum_j |K_j|^{-1} \sum_{v \in K_j} \|v - \alpha^{-1} C_j P(v, d_j)\|_2^2$. -/
noncomputable def scaledEmpiricalRisk {m n : ℕ} (C : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (d_h : Fin m → EuclideanSpace ℝ (Fin n)) (K : Fin m → Finset (EuclideanSpace ℝ (Fin n)))
    (α : ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, ((K j).card : ℝ)⁻¹ *
    ∑ v ∈ K j, ‖v - α⁻¹ • (C j).toEuclideanLin (P v (d_h j))‖ ^ 2
theorem scaledEmpiricalRisk_def {m n : ℕ} (C : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (d_h : Fin m → EuclideanSpace ℝ (Fin n)) (K : Fin m → Finset (EuclideanSpace ℝ (Fin n)))
    (α : ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    scaledEmpiricalRisk C d_h K α P =
      (m : ℝ)⁻¹ * ∑ j : Fin m, ((K j).card : ℝ)⁻¹ *
        ∑ v ∈ K j, ‖v - α⁻¹ • (C j).toEuclideanLin (P v (d_h j))‖ ^ 2 := by rfl
/-- Non-negativity of `scaledEmpiricalRisk`. -/
theorem scaledEmpiricalRisk_nonneg {m n : ℕ} (C : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (d_h : Fin m → EuclideanSpace ℝ (Fin n)) (K : Fin m → Finset (EuclideanSpace ℝ (Fin n)))
    (α : ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ scaledEmpiricalRisk C d_h K α P := by
  rw [scaledEmpiricalRisk_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ ?_)
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Exact zero-risk attainment when `P v (d_h j) = α • (C j)⁻¹.toEuclideanLin v` on `K j`. -/
theorem scaledEmpiricalRisk_eq_zero_of_scaled_inv {m n : ℕ}
    {C : Fin m → Matrix (Fin n) (Fin n) ℝ} {d_h : Fin m → EuclideanSpace ℝ (Fin n)}
    {K : Fin m → Finset (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : α ≠ 0)
    (hC : ∀ j : Fin m, IsUnit (C j))
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hP : ∀ j : Fin m, ∀ v ∈ K j, P v (d_h j) = α • (C j)⁻¹.toEuclideanLin v) :
    scaledEmpiricalRisk C d_h K α P = 0 := by
  rw [scaledEmpiricalRisk_def]
  suffices hsum : ∀ j : Fin m, ∀ v ∈ K j,
      ‖v - α⁻¹ • (C j).toEuclideanLin (P v (d_h j))‖ ^ 2 = 0 by
    simp [Finset.sum_eq_zero (hsum _)]
  intro j v hv
  have hdet : IsUnit (C j).det := (C j).isUnit_iff_isUnit_det.mp (hC j)
  have hcancel : (C j).toEuclideanLin ((C j)⁻¹.toEuclideanLin v) = v := by
    apply WithLp.ofLp_injective 2; change C j *ᵥ ((C j)⁻¹ *ᵥ v.ofLp) = v.ofLp
    rw [mulVec_mulVec, mul_nonsing_inv (C j) hdet, one_mulVec]
  rw [hP j v hv, map_smul, hcancel, smul_smul, inv_mul_cancel₀ hα, one_smul, sub_self, norm_zero,
    zero_pow two_ne_zero]
/-- Multi-step Jacobi relaxation smoother $\mathrm{S}_{\mathrm{J}}(A, r, x_0, k)$ defined as `k`
iterates of `Matrix.splittingStep A.diagPart (A.diagPart - A) r` from initial guess `x0`. -/
noncomputable def jacobiSmooth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r x0 : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (Matrix.splittingStep A.diagPart (A.diagPart - A) r)^[k] x0
theorem jacobiSmooth_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r x0 : Fin n → ℝ) (k : ℕ) :
    jacobiSmooth A r x0 k = (Matrix.splittingStep A.diagPart (A.diagPart - A) r)^[k] x0 := by rfl
@[simp, grind =] theorem jacobiSmooth_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r x0 : Fin n → ℝ) : jacobiSmooth A r x0 0 = x0 := by rfl
@[simp, grind =] theorem jacobiSmooth_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r x0 : Fin n → ℝ) (k : ℕ) :
    jacobiSmooth A r x0 (k + 1) =
      Matrix.splittingStep A.diagPart (A.diagPart - A) r (jacobiSmooth A r x0 k) := by
  rw [jacobiSmooth_def, Function.iterate_succ_apply', ← jacobiSmooth_def]
/-- Jacobi smoothing preserves the exact solution `A⁻¹ *ᵥ r` for every `k : ℕ`. -/
theorem jacobiSmooth_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hD : IsUnit A.diagPart) (r : Fin n → ℝ) (k : ℕ) :
    jacobiSmooth A r (A⁻¹ *ᵥ r) k = A⁻¹ *ᵥ r := by
  have hsplit : A.IsMatrixSplitting A.diagPart (A.diagPart - A) :=
    isMatrixSplitting_iff.mpr ⟨hD, (sub_sub_cancel _ _).symm⟩
  have herr := splittingStep_iterate_sub_inv_mulVec hsplit hA r (A⁻¹ *ᵥ r) k
  rw [sub_self, mulVec_zero] at herr; rw [jacobiSmooth_def]; exact sub_eq_zero.mp herr
/-- Pre- and post-smoothed preconditioner combining `kPre` Jacobi pre-smoothing steps from `0`,
residual correction `P`, and `kPost` Jacobi post-smoothing steps. -/
noncomputable def prePostSmoothedPrecond {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Fin n → ℝ) → (Fin n → ℝ)) (kPre kPost : ℕ) (r : Fin n → ℝ) : Fin n → ℝ :=
  let xPre := jacobiSmooth A r 0 kPre
  jacobiSmooth A r (xPre + P (r - A *ᵥ xPre)) kPost
theorem prePostSmoothedPrecond_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Fin n → ℝ) → (Fin n → ℝ)) (kPre kPost : ℕ) (r : Fin n → ℝ) :
    prePostSmoothedPrecond A P kPre kPost r =
      jacobiSmooth A r
        (jacobiSmooth A r 0 kPre + P (r - A *ᵥ jacobiSmooth A r 0 kPre)) kPost := by rfl
/-- With zero pre- and post-smoothing steps, `prePostSmoothedPrecond` reduces to `P`. -/
@[grind =] theorem prePostSmoothedPrecond_zero_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Fin n → ℝ) → (Fin n → ℝ)) (r : Fin n → ℝ) :
    prePostSmoothedPrecond A P 0 0 r = P r := by simp [prePostSmoothedPrecond_def]
@[simp] theorem prePostSmoothedPrecond_zero_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Fin n → ℝ) → (Fin n → ℝ)) (kPost : ℕ) (r : Fin n → ℝ) :
    prePostSmoothedPrecond A P 0 kPost r = jacobiSmooth A r (P r) kPost := by
  simp [prePostSmoothedPrecond_def]
/-- Exactness preservation: if `P` acts as `A⁻¹ *ᵥ ·` (`IsUnit A`, `IsUnit A.diagPart`), then
`prePostSmoothedPrecond A P kPre kPost r = A⁻¹ *ᵥ r` for all `kPre, kPost : ℕ`. -/
theorem prePostSmoothedPrecond_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hD : IsUnit A.diagPart)
    {P : (Fin n → ℝ) → (Fin n → ℝ)} (hP : ∀ v, P v = A⁻¹ *ᵥ v)
    (kPre kPost : ℕ) (r : Fin n → ℝ) :
    prePostSmoothedPrecond A P kPre kPost r = A⁻¹ *ᵥ r := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  set xPre := jacobiSmooth A r 0 kPre
  have hcorr : xPre + P (r - A *ᵥ xPre) = A⁻¹ *ᵥ r := by
    rw [hP, mulVec_sub, mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec, add_sub_cancel]
  rw [prePostSmoothedPrecond_def, hcorr]; exact jacobiSmooth_inv_mulVec hA hD r kPost
end EmpiricalRiskAndSmoothing

/-! ### 2. SVD Nullspace, Positive-Semidefinite Kernels, and Multidimensional DFT
(Fig. 6) -/

section SpectralAndDFT

/-- Matrix-vector characterization of the Euclidean null space `LinearMap.ker A.toEuclideanLin`. -/
theorem mem_ker_toEuclideanLin_iff_mulVec_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ LinearMap.ker A.toEuclideanLin ↔ A *ᵥ v.ofLp = 0 := by
  rw [LinearMap.mem_ker, WithLp.ofLp_injective 2 |>.eq_iff.symm]
  rfl

/-- **Right-singular-vector nullspace decomposition**: for any rectangular matrix `A`, the null
space `LinearMap.ker A.toEuclideanLin` equals the span of the right singular vectors whose
singular values vanish (`A.toEuclideanLin.singularValues i = 0`). -/
theorem ker_toEuclideanLin_eq_span_rightSingularBasis_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.ker A.toEuclideanLin =
      Submodule.span ℝ
        (A.toEuclideanLin.rightSingularBasis ''
          {i | A.toEuclideanLin.singularValues i = 0}) := by
  set T := A.toEuclideanLin
  set v := T.rightSingularBasis
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [LinearMap.mem_ker] at hx
    rw [← v.sum_repr' x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : T.singularValues i = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hadj := T.adjoint_leftSingularVector i
      have hinner : ⟪LinearMap.adjoint T (T.leftSingularVector i), x⟫_ℝ = 0 := by
        rw [LinearMap.adjoint_inner_left, hx, inner_zero_right]
      rw [hadj, real_inner_smul_left] at hinner
      have h0 : ⟪v i, x⟫_ℝ = 0 := (mul_eq_zero.mp hinner).resolve_left hi
      simp [h0]
  · rintro _ ⟨i, hi, rfl⟩
    exact T.apply_rightSingularBasis_eq_zero_iff.mpr hi

private lemma posSemidef_dotProduct_mulVec_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  have h := hM.2 (Finsupp.equivFunOnFinite.symm x)
  simpa [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm,
    mul_left_comm] using h

/-- For a real positive-semidefinite matrix `M`, a vector `v` belongs to
`LinearMap.ker M.toEuclideanLin` if and only if its quadratic form `v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)`
vanishes. -/
theorem mem_ker_posSemidef_iff_dotProduct_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ LinearMap.ker M.toEuclideanLin ↔ v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = 0 := by
  rw [mem_ker_toEuclideanLin_iff_mulVec_eq_zero]
  refine ⟨fun h ↦ by simp [h], fun h0 ↦ ?_⟩
  set x := v.ofLp
  set y := M *ᵥ x
  have hsymm : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1.eq
  have hy_nonneg : 0 ≤ y ⬝ᵥ (M *ᵥ y) := posSemidef_dotProduct_mulVec_nonneg hM y
  set a : ℝ := y ⬝ᵥ y
  set b : ℝ := y ⬝ᵥ (M *ᵥ y)
  have hb1_pos : 0 < b + 1 := by linarith
  let t : ℝ := -a / (b + 1)
  have hquad_nonneg : 0 ≤ (x + t • y) ⬝ᵥ (M *ᵥ (x + t • y)) :=
    posSemidef_dotProduct_mulVec_nonneg hM (x + t • y)
  have hcross : x ⬝ᵥ (M *ᵥ y) = a := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
  have hexpand : (x + t • y) ⬝ᵥ (M *ᵥ (x + t • y)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * t * a + t ^ 2 * b := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross]
    dsimp only [y, a, b]; ring
  rw [hexpand, h0, zero_add] at hquad_nonneg
  have hmul : 0 ≤ (2 * t * a + t ^ 2 * b) * (b + 1) ^ 2 :=
    mul_nonneg hquad_nonneg (sq_nonneg (b + 1))
  have hsimp : (2 * t * a + t ^ 2 * b) * (b + 1) ^ 2 = -(a ^ 2 * (b + 2)) := by
    dsimp only [t]; field_simp [hb1_pos.ne']; ring
  rw [hsimp] at hmul
  have ha0 : a = 0 := by nlinarith [sq_nonneg a]
  exact dotProduct_self_eq_zero.mp ha0

/-- **Kernel intersection for coupled positive-semidefinite matrices**: for positive-semidefinite
matrices `K` and `M` and coupling scalar `0 < c`,
`LinearMap.ker (K + c • M).toEuclideanLin = ker K.toEuclideanLin ⊓ ker M.toEuclideanLin`. -/
theorem ker_toEuclideanLin_add_smul_posSemidef {n : ℕ} {K M : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (hM : M.PosSemidef) {c : ℝ} (hc : 0 < c) :
    LinearMap.ker (K + c • M).toEuclideanLin =
      LinearMap.ker K.toEuclideanLin ⊓ LinearMap.ker M.toEuclideanLin := by
  have hcM : (c • M).PosSemidef :=
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.1.eq],
     fun x ↦ by
       have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (c • M) i j * xj) =
           c * x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj := by
         simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm _ c, mul_assoc, ← Finsupp.mul_sum]
       rw [hsum]; exact mul_nonneg hc.le (hM.2 x)⟩
  have hKM : (K + c • M).PosSemidef := hK.add hcM
  ext v
  rw [Submodule.mem_inf, mem_ker_posSemidef_iff_dotProduct_eq_zero hKM,
    mem_ker_posSemidef_iff_dotProduct_eq_zero hK,
    mem_ker_posSemidef_iff_dotProduct_eq_zero hM]
  have hsplit : v.ofLp ⬝ᵥ ((K + c • M) *ᵥ v.ofLp) =
      v.ofLp ⬝ᵥ (K *ᵥ v.ofLp) + c * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  rw [hsplit]
  have h1 := posSemidef_dotProduct_mulVec_nonneg hK v.ofLp
  have h2 := posSemidef_dotProduct_mulVec_nonneg hM v.ofLp
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hk, hm⟩ ↦ by simp [hk, hm]⟩

/-- The $d$-dimensional Discrete Fourier Transform on `(Fin d → Fin N) → ℂ`:
$(\mathcal{F} V)_k = \sum_{m} \exp(-2\pi i (\sum_r k_r m_r) / N) V_m$. -/
noncomputable def multidimDFT {d N : ℕ} (V : (Fin d → Fin N) → ℂ) (k : Fin d → Fin N) : ℂ :=
  ∑ m : (Fin d → Fin N),
    Complex.exp (-2 * Real.pi * Complex.I *
      ((∑ r : Fin d, ((k r : ℕ) * (m r : ℕ) : ℝ)) / (N : ℝ))) * V m
theorem multidimDFT_def {d N : ℕ} (V : (Fin d → Fin N) → ℂ) (k : Fin d → Fin N) :
    multidimDFT V k =
      ∑ m : (Fin d → Fin N),
        Complex.exp (-2 * Real.pi * Complex.I *
          ((∑ r : Fin d, ((k r : ℕ) * (m r : ℕ) : ℝ)) / (N : ℝ))) * V m := by rfl
@[simp, grind =] theorem multidimDFT_zero {d N : ℕ} :
    multidimDFT (0 : (Fin d → Fin N) → ℂ) = 0 := by ext k; simp [multidimDFT_def]
/-- Additivity of `multidimDFT`. -/
theorem multidimDFT_add {d N : ℕ} (U V : (Fin d → Fin N) → ℂ) :
    multidimDFT (U + V) = multidimDFT U + multidimDFT V := by
  ext k; simp only [multidimDFT_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
/-- Scalar homogeneity of `multidimDFT`. -/
theorem multidimDFT_smul {d N : ℕ} (c : ℂ) (V : (Fin d → Fin N) → ℂ) :
    multidimDFT (c • V) = c • multidimDFT V := by
  ext k; simp only [multidimDFT_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum]
/-- At frequency `k = 0` (`[NeZero N]`), `multidimDFT V 0` equals `∑ m, V m`. -/
@[simp] theorem multidimDFT_zero_mode {d N : ℕ} [NeZero N] (V : (Fin d → Fin N) → ℂ) :
    multidimDFT V 0 = ∑ m : (Fin d → Fin N), V m := by simp [multidimDFT_def]
private noncomputable def rootPhase (N : ℕ) (t : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) / (N : ℝ)))
private lemma sum_rootPhase_pow_fin {N : ℕ} [NeZero N] (m m' : Fin N) :
    (∑ j : Fin N, rootPhase N ((m' : ℤ) - (m : ℤ)) ^ (j : ℕ)) =
      if m = m' then (N : ℂ) else 0 := by
  by_cases h : m = m'
  · subst h; simp [rootPhase]
  · simp only [h, ↓reduceIte]
    set δ : ℤ := (m' : ℤ) - (m : ℤ)
    set ζ : ℂ := rootPhase N δ
    have hN_ne_C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hζ_ne_one : ζ ≠ 1 := by
      intro h1
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨q, hq⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((δ : ℝ) / (N : ℝ) : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ h2piI; simpa [mul_comm (q : ℂ), mul_assoc] using hq
      have hdiv_real : (δ : ℝ) / (N : ℝ) = (q : ℝ) := by exact_mod_cast hdiv
      have hδ_int : δ = q * (N : ℤ) := by
        exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne N))).mp hdiv_real
      have hlt_upper : δ < (N : ℤ) := by
        have hm' : (m' : ℤ) < (N : ℤ) := Nat.cast_lt.mpr m'.isLt
        have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg _; omega
      have hlt_lower : -(N : ℤ) < δ := by
        have hm : (m : ℤ) < (N : ℤ) := Nat.cast_lt.mpr m.isLt
        have hm'0 : (0 : ℤ) ≤ (m' : ℤ) := Nat.cast_nonneg _; omega
      have hq0 : q = 0 := by nlinarith
      have hδ0 : δ = 0 := by rw [hδ_int, hq0, zero_mul]
      exact h (Fin.ext (by omega))
    have hζN : ζ ^ N = 1 := by
      simp only [ζ, rootPhase, ← Complex.exp_nat_mul]; rw [Complex.exp_eq_one_iff]
      refine ⟨δ, ?_⟩; push_cast; field_simp [hN_ne_C]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζ_ne_one, hζN, sub_self, zero_div]

private lemma sum_dft_phase_orthogonality {d N : ℕ} [NeZero N] (m m' : Fin d → Fin N) :
    (∑ k : (Fin d → Fin N),
      Complex.exp (-2 * Real.pi * Complex.I *
        ((∑ r : Fin d, ((k r : ℕ) * (m r : ℕ) : ℝ)) / (N : ℝ))) *
      starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I *
        ((∑ r : Fin d, ((k r : ℕ) * (m' r : ℕ) : ℝ)) / (N : ℝ))))) =
      if m = m' then (N : ℂ) ^ d else 0 := by
  have hterm : ∀ k : Fin d → Fin N,
      Complex.exp (-2 * Real.pi * Complex.I *
        ((∑ r : Fin d, ((k r : ℕ) * (m r : ℕ) : ℝ)) / (N : ℝ))) *
      starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I *
        ((∑ r : Fin d, ((k r : ℕ) * (m' r : ℕ) : ℝ)) / (N : ℝ)))) =
      ∏ r : Fin d, rootPhase N ((m' r : ℤ) - (m r : ℤ)) ^ (k r : ℕ) := by
    intro k; rw [← Complex.exp_conj, ← Complex.exp_add]
    have hprod : (∏ r : Fin d, rootPhase N ((m' r : ℤ) - (m r : ℤ)) ^ (k r : ℕ)) =
        Complex.exp (∑ r : Fin d,
          (k r : ℂ) * (2 * Real.pi * Complex.I *
            ((((m' r : ℤ) - (m r : ℤ) : ℤ) : ℝ) / (N : ℝ)))) := by
      rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [rootPhase, ← Complex.exp_nat_mul]
    rw [hprod]; congr 1
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_intCast, map_mul, map_neg, map_ofNat, map_sum, map_natCast,
      Complex.conj_ofReal, Complex.conj_I, div_eq_mul_inv, map_inv₀, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; push_cast; ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun r (j : Fin N) ↦ rootPhase N ((m' r : ℤ) - (m r : ℤ)) ^ (j : ℕ))]
  simp_rw [sum_rootPhase_pow_fin]
  by_cases hm : m = m'
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    obtain ⟨r, hr⟩ : ∃ r : Fin d, m r ≠ m' r := Function.ne_iff.mp hm
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- **Parseval's identity for the $d$-dimensional Discrete Fourier Transform**:
$\sum_k \|(\mathcal{F} V)_k\|^2 = N^d \sum_m \|V_m\|^2$. -/
theorem sum_norm_sq_multidimDFT {d N : ℕ} [NeZero N] (V : (Fin d → Fin N) → ℂ) :
    ∑ k : (Fin d → Fin N), ‖multidimDFT V k‖ ^ 2 =
      (N : ℝ) ^ d * ∑ m : (Fin d → Fin N), ‖V m‖ ^ 2 := by
  let φ (k m : Fin d → Fin N) : ℂ :=
    Complex.exp (-2 * Real.pi * Complex.I *
      ((∑ r : Fin d, ((k r : ℕ) * (m r : ℕ) : ℝ)) / (N : ℝ)))
  have hnorm_mul : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z ↦ by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  apply Complex.ofReal_injective; push_cast; simp_rw [hnorm_mul]
  calc
    (∑ k, multidimDFT V k * starRingEnd ℂ (multidimDFT V k))
      = ∑ k, ∑ m, ∑ m', (φ k m * starRingEnd ℂ (φ k m')) * (V m * starRingEnd ℂ (V m')) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [multidimDFT_def, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ ↦ ?_; rw [map_mul]; ring
    _ = ∑ m, ∑ m', (∑ k, φ k m * starRingEnd ℂ (φ k m')) * (V m * starRingEnd ℂ (V m')) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m' _ ↦ (Finset.sum_mul _ _ _).symm
    _ = (N : ℂ) ^ d * ∑ m, V m * starRingEnd ℂ (V m) := by
        simp_rw [φ, sum_dft_phase_orthogonality]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by simp

/-- Centered spectrum obtained by multiplying `multidimDFT V k` by $\exp(i \pi \theta(k))$. -/
noncomputable def centeredMultidimDFT {d N : ℕ} (V : (Fin d → Fin N) → ℂ)
    (θ : (Fin d → Fin N) → ℝ) (k : Fin d → Fin N) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (θ k : ℂ)) * multidimDFT V k
theorem centeredMultidimDFT_def {d N : ℕ} (V : (Fin d → Fin N) → ℂ)
    (θ : (Fin d → Fin N) → ℝ) (k : Fin d → Fin N) :
    centeredMultidimDFT V θ k =
      Complex.exp (Complex.I * Real.pi * (θ k : ℂ)) * multidimDFT V k := by rfl

/-- **Centered-spectrum magnitude invariance**: multiplying by $\exp(i \pi \theta(k))$ preserves
`‖multidimDFT V k‖`. -/
theorem norm_centeredMultidimDFT {d N : ℕ} (V : (Fin d → Fin N) → ℂ)
    (θ : (Fin d → Fin N) → ℝ) (k : Fin d → Fin N) :
    ‖centeredMultidimDFT V θ k‖ = ‖multidimDFT V k‖ := by
  rw [centeredMultidimDFT_def, norm_mul,
    show Complex.I * Real.pi * (θ k : ℂ) = ((Real.pi * θ k : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

end SpectralAndDFT

/-! ### 3. Runtime Scaling, Batched Ensemble Stacking, and Coupled 3D-1D Solver
(Section 6) -/

section ComplexityAndCoupledPreconditioning
/-- Total iterative solver runtime model $T_{\mathrm{tot}} = N_h^p (c N_h)$. -/
noncomputable def totalSolverTime (c p Nh : ℝ) : ℝ := Nh ^ p * (c * Nh)
theorem totalSolverTime_def (c p Nh : ℝ) : totalSolverTime c p Nh = Nh ^ p * (c * Nh) := by rfl
/-- **Logarithmic scaling law of total solver runtime**: for `0 < c` and `0 < Nh`,
`Real.log (Nh ^ p * (c * Nh)) = Real.log c + (p + 1) * Real.log Nh`. -/
theorem log_totalSolverTime {c Nh : ℝ} (hc : 0 < c) (hNh : 0 < Nh) (p : ℝ) :
    Real.log (Nh ^ p * (c * Nh)) = Real.log c + (p + 1) * Real.log Nh := by
  have hp : 0 < Nh ^ p := Real.rpow_pos_of_pos hNh p
  have hcN : 0 < c * Nh := mul_pos hc hNh
  rw [Real.log_mul hp.ne' hcN.ne', Real.log_rpow hNh, Real.log_mul hc.ne' hNh.ne']; ring
/-- Intercept clarification: `Real.log (Nh ^ p * (c * Nh)) ≠ c + (p + 1) * Real.log Nh` for all
`c > 0`, `Nh > 0`, and `p : ℝ`. -/
theorem log_totalSolverTime_ne_add_const {c Nh : ℝ} (hc : 0 < c) (hNh : 0 < Nh) (p : ℝ) :
    Real.log (Nh ^ p * (c * Nh)) ≠ c + (p + 1) * Real.log Nh := by
  rw [log_totalSolverTime hc hNh p]; intro heq
  have hlog : Real.log c = c := by linarith
  have hexp : c = Real.exp c := by have h1 := congr_arg Real.exp hlog; rwa [Real.exp_log hc] at h1
  linarith [Real.add_one_le_exp c]
/-- Continuous linear isomorphism stacking an ensemble of `N` tensors in
$\mathbb{R}^{c \times \mathbf{n}}$ along a leading batch dimension into a single tensor
$X_e \in \mathbb{R}^{N \times c \times \mathbf{n}}$. -/
def batchStackEquiv {N d c : ℕ} {n : Fin d → ℕ} :
    (Fin N → Fin c → ((r : Fin d) → Fin (n r)) → ℝ) ≃L[ℝ]
      ((Fin N × Fin c × ((r : Fin d) → Fin (n r))) → ℝ) where
  toFun Xs p := Xs p.1 p.2.1 p.2.2
  invFun Xe b ch idx := Xe (b, ch, idx)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun p ↦
    (continuous_apply p.2.2).comp ((continuous_apply p.2.1).comp (continuous_apply p.1))
  continuous_invFun := continuous_pi fun b ↦ continuous_pi fun ch ↦ continuous_pi fun idx ↦
    continuous_apply (b, ch, idx)
@[simp, grind =] theorem batchStackEquiv_apply {N d c : ℕ} {n : Fin d → ℕ}
    (Xs : Fin N → Fin c → ((r : Fin d) → Fin (n r)) → ℝ)
    (b : Fin N) (ch : Fin c) (idx : (r : Fin d) → Fin (n r)) :
    batchStackEquiv Xs (b, ch, idx) = Xs b ch idx := by rfl
@[simp, grind =] theorem batchStackEquiv_symm_apply {N d c : ℕ} {n : Fin d → ℕ}
    (Xe : (Fin N × Fin c × ((r : Fin d) → Fin (n r))) → ℝ)
    (b : Fin N) (ch : Fin c) (idx : (r : Fin d) → Fin (n r)) :
    batchStackEquiv.symm Xe b ch idx = Xe (b, ch, idx) := by rfl
/-- Batched forward pass applying a single-instance tensor operator `F` across a stacked ensemble
tensor `Xe` via `batchStackEquiv`. -/
def batchEvalPrecond {N d cIn cOut : ℕ} {n : Fin d → ℕ}
    (F : (Fin cIn → ((r : Fin d) → Fin (n r)) → ℝ) → (Fin cOut → ((r : Fin d) → Fin (n r)) → ℝ))
    (Xe : (Fin N × Fin cIn × ((r : Fin d) → Fin (n r))) → ℝ) :
    (Fin N × Fin cOut × ((r : Fin d) → Fin (n r))) → ℝ :=
  batchStackEquiv (fun b ↦ F (batchStackEquiv.symm Xe b))
/-- Slice-by-slice equivalence between batched execution `batchEvalPrecond F (batchStackEquiv Xs)`
and independent serial evaluations `F (Xs b)`. -/
@[simp] theorem batchEvalPrecond_batchStackEquiv_symm {N d cIn cOut : ℕ} {n : Fin d → ℕ}
    (F : (Fin cIn → ((r : Fin d) → Fin (n r)) → ℝ) → (Fin cOut → ((r : Fin d) → Fin (n r)) → ℝ))
    (Xs : Fin N → Fin cIn → ((r : Fin d) → Fin (n r)) → ℝ) (b : Fin N) :
    batchStackEquiv.symm (batchEvalPrecond F (batchStackEquiv Xs)) b = F (Xs b) := by rfl
/-- Continuity of the batched forward pass `batchEvalPrecond F` whenever `F` is continuous. -/
theorem continuous_batchEvalPrecond {N d cIn cOut : ℕ} {n : Fin d → ℕ}
    {F : (Fin cIn → ((r : Fin d) → Fin (n r)) → ℝ) → (Fin cOut → ((r : Fin d) → Fin (n r)) → ℝ)}
    (hF : Continuous F) : Continuous (batchEvalPrecond (N := N) F) :=
  batchStackEquiv.continuous.comp (continuous_pi fun b ↦
    hF.comp ((continuous_apply b).comp batchStackEquiv.symm.continuous))
/-- Batched forward-pass speed-up `batchedSpeedup tSerial tBatch = (∑ i, tSerial i) / tBatch`. -/
noncomputable def batchedSpeedup {N : ℕ} (tSerial : Fin N → ℝ) (tBatch : ℝ) : ℝ :=
  (∑ i : Fin N, tSerial i) / tBatch
theorem batchedSpeedup_def {N : ℕ} (tSerial : Fin N → ℝ) (tBatch : ℝ) :
    batchedSpeedup tSerial tBatch = (∑ i : Fin N, tSerial i) / tBatch := by rfl
/-- For batch size `N = 1`, when `0 < tBatch = tSerial 0`, `batchedSpeedup` equals `1`. -/
theorem batchedSpeedup_fin_one {tSerial : Fin 1 → ℝ} {tBatch : ℝ}
    (hpos : 0 < tBatch) (heq : tBatch = tSerial 0) : batchedSpeedup tSerial tBatch = 1 := by
  rw [batchedSpeedup_def, Fin.sum_univ_one, ← heq, div_self hpos.ne']
/-- When `0 < tBatch`, `1 < batchedSpeedup tSerial tBatch ↔ tBatch < ∑ i, tSerial i`. -/
theorem one_lt_batchedSpeedup_iff {N : ℕ} {tSerial : Fin N → ℝ} {tBatch : ℝ} (hpos : 0 < tBatch) :
    1 < batchedSpeedup tSerial tBatch ↔ tBatch < ∑ i : Fin N, tSerial i := by
  rw [batchedSpeedup_def, one_lt_div hpos]
/-- Exact block upper-triangular preconditioner matrix
$U_h^\mu = \begin{bmatrix} C_h & 2\pi\varepsilon M_{01} \\ 0 & D_{11} \end{bmatrix}$. -/
noncomputable def blockUpperTriMatrix {n₀ n₁ : ℕ}
    (C_h : Matrix (Fin n₀) (Fin n₀) ℝ) (ε : ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    (D11 : Matrix (Fin n₁) (Fin n₁) ℝ) : Matrix (Fin n₀ ⊕ Fin n₁) (Fin n₀ ⊕ Fin n₁) ℝ :=
  Matrix.fromBlocks C_h ((2 * Real.pi * ε) • M01) 0 D11
theorem blockUpperTriMatrix_def {n₀ n₁ : ℕ}
    (C_h : Matrix (Fin n₀) (Fin n₀) ℝ) (ε : ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    (D11 : Matrix (Fin n₁) (Fin n₁) ℝ) :
    blockUpperTriMatrix C_h ε M01 D11 =
      Matrix.fromBlocks C_h ((2 * Real.pi * ε) • M01) 0 D11 := by rfl
/-- Nonsingularity of `blockUpperTriMatrix C_h ε M01 D11` when `IsUnit C_h` and `IsUnit D11`. -/
theorem isUnit_blockUpperTriMatrix {n₀ n₁ : ℕ}
    {C_h : Matrix (Fin n₀) (Fin n₀) ℝ} {D11 : Matrix (Fin n₁) (Fin n₁) ℝ}
    (hC : IsUnit C_h) (hD : IsUnit D11) (ε : ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ) :
    IsUnit (blockUpperTriMatrix C_h ε M01 D11) := by
  rw [Matrix.isUnit_iff_isUnit_det, blockUpperTriMatrix_def, Matrix.det_fromBlocks_zero₂₁]
  exact IsUnit.mul (C_h.isUnit_iff_isUnit_det.mp hC) (D11.isUnit_iff_isUnit_det.mp hD)
/-- Inexact two-step back-substitution block right-preconditioner $\tilde{Q}_h^\mu$: applies
`solve1D` to `z ∘ Sum.inr` and `solve3D` to `z₀ - (2 * Real.pi * ε) • (M01 *ᵥ zTilde1)`. -/
noncomputable def inexactBlockRightPrecond {n₀ n₁ : ℕ}
    (ε : ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    (solve1D : (Fin n₁ → ℝ) → (Fin n₁ → ℝ)) (solve3D : (Fin n₀ → ℝ) → (Fin n₀ → ℝ))
    (z : Fin n₀ ⊕ Fin n₁ → ℝ) : Fin n₀ ⊕ Fin n₁ → ℝ :=
  let zTilde1 := solve1D (z ∘ Sum.inr)
  let zTilde0 := solve3D ((z ∘ Sum.inl) - (2 * Real.pi * ε) • (M01 *ᵥ zTilde1))
  Sum.elim zTilde0 zTilde1
theorem inexactBlockRightPrecond_def {n₀ n₁ : ℕ}
    (ε : ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    (solve1D : (Fin n₁ → ℝ) → (Fin n₁ → ℝ)) (solve3D : (Fin n₀ → ℝ) → (Fin n₀ → ℝ))
    (z : Fin n₀ ⊕ Fin n₁ → ℝ) :
    inexactBlockRightPrecond ε M01 solve1D solve3D z =
      Sum.elim (solve3D ((z ∘ Sum.inl) - (2 * Real.pi * ε) • (M01 *ᵥ solve1D (z ∘ Sum.inr))))
        (solve1D (z ∘ Sum.inr)) := by rfl
/-- Exact block residual decomposition of `inexactBlockRightPrecond` into the inner 3D and 1D
solver residuals. -/
theorem sub_blockUpperTriMatrix_mulVec_inexactBlockRightPrecond {n₀ n₁ : ℕ}
    (C_h : Matrix (Fin n₀) (Fin n₀) ℝ) (ε : ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    (D11 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (solve1D : (Fin n₁ → ℝ) → (Fin n₁ → ℝ)) (solve3D : (Fin n₀ → ℝ) → (Fin n₀ → ℝ))
    (z : Fin n₀ ⊕ Fin n₁ → ℝ) :
    let zTilde1 := solve1D (z ∘ Sum.inr)
    let rhs0 := (z ∘ Sum.inl) - (2 * Real.pi * ε) • (M01 *ᵥ zTilde1)
    z - blockUpperTriMatrix C_h ε M01 D11 *ᵥ
        inexactBlockRightPrecond ε M01 solve1D solve3D z =
      Sum.elim (rhs0 - C_h *ᵥ solve3D rhs0) ((z ∘ Sum.inr) - D11 *ᵥ zTilde1) := by
  dsimp only; ext (i | j)
  · simp only [blockUpperTriMatrix_def, inexactBlockRightPrecond_def, Matrix.fromBlocks_mulVec,
      Matrix.smul_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Sum.elim_inl, Function.comp_apply]
    ring
  · simp [blockUpperTriMatrix_def, inexactBlockRightPrecond_def, Matrix.fromBlocks_mulVec]
/-- **Exact limit of the two-step block right-preconditioner**: when `C_h` and `D11` are
nonsingular and `solve1D`, `solve3D` act as `D11⁻¹ *ᵥ ·` and `C_h⁻¹ *ᵥ ·`,
`inexactBlockRightPrecond` coincides with `(blockUpperTriMatrix C_h ε M01 D11)⁻¹ *ᵥ ·`. -/
theorem inexactBlockRightPrecond_eq_inv_mulVec {n₀ n₁ : ℕ}
    {C_h : Matrix (Fin n₀) (Fin n₀) ℝ} {D11 : Matrix (Fin n₁) (Fin n₁) ℝ}
    (hC : IsUnit C_h) (hD : IsUnit D11) (ε : ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    {solve1D : (Fin n₁ → ℝ) → (Fin n₁ → ℝ)} {solve3D : (Fin n₀ → ℝ) → (Fin n₀ → ℝ)}
    (h1D : ∀ y₁, solve1D y₁ = D11⁻¹ *ᵥ y₁) (h3D : ∀ y₀, solve3D y₀ = C_h⁻¹ *ᵥ y₀)
    (z : Fin n₀ ⊕ Fin n₁ → ℝ) :
    inexactBlockRightPrecond ε M01 solve1D solve3D z =
      (blockUpperTriMatrix C_h ε M01 D11)⁻¹ *ᵥ z := by
  set U := blockUpperTriMatrix C_h ε M01 D11
  have hU : IsUnit U := isUnit_blockUpperTriMatrix hC hD ε M01
  have hCdet : IsUnit C_h.det := C_h.isUnit_iff_isUnit_det.mp hC
  have hDdet : IsUnit D11.det := D11.isUnit_iff_isUnit_det.mp hD
  have hUdet : IsUnit U.det := U.isUnit_iff_isUnit_det.mp hU
  have hres := sub_blockUpperTriMatrix_mulVec_inexactBlockRightPrecond C_h ε M01 D11
    solve1D solve3D z
  dsimp only at hres
  rw [h3D, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C_h hCdet, Matrix.one_mulVec, sub_self,
    h1D, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D11 hDdet, Matrix.one_mulVec, sub_self]
    at hres
  have hzero : z - U *ᵥ inexactBlockRightPrecond ε M01 solve1D solve3D z = 0 := by
    rw [hres]; ext (i | j) <;> rfl
  have hUz : U *ᵥ inexactBlockRightPrecond ε M01 solve1D solve3D z = z :=
    (sub_eq_zero.mp hzero).symm
  calc inexactBlockRightPrecond ε M01 solve1D solve3D z
      = U⁻¹ *ᵥ (U *ᵥ inexactBlockRightPrecond ε M01 solve1D solve3D z) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hUdet, Matrix.one_mulVec]
    _ = U⁻¹ *ᵥ z := by rw [hUz]
end ComplexityAndCoupledPreconditioning

/-! ### 4. End-to-End Cross-Module Bridges for $\mathcal{U}_3$ Training and Coupled Solver -/
section EndToEndCoupledBridges
/-- Identification of `coupledUpperTriPart` with `blockUpperTriMatrix` applied to
`decoupled3DMatrix` and `decoupled1DMatrix`. -/
@[simp, grind =] theorem coupledUpperTriPart_eq_blockUpperTriMatrix {n₀ n₁ : ℕ}
    (K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ) (K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (M01 : Matrix (Fin n₀) (Fin n₁) ℝ) (ε : ℝ) :
    coupledUpperTriPart K00 K11 M00 M01 M11 ε =
      blockUpperTriMatrix (decoupled3DMatrix K00 M00 ε) ε M01 (decoupled1DMatrix K11 M11 ε) := by
  rw [coupledUpperTriPart_def, blockUpperTriMatrix_def]
private lemma continuous_sum_real {Θ ι : Type*} [TopologicalSpace Θ] (s : Finset ι)
    {f : ι → Θ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
private lemma continuous_scaledEmpiricalRisk_of_continuous {Θ : Type*} [TopologicalSpace Θ]
    {m n : ℕ} (C : Fin m → Matrix (Fin n) (Fin n) ℝ) (d_h : Fin m → EuclideanSpace ℝ (Fin n))
    (K : Fin m → Finset (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (arch : Θ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (harch : ∀ (j : Fin m) (v : EuclideanSpace ℝ (Fin n)),
      v ∈ K j → Continuous (fun θ : Θ ↦ arch θ v (d_h j))) :
    Continuous (fun θ : Θ ↦ scaledEmpiricalRisk C d_h K α (arch θ)) := by
  simp only [scaledEmpiricalRisk_def]
  refine continuous_const.mul (continuous_sum_real _ fun j _ ↦ ?_)
  refine continuous_const.mul (continuous_sum_real _ fun v hv ↦ ?_)
  have hsq : (fun θ : Θ ↦ ‖v - α⁻¹ • (C j).toEuclideanLin (arch θ v (d_h j))‖ ^ 2) = fun θ ↦
      ∑ i : Fin n, (v.ofLp i - α⁻¹ * ∑ k : Fin n, C j i k * (arch θ v (d_h j)).ofLp k) ^ 2 := by
    ext θ; rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]; rfl
  rw [hsq]
  refine continuous_sum_real _ fun i _ ↦ (continuous_const.sub (continuous_const.mul ?_)).pow 2
  exact continuous_sum_real _ fun k _ ↦ continuous_const.mul
    ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp (harch j v hv)))
private lemma exists_isLeast_scaledEmpiricalRisk_of_continuous {Θ : Type*} [TopologicalSpace Θ]
    {m n : ℕ} (C : Fin m → Matrix (Fin n) (Fin n) ℝ) (d_h : Fin m → EuclideanSpace ℝ (Fin n))
    (K : Fin m → Finset (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (arch : Θ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (harch : ∀ (j : Fin m) (v : EuclideanSpace ℝ (Fin n)),
      v ∈ K j → Continuous (fun θ : Θ ↦ arch θ v (d_h j)))
    {Θ_set : Set Θ} (hΘ_compact : IsCompact Θ_set) (hΘ_ne : Θ_set.Nonempty) :
    ∃ θ_star ∈ Θ_set, IsLeast ((fun θ : Θ ↦ scaledEmpiricalRisk C d_h K α (arch θ)) '' Θ_set)
      (scaledEmpiricalRisk C d_h K α (arch θ_star)) := by
  have hcont := continuous_scaledEmpiricalRisk_of_continuous C d_h K α arch harch
  obtain ⟨_, ⟨θ_star, hθ_mem, rfl⟩, hle⟩ := (hΘ_compact.image hcont).exists_isLeast (hΘ_ne.image _)
  exact ⟨θ_star, hθ_mem, ⟨Set.mem_image_of_mem _ hθ_mem, hle⟩⟩
/-- **Existence of an $\alpha$-scaled empirical risk minimizer for the 3D $\mathcal{U}_3$ neural
preconditioner**: for any positive-definite ensemble `C` (`0 < m`, `4 ≤ N`) and nonempty compact
parameter set `Θ_set ⊆ U3KernelTuple`, `0 < meanDiagRMSNorm C` and `scaledEmpiricalRisk` attains
its minimum over `Θ_set`. -/
theorem exists_isLeast_scaledEmpiricalRisk_u3PrecondAtRes {m N : ℕ} (hm : 0 < m) (hN : 4 ≤ N)
    {C : Fin m → Matrix (Fin (N ^ 3)) (Fin (N ^ 3)) ℝ} (hC : ∀ j : Fin m, (C j).PosDef)
    (d_h : Fin m → EuclideanSpace ℝ (Fin (N ^ 3)))
    (K : Fin m → Finset (EuclideanSpace ℝ (Fin (N ^ 3))))
    {Θ_set : Set U3KernelTuple} (hΘ_compact : IsCompact Θ_set) (hΘ_ne : Θ_set.Nonempty) :
    0 < meanDiagRMSNorm C ∧ ∃ θ_star ∈ Θ_set,
      IsLeast
        ((fun θ : U3KernelTuple ↦ scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
          (fun v d ↦ u3PrecondAtRes N θ (v, d))) '' Θ_set)
        (scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
          (fun v d ↦ u3PrecondAtRes N θ_star (v, d))) :=
  ⟨meanDiagRMSNorm_pos hm (Nat.pow_pos (by omega)) hC,
    exists_isLeast_scaledEmpiricalRisk_of_continuous C d_h K (meanDiagRMSNorm C)
      (fun θ v d ↦ u3PrecondAtRes N θ (v, d))
      (fun j v _ ↦ continuous_u3PrecondAtRes_theta N (v, d_h j)) hΘ_compact hΘ_ne⟩

/-- **Existence of an $\alpha$-scaled empirical risk minimizer for `u3PrecondVecAtRes`** over any
nonempty compact subset `Θ_set ⊆ ℝ^t` (`t = u3ActiveParamDim`). -/
theorem exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes {m N : ℕ} (hm : 0 < m) (hN : 4 ≤ N)
    {C : Fin m → Matrix (Fin (N ^ 3)) (Fin (N ^ 3)) ℝ} (hC : ∀ j : Fin m, (C j).PosDef)
    (d_h : Fin m → EuclideanSpace ℝ (Fin (N ^ 3)))
    (K : Fin m → Finset (EuclideanSpace ℝ (Fin (N ^ 3))))
    {Θ_set : Set (EuclideanSpace ℝ (Fin u3ActiveParamDim))}
    (hΘ_compact : IsCompact Θ_set) (hΘ_ne : Θ_set.Nonempty) :
    0 < meanDiagRMSNorm C ∧ ∃ θ_star ∈ Θ_set,
      IsLeast
        ((fun θ : EuclideanSpace ℝ (Fin u3ActiveParamDim) ↦
          scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
            (fun v d ↦ u3PrecondVecAtRes N θ (v, d))) '' Θ_set)
        (scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
          (fun v d ↦ u3PrecondVecAtRes N θ_star (v, d))) :=
  ⟨meanDiagRMSNorm_pos hm (Nat.pow_pos (by omega)) hC,
    exists_isLeast_scaledEmpiricalRisk_of_continuous C d_h K (meanDiagRMSNorm C)
      (fun θ v d ↦ u3PrecondVecAtRes N θ (v, d))
      (fun j v _ ↦ continuous_u3PrecondVecAtRes_theta N (v, d_h j)) hΘ_compact hΘ_ne⟩

/-- **Existence of an $\alpha$-scaled empirical risk minimizer for `u3PrecondVecAtRes`** on any
nonempty closed Euclidean ball `Metric.closedBall 0 R` (`0 ≤ R`) in $\mathbb{R}^t$. -/
theorem exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_closedBall {m N : ℕ} (hm : 0 < m)
    (hN : 4 ≤ N) {R : ℝ} (hR : 0 ≤ R)
    {C : Fin m → Matrix (Fin (N ^ 3)) (Fin (N ^ 3)) ℝ} (hC : ∀ j : Fin m, (C j).PosDef)
    (d_h : Fin m → EuclideanSpace ℝ (Fin (N ^ 3)))
    (K : Fin m → Finset (EuclideanSpace ℝ (Fin (N ^ 3)))) :
    0 < meanDiagRMSNorm C ∧
      ∃ θ_star ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin u3ActiveParamDim)) R,
        IsLeast
          ((fun θ : EuclideanSpace ℝ (Fin u3ActiveParamDim) ↦
            scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
              (fun v d ↦ u3PrecondVecAtRes N θ (v, d))) ''
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin u3ActiveParamDim)) R)
          (scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
            (fun v d ↦ u3PrecondVecAtRes N θ_star (v, d))) :=
  exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes hm hN hC d_h K
    (isCompact_closedBall _ _) (Metric.nonempty_closedBall.mpr hR)

/-- **Unconstrained global $\alpha$-scaled empirical risk minimizer for `u3PrecondVecAtRes`**
over all of $\mathbb{R}^t$ (`Set.range`) whenever the risk functional is coercive at infinity. -/
theorem exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_univ_of_tendsto {m N : ℕ}
    (hm : 0 < m) (hN : 4 ≤ N)
    {C : Fin m → Matrix (Fin (N ^ 3)) (Fin (N ^ 3)) ℝ} (hC : ∀ j : Fin m, (C j).PosDef)
    (d_h : Fin m → EuclideanSpace ℝ (Fin (N ^ 3)))
    (K : Fin m → Finset (EuclideanSpace ℝ (Fin (N ^ 3))))
    (hcoer : Filter.Tendsto
      (fun θ : EuclideanSpace ℝ (Fin u3ActiveParamDim) ↦
        scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C) (fun v d ↦ u3PrecondVecAtRes N θ (v, d)))
      (Filter.cocompact (EuclideanSpace ℝ (Fin u3ActiveParamDim))) Filter.atTop) :
    0 < meanDiagRMSNorm C ∧ ∃ θ_star : EuclideanSpace ℝ (Fin u3ActiveParamDim),
      IsLeast
        (Set.range fun θ : EuclideanSpace ℝ (Fin u3ActiveParamDim) ↦
          scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
            (fun v d ↦ u3PrecondVecAtRes N θ (v, d)))
        (scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
          (fun v d ↦ u3PrecondVecAtRes N θ_star (v, d))) :=
  ⟨meanDiagRMSNorm_pos hm (Nat.pow_pos (by omega)) hC,
    exists_isLeast_univ_of_continuous_coercive
      (continuous_scaledEmpiricalRisk_of_continuous C d_h K (meanDiagRMSNorm C)
        (fun θ v d ↦ u3PrecondVecAtRes N θ (v, d))
        (fun j v _ ↦ continuous_u3PrecondVecAtRes_theta N (v, d_h j))) hcoer⟩

/-- **Unconstrained global minimizer over all of $\mathbb{R}^t$** for the $\ell^2$-regularized
$\alpha$-scaled empirical risk of `u3PrecondVecAtRes` (`0 < lam`). -/
theorem exists_isLeast_regularizedScaledEmpiricalRisk_u3PrecondVecAtRes_univ {m N : ℕ}
    (hm : 0 < m) (hN : 4 ≤ N)
    {C : Fin m → Matrix (Fin (N ^ 3)) (Fin (N ^ 3)) ℝ} (hC : ∀ j : Fin m, (C j).PosDef)
    (d_h : Fin m → EuclideanSpace ℝ (Fin (N ^ 3)))
    (K : Fin m → Finset (EuclideanSpace ℝ (Fin (N ^ 3)))) {lam : ℝ} (hlam : 0 < lam) :
    0 < meanDiagRMSNorm C ∧ ∃ θ_star : EuclideanSpace ℝ (Fin u3ActiveParamDim),
      IsLeast
        (Set.range fun θ : EuclideanSpace ℝ (Fin u3ActiveParamDim) ↦
          scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
            (fun v d ↦ u3PrecondVecAtRes N θ (v, d)) + lam * ‖θ‖ ^ 2)
        (scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
          (fun v d ↦ u3PrecondVecAtRes N θ_star (v, d)) + lam * ‖θ_star‖ ^ 2) := by
  refine ⟨meanDiagRMSNorm_pos hm (Nat.pow_pos (by omega)) hC, ?_⟩
  have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin u3ActiveParamDim) ↦
      scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
        (fun v d ↦ u3PrecondVecAtRes N θ (v, d)) + lam * ‖θ‖ ^ 2) :=
    (continuous_scaledEmpiricalRisk_of_continuous C d_h K (meanDiagRMSNorm C)
      (fun θ v d ↦ u3PrecondVecAtRes N θ (v, d))
      (fun j v _ ↦ continuous_u3PrecondVecAtRes_theta N (v, d_h j))).add
      (continuous_const.mul (continuous_norm.pow 2))
  refine exists_isLeast_univ_of_continuous_coercive hcont ?_
  rw [Filter.tendsto_atTop]
  intro b
  rw [← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_closedBall
      (0 : EuclideanSpace ℝ (Fin u3ActiveParamDim))).eventually_iff]
  let R := Real.sqrt (max b 0 / lam) + 1
  refine ⟨R, trivial, fun θ hθ ↦ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hθ
  have hR_pos : 0 < R := by positivity
  have hsq : max b 0 / lam ≤ ‖θ‖ ^ 2 := by
    have h1 : Real.sqrt (max b 0 / lam) ≤ ‖θ‖ := by linarith
    have h2 : 0 ≤ max b 0 / lam := by positivity
    rw [← Real.sq_sqrt h2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hlam_sq : b ≤ lam * ‖θ‖ ^ 2 := by
    calc b ≤ max b 0 := le_max_left b 0
      _ = lam * (max b 0 / lam) := by field_simp
      _ ≤ lam * ‖θ‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hlam.le
  have hr_nn : 0 ≤ scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
      (fun v d ↦ u3PrecondVecAtRes N θ (v, d)) :=
    scaledEmpiricalRisk_nonneg C d_h K (meanDiagRMSNorm C) _
  change b ≤ scaledEmpiricalRisk C d_h K (meanDiagRMSNorm C)
    (fun v d ↦ u3PrecondVecAtRes N θ (v, d)) + lam * ‖θ‖ ^ 2
  linarith

/-- **Nullspace intersection for the decoupled 3D mixed-dimensional matrix `C_h^μ`**: for
positive-semidefinite `K00` and `0 < ε`, the Euclidean nullspace of
`decoupled3DMatrix K00 (metricBlock00 TΛ ΦΩ) ε` is `ker K00 ⊓ ker (metricBlock00 TΛ ΦΩ)`. -/
theorem ker_decoupled3DMatrix_eq_inf {n₀ : ℕ} {V_Ω H_Λ : Type*}
    [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
    [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]
    {K00 : Matrix (Fin n₀) (Fin n₀) ℝ} (hK00 : K00.PosSemidef)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω) {ε : ℝ} (hε : 0 < ε) :
    LinearMap.ker (decoupled3DMatrix K00 (metricBlock00 TΛ ΦΩ) ε).toEuclideanLin =
      LinearMap.ker K00.toEuclideanLin ⊓ LinearMap.ker (metricBlock00 TΛ ΦΩ).toEuclideanLin := by
  rw [decoupled3DMatrix_def]
  exact ker_toEuclideanLin_add_smul_posSemidef hK00 (posSemidef_metricBlock00 TΛ ΦΩ)
    (mul_pos (mul_pos zero_lt_two Real.pi_pos) hε)

/-- **Batched ensemble continuity and slice equivalence for the depth-3 3D $\mathcal{U}_3$
architecture** across batch size `B` and mesh side length `N`. -/
theorem continuous_batchEvalPrecond_u3AtRes (B N : ℕ) (θ : U3KernelTuple) :
    Continuous (batchEvalPrecond (N := B) ((u3MultiLevelUNetAtRes N θ).eval 3)) ∧
    ∀ (Xs : Fin B → GridTensor 3 (u3EncChannels 3) (u3ResGridShape N 3)) (b : Fin B),
      batchStackEquiv.symm
        (batchEvalPrecond ((u3MultiLevelUNetAtRes N θ).eval 3) (batchStackEquiv Xs)) b =
        (u3MultiLevelUNetAtRes N θ).eval 3 (Xs b) := by
  have hlay := hasContinuousLayers_u3MultiLevelUNetAtRes N θ
  rw [MultiLevelUNet.hasContinuousLayers_iff] at hlay
  exact ⟨continuous_batchEvalPrecond
    (MultiLevelUNet.continuous_eval _ hlay.1 hlay.2.1 hlay.2.2.1 hlay.2.2.2 3),
    fun Xs b ↦ batchEvalPrecond_batchStackEquiv_symm _ Xs b⟩

/-- Finite-dimensional $\mathbb{R}^t$ version of `continuous_batchEvalPrecond_u3AtRes`. -/
theorem continuous_batchEvalPrecond_u3VecAtRes (B N : ℕ)
    (θ : EuclideanSpace ℝ (Fin u3ActiveParamDim)) :
    Continuous (batchEvalPrecond (N := B) ((u3MultiLevelUNetAtRes N (u3Unpack θ)).eval 3)) ∧
    ∀ (Xs : Fin B → GridTensor 3 (u3EncChannels 3) (u3ResGridShape N 3)) (b : Fin B),
      batchStackEquiv.symm
        (batchEvalPrecond ((u3MultiLevelUNetAtRes N (u3Unpack θ)).eval 3)
          (batchStackEquiv Xs)) b =
        (u3MultiLevelUNetAtRes N (u3Unpack θ)).eval 3 (Xs b) :=
  continuous_batchEvalPrecond_u3AtRes B N (u3Unpack θ)

/-- **Coupled two-step block right-preconditioning with inner $\mathcal{U}_3$-preconditioned
Flexible GMRES**: decomposes the coupled `coupledUpperTriPart` residual into the 1D solver residual
and the 3D FGMRES residual, with unit-sphere Arnoldi evaluations and global minimal-residual
optimality on the 3D block. -/
theorem coupled_inexactBlockRightPrecond_u3_fgmres {N n₁ m : ℕ}
    {K00 M00 : Matrix (Fin (N ^ 3)) (Fin (N ^ 3)) ℝ} {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ}
    (M01 : Matrix (Fin (N ^ 3)) (Fin n₁) ℝ) {ε : ℝ}
    (θ : U3KernelTuple) (d_h : EuclideanSpace ℝ (Fin (N ^ 3)))
    (solve1D : (Fin n₁ → ℝ) → (Fin n₁ → ℝ)) (z : Fin (N ^ 3) ⊕ Fin n₁ → ℝ)
    {V : Matrix (Fin (N ^ 3)) (Fin (m + 1)) ℝ} {H : Matrix (Fin (m + 1)) (Fin m) ℝ} {β : ℝ}
    (hflex : (decoupled3DMatrix K00 M00 ε).IsFlexibleArnoldi
      (nonlinearPrecondBasis (fun v d ↦ u3PrecondAtRes N θ (v, d)) d_h V) V H)
    (hres₀ : WithLp.toLp 2 ((z ∘ Sum.inl) - (2 * Real.pi * ε) • (M01 *ᵥ solve1D (z ∘ Sum.inr))) -
        (decoupled3DMatrix K00 M00 ε).toEuclideanLin 0 =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    let P_u3 := fun v d ↦ u3PrecondAtRes N θ (v, d)
    let rhs0 := (z ∘ Sum.inl) - (2 * Real.pi * ε) • (M01 *ᵥ solve1D (z ∘ Sum.inr))
    let x3D := Matrix.fgmresUpdate 0 (nonlinearPrecondBasis P_u3 d_h V) H β
    z - coupledUpperTriPart K00 K11 M00 M01 M11 ε *ᵥ
        inexactBlockRightPrecond ε M01 solve1D (fun _ ↦ x3D.ofLp) z =
      Sum.elim (rhs0 - decoupled3DMatrix K00 M00 ε *ᵥ x3D.ofLp)
        ((z ∘ Sum.inr) - decoupled1DMatrix K11 M11 ε *ᵥ solve1D (z ∘ Sum.inr)) ∧
    IsLeast
      (Set.range fun y : EuclideanSpace ℝ (Fin m) ↦
        ‖(decoupled3DMatrix K00 M00 ε).linearResidual (WithLp.toLp 2 rhs0)
          (0 + (nonlinearPrecondBasis P_u3 d_h V).toEuclideanLin y)‖)
      ‖(decoupled3DMatrix K00 M00 ε).linearResidual (WithLp.toLp 2 rhs0) x3D‖ := by
  dsimp only
  rw [coupledUpperTriPart_eq_blockUpperTriMatrix]
  exact ⟨sub_blockUpperTriMatrix_mulVec_inexactBlockRightPrecond _ ε M01 _ solve1D _ z,
    (isLeast_norm_linearResidual_nonlinearPrecond
      (fun v d ↦ u3PrecondAtRes N θ (v, d)) d_h hflex hres₀).2.2⟩

/-- Finite-dimensional $\mathbb{R}^t$-parametrized version of
`coupled_inexactBlockRightPrecond_u3_fgmres` using `u3PrecondVecAtRes N θ`. -/
theorem coupled_inexactBlockRightPrecond_u3Vec_fgmres {N n₁ m : ℕ}
    {K00 M00 : Matrix (Fin (N ^ 3)) (Fin (N ^ 3)) ℝ} {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ}
    (M01 : Matrix (Fin (N ^ 3)) (Fin n₁) ℝ) {ε : ℝ}
    (θ : EuclideanSpace ℝ (Fin u3ActiveParamDim)) (d_h : EuclideanSpace ℝ (Fin (N ^ 3)))
    (solve1D : (Fin n₁ → ℝ) → (Fin n₁ → ℝ)) (z : Fin (N ^ 3) ⊕ Fin n₁ → ℝ)
    {V : Matrix (Fin (N ^ 3)) (Fin (m + 1)) ℝ} {H : Matrix (Fin (m + 1)) (Fin m) ℝ} {β : ℝ}
    (hflex : (decoupled3DMatrix K00 M00 ε).IsFlexibleArnoldi
      (nonlinearPrecondBasis (fun v d ↦ u3PrecondVecAtRes N θ (v, d)) d_h V) V H)
    (hres₀ : WithLp.toLp 2 ((z ∘ Sum.inl) - (2 * Real.pi * ε) • (M01 *ᵥ solve1D (z ∘ Sum.inr))) -
        (decoupled3DMatrix K00 M00 ε).toEuclideanLin 0 =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    let P_u3 := fun v d ↦ u3PrecondVecAtRes N θ (v, d)
    let rhs0 := (z ∘ Sum.inl) - (2 * Real.pi * ε) • (M01 *ᵥ solve1D (z ∘ Sum.inr))
    let x3D := Matrix.fgmresUpdate 0 (nonlinearPrecondBasis P_u3 d_h V) H β
    z - coupledUpperTriPart K00 K11 M00 M01 M11 ε *ᵥ
        inexactBlockRightPrecond ε M01 solve1D (fun _ ↦ x3D.ofLp) z =
      Sum.elim (rhs0 - decoupled3DMatrix K00 M00 ε *ᵥ x3D.ofLp)
        ((z ∘ Sum.inr) - decoupled1DMatrix K11 M11 ε *ᵥ solve1D (z ∘ Sum.inr)) ∧
    IsLeast
      (Set.range fun y : EuclideanSpace ℝ (Fin m) ↦
        ‖(decoupled3DMatrix K00 M00 ε).linearResidual (WithLp.toLp 2 rhs0)
          (0 + (nonlinearPrecondBasis P_u3 d_h V).toEuclideanLin y)‖)
      ‖(decoupled3DMatrix K00 M00 ε).linearResidual (WithLp.toLp 2 rhs0) x3D‖ := by
  dsimp only at hflex ⊢
  simp_rw [u3PrecondVecAtRes_def] at hflex ⊢
  exact coupled_inexactBlockRightPrecond_u3_fgmres M01 (u3Unpack θ) d_h solve1D z hflex hres₀
end EndToEndCoupledBridges

end Papers.arxiv_2505_08491

end
