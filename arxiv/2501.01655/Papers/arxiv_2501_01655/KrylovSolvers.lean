module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Krylov iterative methods for
   linear least squares problems with linear equality constraints", arXiv:2501.01655 (v1),
   https://arxiv.org/abs/2501.01655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode; Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01655.NullSpaceGKB
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Null-Space Restricted LSQR and Decomposed Krylov LSE Solvers

This module formalizes Section 4, the second half of Subsection 4.2 and Subsection 4.3
(`manuscript.tex` lines 682–834) of Haibo Li, *"Krylov iterative methods for linear least squares
problems with linear equality constraints"* (`arXiv:2501.01655v1`), under standard Lean axioms,
establishing matrix-form `NSR-GKB` relations, exact termination, the Givens-QR `NSR-LSQR` solver,
operator-norm singular-value invariance, and the decomposed Krylov LSE solvers `KIDS-I` and
`KIDS-II`:

1. **Matrix relations, exact termination, `NSR-LSQR`, and operator norm
   (`Papers.arxiv_2501_01655.nsrGkbApprox`, `Papers.arxiv_2501_01655.nsrLsqrIterate`,
   `Papers.arxiv_2501_01655.nullSpaceCLM`)**: termination bound
   $\min\{\dim \mathcal{N}(C), m\}$, matrix-form bidiagonalization identities, full column rank of
   $B_k$, subproblem and normal-residual norm identities, unconditional exactness
   $x_{k_t} = A_{\mathcal{N}(C)}^\dagger b$, equivalence of `NSR-LSQR` with `NSR-GKB`, and
   basis-independent singular-value identity $\|\mathcal{A}\| = \sigma_{\max}(A W)$.
2. **Decomposed Krylov LSE solvers `KIDS-I` and `KIDS-II`
   (`Papers.arxiv_2501_01655.kidsOneSol`, `Papers.arxiv_2501_01655.kidsTwoSol`,
   `Papers.arxiv_2501_01655.kidsTwoLsqrSol`)**: exact recovery of
   `Papers.arxiv_2501_01655.lseMinNormSol A C b d`, minimum 2-norm generalized LSE optimality,
   and a non-degenerate `Fin 3` (`m = 2, n = 3, p = 1`) benchmark.

## Main declarations

- `Papers.arxiv_2501_01655.nsrGkbTerminateStep`, `Papers.arxiv_2501_01655.nsrGkbPMat`,
  `Papers.arxiv_2501_01655.nsrGkbQMat`, `Papers.arxiv_2501_01655.nsrGkbBidiag`,
  `Papers.arxiv_2501_01655.nsrGkb_matrix_relations`, `Papers.arxiv_2501_01655.nsrGkbApprox`,
  `Papers.arxiv_2501_01655.nsrGkbApprox_nsrGkbTerminateStep`.
- `Papers.arxiv_2501_01655.nsrLsqrIterate`, `Papers.arxiv_2501_01655.nsrLsqrState`,
  `Papers.arxiv_2501_01655.nsrLsqrIterate_nsrGkbTerminateStep`,
  `Papers.arxiv_2501_01655.nullSpaceCLM`,
  `Papers.arxiv_2501_01655.IsOrthonormalNullBasis.norm_nullSpaceCLM_eq_singularValues_zero`.
- `Papers.arxiv_2501_01655.kidsOneSol`, `Papers.arxiv_2501_01655.kidsTwoSol`,
  `Papers.arxiv_2501_01655.kidsTwoLsqrSol`,
  `Papers.arxiv_2501_01655.exists_krylov_lse_benchmark_fin_three`.

## Source correspondence

- `manuscript.tex` (`arXiv:2501.01655v1`), Section 4 (lines 682–834, in namespace
  `Papers.arxiv_2501_01655`):
  - Eq. (4.11), Eq. (4.13), Theorem 4.1, Algorithm 3, Eq. (4.14), Proposition 4.3 (lines 682–801):
    `nsrGkbTerminateStep`, `nsrGkbPMat`,
    `nsrGkbQMat`, `nsrGkbBidiag`, `nsrGkb_matrix_relations`, `nsrGkbCoeff`, `nsrGkbApprox`,
    `norm_nullSpaceProj_transpose_residual_nsrGkbApprox`, `nsrGkbApprox_nsrGkbTerminateStep`,
    `nsrLsqrIterate`, `nsrLsqrState`, `nsrLsqrIterate_eq_nsrGkbApprox`,
    `nsrLsqrIterate_nsrGkbTerminateStep`, `nullSpaceCLM`,
    `IsOrthonormalNullBasis.singularValues_mul_eq`,
    `IsOrthonormalNullBasis.norm_nullSpaceCLM_eq_singularValues_zero`.
  - Subsection 4.3, Algorithms 4–5 (lines 804–832): `kidsOneIterate`,
    `kidsOneSol`, `kidsTwoIterate`, `kidsTwoSol`, `kidsTwoLsqrIterate`, `kidsTwoLsqrSol`,
    `kidsOneSol_eq_lseMinNormSol`, `kidsTwoSol_eq_lseMinNormSol`,
    `exists_krylov_lse_benchmark_fin_three`.

## Formalization notes

- **Matrix-form `NSR-GKB` and Algorithm 3 notation (`manuscript.tex` lines 684–779)**:
  Eq. (4.11) uses $P_{k+1} \in \mathbb{R}^{m \times (k+1)}$ and
  $Q_k \in \mathbb{R}^{n \times k}$ with $\delta_1$; Algorithm 3 uses
  $(\delta_{i+1}, q_{i+1}, z_i)$ on lines 757 and 764; Eq. (4.14) divides by
  $\|\mathcal{A}\| \|b\|_2$ on both sides.
-/

public section

namespace Papers.arxiv_2501_01655

open Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Termination, Matrix Relations, Subproblem, Exactness, `NSR-LSQR`, and Norm -/

section NsrGkbTerminationStepDefs
variable {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
private lemma coe_ker_sum {ι : Type*} (C : Matrix p n ℝ) (s : Finset ι)
    (f : ι → LinearMap.ker C.toEuclideanLin) :
    ((∑ j ∈ s, f j : LinearMap.ker C.toEuclideanLin) : EuclideanSpace ℝ n) =
      ∑ j ∈ s, (f j : EuclideanSpace ℝ n) :=
  map_sum (LinearMap.ker C.toEuclideanLin).subtype f s
/-- **Termination step `k_t` of `NSR-GKB`** for `(A, C, b)`. -/
noncomputable def nsrGkbTerminateStep (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : ℕ := (nullSpaceOp A C).gkbTerminateStep b
/-- Definitional formula for `nsrGkbTerminateStep`. -/
theorem nsrGkbTerminateStep_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    nsrGkbTerminateStep A C b = (nullSpaceOp A C).gkbTerminateStep b := by rfl
/-- **Dimension bound on `nsrGkbTerminateStep`.** -/
theorem nsrGkbTerminateStep_le_min (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : nsrGkbTerminateStep A C b ≤
      min (Module.finrank ℝ (LinearMap.ker C.toEuclideanLin)) (Fintype.card m) := by
  have h := (nullSpaceOp A C).gkbTerminateStep_le_min b
  rwa [← nsrGkbTerminateStep_def, finrank_euclideanSpace] at h
end NsrGkbTerminationStepDefs
section NsrGkbMatrixFormAndExactness
variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]
/-- At `k = nsrGkbTerminateStep A C b`, the product `γ_k * δ_k` vanishes. -/
theorem nsrGkbGamma_mul_nsrGkbDelta_terminateStep (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : nsrGkbGamma A C b (nsrGkbTerminateStep A C b) *
      nsrGkbDelta A C b (nsrGkbTerminateStep A C b) = 0 := by
  rw [nsrGkbGamma_eq_gkbGamma, nsrGkbDelta_eq_gkbDelta, nsrGkbTerminateStep_def,
    LinearMap.gkbGamma_mul_gkbDelta_gkbTerminateStep]
attribute [scoped simp] nsrGkbGamma_mul_nsrGkbDelta_terminateStep
/-- Strictly prior to `nsrGkbTerminateStep A C b`, `γ_i * δ_i ≠ 0`. -/
theorem nsrGkbGamma_mul_nsrGkbDelta_ne_zero_of_lt_terminateStep {A : Matrix m n ℝ}
    {C : Matrix p n ℝ} {b : EuclideanSpace ℝ m} {i : ℕ} (hi : i < nsrGkbTerminateStep A C b) :
    nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0 := by
  rw [nsrGkbTerminateStep_def] at hi; rw [nsrGkbGamma_eq_gkbGamma, nsrGkbDelta_eq_gkbDelta]
  exact LinearMap.gkbGamma_mul_gkbDelta_ne_zero_of_lt_gkbTerminateStep hi
/-- Left `m × k` `NSR-GKB` basis matrix `P_k = (p_0, ..., p_{k-1})`. -/
noncomputable def nsrGkbPMat (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (k : ℕ) : Matrix m (Fin k) ℝ := Matrix.of fun r (j : Fin k) ↦ (nsrGkbP A C b j).ofLp r
/-- Definitional formula for `nsrGkbPMat`. -/
theorem nsrGkbPMat_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (k : ℕ) :
    nsrGkbPMat A C b k = Matrix.of fun r (j : Fin k) ↦ (nsrGkbP A C b j).ofLp r := by rfl
/-- Right `n × k` `NSR-GKB` basis matrix `Q_k = (q_0, ..., q_{k-1})`. -/
noncomputable def nsrGkbQMat (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (k : ℕ) : Matrix n (Fin k) ℝ := Matrix.of fun r (j : Fin k) ↦ (nsrGkbQ A C b j).ofLp r
/-- Definitional formula for `nsrGkbQMat`. -/
theorem nsrGkbQMat_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (k : ℕ) :
    nsrGkbQMat A C b k = Matrix.of fun r (j : Fin k) ↦ (nsrGkbQ A C b j).ofLp r := by rfl
/-- Rectangular `(k + 1) × k` lower bidiagonal matrix `B_k` of `NSR-GKB`. -/
noncomputable def nsrGkbBidiag (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  (rectUpperBidiag (fun j ↦ nsrGkbGamma A C b j) (fun j ↦ nsrGkbDelta A C b (j + 1)))ᵀ
/-- Definitional formula for `nsrGkbBidiag`. -/
theorem nsrGkbBidiag_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (k : ℕ) :
    nsrGkbBidiag A C b k =
      (rectUpperBidiag (fun j ↦ nsrGkbGamma A C b j) (fun j ↦ nsrGkbDelta A C b (j + 1)))ᵀ := by
  rfl
/-- `nsrGkbBidiag` coincides identically with `(nullSpaceOp A C).gkbBidiag b k`. -/
theorem nsrGkbBidiag_eq_gkbBidiag (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (k : ℕ) : nsrGkbBidiag A C b k = (nullSpaceOp A C).gkbBidiag b k := by
  rw [nsrGkbBidiag_def, LinearMap.gkbBidiag_def]; congr 2 <;> ext j
  · exact nsrGkbGamma_eq_gkbGamma A C b j
  · exact nsrGkbDelta_eq_gkbDelta A C b (j + 1)
/-- Action of `nsrGkbPMat` on `EuclideanSpace ℝ (Fin k)`. -/
theorem toEuclideanLin_nsrGkbPMat (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    {k : ℕ} (z : EuclideanSpace ℝ (Fin k)) :
    (nsrGkbPMat A C b k).toEuclideanLin z = ∑ j : Fin k, z j • nsrGkbP A C b j := by
  apply WithLp.ofLp_injective 2; ext r
  simp [nsrGkbPMat_def, toLpLin_apply, mulVec, dotProduct, mul_comm]
/-- Action of `nsrGkbQMat` on `EuclideanSpace ℝ (Fin k)`. -/
theorem toEuclideanLin_nsrGkbQMat (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    (nsrGkbQMat A C b k).toEuclideanLin y = ∑ j : Fin k, y j • nsrGkbQ A C b j := by
  apply WithLp.ofLp_injective 2; ext r
  simp [nsrGkbQMat_def, toLpLin_apply, mulVec, dotProduct, mul_comm]
attribute [scoped simp] toEuclideanLin_nsrGkbPMat toEuclideanLin_nsrGkbQMat
/-- Prior to termination, `P_k` has orthonormal columns: `P_kᵀ * P_k = 1`. -/
theorem transpose_nsrGkbPMat_mul_self {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) :
    (nsrGkbPMat A C b k)ᵀ * nsrGkbPMat A C b k = 1 := by
  have horth := orthonormal_iff_ite.mp (orthonormal_nsrGkbP hnb)
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [nsrGkbPMat_def, PiLp.inner_apply, mul_comm] using horth i j
/-- Prior to termination, `Q_k` has orthonormal columns: `Q_kᵀ * Q_k = 1`. -/
theorem transpose_nsrGkbQMat_mul_self {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) :
    (nsrGkbQMat A C b k)ᵀ * nsrGkbQMat A C b k = 1 := by
  have horth := orthonormal_iff_ite.mp (orthonormal_nsrGkbQ hnb)
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [nsrGkbQMat_def, PiLp.inner_apply, mul_comm] using horth i j
/-- **First matrix-form `NSR-GKB` relation**: `δ₀ • P_{k+1} e₀ = b`. -/
theorem nsrGkbDelta_zero_smul_nsrGkbPMat_single (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (k : ℕ) : nsrGkbDelta A C b 0 •
      (nsrGkbPMat A C b (k + 1)).toEuclideanLin (EuclideanSpace.single 0 1) = b := by
  rw [toEuclideanLin_nsrGkbPMat, Finset.sum_eq_single 0
    (fun i _ hi ↦ by simp [EuclideanSpace.single, hi]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  have h1 : (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) 0 = 1 := by
    simp [EuclideanSpace.single]
  rw [h1, one_smul, Fin.val_zero, nsrGkbDelta_zero_smul_nsrGkbP_zero]
/-- **Second matrix-form `NSR-GKB` relation**: `A * Q_k = P_{k+1} * B_k`. -/
theorem mul_nsrGkbQMat_eq_nsrGkbPMat_mul_nsrGkbBidiag (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (k : ℕ) :
    A * nsrGkbQMat A C b k = nsrGkbPMat A C b (k + 1) * nsrGkbBidiag A C b k := by
  refine (toLpLin 2 2 (R := ℝ)).injective (LinearMap.ext fun y ↦ ?_)
  change (A * nsrGkbQMat A C b k).toEuclideanLin y =
    (nsrGkbPMat A C b (k + 1) * nsrGkbBidiag A C b k).toEuclideanLin y
  let T := nullSpaceOp A C
  have hlhs : (A * nsrGkbQMat A C b k).toEuclideanLin y = T (∑ j : Fin k, y j • T.gkbV b j) := by
    rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, ← toEuclideanLin,
      toEuclideanLin_nsrGkbQMat, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, map_smul, nsrGkbQ_eq_coe_gkbV, nullSpaceOp_apply]
  have hsub := T.apply_sum_gkbV_sub_eq b y
  simp only [PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib] at hsub
  have hr0 : (∑ i : Fin (k + 1),
      (T.gkbDelta b 0 • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) i • T.gkbU b i) = b := by
    rw [← nsrGkbDelta_eq_gkbDelta]
    have hfun : (∑ i : Fin (k + 1),
        (nsrGkbDelta A C b 0 • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) i • T.gkbU b i) =
        nsrGkbDelta A C b 0 •
          (nsrGkbPMat A C b (k + 1)).toEuclideanLin (EuclideanSpace.single 0 1) := by
      rw [toEuclideanLin_nsrGkbPMat, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [PiLp.smul_apply, smul_eq_mul, mul_smul, nsrGkbP_eq_gkbU]
    rw [hfun, nsrGkbDelta_zero_smul_nsrGkbPMat_single]
  rw [hr0] at hsub
  rw [hlhs, sub_left_inj.mp hsub, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply,
    ← toEuclideanLin, toEuclideanLin_nsrGkbPMat, nsrGkbBidiag_eq_gkbBidiag]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [nsrGkbP_eq_gkbU]
/-- **Third matrix-form `NSR-GKB` relation**:
`P_{ker C} * Aᵀ * P_{k+1} = Q_k * B_kᵀ + γ_k • q_k e_kᵀ`. -/
theorem nullSpaceProj_mul_transpose_mul_nsrGkbPMat (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (k : ℕ) :
    C.nullSpaceProj * Aᵀ * nsrGkbPMat A C b (k + 1) =
      nsrGkbQMat A C b k * (nsrGkbBidiag A C b k)ᵀ + nsrGkbGamma A C b k •
        Matrix.of fun r (i : Fin (k + 1)) ↦
          (nsrGkbQ A C b k).ofLp r * (if i = Fin.last k then (1 : ℝ) else 0) := by
  refine (toLpLin 2 2 (R := ℝ)).injective (LinearMap.ext fun z ↦ ?_)
  change (C.nullSpaceProj * Aᵀ * nsrGkbPMat A C b (k + 1)).toEuclideanLin z =
    (nsrGkbQMat A C b k * (nsrGkbBidiag A C b k)ᵀ + _).toEuclideanLin z
  let T := nullSpaceOp A C
  have hlhs : (C.nullSpaceProj * Aᵀ * nsrGkbPMat A C b (k + 1)).toEuclideanLin z =
      (((T.adjoint (∑ i : Fin (k + 1), z i • T.gkbU b i) : LinearMap.ker C.toEuclideanLin) :
        EuclideanSpace ℝ n)) := by
    rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, toLpLin_mul_same,
      LinearMap.comp_apply, ← toEuclideanLin, ← toEuclideanLin, ← toEuclideanLin,
      ← coe_adjoint_nullSpaceOp_eq_nullSpaceProj, toEuclideanLin_nsrGkbPMat]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [nsrGkbP_eq_gkbU]
  rw [hlhs, T.adjoint_sum_gkbU_eq b z, Submodule.coe_add, coe_ker_sum, Submodule.coe_smul]
  have h1 : (nsrGkbQMat A C b k * (nsrGkbBidiag A C b k)ᵀ).toEuclideanLin z =
      ∑ j : Fin k, ((((T.gkbBidiag b k)ᴴ.toEuclideanLin z) j • T.gkbV b j :
        LinearMap.ker C.toEuclideanLin) : EuclideanSpace ℝ n) := by
    rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, ← toEuclideanLin,
      toEuclideanLin_nsrGkbQMat, nsrGkbBidiag_eq_gkbBidiag,
      ← conjTranspose_eq_transpose_of_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Submodule.coe_smul, nsrGkbQ_eq_coe_gkbV]
  have h2 : (z (Fin.last k) * T.gkbGamma b k) •
      (((T.gkbV b k : LinearMap.ker C.toEuclideanLin) : EuclideanSpace ℝ n)) =
      (nsrGkbGamma A C b k • Matrix.of fun r (i : Fin (k + 1)) ↦
        (nsrGkbQ A C b k).ofLp r * (if i = Fin.last k then (1 : ℝ) else 0)).toEuclideanLin z := by
    rw [← nsrGkbGamma_eq_gkbGamma, ← nsrGkbQ_eq_coe_gkbV]; apply WithLp.ofLp_injective 2; ext r
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, map_smul, LinearMap.smul_apply,
      toEuclideanLin, toLpLin_apply, mulVec, dotProduct, of_apply, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  exact (congrArg₂ (· + ·) h1.symm h2).trans (by rw [← LinearMap.add_apply, ← map_add])
/-- **Bundled matrix-form `NSR-GKB` relations.** -/
theorem nsrGkb_matrix_relations (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (k : ℕ) :
    nsrGkbDelta A C b 0 •
        (nsrGkbPMat A C b (k + 1)).toEuclideanLin (EuclideanSpace.single 0 1) = b ∧
      A * nsrGkbQMat A C b k = nsrGkbPMat A C b (k + 1) * nsrGkbBidiag A C b k ∧
      C.nullSpaceProj * Aᵀ * nsrGkbPMat A C b (k + 1) =
        nsrGkbQMat A C b k * (nsrGkbBidiag A C b k)ᵀ + nsrGkbGamma A C b k •
          Matrix.of fun r (i : Fin (k + 1)) ↦
            (nsrGkbQ A C b k).ofLp r * (if i = Fin.last k then (1 : ℝ) else 0) :=
  ⟨nsrGkbDelta_zero_smul_nsrGkbPMat_single A C b k,
    mul_nsrGkbQMat_eq_nsrGkbPMat_mul_nsrGkbBidiag A C b k,
    nullSpaceProj_mul_transpose_mul_nsrGkbPMat A C b k⟩
/-- **Full column rank (injectivity) of `nsrGkbBidiag` prior to termination.** -/
theorem injective_toEuclideanLin_nsrGkbBidiag {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) :
    Function.Injective (nsrGkbBidiag A C b k).toEuclideanLin :=
  injective_toEuclideanLin_transpose_rectUpperBidiag fun j ↦ left_ne_zero_of_mul (hnb j j.isLt)
/-- Prior to termination, `(nsrGkbBidiag A C b k).rank = k`. -/
theorem rank_nsrGkbBidiag {A : Matrix m n ℝ} {C : Matrix p n ℝ} {b : EuclideanSpace ℝ m} {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) :
    (nsrGkbBidiag A C b k).rank = k := by
  rw [(nsrGkbBidiag A C b k).rank_eq_finrank_range_toEuclideanLin,
    LinearMap.finrank_range_of_inj (injective_toEuclideanLin_nsrGkbBidiag hnb),
    finrank_euclideanSpace, Fintype.card_fin]
/-- **Isometric subproblem reduction for `NSR-GKB`**:
`‖A (∑_{j < k} y_j • q_j) - b‖ = ‖B_k y - δ₀ e₀‖`. -/
theorem norm_toEuclideanLin_sum_nsrGkbQ_sub_eq {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0)
    (y : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin (∑ j : Fin k, y j • nsrGkbQ A C b j) - b‖ =
      ‖(nsrGkbBidiag A C b k).toEuclideanLin y -
        nsrGkbDelta A C b 0 • EuclideanSpace.single 0 1‖ := by
  have hnb' : ∀ i < k, (nullSpaceOp A C).gkbGamma b i * (nullSpaceOp A C).gkbDelta b i ≠ 0 :=
    fun i hi ↦ by rw [← nsrGkbGamma_eq_gkbGamma, ← nsrGkbDelta_eq_gkbDelta]; exact hnb i hi
  have hlhs : A.toEuclideanLin (∑ j : Fin k, y j • nsrGkbQ A C b j) =
      (nullSpaceOp A C) (∑ j : Fin k, y j • (nullSpaceOp A C).gkbV b j) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, map_smul, nsrGkbQ_eq_coe_gkbV, nullSpaceOp_apply]
  rw [hlhs, nsrGkbBidiag_eq_gkbBidiag, nsrGkbDelta_eq_gkbDelta]
  exact (nullSpaceOp A C).norm_apply_sum_gkbV_sub_eq hnb' y
/-- Coordinate solution `y_k = B_k⁺ (δ₀ e₀)` of the `NSR-GKB` subproblem. -/
noncomputable def nsrGkbCoeff (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  (nsrGkbBidiag A C b k).pinv.toEuclideanLin (nsrGkbDelta A C b 0 • EuclideanSpace.single 0 1)
/-- Definitional formula for `nsrGkbCoeff`. -/
theorem nsrGkbCoeff_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (k : ℕ) :
    nsrGkbCoeff A C b k = (nsrGkbBidiag A C b k).pinv.toEuclideanLin
      (nsrGkbDelta A C b 0 • EuclideanSpace.single 0 1) := by rfl
@[simp, grind =] theorem nsrGkbCoeff_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : nsrGkbCoeff A C b 0 = 0 := Subsingleton.elim _ _
private lemma nsrGkbCoeff_eq_gkbCoeff (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (k : ℕ) : nsrGkbCoeff A C b k = (nullSpaceOp A C).gkbCoeff b k := by
  rw [nsrGkbCoeff_def, LinearMap.gkbCoeff_def, nsrGkbBidiag_eq_gkbBidiag, nsrGkbDelta_eq_gkbDelta]
/-- **`k`-th `NSR-GKB` approximate solution** `x_k = ∑_{j < k} (y_k)_j • q_j`. -/
noncomputable def nsrGkbApprox (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (k : ℕ) : EuclideanSpace ℝ n := ∑ j : Fin k, nsrGkbCoeff A C b k j • nsrGkbQ A C b j
/-- Definitional formula for `nsrGkbApprox`. -/
theorem nsrGkbApprox_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (k : ℕ) :
    nsrGkbApprox A C b k = ∑ j : Fin k, nsrGkbCoeff A C b k j • nsrGkbQ A C b j := by rfl
@[simp, grind =] theorem nsrGkbApprox_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : nsrGkbApprox A C b 0 = 0 := by simp [nsrGkbApprox_def]
/-- Matrix-vector expression `x_k = Q_k y_k` for `nsrGkbApprox`. -/
theorem nsrGkbApprox_eq_toEuclideanLin_nsrGkbQMat (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (k : ℕ) :
    nsrGkbApprox A C b k = (nsrGkbQMat A C b k).toEuclideanLin (nsrGkbCoeff A C b k) :=
  (toEuclideanLin_nsrGkbQMat A C b (nsrGkbCoeff A C b k)).symm
/-- Agreement of `nsrGkbApprox` with the ambient vector of `(nullSpaceOp A C).gkbApprox`. -/
theorem nsrGkbApprox_eq_coe_gkbApprox (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (k : ℕ) : nsrGkbApprox A C b k =
      (((nullSpaceOp A C).gkbApprox b k : LinearMap.ker C.toEuclideanLin) :
        EuclideanSpace ℝ n) := by
  rw [nsrGkbApprox_def, LinearMap.gkbApprox_def, coe_ker_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Submodule.coe_smul, nsrGkbCoeff_eq_gkbCoeff, nsrGkbQ_eq_coe_gkbV]
/-- **Normal-residual norm identity for `NSR-GKB` stopping**: for `0 < k`,
`‖P_{ker C} Aᵀ (A x_k - b)‖₂ = γ_k * δ_k * |(y_k)_{k-1}|`. -/
theorem norm_nullSpaceProj_transpose_residual_nsrGkbApprox (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) {k : ℕ} (hk : 0 < k) :
    ‖C.nullSpaceProj.toEuclideanLin
        (Aᵀ.toEuclideanLin (A.toEuclideanLin (nsrGkbApprox A C b k) - b))‖ =
      nsrGkbGamma A C b k * nsrGkbDelta A C b k *
        |nsrGkbCoeff A C b k ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩| := by
  rw [nsrGkbApprox_eq_coe_gkbApprox, ← nullSpaceOp_apply,
    ← coe_adjoint_nullSpaceOp_eq_nullSpaceProj, Submodule.norm_coe,
    (nullSpaceOp A C).norm_adjoint_residual_gkbApprox b hk, ← nsrGkbGamma_eq_gkbGamma,
    ← nsrGkbDelta_eq_gkbDelta, ← nsrGkbCoeff_eq_gkbCoeff]
/-- **Unconditional exactness of `NSR-GKB` at its termination step.** -/
theorem nsrGkbApprox_nsrGkbTerminateStep (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : nsrGkbApprox A C b (nsrGkbTerminateStep A C b) =
      (nullSpaceRestrictedPinv A C).toEuclideanLin b := by
  rw [nsrGkbApprox_eq_coe_gkbApprox, nsrGkbTerminateStep_def,
    LinearMap.gkbApprox_gkbTerminateStep,
    ← toEuclideanLin_nullSpaceRestrictedPinv_eq_moorePenroseInverse]
/-- **Minimum 2-norm optimality of `NSR-GKB` at termination.** -/
theorem isNullSpaceLSSol_min_norm_nsrGkbApprox_terminateStep (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) :
    let x := nsrGkbApprox A C b (nsrGkbTerminateStep A C b)
    IsNullSpaceLSSol A C b x ∧ ∀ y : EuclideanSpace ℝ n, IsNullSpaceLSSol A C b y → ‖x‖ ≤ ‖y‖ :=
  (eq_nullSpaceRestrictedPinv_iff_isNullSpaceLSSol_and_forall_norm_le A C b _).mp
    (nsrGkbApprox_nsrGkbTerminateStep A C b)
/-- Unique minimum 2-norm characterization of `nsrGkbApprox A C b (nsrGkbTerminateStep A C b)`. -/
theorem eq_nsrGkbApprox_terminateStep_iff_isNullSpaceLSSol_min_norm (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    x = nsrGkbApprox A C b (nsrGkbTerminateStep A C b) ↔ IsNullSpaceLSSol A C b x ∧
      ∀ y : EuclideanSpace ℝ n, IsNullSpaceLSSol A C b y → ‖x‖ ≤ ‖y‖ := by
  rw [nsrGkbApprox_nsrGkbTerminateStep,
    eq_nullSpaceRestrictedPinv_iff_isNullSpaceLSSol_and_forall_norm_le]
end NsrGkbMatrixFormAndExactness
section NsrLsqrIterateDefs
variable {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
/-- **Null Space Restricted LSQR (`NSR-LSQR`) iterate** `nsrLsqrIterate A C b k`. -/
noncomputable def nsrLsqrIterate (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (k : ℕ) : EuclideanSpace ℝ n :=
  (((nullSpaceOp A C).lsqrIterate b k : LinearMap.ker C.toEuclideanLin) : EuclideanSpace ℝ n)
/-- Definitional formula for `nsrLsqrIterate`. -/
theorem nsrLsqrIterate_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (k : ℕ) : nsrLsqrIterate A C b k =
      (((nullSpaceOp A C).lsqrIterate b k : LinearMap.ker C.toEuclideanLin) :
        EuclideanSpace ℝ n) := by rfl
@[simp, grind =] theorem nsrLsqrIterate_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : nsrLsqrIterate A C b 0 = 0 := by simp [nsrLsqrIterate_def]
/-- At termination, `nsrLsqrIterate A C b (nsrGkbTerminateStep A C b)` is the minimum 2-norm
solution of `IsNullSpaceLSSol A C b`. -/
theorem isNullSpaceLSSol_min_norm_nsrLsqrIterate_terminateStep (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    let x₂ := nsrLsqrIterate A C b (nsrGkbTerminateStep A C b)
    IsNullSpaceLSSol A C b x₂ ∧
      ∀ y : EuclideanSpace ℝ n, IsNullSpaceLSSol A C b y → ‖x₂‖ ≤ ‖y‖ := by
  classical
  let T := nullSpaceOp A C; let v₀ := T.moorePenroseInverse b
  have hx₂ : nsrLsqrIterate A C b (nsrGkbTerminateStep A C b) = (v₀ : EuclideanSpace ℝ n) := by
    rw [nsrLsqrIterate_def, nsrGkbTerminateStep_def, T.lsqrIterate_gkbTerminateStep]
  obtain ⟨hadj, horth⟩ := (LinearMap.eq_moorePenroseInverse_apply_iff T b v₀).mp rfl
  change IsNullSpaceLSSol A C b (nsrLsqrIterate A C b (nsrGkbTerminateStep A C b)) ∧ _
  rw [hx₂, isNullSpaceLSSol_and_forall_norm_le_iff_starProjection A C b v₀.2]
  refine ⟨by rw [← coe_adjoint_nullSpaceOp, ← nullSpaceOp_apply, hadj, Submodule.coe_zero], ?_⟩
  rw [Submodule.mem_orthogonal]; rintro z ⟨hzA, hzC⟩
  have hzT : (⟨z, hzC⟩ : LinearMap.ker C.toEuclideanLin) ∈ LinearMap.ker T :=
    LinearMap.mem_ker.mpr (by rw [nullSpaceOp_apply]; exact LinearMap.mem_ker.mp hzA)
  change ⟪(⟨z, hzC⟩ : LinearMap.ker C.toEuclideanLin), v₀⟫_ℝ = 0
  exact Submodule.inner_right_of_mem_orthogonal hzT horth
end NsrLsqrIterateDefs
section NsrLsqrAlgorithm
variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]
/-- **Concrete Euclidean state recursion `(x_k, z_k, φ̄_k, ρ̄_k)` of `NSR-LSQR`.** -/
noncomputable def nsrLsqrState (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    ℕ → EuclideanSpace ℝ n × EuclideanSpace ℝ n × ℝ × ℝ
  | 0 => (0, nsrGkbQ A C b 0, nsrGkbDelta A C b 0, nsrGkbGamma A C b 0)
  | i + 1 =>
      let st := nsrLsqrState A C b i
      let ρ := Real.sqrt (st.2.2.2 ^ 2 + nsrGkbDelta A C b (i + 1) ^ 2)
      let c := st.2.2.2 / ρ; let s := nsrGkbDelta A C b (i + 1) / ρ
      (st.1 + (c * st.2.2.1 / ρ) • st.2.1,
        nsrGkbQ A C b (i + 1) - (s * nsrGkbGamma A C b (i + 1) / ρ) • st.2.1,
        s * st.2.2.1, -c * nsrGkbGamma A C b (i + 1))
/-- Definitional characterization of `nsrLsqrState` at `0` and `i + 1`. -/
theorem nsrLsqrState_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    nsrLsqrState A C b 0 = (0, nsrGkbQ A C b 0, nsrGkbDelta A C b 0, nsrGkbGamma A C b 0) ∧
    ∀ i : ℕ, nsrLsqrState A C b (i + 1) =
      let st := nsrLsqrState A C b i
      let ρ := Real.sqrt (st.2.2.2 ^ 2 + nsrGkbDelta A C b (i + 1) ^ 2)
      let c := st.2.2.2 / ρ; let s := nsrGkbDelta A C b (i + 1) / ρ
      (st.1 + (c * st.2.2.1 / ρ) • st.2.1,
        nsrGkbQ A C b (i + 1) - (s * nsrGkbGamma A C b (i + 1) / ρ) • st.2.1,
        s * st.2.2.1, -c * nsrGkbGamma A C b (i + 1)) := ⟨by rfl, fun _ ↦ by rfl⟩
@[simp] theorem nsrLsqrState_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    nsrLsqrState A C b 0 =
      (0, nsrGkbQ A C b 0, nsrGkbDelta A C b 0, nsrGkbGamma A C b 0) := by rfl
@[simp] theorem nsrLsqrState_succ (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (i : ℕ) : nsrLsqrState A C b (i + 1) =
      let st := nsrLsqrState A C b i
      let ρ := Real.sqrt (st.2.2.2 ^ 2 + nsrGkbDelta A C b (i + 1) ^ 2)
      let c := st.2.2.2 / ρ; let s := nsrGkbDelta A C b (i + 1) / ρ
      (st.1 + (c * st.2.2.1 / ρ) • st.2.1,
        nsrGkbQ A C b (i + 1) - (s * nsrGkbGamma A C b (i + 1) / ρ) • st.2.1,
        s * st.2.2.1, -c * nsrGkbGamma A C b (i + 1)) := by rfl
private lemma nsrLsqrState_eq_operator_lsqrState (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (k : ℕ) :
    let stOp := (nullSpaceOp A C).lsqrState b k
    (nsrLsqrState A C b k).1 = (stOp.1 : EuclideanSpace ℝ n) ∧
      (nsrLsqrState A C b k).2.1 = (stOp.2.1 : EuclideanSpace ℝ n) ∧
      (nsrLsqrState A C b k).2.2.1 = stOp.2.2.1 ∧ (nsrLsqrState A C b k).2.2.2 = stOp.2.2.2 := by
  induction k with
  | zero =>
    simp only [nsrLsqrState_zero, LinearMap.lsqrState_zero, Submodule.coe_zero,
      nsrGkbQ_eq_coe_gkbV, nsrGkbDelta_eq_gkbDelta, nsrGkbGamma_eq_gkbGamma, and_self]
  | succ i ih =>
    rcases ih with ⟨hx, hz, hφ, hρ⟩
    simp only [nsrLsqrState_succ, LinearMap.lsqrState_succ, hx, hz, hφ, hρ,
      nsrGkbDelta_eq_gkbDelta, nsrGkbGamma_eq_gkbGamma, nsrGkbQ_eq_coe_gkbV,
      Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, and_self]
/-- `nsrLsqrIterate A C b k` agrees with `(nsrLsqrState A C b k).1` at every step `k`. -/
theorem nsrLsqrIterate_eq_fst_nsrLsqrState (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (k : ℕ) : nsrLsqrIterate A C b k = (nsrLsqrState A C b k).1 := by
  rw [nsrLsqrIterate_def, LinearMap.lsqrIterate_def]
  exact ((nsrLsqrState_eq_operator_lsqrState A C b k).1).symm
/-- **Equivalence of `NSR-LSQR` and `NSR-GKB` approximations** for `k ≤ nsrGkbTerminateStep`. -/
theorem nsrLsqrIterate_eq_nsrGkbApprox {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {k : ℕ} (hk : k ≤ nsrGkbTerminateStep A C b) :
    nsrLsqrIterate A C b k = nsrGkbApprox A C b k := by
  rw [nsrGkbTerminateStep_def] at hk
  rw [nsrLsqrIterate_def, nsrGkbApprox_eq_coe_gkbApprox,
    (nullSpaceOp A C).lsqrIterate_eq_gkbApprox hk]
/-- **Exact convergence of `NSR-LSQR` at termination.** -/
theorem nsrLsqrIterate_nsrGkbTerminateStep (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : nsrLsqrIterate A C b (nsrGkbTerminateStep A C b) =
      (nullSpaceRestrictedPinv A C).toEuclideanLin b :=
  (nsrLsqrIterate_eq_nsrGkbApprox le_rfl).trans (nsrGkbApprox_nsrGkbTerminateStep A C b)
/-- At termination, `nsrLsqrIterate A C b` equals `lseSecondComp A C b`. -/
theorem nsrLsqrIterate_nsrGkbTerminateStep_eq_lseSecondComp (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) :
    nsrLsqrIterate A C b (nsrGkbTerminateStep A C b) = lseSecondComp A C b := by
  rw [nsrLsqrIterate_nsrGkbTerminateStep, toEuclideanLin_nullSpaceRestrictedPinv_eq_lseSecondComp]
end NsrLsqrAlgorithm
section NullSpaceCLMAndSingularValues
variable {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
/-- **Continuous linear operator form of `nullSpaceOp`**. -/
noncomputable def nullSpaceCLM (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    LinearMap.ker C.toEuclideanLin →L[ℝ] EuclideanSpace ℝ m :=
  (nullSpaceOp A C).toContinuousLinearMap
/-- Definitional formula for `nullSpaceCLM`. -/
theorem nullSpaceCLM_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    nullSpaceCLM A C = (nullSpaceOp A C).toContinuousLinearMap := by rfl
@[simp, grind =] theorem nullSpaceCLM_apply (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (v : LinearMap.ker C.toEuclideanLin) :
    nullSpaceCLM A C v = A.toEuclideanLin (v : EuclideanSpace ℝ n) := by
  rw [nullSpaceCLM_def, LinearMap.coe_toContinuousLinearMap', nullSpaceOp_apply]
namespace IsOrthonormalNullBasis
/-- **Singular-value invariance under any 2-orthonormal null-space basis.** -/
theorem singularValues_mul_eq {t : Type*} [Fintype t] [DecidableEq t] (A : Matrix m n ℝ)
    {C : Matrix p n ℝ} {W : Matrix n t ℝ} (hW : IsOrthonormalNullBasis C W) :
    ((A * W).toEuclideanLin).singularValues = (nullSpaceOp A C).singularValues := by
  rw [hW.toEuclideanLin_mul_eq_comp A]
  exact LinearMap.singularValues_comp_linearIsometryEquiv (nullSpaceOp A C)
    hW.toLinearIsometryEquiv
/-- **Basis-independence of the singular values of `A * W`** across two 2-orthonormal bases. -/
theorem singularValues_mul_eq_singularValues_mul {t₁ t₂ : Type*} [Fintype t₁] [DecidableEq t₁]
    [Fintype t₂] [DecidableEq t₂] (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {W₁ : Matrix n t₁ ℝ} {W₂ : Matrix n t₂ ℝ}
    (hW₁ : IsOrthonormalNullBasis C W₁) (hW₂ : IsOrthonormalNullBasis C W₂) :
    ((A * W₁).toEuclideanLin).singularValues = ((A * W₂).toEuclideanLin).singularValues := by
  rw [hW₁.singularValues_mul_eq A, hW₂.singularValues_mul_eq A]
/-- **Operator norm of `nullSpaceCLM A C` equals the largest singular value of `A * W`.** -/
theorem norm_nullSpaceCLM_eq_singularValues_zero {t : Type*} [Fintype t] [DecidableEq t]
    (A : Matrix m n ℝ) {C : Matrix p n ℝ} {W : Matrix n t ℝ} (hW : IsOrthonormalNullBasis C W) :
    ‖nullSpaceCLM A C‖ = ((A * W).toEuclideanLin).singularValues 0 := by
  rw [nullSpaceCLM_def, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    hW.singularValues_mul_eq A]
end IsOrthonormalNullBasis
end NullSpaceCLMAndSingularValues

/-! ### 2. Krylov Iterative Decomposed Solvers `KIDS-I` and `KIDS-II` -/

section PrivatePinvHelpers
private lemma toEuclideanLin_pinv_eq_moorePenroseInverse {p n : Type*}
    [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
    (C : Matrix p n ℝ) (d : EuclideanSpace ℝ p) :
    C.pinv.toEuclideanLin d = C.toEuclideanLin.moorePenroseInverse d := by
  rw [LinearMap.eq_moorePenroseInverse_apply_iff]
  have hadj : C.toEuclideanLin.adjoint = Cᵀ.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_⟩
  · rw [hadj, map_sub, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      ← LinearMap.comp_apply, ← toLpLin_mul_same, ← conjTranspose_eq_transpose_of_trivial C,
      conjTranspose_mul_self_mul_pinv, sub_self]
  · rw [Submodule.mem_orthogonal]; intro z hz
    have hPz : C.nullSpaceProj.toEuclideanLin z = z := by
      rwa [toEuclideanLin_nullSpaceProj_eq_starProjection_ker, ContinuousLinearMap.coe_coe,
        Submodule.starProjection_eq_self_iff]
    rw [← hPz, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_nullSpaceProj, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nullSpaceProj_mul_pinv, map_zero, LinearMap.zero_apply, inner_zero_right]
end PrivatePinvHelpers
section KidsTwoIterateDefs
variable {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
/-- **Krylov Iterative Decomposed Solver-II (`KIDS-II`) iterate** around `x₁Approx`. -/
noncomputable def kidsTwoIterate (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (x₁Approx : EuclideanSpace ℝ n) (k : ℕ) : EuclideanSpace ℝ n :=
  x₁Approx + nsrLsqrIterate A C (b - A.toEuclideanLin x₁Approx) k
/-- Definitional formula for `kidsTwoIterate`. -/
theorem kidsTwoIterate_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (x₁Approx : EuclideanSpace ℝ n) (k : ℕ) : kidsTwoIterate A C b x₁Approx k =
      x₁Approx + nsrLsqrIterate A C (b - A.toEuclideanLin x₁Approx) k := by rfl
@[simp, grind =] theorem kidsTwoIterate_zero_step (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (x₁Approx : EuclideanSpace ℝ n) :
    kidsTwoIterate A C b x₁Approx 0 = x₁Approx := by simp [kidsTwoIterate_def]
end KidsTwoIterateDefs
section KidsOneAndFullLsqrDefs
variable {m n p : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]
/-- **Krylov Iterative Decomposed Solver-I (`KIDS-I`) iterate** at steps `(k₁, k₂)`. -/
noncomputable def kidsOneIterate (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (k₁ k₂ : ℕ) : EuclideanSpace ℝ n :=
  glsqrIterate A C d k₁ + nsrLsqrIterate A C b k₂
/-- Definitional formula for `kidsOneIterate`. -/
theorem kidsOneIterate_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (k₁ k₂ : ℕ) :
    kidsOneIterate A C b d k₁ k₂ = glsqrIterate A C d k₁ + nsrLsqrIterate A C b k₂ := by rfl
@[simp, grind =] theorem kidsOneIterate_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    kidsOneIterate A C b d 0 0 = 0 := by simp [kidsOneIterate_def]
/-- **Terminated `KIDS-I` solution** at `(glsqrTerminateStep, nsrGkbTerminateStep)`. -/
noncomputable def kidsOneSol (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) : EuclideanSpace ℝ n :=
  kidsOneIterate A C b d (glsqrTerminateStep A C d) (nsrGkbTerminateStep A C b)
/-- Definitional formula for `kidsOneSol`. -/
theorem kidsOneSol_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) : kidsOneSol A C b d =
      kidsOneIterate A C b d (glsqrTerminateStep A C d) (nsrGkbTerminateStep A C b) := by rfl
/-- **Full-LSQR `KIDS-II` iterate** at steps `(k₁, k₂)`. -/
noncomputable def kidsTwoLsqrIterate (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) (k₁ k₂ : ℕ) : EuclideanSpace ℝ n :=
  kidsTwoIterate A C b (C.toEuclideanLin.lsqrIterate d k₁) k₂
/-- Definitional formula for `kidsTwoLsqrIterate`. -/
theorem kidsTwoLsqrIterate_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (k₁ k₂ : ℕ) : kidsTwoLsqrIterate A C b d k₁ k₂ =
      kidsTwoIterate A C b (C.toEuclideanLin.lsqrIterate d k₁) k₂ := by rfl
/-- **Terminated full-LSQR `KIDS-II` solution** with `C⁺ d` computed by LSQR at termination. -/
noncomputable def kidsTwoLsqrSol (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) : EuclideanSpace ℝ n :=
  let x₁ := C.toEuclideanLin.lsqrIterate d (C.toEuclideanLin.gkbTerminateStep d)
  kidsTwoLsqrIterate A C b d (C.toEuclideanLin.gkbTerminateStep d)
    (nsrGkbTerminateStep A C (b - A.toEuclideanLin x₁))
/-- Definitional formula for `kidsTwoLsqrSol`. -/
theorem kidsTwoLsqrSol_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) : kidsTwoLsqrSol A C b d =
      let x₁ := C.toEuclideanLin.lsqrIterate d (C.toEuclideanLin.gkbTerminateStep d)
      kidsTwoLsqrIterate A C b d (C.toEuclideanLin.gkbTerminateStep d)
        (nsrGkbTerminateStep A C (b - A.toEuclideanLin x₁)) := by rfl
end KidsOneAndFullLsqrDefs
section KidsTwoSolDefs
variable {m n p : Type*} [Fintype m] [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
/-- **Terminated `KIDS-II` solution** using `x̃₁† = C.pinv.toEuclideanLin d` and `NSR-LSQR`. -/
noncomputable def kidsTwoSol (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) : EuclideanSpace ℝ n :=
  kidsTwoIterate A C b (C.pinv.toEuclideanLin d)
    (nsrGkbTerminateStep A C (b - A.toEuclideanLin (C.pinv.toEuclideanLin d)))
/-- Definitional formula for `kidsTwoSol`. -/
theorem kidsTwoSol_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) : kidsTwoSol A C b d =
      kidsTwoIterate A C b (C.pinv.toEuclideanLin d)
        (nsrGkbTerminateStep A C (b - A.toEuclideanLin (C.pinv.toEuclideanLin d))) := by rfl
/-- Agreement of the full-LSQR `KIDS-II` solution `kidsTwoLsqrSol` with `kidsTwoSol`. -/
theorem kidsTwoLsqrSol_eq_kidsTwoSol (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    kidsTwoLsqrSol A C b d = kidsTwoSol A C b d := by
  have hx₁ : C.toEuclideanLin.lsqrIterate d (C.toEuclideanLin.gkbTerminateStep d) =
      C.pinv.toEuclideanLin d := by
    rw [C.toEuclideanLin.lsqrIterate_gkbTerminateStep, toEuclideanLin_pinv_eq_moorePenroseInverse]
  rw [kidsTwoLsqrSol_def, kidsTwoLsqrIterate_def, hx₁, ← kidsTwoSol_def]
end KidsTwoSolDefs
section KidsExactness
variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype n] [DecidableEq n]
/-- **Exactness of `KIDS-I` at termination**: `kidsOneSol A C b d = lseMinNormSol A C b d`. -/
theorem kidsOneSol_eq_lseMinNormSol (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) : kidsOneSol A C b d = lseMinNormSol A C b d := by
  rw [kidsOneSol_def, kidsOneIterate_def, glsqrIterate_glsqrTerminateStep_eq_lseFirstComp,
    nsrLsqrIterate_nsrGkbTerminateStep_eq_lseSecondComp, lseMinNormSol_def]
/-- **Exactness of `KIDS-II` at termination**: `kidsTwoSol A C b d = lseMinNormSol A C b d`. -/
theorem kidsTwoSol_eq_lseMinNormSol (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) : kidsTwoSol A C b d = lseMinNormSol A C b d := by
  rw [kidsTwoSol_def, kidsTwoIterate_def, nsrLsqrIterate_nsrGkbTerminateStep,
    ← lseMinNormSol_eq_pinv_add_nullSpaceRestrictedPinv]
/-- Exactness of the full-LSQR `KIDS-II` solution. -/
theorem kidsTwoLsqrSol_eq_lseMinNormSol (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    kidsTwoLsqrSol A C b d = lseMinNormSol A C b d :=
  (kidsTwoLsqrSol_eq_kidsTwoSol A C b d).trans (kidsTwoSol_eq_lseMinNormSol A C b d)
end KidsExactness
section KidsOptimality
variable {m n p : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]
/-- **`KIDS-I` computes the exact minimum 2-norm generalized LSE solution.** -/
theorem isLSESol_min_norm_kidsOneSol (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    IsLSESol A C b d (kidsOneSol A C b d) ∧
      ∀ y : EuclideanSpace ℝ n, IsLSESol A C b d y → ‖kidsOneSol A C b d‖ ≤ ‖y‖ := by
  classical
  exact (eq_lseMinNormSol_iff_isLSESol_and_forall_norm_le A C b d _).mp
    (kidsOneSol_eq_lseMinNormSol A C b d)
/-- Minimum 2-norm LSE optimality of `kidsTwoLsqrSol A C b d`. -/
theorem isLSESol_min_norm_kidsTwoLsqrSol (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    IsLSESol A C b d (kidsTwoLsqrSol A C b d) ∧
      ∀ y : EuclideanSpace ℝ n, IsLSESol A C b d y → ‖kidsTwoLsqrSol A C b d‖ ≤ ‖y‖ := by
  classical
  exact (eq_lseMinNormSol_iff_isLSESol_and_forall_norm_le A C b d _).mp
    (kidsTwoLsqrSol_eq_lseMinNormSol A C b d)
end KidsOptimality
section KidsTwoOptimality
variable {m n p : Type*} [Fintype m] [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
/-- **`KIDS-II` computes the exact minimum 2-norm generalized LSE solution.** -/
theorem isLSESol_min_norm_kidsTwoSol (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    IsLSESol A C b d (kidsTwoSol A C b d) ∧
      ∀ y : EuclideanSpace ℝ n, IsLSESol A C b d y → ‖kidsTwoSol A C b d‖ ≤ ‖y‖ := by
  classical
  exact (eq_lseMinNormSol_iff_isLSESol_and_forall_norm_le A C b d _).mp
    (kidsTwoSol_eq_lseMinNormSol A C b d)
/-- `KIDS-I` and `KIDS-II` produce identical solutions at termination. -/
theorem kidsOneSol_eq_kidsTwoSol (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) : kidsOneSol A C b d = kidsTwoSol A C b d := by
  classical
  exact (kidsOneSol_eq_lseMinNormSol A C b d).trans (kidsTwoSol_eq_lseMinNormSol A C b d).symm
end KidsTwoOptimality
section FinThreeBenchmark
/-- **Non-degenerate `Fin 3` (`m = 2, n = 3, p = 1`) Krylov LSE benchmark.** -/
theorem exists_krylov_lse_benchmark_fin_three :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (C : Matrix (Fin 1) (Fin 3) ℝ)
      (W : Matrix (Fin 3) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (d : EuclideanSpace ℝ (Fin 1)),
      IsOrthonormalNullBasis C W ∧ 0 < ‖nullSpaceCLM A C‖ ∧
        1 ≤ nsrGkbTerminateStep A C b ∧ kidsOneSol A C b d = kidsTwoSol A C b d ∧
        kidsOneSol A C b d ≠ 0 ∧
        glsqrIterate A C d (glsqrTerminateStep A C d) ≠ C.pinv.toEuclideanLin d := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ j = 2) then 1 else 0
  let C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let W : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun r c ↦ if (r = 1 ∧ c = 0) ∨ (r = 2 ∧ c = 1) then 1 else 0
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let d : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hW_orth : Wᵀ * W = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply]
  have hCy : ∀ x : EuclideanSpace ℝ (Fin 3), (C.toEuclideanLin x) 0 = x 0 := fun x ↦ by
    simp [C, toLpLin_apply, mulVec, dotProduct]
  have hWe0 : W.toEuclideanLin (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j <;>
      simp [W, toLpLin_apply, EuclideanSpace.single]
  have hWe1 : W.toEuclideanLin (EuclideanSpace.single 1 1) = EuclideanSpace.single 2 1 := by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j <;>
      simp [W, toLpLin_apply, EuclideanSpace.single]
  have hW_range : LinearMap.range W.toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]; refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, rfl⟩; refine (WithLp.ofLp_injective 2) (funext fun i ↦ ?_); fin_cases i
      change (C.toEuclideanLin (W.toEuclideanLin y)) 0 = 0
      rw [hCy]; simp [W, toLpLin_apply, mulVec, dotProduct]
    · have hx0 : x 0 = 0 := by
        simpa [hCy x] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx
      refine ⟨x 1 • EuclideanSpace.single 0 1 + x 2 • EuclideanSpace.single 1 1, ?_⟩
      rw [map_add, map_smul, map_smul, hWe0, hWe1]
      apply WithLp.ofLp_injective 2; ext j; fin_cases j
      · simpa [EuclideanSpace.single] using hx0.symm
      · simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single]
  have hW : IsOrthonormalNullBasis C W := isOrthonormalNullBasis_iff.mpr ⟨hW_orth, hW_range⟩
  have hAW : A * W = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, W, Matrix.mul_apply]
  have hnorm_pos : 0 < ‖nullSpaceCLM A C‖ := by
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    have he₂_ker : e₂ ∈ LinearMap.ker C.toEuclideanLin := by
      rw [LinearMap.mem_ker]; refine (WithLp.ofLp_injective 2) (funext fun i ↦ ?_)
      fin_cases i; change (C.toEuclideanLin e₂) 0 = 0; rw [hCy]; simp [e₂, EuclideanSpace.single]
    have hv_norm : ‖(⟨e₂, he₂_ker⟩ : LinearMap.ker C.toEuclideanLin)‖ = 1 := by
      simp [e₂, PiLp.norm_single]
    have hAv : nullSpaceCLM A C ⟨e₂, he₂_ker⟩ = EuclideanSpace.single 1 1 := by
      rw [nullSpaceCLM_apply]; apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [A, e₂, toLpLin_apply, EuclideanSpace.single]
    have hle := (nullSpaceCLM A C).le_opNorm ⟨e₂, he₂_ker⟩
    rw [hAv, hv_norm, mul_one] at hle; simp [PiLp.norm_single] at hle; linarith
  have hterm_ge : 1 ≤ nsrGkbTerminateStep A C b := by
    have hb_norm : ‖b‖ = 1 := by simp [b, PiLp.norm_single]
    have hδ0 : nsrGkbDelta A C b 0 = 1 := by rw [nsrGkbDelta_zero, hb_norm]
    have hγ0 : nsrGkbGamma A C b 0 = 1 := by
      rw [← hW.gkbGamma_mul_eq A b 0, hAW]
      have hid : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = LinearMap.id := by
        rw [toEuclideanLin, toLpLin_one]
      rw [hid, LinearMap.gkbGamma_zero, LinearMap.adjoint_id, LinearMap.id_apply, hb_norm,
        inv_one, one_smul, hb_norm]
    by_contra hlt; have h0 : nsrGkbTerminateStep A C b = 0 := by omega
    have hprod := nsrGkbGamma_mul_nsrGkbDelta_terminateStep A C b
    rw [h0, hγ0, hδ0] at hprod; norm_num at hprod
  let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hCu₀ : C.toEuclideanLin u₀ = d := by
    refine (WithLp.ofLp_injective 2) (funext fun i ↦ ?_); fin_cases i
    change (C.toEuclideanLin u₀) 0 = d 0; rw [hCy]; simp [u₀, d, EuclideanSpace.single]
  have hsol_ne : kidsOneSol A C b d ≠ 0 := by
    intro h0; have hlse := (isLSESol_min_norm_kidsOneSol A C b d).1; rw [h0] at hlse
    have hle := isLeastSquaresSol_iff.mp hlse.isLeastSquaresSol u₀
    rw [map_zero, zero_sub, norm_neg, hCu₀, sub_self, norm_zero] at hle
    have hd_norm : ‖d‖ = 1 := by simp [d, PiLp.norm_single]
    linarith
  have hfirst_ne : glsqrIterate A C d (glsqrTerminateStep A C d) ≠ C.pinv.toEuclideanLin d := by
    rw [glsqrIterate_glsqrTerminateStep_eq_lseFirstComp]
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let x₁ : EuclideanSpace ℝ (Fin 3) := u₀ - e₁
    have hCe₁ : C.toEuclideanLin e₁ = 0 := by
      refine (WithLp.ofLp_injective 2) (funext fun i ↦ ?_); fin_cases i
      change (C.toEuclideanLin e₁) 0 = 0; rw [hCy]; simp [e₁, EuclideanSpace.single]
    have hCx₁ : C.toEuclideanLin x₁ = d := by simp [x₁, map_sub, hCu₀, hCe₁]
    have hAx₁ : A.toEuclideanLin x₁ = 0 := by
      have hAu₀ : A.toEuclideanLin u₀ = b := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
          simp [A, u₀, b, toLpLin_apply, EuclideanSpace.single]
      have hAe₁ : A.toEuclideanLin e₁ = b := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
          simp [A, e₁, b, toLpLin_apply, EuclideanSpace.single]
      simp [x₁, map_sub, hAu₀, hAe₁]
    intro heq
    have hpinv_gls : C.IsGLSSol A d (C.pinv.toEuclideanLin d) := heq ▸ isGLSSol_lseFirstComp A C d
    have hleA := (isGLSSol_iff.mp hpinv_gls).2 x₁ (isLeastSquaresSol_of_toEuclideanLin_eq hCx₁)
    rw [hAx₁, norm_zero] at hleA
    have hApinv0 : A.toEuclideanLin (C.pinv.toEuclideanLin d) = 0 :=
      norm_eq_zero.mp (le_antisymm hleA (norm_nonneg _))
    have hu₀_ls : C.IsLeastSquaresSol d u₀ := isLeastSquaresSol_of_toEuclideanLin_eq hCu₀
    have hu₀_eq : u₀ = C.pinv.toEuclideanLin d := by
      refine (norm_eq_norm_pinv_iff_eq hu₀_ls).mp
        (le_antisymm ?_ (norm_pinv_toEuclideanLin_le hu₀_ls))
      set y := C.pinv.toEuclideanLin d
      have hy_le := isLeastSquaresSol_iff.mp (isLeastSquaresSol_pinv C d) u₀
      rw [hCu₀, sub_self, norm_zero] at hy_le
      have hy_eq : C.toEuclideanLin y = d :=
        sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hy_le (norm_nonneg _)))
      have hy0 : y 0 = 1 := by
        simpa [hCy y, d, EuclideanSpace.single] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hy_eq
      rw [show ‖u₀‖ = 1 by simp [u₀, PiLp.norm_single]]
      refine (sq_le_sq₀ zero_le_one (norm_nonneg y)).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hy0]
      simp only [Real.norm_eq_abs, abs_one, one_pow]
      linarith [sq_nonneg |y.ofLp 1|, sq_nonneg |y.ofLp 2|]
    rw [← hu₀_eq] at hApinv0
    have hAu₀_0 : (A.toEuclideanLin u₀) 0 = 1 := by
      simp [A, u₀, toLpLin_apply, EuclideanSpace.single]
    rw [hApinv0] at hAu₀_0; simp at hAu₀_0
  exact ⟨A, C, W, b, d, hW, hnorm_pos, hterm_ge, kidsOneSol_eq_kidsTwoSol A C b d, hsol_ne,
    hfirst_ne⟩
end FinThreeBenchmark

end Papers.arxiv_2501_01655
