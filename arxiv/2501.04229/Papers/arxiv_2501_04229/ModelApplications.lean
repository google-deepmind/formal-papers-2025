module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Ge, Juan Zhang, "Three-precision
   iterative refinement with parameter regularization and prediction for solving large sparse
   linear systems", arXiv:2501.04229v5, https://arxiv.org/abs/2501.04229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
public import Papers.arxiv_2501_04229.GadiConvergence
public import Papers.arxiv_2501_04229.ForwardError
public import Papers.arxiv_2501_04229.BackwardError

import Papers.arxiv_2501_04229.PerturbationBounds

/-!
# Benchmark Model Applications and Joint Non-Vacuity Witness (`arXiv:2501.04229v5`)

Formalizes the three numerical benchmark matrix constructions and GADI convergence verifications
from Section 4 of Jifeng Ge and Juan Zhang, *Three-Precision Iterative Refinement with Parameter
Regularization and Prediction for Solving Large Sparse Linear Systems* (`arXiv:2501.04229v5`,
`docsiamart.tex`, lines 1168–1615), together with a joint
intended-domain non-vacuity witness simultaneously realizing the convergence, perturbation,
forward-error, and backward-error theorems on a non-diagonal, non-symmetric `2 × 2` system with
nonzero perturbations and IEEE FP16/FP64 machine epsilons:

1. **Three-dimensional convection-diffusion equation (Section 4.1)**: `convDiffTridiagX`,
   `convDiffTridiagYZ`, `convDiffMatrix3D`, `convDiffHssH`, `convDiffHssS`, the
   Hermitian/skew-Hermitian splitting identity `convDiffHssH_eq_kroneckerSum3_poissonTridiag`,
   strict accretiveness of `H` and accretiveness of `S`, and global GADI convergence
   `convDiff3D_gadi_converges`.
2. **Continuous-time algebraic Riccati equation (CARE) and inner Newton-Lyapunov GADI step
   (Section 4.2)**: `careResidual`, `careNewtonLyapMap`, the exact quadratic Taylor identity
   `careResidual_add_eq`, `[RCLike 𝕜]` Kronecker accretivity lemmas
   (`isAccretive_kronecker_one_rclike`, `isAccretive_one_kronecker_rclike`,
   `isStrictlyAccretive_kronecker_one_rclike`, `isStrictlyAccretive_one_kronecker_rclike`), and
   inner Lyapunov GADI convergence (`care_newton_inner_gadi_converges`,
   `care_newton_inner_gadi_spectralRadius_lt_one`).
3. **Continuous Sylvester equation and GADI-AB (Section 4.3)**: `sylvesterBenchmarkSkew`,
   `sylvesterBenchmarkMat`, `sylvesterBenchmarkMat_symmPart`, unconditional strict accretiveness
   `isStrictlyAccretive_sylvesterBenchmarkMat`, general `[RCLike 𝕜]` GADI-AB convergence
   `gadiAB_sylvester_converges`, complex spectral radius bound
   `gadiAB_sylvester_spectralRadius_lt_one`, and specialization
   `sylvesterBenchmark_gadiAB_converges`.
4. **Joint intended-domain non-vacuity witness**: `exists_joint_gadiIR_witness_fin_two` verifying
   simultaneous consistency of the GADI convergence theorem, inverse perturbation bounds,
   forward-error contraction, and backward-error bound on `M = poissonTridiag 2`,
   `N = Matrix.of ![![0, 1 / 10], ![-(1 / 10), 0]]`, `α = 1`, `ω = 0`, `u_r = 2 ^ (-11 : ℤ)`,
   `u = u_f = 2 ^ (-53 : ℤ)`, and nonzero `G_k`, `F_k`.

## Main declarations

* `Papers.arxiv_2501_04229.convDiffTridiagX`, `Papers.arxiv_2501_04229.convDiffTridiagYZ`,
  `Papers.arxiv_2501_04229.convDiffMatrix3D`, `Papers.arxiv_2501_04229.convDiffHssH`,
  `Papers.arxiv_2501_04229.convDiffHssS`,
  `Papers.arxiv_2501_04229.convDiffMatrix3D_eq_add_HSS`,
  `Papers.arxiv_2501_04229.convDiffHssH_eq_kroneckerSum3_poissonTridiag`,
  `Papers.arxiv_2501_04229.isStrictlyAccretive_convDiffHssH`,
  `Papers.arxiv_2501_04229.isAccretive_convDiffHssS`,
  `Papers.arxiv_2501_04229.convDiff3D_gadi_converges`.
* `Papers.arxiv_2501_04229.careResidual`, `Papers.arxiv_2501_04229.careNewtonLyapMap`,
  `Papers.arxiv_2501_04229.careResidual_add_eq`,
  `Papers.arxiv_2501_04229.isAccretive_kronecker_one_rclike`,
  `Papers.arxiv_2501_04229.isAccretive_one_kronecker_rclike`,
  `Papers.arxiv_2501_04229.isStrictlyAccretive_kronecker_one_rclike`,
  `Papers.arxiv_2501_04229.isStrictlyAccretive_one_kronecker_rclike`,
  `Papers.arxiv_2501_04229.care_newton_inner_gadi_converges`,
  `Papers.arxiv_2501_04229.care_newton_inner_gadi_spectralRadius_lt_one`.
* `Papers.arxiv_2501_04229.sylvesterBenchmarkSkew`,
  `Papers.arxiv_2501_04229.sylvesterBenchmarkMat`,
  `Papers.arxiv_2501_04229.sylvesterBenchmarkMat_symmPart`,
  `Papers.arxiv_2501_04229.isStrictlyAccretive_sylvesterBenchmarkMat`,
  `Papers.arxiv_2501_04229.gadiAB_sylvester_converges`,
  `Papers.arxiv_2501_04229.gadiAB_sylvester_spectralRadius_lt_one`,
  `Papers.arxiv_2501_04229.sylvesterBenchmark_gadiAB_converges`.
* `Papers.arxiv_2501_04229.exists_joint_gadiIR_witness_fin_two`.

## Source correspondence

* `docsiamart.tex`:
  - Section 4 (`lines 1168–1615`):
  - Section 4.1 (`lines 1174–1200`): `convDiffTridiagX`,
    `convDiffTridiagYZ`, `convDiffMatrix3D`, `convDiffHssH`, `convDiffHssS`,
    `convDiffMatrix3D_eq_add_HSS`, `convDiffHssH_eq_kroneckerSum3_poissonTridiag`,
    `isStrictlyAccretive_convDiffHssH`, `isAccretive_convDiffHssS`, `convDiff3D_gadi_converges`.
  - Section 4.2 (lines 1443–1519): `careResidual`, `careNewtonLyapMap`,
    `careResidual_add_eq`, `care_newton_inner_gadi_converges`,
    `care_newton_inner_gadi_spectralRadius_lt_one`.
  - Section 4.3 (lines 1520–1615): `sylvesterBenchmarkSkew`, `sylvesterBenchmarkMat`,
    `sylvesterBenchmarkMat_symmPart`, `isStrictlyAccretive_sylvesterBenchmarkMat`,
    `gadiAB_sylvester_converges`, `gadiAB_sylvester_spectralRadius_lt_one`,
    `sylvesterBenchmark_gadiAB_converges`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_04229

open Filter Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Shared Private Helpers -/

section Helpers

private lemma isAccretive_of_transpose_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : Sᵀ = -S) : S.IsAccretive := by
  rw [isAccretive_real_iff_dotProduct]
  intro v
  have hsym : v ⬝ᵥ (Sᵀ *ᵥ v) = v ⬝ᵥ (S *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hneg : v ⬝ᵥ (Sᵀ *ᵥ v) = -(v ⬝ᵥ (S *ᵥ v)) := by
    rw [hS, neg_mulVec, dotProduct_neg]
  linarith

private lemma isStrictlyAccretive_of_symmPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hH : ((1 / 2 : ℝ) • (A + Aᵀ)).IsStrictlyAccretive) :
    A.IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff] at hH ⊢
  intro x hx
  have hpos := hH x hx
  have hre := re_inner_hermitianPart A x
  rw [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] at hre
  simpa only [RCLike.re_to_real] using hre.symm ▸ hpos

private lemma norm_toEuclideanLin_le {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  change ‖(toEuclideanCLM (n := ι) (𝕜 := 𝕜) A) x‖ ≤ ‖A‖ * ‖x‖
  simpa only [l2_opNorm_toEuclideanCLM] using
    (toEuclideanCLM (n := ι) (𝕜 := 𝕜) A).le_opNorm x

private lemma l2_opNorm_le_of_forall {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : EuclideanSpace 𝕜 ι, ‖A.toEuclideanLin y‖ ≤ c * ‖y‖) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc h

private lemma l2_opNorm_smul_one_fin_two (c : ℝ) :
    ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = |c| := by
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    simp
  rw [norm_smul, h1, mul_one, Real.norm_eq_abs]

private lemma isUnit_smul_one_fin_two {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  isUnit_iff_exists_inv.mpr ⟨c⁻¹ • 1, by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]⟩

private lemma toEuclideanLin_mul_inv_cancel_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), toLpLin_one, LinearMap.id_apply]

end Helpers

/-! ### Section 4.1: 3D Convection-Diffusion Discretization -/

section ConvectionDiffusion3D

/-- Centered finite-difference `x`-direction tridiagonal factor
`T_x = Tridiag(-1 - r, 6, -1 + r)` of size `n × n` with `r = 1 / (2n + 2)`. -/
noncomputable def convDiffTridiagX (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  tridiagonalMatrix (fun _ ↦ -1 - 1 / (2 * (n : ℝ) + 2)) (fun _ ↦ 6)
    (fun _ ↦ -1 + 1 / (2 * (n : ℝ) + 2)) n

/-- Definitional expansion of `convDiffTridiagX`. -/
theorem convDiffTridiagX_def (n : ℕ) :
    convDiffTridiagX n =
      tridiagonalMatrix (fun _ ↦ -1 - 1 / (2 * (n : ℝ) + 2)) (fun _ ↦ 6)
        (fun _ ↦ -1 + 1 / (2 * (n : ℝ) + 2)) n := by rfl

/-- Entrywise formula for `convDiffTridiagX`. -/
@[simp, grind =]
theorem convDiffTridiagX_apply (n : ℕ) (i j : Fin n) :
    convDiffTridiagX n i j =
      if (i : ℕ) = j then 6
      else if (i : ℕ) + 1 = j then -1 + 1 / (2 * (n : ℝ) + 2)
      else if (i : ℕ) = (j : ℕ) + 1 then -1 - 1 / (2 * (n : ℝ) + 2)
      else 0 := by
  rw [convDiffTridiagX_def, tridiagonalMatrix_apply]

/-- Centered finite-difference `y`- and `z`-direction tridiagonal factor
`T_y = T_z = Tridiag(-1 - r, 0, -1 + r)` of size `n × n` with `r = 1 / (2n + 2)`. -/
noncomputable def convDiffTridiagYZ (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  tridiagonalMatrix (fun _ ↦ -1 - 1 / (2 * (n : ℝ) + 2)) (fun _ ↦ 0)
    (fun _ ↦ -1 + 1 / (2 * (n : ℝ) + 2)) n

/-- Definitional expansion of `convDiffTridiagYZ`. -/
theorem convDiffTridiagYZ_def (n : ℕ) :
    convDiffTridiagYZ n =
      tridiagonalMatrix (fun _ ↦ -1 - 1 / (2 * (n : ℝ) + 2)) (fun _ ↦ 0)
        (fun _ ↦ -1 + 1 / (2 * (n : ℝ) + 2)) n := by rfl

/-- Entrywise formula for `convDiffTridiagYZ`. -/
@[simp, grind =]
theorem convDiffTridiagYZ_apply (n : ℕ) (i j : Fin n) :
    convDiffTridiagYZ n i j =
      if (i : ℕ) = j then 0
      else if (i : ℕ) + 1 = j then -1 + 1 / (2 * (n : ℝ) + 2)
      else if (i : ℕ) = (j : ℕ) + 1 then -1 - 1 / (2 * (n : ℝ) + 2)
      else 0 := by
  rw [convDiffTridiagYZ_def, tridiagonalMatrix_apply]

/-- Three-dimensional centered finite-difference convection-diffusion matrix
`A = T_x ⊗ I ⊗ I + I ⊗ T_y ⊗ I + I ⊗ I ⊗ T_z = kroneckerSum3 T_x T_y T_z`. -/
noncomputable def convDiffMatrix3D (n : ℕ) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℝ :=
  kroneckerSum3 (convDiffTridiagX n) (convDiffTridiagYZ n) (convDiffTridiagYZ n)

/-- Definitional expansion of `convDiffMatrix3D`. -/
theorem convDiffMatrix3D_def (n : ℕ) :
    convDiffMatrix3D n =
      kroneckerSum3 (convDiffTridiagX n) (convDiffTridiagYZ n) (convDiffTridiagYZ n) := by rfl

/-- Entrywise formula for `convDiffMatrix3D`. -/
@[simp, grind =]
theorem convDiffMatrix3D_apply (n : ℕ) (i j : (Fin n × Fin n) × Fin n) :
    convDiffMatrix3D n i j =
      (if i.2 = j.2 then
        (if i.1.2 = j.1.2 then convDiffTridiagX n i.1.1 j.1.1 else 0) +
          (if i.1.1 = j.1.1 then convDiffTridiagYZ n i.1.2 j.1.2 else 0)
      else 0) +
      (if i.1 = j.1 then convDiffTridiagYZ n i.2 j.2 else 0) := by
  rw [convDiffMatrix3D_def, kroneckerSum3_apply]

/-- Symmetric part `H = (1 / 2) • (A + Aᵀ)` in the HSS splitting of `convDiffMatrix3D n`. -/
noncomputable def convDiffHssH (n : ℕ) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℝ :=
  (1 / 2 : ℝ) • (convDiffMatrix3D n + (convDiffMatrix3D n)ᵀ)

/-- Definitional expansion of `convDiffHssH`. -/
theorem convDiffHssH_def (n : ℕ) :
    convDiffHssH n = (1 / 2 : ℝ) • (convDiffMatrix3D n + (convDiffMatrix3D n)ᵀ) := by rfl

/-- Entrywise formula for `convDiffHssH`. -/
@[simp, grind =]
theorem convDiffHssH_apply (n : ℕ) (i j : (Fin n × Fin n) × Fin n) :
    convDiffHssH n i j = (1 / 2 : ℝ) * (convDiffMatrix3D n i j + convDiffMatrix3D n j i) := by
  rw [convDiffHssH_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]

/-- Skew-symmetric part `S = (1 / 2) • (A - Aᵀ)` in the HSS splitting of `convDiffMatrix3D n`. -/
noncomputable def convDiffHssS (n : ℕ) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℝ :=
  (1 / 2 : ℝ) • (convDiffMatrix3D n - (convDiffMatrix3D n)ᵀ)

/-- Definitional expansion of `convDiffHssS`. -/
theorem convDiffHssS_def (n : ℕ) :
    convDiffHssS n = (1 / 2 : ℝ) • (convDiffMatrix3D n - (convDiffMatrix3D n)ᵀ) := by rfl

/-- Entrywise formula for `convDiffHssS`. -/
@[simp, grind =]
theorem convDiffHssS_apply (n : ℕ) (i j : (Fin n × Fin n) × Fin n) :
    convDiffHssS n i j = (1 / 2 : ℝ) * (convDiffMatrix3D n i j - convDiffMatrix3D n j i) := by
  rw [convDiffHssS_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]

/-- Exact HSS decomposition `convDiffMatrix3D n = convDiffHssH n + convDiffHssS n`. -/
theorem convDiffMatrix3D_eq_add_HSS (n : ℕ) :
    convDiffMatrix3D n = convDiffHssH n + convDiffHssS n := by
  rw [convDiffHssH_def, convDiffHssS_def, ← smul_add, add_add_sub_cancel, ← two_smul ℝ,
    smul_smul]
  norm_num

private lemma convDiffTridiagX_symmPart (n : ℕ) :
    (1 / 2 : ℝ) • (convDiffTridiagX n + (convDiffTridiagX n)ᵀ) =
      poissonTridiag n + (4 : ℝ) • 1 := by
  ext i j
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, convDiffTridiagX_apply,
    convDiffTridiagX_apply, Matrix.add_apply, poissonTridiag_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  by_cases h0 : (i : ℕ) = j
  · have hij : i = j := Fin.ext h0
    rw [ite_eq_left h0, ite_eq_left h0.symm, ite_eq_left h0, ite_eq_left hij]
    norm_num
  · have hij : i ≠ j := fun h ↦ h0 (congrArg Fin.val h)
    have h0' : (j : ℕ) ≠ i := fun h ↦ h0 h.symm
    by_cases h1 : (i : ℕ) + 1 = j
    · have h1' : (j : ℕ) + 1 ≠ i := by omega
      have h2' : (j : ℕ) = (i : ℕ) + 1 := h1.symm
      rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0', ite_eq_right h1',
        ite_eq_left h2', ite_eq_right h0, ite_eq_left (Or.inl h1), ite_eq_right hij]
      ring
    · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
      · have h1' : (j : ℕ) + 1 = i := h2.symm
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right h0',
          ite_eq_left h1', ite_eq_right h0, ite_eq_left (Or.inr h1'), ite_eq_right hij]
        ring
      · have h1' : (j : ℕ) + 1 ≠ i := fun h ↦ h2 h.symm
        have h2' : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ h1 h.symm
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h0',
          ite_eq_right h1', ite_eq_right h2', ite_eq_right h0, ite_eq_right (by tauto),
          ite_eq_right hij]
        ring

private lemma convDiffTridiagYZ_symmPart (n : ℕ) :
    (1 / 2 : ℝ) • (convDiffTridiagYZ n + (convDiffTridiagYZ n)ᵀ) =
      poissonTridiag n + (-2 : ℝ) • 1 := by
  ext i j
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, convDiffTridiagYZ_apply,
    convDiffTridiagYZ_apply, Matrix.add_apply, poissonTridiag_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  by_cases h0 : (i : ℕ) = j
  · have hij : i = j := Fin.ext h0
    rw [ite_eq_left h0, ite_eq_left h0.symm, ite_eq_left h0, ite_eq_left hij]
    norm_num
  · have hij : i ≠ j := fun h ↦ h0 (congrArg Fin.val h)
    have h0' : (j : ℕ) ≠ i := fun h ↦ h0 h.symm
    by_cases h1 : (i : ℕ) + 1 = j
    · have h1' : (j : ℕ) + 1 ≠ i := by omega
      have h2' : (j : ℕ) = (i : ℕ) + 1 := h1.symm
      rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0', ite_eq_right h1',
        ite_eq_left h2', ite_eq_right h0, ite_eq_left (Or.inl h1), ite_eq_right hij]
      ring
    · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
      · have h1' : (j : ℕ) + 1 = i := h2.symm
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right h0',
          ite_eq_left h1', ite_eq_right h0, ite_eq_left (Or.inr h1'), ite_eq_right hij]
        ring
      · have h1' : (j : ℕ) + 1 ≠ i := fun h ↦ h2 h.symm
        have h2' : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ h1 h.symm
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h0',
          ite_eq_right h1', ite_eq_right h2', ite_eq_right h0, ite_eq_right (by tauto),
          ite_eq_right hij]
        ring

private lemma kroneckerSum_add_smul_one {m n R : Type*} [CommRing R]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (B : Matrix n n R) (c₁ c₂ : R) :
    kroneckerSum (A + c₁ • 1) (B + c₂ • 1) = kroneckerSum A B + (c₁ + c₂) • 1 := by
  rw [kroneckerSum_def, kroneckerSum_def, add_kronecker, kronecker_add, smul_kronecker,
    kronecker_smul, one_kronecker_one, add_smul]
  abel

/-- The symmetric part `convDiffHssH n` of the 3D convection-diffusion matrix equals the
3-factor Kronecker sum of `poissonTridiag n`. -/
theorem convDiffHssH_eq_kroneckerSum3_poissonTridiag (n : ℕ) :
    convDiffHssH n = kroneckerSum3 (poissonTridiag n) (poissonTridiag n) (poissonTridiag n) := by
  rw [convDiffHssH_def, convDiffMatrix3D_def, kroneckerSum3_def, transpose_kroneckerSum,
    transpose_kroneckerSum, kroneckerSum_add_kroneckerSum, kroneckerSum_add_kroneckerSum,
    smul_kroneckerSum, smul_kroneckerSum, convDiffTridiagX_symmPart, convDiffTridiagYZ_symmPart,
    kroneckerSum_add_smul_one, kroneckerSum_add_smul_one, ← kroneckerSum3_def]
  norm_num

/-- The symmetric part `convDiffHssH n` is strictly accretive for every `n : ℕ`. -/
theorem isStrictlyAccretive_convDiffHssH (n : ℕ) : (convDiffHssH n).IsStrictlyAccretive := by
  rw [convDiffHssH_eq_kroneckerSum3_poissonTridiag, kroneckerSum3_def]
  have hp : (poissonTridiag n).IsStrictlyAccretive := (posDef_poissonTridiag n).isStrictlyAccretive
  exact isStrictlyAccretive_kroneckerSum_of_left
    (isStrictlyAccretive_kroneckerSum_of_left hp hp.isAccretive) hp.isAccretive

/-- The skew-symmetric part `convDiffHssS n` is accretive for every `n : ℕ`. -/
theorem isAccretive_convDiffHssS (n : ℕ) : (convDiffHssS n).IsAccretive := by
  refine isAccretive_of_transpose_eq_neg ?_
  rw [convDiffHssS_def, transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]

/-- **3D convection-diffusion GADI convergence**: for every grid size `n : ℕ`, `0 < α`, and
`0 ≤ ω < 2`, `convDiffMatrix3D n` is nonsingular, the complexified HSS GADI iteration matrix has
spectral radius strictly less than `1`, and the GADI iterates converge to
`(convDiffMatrix3D n)⁻¹ *ᵥ b` for every right-hand side `b` and initial guess `x₀`. -/
theorem convDiff3D_gadi_converges (n : ℕ) {α ω : ℝ} (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) :
    IsUnit (convDiffMatrix3D n) ∧
      spectralRadius ℂ
        ((gadiIterMatrix (convDiffHssH n) (convDiffHssS n) α ω).map (algebraMap ℝ ℂ)) < 1 ∧
      ∀ b x₀ : ((Fin n × Fin n) × Fin n) → ℝ,
        Tendsto (fun k : ℕ ↦ (gadiStep (convDiffHssH n) (convDiffHssS n) α ω b)^[k] x₀)
          atTop (nhds ((convDiffMatrix3D n)⁻¹ *ᵥ b)) := by
  have hMN : (convDiffHssH n).IsStrictlyAccretive ∧ (convDiffHssS n).IsAccretive :=
    ⟨isStrictlyAccretive_convDiffHssH n, isAccretive_convDiffHssS n⟩
  have hunit : IsUnit (convDiffMatrix3D n) := by
    rw [convDiffMatrix3D_eq_add_HSS]
    exact isUnit_add_of_accretive_splitting (Or.inl hMN)
  have hrho :
      spectralRadius ℂ
        ((gadiIterMatrix (convDiffHssH n) (convDiffHssS n) α ω).map (algebraMap ℝ ℂ)) < 1 :=
    spectralRadius_map_gadiIterMatrix_lt_one (Or.inl hMN) hα hω0 hω2
  refine ⟨hunit, hrho, fun b x₀ ↦ ?_⟩
  rw [convDiffMatrix3D_eq_add_HSS]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    tendsto_gadiStep_iterate (𝕜 := ℝ) (Or.inl hMN) hα hω0 hω2 b x₀

end ConvectionDiffusion3D

/-! ### Section 4.2: CARE Equation and Newton-GADI Inner Lyapunov Step -/

section CareNewtonGadi

/-- Continuous-time algebraic Riccati equation (CARE) residual
`R(X) = Aᵀ * X + X * A - X * K * X + Q`. -/
def careResidual {n : ℕ} {𝕜 : Type*} [Ring 𝕜] (A K Q X : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Aᵀ * X + X * A - X * K * X + Q

/-- Definitional expansion of `careResidual`. -/
theorem careResidual_def {n : ℕ} {𝕜 : Type*} [Ring 𝕜] (A K Q X : Matrix (Fin n) (Fin n) 𝕜) :
    careResidual A K Q X = Aᵀ * X + X * A - X * K * X + Q := by rfl

/-- Entrywise formula for `careResidual`. -/
@[simp, grind =]
theorem careResidual_apply {n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (A K Q X : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin n) :
    careResidual A K Q X i j = (Aᵀ * X) i j + (X * A) i j - (X * K * X) i j + Q i j := by rfl

/-- Fréchet derivative of `careResidual A K Q` at `X_k`, expressed as the additive Sylvester
linear map `ΔX ↦ (Aᵀ - X_k * K) * ΔX + ΔX * (A - K * X_k)`. -/
def careNewtonLyapMap {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] (A K X_k : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜 :=
  sylvesterAddLinearMap (Aᵀ - X_k * K) (A - K * X_k)ᵀ

/-- Definitional expansion of `careNewtonLyapMap`. -/
theorem careNewtonLyapMap_def {n : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A K X_k : Matrix (Fin n) (Fin n) 𝕜) :
    careNewtonLyapMap A K X_k = sylvesterAddLinearMap (Aᵀ - X_k * K) (A - K * X_k)ᵀ := by rfl

/-- Evaluating `careNewtonLyapMap A K X_k` on `ΔX` yields
`(Aᵀ - X_k * K) * ΔX + ΔX * (A - K * X_k)`. -/
@[simp, grind =]
theorem careNewtonLyapMap_apply {n : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A K X_k ΔX : Matrix (Fin n) (Fin n) 𝕜) :
    careNewtonLyapMap A K X_k ΔX = (Aᵀ - X_k * K) * ΔX + ΔX * (A - K * X_k) := by
  rw [careNewtonLyapMap_def, sylvesterAddLinearMap_apply, Matrix.transpose_transpose]

/-- Exact quadratic expansion of `careResidual` around `X`:
`careResidual A K Q (X + ΔX) = careResidual A K Q X + careNewtonLyapMap A K X ΔX - ΔX * K * ΔX`.
-/
theorem careResidual_add_eq {n : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A K Q X ΔX : Matrix (Fin n) (Fin n) 𝕜) :
    careResidual A K Q (X + ΔX) =
      careResidual A K Q X + careNewtonLyapMap A K X ΔX - ΔX * K * ΔX := by
  rw [careResidual_def, careResidual_def, careNewtonLyapMap_apply]
  noncomm_ring

section RCLikeKroneckerAccretive

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma star_dotProduct_kronecker_one_mulVec [DecidableEq n]
    (A : Matrix m m 𝕜) (w : m × n → 𝕜) :
    star w ⬝ᵥ ((A ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ w) =
      ∑ j : n, star (fun i : m ↦ w (i, j)) ⬝ᵥ (A *ᵥ fun i : m ↦ w (i, j)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Pi.star_apply]
  rw [Finset.sum_comm]

private lemma star_dotProduct_one_kronecker_mulVec [DecidableEq m]
    (B : Matrix n n 𝕜) (w : m × n → 𝕜) :
    star w ⬝ᵥ (((1 : Matrix m m 𝕜) ⊗ₖ B) *ᵥ w) =
      ∑ i : m, star (fun j : n ↦ w (i, j)) ⬝ᵥ (B *ᵥ fun j : n ↦ w (i, j)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

variable [DecidableEq m] [DecidableEq n]

/-- Over `[RCLike 𝕜]`, if `A : Matrix m m 𝕜` is accretive, then `A ⊗ₖ 1` is accretive on
`m × n`. -/
theorem isAccretive_kronecker_one_rclike {A : Matrix m m 𝕜} (hA : A.IsAccretive) :
    (A ⊗ₖ (1 : Matrix n n 𝕜)).IsAccretive := by
  rw [isAccretive_iff_dotProduct] at hA ⊢
  intro w
  rw [star_dotProduct_kronecker_one_mulVec, map_sum]
  exact Finset.sum_nonneg fun j _ ↦ hA (fun i ↦ w (i, j))

/-- Over `[RCLike 𝕜]`, if `B : Matrix n n 𝕜` is accretive, then `1 ⊗ₖ B` is accretive on
`m × n`. -/
theorem isAccretive_one_kronecker_rclike {B : Matrix n n 𝕜} (hB : B.IsAccretive) :
    ((1 : Matrix m m 𝕜) ⊗ₖ B).IsAccretive := by
  rw [isAccretive_iff_dotProduct] at hB ⊢
  intro w
  rw [star_dotProduct_one_kronecker_mulVec, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ hB (fun j ↦ w (i, j))

/-- Over `[RCLike 𝕜]`, if `A : Matrix m m 𝕜` is strictly accretive, then `A ⊗ₖ 1` is strictly
accretive on `m × n`. -/
theorem isStrictlyAccretive_kronecker_one_rclike {A : Matrix m m 𝕜} (hA : A.IsStrictlyAccretive) :
    (A ⊗ₖ (1 : Matrix n n 𝕜)).IsStrictlyAccretive := by
  have hA_acc := isAccretive_iff_dotProduct.mp hA.isAccretive
  rw [isStrictlyAccretive_iff_dotProduct] at hA ⊢
  intro w hw
  rw [star_dotProduct_kronecker_one_mulVec, map_sum]
  have ⟨⟨i₀, j₀⟩, hij₀⟩ : ∃ p : m × n, w p ≠ 0 := Function.ne_iff.mp hw
  have hcol_ne : (fun i : m ↦ w (i, j₀)) ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 i₀)
  exact Finset.sum_pos' (fun j _ ↦ hA_acc (fun i ↦ w (i, j)))
    ⟨j₀, Finset.mem_univ j₀, hA _ hcol_ne⟩

/-- Over `[RCLike 𝕜]`, if `B : Matrix n n 𝕜` is strictly accretive, then `1 ⊗ₖ B` is strictly
accretive on `m × n`. -/
theorem isStrictlyAccretive_one_kronecker_rclike {B : Matrix n n 𝕜} (hB : B.IsStrictlyAccretive) :
    ((1 : Matrix m m 𝕜) ⊗ₖ B).IsStrictlyAccretive := by
  have hB_acc := isAccretive_iff_dotProduct.mp hB.isAccretive
  rw [isStrictlyAccretive_iff_dotProduct] at hB ⊢
  intro w hw
  rw [star_dotProduct_one_kronecker_mulVec, map_sum]
  have ⟨⟨i₀, j₀⟩, hij₀⟩ : ∃ p : m × n, w p ≠ 0 := Function.ne_iff.mp hw
  have hrow_ne : (fun j : n ↦ w (i₀, j)) ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 j₀)
  exact Finset.sum_pos' (fun i _ ↦ hB_acc (fun j ↦ w (i, j)))
    ⟨i₀, Finset.mem_univ i₀, hB _ hrow_ne⟩

end RCLikeKroneckerAccretive

private lemma care_newton_lyap_splitting_accretive {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A K X_k : Matrix (Fin n) (Fin n) 𝕜)
    (hAcc : ((-(Aᵀ - X_k * K)).IsStrictlyAccretive ∧ (-(A - K * X_k)ᵀ).IsAccretive) ∨
      ((-(Aᵀ - X_k * K)).IsAccretive ∧ (-(A - K * X_k)ᵀ).IsStrictlyAccretive)) :
    let M_lyap : Matrix (Fin n × Fin n) (Fin n × Fin n) 𝕜 := (-(A - K * X_k)ᵀ) ⊗ₖ 1
    let N_lyap : Matrix (Fin n × Fin n) (Fin n × Fin n) 𝕜 := 1 ⊗ₖ (-(Aᵀ - X_k * K))
    (M_lyap.IsStrictlyAccretive ∧ N_lyap.IsAccretive) ∨
      (M_lyap.IsAccretive ∧ N_lyap.IsStrictlyAccretive) := by
  rcases hAcc with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact Or.inr ⟨isAccretive_kronecker_one_rclike hR, isStrictlyAccretive_one_kronecker_rclike hL⟩
  · exact Or.inl ⟨isStrictlyAccretive_kronecker_one_rclike hR, isAccretive_one_kronecker_rclike hL⟩

private lemma vec_neg_careNewtonLyapMap {n : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A K X_k ΔX : Matrix (Fin n) (Fin n) 𝕜) :
    -(careNewtonLyapMap A K X_k ΔX).vec =
      ((-(A - K * X_k)ᵀ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) 𝕜) +
        (1 : Matrix (Fin n) (Fin n) 𝕜) ⊗ₖ (-(Aᵀ - X_k * K))) *ᵥ ΔX.vec := by
  rw [careNewtonLyapMap_def, vec_sylvesterAddLinearMap, kroneckerSum_def, ← neg_mulVec]
  congr 1
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.neg_apply, Matrix.add_apply, kronecker_apply, neg_add_rev]
  ring

/-- **Newton-CARE inner Lyapunov GADI convergence**: over `[RCLike 𝕜]`, whenever the negated
closed-loop factors `-(Aᵀ - X_k * K)` and `-(A - K * X_k)ᵀ` are accretive with at least one
strictly accretive, the vectorized Newton-Lyapunov operator has an accretive GADI splitting
`M_lyap = (-(A - K * X_k)ᵀ) ⊗ₖ 1`, `N_lyap = 1 ⊗ₖ (-(Aᵀ - X_k * K))`, `M_lyap + N_lyap` is
nonsingular, every CARE Newton step `careNewtonLyapMap A K X_k ΔX = -careResidual A K Q X_k`
admits a unique solution, and the GADI iterates converge for all `0 < α` and `0 ≤ ω < 2`. -/
theorem care_newton_inner_gadi_converges {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A K X_k : Matrix (Fin n) (Fin n) 𝕜)
    (hAcc : ((-(Aᵀ - X_k * K)).IsStrictlyAccretive ∧ (-(A - K * X_k)ᵀ).IsAccretive) ∨
      ((-(Aᵀ - X_k * K)).IsAccretive ∧ (-(A - K * X_k)ᵀ).IsStrictlyAccretive))
    {α ω : ℝ} (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) :
    let M_lyap : Matrix (Fin n × Fin n) (Fin n × Fin n) 𝕜 := (-(A - K * X_k)ᵀ) ⊗ₖ 1
    let N_lyap : Matrix (Fin n × Fin n) (Fin n × Fin n) 𝕜 := 1 ⊗ₖ (-(Aᵀ - X_k * K))
    (∀ ΔX : Matrix (Fin n) (Fin n) 𝕜,
      -(careNewtonLyapMap A K X_k ΔX).vec = (M_lyap + N_lyap) *ᵥ ΔX.vec) ∧
    IsUnit (M_lyap + N_lyap) ∧
    (∀ Q : Matrix (Fin n) (Fin n) 𝕜,
      ∃! ΔX : Matrix (Fin n) (Fin n) 𝕜,
        careNewtonLyapMap A K X_k ΔX = -careResidual A K Q X_k) ∧
    (∀ (Q ΔX : Matrix (Fin n) (Fin n) 𝕜),
      careNewtonLyapMap A K X_k ΔX = -careResidual A K Q X_k →
        ∀ x₀ : Fin n × Fin n → 𝕜,
          Tendsto
            (fun k : ℕ ↦
              (gadiStep M_lyap N_lyap (α : 𝕜) (ω : 𝕜) (careResidual A K Q X_k).vec)^[k] x₀)
            atTop (nhds ΔX.vec)) ∧
    (∀ b x₀ : Fin n × Fin n → 𝕜,
      Tendsto (fun k : ℕ ↦ (gadiStep M_lyap N_lyap (α : 𝕜) (ω : 𝕜) b)^[k] x₀)
        atTop (nhds ((M_lyap + N_lyap)⁻¹ *ᵥ b))) := by
  dsimp only
  set M_lyap : Matrix (Fin n × Fin n) (Fin n × Fin n) 𝕜 := (-(A - K * X_k)ᵀ) ⊗ₖ 1
  set N_lyap : Matrix (Fin n × Fin n) (Fin n × Fin n) 𝕜 := 1 ⊗ₖ (-(Aᵀ - X_k * K))
  have hMN := care_newton_lyap_splitting_accretive A K X_k hAcc
  have hunit : IsUnit (M_lyap + N_lyap) := isUnit_add_of_accretive_splitting hMN
  have hbij : Function.Bijective (M_lyap + N_lyap).mulVec :=
    ⟨mulVec_injective_iff_isUnit.mpr hunit, mulVec_surjective_iff_isUnit.mpr hunit⟩
  refine ⟨vec_neg_careNewtonLyapMap A K X_k, hunit, fun Q ↦ ?_, fun Q ΔX hΔX x₀ ↦ ?_,
    fun b x₀ ↦ tendsto_gadiStep_iterate hMN hα hω0 hω2 b x₀⟩
  · obtain ⟨v, hv, hv_uniq⟩ := hbij.existsUnique (careResidual A K Q X_k).vec
    let ΔX : Matrix (Fin n) (Fin n) 𝕜 := (vecLinearEquiv 𝕜 (Fin n) (Fin n)).symm v
    have hΔX_vec : ΔX.vec = v := by
      simp [ΔX, ← coe_vecLinearEquiv]
    have hΔX_eq : careNewtonLyapMap A K X_k ΔX = -careResidual A K Q X_k := by
      apply vec_inj.mp
      apply neg_injective
      rw [vec_neg_careNewtonLyapMap, hΔX_vec, hv, vec_neg, neg_neg]
    refine ⟨ΔX, hΔX_eq, fun ΔX' hΔX' ↦ ?_⟩
    apply vec_inj.mp
    rw [hΔX_vec]
    refine hv_uniq ΔX'.vec ?_
    dsimp only [M_lyap, N_lyap]
    rw [← vec_neg_careNewtonLyapMap, hΔX', vec_neg, neg_neg]
  · have hmul : (M_lyap + N_lyap) *ᵥ ΔX.vec = (careResidual A K Q X_k).vec := by
      dsimp only [M_lyap, N_lyap]
      rw [← vec_neg_careNewtonLyapMap, hΔX, vec_neg, neg_neg]
    exact tendsto_gadiStep_iterate_of_mulVec_eq rfl hMN hα hω0 hω2 hmul x₀

/-- **Complex CARE Newton-Lyapunov GADI spectral radius bound**: over `ℂ`, under the accretive
splitting hypotheses of `care_newton_inner_gadi_converges`, the inner GADI iteration matrix has
spectral radius strictly less than `1` for all `0 < α` and `0 ≤ ω < 2`. -/
theorem care_newton_inner_gadi_spectralRadius_lt_one {n : ℕ}
    (A K X_k : Matrix (Fin n) (Fin n) ℂ)
    (hAcc : ((-(Aᵀ - X_k * K)).IsStrictlyAccretive ∧ (-(A - K * X_k)ᵀ).IsAccretive) ∨
      ((-(Aᵀ - X_k * K)).IsAccretive ∧ (-(A - K * X_k)ᵀ).IsStrictlyAccretive))
    {α ω : ℝ} (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) :
    let M_lyap : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := (-(A - K * X_k)ᵀ) ⊗ₖ 1
    let N_lyap : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := 1 ⊗ₖ (-(Aᵀ - X_k * K))
    spectralRadius ℂ (gadiIterMatrix M_lyap N_lyap (α : ℂ) (ω : ℂ)) < 1 :=
  spectralRadius_gadiIterMatrix_lt_one (care_newton_lyap_splitting_accretive A K X_k hAcc)
    hα hω0 hω2

end CareNewtonGadi

/-! ### Section 4.3: Continuous Sylvester Equation and GADI-AB -/

section SylvesterBenchmark

/-- Skew-symmetric tridiagonal benchmark matrix `N = Tridiag(1 / 2, 0, -1 / 2)` of size
`n × n`. -/
noncomputable def sylvesterBenchmarkSkew (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  tridiagonalMatrix (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 0) (fun _ ↦ -(1 / 2 : ℝ)) n

/-- Definitional expansion of `sylvesterBenchmarkSkew`. -/
theorem sylvesterBenchmarkSkew_def (n : ℕ) :
    sylvesterBenchmarkSkew n =
      tridiagonalMatrix (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 0) (fun _ ↦ -(1 / 2 : ℝ)) n := by rfl

/-- Entrywise formula for `sylvesterBenchmarkSkew`. -/
@[simp, grind =]
theorem sylvesterBenchmarkSkew_apply (n : ℕ) (i j : Fin n) :
    sylvesterBenchmarkSkew n i j =
      if (i : ℕ) = j then 0
      else if (i : ℕ) + 1 = j then -(1 / 2 : ℝ)
      else if (i : ℕ) = (j : ℕ) + 1 then (1 / 2 : ℝ)
      else 0 := by
  rw [sylvesterBenchmarkSkew_def, tridiagonalMatrix_apply]

/-- Sylvester benchmark matrix
`A = B = poissonTridiag n + (2 * r) • sylvesterBenchmarkSkew n + (100 / (n + 1) ^ 2) • 1`. -/
noncomputable def sylvesterBenchmarkMat (n : ℕ) (r : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  poissonTridiag n + (2 * r) • sylvesterBenchmarkSkew n + (100 / ((n : ℝ) + 1) ^ 2) • 1

/-- Definitional expansion of `sylvesterBenchmarkMat`. -/
theorem sylvesterBenchmarkMat_def (n : ℕ) (r : ℝ) :
    sylvesterBenchmarkMat n r =
      poissonTridiag n + (2 * r) • sylvesterBenchmarkSkew n + (100 / ((n : ℝ) + 1) ^ 2) • 1 := by
  rfl

/-- Entrywise formula for `sylvesterBenchmarkMat`. -/
@[simp, grind =]
theorem sylvesterBenchmarkMat_apply (n : ℕ) (r : ℝ) (i j : Fin n) :
    sylvesterBenchmarkMat n r i j =
      poissonTridiag n i j + (2 * r) * sylvesterBenchmarkSkew n i j +
        (if i = j then 100 / ((n : ℝ) + 1) ^ 2 else 0) := by
  rw [sylvesterBenchmarkMat_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]

private lemma sylvesterBenchmarkSkew_transpose (n : ℕ) :
    (sylvesterBenchmarkSkew n)ᵀ = -sylvesterBenchmarkSkew n := by
  rw [sylvesterBenchmarkSkew_def, tridiagonalMatrix_transpose]
  ext i j
  rw [Matrix.neg_apply, tridiagonalMatrix_apply, tridiagonalMatrix_apply]
  split_ifs <;> ring

/-- Symmetric part of `sylvesterBenchmarkMat n r` equals
`poissonTridiag n + (100 / ((n : ℝ) + 1) ^ 2) • 1`. -/
theorem sylvesterBenchmarkMat_symmPart (n : ℕ) (r : ℝ) :
    (1 / 2 : ℝ) • (sylvesterBenchmarkMat n r + (sylvesterBenchmarkMat n r)ᵀ) =
      poissonTridiag n + (100 / ((n : ℝ) + 1) ^ 2) • 1 := by
  rw [sylvesterBenchmarkMat_def, transpose_add, transpose_add, (isSymm_poissonTridiag n).eq,
    transpose_smul, sylvesterBenchmarkSkew_transpose, smul_neg, transpose_smul, transpose_one]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- `sylvesterBenchmarkMat n r` is strictly accretive for all `n : ℕ` and `r : ℝ`. -/
theorem isStrictlyAccretive_sylvesterBenchmarkMat (n : ℕ) (r : ℝ) :
    (sylvesterBenchmarkMat n r).IsStrictlyAccretive := by
  refine isStrictlyAccretive_of_symmPart ?_
  rw [sylvesterBenchmarkMat_symmPart]
  exact (posDef_poissonTridiag n).isStrictlyAccretive.add_isAccretive
    (isAccretive_one.smul (by positivity))

private lemma star_dotProduct_transpose_mulVec {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (B : Matrix n n 𝕜) (v : n → 𝕜) :
    star v ⬝ᵥ (Bᵀ *ᵥ v) = star (star v) ⬝ᵥ (B *ᵥ star v) := by
  rw [star_star]
  simp only [dotProduct, mulVec, transpose_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma isAccretive_transpose_rclike {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {B : Matrix n n 𝕜} (hB : B.IsAccretive) : Bᵀ.IsAccretive := by
  rw [isAccretive_iff_dotProduct] at hB ⊢
  intro v
  rw [star_dotProduct_transpose_mulVec]
  exact hB (star v)

private lemma isStrictlyAccretive_transpose_rclike {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.IsStrictlyAccretive) :
    Bᵀ.IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff_dotProduct] at hB ⊢
  intro v hv
  rw [star_dotProduct_transpose_mulVec]
  exact hB (star v) fun h ↦ hv (by simpa using congrArg star h)

private lemma gadiAB_splitting_accretive {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin m) (Fin m) 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜}
    (hAB : (A.IsStrictlyAccretive ∧ B.IsAccretive) ∨
      (A.IsAccretive ∧ B.IsStrictlyAccretive)) :
    let M_AB : Matrix (Fin n × Fin m) (Fin n × Fin m) 𝕜 := Bᵀ ⊗ₖ 1
    let N_AB : Matrix (Fin n × Fin m) (Fin n × Fin m) 𝕜 := 1 ⊗ₖ A
    (M_AB.IsStrictlyAccretive ∧ N_AB.IsAccretive) ∨
      (M_AB.IsAccretive ∧ N_AB.IsStrictlyAccretive) := by
  rcases hAB with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact Or.inr ⟨isAccretive_kronecker_one_rclike (isAccretive_transpose_rclike hB),
      isStrictlyAccretive_one_kronecker_rclike hA⟩
  · exact Or.inl
      ⟨isStrictlyAccretive_kronecker_one_rclike (isStrictlyAccretive_transpose_rclike hB),
      isAccretive_one_kronecker_rclike hA⟩

/-- **General GADI-AB convergence for continuous Sylvester equations**: over `[RCLike 𝕜]`, whenever
`A` and `B` are accretive matrices with at least one strictly accretive, the GADI-AB splitting
`M_AB = Bᵀ ⊗ₖ 1`, `N_AB = 1 ⊗ₖ A` vectorizes `X ↦ A * X + X * B`, makes `M_AB + N_AB`
nonsingular, ensures strict contraction of the `gadiS N_AB (α : 𝕜)`-conjugate iteration matrix,
guarantees a unique solution `X` of `A * X + X * B + C = 0`, and yields convergence of
`gadiStep M_AB N_AB (α : 𝕜) (ω : 𝕜) (-C.vec)` to `X.vec` for every `0 < α`, `0 ≤ ω < 2`, and
`x₀`. -/
theorem gadiAB_sylvester_converges {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin m) (Fin m) 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜}
    (hAB : (A.IsStrictlyAccretive ∧ B.IsAccretive) ∨
      (A.IsAccretive ∧ B.IsStrictlyAccretive))
    {α ω : ℝ} (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) (C : Matrix (Fin m) (Fin n) 𝕜) :
    let M_AB : Matrix (Fin n × Fin m) (Fin n × Fin m) 𝕜 := Bᵀ ⊗ₖ 1
    let N_AB : Matrix (Fin n × Fin m) (Fin n × Fin m) 𝕜 := 1 ⊗ₖ A
    (∀ X : Matrix (Fin m) (Fin n) 𝕜,
      (sylvesterAddLinearMap A Bᵀ X).vec = (M_AB + N_AB) *ᵥ X.vec) ∧
    IsUnit (M_AB + N_AB) ∧
    ‖gadiS N_AB (α : 𝕜) * gadiIterMatrix M_AB N_AB (α : 𝕜) (ω : 𝕜) *
        (gadiS N_AB (α : 𝕜))⁻¹‖ < 1 ∧
    (∃! X : Matrix (Fin m) (Fin n) 𝕜, A * X + X * B + C = 0) ∧
    ∀ X : Matrix (Fin m) (Fin n) 𝕜, A * X + X * B + C = 0 →
      ∀ x₀ : Fin n × Fin m → 𝕜,
        Tendsto (fun k : ℕ ↦ (gadiStep M_AB N_AB (α : 𝕜) (ω : 𝕜) (-C.vec))^[k] x₀)
          atTop (nhds X.vec) := by
  dsimp only
  set M_AB : Matrix (Fin n × Fin m) (Fin n × Fin m) 𝕜 := Bᵀ ⊗ₖ 1
  set N_AB : Matrix (Fin n × Fin m) (Fin n × Fin m) 𝕜 := 1 ⊗ₖ A
  have hMN := gadiAB_splitting_accretive hAB
  have hvec : ∀ X : Matrix (Fin m) (Fin n) 𝕜,
      (sylvesterAddLinearMap A Bᵀ X).vec = (M_AB + N_AB) *ᵥ X.vec := fun X ↦ by
    rw [vec_sylvesterAddLinearMap, kroneckerSum_def]
  have hunit : IsUnit (M_AB + N_AB) := isUnit_add_of_accretive_splitting hMN
  have hnorm :
      ‖gadiS N_AB (α : 𝕜) * gadiIterMatrix M_AB N_AB (α : 𝕜) (ω : 𝕜) *
          (gadiS N_AB (α : 𝕜))⁻¹‖ < 1 :=
    l2_opNorm_gadiS_mul_gadiIterMatrix_mul_inv_lt_one hMN hα hω0 hω2
  have hbij : Function.Bijective (M_AB + N_AB).mulVec :=
    ⟨mulVec_injective_iff_isUnit.mpr hunit, mulVec_surjective_iff_isUnit.mpr hunit⟩
  have huniq : ∃! X : Matrix (Fin m) (Fin n) 𝕜, A * X + X * B + C = 0 := by
    obtain ⟨v, hv, hv_uniq⟩ := hbij.existsUnique (-C.vec)
    let X : Matrix (Fin m) (Fin n) 𝕜 := (vecLinearEquiv 𝕜 (Fin m) (Fin n)).symm v
    have hX_vec : X.vec = v := by simp [X, ← coe_vecLinearEquiv]
    have hX_eq : A * X + X * B + C = 0 := by
      refine add_eq_zero_iff_eq_neg.mpr (vec_inj.mp ?_)
      calc
        (A * X + X * B).vec = (sylvesterAddLinearMap A Bᵀ X).vec := by
          rw [sylvesterAddLinearMap_apply, Matrix.transpose_transpose]
        _ = (M_AB + N_AB) *ᵥ X.vec := hvec X
        _ = -C.vec := by rw [hX_vec, hv]
        _ = (-C).vec := (vec_neg C).symm
    refine ⟨X, hX_eq, fun X' hX' ↦ ?_⟩
    apply vec_inj.mp
    rw [hX_vec]
    refine hv_uniq X'.vec ?_
    dsimp only at hX' ⊢
    rw [← hvec, sylvesterAddLinearMap_apply, Matrix.transpose_transpose, ← vec_neg,
      eq_neg_of_add_eq_zero_left hX']
  refine ⟨hvec, hunit, hnorm, huniq, fun X hX x₀ ↦ ?_⟩
  have hmul : (M_AB + N_AB) *ᵥ X.vec = -C.vec := by
    rw [← hvec, sylvesterAddLinearMap_apply, Matrix.transpose_transpose, ← vec_neg,
      eq_neg_of_add_eq_zero_left hX]
  exact tendsto_gadiStep_iterate_of_mulVec_eq rfl hMN hα hω0 hω2 hmul x₀

/-- **Complex GADI-AB Sylvester spectral radius bound**: over `ℂ`, under the accretive splitting
hypotheses of `gadiAB_sylvester_converges`, the GADI-AB iteration matrix has spectral radius
strictly less than `1` for all `0 < α` and `0 ≤ ω < 2`. -/
theorem gadiAB_sylvester_spectralRadius_lt_one {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hAB : (A.IsStrictlyAccretive ∧ B.IsAccretive) ∨
      (A.IsAccretive ∧ B.IsStrictlyAccretive))
    {α ω : ℝ} (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) :
    let M_AB : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := Bᵀ ⊗ₖ 1
    let N_AB : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := 1 ⊗ₖ A
    spectralRadius ℂ (gadiIterMatrix M_AB N_AB (α : ℂ) (ω : ℂ)) < 1 :=
  spectralRadius_gadiIterMatrix_lt_one (gadiAB_splitting_accretive hAB) hα hω0 hω2

/-- **Sylvester benchmark GADI-AB convergence**: specialization of `gadiAB_sylvester_converges`
to `A = B = sylvesterBenchmarkMat n r` for all `n : ℕ`, `r : ℝ`, `0 < α`, and `0 ≤ ω < 2`. -/
theorem sylvesterBenchmark_gadiAB_converges (n : ℕ) (r : ℝ) {α ω : ℝ}
    (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) (C : Matrix (Fin n) (Fin n) ℝ) :
    let A := sylvesterBenchmarkMat n r
    let M_AB : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := Aᵀ ⊗ₖ 1
    let N_AB : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := 1 ⊗ₖ A
    IsUnit (M_AB + N_AB) ∧
    spectralRadius ℂ ((gadiIterMatrix M_AB N_AB α ω).map (algebraMap ℝ ℂ)) < 1 ∧
    (∃! X : Matrix (Fin n) (Fin n) ℝ, A * X + X * A + C = 0) ∧
    ∀ X : Matrix (Fin n) (Fin n) ℝ, A * X + X * A + C = 0 →
      ∀ x₀ : Fin n × Fin n → ℝ,
        Tendsto (fun k : ℕ ↦ (gadiStep M_AB N_AB α ω (-C.vec))^[k] x₀)
          atTop (nhds X.vec) := by
  have hA := isStrictlyAccretive_sylvesterBenchmarkMat n r
  obtain ⟨-, hunit, -, huniq, htend⟩ :=
    gadiAB_sylvester_converges (Or.inl ⟨hA, hA.isAccretive⟩) hα hω0 hω2 C
  have hrho :
      spectralRadius ℂ
        ((gadiIterMatrix ((sylvesterBenchmarkMat n r)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
          ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ sylvesterBenchmarkMat n r) α ω).map
          (algebraMap ℝ ℂ)) < 1 :=
    spectralRadius_map_gadiIterMatrix_lt_one
      (gadiAB_splitting_accretive (Or.inl ⟨hA, hA.isAccretive⟩)) hα hω0 hω2
  exact ⟨hunit, hrho, huniq, by simpa only [RCLike.ofReal_real_eq_id, id_eq] using htend⟩

end SylvesterBenchmark

/-! ### Joint Intended-Domain Non-Vacuity Witness (`Fin 2`) -/

section JointWitness

/-- **Joint intended-domain non-vacuity witness on `Fin 2`**: simultaneously realizes the
accretive GADI convergence hypotheses, nonsingularity of `A`, `gadiH M α`, and `gadiS N α`,
spectral radius and `‖gadiIterMatrix M N α ω‖ ≤ 1 / 2`, backward-stability inverse perturbation
bounds for `H` and `S` with nonzero perturbations `G_k` and `F_k` and IEEE FP16/FP64 machine
epsilons (`u_r = 2 ^ (-11 : ℤ)`, `u = u_f = 2 ^ (-53 : ℤ)`), forward-error contraction
`gadiAlphaF < 1`, the forward-error bound, and the backward-error bound (`γ = 10`) on the
non-diagonal, non-symmetric matrix
`A = poissonTridiag 2 + Matrix.of ![![0, 1 / 10], ![-(1 / 10), 0]]`. -/
theorem exists_joint_gadiIR_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := poissonTridiag 2
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (1 / 10 : ℝ)], ![-(1 / 10), 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := M + N
    let α : ℝ := 1
    let ω : ℝ := 0
    let u_r : ℝ := (2 : ℝ) ^ (-11 : ℤ)
    let u_f : ℝ := (2 : ℝ) ^ (-53 : ℤ)
    let u : ℝ := (2 : ℝ) ^ (-53 : ℤ)
    let φ : ℝ := 1
    let ψ : ℝ := 1
    let φ₂ : ℝ := 1
    let G_k : Matrix (Fin 2) (Fin 2) ℝ := ((2 : ℝ) ^ (-12 : ℤ) : ℝ) • 1
    let F_k : Matrix (Fin 2) (Fin 2) ℝ := ((2 : ℝ) ^ (-12 : ℤ) : ℝ) • 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin x
    let xk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let drk : EuclideanSpace ℝ (Fin 2) := 0
    let dxk : EuclideanSpace ℝ (Fin 2) := 0
    let rk : EuclideanSpace ℝ (Fin 2) := b - A.toEuclideanLin xk + drk
    let zk : EuclideanSpace ℝ (Fin 2) := (gadiH M α + G_k)⁻¹.toEuclideanLin rk
    let yk : EuclideanSpace ℝ (Fin 2) :=
      (gadiS N α + F_k)⁻¹.toEuclideanLin (((2 - ω) * α) • zk)
    let xk1 : EuclideanSpace ℝ (Fin 2) := xk + yk + dxk
    let H := gadiH M α
    let S := gadiS N α
    let θ_bound :=
      gadiPerturbBound ψ S.l2CondNumber u_r + gadiPerturbBound φ H.l2CondNumber u_r +
        gadiPerturbBound ψ S.l2CondNumber u_r * gadiPerturbBound φ H.l2CondNumber u_r
    let hatK := gadiHatKappa H S α
    let P := rightPerturbFactor S F_k
    let Q := rightPerturbFactor H G_k
    let lam_res := ‖A * gadiIterMatrix M N α ω * A⁻¹‖
    let γ : ℝ := 10
    M.IsStrictlyAccretive ∧ N.IsAccretive ∧
      M 0 1 ≠ 0 ∧ A ≠ Aᵀ ∧ G_k ≠ 0 ∧ F_k ≠ 0 ∧
      IsUnit A ∧ IsUnit H ∧ IsUnit S ∧
      spectralRadius ℂ ((gadiIterMatrix M N α ω).map (algebraMap ℝ ℂ)) < 1 ∧
      ‖gadiIterMatrix M N α ω‖ ≤ 1 / 2 ∧
      ‖G_k‖ ≤ φ * u_r * ‖H‖ ∧ φ * u_r * H.l2CondNumber < 1 / 2 ∧
      ‖F_k‖ ≤ ψ * u_r * ‖S‖ ∧ ψ * u_r * S.l2CondNumber < 1 / 2 ∧
      gadiAlphaF (1 / 2) θ_bound hatK φ₂ u u_r u_f ω < 1 ∧
      xk ≠ 0 ∧ xk1 ≠ 0 ∧
      ‖x - xk1‖ ≤ gadiAlphaF (1 / 2) θ_bound hatK φ₂ u u_r u_f ω * ‖x - xk‖ +
        gadiBetaF hatK φ₂ u u_r u_f ω * ‖x‖ ∧
      ‖P‖ < 1 ∧ ‖Q‖ < 1 ∧
      ‖b - A.toEuclideanLin xk1‖ / (‖A‖ * ‖xk1‖) ≤
        gadiAlphaB γ lam_res (gadiEta P Q) hatK u_r u_f ω *
            (‖b - A.toEuclideanLin xk‖ / (‖A‖ * ‖xk‖)) +
          gadiBetaB γ hatK φ₂ u u_r u_f ω := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := poissonTridiag 2
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (1 / 10 : ℝ)], ![-(1 / 10), 0]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := M + N
  let α : ℝ := 1
  let ω : ℝ := 0
  let u_r : ℝ := (2 : ℝ) ^ (-11 : ℤ)
  let u_f : ℝ := (2 : ℝ) ^ (-53 : ℤ)
  let u : ℝ := (2 : ℝ) ^ (-53 : ℤ)
  let φ : ℝ := 1
  let ψ : ℝ := 1
  let φ₂ : ℝ := 1
  let G_k : Matrix (Fin 2) (Fin 2) ℝ := ((2 : ℝ) ^ (-12 : ℤ) : ℝ) • 1
  let F_k : Matrix (Fin 2) (Fin 2) ℝ := ((2 : ℝ) ^ (-12 : ℤ) : ℝ) • 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin x
  let xk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let drk : EuclideanSpace ℝ (Fin 2) := 0
  let dxk : EuclideanSpace ℝ (Fin 2) := 0
  let rk : EuclideanSpace ℝ (Fin 2) := b - A.toEuclideanLin xk + drk
  let zk : EuclideanSpace ℝ (Fin 2) := (gadiH M α + G_k)⁻¹.toEuclideanLin rk
  let yk : EuclideanSpace ℝ (Fin 2) :=
    (gadiS N α + F_k)⁻¹.toEuclideanLin (((2 - ω) * α) • zk)
  let xk1 : EuclideanSpace ℝ (Fin 2) := xk + yk + dxk
  let H := gadiH M α
  let S := gadiS N α
  have hM : M.IsStrictlyAccretive := (posDef_poissonTridiag 2).isStrictlyAccretive
  have hN : N.IsAccretive := by
    refine isAccretive_of_transpose_eq_neg ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N]
  have hM01 : M 0 1 ≠ 0 := by simp [M, poissonTridiag_apply]
  have hA_nonsymm : A ≠ Aᵀ := by
    intro heq
    have h01 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 1) heq
    simp [A, M, N, poissonTridiag_apply] at h01
    norm_num at h01
  have hGk_ne : G_k ≠ 0 := by
    intro heq
    have h00 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) heq
    simp [G_k] at h00
  have hFk_ne : F_k ≠ 0 := by
    intro heq
    have h00 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) heq
    simp [F_k] at h00
  have hA_unit : IsUnit A := isUnit_add_of_accretive_splitting (Or.inl ⟨hM, hN⟩)
  have hH_unit : IsUnit H := isUnit_gadiH_of_isAccretive hM.isAccretive one_pos
  have hS_unit : IsUnit S := isUnit_gadiS_of_isAccretive hN one_pos
  have hrho : spectralRadius ℂ ((gadiIterMatrix M N α ω).map (algebraMap ℝ ℂ)) < 1 :=
    spectralRadius_map_gadiIterMatrix_lt_one (Or.inl ⟨hM, hN⟩) one_pos le_rfl zero_lt_two
  have hH_eq : H = Matrix.of ![![(3 : ℝ), -1], ![-1, 3]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, gadiH_apply, M, α, poissonTridiag_apply] <;> norm_num
  have hH_inv : H⁻¹ = Matrix.of ![![(3 / 8 : ℝ), 1 / 8], ![1 / 8, 3 / 8]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hH_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hH_norm : ‖H‖ = 4 := by
    have hle : ‖H‖ ≤ 4 := by
      refine l2_opNorm_le_of_forall (by norm_num) fun v ↦ ?_
      have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
      have hHv_sq : ‖H.toEuclideanLin v‖ ^ 2 = (3 * v 0 - v 1) ^ 2 + (-v 0 + 3 * v 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, toLpLin_apply, hH_eq, mulVec, dotProduct,
          Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
        ring
      have hsq : ‖H.toEuclideanLin v‖ ^ 2 ≤ (4 * ‖v‖) ^ 2 := by
        rw [mul_pow, hv_sq, hHv_sq]
        have hdiff : (4 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) -
            ((3 * v 0 - v 1) ^ 2 + (-v 0 + 3 * v 1) ^ 2) = 6 * (v 0 + v 1) ^ 2 := by ring
        linarith [sq_nonneg (v 0 + v 1)]
      nlinarith [norm_nonneg (H.toEuclideanLin v), norm_nonneg v]
    have hge : 4 ≤ ‖H‖ := by
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
      have hw_norm : ‖w‖ = Real.sqrt 2 := by
        have hsq : ‖w‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w]; norm_num
        rw [← hsq, Real.sqrt_sq (norm_nonneg w)]
      have hHw_norm : ‖H.toEuclideanLin w‖ = 4 * Real.sqrt 2 := by
        have hsq : ‖H.toEuclideanLin w‖ ^ 2 = 32 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [w, toLpLin_apply, hH_eq]
          norm_num
        have h32 : Real.sqrt 32 = 4 * Real.sqrt 2 := by
          rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
        rw [← h32, ← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hle_w := norm_toEuclideanLin_le H w
      rw [hHw_norm, hw_norm] at hle_w
      have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      nlinarith
    exact le_antisymm hle hge
  have hH_inv_le : ‖H⁻¹‖ ≤ 1 / 2 := by
    refine l2_opNorm_le_of_forall (by norm_num) fun v ↦ ?_
    have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
    have hHiv_sq : ‖H⁻¹.toEuclideanLin v‖ ^ 2 =
        ((3 * v 0 + v 1) / 8) ^ 2 + ((v 0 + 3 * v 1) / 8) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, toLpLin_apply, hH_inv, mulVec, dotProduct,
        Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
      ring
    have hsq : ‖H⁻¹.toEuclideanLin v‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖v‖) ^ 2 := by
      rw [mul_pow, hv_sq, hHiv_sq]
      have hdiff : (1 / 2 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) -
          (((3 * v 0 + v 1) / 8) ^ 2 + ((v 0 + 3 * v 1) / 8) ^ 2) =
          3 * (v 0 - v 1) ^ 2 / 32 := by ring
      linarith [sq_nonneg (v 0 - v 1)]
    nlinarith [norm_nonneg (H⁻¹.toEuclideanLin v), norm_nonneg v]
  have hκH_le : H.l2CondNumber ≤ 2 := by
    rw [l2CondNumber_def, hH_norm]
    linarith
  have hS_eq : S = Matrix.of ![![(1 : ℝ), 1 / 10], ![-(1 / 10), 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, gadiS_apply, N, α]
  have hS_mul_St : Sᵀ * S = (101 / 100 : ℝ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hS_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS_St : S * Sᵀ = (101 / 100 : ℝ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hS_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS_inv : S⁻¹ = (100 / 101 : ℝ) • Sᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, hS_St, smul_smul]
    norm_num
  have hS_norm : ‖S‖ = Real.sqrt (101 / 100) := by
    have hsq : ‖S‖ * ‖S‖ = 101 / 100 := by
      rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hS_mul_St,
        l2_opNorm_smul_one_fin_two]
      norm_num
    rw [← sq] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg S)]
  have hS_inv_mul : (S⁻¹)ᴴ * S⁻¹ = (100 / 101 : ℝ) • 1 := by
    rw [conjTranspose_eq_transpose_of_trivial, hS_inv, transpose_smul, transpose_transpose,
      smul_mul_smul_comm, hS_St, smul_smul]
    norm_num
  have hS_inv_norm : ‖S⁻¹‖ = Real.sqrt (100 / 101) := by
    have hsq : ‖S⁻¹‖ * ‖S⁻¹‖ = 100 / 101 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hS_inv_mul, l2_opNorm_smul_one_fin_two]
      norm_num
    rw [← sq] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg S⁻¹)]
  have hκS_eq : S.l2CondNumber = 1 := by
    rw [l2CondNumber_def, hS_norm, hS_inv_norm, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have h1N_eq : (1 - N) = Sᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, hS_eq]
  have h1N_norm : ‖1 - N‖ = Real.sqrt (101 / 100) := by
    rw [h1N_eq, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose, hS_norm]
  have hVM_eq : H⁻¹ * (1 - M) = Matrix.of ![![-(1 / 4 : ℝ), 1 / 4], ![1 / 4, -(1 / 4)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hH_inv, M, poissonTridiag_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hVM_le : ‖H⁻¹ * (1 - M)‖ ≤ 1 / 2 := by
    refine l2_opNorm_le_of_forall (by norm_num) fun v ↦ ?_
    have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
    have hVMv_sq : ‖(H⁻¹ * (1 - M)).toEuclideanLin v‖ ^ 2 =
        ((-v 0 + v 1) / 4) ^ 2 + ((v 0 - v 1) / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, toLpLin_apply, hVM_eq, mulVec, dotProduct,
        Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
      ring
    have hsq : ‖(H⁻¹ * (1 - M)).toEuclideanLin v‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖v‖) ^ 2 := by
      rw [mul_pow, hv_sq, hVMv_sq]
      have hdiff : (1 / 2 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) -
          (((-v 0 + v 1) / 4) ^ 2 + ((v 0 - v 1) / 4) ^ 2) = (v 0 + v 1) ^ 2 / 8 := by ring
      linarith [sq_nonneg (v 0 + v 1)]
    nlinarith [norm_nonneg ((H⁻¹ * (1 - M)).toEuclideanLin v), norm_nonneg v]
  have hT_fac : gadiIterMatrix M N α ω = S⁻¹ * (H⁻¹ * (1 - M)) * (1 - N) := by
    rw [gadiIterMatrix_eq_inv_gadiS_mul_inv_gadiH]
    have hnum : (α ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M * N - ((1 - ω) * α) • (M + N) =
        (1 - M) * (1 - N) := by
      dsimp only [α, ω]
      norm_num
      noncomm_ring
    rw [show gadiS N α = S from rfl, show gadiH M α = H from rfl, hnum]
    simp only [Matrix.mul_assoc]
  have hT_le : ‖gadiIterMatrix M N α ω‖ ≤ 1 / 2 := by
    rw [hT_fac]
    have h12 := (norm_mul_le (S⁻¹ * (H⁻¹ * (1 - M))) (1 - N)).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le S⁻¹ (H⁻¹ * (1 - M))) (norm_nonneg (1 - N)))
    have hS1N : ‖S⁻¹‖ * ‖1 - N‖ = 1 := by
      rw [hS_inv_norm, h1N_norm, ← Real.sqrt_mul (by norm_num)]
      norm_num
    calc
      ‖S⁻¹ * (H⁻¹ * (1 - M)) * (1 - N)‖ ≤ ‖S⁻¹‖ * ‖H⁻¹ * (1 - M)‖ * ‖1 - N‖ := h12
      _ = (‖S⁻¹‖ * ‖1 - N‖) * ‖H⁻¹ * (1 - M)‖ := by ring
      _ = ‖H⁻¹ * (1 - M)‖ := by rw [hS1N, one_mul]
      _ ≤ 1 / 2 := hVM_le
  have hGk_norm : ‖G_k‖ = (2 : ℝ) ^ (-12 : ℤ) := by
    dsimp only [G_k]
    rw [l2_opNorm_smul_one_fin_two, abs_of_pos (by positivity)]
  have hFk_norm : ‖F_k‖ = (2 : ℝ) ^ (-12 : ℤ) := by
    dsimp only [F_k]
    rw [l2_opNorm_smul_one_fin_two, abs_of_pos (by positivity)]
  have hG_cond : ‖G_k‖ ≤ φ * u_r * ‖H‖ := by
    rw [hGk_norm, hH_norm]
    dsimp only [φ, u_r]
    norm_num
  have hφ_lt : φ * u_r * H.l2CondNumber < 1 / 2 := by
    have hle : φ * u_r * H.l2CondNumber ≤ 1 * (2 : ℝ) ^ (-11 : ℤ) * 2 := by gcongr
    linarith [show (1 : ℝ) * (2 : ℝ) ^ (-11 : ℤ) * 2 < 1 / 2 by norm_num]
  have hS_norm_ge : 1 ≤ ‖S‖ := by
    rw [hS_norm]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hF_cond : ‖F_k‖ ≤ ψ * u_r * ‖S‖ := by
    rw [hFk_norm]
    have h1 : (2 : ℝ) ^ (-12 : ℤ) ≤ ψ * u_r * 1 := by
      dsimp only [ψ, u_r]; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left hS_norm_ge (by dsimp only [ψ, u_r]; positivity))
  have hψ_lt : ψ * u_r * S.l2CondNumber < 1 / 2 := by
    rw [hκS_eq]
    dsimp only [ψ, u_r]
    norm_num
  have hhatK_le : gadiHatKappa H S α ≤ 7 / 2 := by
    rw [gadiHatKappa_def, hH_norm, hκS_eq, mul_one]
    dsimp only [α]
    have hdiv : (1 * 4 + 1 * ‖S‖ + 2 * 1 ^ 2) / (4 * ‖S‖) ≤ 7 / 4 := by
      have hS_pos : 0 < ‖S‖ := lt_of_lt_of_le zero_lt_one hS_norm_ge
      rw [div_le_iff₀ (by positivity)]
      linarith [hS_norm_ge]
    calc
      H.l2CondNumber * ((1 * 4 + 1 * ‖S‖ + 2 * 1 ^ 2) / (4 * ‖S‖))
        ≤ 2 * (7 / 4) := mul_le_mul hκH_le hdiv (by positivity) (by norm_num)
      _ = 7 / 2 := by norm_num
  have hφ_cond_le : φ * H.l2CondNumber * u_r ≤ 1 / 1024 := by
    have hcomm : φ * H.l2CondNumber * u_r = φ * u_r * H.l2CondNumber := by ring
    rw [hcomm]
    have h1 : φ * u_r * H.l2CondNumber ≤ 1 * (2 : ℝ) ^ (-11 : ℤ) * 2 := by gcongr
    exact h1.trans (by norm_num)
  have hbL_le : gadiPerturbBound φ H.l2CondNumber u_r ≤ 1 / 1023 := by
    rw [gadiPerturbBound_def]
    have hden : 0 < 1 - φ * H.l2CondNumber * u_r :=
      sub_pos.mpr (lt_of_le_of_lt hφ_cond_le (by norm_num))
    rw [div_le_iff₀ hden]
    linarith [hφ_cond_le]
  have hbJ_le : gadiPerturbBound ψ S.l2CondNumber u_r ≤ 1 / 2047 := by
    rw [gadiPerturbBound_def, hκS_eq]
    dsimp only [ψ, u_r]
    norm_num
  have hφ_lt1 : φ * H.l2CondNumber * u_r < 1 := lt_of_le_of_lt hφ_cond_le (by norm_num)
  have hψ_lt1 : ψ * S.l2CondNumber * u_r < 1 := by
    rw [hκS_eq]
    dsimp only [ψ, u_r]
    norm_num
  have hbL_nn : 0 ≤ gadiPerturbBound φ H.l2CondNumber u_r :=
    gadiPerturbBound_nonneg (mul_nonneg (mul_nonneg (by norm_num) H.l2CondNumber_nonneg)
      (by dsimp only [u_r]; positivity)) hφ_lt1
  have hbJ_nn : 0 ≤ gadiPerturbBound ψ S.l2CondNumber u_r :=
    gadiPerturbBound_nonneg (mul_nonneg (mul_nonneg (by norm_num) S.l2CondNumber_nonneg)
      (by dsimp only [u_r]; positivity)) hψ_lt1
  set θ_bound :=
    gadiPerturbBound ψ S.l2CondNumber u_r + gadiPerturbBound φ H.l2CondNumber u_r +
      gadiPerturbBound ψ S.l2CondNumber u_r * gadiPerturbBound φ H.l2CondNumber u_r
  have hθ_nn : 0 ≤ θ_bound := by dsimp only [θ_bound]; positivity
  have hθ_le : θ_bound ≤ 1 / 600 := by
    have hprod : gadiPerturbBound ψ S.l2CondNumber u_r * gadiPerturbBound φ H.l2CondNumber u_r ≤
        (1 / 2047 : ℝ) * (1 / 1023) := mul_le_mul hbJ_le hbL_le hbL_nn (by norm_num)
    dsimp only [θ_bound]
    linarith
  have hhatK_nn : 0 ≤ gadiHatKappa H S α := gadiHatKappa_nonneg H S one_pos.le
  have hu_nn : 0 ≤ u := zpow_nonneg zero_le_two (-53)
  have huf_nn : 0 ≤ u_f := zpow_nonneg zero_le_two (-53)
  have hur_eq : u_r = 1 / 2048 := by dsimp only [u_r]; norm_num
  have hu_le : u ≤ 1 / 2048 :=
    (zpow_le_zpow_right₀ one_le_two (by norm_num : (-53 : ℤ) ≤ -11)).trans_eq (by norm_num)
  have huf_le : u_f ≤ 1 / 2048 := hu_le
  have h1ur_le : 1 + u_r ≤ 2 := by rw [hur_eq]; norm_num
  have h1uf_le : 1 + u_f ≤ 2 := by dsimp only [u_f]; norm_num
  have hαF_lt : gadiAlphaF (1 / 2) θ_bound (gadiHatKappa H S α) φ₂ u u_r u_f ω < 3 / 4 := by
    rw [gadiAlphaF_def]
    have h2ω : 2 - ω = 2 := by dsimp only [ω]; ring
    have hφ₂_eq : φ₂ = 1 := rfl
    rw [h2ω, hφ₂_eq]
    have h1 : 2 * θ_bound * gadiHatKappa H S α ≤ 2 * (1 / 600) * (7 / 2) := by gcongr
    have h2 : 4 * 2 * 1 * gadiHatKappa H S α * u * (1 + u_r) * (1 + u_f) ≤
        4 * 2 * 1 * (7 / 2) * (1 / 2048) * 2 * 2 := by gcongr
    have h3 : 4 * 2 * gadiHatKappa H S α * u_r ≤ 4 * 2 * (7 / 2) * (1 / 2048) := by
      rw [hur_eq]; gcongr
    have h4 : 4 * 2 * (1 + u_r) * u_f * gadiHatKappa H S α ≤
        4 * 2 * 2 * (1 / 2048) * (7 / 2) := by gcongr
    linarith
  have hαF_lt_one : gadiAlphaF (1 / 2) θ_bound (gadiHatKappa H S α) φ₂ u u_r u_f ω < 1 :=
    hαF_lt.trans (by norm_num)
  have hβF_le : gadiBetaF (gadiHatKappa H S α) φ₂ u u_r u_f ω ≤ 1 / 10 := by
    rw [gadiBetaF_def]
    have h2ω : 2 - ω = 2 := by dsimp only [ω]; ring
    have hφ₂_eq : φ₂ = 1 := rfl
    rw [h2ω, hφ₂_eq]
    have h1 : 8 * 2 * 1 * gadiHatKappa H S α * u * (1 + u_r) * u_f ≤
        8 * 2 * 1 * (7 / 2) * (1 / 2048) * 2 * (1 / 2048) := by gcongr
    have h2 : 8 * 2 * (1 + u_r) * u_f * gadiHatKappa H S α ≤
        8 * 2 * 2 * (1 / 2048) * (7 / 2) := by gcongr
    linarith
  have hG' : ‖G_k‖ ≤ (φ * u_r) * ‖H‖ := by simpa [mul_assoc] using hG_cond
  have hφ' : (φ * u_r) * H.l2CondNumber < 1 / 2 := by simpa [mul_assoc] using hφ_lt
  have hF' : ‖F_k‖ ≤ (ψ * u_r) * ‖S‖ := by simpa [mul_assoc] using hF_cond
  have hψ' : (ψ * u_r) * S.l2CondNumber < 1 / 2 := by simpa [mul_assoc] using hψ_lt
  have hHG_unit : IsUnit (H + G_k) := (isUnit_add_and_inv_eq_one_add_mul_inv hH_unit hG' hφ').1
  have hSF_unit : IsUnit (S + F_k) := (isUnit_add_and_inv_eq_one_add_mul_inv hS_unit hF' hψ').1
  have hzk : (H + G_k).toEuclideanLin zk = rk := toEuclideanLin_mul_inv_cancel_real hHG_unit rk
  have hyk : (S + F_k).toEuclideanLin yk = ((2 - ω) * α) • zk :=
    toEuclideanLin_mul_inv_cancel_real hSF_unit (((2 - ω) * α) • zk)
  have hdrk : ‖drk‖ ≤ u_r * ‖b - A.toEuclideanLin xk‖ +
      (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖) := by
    rw [show drk = 0 from rfl, norm_zero]
    rw [hur_eq]
    positivity
  have hdxk : ‖dxk‖ ≤ φ₂ * u * (‖xk‖ + ‖yk‖) := by
    rw [show dxk = 0 from rfl, norm_zero]
    have hφ₂_eq : φ₂ = 1 := rfl
    rw [hφ₂_eq]
    positivity
  have hfwd :
      ‖x - xk1‖ ≤
        gadiAlphaF (1 / 2) θ_bound (gadiHatKappa H S α) φ₂ u u_r u_f ω * ‖x - xk‖ +
          gadiBetaF (gadiHatKappa H S α) φ₂ u u_r u_f ω * ‖x‖ := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      norm_sub_gadiIR_le_of_bound (A := A) (M := M) (N := N) (G_k := G_k) (F_k := F_k)
        rfl hA_unit rfl (α := α) (ω := ω) (φ := φ) (ψ := ψ) (φ₂ := φ₂) (u := u) (u_r := u_r)
        (u_f := u_f) (lam := 1 / 2) one_pos (by norm_num) (by norm_num) hu_nn
        (by rw [hur_eq]; norm_num) huf_nn hH_unit hS_unit hT_le hG_cond hφ_lt hF_cond hψ_lt rfl
        hdrk hzk hyk rfl hdxk
  have hx_norm_pos : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [x] at h00
  have hxk_eq_smul : xk = (1 / 2 : ℝ) • x := by
    ext i
    fin_cases i <;> simp [xk, x]
  have hxk_norm : ‖xk‖ = (1 / 2 : ℝ) * ‖x‖ := by
    rw [hxk_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hx_sub_xk_norm : ‖x - xk‖ = (1 / 2 : ℝ) * ‖x‖ := by
    rw [hxk_eq_smul, show x - (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hx_sub_xk1_le : ‖x - xk1‖ ≤ (19 / 40 : ℝ) * ‖x‖ := by
    have h1 : gadiAlphaF (1 / 2) θ_bound (gadiHatKappa H S α) φ₂ u u_r u_f ω * ‖x - xk‖ ≤
        (3 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖x‖) := by
      rw [hx_sub_xk_norm]
      exact mul_le_mul_of_nonneg_right hαF_lt.le (by positivity)
    have h2 : gadiBetaF (gadiHatKappa H S α) φ₂ u u_r u_f ω * ‖x‖ ≤ (1 / 10 : ℝ) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hβF_le (norm_nonneg x)
    linarith [hfwd]
  have hxk1_ge : (21 / 40 : ℝ) * ‖x‖ ≤ ‖xk1‖ := by
    have htri : ‖x‖ ≤ ‖x - xk1‖ + ‖xk1‖ := by
      calc
        ‖x‖ = ‖(x - xk1) + xk1‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - xk1‖ + ‖xk1‖ := norm_add_le _ _
    linarith [hx_sub_xk1_le]
  have hxk_ne : xk ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [xk] at h00
  have hxk1_ne : xk1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hxk1_ge)
  have hγ : ‖xk‖ ≤ (10 : ℝ) * ‖xk1‖ := by
    rw [hxk_norm]
    linarith [hxk1_ge]
  have hφ₂u_lt : φ₂ * u < 1 := by
    have hφ₂_eq : φ₂ = 1 := rfl
    rw [hφ₂_eq, one_mul]
    exact hu_le.trans_lt (by norm_num)
  have hbwd := div_norm_residual_gadiIR_le (A := A) (M := M) (N := N) (G_k := G_k) (F_k := F_k)
    rfl hA_unit (α := α) (ω := ω) (φ := φ) (ψ := ψ) (φ₂ := φ₂) (u := u) (u_r := u_r)
    (u_f := u_f) (γ := 10) one_pos (by norm_num) (by norm_num) hu_nn hφ₂u_lt
    (by rw [hur_eq]; norm_num) huf_nn hH_unit hS_unit hG_cond hφ_lt hF_cond hψ_lt hxk_ne hxk1_ne
    hγ rfl hdrk hzk hyk rfl hdxk
  have hbwd' :
      ‖rightPerturbFactor S F_k‖ < 1 ∧ ‖rightPerturbFactor H G_k‖ < 1 ∧
        ‖b - A.toEuclideanLin xk1‖ / (‖A‖ * ‖xk1‖) ≤
          gadiAlphaB 10 ‖A * gadiIterMatrix M N α ω * A⁻¹‖
            (gadiEta (rightPerturbFactor S F_k) (rightPerturbFactor H G_k))
            (gadiHatKappa H S α) u_r u_f ω * (‖b - A.toEuclideanLin xk‖ / (‖A‖ * ‖xk‖)) +
          gadiBetaB 10 (gadiHatKappa H S α) φ₂ u u_r u_f ω := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hbwd
  exact ⟨hM, hN, hM01, hA_nonsymm, hGk_ne, hFk_ne, hA_unit, hH_unit, hS_unit, hrho, hT_le,
    hG_cond, hφ_lt, hF_cond, hψ_lt, hαF_lt_one, hxk_ne, hxk1_ne, hfwd, hbwd'.1, hbwd'.2.1,
    hbwd'.2.2⟩

end JointWitness

end Papers.arxiv_2501_04229
