module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quincy Huhn, Jean C. Ragusa, Youngsoo Choi, "Offline Maximizing Minimally Invasive Proper
Orthogonal Decomposition for Reduced Order Modeling of $S_n$ Radiation Transport", arXiv:2512.13963
(2025-12-15), https://arxiv.org/abs/2512.13963v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2512_13963.Defs
public import Papers.arxiv_2512_13963.PetrovGalerkinPod
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Geometry.Manifold.Instances.PositiveDefiniteMatrix

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import TauCeti.Topology.Instances.Matrix
import Mathlib.Tactic.Linter.Style

/-!
# OMMI-POD Offline Reduced Library & Matrix-Manifold / RBF Interpolation (`eq:6`)

Formalizes the Offline Maximizing Minimally Invasive POD (OMMI-POD) library construction,
matrix-manifold interpolation, and online solve stage from Section 2.2 of
`main.tex` (`arXiv:2512.13963v1`, lines 114–119, Eq. (6)):

1. **Offline reduced library (`eq:6`, `main.tex:115-118`)**: Petrov–Galerkin reduced matrices
   $A_{r,k}$ and right-hand sides $b_{r,k}$ (`buildPgReducedLibrary`, `buildTransportPgLibrary`),
   with strict `Matrix.PosDef` under invertible operators / contractive scattering
   (`buildPgReducedLibrary_posDef`, `buildTransportPgLibrary_posDef`).
2. **RBF cardinal weights & vector interpolation (`main.tex:118-119`)**: SPD collocation Gram
   matrices (`rbfGramMatrix_posDef`), cardinal weights (`rbfCardinalWeights`), kernel-coefficient
   expansion equivalence (`rbfVecInterp_eq_sum_kernel_coeff`), nodal reproduction
   (`rbfCardinalWeights_apply_node`, `rbfVecInterp_apply_node`), and Kolmogorov native-space RKHS
   error bounds (`rbfVecInterp_coord_eq_kernelInterpolant`,
   `abs_sub_rbfVecInterp_le_powerFunction`).
3. **General & Riemannian SPD matrix-manifold interpolation (`main.tex:118`)**:
   - General SPD-preserving, nodally-exact matrix-manifold interpolation scheme interface
     (`SpdManifoldScheme`).
   - Affine-invariant Riemannian tangent-space interpolation at any SPD reference basepoint
     $A_{\mathrm{ref}} \in \mathrm{Sym}^+_r$:
     $A_{\mathrm{ref}}^{1/2} \exp\!\bigl(\sum_{k=0}^{N_s} w_k \log(A_{\mathrm{ref}}^{-1/2}
     A_{r,k} A_{\mathrm{ref}}^{-1/2})\bigr) A_{\mathrm{ref}}^{1/2}$
     (`riemannianSpdInterp`, `riemannianSpdScheme`, `riemannianSpdInterp_posDef`,
     `riemannianSpdInterp_single`).
   - Log-Euclidean SPD interpolation as the $A_{\mathrm{ref}} = I$ specialization
     (`logEuclideanInterp`, `logEuclideanScheme`, `riemannianSpdInterp_one_eq_logEuclideanInterp`,
     `ommiMatrixInterp`), and separation from entrywise Euclidean RBF interpolation
     (`euclideanRbf_not_posDef_vs_logEuclidean_posDef`).
4. **Online solve & full-order error bounds (`main.tex:119`)**: proved for arbitrary
   `scheme : SpdManifoldScheme r` (`ommiMatrixInterpWith`, `ommiOnlineSolveWith`,
   `ommiOnlineSolveWith_spec`, `ommiOnlineSolveWith_apply_node_solvesProjectionRom`,
   `ommiOnlineSolveWith_fullOrderError_le`,
   `exists_pgCoeff_and_ommiOnlineSolveWith_fullOrderError_le`,
   `ommiOnlineSolveWith_fullOrderError_at_node_le`) and specialized to `logEuclideanScheme`
   (`ommiOnlineSolve`, `ommiOnlineSolve_spec`, `ommiOnlineSolve_fullOrderError_le`, etc.).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_13963

open PaperLib
open scoped Matrix InnerProductSpace MatrixOrder Matrix.Norms.L2Operator BigOperators

/-! ### 1. Offline Reduced System Library (`eq:6`) -/

section ReducedLibrary

/-- Offline Petrov–Galerkin reduced library from $A(\theta_k), b(\theta_k)$ and trial basis $U$. -/
@[nolint defsWithUnderscore]
noncomputable def buildPgReducedLibrary {P n Ns r : ℕ}
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (Aop : EuclideanSpace ℝ (Fin P) → Matrix (Fin n) (Fin n) ℝ)
    (bop : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin n))
    (U : Matrix (Fin n) (Fin r) ℝ) : ReducedLibrary P Ns r where
  params := params
  matrices := fun k ↦ pgReducedMatrix (Aop (params k)) U
  rhss := fun k ↦ pgReducedRhs (Aop (params k)) U (bop (params k))

@[simp, grind =]
theorem buildPgReducedLibrary_params {P n Ns r : ℕ}
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (Aop : EuclideanSpace ℝ (Fin P) → Matrix (Fin n) (Fin n) ℝ)
    (bop : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin n))
    (U : Matrix (Fin n) (Fin r) ℝ) :
    (buildPgReducedLibrary params Aop bop U).params = params := by rfl

@[simp, grind =]
theorem buildPgReducedLibrary_matrices {P n Ns r : ℕ}
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (Aop : EuclideanSpace ℝ (Fin P) → Matrix (Fin n) (Fin n) ℝ)
    (bop : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin n))
    (U : Matrix (Fin n) (Fin r) ℝ) (k : Fin (Ns + 1)) :
    (buildPgReducedLibrary params Aop bop U).matrices k =
      pgReducedMatrix (Aop (params k)) U := by rfl

@[simp, grind =]
theorem buildPgReducedLibrary_rhss {P n Ns r : ℕ}
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (Aop : EuclideanSpace ℝ (Fin P) → Matrix (Fin n) (Fin n) ℝ)
    (bop : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin n))
    (U : Matrix (Fin n) (Fin r) ℝ) (k : Fin (Ns + 1)) :
    (buildPgReducedLibrary params Aop bop U).rhss k =
      pgReducedRhs (Aop (params k)) U (bop (params k)) := by rfl

/-- When every $A(\theta_k)$ is `IsUnit` and $U$ has orthonormal columns, every reduced matrix
$A_{r,k}$ in `buildPgReducedLibrary` is symmetric positive definite. -/
theorem buildPgReducedLibrary_posDef {P n Ns r : ℕ}
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (Aop : EuclideanSpace ℝ (Fin P) → Matrix (Fin n) (Fin n) ℝ)
    (bop : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin n))
    {U : Matrix (Fin n) (Fin r) ℝ} (hA : ∀ k, IsUnit (Aop (params k)))
    (hU : U.IsOrthonormalCols) (k : Fin (Ns + 1)) :
    ((buildPgReducedLibrary params Aop bop U).matrices k).PosDef :=
  pgReducedMatrix_posDef (hA k) hU

/-- Offline OMMI-POD Petrov–Galerkin reduced library from parameterized `DiscreteTransportEqs`
`sys` and trial basis `U`. -/
@[nolint defsWithUnderscore]
noncomputable def buildTransportPgLibrary {P m Ns r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (sys : EuclideanSpace ℝ (Fin P) → DiscreteTransportEqs α (Fin m))
    (U : Matrix (Fin m) (Fin r) ℝ) : ReducedLibrary P Ns r :=
  buildPgReducedLibrary params (fun θ ↦ (sys θ).eliminatedMatrix)
    (fun θ ↦ (sys θ).eliminatedRhs) U

theorem buildTransportPgLibrary_def {P m Ns r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (sys : EuclideanSpace ℝ (Fin P) → DiscreteTransportEqs α (Fin m))
    (U : Matrix (Fin m) (Fin r) ℝ) :
    buildTransportPgLibrary params sys U =
      buildPgReducedLibrary params (fun θ ↦ (sys θ).eliminatedMatrix)
        (fun θ ↦ (sys θ).eliminatedRhs) U := by rfl

/-- Under subcritical scattering contraction at every training node and column orthonormality of
$U$, every offline matrix in `buildTransportPgLibrary params sys U` is `Matrix.PosDef`. -/
theorem buildTransportPgLibrary_posDef {P m Ns r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (sys : EuclideanSpace ℝ (Fin P) → DiscreteTransportEqs α (Fin m))
    {U : Matrix (Fin m) (Fin r) ℝ} (hK : ∀ k, ‖(sys (params k)).scatteringIterationOp‖ < 1)
    (hU : U.IsOrthonormalCols) (k : Fin (Ns + 1)) :
    ((buildTransportPgLibrary params sys U).matrices k).PosDef :=
  buildPgReducedLibrary_posDef params _ _
    (fun j ↦ ((sys (params j)).isUnit_and_norm_inv_le_of_opNorm_lt_one (hK j)).1) hU k

end ReducedLibrary

/-! ### 2. Strictly Positive-Definite RBF Interpolation & Cardinal Weights -/

section RBFInterpolation

variable {P Ns : ℕ}

/-- Kernel collocation matrix $G_{ij} = K(\theta_i, \theta_j)$ for training nodes `params`. -/
@[nolint defsWithUnderscore]
def rbfGramMatrix (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)) : Matrix (Fin (Ns + 1)) (Fin (Ns + 1)) ℝ :=
  Matrix.of fun i j ↦ K (params i) (params j)

theorem rbfGramMatrix_def (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)) :
    rbfGramMatrix K params = Matrix.of fun i j ↦ K (params i) (params j) := by rfl

@[simp, grind =]
theorem rbfGramMatrix_apply (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)) (i j : Fin (Ns + 1)) :
    rbfGramMatrix K params i j = K (params i) (params j) := by rfl

/-- When $K$ is strictly positive definite and `params` is injective, `rbfGramMatrix K params`
is symmetric positive definite. -/
theorem rbfGramMatrix_posDef {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K)
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)} (hinj : Function.Injective params) :
    (rbfGramMatrix K params).PosDef := hK.posDef_of_injective hinj

/-- Cardinal RBF interpolation weights $w(\theta) = G^{-1} k(\theta) \in \mathbb{R}^{N_s + 1}$,
where $k(\theta)_i = K(\theta_i, \theta)$. -/
@[nolint defsWithUnderscore]
noncomputable def rbfCardinalWeights (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (θ : EuclideanSpace ℝ (Fin P)) : Fin (Ns + 1) → ℝ :=
  (rbfGramMatrix K params)⁻¹ *ᵥ fun i ↦ K (params i) θ

theorem rbfCardinalWeights_def (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)) (θ : EuclideanSpace ℝ (Fin P)) :
    rbfCardinalWeights K params θ = (rbfGramMatrix K params)⁻¹ *ᵥ fun i ↦ K (params i) θ := by
  rfl

/-- Exact Kronecker cardinal property at training nodes: $w_k(\theta_j) = \delta_{k,j}$. -/
theorem rbfCardinalWeights_apply_node {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)}
    (hG : (rbfGramMatrix K params).PosDef) (j : Fin (Ns + 1)) :
    rbfCardinalWeights K params (params j) = Pi.single j 1 := by
  have hdet : IsUnit (rbfGramMatrix K params).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hcol : (fun i ↦ K (params i) (params j)) = (rbfGramMatrix K params) *ᵥ Pi.single j 1 := by
    ext i; simp [rbfGramMatrix_def, Matrix.mulVec_single]
  rw [rbfCardinalWeights_def, hcol, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- RBF vector interpolation $\widehat{b}_r(\theta) = \sum_{k=0}^{N_s} w_k(\theta) b_{r,k}$. -/
@[nolint defsWithUnderscore]
noncomputable def rbfVecInterp {r : ℕ} (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (vals : Fin (Ns + 1) → EuclideanSpace ℝ (Fin r))
    (θ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin r) :=
  ∑ k : Fin (Ns + 1), rbfCardinalWeights K params θ k • vals k

theorem rbfVecInterp_def {r : ℕ} (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (vals : Fin (Ns + 1) → EuclideanSpace ℝ (Fin r)) (θ : EuclideanSpace ℝ (Fin P)) :
    rbfVecInterp K params vals θ =
      ∑ k : Fin (Ns + 1), rbfCardinalWeights K params θ k • vals k := by rfl

/-- Exact nodal interpolation of reduced vectors: $\widehat{b}_r(\theta_j) = b_{r,j}$. -/
theorem rbfVecInterp_apply_node {r : ℕ} {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) →
    ℝ}
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)}
    (hG : (rbfGramMatrix K params).PosDef)
    (vals : Fin (Ns + 1) → EuclideanSpace ℝ (Fin r)) (j : Fin (Ns + 1)) :
    rbfVecInterp K params vals (params j) = vals j := by
  rw [rbfVecInterp_def, rbfCardinalWeights_apply_node hG j]; simp [Pi.single_apply]

/-- Equivalence between cardinal-weight RBF interpolation `rbfVecInterp` and the standard
kernel-coefficient RBF expansion $\sum_{i=0}^{N_s} K(\theta_i, \theta)\, \alpha_i$ with
collocation coefficients $\alpha_i = \sum_j G^{-1}_{ij} b_{r,j}$. -/
theorem rbfVecInterp_eq_sum_kernel_coeff {r : ℕ}
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)}
    (hG : (rbfGramMatrix K params).PosDef)
    (vals : Fin (Ns + 1) → EuclideanSpace ℝ (Fin r))
    (θ : EuclideanSpace ℝ (Fin P)) :
    rbfVecInterp K params vals θ =
      ∑ i : Fin (Ns + 1), K (params i) θ •
        (∑ j : Fin (Ns + 1), (rbfGramMatrix K params)⁻¹ i j • vals j) := by
  have hGinv_sym : ((rbfGramMatrix K params)⁻¹)ᵀ = (rbfGramMatrix K params)⁻¹ := by
    simpa using hG.inv.isHermitian.eq
  rw [rbfVecInterp_def]
  simp only [rbfCardinalWeights_def, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : (rbfGramMatrix K params)⁻¹ j i = (rbfGramMatrix K params)⁻¹ i j :=
    congrFun (congrFun hGinv_sym i) j
  rw [hsym, mul_comm, mul_smul]

/-- Coordinatewise agreement with `RKHS.kernelInterpolant` in the Kolmogorov native space of a
strictly positive-definite RBF kernel $K$. -/
theorem rbfVecInterp_coord_eq_kernelInterpolant {r : ℕ}
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K)
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)}
    (vals : Fin (Ns + 1) → EuclideanSpace ℝ (Fin r))
    (θ : EuclideanSpace ℝ (Fin P)) (i : Fin r) :
    let hk := hK.posSemidef
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin P)) ℝ := hk.rkhs
    (rbfVecInterp K params vals θ).ofLp i =
      RKHS.kernelInterpolant hk.KolmogorovSpace params (fun k ↦ (vals k).ofLp i) θ := by
  intro hk _
  rw [rbfVecInterp_def, RKHS.kernelInterpolant_apply_eq_dotProduct_symm]
  have hcol_eq : RKHS.collocationMatrix hk.KolmogorovSpace params = rbfGramMatrix K params := by
    ext a b; simp [hk.rkhs_kernel_one]
  have hker_eq : (fun a ↦ RKHS.kernel hk.KolmogorovSpace (params a) θ 1) =
      fun a ↦ K (params a) θ := by ext a; simp [hk.rkhs_kernel_one]
  rw [hcol_eq, hker_eq, ← rbfCardinalWeights_def]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Native-space RKHS pointwise error bound for each component $i$ of `rbfVecInterp`:
$|\widehat{b}_{r,i}(\theta) - f_i(\theta)| \le P_X(\theta) \lVert f_i \rVert_{\mathcal{H}_K}$. -/
theorem abs_sub_rbfVecInterp_le_powerFunction {r : ℕ}
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K)
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)} (hinj : Function.Injective params)
    (vals : Fin (Ns + 1) → EuclideanSpace ℝ (Fin r))
    (f : (hK.posSemidef).KolmogorovSpace) (i : Fin r)
    (hfit : ∀ k, (let _ := hK.posSemidef.rkhs; f (params k)) = (vals k).ofLp i)
    (θ : EuclideanSpace ℝ (Fin P)) :
    let hk := hK.posSemidef
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin P)) ℝ := hk.rkhs
    |(rbfVecInterp K params vals θ).ofLp i - f θ| ≤
      RKHS.powerFunction hk.KolmogorovSpace params θ * ‖f‖ := by
  intro hk _
  have hcol_eq : RKHS.collocationMatrix hk.KolmogorovSpace params = rbfGramMatrix K params := by
    ext a b; simp [hk.rkhs_kernel_one]
  have hKcol : (RKHS.collocationMatrix hk.KolmogorovSpace params).PosDef := by
    rw [hcol_eq]; exact rbfGramMatrix_posDef hK hinj
  rw [rbfVecInterp_coord_eq_kernelInterpolant hK vals θ i]
  have hinterp : ∀ k, RKHS.kernelInterpolant hk.KolmogorovSpace params
      (fun m ↦ (vals m).ofLp i) (params k) = f (params k) := fun k ↦ by
    rw [RKHS.kernelInterpolant_apply_node hKcol, hfit k]
  rw [abs_sub_comm]
  exact RKHS.abs_sub_apply_le_powerFunction_mul_norm
    (RKHS.kernelInterpolant_mem_nodalSubspace hk.KolmogorovSpace params _) hinterp θ

end RBFInterpolation

/-! ### 3. Log-Euclidean SPD Matrix-Manifold Interpolation -/

section ManifoldInterpolation

variable {r : ℕ}

/-- **Log-Euclidean weighted manifold interpolation** on the SPD manifold $\mathrm{Sym}^+_r$:
$\mathrm{logEucl}(w, (A_k)) = \exp\!\left(\sum_{k=0}^{N} w_k \log(A_k)\right)$. -/
@[nolint defsWithUnderscore]
noncomputable def logEuclideanInterp {N : ℕ} (w : Fin N → ℝ)
    (As : Fin N → Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
  NormedSpace.exp (∑ k : Fin N, w k • cfc Real.log (As k))

theorem logEuclideanInterp_def {N : ℕ} (w : Fin N → ℝ)
    (As : Fin N → Matrix (Fin r) (Fin r) ℝ) :
    logEuclideanInterp w As =
      let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
      NormedSpace.exp (∑ k : Fin N, w k • cfc Real.log (As k)) := by rfl

/-- For symmetric positive-definite matrices `As k`, $\sum_k w_k \log(A_k)$ is Hermitian for
arbitrary real weights `w`. -/
theorem isHermitian_sum_smul_cfc_log {N : ℕ} (w : Fin N → ℝ)
    {As : Fin N → Matrix (Fin r) (Fin r) ℝ} (hAs : ∀ k, (As k).PosDef) :
    (∑ k : Fin N, w k • cfc Real.log (As k)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    star_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hk : (cfc Real.log (NormedSpace.exp (cfc Real.log (As k)))).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
  rw [(hAs k).exp_cfc_log] at hk
  have hij : cfc Real.log (As k) j i = cfc Real.log (As k) i j := by simpa using hk.apply i j
  rw [hij]

/-- **SPD preservation of Log-Euclidean matrix manifold interpolation** for arbitrary real weights
$w : \mathrm{Fin}\ N \to \mathbb{R}$. -/
theorem logEuclideanInterp_posDef {N : ℕ} (w : Fin N → ℝ)
    {As : Fin N → Matrix (Fin r) (Fin r) ℝ} (hAs : ∀ k, (As k).PosDef) :
    (logEuclideanInterp w As).PosDef := by
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
  exact (isHermitian_sum_smul_cfc_log w hAs).posDef_exp

/-- Symmetry (`Matrix.IsHermitian`) of `logEuclideanInterp w As` for SPD inputs `hAs`. -/
theorem logEuclideanInterp_isHermitian {N : ℕ} (w : Fin N → ℝ)
    {As : Fin N → Matrix (Fin r) (Fin r) ℝ} (hAs : ∀ k, (As k).PosDef) :
    (logEuclideanInterp w As).IsHermitian :=
  (logEuclideanInterp_posDef w hAs).isHermitian

/-- Nonsingularity (`IsUnit`) of `logEuclideanInterp w As` for SPD inputs `hAs`. -/
theorem logEuclideanInterp_isUnit {N : ℕ} (w : Fin N → ℝ)
    {As : Fin N → Matrix (Fin r) (Fin r) ℝ} (hAs : ∀ k, (As k).PosDef) :
    IsUnit (logEuclideanInterp w As) :=
  (logEuclideanInterp_posDef w hAs).isUnit

/-- **Exact nodal reproduction** of `logEuclideanInterp` at cardinal weights $w = e_j$:
$\exp(1 \cdot \log A_j) = A_j$. -/
theorem logEuclideanInterp_single {N : ℕ} (As : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (j : Fin N) (hAj : (As j).PosDef) :
    logEuclideanInterp (Pi.single j 1) As = As j := by
  rw [logEuclideanInterp_def]
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact hAj.exp_cfc_log

/-- **Log-Euclidean SPD matrix-manifold scheme** (`logEuclideanInterp`) packaged as a
`SpdManifoldScheme r`. -/
@[expose, nolint defsWithUnderscore] noncomputable def logEuclideanScheme (r : ℕ) :
    SpdManifoldScheme r where
  interp := fun {_} w As ↦ logEuclideanInterp w As
  posDef := fun {_} w {_} hAs ↦ logEuclideanInterp_posDef w hAs
  apply_single := fun {_} As j hAj ↦ logEuclideanInterp_single As j hAj

/-- Congruence of a `PosDef` matrix `M` by an invertible Hermitian matrix `P`:
$P M P$ is `PosDef`. -/
private lemma posDef_hermitian_conj {P M : Matrix (Fin r) (Fin r) ℝ}
    (hP_herm : P.IsHermitian) (hP_unit : IsUnit P) (hM : M.PosDef) :
    (P * M * P).PosDef := by
  have hsym : (P * M * P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hP_herm.eq, hM.isHermitian.eq, Matrix.mul_assoc]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x hx ↦ ?_⟩
  have hPx_ne : P *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec] using
      congrArg (P⁻¹ *ᵥ ·) h0
  have hquad : star x ⬝ᵥ ((P * M * P) *ᵥ x) = star (P *ᵥ x) ⬝ᵥ (M *ᵥ (P *ᵥ x)) := by
    have hPT : Pᵀ = P := by simpa using hP_herm.eq
    calc
      star x ⬝ᵥ ((P * M * P) *ᵥ x)
          = star x ⬝ᵥ (P *ᵥ ((M * P) *ᵥ x)) := by rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (star x ᵥ* P) ⬝ᵥ ((M * P) *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
      _ = star (P *ᵥ x) ⬝ᵥ (M *ᵥ (P *ᵥ x)) := by
        rw [← Matrix.mulVec_transpose, hPT, Matrix.mulVec_mulVec, star_trivial, star_trivial]
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hPx_ne

/-- Principal symmetric positive-definite matrix square root $A^{1/2} = \exp(\tfrac{1}{2} \log A)$
for $A \in \mathrm{Sym}^+_r$. -/
@[nolint defsWithUnderscore]
noncomputable def spdSqrt (A : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
  NormedSpace.exp ((1 / 2 : ℝ) • cfc Real.log A)

theorem spdSqrt_posDef {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    (spdSqrt A).PosDef := by
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hlog : (cfc Real.log A).IsHermitian := by
    have hk : (cfc Real.log (NormedSpace.exp (cfc Real.log A))).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
    rwa [hA.exp_cfc_log] at hk
  have hhalf : ((1 / 2 : ℝ) • cfc Real.log A).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
    rw [show (cfc Real.log A) j i = (cfc Real.log A) i j from by simpa using hlog.apply i j]
  exact hhalf.posDef_exp

theorem spdSqrt_mul_self {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    spdSqrt A * spdSqrt A = A := by
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (Fin r) (Fin r) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hadd := NormedSpace.exp_add_of_commute (Commute.refl ((1 / 2 : ℝ) • cfc Real.log A))
  rw [spdSqrt, ← hadd, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  exact hA.exp_cfc_log

theorem spdSqrt_one : spdSqrt (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hlog1 : cfc Real.log (1 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
    rw [← (algebraMap ℝ (Matrix (Fin r) (Fin r) ℝ)).map_one, cfc_algebraMap]
    simp
  simp [spdSqrt, hlog1]

/-- **Affine-invariant Riemannian tangent-space SPD matrix-manifold interpolation** at an
arbitrary SPD reference basepoint $A_{\mathrm{ref}} \in \mathrm{Sym}^+_r$:
$$\mathrm{riemannianSpdInterp}(A_{\mathrm{ref}}, w, (A_k)) =
  A_{\mathrm{ref}}^{1/2} \exp\!\left(\sum_{k=0}^{N-1} w_k
    \log\!\bigl(A_{\mathrm{ref}}^{-1/2} A_k A_{\mathrm{ref}}^{-1/2}\bigr)\right)
  A_{\mathrm{ref}}^{1/2},$$
where $A_{\mathrm{ref}}^{1/2} = \mathrm{spdSqrt}(A_{\mathrm{ref}})$. -/
@[nolint defsWithUnderscore]
noncomputable def riemannianSpdInterp {N : ℕ} (Aref : Matrix (Fin r) (Fin r) ℝ)
    (w : Fin N → ℝ) (As : Fin N → Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
  let S := spdSqrt Aref
  let Sinv := S⁻¹
  S * NormedSpace.exp (∑ k : Fin N, w k • cfc Real.log (Sinv * As k * Sinv)) * S

theorem riemannianSpdInterp_def {N : ℕ} (Aref : Matrix (Fin r) (Fin r) ℝ)
    (w : Fin N → ℝ) (As : Fin N → Matrix (Fin r) (Fin r) ℝ) :
    riemannianSpdInterp Aref w As =
      let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
      let S := spdSqrt Aref
      let Sinv := S⁻¹
      S * NormedSpace.exp (∑ k : Fin N, w k • cfc Real.log (Sinv * As k * Sinv)) * S := by rfl

/-- At the identity tangent basepoint $A_{\mathrm{ref}} = I$, `riemannianSpdInterp 1 w As`
reduces identically to `logEuclideanInterp w As`. -/
theorem riemannianSpdInterp_one_eq_logEuclideanInterp {N : ℕ}
    (w : Fin N → ℝ) (As : Fin N → Matrix (Fin r) (Fin r) ℝ) :
    riemannianSpdInterp (1 : Matrix (Fin r) (Fin r) ℝ) w As = logEuclideanInterp w As := by
  simp [riemannianSpdInterp_def, logEuclideanInterp_def, spdSqrt_one]

/-- **SPD preservation of affine-invariant Riemannian tangent-space interpolation** for any
SPD basepoint `Aref` and arbitrary real weights `w : Fin N → ℝ`. -/
theorem riemannianSpdInterp_posDef {N : ℕ} {Aref : Matrix (Fin r) (Fin r) ℝ}
    (hAref : Aref.PosDef) (w : Fin N → ℝ)
    {As : Fin N → Matrix (Fin r) (Fin r) ℝ} (hAs : ∀ k, (As k).PosDef) :
    (riemannianSpdInterp Aref w As).PosDef := by
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hS : (spdSqrt Aref).PosDef := spdSqrt_posDef hAref
  have hSinv : (spdSqrt Aref)⁻¹.PosDef := hS.inv
  have hBk : ∀ k, ((spdSqrt Aref)⁻¹ * As k * (spdSqrt Aref)⁻¹).PosDef := fun k ↦
    posDef_hermitian_conj hSinv.isHermitian hSinv.isUnit (hAs k)
  have hExp : (NormedSpace.exp (∑ k : Fin N,
      w k • cfc Real.log ((spdSqrt Aref)⁻¹ * As k * (spdSqrt Aref)⁻¹))).PosDef :=
    (isHermitian_sum_smul_cfc_log w hBk).posDef_exp
  exact posDef_hermitian_conj hS.isHermitian hS.isUnit hExp

/-- **Exact nodal reproduction** of `riemannianSpdInterp` at cardinal weights $w = e_j$:
$\mathrm{riemannianSpdInterp}(A_{\mathrm{ref}}, e_j, (A_k)) = A_j$. -/
theorem riemannianSpdInterp_single {N : ℕ} {Aref : Matrix (Fin r) (Fin r) ℝ}
    (hAref : Aref.PosDef) (As : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (j : Fin N) (hAj : (As j).PosDef) :
    riemannianSpdInterp Aref (Pi.single j 1) As = As j := by
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hS : (spdSqrt Aref).PosDef := spdSqrt_posDef hAref
  have hSinv : (spdSqrt Aref)⁻¹.PosDef := hS.inv
  have hBj : ((spdSqrt Aref)⁻¹ * As j * (spdSqrt Aref)⁻¹).PosDef :=
    posDef_hermitian_conj hSinv.isHermitian hSinv.isUnit hAj
  have hS_det : IsUnit (spdSqrt Aref).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  rw [riemannianSpdInterp_def]
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hBj.exp_cfc_log]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mul]

/-- Affine-invariant Riemannian tangent-space SPD interpolation at arbitrary SPD reference
basepoint `Aref` packaged as a `SpdManifoldScheme r`. -/
@[nolint defsWithUnderscore]
noncomputable def riemannianSpdScheme (Aref : Matrix (Fin r) (Fin r) ℝ)
    (hAref : Aref.PosDef) : SpdManifoldScheme r where
  interp := fun {_} w As ↦ riemannianSpdInterp Aref w As
  posDef := fun {_} w {_} hAs ↦ riemannianSpdInterp_posDef hAref w hAs
  apply_single := fun {_} As j hAj ↦ riemannianSpdInterp_single hAref As j hAj

/-- Combined RBF + general matrix-manifold interpolation of $\mathfrak{A}_r$ at parameter
$\theta \in \mathbb{R}^P$ under any `scheme : SpdManifoldScheme r`. -/
@[nolint defsWithUnderscore]
noncomputable def ommiMatrixInterpWith {P Ns : ℕ} (scheme : SpdManifoldScheme r)
    (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (θ : EuclideanSpace ℝ (Fin P)) :
    Matrix (Fin r) (Fin r) ℝ :=
  scheme.interp (rbfCardinalWeights K lib.params θ) lib.matrices

theorem ommiMatrixInterpWith_def {P Ns : ℕ} (scheme : SpdManifoldScheme r)
    (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (θ : EuclideanSpace ℝ (Fin P)) :
    ommiMatrixInterpWith scheme K lib θ =
      scheme.interp (rbfCardinalWeights K lib.params θ) lib.matrices := by rfl

/-- When every offline matrix in `lib` is `PosDef`, `ommiMatrixInterpWith scheme K lib θ` is
`PosDef` at every query parameter `θ` for any `scheme : SpdManifoldScheme r`. -/
theorem ommiMatrixInterpWith_posDef {P Ns : ℕ} (scheme : SpdManifoldScheme r)
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {lib : ReducedLibrary P Ns r} (hlib : ∀ k, (lib.matrices k).PosDef)
    (θ : EuclideanSpace ℝ (Fin P)) :
    (ommiMatrixInterpWith scheme K lib θ).PosDef :=
  scheme.posDef (rbfCardinalWeights K lib.params θ) hlib

/-- Exact nodal reproduction of `ommiMatrixInterpWith scheme` at every training parameter
`lib.params j`. -/
theorem ommiMatrixInterpWith_apply_node {P Ns : ℕ} (scheme : SpdManifoldScheme r)
    (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (hG : (rbfGramMatrix K lib.params).PosDef)
    (j : Fin (Ns + 1)) (hAj : (lib.matrices j).PosDef) :
    ommiMatrixInterpWith scheme K lib (lib.params j) = lib.matrices j := by
  rw [ommiMatrixInterpWith_def, rbfCardinalWeights_apply_node hG j]
  exact scheme.apply_single lib.matrices j hAj

/-- Combined RBF + Log-Euclidean matrix manifold interpolation of $\mathfrak{A}_r$ at parameter
$\theta \in \mathbb{R}^P$ (specialization of `ommiMatrixInterpWith (logEuclideanScheme r)`). -/
@[nolint defsWithUnderscore]
noncomputable def ommiMatrixInterp {P Ns : ℕ}
    (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (θ : EuclideanSpace ℝ (Fin P)) :
    Matrix (Fin r) (Fin r) ℝ :=
  ommiMatrixInterpWith (logEuclideanScheme r) K lib θ

theorem ommiMatrixInterp_def {P Ns : ℕ}
    (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (θ : EuclideanSpace ℝ (Fin P)) :
    ommiMatrixInterp K lib θ =
      logEuclideanInterp (rbfCardinalWeights K lib.params θ) lib.matrices := by rfl

/-- When every offline matrix in `lib` is `PosDef`, `ommiMatrixInterp K lib θ` is `PosDef` at
every query parameter `θ`. -/
theorem ommiMatrixInterp_posDef {P Ns : ℕ}
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {lib : ReducedLibrary P Ns r} (hlib : ∀ k, (lib.matrices k).PosDef)
    (θ : EuclideanSpace ℝ (Fin P)) :
    (ommiMatrixInterp K lib θ).PosDef :=
  ommiMatrixInterpWith_posDef (logEuclideanScheme r) hlib θ

/-- Exact nodal reproduction of `ommiMatrixInterp` at every training parameter `lib.params j`. -/
theorem ommiMatrixInterp_apply_node {P Ns : ℕ}
    (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (hG : (rbfGramMatrix K lib.params).PosDef)
    (j : Fin (Ns + 1)) (hAj : (lib.matrices j).PosDef) :
    ommiMatrixInterp K lib (lib.params j) = lib.matrices j :=
  ommiMatrixInterpWith_apply_node (logEuclideanScheme r) K lib hG j hAj

/-- **Separation witness**: for $\theta_0 = 0, \theta_1 = 1 \in \mathbb{R}^1$, Gaussian RBF
$K(x, y) = \exp(-\lVert x - y \rVert^2)$, query $\theta = 2$, $A_{r,0} = 4 I_2$, and
$A_{r,1} = \frac{1}{10} I_2$, the entrywise blend $w_0(2) A_{r,0} + w_1(2) A_{r,1}$ fails `PosDef`
while `logEuclideanInterp w As` remains `PosDef`. -/
theorem euclideanRbf_not_posDef_vs_logEuclidean_posDef :
    ∃ (params : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (As : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (θ : EuclideanSpace ℝ (Fin 1)),
      Function.Injective params ∧ (∀ k, (As k).PosDef) ∧
      let K := RadialBasis.gaussianKernel 1 (E := EuclideanSpace ℝ (Fin 1))
      let w := rbfCardinalWeights K params θ
      ¬ (∑ k : Fin 2, w k • As k).PosDef ∧ (logEuclideanInterp w As).PosDef := by
  let params : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ WithLp.toLp 2 fun _ ↦ if k = 0 then (0 : ℝ) else 1
  let As : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ if k = 0 then (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      else (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  have hinj : Function.Injective params := fun a b hab ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hab
    fin_cases a <;> fin_cases b <;> simp_all [params]
  have hAs : ∀ k, (As k).PosDef := fun k ↦ by
    fin_cases k
    · simpa [As] using (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 4)
    · simpa [As] using (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul
        (by norm_num : (0 : ℝ) < 1 / 10)
  let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    RadialBasis.gaussianKernel 1 (E := EuclideanSpace ℝ (Fin 1))
  let w := rbfCardinalWeights K params θ
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
    have h1 := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
    norm_num at h1; linarith
  have hexp1_lt : Real.exp 1 < 3 := by
    have h6 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
    have h6_inv : Real.exp (1 / 6) ≤ 6 / 5 := by
      have hmul := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (1 / 6)).le
      rw [← Real.exp_add] at hmul; norm_num at hmul; linarith
    have hpow : Real.exp (1 / 6) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h6_inv 6
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
    linarith [show (6 / 5 : ℝ) ^ 6 < 3 by norm_num]
  have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have he1 : Real.exp (-1) < 1 / 2 := by nlinarith [Real.exp_pos (-1)]
  have ha_gt_1_3 : 1 / 3 < Real.exp (-1) := by nlinarith [Real.exp_pos (-1)]
  have hd01 : ‖params 0 - params 1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [params]
  have hd0θ : ‖params 0 - θ‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [params, θ]; norm_num
  have hd1θ : ‖params 1 - θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [params, θ]; norm_num
  have hG : rbfGramMatrix K params =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else Real.exp (-1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, RadialBasis.gaussianKernel_def, hd01, norm_sub_rev]
  let a := Real.exp (-1)
  have hdet_pos : 0 < 1 - a ^ 2 := by nlinarith [Real.exp_pos (-1)]
  have hdet_ne : 1 - a ^ 2 ≠ 0 := hdet_pos.ne'
  have hGinv : (rbfGramMatrix K params)⁻¹ =
      (1 - a ^ 2)⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -a := by
    refine Matrix.inv_eq_right_inv ?_; ext i j
    rw [hG, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have hcancel : (1 - Real.exp (-1) ^ 2) * (1 - Real.exp (-1) ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ hdet_ne
    fin_cases i <;> fin_cases j <;> simp [a] <;> linear_combination hcancel
  have hk0 : K (params 0) θ = a ^ 4 := by
    rw [show K = RadialBasis.gaussianKernel 1 from rfl, RadialBasis.gaussianKernel_def, hd0θ]
    simp [a, ← Real.exp_nat_mul]
  have hk1 : K (params 1) θ = a := by
    rw [show K = RadialBasis.gaussianKernel 1 from rfl, RadialBasis.gaussianKernel_def, hd1θ]
    simp [a]
  have hw0 : w 0 = (a ^ 4 - a ^ 2) / (1 - a ^ 2) := by
    change ((rbfGramMatrix K params)⁻¹ *ᵥ fun i ↦ K (params i) θ) 0 = _
    rw [hGinv, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, hk0, hk1, smul_eq_mul]
    field_simp [hdet_ne]; ring
  have hw1 : w 1 = (a - a ^ 5) / (1 - a ^ 2) := by
    change ((rbfGramMatrix K params)⁻¹ *ᵥ fun i ↦ K (params i) θ) 1 = _
    rw [hGinv, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, hk0, hk1, smul_eq_mul]
    field_simp [hdet_ne]; ring
  have hneg_diag : 4 * w 0 + (1 / 10 : ℝ) * w 1 < 0 := by
    rw [hw0, hw1]
    have ha3 : a ^ 3 < 1 / 8 := by nlinarith [Real.exp_pos (-1)]
    have ha2 : a ^ 2 < 1 / 4 := by nlinarith [Real.exp_pos (-1)]
    have hfac_neg : 1 / 10 * (1 + a + a ^ 2 + a ^ 3) - 4 * a * (1 + a) < 0 := by nlinarith
    have hnum_neg : 4 * (a ^ 4 - a ^ 2) + (1 / 10 : ℝ) * (a - a ^ 5) < 0 := by
      have hfac : 4 * (a ^ 4 - a ^ 2) + (1 / 10 : ℝ) * (a - a ^ 5) =
          a * (1 - a) * (1 / 10 * (1 + a + a ^ 2 + a ^ 3) - 4 * a * (1 + a)) := by ring
      rw [hfac]
      exact mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _) (sub_pos.mpr (by linarith))) hfac_neg
    rw [show 4 * ((a ^ 4 - a ^ 2) / (1 - a ^ 2)) + (1 / 10 : ℝ) * ((a - a ^ 5) / (1 - a ^ 2)) =
      (4 * (a ^ 4 - a ^ 2) + (1 / 10 : ℝ) * (a - a ^ 5)) / (1 - a ^ 2) by ring]
    exact div_neg_of_neg_of_pos hnum_neg hdet_pos
  refine ⟨params, As, θ, hinj, hAs, ?_, logEuclideanInterp_posDef w hAs⟩
  intro hpd
  let e0 : Fin 2 → ℝ := ![1, 0]
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2
    (fun h ↦ one_ne_zero (congrFun h 0) : e0 ≠ 0)
  have hval : star e0 ⬝ᵥ ((∑ k : Fin 2, w k • As k) *ᵥ e0) = 4 * w 0 + (1 / 10 : ℝ) * w 1 := by
    simp [e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two, As]; ring
  linarith

end ManifoldInterpolation

/-! ### 4. Online OMMI-POD Solve & End-to-End Error Bounds -/

section OnlineSolveAndBounds

variable {P Ns n r : ℕ}

/-- Online interpolated reduced system right-hand side $\widehat{b}_r(\theta)$. -/
@[nolint defsWithUnderscore]
noncomputable def ommiRhsInterp (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (θ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin r) :=
  rbfVecInterp K lib.params lib.rhss θ

theorem ommiRhsInterp_def (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (θ : EuclideanSpace ℝ (Fin P)) :
    ommiRhsInterp K lib θ = rbfVecInterp K lib.params lib.rhss θ := by rfl

/-- Exact nodal reproduction of `ommiRhsInterp` at every training parameter `lib.params j`. -/
theorem ommiRhsInterp_apply_node (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (hG : (rbfGramMatrix K lib.params).PosDef)
    (j : Fin (Ns + 1)) : ommiRhsInterp K lib (lib.params j) = lib.rhss j :=
  rbfVecInterp_apply_node hG lib.rhss j

/-- Online OMMI-POD solution coefficients $\hat{c}(\theta) = \widehat{A}_r(\theta)^{-1}
\widehat{b}_r(\theta) \in \mathbb{R}^r$ under any matrix-manifold interpolation `scheme`,
requiring zero full-order sweeps online. -/
@[nolint defsWithUnderscore]
noncomputable def ommiOnlineSolveWith (scheme : SpdManifoldScheme r)
    (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (θ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin r) :=
  (ommiMatrixInterpWith scheme K lib θ)⁻¹.toEuclideanLin (ommiRhsInterp K lib θ)

theorem ommiOnlineSolveWith_def (scheme : SpdManifoldScheme r)
    (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (θ : EuclideanSpace ℝ (Fin P)) :
    ommiOnlineSolveWith scheme K lib θ =
      (ommiMatrixInterpWith scheme K lib θ)⁻¹.toEuclideanLin (ommiRhsInterp K lib θ) := by rfl

/-- Unique solvability of the online OMMI-POD reduced system $\widehat{A}_r(\theta) c =
\widehat{b}_r(\theta)$ under any `scheme : SpdManifoldScheme r` when every offline matrix in
`lib` is `PosDef`. -/
theorem ommiOnlineSolveWith_spec (scheme : SpdManifoldScheme r)
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {lib : ReducedLibrary P Ns r} (hlib : ∀ k, (lib.matrices k).PosDef)
    (θ : EuclideanSpace ℝ (Fin P)) :
    (ommiMatrixInterpWith scheme K lib θ).toEuclideanLin (ommiOnlineSolveWith scheme K lib θ) =
        ommiRhsInterp K lib θ ∧
      ∀ c : EuclideanSpace ℝ (Fin r),
        (ommiMatrixInterpWith scheme K lib θ).toEuclideanLin c = ommiRhsInterp K lib θ →
          c = ommiOnlineSolveWith scheme K lib θ := by
  have hdet : IsUnit (ommiMatrixInterpWith scheme K lib θ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (ommiMatrixInterpWith_posDef scheme hlib θ).isUnit
  refine ⟨?_, fun c hc ↦ ?_⟩
  · apply WithLp.ofLp_injective 2
    rw [ommiOnlineSolveWith_def]
    change (ommiMatrixInterpWith scheme K lib θ) *ᵥ
        ((ommiMatrixInterpWith scheme K lib θ)⁻¹ *ᵥ (ommiRhsInterp K lib θ).ofLp) =
      (ommiRhsInterp K lib θ).ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · apply WithLp.ofLp_injective 2
    rw [ommiOnlineSolveWith_def]
    have hc' : (ommiMatrixInterpWith scheme K lib θ) *ᵥ c.ofLp = (ommiRhsInterp K lib θ).ofLp :=
      congrArg WithLp.ofLp hc
    change c.ofLp = (ommiMatrixInterpWith scheme K lib θ)⁻¹ *ᵥ (ommiRhsInterp K lib θ).ofLp
    rw [← hc', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- At every training node `params j`, the online OMMI-POD solve under any `scheme` coincides
with the exact Petrov–Galerkin ROM solution of
`SolvesProjectionRom (A(θ_j) * U) A(θ_j) U b(θ_j)`. -/
theorem ommiOnlineSolveWith_apply_node_solvesProjectionRom (scheme : SpdManifoldScheme r)
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (Aop : EuclideanSpace ℝ (Fin P) → Matrix (Fin n) (Fin n) ℝ)
    (bop : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin n))
    {U : Matrix (Fin n) (Fin r) ℝ} (hG : (rbfGramMatrix K params).PosDef)
    (hA : ∀ k, IsUnit (Aop (params k))) (hU : U.IsOrthonormalCols) (j : Fin (Ns + 1)) :
    let lib := buildPgReducedLibrary params Aop bop U
    SolvesProjectionRom (Aop (params j) * U) (Aop (params j)) U (bop (params j))
      (ommiOnlineSolveWith scheme K lib (params j)) := by
  intro lib
  have hlib : ∀ k, (lib.matrices k).PosDef := buildPgReducedLibrary_posDef params Aop bop hA hU
  have hspec := (ommiOnlineSolveWith_spec scheme (K := K) (lib := lib) hlib (params j)).1
  have hmat := ommiMatrixInterpWith_apply_node scheme K lib hG j (hlib j)
  have hrhs := ommiRhsInterp_apply_node K lib hG j
  rw [solvesProjectionRom_iff, Matrix.mul_assoc, ← pgReducedMatrix_def, ← pgReducedRhs_def,
    ← buildPgReducedLibrary_matrices params Aop bop U j,
    ← buildPgReducedLibrary_rhss params Aop bop U j]
  dsimp only [lib]
  rwa [← hmat, ← hrhs]

/-- Online OMMI-POD solution coefficients $\hat{c}(\theta) = \widehat{A}_r(\theta)^{-1}
\widehat{b}_r(\theta) \in \mathbb{R}^r$, requiring zero full-order sweeps online
(specialization of `ommiOnlineSolveWith (logEuclideanScheme r)`). -/
@[nolint defsWithUnderscore]
noncomputable def ommiOnlineSolve (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (θ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin r) :=
  ommiOnlineSolveWith (logEuclideanScheme r) K lib θ

theorem ommiOnlineSolve_def (K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (lib : ReducedLibrary P Ns r) (θ : EuclideanSpace ℝ (Fin P)) :
    ommiOnlineSolve K lib θ =
      (ommiMatrixInterp K lib θ)⁻¹.toEuclideanLin (ommiRhsInterp K lib θ) := by rfl

/-- Unique solvability of the online OMMI-POD reduced system $\widehat{A}_r(\theta) c =
\widehat{b}_r(\theta)$ when every offline matrix in `lib` is `PosDef`. -/
theorem ommiOnlineSolve_spec
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {lib : ReducedLibrary P Ns r} (hlib : ∀ k, (lib.matrices k).PosDef)
    (θ : EuclideanSpace ℝ (Fin P)) :
    (ommiMatrixInterp K lib θ).toEuclideanLin (ommiOnlineSolve K lib θ) =
        ommiRhsInterp K lib θ ∧
      ∀ c : EuclideanSpace ℝ (Fin r),
        (ommiMatrixInterp K lib θ).toEuclideanLin c = ommiRhsInterp K lib θ →
          c = ommiOnlineSolve K lib θ :=
  ommiOnlineSolveWith_spec (logEuclideanScheme r) hlib θ

/-- At every training node `params j`, the online OMMI-POD solve coincides with the exact
Petrov–Galerkin ROM solution of `SolvesProjectionRom (A(θ_j) * U) A(θ_j) U b(θ_j)`. -/
theorem ommiOnlineSolve_apply_node_solvesProjectionRom
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    (params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P))
    (Aop : EuclideanSpace ℝ (Fin P) → Matrix (Fin n) (Fin n) ℝ)
    (bop : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin n))
    {U : Matrix (Fin n) (Fin r) ℝ} (hG : (rbfGramMatrix K params).PosDef)
    (hA : ∀ k, IsUnit (Aop (params k))) (hU : U.IsOrthonormalCols) (j : Fin (Ns + 1)) :
    let lib := buildPgReducedLibrary params Aop bop U
    SolvesProjectionRom (Aop (params j) * U) (Aop (params j)) U (bop (params j))
      (ommiOnlineSolve K lib (params j)) :=
  ommiOnlineSolveWith_apply_node_solvesProjectionRom (logEuclideanScheme r)
    params Aop bop hG hA hU j

/-- **Online coefficient sensitivity bound** comparing an interpolated solution `c_hat` against
exact Petrov–Galerkin coefficients `c` solving $A_r c = b_r$. -/
theorem norm_ommiOnlineSolve_sub_le
    {Ar Ar_hat : Matrix (Fin r) (Fin r) ℝ} (hAr : IsUnit Ar)
    (hstab : ‖Ar⁻¹‖ * ‖Ar_hat - Ar‖ < 1)
    {br br_hat c c_hat : EuclideanSpace ℝ (Fin r)}
    (hc : Ar.toEuclideanLin c = br) (hc_hat : Ar_hat.toEuclideanLin c_hat = br_hat) :
    ‖c_hat - c‖ ≤
      (‖Ar⁻¹‖ / (1 - ‖Ar⁻¹‖ * ‖Ar_hat - Ar‖)) *
        (‖br_hat - br‖ + ‖Ar_hat - Ar‖ * ‖c‖) := by
  have h1 : (Ar + (Ar_hat - Ar)).toEuclideanLin (c + (c_hat - c)) = br + (br_hat - br) := by
    simp only [add_sub_cancel, hc_hat]
  simpa using Matrix.norm_perturbation_le_of_add_toEuclideanLin_eq hAr hstab hc h1

/-- General full-order state error decomposition combining Petrov–Galerkin quasi-optimality and
reduced-system perturbation sensitivity. -/
theorem ommiFullOrderError_le
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {b x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    {Ar_hat : Matrix (Fin r) (Fin r) ℝ}
    (hstab : ‖(pgReducedMatrix A U)⁻¹‖ * ‖Ar_hat - pgReducedMatrix A U‖ < 1)
    {br_hat c c_hat : EuclideanSpace ℝ (Fin r)}
    (hc : SolvesProjectionRom (A * U) A U b c)
    (hc_hat : Ar_hat.toEuclideanLin c_hat = br_hat)
    (y : EuclideanSpace ℝ (Fin r)) :
    let Ar := pgReducedMatrix A U
    let br := pgReducedRhs A U b
    ‖U.toEuclideanLin c_hat - x‖ ≤
      ‖U‖ * ((‖Ar⁻¹‖ / (1 - ‖Ar⁻¹‖ * ‖Ar_hat - Ar‖)) *
          (‖br_hat - br‖ + ‖Ar_hat - Ar‖ * ‖c‖)) +
        A.l2CondNumber * ‖U.toEuclideanLin y - x‖ := by
  intro Ar br
  have htri : ‖U.toEuclideanLin c_hat - x‖ ≤
      ‖U.toEuclideanLin (c_hat - c)‖ + ‖U.toEuclideanLin c - x‖ := by
    rw [map_sub, ← sub_add_sub_cancel (U.toEuclideanLin c_hat) (U.toEuclideanLin c) x]
    exact norm_add_le _ _
  have hc' : Ar.toEuclideanLin c = br := by
    rwa [solvesProjectionRom_iff, Matrix.mul_assoc, ← pgReducedMatrix_def,
      ← pgReducedRhs_def] at hc
  have hc_err :=
    norm_ommiOnlineSolve_sub_le (pgReducedMatrix_posDef hA hU).isUnit hstab hc' hc_hat
  have hU_mul : ‖U.toEuclideanLin (c_hat - c)‖ ≤ ‖U‖ * ‖c_hat - c‖ := by
    simpa [Matrix.toLpLin_apply] using U.l2_opNorm_mulVec (c_hat - c)
  exact htri.trans (add_le_add (hU_mul.trans (mul_le_mul_of_nonneg_left hc_err (norm_nonneg _)))
    (norm_sub_pg_le_l2CondNumber_mul hA U hx hc y))

/-- **Connected OMMI-POD full-order reconstruction error bound** against the exact scalar flux
`φ` at any contractive query parameter `θ` under an arbitrary matrix-manifold scheme `scheme`. -/
theorem ommiOnlineSolveWith_fullOrderError_le {α : Type*} [Fintype α] [DecidableEq α]
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)}
    (sys : EuclideanSpace ℝ (Fin P) → DiscreteTransportEqs α (Fin n))
    (snaps : Fin (Ns + 1) → EuclideanSpace ℝ (Fin n))
    (r : ℕ) (scheme : SpdManifoldScheme r) (hr : r ≤ min n (Ns + 1))
    (hKtrain : ∀ k, ‖(sys (params k)).scatteringIterationOp‖ < 1)
    {θ : EuclideanSpace ℝ (Fin P)} (hKθ : ‖(sys θ).scatteringIterationOp‖ < 1)
    {φ : EuclideanSpace ℝ (Fin n)}
    (hφ : (sys θ).eliminatedMatrix.toEuclideanLin φ = (sys θ).eliminatedRhs)
    {c : EuclideanSpace ℝ (Fin r)}
    (hc : SolvesProjectionRom
      ((sys θ).eliminatedMatrix * podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr)
      (sys θ).eliminatedMatrix
      (podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr)
      (sys θ).eliminatedRhs c)
    (hstab :
      let Ur := podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr
      let lib := buildTransportPgLibrary params sys Ur
      let Ar := pgReducedMatrix (sys θ).eliminatedMatrix Ur
      ‖Ar⁻¹‖ * ‖ommiMatrixInterpWith scheme K lib θ - Ar‖ < 1) :
    let Ur := podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr
    let lib := buildTransportPgLibrary params sys Ur
    let Ar := pgReducedMatrix (sys θ).eliminatedMatrix Ur
    let br := pgReducedRhs (sys θ).eliminatedMatrix Ur (sys θ).eliminatedRhs
    let cHat := ommiOnlineSolveWith scheme K lib θ
    ‖Ur.toEuclideanLin cHat - φ‖ ≤
      ‖Ur‖ * ((‖Ar⁻¹‖ / (1 - ‖Ar⁻¹‖ * ‖ommiMatrixInterpWith scheme K lib θ - Ar‖)) *
          (‖ommiRhsInterp K lib θ - br‖ +
            ‖ommiMatrixInterpWith scheme K lib θ - Ar‖ * ‖c‖)) +
        (sys θ).eliminatedMatrix.l2CondNumber *
          ‖Ur.toEuclideanLin (Urᵀ.toEuclideanLin φ) - φ‖ := by
  intro Ur lib Ar br cHat
  have hUr : Ur.IsOrthonormalCols :=
    podBasisMatrix_isOrthonormalCols (ReducedOrder.snapshotMatrix snaps) r hr
  have hlib : ∀ k, (lib.matrices k).PosDef :=
    buildTransportPgLibrary_posDef params sys hKtrain hUr
  have hAθ : IsUnit (sys θ).eliminatedMatrix :=
    ((sys θ).isUnit_and_norm_inv_le_of_opNorm_lt_one hKθ).1
  have hcHat : (ommiMatrixInterpWith scheme K lib θ).toEuclideanLin cHat =
      ommiRhsInterp K lib θ :=
    (ommiOnlineSolveWith_spec scheme hlib θ).1
  exact ommiFullOrderError_le hAθ hUr hφ hstab hc hcHat (Urᵀ.toEuclideanLin φ)

/-- **Existential OMMI-POD full-order reconstruction error bound** under an arbitrary matrix
manifold interpolation `scheme`: constructs `c = A_r⁻¹ b_r` internally and establishes the full
order error bound of `ommiOnlineSolveWith_fullOrderError_le`. -/
theorem exists_pgCoeff_and_ommiOnlineSolveWith_fullOrderError_le
    {α : Type*} [Fintype α] [DecidableEq α]
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)}
    (sys : EuclideanSpace ℝ (Fin P) → DiscreteTransportEqs α (Fin n))
    (snaps : Fin (Ns + 1) → EuclideanSpace ℝ (Fin n))
    (r : ℕ) (scheme : SpdManifoldScheme r) (hr : r ≤ min n (Ns + 1))
    (hKtrain : ∀ k, ‖(sys (params k)).scatteringIterationOp‖ < 1)
    {θ : EuclideanSpace ℝ (Fin P)} (hKθ : ‖(sys θ).scatteringIterationOp‖ < 1)
    {φ : EuclideanSpace ℝ (Fin n)}
    (hφ : (sys θ).eliminatedMatrix.toEuclideanLin φ = (sys θ).eliminatedRhs)
    (hstab :
      let Ur := podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr
      let lib := buildTransportPgLibrary params sys Ur
      let Ar := pgReducedMatrix (sys θ).eliminatedMatrix Ur
      ‖Ar⁻¹‖ * ‖ommiMatrixInterpWith scheme K lib θ - Ar‖ < 1) :
    let Ur := podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr
    let lib := buildTransportPgLibrary params sys Ur
    let Ar := pgReducedMatrix (sys θ).eliminatedMatrix Ur
    let br := pgReducedRhs (sys θ).eliminatedMatrix Ur (sys θ).eliminatedRhs
    let cHat := ommiOnlineSolveWith scheme K lib θ
    ∃ c : EuclideanSpace ℝ (Fin r),
      SolvesProjectionRom ((sys θ).eliminatedMatrix * Ur) (sys θ).eliminatedMatrix Ur
        (sys θ).eliminatedRhs c ∧
      ‖Ur.toEuclideanLin cHat - φ‖ ≤
        ‖Ur‖ * ((‖Ar⁻¹‖ / (1 - ‖Ar⁻¹‖ * ‖ommiMatrixInterpWith scheme K lib θ - Ar‖)) *
            (‖ommiRhsInterp K lib θ - br‖ +
              ‖ommiMatrixInterpWith scheme K lib θ - Ar‖ * ‖c‖)) +
          (sys θ).eliminatedMatrix.l2CondNumber *
            ‖Ur.toEuclideanLin (Urᵀ.toEuclideanLin φ) - φ‖ := by
  intro Ur lib Ar br cHat
  have hUr : Ur.IsOrthonormalCols :=
    podBasisMatrix_isOrthonormalCols (ReducedOrder.snapshotMatrix snaps) r hr
  have hAθ : IsUnit (sys θ).eliminatedMatrix :=
    ((sys θ).isUnit_and_norm_inv_le_of_opNorm_lt_one hKθ).1
  have hAr_det : IsUnit Ar.det :=
    (Matrix.isUnit_iff_isUnit_det Ar).mp (pgReducedMatrix_posDef hAθ hUr).isUnit
  let c : EuclideanSpace ℝ (Fin r) := Ar⁻¹.toEuclideanLin br
  have hc : SolvesProjectionRom ((sys θ).eliminatedMatrix * Ur) (sys θ).eliminatedMatrix Ur
      (sys θ).eliminatedRhs c := by
    rw [solvesProjectionRom_iff, Matrix.mul_assoc, ← pgReducedMatrix_def, ← pgReducedRhs_def]
    apply WithLp.ofLp_injective 2
    change Ar *ᵥ (Ar⁻¹ *ᵥ br.ofLp) = br.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAr_det, Matrix.one_mulVec]
  exact ⟨c, hc,
    ommiOnlineSolveWith_fullOrderError_le sys snaps r scheme hr hKtrain hKθ hφ hc hstab⟩

/-- **Exact nodal specialization of the OMMI-POD full-order error bound** under an arbitrary
matrix-manifold scheme `scheme`: at any training node `θ = params j` when
`hG : (rbfGramMatrix K params).PosDef`, the matrix and RHS interpolation errors vanish. -/
theorem ommiOnlineSolveWith_fullOrderError_at_node_le
    {α : Type*} [Fintype α] [DecidableEq α]
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)}
    (sys : EuclideanSpace ℝ (Fin P) → DiscreteTransportEqs α (Fin n))
    (snaps : Fin (Ns + 1) → EuclideanSpace ℝ (Fin n))
    (r : ℕ) (scheme : SpdManifoldScheme r) (hr : r ≤ min n (Ns + 1))
    (hG : (rbfGramMatrix K params).PosDef)
    (hKtrain : ∀ k, ‖(sys (params k)).scatteringIterationOp‖ < 1)
    (j : Fin (Ns + 1)) {φ : EuclideanSpace ℝ (Fin n)}
    (hφ : (sys (params j)).eliminatedMatrix.toEuclideanLin φ = (sys (params j)).eliminatedRhs) :
    let Ur := podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr
    let lib := buildTransportPgLibrary params sys Ur
    let Ar := pgReducedMatrix (sys (params j)).eliminatedMatrix Ur
    let br := pgReducedRhs (sys (params j)).eliminatedMatrix Ur (sys (params j)).eliminatedRhs
    ommiMatrixInterpWith scheme K lib (params j) = Ar ∧
      ommiRhsInterp K lib (params j) = br ∧
      ‖Ur.toEuclideanLin (ommiOnlineSolveWith scheme K lib (params j)) - φ‖ ≤
        (sys (params j)).eliminatedMatrix.l2CondNumber *
          ‖Ur.toEuclideanLin (Urᵀ.toEuclideanLin φ) - φ‖ := by
  intro Ur lib Ar br
  have hUr : Ur.IsOrthonormalCols :=
    podBasisMatrix_isOrthonormalCols (ReducedOrder.snapshotMatrix snaps) r hr
  have hlib : ∀ k, (lib.matrices k).PosDef :=
    buildTransportPgLibrary_posDef params sys hKtrain hUr
  have hmat : ommiMatrixInterpWith scheme K lib (params j) = Ar :=
    ommiMatrixInterpWith_apply_node scheme K lib hG j (hlib j)
  have hrhs : ommiRhsInterp K lib (params j) = br :=
    ommiRhsInterp_apply_node K lib hG j
  have hstab : ‖Ar⁻¹‖ * ‖ommiMatrixInterpWith scheme K lib (params j) - Ar‖ < 1 := by simp [hmat]
  obtain ⟨c, _, hbound⟩ := exists_pgCoeff_and_ommiOnlineSolveWith_fullOrderError_le
    sys snaps r scheme hr hKtrain (hKtrain j) hφ hstab
  refine ⟨hmat, hrhs, ?_⟩
  dsimp only [Ur, lib, Ar, br] at hmat hrhs ⊢
  simpa [hmat, hrhs] using hbound

/-- **Connected OMMI-POD full-order reconstruction error bound** against the exact scalar flux
`φ` at any contractive query parameter `θ` (`logEuclideanScheme` specialization). -/
theorem ommiOnlineSolve_fullOrderError_le {α : Type*} [Fintype α] [DecidableEq α]
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)}
    (sys : EuclideanSpace ℝ (Fin P) → DiscreteTransportEqs α (Fin n))
    (snaps : Fin (Ns + 1) → EuclideanSpace ℝ (Fin n))
    (r : ℕ) (hr : r ≤ min n (Ns + 1))
    (hKtrain : ∀ k, ‖(sys (params k)).scatteringIterationOp‖ < 1)
    {θ : EuclideanSpace ℝ (Fin P)} (hKθ : ‖(sys θ).scatteringIterationOp‖ < 1)
    {φ : EuclideanSpace ℝ (Fin n)}
    (hφ : (sys θ).eliminatedMatrix.toEuclideanLin φ = (sys θ).eliminatedRhs)
    {c : EuclideanSpace ℝ (Fin r)}
    (hc : SolvesProjectionRom
      ((sys θ).eliminatedMatrix * podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr)
      (sys θ).eliminatedMatrix
      (podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr)
      (sys θ).eliminatedRhs c)
    (hstab :
      let Ur := podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr
      let lib := buildTransportPgLibrary params sys Ur
      let Ar := pgReducedMatrix (sys θ).eliminatedMatrix Ur
      ‖Ar⁻¹‖ * ‖ommiMatrixInterp K lib θ - Ar‖ < 1) :
    let Ur := podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr
    let lib := buildTransportPgLibrary params sys Ur
    let Ar := pgReducedMatrix (sys θ).eliminatedMatrix Ur
    let br := pgReducedRhs (sys θ).eliminatedMatrix Ur (sys θ).eliminatedRhs
    let cHat := ommiOnlineSolve K lib θ
    ‖Ur.toEuclideanLin cHat - φ‖ ≤
      ‖Ur‖ * ((‖Ar⁻¹‖ / (1 - ‖Ar⁻¹‖ * ‖ommiMatrixInterp K lib θ - Ar‖)) *
          (‖ommiRhsInterp K lib θ - br‖ + ‖ommiMatrixInterp K lib θ - Ar‖ * ‖c‖)) +
        (sys θ).eliminatedMatrix.l2CondNumber *
          ‖Ur.toEuclideanLin (Urᵀ.toEuclideanLin φ) - φ‖ :=
  ommiOnlineSolveWith_fullOrderError_le
    sys snaps r (logEuclideanScheme r) hr hKtrain hKθ hφ hc hstab

/-- **Existential OMMI-POD full-order reconstruction error bound**: constructs the unique exact
Petrov–Galerkin coefficient vector `c = A_r⁻¹ b_r` internally without external `{c}`/`(hc)`
hypotheses and establishes the full-order error bound of `ommiOnlineSolve_fullOrderError_le`. -/
theorem exists_pgCoeff_and_ommiOnlineSolve_fullOrderError_le {α : Type*} [Fintype α] [DecidableEq α]
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)}
    (sys : EuclideanSpace ℝ (Fin P) → DiscreteTransportEqs α (Fin n))
    (snaps : Fin (Ns + 1) → EuclideanSpace ℝ (Fin n))
    (r : ℕ) (hr : r ≤ min n (Ns + 1))
    (hKtrain : ∀ k, ‖(sys (params k)).scatteringIterationOp‖ < 1)
    {θ : EuclideanSpace ℝ (Fin P)} (hKθ : ‖(sys θ).scatteringIterationOp‖ < 1)
    {φ : EuclideanSpace ℝ (Fin n)}
    (hφ : (sys θ).eliminatedMatrix.toEuclideanLin φ = (sys θ).eliminatedRhs)
    (hstab :
      let Ur := podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr
      let lib := buildTransportPgLibrary params sys Ur
      let Ar := pgReducedMatrix (sys θ).eliminatedMatrix Ur
      ‖Ar⁻¹‖ * ‖ommiMatrixInterp K lib θ - Ar‖ < 1) :
    let Ur := podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr
    let lib := buildTransportPgLibrary params sys Ur
    let Ar := pgReducedMatrix (sys θ).eliminatedMatrix Ur
    let br := pgReducedRhs (sys θ).eliminatedMatrix Ur (sys θ).eliminatedRhs
    let cHat := ommiOnlineSolve K lib θ
    ∃ c : EuclideanSpace ℝ (Fin r),
      SolvesProjectionRom ((sys θ).eliminatedMatrix * Ur) (sys θ).eliminatedMatrix Ur
        (sys θ).eliminatedRhs c ∧
      ‖Ur.toEuclideanLin cHat - φ‖ ≤
        ‖Ur‖ * ((‖Ar⁻¹‖ / (1 - ‖Ar⁻¹‖ * ‖ommiMatrixInterp K lib θ - Ar‖)) *
            (‖ommiRhsInterp K lib θ - br‖ + ‖ommiMatrixInterp K lib θ - Ar‖ * ‖c‖)) +
          (sys θ).eliminatedMatrix.l2CondNumber *
            ‖Ur.toEuclideanLin (Urᵀ.toEuclideanLin φ) - φ‖ :=
  exists_pgCoeff_and_ommiOnlineSolveWith_fullOrderError_le
    sys snaps r (logEuclideanScheme r) hr hKtrain hKθ hφ hstab

/-- **Exact nodal specialization of the OMMI-POD full-order error bound**: at any training node
`θ = params j` when `hG : (rbfGramMatrix K params).PosDef`, the matrix and RHS interpolation
errors vanish (`ommiMatrixInterp K lib (params j) = Ar` and `ommiRhsInterp K lib (params j) = br`),
reducing the full-order error bound purely to the Petrov–Galerkin POD projection error. -/
theorem ommiOnlineSolve_fullOrderError_at_node_le {α : Type*} [Fintype α] [DecidableEq α]
    {K : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ}
    {params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)}
    (sys : EuclideanSpace ℝ (Fin P) → DiscreteTransportEqs α (Fin n))
    (snaps : Fin (Ns + 1) → EuclideanSpace ℝ (Fin n))
    (r : ℕ) (hr : r ≤ min n (Ns + 1))
    (hG : (rbfGramMatrix K params).PosDef)
    (hKtrain : ∀ k, ‖(sys (params k)).scatteringIterationOp‖ < 1)
    (j : Fin (Ns + 1)) {φ : EuclideanSpace ℝ (Fin n)}
    (hφ : (sys (params j)).eliminatedMatrix.toEuclideanLin φ = (sys (params j)).eliminatedRhs) :
    let Ur := podBasisMatrix (ReducedOrder.snapshotMatrix snaps) r hr
    let lib := buildTransportPgLibrary params sys Ur
    let Ar := pgReducedMatrix (sys (params j)).eliminatedMatrix Ur
    let br := pgReducedRhs (sys (params j)).eliminatedMatrix Ur (sys (params j)).eliminatedRhs
    ommiMatrixInterp K lib (params j) = Ar ∧
      ommiRhsInterp K lib (params j) = br ∧
      ‖Ur.toEuclideanLin (ommiOnlineSolve K lib (params j)) - φ‖ ≤
        (sys (params j)).eliminatedMatrix.l2CondNumber *
          ‖Ur.toEuclideanLin (Urᵀ.toEuclideanLin φ) - φ‖ :=
  ommiOnlineSolveWith_fullOrderError_at_node_le
    sys snaps r (logEuclideanScheme r) hr hG hKtrain j hφ

end OnlineSolveAndBounds

end Papers.arxiv_2512_13963
