module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Schäfers, Jacob Finkenrath, Michael
   Günther, Francesco Knechtli, "Numerical stability of force-gradient integrators and their
   Hessian-free variants in lattice QCD simulations", arXiv:2506.08813 (v2),
   https://arxiv.org/abs/2506.08813v2, DOI: https://doi.org/10.1016/j.cpc.2026.110034. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ForceGradient
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separable Hamiltonian Systems and Symplectic Splitting Methods

Under standard Lean axioms, this module formalizes Sections 2.1 and 2.2
(`integrators.tex`, lines 1–108, Eqs. (2)–(9)) of Schäfers,
Finkenrath, Günther, and Knechtli (`arXiv:2506.08813v2`), building on
`PaperLib.NumericalAnalysis.TimeIntegration.ForceGradient`:

1. **Separable Hamiltonian system on $\mathbb{R}^{2d}$ (Eqs. (2)–(3))**: `kineticEnergy`,
   `separableHamiltonian`, coordinate gradient of kinetic energy for symmetric and positive
   definite mass matrices `M`, Hamiltonian vector fields, equations of motion, and exact energy
   conservation.
2. **Subsystems and exact flows (Eqs. (4)–(6))**: `coordPositionUpdate` and
   `coordMomentumUpdate`, bridged to `NumericalAnalysis.positionUpdate` and
   `NumericalAnalysis.momentumUpdate`, with subsystem ODEs and additive one-parameter group laws.
3. **Coordinate symplecticity, splitting methods, symmetry, and consistency (Eqs. (7)–(9))**:
   `coordSymplecticForm`, `IsCoordSymplecticLinear`, `IsCoordSymplecticAt`, `euclidPhaseEquiv`,
   `SplittingStage`, `splittingMethod`, velocity-version and position-version symmetry relations,
   consistency, coordinate symplecticity, volume preservation, and time-reversibility.
4. **Local truncation error and convergence order $\ge 2$ (lines 93–106)**: first-order local
   accuracy $\mathcal{O}(h^2)$ for consistent methods under $C^2$ potentials, and second-order
   local accuracy $\mathcal{O}(h^3)$ (convergence order $n \ge 2$) for consistent self-adjoint
   methods under $C^3$ potentials.

## Main declarations

- `Papers.arxiv_2506_08813.kineticEnergy`, `Papers.arxiv_2506_08813.separableHamiltonian`,
  `Papers.arxiv_2506_08813.coordGrad_kineticEnergy_of_posDef`,
  `Papers.arxiv_2506_08813.hasDerivAt_separableHamiltonian_eq_zero`.
- `Papers.arxiv_2506_08813.coordPositionUpdate`, `Papers.arxiv_2506_08813.coordMomentumUpdate`,
  `Papers.arxiv_2506_08813.coordSymplecticForm`, `Papers.arxiv_2506_08813.IsCoordSymplecticAt`.
- `Papers.arxiv_2506_08813.SplittingStage`, `Papers.arxiv_2506_08813.splittingMethod`,
  `Papers.arxiv_2506_08813.IsVelocitySymmetricSplitting`,
  `Papers.arxiv_2506_08813.IsPositionSymmetricSplitting`,
  `Papers.arxiv_2506_08813.IsSelfAdjointSplitting`,
  `Papers.arxiv_2506_08813.IsConsistentSplitting`.
- `Papers.arxiv_2506_08813.IsConsistentSplitting.splittingMethod_sub_trajectory_isBigO_sq`,
  `Papers.arxiv_2506_08813.IsSelfAdjointSplitting.splittingMethod_sub_trajectory_isBigO_cube`.

## Source correspondence

- `integrators.tex` (`arXiv:2506.08813v2`, Sections 2.1–2.2):
  - Eqs. (2)–(3):
    `kineticEnergy`, `separableHamiltonian`, `coordGrad_kineticEnergy_of_posDef`,
    `hamiltonianVectorField_eq_of_posDef`, `hasDerivAt_hamiltonianEquations_iff`,
    `hasDerivAt_hamiltonianEquations_iff_of_posDef`, `hasDerivAt_separableHamiltonian_eq_zero`.
  - Eqs. (4)–(6): `coordPositionUpdate`, `coordMomentumUpdate`,
    `hasDerivAt_coordPositionUpdate`, `hasDerivAt_coordMomentumUpdate`, `coordPositionUpdate_add`,
    `coordMomentumUpdate_add`.
  - Eqs. (7)–(9):
    `SplittingStage`, `splittingMethod`, `IsVelocitySymmetricSplitting`,
    `IsPositionSymmetricSplitting`, `IsSelfAdjointSplitting`, `IsConsistentSplitting`,
    `isCoordSymplecticAt_splittingMethod`, `isVolumePreservingMap_splittingMethod`,
    `IsSelfAdjointSplitting.splittingMethod_neg_cancel` (Eq. (8a) writes `b_\ell = s_{s-\ell+1}` as
    a typographic slip for `b_\ell = b_{s-\ell+1}`, with index bounds $\ell = 1, \dots, s - 1$).
  - Lines 93–106 (convergence order of consistent and self-adjoint splitting methods):
    `IsConsistentSplitting.splittingMethod_sub_trajectory_isBigO_sq`,
    `IsSelfAdjointSplitting.splittingMethod_sub_trajectory_isBigO_cube`,
    `forceGradientIntegrator_sub_trajectory_isBigO_sq`,
    `forceGradientIntegrator_sub_trajectory_isBigO_cube`.

## Formalization Notes

None.
-/

public section

open scoped Topology Matrix

namespace Papers.arxiv_2506_08813

open NumericalAnalysis

/-! ### 1. Separable Hamiltonian System on $\mathbb{R}^{2d}$ -/

section HamiltonianSystem
variable {d : ℕ}

/-- Continuous linear map on `Fin d → ℝ` induced by left multiplication by `M`. -/
noncomputable def massLinearMap (M : Matrix (Fin d) (Fin d) ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (Matrix.toLin' M).toContinuousLinearMap
theorem massLinearMap_def (M : Matrix (Fin d) (Fin d) ℝ) :
    massLinearMap M = (Matrix.toLin' M).toContinuousLinearMap := by rfl
@[simp, grind =] theorem massLinearMap_apply (M : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) :
    massLinearMap M p = M *ᵥ p := by rfl

/-- Separable quadratic kinetic energy $\mathcal{T}(\mathbf{p}) = \frac{1}{2} \mathbf{p}^\top
\mathbf{M} \mathbf{p}$ on `Fin d → ℝ`. -/
noncomputable def kineticEnergy (M : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct p (M *ᵥ p)
theorem kineticEnergy_def (M : Matrix (Fin d) (Fin d) ℝ) :
    kineticEnergy M = fun p ↦ (1 / 2 : ℝ) * dotProduct p (M *ᵥ p) := by rfl
@[simp, grind =] theorem kineticEnergy_apply (M : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) :
    kineticEnergy M p = (1 / 2 : ℝ) * dotProduct p (M *ᵥ p) := by rfl

/-- Separable Hamiltonian $\mathcal{H}(\mathbf{q}, \mathbf{p}) = \mathcal{T}(\mathbf{p}) +
\mathcal{V}(\mathbf{q})$ on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
noncomputable def separableHamiltonian (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  kineticEnergy M z.2 + V z.1
theorem separableHamiltonian_def (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ) :
    separableHamiltonian M V = fun z ↦ kineticEnergy M z.2 + V z.1 := by rfl
@[simp, grind =] theorem separableHamiltonian_apply (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    separableHamiltonian M V z = kineticEnergy M z.2 + V z.1 := by rfl

/-- Every positive definite real matrix is symmetric. -/
theorem isSymm_of_posDef {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) : M.IsSymm := by
  ext i j; simpa [Matrix.transpose_apply] using congrFun (congrFun hM.isHermitian.eq i) j

/-- Fréchet derivative of `kineticEnergy M` at `p` for a symmetric matrix `M`. -/
theorem hasFDerivAt_kineticEnergy_of_isSymm {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (p : Fin d → ℝ) :
    HasFDerivAt (kineticEnergy M) (∑ i : Fin d, (M *ᵥ p) i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) p := by
  have hk_eq : kineticEnergy M = fun x : Fin d → ℝ ↦
      (1 / 2 : ℝ) * ∑ j : Fin d, x j * (M *ᵥ x) j := by funext x; simp [dotProduct]
  have hsum : HasFDerivAt (fun x : Fin d → ℝ ↦ ∑ j : Fin d, x j * (M *ᵥ x) j)
      (∑ j : Fin d, (p j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
        (massLinearMap M) +
        (M *ᵥ p) j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)) p :=
    HasFDerivAt.fun_sum fun j _ ↦ by
      have h1 := hasFDerivAt_apply (𝕜 := ℝ) j p
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).hasFDerivAt.comp p
        (massLinearMap M).hasFDerivAt
      simpa [smul_eq_mul] using h1.fun_mul h2
  rw [hk_eq]
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
    add_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, massLinearMap_apply]
  have hsym_sum : (∑ j : Fin d, p j * (M *ᵥ v) j) = ∑ i : Fin d, (M *ᵥ p) i * v i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : M j i = M i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hM i) j
    rw [hij]; ring
  rw [Finset.sum_add_distrib, hsym_sum]; ring

/-- `kineticEnergy M` is $C^n$ on `Fin d → ℝ` for every $n \in \mathbb{N}_\infty$. -/
theorem contDiff_kineticEnergy (M : Matrix (Fin d) (Fin d) ℝ) {n : ℕ∞} :
    ContDiff ℝ n (kineticEnergy M) := by
  rw [show kineticEnergy M = fun x : Fin d → ℝ ↦ (1 / 2 : ℝ) * ∑ j : Fin d, x j * (M *ᵥ x) j by
    funext x; simp [dotProduct]]
  exact contDiff_const.mul (ContDiff.sum fun j _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).contDiff.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
        (massLinearMap M)).contDiff)

/-- Coordinate gradient of `kineticEnergy M` equals `M *ᵥ p` for symmetric `M`. -/
theorem coordGrad_kineticEnergy_of_isSymm {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (p : Fin d → ℝ) : coordGrad (kineticEnergy M) p = M *ᵥ p := by
  ext i; rw [coordGrad_def, (hasFDerivAt_kineticEnergy_of_isSymm hM p).fderiv]
  simp [Pi.single_apply]
/-- Coordinate gradient of `kineticEnergy M` equals `M *ᵥ p` for positive definite `M`. -/
theorem coordGrad_kineticEnergy_of_posDef {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (p : Fin d → ℝ) : coordGrad (kineticEnergy M) p = M *ᵥ p :=
  coordGrad_kineticEnergy_of_isSymm (isSymm_of_posDef hM) p

/-- Coordinate formula for the first component of the kinetic vector field $\hat{\mathcal{T}}$. -/
theorem kineticVectorField_massLinearMap_fst (M : Matrix (Fin d) (Fin d) ℝ) (q p : Fin d → ℝ)
    (i : Fin d) : (kineticVectorField (massLinearMap M) (q, p)).1 i = ∑ j : Fin d, M i j * p j := by
  rw [kineticVectorField_fst, massLinearMap_apply]; rfl
/-- Second component of the kinetic vector field $\hat{\mathcal{T}}$ vanishes identically. -/
theorem kineticVectorField_massLinearMap_snd (M : Matrix (Fin d) (Fin d) ℝ) (q p : Fin d → ℝ) :
    (kineticVectorField (massLinearMap M) (q, p)).2 = 0 :=
  kineticVectorField_snd (massLinearMap M) (q, p)
/-- First component of the potential vector field $\hat{\mathcal{V}}$ vanishes identically. -/
theorem potentialVectorField_coordGrad_fst (V : (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    (potentialVectorField (coordGrad V) (q, p)).1 = 0 :=
  potentialVectorField_fst (coordGrad V) (q, p)
/-- Coordinate formula for the second component of $\hat{\mathcal{V}}$. -/
theorem potentialVectorField_coordGrad_snd (V : (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) (i : Fin d) :
    (potentialVectorField (coordGrad V) (q, p)).2 i = -coordGrad V q i := by rfl

/-- Identification of $(\nabla_{\mathbf{p}}\mathcal{T}(\mathbf{p}), -\nabla_{\mathbf{q}}
\mathcal{V}(\mathbf{q}))$ with $\hat{\mathcal{T}} + \hat{\mathcal{V}}$ for symmetric `M`. -/
theorem hamiltonianVectorField_eq_of_isSymm {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (V : (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    (coordGrad (kineticEnergy M) p, -coordGrad V q) =
      kineticVectorField (massLinearMap M) (q, p) + potentialVectorField (coordGrad V) (q, p) := by
  rw [coordGrad_kineticEnergy_of_isSymm hM p]; ext <;> simp
/-- Identification of $(\nabla_{\mathbf{p}}\mathcal{T}(\mathbf{p}), -\nabla_{\mathbf{q}}
\mathcal{V}(\mathbf{q}))$ with $\hat{\mathcal{T}} + \hat{\mathcal{V}}$ for positive definite `M`. -/
theorem hamiltonianVectorField_eq_of_posDef {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (V : (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    (coordGrad (kineticEnergy M) p, -coordGrad V q) =
      kineticVectorField (massLinearMap M) (q, p) + potentialVectorField (coordGrad V) (q, p) :=
  hamiltonianVectorField_eq_of_isSymm (isSymm_of_posDef hM) V q p

/-- Equivalence between componentwise equations of motion $\dot{\mathbf{q}} = \mathbf{M}\mathbf{p}$,
$\dot{\mathbf{p}} = -\mathcal{V}_{\mathbf{q}}(\mathbf{q})$ and the phase-space ODE along
$\hat{\mathcal{T}} + \hat{\mathcal{V}}$. -/
theorem hasDerivAt_hamiltonianEquations_iff (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)) (t : ℝ) :
    (HasDerivAt (fun s ↦ (z s).1) (M *ᵥ (z t).2) t ∧
      HasDerivAt (fun s ↦ (z s).2) (-coordGrad V (z t).1) t) ↔
      HasDerivAt z (kineticVectorField (massLinearMap M) (z t) +
        potentialVectorField (coordGrad V) (z t)) t := by
  rw [show kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t) =
      (M *ᵥ (z t).2, -coordGrad V (z t).1) by ext <;> simp]
  exact ⟨fun ⟨hq, hp⟩ ↦ hq.prodMk hp, fun hz ↦
    ⟨(ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).hasFDerivAt.comp_hasDerivAt t hz,
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).hasFDerivAt.comp_hasDerivAt t hz⟩⟩
/-- Equivalence between canonical Hamilton's equations and the phase-space ODE for symmetric `M`. -/
theorem hasDerivAt_hamiltonianEquations_iff_of_isSymm {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (V : (Fin d → ℝ) → ℝ) (z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)) (t : ℝ) :
    (HasDerivAt (fun s ↦ (z s).1) (coordGrad (kineticEnergy M) (z t).2) t ∧
      HasDerivAt (fun s ↦ (z s).2) (-coordGrad V (z t).1) t) ↔
      HasDerivAt z (kineticVectorField (massLinearMap M) (z t) +
        potentialVectorField (coordGrad V) (z t)) t := by
  rw [coordGrad_kineticEnergy_of_isSymm hM]; exact hasDerivAt_hamiltonianEquations_iff M V z t
/-- Equivalence between canonical Hamilton's equations and the phase-space ODE for `M.PosDef`. -/
theorem hasDerivAt_hamiltonianEquations_iff_of_posDef {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (V : (Fin d → ℝ) → ℝ) (z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)) (t : ℝ) :
    (HasDerivAt (fun s ↦ (z s).1) (coordGrad (kineticEnergy M) (z t).2) t ∧
      HasDerivAt (fun s ↦ (z s).2) (-coordGrad V (z t).1) t) ↔
      HasDerivAt z (kineticVectorField (massLinearMap M) (z t) +
        potentialVectorField (coordGrad V) (z t)) t :=
  hasDerivAt_hamiltonianEquations_iff_of_isSymm (isSymm_of_posDef hM) V z t

/-- Exact Hamiltonian energy conservation along any trajectory solving Hamilton's equations for a
symmetric mass matrix `M` and $C^1$ potential `V`. -/
theorem hasDerivAt_separableHamiltonian_eq_zero {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 1 V) (z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)) (t : ℝ)
    (hz : HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    HasDerivAt (fun s ↦ separableHamiltonian M V (z s)) 0 t := by
  obtain ⟨hq, hp⟩ := (hasDerivAt_hamiltonianEquations_iff M V z t).mpr hz
  have hT := (hasFDerivAt_kineticEnergy_of_isSymm hM (z t).2).comp_hasDerivAt t hp
  have hV_deriv : HasFDerivAt V (∑ i : Fin d, coordGrad V (z t).1 i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) (z t).1 := by
    refine ((hV.differentiable one_ne_zero) (z t).1).hasFDerivAt.congr_fderiv ?_
    ext v
    have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, coordGrad_def, mul_comm]
  refine (hT.fun_add (hV_deriv.comp_hasDerivAt t hq)).congr_deriv ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hc : (∑ i : Fin d, (M *ᵥ (z t).2) i * coordGrad V (z t).1 i) =
      ∑ i : Fin d, coordGrad V (z t).1 i * (M *ᵥ (z t).2) i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

end HamiltonianSystem

/-! ### 2. Subsystems and Exact Flows -/

section Subsystems
variable {d : ℕ}

/-- Exact flow of the kinetic subsystem: position update $\mathrm{e}^{t \hat{\mathcal{T}}}$. -/
noncomputable def coordPositionUpdate (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (z.1 + t • (M *ᵥ z.2), z.2)
theorem coordPositionUpdate_def (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    coordPositionUpdate M t = fun z ↦ (z.1 + t • (M *ᵥ z.2), z.2) := by rfl
@[simp, grind =] theorem coordPositionUpdate_fst (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    (coordPositionUpdate M t z).1 = z.1 + t • (M *ᵥ z.2) := by rfl
@[simp, grind =] theorem coordPositionUpdate_snd (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : (coordPositionUpdate M t z).2 = z.2 := by rfl

/-- Exact flow of the potential subsystem: momentum update $\mathrm{e}^{t \hat{\mathcal{V}}}$. -/
noncomputable def coordMomentumUpdate (V : (Fin d → ℝ) → ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (z.1, z.2 - t • coordGrad V z.1)
theorem coordMomentumUpdate_def (V : (Fin d → ℝ) → ℝ) (t : ℝ) :
    coordMomentumUpdate V t = fun z ↦ (z.1, z.2 - t • coordGrad V z.1) := by rfl
@[simp, grind =] theorem coordMomentumUpdate_fst (V : (Fin d → ℝ) → ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : (coordMomentumUpdate V t z).1 = z.1 := by rfl
@[simp, grind =] theorem coordMomentumUpdate_snd (V : (Fin d → ℝ) → ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    (coordMomentumUpdate V t z).2 = z.2 - t • coordGrad V z.1 := by rfl

/-- Bridge from `coordPositionUpdate` to `NumericalAnalysis.positionUpdate`. -/
theorem coordPositionUpdate_eq_positionUpdate (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordPositionUpdate M t z = positionUpdate (massLinearMap M) t z := by rfl

/-- Bridge from `coordMomentumUpdate` to `NumericalAnalysis.momentumUpdate`. -/
theorem coordMomentumUpdate_eq_momentumUpdate (V : (Fin d → ℝ) → ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordMomentumUpdate V t z = momentumUpdate (coordGrad V) t z := by rfl

/-- Kinetic subsystem ODE for `coordPositionUpdate` in coordinate vector form. -/
theorem hasDerivAt_coordPositionUpdate (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    HasDerivAt (fun s : ℝ ↦ coordPositionUpdate M s z)
      (M *ᵥ (coordPositionUpdate M t z).2, 0) t :=
  hasDerivAt_positionUpdate (massLinearMap M) t z

/-- Kinetic subsystem ODE for `coordPositionUpdate` along `kineticVectorField`. -/
theorem hasDerivAt_coordPositionUpdate_vf (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    HasDerivAt (fun s : ℝ ↦ coordPositionUpdate M s z)
      (kineticVectorField (massLinearMap M) (coordPositionUpdate M t z)) t :=
  hasDerivAt_positionUpdate (massLinearMap M) t z

/-- Potential subsystem ODE for `coordMomentumUpdate` in coordinate vector form. -/
theorem hasDerivAt_coordMomentumUpdate (V : (Fin d → ℝ) → ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    HasDerivAt (fun s : ℝ ↦ coordMomentumUpdate V s z)
      (0, -coordGrad V (coordMomentumUpdate V t z).1) t :=
  hasDerivAt_momentumUpdate (coordGrad V) t z

/-- Potential subsystem ODE for `coordMomentumUpdate` along `potentialVectorField`. -/
theorem hasDerivAt_coordMomentumUpdate_vf (V : (Fin d → ℝ) → ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    HasDerivAt (fun s : ℝ ↦ coordMomentumUpdate V s z)
      (potentialVectorField (coordGrad V) (coordMomentumUpdate V t z)) t :=
  hasDerivAt_momentumUpdate (coordGrad V) t z

@[simp, grind =] theorem coordPositionUpdate_zero (M : Matrix (Fin d) (Fin d) ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : coordPositionUpdate M 0 z = z :=
  positionUpdate_zero (massLinearMap M) z
/-- Additive one-parameter group law for `coordPositionUpdate`. -/
theorem coordPositionUpdate_add (M : Matrix (Fin d) (Fin d) ℝ) (s t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordPositionUpdate M s (coordPositionUpdate M t z) = coordPositionUpdate M (s + t) z :=
  positionUpdate_add (massLinearMap M) s t z
@[simp, grind =] theorem coordPositionUpdate_neg_cancel (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordPositionUpdate M (-t) (coordPositionUpdate M t z) = z :=
  positionUpdate_neg_cancel (massLinearMap M) t z
@[simp, grind =] theorem coordPositionUpdate_cancel_neg (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordPositionUpdate M t (coordPositionUpdate M (-t) z) = z :=
  positionUpdate_cancel_neg (massLinearMap M) t z

@[simp, grind =] theorem coordMomentumUpdate_zero (V : (Fin d → ℝ) → ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : coordMomentumUpdate V 0 z = z :=
  momentumUpdate_zero (coordGrad V) z
/-- Additive one-parameter group law for `coordMomentumUpdate`. -/
theorem coordMomentumUpdate_add (V : (Fin d → ℝ) → ℝ) (s t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordMomentumUpdate V s (coordMomentumUpdate V t z) = coordMomentumUpdate V (s + t) z :=
  momentumUpdate_add (coordGrad V) s t z
@[simp, grind =] theorem coordMomentumUpdate_neg_cancel (V : (Fin d → ℝ) → ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordMomentumUpdate V (-t) (coordMomentumUpdate V t z) = z :=
  momentumUpdate_neg_cancel (coordGrad V) t z
@[simp, grind =] theorem coordMomentumUpdate_cancel_neg (V : (Fin d → ℝ) → ℝ) (t : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordMomentumUpdate V t (coordMomentumUpdate V (-t) z) = z :=
  momentumUpdate_cancel_neg (coordGrad V) t z

end Subsystems

/-! ### 3. Coordinate Symplecticity and Splitting Methods -/

section CoordSymplectic
variable {d : ℕ}

/-- Canonical coordinate symplectic $2$-form $\omega(u, v) = u_1 \cdot v_2 - v_1 \cdot u_2$. -/
noncomputable def coordSymplecticForm (u v : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  dotProduct u.1 v.2 - dotProduct v.1 u.2
theorem coordSymplecticForm_def :
    coordSymplecticForm (d := d) = fun u v ↦ dotProduct u.1 v.2 - dotProduct v.1 u.2 := by rfl
@[simp, grind =] theorem coordSymplecticForm_apply (u v : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordSymplecticForm u v = dotProduct u.1 v.2 - dotProduct v.1 u.2 := by rfl

/-- A continuous linear map on `(Fin d → ℝ) × (Fin d → ℝ)` is coordinate symplectic if it
preserves `coordSymplecticForm`. -/
def IsCoordSymplecticLinear
    (L : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ))) : Prop :=
  ∀ u v : (Fin d → ℝ) × (Fin d → ℝ), coordSymplecticForm (L u) (L v) = coordSymplecticForm u v
theorem isCoordSymplecticLinear_def :
    IsCoordSymplecticLinear (d := d) = fun L ↦ ∀ u v : (Fin d → ℝ) × (Fin d → ℝ),
      coordSymplecticForm (L u) (L v) = coordSymplecticForm u v := by rfl
@[simp, grind =] theorem isCoordSymplecticLinear_iff
    {L : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ))} :
    IsCoordSymplecticLinear L ↔ ∀ u v : (Fin d → ℝ) × (Fin d → ℝ),
      coordSymplecticForm (L u) (L v) = coordSymplecticForm u v := by rfl

/-- A map $\Phi$ on `(Fin d → ℝ) × (Fin d → ℝ)` is coordinate Fréchet symplectic at `z` if it
admits a coordinate symplectic Fréchet derivative at `z`. -/
def IsCoordSymplecticAt
    (Φ : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ))
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : Prop :=
  ∃ L : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)),
    HasFDerivAt Φ L z ∧ IsCoordSymplecticLinear L
theorem isCoordSymplecticAt_def :
    IsCoordSymplecticAt (d := d) = fun Φ z ↦
      ∃ L : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)),
        HasFDerivAt Φ L z ∧ IsCoordSymplecticLinear L := by rfl
@[simp, grind =] theorem isCoordSymplecticAt_iff
    {Φ : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)}
    {z : (Fin d → ℝ) × (Fin d → ℝ)} :
    IsCoordSymplecticAt Φ z ↔
      ∃ L : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)),
        HasFDerivAt Φ L z ∧ IsCoordSymplecticLinear L := by rfl

/-- Identity map on `(Fin d → ℝ) × (Fin d → ℝ)` is coordinate symplectic at every point. -/
theorem isCoordSymplecticAt_id (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    IsCoordSymplecticAt id z :=
  ⟨ContinuousLinearMap.id ℝ _, hasFDerivAt_id z, fun _ _ ↦ rfl⟩

/-- Composition of coordinate Fréchet symplectic maps is coordinate Fréchet symplectic. -/
theorem IsCoordSymplecticAt.comp
    {Ψ Φ : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)}
    {z : (Fin d → ℝ) × (Fin d → ℝ)}
    (hΨ : IsCoordSymplecticAt Ψ (Φ z)) (hΦ : IsCoordSymplecticAt Φ z) :
    IsCoordSymplecticAt (Ψ ∘ Φ) z := by
  rcases hΨ with ⟨LΨ, hLΨ, hsymΨ⟩; rcases hΦ with ⟨LΦ, hLΦ, hsymΦ⟩
  exact ⟨LΨ.comp LΦ, hLΨ.comp z hLΦ, fun u v ↦ (hsymΨ (LΦ u) (LΦ v)).trans (hsymΦ u v)⟩

/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`
and `(Fin d → ℝ) × (Fin d → ℝ)`. -/
noncomputable def euclidPhaseEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).prodCongr (EuclideanSpace.equiv (Fin d) ℝ)
theorem euclidPhaseEquiv_def (d : ℕ) :
    euclidPhaseEquiv d =
      (EuclideanSpace.equiv (Fin d) ℝ).prodCongr (EuclideanSpace.equiv (Fin d) ℝ) := by rfl
@[simp, grind =] theorem euclidPhaseEquiv_apply (d : ℕ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    euclidPhaseEquiv d w =
      (EuclideanSpace.equiv (Fin d) ℝ w.1, EuclideanSpace.equiv (Fin d) ℝ w.2) := by rfl

private lemma pairingSymplecticForm_eq_coordSymplecticForm
    (a b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    SeparableSplitting.pairingSymplecticForm a b =
      coordSymplecticForm (euclidPhaseEquiv d a) (euclidPhaseEquiv d b) := by
  rw [SeparableSplitting.pairingSymplecticForm_apply, coordSymplecticForm_apply,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, euclidPhaseEquiv_apply]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Equivalence between `IsCoordSymplecticAt` on `(Fin d → ℝ) × (Fin d → ℝ)` and
`SeparableSplitting.IsSymplecticFDerivAt` on Euclidean product phase space. -/
theorem isCoordSymplecticAt_iff_isSymplecticFDerivAt
    (Φ : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ))
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    IsCoordSymplecticAt Φ z ↔
      SeparableSplitting.IsSymplecticFDerivAt
        (fun w ↦ (euclidPhaseEquiv d).symm (Φ (euclidPhaseEquiv d w)))
        ((euclidPhaseEquiv d).symm z) := by
  let e := euclidPhaseEquiv d
  constructor
  · rintro ⟨L, hL, hsym⟩
    let L_e := e.symm.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap)
    refine ⟨L_e, ?_, fun u v ↦ ?_⟩
    · have hL' : HasFDerivAt Φ L (e (e.symm z)) := by rwa [e.apply_symm_apply z]
      exact e.symm.toContinuousLinearMap.hasFDerivAt.comp (e.symm z)
        (hL'.comp (e.symm z) e.toContinuousLinearMap.hasFDerivAt)
    · rw [pairingSymplecticForm_eq_coordSymplecticForm,
        pairingSymplecticForm_eq_coordSymplecticForm]
      simpa [L_e, e] using hsym (e u) (e v)
  · rintro ⟨L_e, hL_e, hsym⟩
    let L := e.toContinuousLinearMap.comp (L_e.comp e.symm.toContinuousLinearMap)
    refine ⟨L, ?_, fun u v ↦ ?_⟩
    · have h1 := (e.toContinuousLinearMap.hasFDerivAt.comp (e.symm z) hL_e).comp z
        e.symm.toContinuousLinearMap.hasFDerivAt
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        change e (e.symm (Φ (e (e.symm w)))) = Φ w
        rw [e.apply_symm_apply, e.apply_symm_apply])
    · have hLu : L u = e (L_e (e.symm u)) := rfl
      have hLv : L v = e (L_e (e.symm v)) := rfl
      rw [hLu, hLv, ← pairingSymplecticForm_eq_coordSymplecticForm, hsym (e.symm u) (e.symm v),
        pairingSymplecticForm_eq_coordSymplecticForm, e.apply_symm_apply, e.apply_symm_apply]

private lemma dotProduct_mulVec_comm_iff_isSymm (K : Matrix (Fin d) (Fin d) ℝ) :
    (∀ u v : Fin d → ℝ, dotProduct u (K *ᵥ v) = dotProduct v (K *ᵥ u)) ↔ K.IsSymm := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun hK u v ↦ ?_⟩
  · simpa [Matrix.transpose_apply, dotProduct, Matrix.mulVec, Pi.single_apply] using
      h (Pi.single j 1) (Pi.single i 1)
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : K j i = K i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hK i) j
    rw [hij]; ring

/-- Characterization of coordinate Fréchet symplecticity for a momentum shear
$(q, p) \mapsto (q, p + F(q))$: when `F` has Fréchet derivative `massLinearMap K` at `z.1`, the
shear is coordinate symplectic at `z` if and only if `K` is symmetric. -/
theorem isCoordSymplecticAt_momentumShear_iff {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {K : Matrix (Fin d) (Fin d) ℝ} {z : (Fin d → ℝ) × (Fin d → ℝ)}
    (hF : HasFDerivAt F (massLinearMap K) z.1) :
    IsCoordSymplecticAt (fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ (w.1, w.2 + F w.1)) z ↔ K.IsSymm := by
  let L₀ : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) :=
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).prod
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ) +
        (massLinearMap K).comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)))
  have hΦ : HasFDerivAt (fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ (w.1, w.2 + F w.1)) L₀ z :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (hF.comp z hasFDerivAt_fst))
  have hsymL₀ : IsCoordSymplecticLinear L₀ ↔ K.IsSymm := by
    rw [← dotProduct_mulVec_comm_iff_isSymm K, isCoordSymplecticLinear_iff]
    refine ⟨fun h u₁ v₁ ↦ ?_, fun h u v ↦ ?_⟩
    · simpa [L₀, coordSymplecticForm_apply, sub_eq_zero] using h (u₁, 0) (v₁, 0)
    · simp only [L₀, coordSymplecticForm_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
        ContinuousLinearMap.comp_apply, massLinearMap_apply, dotProduct_add]
      linarith [h u.1 v.1]
  rw [← hsymL₀, isCoordSymplecticAt_iff]
  exact ⟨fun ⟨L, hL, hs⟩ ↦ hL.unique hΦ ▸ hs, fun hs ↦ ⟨L₀, hΦ, hs⟩⟩

/-- `coordPositionUpdate M t` is coordinate Fréchet symplectic everywhere for symmetric `M`. -/
theorem isCoordSymplecticAt_coordPositionUpdate {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (t : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    IsCoordSymplecticAt (coordPositionUpdate M t) z := by
  let L₀ : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) :=
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ) +
      t • (massLinearMap M).comp (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))).prod
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))
  have hΦ : HasFDerivAt (coordPositionUpdate M t) L₀ z :=
    (hasFDerivAt_fst.add
      (((massLinearMap M).hasFDerivAt.comp z hasFDerivAt_snd).const_smul t)).prodMk hasFDerivAt_snd
  refine ⟨L₀, hΦ, fun u v ↦ ?_⟩
  have hcomm := (dotProduct_mulVec_comm_iff_isSymm M).mpr hM u.2 v.2
  simp only [L₀, coordSymplecticForm_apply, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.coe_fst', smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', massLinearMap_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (M *ᵥ u.2) v.2, dotProduct_comm (M *ᵥ v.2) u.2, hcomm]; ring

/-- Fréchet derivative of `coordGrad V` at `q` for a $C^2$ potential `V` equals multiplication by
`Matrix.of (coordHess V q)`. -/
theorem hasFDerivAt_coordGrad_of_contDiff2 {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V)
    (q : Fin d → ℝ) :
    HasFDerivAt (coordGrad V) (massLinearMap (Matrix.of (coordHess V q))) q := by
  have hdiff : DifferentiableAt ℝ (coordGrad V) q :=
    (contDiff_coordGrad (n := 1) hV).differentiable one_ne_zero q
  refine hdiff.hasFDerivAt.congr_fderiv ?_
  ext v i
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have hf_pi : ∀ j : Fin d, fderiv ℝ (coordGrad V) q (Pi.single j 1) i = coordHess V q i j :=
    fun j ↦ by
      change (fderiv ℝ (fun x r ↦ coordGrad V x r) q (Pi.single j 1)) i = _
      rw [fderiv_pi (fun r ↦ differentiableAt_pi.mp hdiff r),
        ContinuousLinearMap.pi_apply, coordHess_def]
  conv_lhs => rw [hv, map_sum]
  simp only [massLinearMap_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hf_pi j, mul_comm]

/-- `coordMomentumUpdate V t` is coordinate Fréchet symplectic everywhere for any $C^2$ potential
`V`. -/
theorem isCoordSymplecticAt_coordMomentumUpdate {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V)
    (t : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    IsCoordSymplecticAt (coordMomentumUpdate V t) z := by
  have hF : HasFDerivAt (fun q ↦ -(t • coordGrad V q))
      (massLinearMap ((-t) • Matrix.of (coordHess V z.1))) z.1 :=
    (((hasFDerivAt_coordGrad_of_contDiff2 hV z.1).const_smul t).neg).congr_fderiv (by
      ext v i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_neg_distrib, neg_mul, mul_assoc])
  rw [show coordMomentumUpdate V t = fun w ↦ (w.1, w.2 + -(t • coordGrad V w.1)) by
    funext w; simp [coordMomentumUpdate_def, sub_eq_add_neg]]
  rw [isCoordSymplecticAt_momentumShear_iff hF]
  ext i j; simp [Matrix.transpose_apply, coordHess_comm hV z.1 j i]

end CoordSymplectic

section SplittingMethods
variable {d : ℕ}

/-- Single stage $(a, b)$ of a conventional separable splitting method. -/
@[ext]
structure SplittingStage where
  /-- Position drift coefficient $a$. -/
  a : ℝ
  /-- Momentum kick coefficient $b$. -/
  b : ℝ

/-- Embeds a `SplittingStage` `(a, b)` into `NumericalAnalysis.ForceGradientStage` with $c = 0$. -/
def SplittingStage.toFGStage (st : SplittingStage) : ForceGradientStage := ⟨st.a, st.b, 0⟩
theorem SplittingStage.toFGStage_def (st : SplittingStage) :
    st.toFGStage = ⟨st.a, st.b, 0⟩ := by rfl
@[simp, grind =] theorem SplittingStage.toFGStage_a (st : SplittingStage) :
    st.toFGStage.a = st.a := by rfl
@[simp, grind =] theorem SplittingStage.toFGStage_b (st : SplittingStage) :
    st.toFGStage.b = st.b := by rfl
@[simp, grind =] theorem SplittingStage.toFGStage_c (st : SplittingStage) :
    st.toFGStage.c = 0 := by rfl

/-- Multi-stage splitting method $\Phi_h = \mathrm{e}^{a_1 h \hat{\mathcal{T}}}
\mathrm{e}^{b_1 h \hat{\mathcal{V}}} \cdots \mathrm{e}^{a_s h \hat{\mathcal{T}}}
\mathrm{e}^{b_s h \hat{\mathcal{V}}}$. -/
noncomputable def splittingMethod (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (stages : List SplittingStage) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  stages.foldl
    (fun w st ↦ coordMomentumUpdate V (st.b * h) (coordPositionUpdate M (st.a * h) w)) z
theorem splittingMethod_def (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (stages : List SplittingStage) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    splittingMethod M V stages h z = stages.foldl
      (fun w st ↦ coordMomentumUpdate V (st.b * h) (coordPositionUpdate M (st.a * h) w)) z := by
  rfl
@[simp, grind =] theorem splittingMethod_nil (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    splittingMethod M V [] h z = z := by rfl
@[simp, grind =] theorem splittingMethod_cons (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (st : SplittingStage) (stages : List SplittingStage) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    splittingMethod M V (st :: stages) h z = splittingMethod M V stages h
      (coordMomentumUpdate V (st.b * h) (coordPositionUpdate M (st.a * h) z)) := by rfl

/-- Sequential composition of `splittingMethod` across stage-list concatenation. -/
theorem splittingMethod_append (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (s₁ s₂ : List SplittingStage) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    splittingMethod M V (s₁ ++ s₂) h z =
      splittingMethod M V s₂ h (splittingMethod M V s₁ h z) := by
  simp [splittingMethod_def, List.foldl_append]

@[simp, grind =] theorem splittingMethod_zero_step (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (stages : List SplittingStage) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    splittingMethod M V stages 0 z = z := by
  induction stages generalizing z with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Bridge from `splittingMethod` to `NumericalAnalysis.forceGradientIntegrator` with $c = 0$. -/
theorem splittingMethod_eq_forceGradientIntegrator (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (stages : List SplittingStage) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    splittingMethod M V stages h z = forceGradientIntegrator (massLinearMap M) (coordGrad V)
      (stages.map SplittingStage.toFGStage) h z := by
  induction stages generalizing z with
  | nil => simp
  | cons st rest ih =>
    simp only [splittingMethod_cons, List.map_cons, forceGradientIntegrator_cons,
      SplittingStage.toFGStage_a, SplittingStage.toFGStage_b, SplittingStage.toFGStage_c,
      forceGradientStep_c_zero, coordPositionUpdate_eq_positionUpdate,
      coordMomentumUpdate_eq_momentumUpdate]
    exact ih _

/-- Bridge from `splittingMethod` to `NumericalAnalysis.hessianFreeIntegrator` with $c = 0$. -/
theorem splittingMethod_eq_hessianFreeIntegrator (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (stages : List SplittingStage) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    splittingMethod M V stages h z = hessianFreeIntegrator (massLinearMap M) (coordGrad V)
      (stages.map SplittingStage.toFGStage) h z := by
  induction stages generalizing z with
  | nil => simp
  | cons st rest ih =>
    simp only [splittingMethod_cons, List.map_cons, hessianFreeIntegrator_cons,
      SplittingStage.toFGStage_a, SplittingStage.toFGStage_b, SplittingStage.toFGStage_c,
      hessianFreeStep_c_zero, coordPositionUpdate_eq_positionUpdate,
      coordMomentumUpdate_eq_momentumUpdate]
    exact ih _

/-- Velocity-version stage symmetry relation: $a_1 = 0$, $a_{\ell+1} = a_{s-\ell+1}$, and
$b_\ell = b_{s-\ell+1}$. -/
def IsVelocitySymmetricSplitting (stages : List SplittingStage) : Prop :=
  (∀ h0 : 0 < stages.length, stages[0].a = 0) ∧
    (∀ (i : ℕ) (hi : i + 1 < stages.length), stages[i + 1].a = stages[stages.length - 1 - i].a) ∧
    (∀ i : Fin stages.length, stages[i].b = stages[stages.length - 1 - i.1].b)
theorem isVelocitySymmetricSplitting_def (stages : List SplittingStage) :
    IsVelocitySymmetricSplitting stages =
      ((∀ h0 : 0 < stages.length, stages[0].a = 0) ∧
        (∀ (i : ℕ) (hi : i + 1 < stages.length),
          stages[i + 1].a = stages[stages.length - 1 - i].a) ∧
        (∀ i : Fin stages.length, stages[i].b = stages[stages.length - 1 - i.1].b)) := by rfl
@[simp, grind =] theorem isVelocitySymmetricSplitting_iff {stages : List SplittingStage} :
    IsVelocitySymmetricSplitting stages ↔
      (∀ h0 : 0 < stages.length, stages[0].a = 0) ∧
        (∀ (i : ℕ) (hi : i + 1 < stages.length),
          stages[i + 1].a = stages[stages.length - 1 - i].a) ∧
        (∀ i : Fin stages.length, stages[i].b = stages[stages.length - 1 - i.1].b) := by rfl

/-- Position-version stage symmetry relation: $b_s = 0$, $b_\ell = b_{s-\ell}$, and
$a_\ell = a_{s-\ell+1}$. -/
def IsPositionSymmetricSplitting (stages : List SplittingStage) : Prop :=
  (∀ h0 : 0 < stages.length, stages[stages.length - 1].b = 0) ∧
    (∀ i : Fin stages.length, stages[i].a = stages[stages.length - 1 - i.1].a) ∧
    (∀ (i : ℕ) (hi : i + 1 < stages.length), stages[i].b = stages[stages.length - 2 - i].b)
theorem isPositionSymmetricSplitting_def (stages : List SplittingStage) :
    IsPositionSymmetricSplitting stages =
      ((∀ h0 : 0 < stages.length, stages[stages.length - 1].b = 0) ∧
        (∀ i : Fin stages.length, stages[i].a = stages[stages.length - 1 - i.1].a) ∧
        (∀ (i : ℕ) (hi : i + 1 < stages.length),
          stages[i].b = stages[stages.length - 2 - i].b)) := by rfl
@[simp, grind =] theorem isPositionSymmetricSplitting_iff {stages : List SplittingStage} :
    IsPositionSymmetricSplitting stages ↔
      (∀ h0 : 0 < stages.length, stages[stages.length - 1].b = 0) ∧
        (∀ i : Fin stages.length, stages[i].a = stages[stages.length - 1 - i.1].a) ∧
        (∀ (i : ℕ) (hi : i + 1 < stages.length),
          stages[i].b = stages[stages.length - 2 - i].b) := by rfl

/-- Self-adjoint splitting stage list: either velocity-symmetric or position-symmetric. -/
def IsSelfAdjointSplitting (stages : List SplittingStage) : Prop :=
  IsVelocitySymmetricSplitting stages ∨ IsPositionSymmetricSplitting stages
theorem isSelfAdjointSplitting_def (stages : List SplittingStage) :
    IsSelfAdjointSplitting stages =
      (IsVelocitySymmetricSplitting stages ∨ IsPositionSymmetricSplitting stages) := by rfl
@[simp, grind =] theorem isSelfAdjointSplitting_iff {stages : List SplittingStage} :
    IsSelfAdjointSplitting stages ↔
      IsVelocitySymmetricSplitting stages ∨ IsPositionSymmetricSplitting stages := by rfl

/-- First-order consistency of a splitting method: $\sum_\ell a_\ell = \sum_\ell b_\ell = 1$. -/
def IsConsistentSplitting (stages : List SplittingStage) : Prop :=
  (stages.map (·.a)).sum = 1 ∧ (stages.map (·.b)).sum = 1
theorem isConsistentSplitting_def (stages : List SplittingStage) :
    IsConsistentSplitting stages =
      ((stages.map (·.a)).sum = 1 ∧ (stages.map (·.b)).sum = 1) := by rfl
@[simp, grind =] theorem isConsistentSplitting_iff {stages : List SplittingStage} :
    IsConsistentSplitting stages ↔
      (stages.map (·.a)).sum = 1 ∧ (stages.map (·.b)).sum = 1 := by rfl

/-- Bridge from `IsConsistentSplitting` to `NumericalAnalysis.IsConsistentStages`. -/
theorem isConsistentSplitting_iff_isConsistentStages (stages : List SplittingStage) :
    IsConsistentSplitting stages ↔ IsConsistentStages (stages.map SplittingStage.toFGStage) := by
  simp [isConsistentSplitting_iff, isConsistentStages_iff, List.map_map, Function.comp_def]

/-- Bridge from `IsVelocitySymmetricSplitting` to `NumericalAnalysis.IsVelocitySymmetric`. -/
theorem isVelocitySymmetricSplitting_iff_isVelocitySymmetric (stages : List SplittingStage) :
    IsVelocitySymmetricSplitting stages ↔
      IsVelocitySymmetric (stages.map SplittingStage.toFGStage) := by
  rw [isVelocitySymmetricSplitting_iff, isVelocitySymmetric_iff]
  refine and_congr (by simp) (and_congr (by simp) ?_)
  exact ⟨fun h ⟨i, hi⟩ ↦ by simp only [List.length_map] at hi; simpa using h ⟨i, hi⟩,
    fun h ⟨i, hi⟩ ↦ by simpa using (h ⟨i, by simp [hi]⟩).1⟩

/-- Bridge from `IsPositionSymmetricSplitting` to `NumericalAnalysis.IsPositionSymmetric`. -/
theorem isPositionSymmetricSplitting_iff_isPositionSymmetric (stages : List SplittingStage) :
    IsPositionSymmetricSplitting stages ↔
      IsPositionSymmetric (stages.map SplittingStage.toFGStage) := by
  rw [isPositionSymmetricSplitting_iff, isPositionSymmetric_iff]
  refine and_congr (by simp) (and_congr ?_ (by simp))
  exact ⟨fun h ⟨i, hi⟩ ↦ by simp only [List.length_map] at hi; simpa using h ⟨i, hi⟩,
    fun h ⟨i, hi⟩ ↦ by simpa using h ⟨i, by simp [hi]⟩⟩

/-- Bridge from `IsSelfAdjointSplitting` to `NumericalAnalysis.IsSelfAdjointStages`. -/
theorem isSelfAdjointSplitting_iff_isSelfAdjointStages (stages : List SplittingStage) :
    IsSelfAdjointSplitting stages ↔ IsSelfAdjointStages (stages.map SplittingStage.toFGStage) := by
  rw [isSelfAdjointSplitting_iff, isSelfAdjointStages_iff,
    isVelocitySymmetricSplitting_iff_isVelocitySymmetric,
    isPositionSymmetricSplitting_iff_isPositionSymmetric]

/-- Every self-adjoint splitting method is time-reversible: $\Phi_{-h}(\Phi_h(z)) = z$. -/
theorem IsSelfAdjointSplitting.splittingMethod_neg_cancel {stages : List SplittingStage}
    (hsym : IsSelfAdjointSplitting stages) (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    splittingMethod M V stages (-h) (splittingMethod M V stages h z) = z := by
  rw [splittingMethod_eq_forceGradientIntegrator, splittingMethod_eq_forceGradientIntegrator]
  exact ((isSelfAdjointSplitting_iff_isSelfAdjointStages stages).mp
    hsym).forceGradientIntegrator_neg_cancel (massLinearMap M) (coordGrad V) h z

/-- Every splitting method with symmetric mass matrix `M` and $C^2$ potential `V` is coordinate
Fréchet symplectic everywhere. -/
theorem isCoordSymplecticAt_splittingMethod {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (stages : List SplittingStage) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    IsCoordSymplecticAt (splittingMethod M V stages h) z := by
  induction stages generalizing z with
  | nil =>
    rw [show splittingMethod M V [] h = id by funext w; simp]
    exact isCoordSymplecticAt_id z
  | cons st rest ih =>
    rw [show splittingMethod M V (st :: rest) h = splittingMethod M V rest h ∘
      (coordMomentumUpdate V (st.b * h) ∘ coordPositionUpdate M (st.a * h)) by funext w; simp]
    exact (ih _).comp ((isCoordSymplecticAt_coordMomentumUpdate hV (st.b * h) _).comp
      (isCoordSymplecticAt_coordPositionUpdate hM (st.a * h) z))

/-- Every splitting method with $C^2$ potential `V` is volume-preserving. -/
theorem isVolumePreservingMap_splittingMethod (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (stages : List SplittingStage) (h : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (splittingMethod M V stages h)) := by
  rw [show splittingMethod M V stages h = hessianFreeIntegrator (massLinearMap M) (coordGrad V)
    (stages.map SplittingStage.toFGStage) h from
    funext (splittingMethod_eq_hessianFreeIntegrator M V stages h)]
  exact isVolumePreservingMap_hessianFreeIntegrator (massLinearMap M)
    ((contDiff_coordGrad (n := 1) hV).differentiable one_ne_zero)
    (stages.map SplittingStage.toFGStage) h

end SplittingMethods

/-! ### 4. Convergence Order of Consistent and Self-Adjoint Splitting Methods -/

section ConvergenceOrder
variable {d : ℕ}

private lemma isBigO_pow_succ_of_hasDerivAt_isBigO {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g g' : ℝ → E} {n : ℕ}
    (h0 : g 0 = 0) (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hO : g' =O[𝓝 0] (fun t : ℝ ↦ t ^ n)) : g =O[𝓝 0] (fun t : ℝ ↦ t ^ (n + 1)) := by
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hO
  let C : ℝ := max C₀ 0
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hC₀
  refine Asymptotics.isBigO_iff.mpr ⟨C, Metric.eventually_nhds_iff.mpr ⟨r, hr_pos, fun h hh ↦ ?_⟩⟩
  let R : ℝ := |h|
  have hR_lt : R < r := by simpa [R, Real.dist_0_eq_abs] using hh
  have hbound : ∀ x ∈ Metric.closedBall (0 : ℝ) R, ‖g' x‖ ≤ C * R ^ n := fun x hx ↦ by
    have hx_le : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_0_eq_abs] using hx
    have hx_lt : dist x 0 < r := by rw [Real.dist_0_eq_abs]; exact hx_le.trans_lt hR_lt
    calc ‖g' x‖ ≤ C₀ * ‖x ^ n‖ := hr hx_lt
      _ ≤ C * ‖x ^ n‖ := mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _)
      _ = C * |x| ^ n := by rw [Real.norm_eq_abs, abs_pow]
      _ ≤ C * R ^ n := by have : 0 ≤ C := le_max_right C₀ 0; gcongr
  have hmvt := (convex_closedBall (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (x := 0) (y := h) (fun x _ ↦ (hg x).hasDerivWithinAt) hbound
    (by simp [Metric.mem_closedBall, R]) (by simp [Metric.mem_closedBall, R])
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  calc ‖g h‖ ≤ C * |h| ^ n * |h| := hmvt
    _ = C * ‖h ^ (n + 1)‖ := by rw [Real.norm_eq_abs, abs_pow, pow_succ, ← mul_assoc]
private lemma isBigO_pow_le {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {m n : ℕ}
    (hmn : m ≤ n) (hg : g =O[𝓝 0] (fun h : ℝ ↦ h ^ n)) : g =O[𝓝 0] (fun h : ℝ ↦ h ^ m) := by
  refine hg.trans (Asymptotics.isBigO_iff.mpr ⟨1, Metric.eventually_nhds_iff.mpr
    ⟨1, one_pos, fun h hh ↦ ?_⟩⟩)
  have hle : |h| ≤ 1 := (by simpa [Real.dist_0_eq_abs] using hh : |h| < 1).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul,
    show n = m + (n - m) by omega, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg h) m) (pow_le_one₀ (abs_nonneg h) hle)
private lemma isBigO_mul_id_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {g : ℝ → E} {n : ℕ} (hg : g =O[𝓝 0] (fun h : ℝ ↦ h ^ n)) :
    (fun h : ℝ ↦ (a * h) • g h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (n + 1)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hg
  refine Asymptotics.isBigO_iff.mpr ⟨|a| * max C 0, hC.mono fun h hh ↦ ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_pow, pow_succ]
  have hle : ‖g h‖ ≤ max C 0 * |h| ^ n := by
    calc ‖g h‖ ≤ C * ‖h ^ n‖ := hh
      _ = C * |h| ^ n := by rw [Real.norm_eq_abs, abs_pow]
      _ ≤ max C 0 * |h| ^ n :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (abs_nonneg h) n)
  calc |a| * |h| * ‖g h‖ ≤ |a| * |h| * (max C 0 * |h| ^ n) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = |a| * max C 0 * (|h| ^ n * |h|) := by ring
private lemma isBigO_const_smul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (v : E) (n : ℕ) : (fun h : ℝ ↦ (a * h ^ n) • v) =O[𝓝 0] (fun h : ℝ ↦ h ^ n) :=
  Asymptotics.isBigO_iff.mpr ⟨|a| * ‖v‖, Filter.Eventually.of_forall fun h ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_eq_abs, abs_pow]
    exact le_of_eq (by ring)⟩
private lemma tendsto_of_sub_isBigO_pow_one {q : ℝ → Fin d → ℝ} {q₀ : Fin d → ℝ}
    (hq : (fun h : ℝ ↦ q h - q₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1)) : Filter.Tendsto q (𝓝 0) (𝓝 q₀) := by
  have hpow : Filter.Tendsto (fun h : ℝ ↦ h ^ 1) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_pow 1).continuousAt (x := (0 : ℝ))).tendsto
  simpa using (hq.trans_tendsto hpow).add_const q₀
private lemma isBigO_grad_sub_of_isBigO_pow_one {F : (Fin d → ℝ) → (Fin d → ℝ)}
    (hF : ContDiff ℝ 1 F) {q : ℝ → Fin d → ℝ} {q₀ : Fin d → ℝ}
    (hq : (fun h : ℝ ↦ q h - q₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1)) :
    (fun h : ℝ ↦ F (q h) - F q₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) :=
  (((hF.differentiable one_ne_zero) q₀).isBigO_sub.comp_tendsto
    (tendsto_of_sub_isBigO_pow_one hq)).trans hq
private lemma isBigO_grad_sub_fderiv_of_contDiff2 {F : (Fin d → ℝ) → (Fin d → ℝ)}
    (hF : ContDiff ℝ 2 F) {q : ℝ → Fin d → ℝ} {q₀ : Fin d → ℝ}
    (hq : (fun h : ℝ ↦ q h - q₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1)) :
    (fun h : ℝ ↦ F (q h) - F q₀ - fderiv ℝ F q₀ (q h - q₀)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  let K : ℝ := ‖fderiv ℝ (fderiv ℝ F) q₀‖ + 1
  have hK : 0 ≤ K := by positivity
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.eventually_nhds_iff.mp
    (((hF.fderiv_right (le_refl (1 + 1))).continuous_fderiv
      one_ne_zero).norm.continuousAt.eventually_lt tendsto_const_nhds (lt_add_one _))
  have hq_tendsto : Filter.Tendsto (fun h : ℝ ↦ ‖q h - q₀‖) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_of_sub_isBigO_pow_one hq).sub_const q₀).norm
  have hev : ∀ᶠ h : ℝ in 𝓝 0, ‖q h - q₀‖ ≤ r / 2 :=
    (hq_tendsto.eventually_lt tendsto_const_nhds (half_pos hr_pos)).mono fun _ hh ↦ hh.le
  have hrem : (fun h : ℝ ↦ F (q h) - F q₀ - fderiv ℝ F q₀ (q h - q₀))
      =O[𝓝 0] (fun h : ℝ ↦ ‖q h - q₀‖ ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨K, hev.mono fun h hh ↦ ?_⟩
    let δ := q h - q₀
    let G : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ F x - fderiv ℝ F q₀ x
    have hG_diff : ∀ x ∈ Metric.closedBall q₀ ‖δ‖, DifferentiableAt ℝ G x := fun x _ ↦
      ((hF.of_le one_le_two).differentiable one_ne_zero x).sub (fderiv ℝ F q₀).differentiableAt
    have hG_bound : ∀ x ∈ Metric.closedBall q₀ ‖δ‖, ‖fderiv ℝ G x‖ ≤ K * ‖δ‖ := fun x hx ↦ by
      have hx_sub : fderiv ℝ G x = fderiv ℝ F x - fderiv ℝ F q₀ :=
        (((hF.of_le one_le_two).differentiable one_ne_zero x).hasFDerivAt.sub
          (fderiv ℝ F q₀).hasFDerivAt).fderiv
      have hx_ball : x ∈ Metric.closedBall q₀ (r / 2) := Metric.closedBall_subset_closedBall hh hx
      have hlip := (convex_closedBall q₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le
        (x := q₀) (y := x)
        (fun y _ ↦ (hF.fderiv_right (le_refl (1 + 1))).differentiable one_ne_zero y)
        (fun y hy ↦ (hr_bound (by rw [Metric.mem_closedBall] at hy; linarith)).le)
        (by rw [Metric.mem_closedBall, dist_self]; positivity) hx_ball
      have hx_le : ‖x - q₀‖ ≤ ‖δ‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      rw [hx_sub]; exact hlip.trans (mul_le_mul_of_nonneg_left hx_le hK)
    have hmvt := (convex_closedBall q₀ ‖δ‖).norm_image_sub_le_of_norm_fderiv_le
      (x := q₀) (y := q h) hG_diff hG_bound (by simp [Metric.mem_closedBall])
      (by simp [Metric.mem_closedBall, dist_eq_norm, δ])
    have hG_eq : G (q h) - G q₀ = F (q h) - F q₀ - fderiv ℝ F q₀ (q h - q₀) := by
      simp only [G, map_sub]; abel
    rw [hG_eq] at hmvt
    simpa [Real.norm_eq_abs, sq_abs, sq, mul_assoc, δ] using hmvt
  have hpow : (fun h : ℝ ↦ ‖q h - q₀‖ ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    have hp := hq.norm_left.pow 2
    rwa [show (fun x : ℝ ↦ (x ^ 1) ^ 2) = fun x : ℝ ↦ x ^ 2 by funext x; ring] at hp
  exact hrem.trans hpow
private lemma isBigO_fgTerm_cube (M : Matrix (Fin d) (Fin d) ℝ)
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : ContDiff ℝ 1 F) (c : ℝ)
    {q : ℝ → Fin d → ℝ} {q₀ : Fin d → ℝ}
    (hq : (fun h : ℝ ↦ q h - q₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1)) :
    (fun h : ℝ ↦ (2 * c * h ^ 3) • fderiv ℝ F (q h) (M *ᵥ F (q h)))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  have hcont : Continuous (fun x : Fin d → ℝ ↦ fderiv ℝ F x (M *ᵥ F x)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply ((massLinearMap M).continuous.comp hF.continuous)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
    ((hcont.continuousAt.tendsto.comp (tendsto_of_sub_isBigO_pow_one hq)).isBigO_one ℝ)
  refine Asymptotics.isBigO_iff.mpr ⟨2 * |c| * max C 0, hC.mono fun h hh ↦ ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_ofNat, abs_pow,
    Real.norm_eq_abs, abs_pow]
  have hle : ‖fderiv ℝ F (q h) (M *ᵥ F (q h))‖ ≤ max C 0 :=
    (by simpa using hh : _ ≤ C).trans (le_max_left C 0)
  calc 2 * |c| * |h| ^ 3 * ‖fderiv ℝ F (q h) (M *ᵥ F (q h))‖
      ≤ 2 * |c| * |h| ^ 3 * max C 0 := by gcongr
    _ = 2 * |c| * max C 0 * |h| ^ 3 := by ring
private noncomputable def linApprox (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (z₀ : (Fin d → ℝ) × (Fin d → ℝ)) (A B h : ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (z₀.1 + (A * h) • (M *ᵥ z₀.2), z₀.2 - (B * h) • coordGrad V z₀.1)
private lemma linApprox_sub_base_isBigO (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (z₀ : (Fin d → ℝ) × (Fin d → ℝ)) (A B : ℝ) :
    (fun h : ℝ ↦ linApprox M V z₀ A B h - z₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
  convert (isBigO_const_smul_pow A (M *ᵥ z₀.2) 1).prod_left
    (isBigO_const_smul_pow (-B) (coordGrad V z₀.1) 1) using 1
  funext h; ext <;> simp [linApprox, pow_one, neg_mul, sub_eq_add_neg]
private lemma fgStep_sub_linApprox_isBigO_sq (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (z₀ : (Fin d → ℝ) × (Fin d → ℝ))
    {w : ℝ → (Fin d → ℝ) × (Fin d → ℝ)} {A B : ℝ} (st : ForceGradientStage)
    (hw : (fun h : ℝ ↦ w h - linApprox M V z₀ A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) :
    (fun h : ℝ ↦ forceGradientStep (massLinearMap M) (coordGrad V) st.b st.c h
      (positionUpdate (massLinearMap M) (st.a * h) (w h)) -
      linApprox M V z₀ (A + st.a) (B + st.b) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  have hgrad1 : ContDiff ℝ 1 (coordGrad V) := contDiff_coordGrad (n := 1) hV
  have hw_base : (fun h : ℝ ↦ w h - z₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
    convert (isBigO_pow_le (m := 1) (by decide) hw).add (linApprox_sub_base_isBigO M V z₀ A B)
      using 1
    funext h; abel
  let w₁ : ℝ → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun h ↦ positionUpdate (massLinearMap M) (st.a * h) (w h)
  have hw_snd : (fun h : ℝ ↦ M *ᵥ ((w h).2 - z₀.2)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) :=
    ((massLinearMap M).isBigO_comp _ _).trans
      (((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).isBigO_comp _ _).trans hw_base)
  have hw₁ : (fun h : ℝ ↦ w₁ h - linApprox M V z₀ (A + st.a) B h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    convert hw.add ((isBigO_mul_id_pow st.a hw_snd).prod_left (Asymptotics.isBigO_zero _ _)) using 1
    funext h; ext i
    · simp only [w₁, positionUpdate_fst, massLinearMap_apply, linApprox, Prod.fst_sub, Prod.fst_add,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_sub, smul_eq_mul]; ring
    · simp [w₁, linApprox]
  have hw₁_fst_base : (fun h : ℝ ↦ (w₁ h).1 - z₀.1) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
    have hw₁_base : (fun h : ℝ ↦ w₁ h - z₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
      convert (isBigO_pow_le (m := 1) (by decide) hw₁).add
        (linApprox_sub_base_isBigO M V z₀ (A + st.a) B) using 1
      funext h; abel
    exact ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).isBigO_comp _ _).trans hw₁_base
  have hgrad_diff := isBigO_mul_id_pow (-st.b)
    (isBigO_grad_sub_of_isBigO_pow_one hgrad1 hw₁_fst_base)
  have hfg_term := isBigO_pow_le (m := 2) (by decide)
    (isBigO_fgTerm_cube M hgrad1 st.c hw₁_fst_base)
  convert hw₁.add ((Asymptotics.isBigO_zero _ _).prod_left (hgrad_diff.add hfg_term)) using 1
  funext h; ext i
  · simp [w₁, linApprox]
  · simp only [forceGradientStep_snd, massLinearMap_apply, linApprox, Prod.snd_sub, Prod.snd_add,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma fold_fg_sub_linApprox_isBigO_sq (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (z₀ : (Fin d → ℝ) × (Fin d → ℝ))
    (stages : List ForceGradientStage) {w : ℝ → (Fin d → ℝ) × (Fin d → ℝ)} {A B : ℝ}
    (hw : (fun h : ℝ ↦ w h - linApprox M V z₀ A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) :
    (fun h : ℝ ↦ stages.foldl (fun u st ↦ forceGradientStep (massLinearMap M) (coordGrad V)
      st.b st.c h (positionUpdate (massLinearMap M) (st.a * h) u)) (w h) -
      linApprox M V z₀ (A + (stages.map (·.a)).sum) (B + (stages.map (·.b)).sum) h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  induction stages generalizing w A B with
  | nil => convert hw using 1; funext h; simp
  | cons st rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact ih (fgStep_sub_linApprox_isBigO_sq M hV z₀ st hw)
private lemma trajectory_sub_linApprox_isBigO_sq (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ z h - linApprox M V (z 0) 1 1 h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  have hz_O1 : (fun h : ℝ ↦ z h - z 0) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
    convert (hz 0).differentiableAt.isBigO_sub using 1; funext h; simp [pow_one]
  have hq_O1 := ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).isBigO_comp _ _).trans hz_O1
  have hp_O1 := ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).isBigO_comp _ _).trans hz_O1
  let r₁ : ℝ → (Fin d → ℝ) × (Fin d → ℝ) := fun h ↦ z h - linApprox M V (z 0) 1 1 h
  let r₁' : ℝ → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun t ↦ (M *ᵥ ((z t).2 - (z 0).2), -(coordGrad V (z t).1 - coordGrad V (z 0).1))
  have hr₁_deriv : ∀ t : ℝ, HasDerivAt r₁ (r₁' t) t := fun t ↦ by
    obtain ⟨hq, hp⟩ := (hasDerivAt_hamiltonianEquations_iff M V z t).mpr (hz t)
    have hlin1 : HasDerivAt (fun s : ℝ ↦ (z 0).1 + (1 * s) • (M *ᵥ (z 0).2)) (M *ᵥ (z 0).2) t :=
      ((hasDerivAt_const t (z 0).1).fun_add
        (((hasDerivAt_id t).const_mul 1).smul_const (M *ᵥ (z 0).2))).congr_deriv (by simp)
    have hlin2 : HasDerivAt (fun s : ℝ ↦ (z 0).2 - (1 * s) • coordGrad V (z 0).1)
        (-coordGrad V (z 0).1) t :=
      ((hasDerivAt_const t (z 0).2).fun_sub
        (((hasDerivAt_id t).const_mul 1).smul_const (coordGrad V (z 0).1))).congr_deriv (by simp)
    exact ((hq.fun_sub hlin1).prodMk (hp.fun_sub hlin2)).congr_deriv
      (by ext <;> simp [r₁', Matrix.mulVec_sub]; ring)
  exact isBigO_pow_succ_of_hasDerivAt_isBigO (by ext <;> simp [linApprox]) hr₁_deriv
    ((((massLinearMap M).isBigO_comp _ _).trans hp_O1).prod_left
      (isBigO_grad_sub_of_isBigO_pow_one (contDiff_coordGrad (n := 1) hV) hq_O1).neg_left)

/-- First-order local truncation error $\mathcal{O}(h^2)$ for any consistent
`NumericalAnalysis.forceGradientIntegrator` along a trajectory of Hamilton's equations with $C^2$
potential `V`. -/
theorem forceGradientIntegrator_sub_trajectory_isBigO_sq (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ forceGradientIntegrator (massLinearMap M) (coordGrad V) stages h (z 0) - z h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨ha, hb⟩ := isConsistentStages_iff.mp hcons
  have h0 : (fun h : ℝ ↦ z 0 - linApprox M V (z 0) 0 0 h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    rw [show (fun h : ℝ ↦ z 0 - linApprox M V (z 0) 0 0 h) = fun _ ↦ 0 by
      funext h; ext <;> simp [linApprox]]
    exact Asymptotics.isBigO_zero _ _
  have hint := fold_fg_sub_linApprox_isBigO_sq M hV (z 0) stages h0
  simp only [zero_add, ha, hb, ← forceGradientIntegrator_def] at hint
  convert hint.sub (trajectory_sub_linApprox_isBigO_sq M hV hz) using 1
  funext h; abel

/-- First-order local truncation error $\mathcal{O}(h^2)$ for any consistent splitting method along
a trajectory of Hamilton's equations with $C^2$ potential `V`. -/
theorem IsConsistentSplitting.splittingMethod_sub_trajectory_isBigO_sq
    {stages : List SplittingStage} (hcons : IsConsistentSplitting stages)
    (M : Matrix (Fin d) (Fin d) ℝ) {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V)
    {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ splittingMethod M V stages h (z 0) - z h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  simp_rw [splittingMethod_eq_forceGradientIntegrator]
  exact forceGradientIntegrator_sub_trajectory_isBigO_sq M hV
    ((isConsistentSplitting_iff_isConsistentStages stages).mp hcons) hz

private def bchFold (stages : List ForceGradientStage) : ℝ × ℝ × ℝ × ℝ :=
  stages.foldl (fun t st ↦ (t.1 + st.a, t.2.1 + st.b, t.2.2.1 + st.a * t.2.1,
    t.2.2.2 + st.b * (t.1 + st.a))) (0, 0, 0, 0)
private def stageCoeff (f : ForceGradientStage → ℝ) (stages : List ForceGradientStage) (i : ℕ) :
    ℝ := if h : i < stages.length then f stages[i] else 0
private lemma stageCoeff_append_left (f : ForceGradientStage → ℝ) (xs : List ForceGradientStage)
    (x : ForceGradientStage) {i : ℕ} (hi : i < xs.length) :
    stageCoeff f (xs ++ [x]) i = stageCoeff f xs i := by
  have hi' : i < (xs ++ [x]).length := by simp; omega
  simp only [stageCoeff, hi, hi', ↓reduceDIte, List.getElem_append_left hi]
private lemma sum_stageCoeff_range (f : ForceGradientStage → ℝ) (stages : List ForceGradientStage) :
    (∑ i ∈ Finset.range stages.length, stageCoeff f stages i) = (stages.map f).sum := by
  induction stages using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, ← ih, Finset.sum_congr rfl
      fun i hi ↦ stageCoeff_append_left f xs x (Finset.mem_range.mp hi)]
    simp [stageCoeff]
private lemma bchFold_sums_and_conservation (stages : List ForceGradientStage) :
    (bchFold stages).1 = (stages.map (·.a)).sum ∧
      (bchFold stages).2.1 = (stages.map (·.b)).sum ∧
      (bchFold stages).2.2.1 + (bchFold stages).2.2.2 =
        (bchFold stages).1 * (bchFold stages).2.1 ∧
      (bchFold stages).2.2.1 = ∑ k ∈ Finset.range stages.length,
        stageCoeff (·.a) stages k * ∑ j ∈ Finset.range k, stageCoeff (·.b) stages j ∧
      (bchFold stages).2.2.2 = ∑ k ∈ Finset.range stages.length,
        stageCoeff (·.b) stages k * ∑ j ∈ Finset.range (k + 1), stageCoeff (·.a) stages j := by
  induction stages using List.reverseRecOn with
  | nil => simp [bchFold]
  | append_singleton front st ih =>
    rcases ih with ⟨h1, h2, hsum, hα, hβ⟩
    have hsumF (f : ForceGradientStage → ℝ) :
        (∑ j ∈ Finset.range front.length, stageCoeff f (front ++ [st]) j) = (front.map f).sum := by
      rw [Finset.sum_congr rfl fun j hj ↦
        stageCoeff_append_left f front st (Finset.mem_range.mp hj), sum_stageCoeff_range]
    simp only [bchFold, List.foldl_append, List.foldl_cons, List.foldl_nil] at h1 h2 hsum hα hβ ⊢
    refine ⟨by simp [h1], by simp [h2], by linarith [hsum], ?_, ?_⟩
    · rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
      have hleft : (∑ k ∈ Finset.range front.length,
          stageCoeff (·.a) (front ++ [st]) k *
            ∑ j ∈ Finset.range k, stageCoeff (·.b) (front ++ [st]) j) =
          ∑ k ∈ Finset.range front.length,
            stageCoeff (·.a) front k * ∑ j ∈ Finset.range k, stageCoeff (·.b) front j :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          rw [stageCoeff_append_left (·.a) front st hk']
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦
            stageCoeff_append_left (·.b) front st ((Finset.mem_range.mp hj).trans hk')
      rw [hleft, ← hα, hsumF (·.b), ← h2]; simp [stageCoeff]
    · rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
      have hleft : (∑ k ∈ Finset.range front.length,
          stageCoeff (·.b) (front ++ [st]) k *
            ∑ j ∈ Finset.range (k + 1), stageCoeff (·.a) (front ++ [st]) j) =
          ∑ k ∈ Finset.range front.length,
            stageCoeff (·.b) front k * ∑ j ∈ Finset.range (k + 1), stageCoeff (·.a) front j :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          rw [stageCoeff_append_left (·.b) front st hk']
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦
            stageCoeff_append_left (·.a) front st
              (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hk')
      rw [hleft, ← hβ, Finset.sum_range_succ, hsumF (·.a), ← h1]; simp [stageCoeff]
private lemma symmetric_weighted_prefix_sum (m : ℕ) (u v : ℕ → ℝ)
    (hu : ∀ k < m, u (m - 1 - k) = u k) (hv : ∀ j < m + 1, v (m - j) = v j) :
    2 * (∑ k ∈ Finset.range m, u k * ∑ j ∈ Finset.range (k + 1), v j) =
      (∑ k ∈ Finset.range m, u k) * (∑ j ∈ Finset.range (m + 1), v j) := by
  let S := ∑ k ∈ Finset.range m, u k * ∑ j ∈ Finset.range (k + 1), v j
  let V_tot := ∑ j ∈ Finset.range (m + 1), v j
  have hrefl : S = ∑ k ∈ Finset.range m, u k * (V_tot - ∑ j ∈ Finset.range (k + 1), v j) := by
    dsimp [S]; rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [hu k hk', show m - 1 - k + 1 = m - k by omega]
    congr 1
    have hsplit : V_tot = (∑ j ∈ Finset.range (k + 1), v j) +
        ∑ j ∈ Finset.range (m - k), v (k + 1 + j) := by
      dsimp [V_tot]; rw [show m + 1 = (k + 1) + (m - k) by omega]
      exact Finset.sum_range_add v (k + 1) (m - k)
    have htail : (∑ j ∈ Finset.range (m - k), v (k + 1 + j)) = ∑ j ∈ Finset.range (m - k), v j := by
      rw [← Finset.sum_range_reflect (fun j ↦ v (k + 1 + j)) (m - k)]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [show k + 1 + (m - k - 1 - j) = m - j by omega, hv j (by omega)]
    linarith
  have hadd : 2 * S = ∑ k ∈ Finset.range m, u k * V_tot := by
    have h2 : S + S = ∑ k ∈ Finset.range m, (u k * ∑ j ∈ Finset.range (k + 1), v j +
        u k * (V_tot - ∑ j ∈ Finset.range (k + 1), v j)) := by
      rw [Finset.sum_add_distrib, ← hrefl]
    have hsimp : (∑ k ∈ Finset.range m, (u k * ∑ j ∈ Finset.range (k + 1), v j +
        u k * (V_tot - ∑ j ∈ Finset.range (k + 1), v j))) =
        ∑ k ∈ Finset.range m, u k * V_tot := Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hadd, ← Finset.sum_mul]
private lemma bchFold_of_consistent_selfAdjoint {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) (hsym : IsSelfAdjointStages stages) :
    bchFold stages = (1, 1, 1 / 2, 1 / 2) := by
  obtain ⟨ha_sum, hb_sum⟩ := isConsistentStages_iff.mp hcons
  obtain ⟨h1, h2, hcons_ab, hα_eq, hβ_eq⟩ := bchFold_sums_and_conservation stages
  rw [ha_sum] at h1; rw [hb_sum] at h2
  have hlen_pos : 0 < stages.length := by
    by_contra h0
    have hemp := List.eq_nil_of_length_eq_zero (by omega : stages.length = 0)
    subst hemp; simp at ha_sum
  let m : ℕ := stages.length - 1
  have hm : stages.length = m + 1 := by omega
  have htotA : (∑ r ∈ Finset.range (m + 1), stageCoeff (·.a) stages r) = 1 := by
    rw [← hm, sum_stageCoeff_range, ha_sum]
  have htotB : (∑ r ∈ Finset.range (m + 1), stageCoeff (·.b) stages r) = 1 := by
    rw [← hm, sum_stageCoeff_range, hb_sum]
  rcases hsym with hvel | hpos
  · have ha0 : stageCoeff (·.a) stages 0 = 0 := by simp [stageCoeff, hlen_pos, hvel.1 hlen_pos]
    have hα_shift : (bchFold stages).2.2.1 = ∑ k ∈ Finset.range m,
        stageCoeff (·.a) stages (k + 1) *
          ∑ j ∈ Finset.range (k + 1), stageCoeff (·.b) stages j := by
      rw [hα_eq, hm, Finset.sum_range_succ', ha0]; simp
    have hu_sum : (∑ k ∈ Finset.range m, stageCoeff (·.a) stages (k + 1)) = 1 := by
      rw [Finset.sum_range_succ', ha0, add_zero] at htotA; exact htotA
    have h2α := symmetric_weighted_prefix_sum m (fun k ↦ stageCoeff (·.a) stages (k + 1))
      (stageCoeff (·.b) stages)
      (fun k hk ↦ by
        simp only [stageCoeff, show k + 1 < stages.length by omega,
          show m - k < stages.length by omega, ↓reduceDIte, show m - 1 - k + 1 = m - k by omega]
        simpa [show stages.length - 1 - k = m - k by omega] using (hvel.2.1 k (by omega)).symm)
      (fun j hj ↦ by
        simp only [stageCoeff, show j < stages.length by omega,
          show m - j < stages.length by omega, ↓reduceDIte]
        simpa [show stages.length - 1 - j = m - j by omega] using
          (hvel.2.2 ⟨j, by omega⟩).1.symm)
    rw [← hα_shift, hu_sum, htotB, mul_one] at h2α; rw [h1, h2] at hcons_ab
    refine Prod.ext h1 (Prod.ext h2 (Prod.ext ?_ ?_)) <;> linarith
  · have hbm : stageCoeff (·.b) stages m = 0 := by
      simp [stageCoeff, show m < stages.length by omega, m, (hpos.1 hlen_pos).1]
    have hβ_trunc : (bchFold stages).2.2.2 = ∑ k ∈ Finset.range m,
        stageCoeff (·.b) stages k * ∑ j ∈ Finset.range (k + 1), stageCoeff (·.a) stages j := by
      rw [hβ_eq, hm, Finset.sum_range_succ, hbm, zero_mul, add_zero]
    have hu_sum : (∑ k ∈ Finset.range m, stageCoeff (·.b) stages k) = 1 := by
      rw [Finset.sum_range_succ, hbm, add_zero] at htotB; exact htotB
    have h2β := symmetric_weighted_prefix_sum m (stageCoeff (·.b) stages) (stageCoeff (·.a) stages)
      (fun k hk ↦ by
        simp only [stageCoeff, show k < stages.length by omega,
          show m - 1 - k < stages.length by omega, ↓reduceDIte]
        simpa [show stages.length - 2 - k = m - 1 - k by omega] using
          (hpos.2.2 k (by omega)).1.symm)
      (fun j hj ↦ by
        simp only [stageCoeff, show j < stages.length by omega,
          show m - j < stages.length by omega, ↓reduceDIte]
        simpa [show stages.length - 1 - j = m - j by omega] using (hpos.2.1 ⟨j, by omega⟩).symm)
    rw [← hβ_trunc, hu_sum, htotA, mul_one] at h2β; rw [h1, h2] at hcons_ab
    refine Prod.ext h1 (Prod.ext h2 (Prod.ext ?_ ?_)) <;> linarith
private noncomputable def quadApprox (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (z₀ : (Fin d → ℝ) × (Fin d → ℝ)) (t : ℝ × ℝ × ℝ × ℝ) (h : ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (z₀.1 + (t.1 * h) • (M *ᵥ z₀.2) - (t.2.2.1 * h ^ 2) • (M *ᵥ coordGrad V z₀.1),
    z₀.2 - (t.2.1 * h) • coordGrad V z₀.1 -
      (t.2.2.2 * h ^ 2) • fderiv ℝ (coordGrad V) z₀.1 (M *ᵥ z₀.2))
private lemma quadApprox_sub_linApprox_isBigO_sq (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (z₀ : (Fin d → ℝ) × (Fin d → ℝ)) (t : ℝ × ℝ × ℝ × ℝ) :
    (fun h : ℝ ↦ quadApprox M V z₀ t h - linApprox M V z₀ t.1 t.2.1 h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  convert (isBigO_const_smul_pow (-t.2.2.1) (M *ᵥ coordGrad V z₀.1) 2).prod_left
    (isBigO_const_smul_pow (-t.2.2.2) (fderiv ℝ (coordGrad V) z₀.1 (M *ᵥ z₀.2)) 2) using 1
  funext h; ext i
  · simp only [quadApprox, linApprox, Prod.fst_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  · simp only [quadApprox, linApprox, Prod.snd_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma fgStep_sub_quadApprox_isBigO_cube (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V) (z₀ : (Fin d → ℝ) × (Fin d → ℝ))
    {w : ℝ → (Fin d → ℝ) × (Fin d → ℝ)} {t : ℝ × ℝ × ℝ × ℝ} (st : ForceGradientStage)
    (hw : (fun h : ℝ ↦ w h - quadApprox M V z₀ t h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3)) :
    (fun h : ℝ ↦ forceGradientStep (massLinearMap M) (coordGrad V) st.b st.c h
      (positionUpdate (massLinearMap M) (st.a * h) (w h)) -
      quadApprox M V z₀
        (t.1 + st.a, t.2.1 + st.b, t.2.2.1 + st.a * t.2.1, t.2.2.2 + st.b * (t.1 + st.a)) h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  have hgrad2 : ContDiff ℝ 2 (coordGrad V) := contDiff_coordGrad (n := 2) hV
  have hw_lin : (fun h : ℝ ↦ w h - linApprox M V z₀ t.1 t.2.1 h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    convert (isBigO_pow_le (m := 2) (by decide) hw).add
      (quadApprox_sub_linApprox_isBigO_sq M V z₀ t) using 1
    funext h; abel
  let t₁ : ℝ × ℝ × ℝ × ℝ := (t.1 + st.a, t.2.1, t.2.2.1 + st.a * t.2.1, t.2.2.2)
  let w₁ : ℝ → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun h ↦ positionUpdate (massLinearMap M) (st.a * h) (w h)
  have hw_snd_lin : (fun h : ℝ ↦ M *ᵥ ((w h).2 - (z₀.2 - (t.2.1 * h) • coordGrad V z₀.1)))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    ((massLinearMap M).isBigO_comp _ _).trans
      (((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).isBigO_comp _ _).trans hw_lin)
  have hw₁ : (fun h : ℝ ↦ w₁ h - quadApprox M V z₀ t₁ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
    convert hw.add ((isBigO_mul_id_pow st.a hw_snd_lin).prod_left (Asymptotics.isBigO_zero _ _))
      using 1
    funext h; ext i
    · simp only [w₁, t₁, positionUpdate_fst, massLinearMap_apply, quadApprox, Prod.fst_sub,
        Prod.fst_add, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_sub,
        Matrix.mulVec_smul, smul_eq_mul]; ring
    · simp [w₁, t₁, quadApprox]
  have hw₁_lin : (fun h : ℝ ↦ w₁ h - linApprox M V z₀ t₁.1 t₁.2.1 h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    convert (isBigO_pow_le (m := 2) (by decide) hw₁).add
      (quadApprox_sub_linApprox_isBigO_sq M V z₀ t₁) using 1
    funext h; abel
  have hw₁_fst_lin : (fun h : ℝ ↦ (w₁ h).1 - (z₀.1 + (t₁.1 * h) • (M *ᵥ z₀.2)))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).isBigO_comp _ _).trans hw₁_lin
  have hw₁_fst_base : (fun h : ℝ ↦ (w₁ h).1 - z₀.1) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
    have hw₁_base : (fun h : ℝ ↦ w₁ h - z₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
      convert (isBigO_pow_le (m := 1) (by decide) hw₁_lin).add
        (linApprox_sub_base_isBigO M V z₀ t₁.1 t₁.2.1) using 1
      funext h; abel
    exact ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).isBigO_comp _ _).trans hw₁_base
  let H₀ := fderiv ℝ (coordGrad V) z₀.1
  have hrem_grad := isBigO_mul_id_pow (-st.b)
    (isBigO_grad_sub_fderiv_of_contDiff2 hgrad2 hw₁_fst_base)
  have hrem_H := isBigO_mul_id_pow (-st.b) ((H₀.isBigO_comp _ _).trans hw₁_fst_lin)
  have hrem_fg := isBigO_fgTerm_cube M (hgrad2.of_le one_le_two) st.c hw₁_fst_base
  convert hw₁.add ((Asymptotics.isBigO_zero _ _).prod_left ((hrem_grad.add hrem_H).add hrem_fg))
    using 1
  funext h; ext i
  · simp [w₁, t₁, quadApprox]
  · have hH : H₀ ((w₁ h).1 - (z₀.1 + (t₁.1 * h) • (M *ᵥ z₀.2))) =
        H₀ ((w₁ h).1 - z₀.1) - (t₁.1 * h) • H₀ (M *ᵥ z₀.2) := by
      rw [sub_add_eq_sub_sub, map_sub, map_smul]
    simp only [forceGradientStep_snd, massLinearMap_apply, quadApprox, t₁, H₀, Prod.snd_sub,
      Prod.snd_add, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hHi := congrFun hH i
    simp only [H₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hHi
    rw [hHi]; ring
private lemma fold_fg_sub_quadApprox_isBigO_cube (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V) (z₀ : (Fin d → ℝ) × (Fin d → ℝ))
    (stages : List ForceGradientStage) :
    (fun h : ℝ ↦ forceGradientIntegrator (massLinearMap M) (coordGrad V) stages h z₀ -
      quadApprox M V z₀ (bchFold stages) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  have hgen : ∀ (s : List ForceGradientStage) (w : ℝ → (Fin d → ℝ) × (Fin d → ℝ))
      (t : ℝ × ℝ × ℝ × ℝ),
      (fun h : ℝ ↦ w h - quadApprox M V z₀ t h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) →
      (fun h : ℝ ↦ s.foldl (fun u st ↦ forceGradientStep (massLinearMap M) (coordGrad V)
        st.b st.c h (positionUpdate (massLinearMap M) (st.a * h) u)) (w h) -
        quadApprox M V z₀ (s.foldl (fun acc st ↦ (acc.1 + st.a, acc.2.1 + st.b,
          acc.2.2.1 + st.a * acc.2.1, acc.2.2.2 + st.b * (acc.1 + st.a))) t) h)
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := fun s ↦ by
    induction s with
    | nil => intro _ _ hw; exact hw
    | cons st _ ih => intro _ _ hw; exact ih _ _ (fgStep_sub_quadApprox_isBigO_cube M hV z₀ st hw)
  refine hgen stages (fun _ ↦ z₀) (0, 0, 0, 0) ?_
  rw [show (fun h : ℝ ↦ z₀ - quadApprox M V z₀ (0, 0, 0, 0) h) = fun _ ↦ 0 by
    funext h; ext <;> simp [quadApprox]]
  exact Asymptotics.isBigO_zero _ _
private lemma trajectory_sub_quadApprox_isBigO_cube (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V) {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ z h - quadApprox M V (z 0) (1, 1, 1 / 2, 1 / 2) h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  have hgrad2 : ContDiff ℝ 2 (coordGrad V) := contDiff_coordGrad (n := 2) hV
  have hr₁ := trajectory_sub_linApprox_isBigO_sq M (hV.of_le (by decide)) hz
  have hr₁_fst := ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).isBigO_comp _ _).trans hr₁
  have hr₁_snd := ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).isBigO_comp _ _).trans hr₁
  have hq_O1 : (fun h : ℝ ↦ (z h).1 - (z 0).1) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
    have hz_O1 : (fun h : ℝ ↦ z h - z 0) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
      convert (hz 0).differentiableAt.isBigO_sub using 1; funext h; simp [pow_one]
    exact ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).isBigO_comp _ _).trans hz_O1
  let H₀ := fderiv ℝ (coordGrad V) (z 0).1
  let r₂ : ℝ → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun h ↦ z h - quadApprox M V (z 0) (1, 1, 1 / 2, 1 / 2) h
  let r₂' : ℝ → (Fin d → ℝ) × (Fin d → ℝ) := fun t ↦
    (M *ᵥ ((z t).2 - ((z 0).2 - (1 * t) • coordGrad V (z 0).1)),
      -(coordGrad V (z t).1 - coordGrad V (z 0).1 - H₀ ((z t).1 - (z 0).1)) -
        H₀ ((z t).1 - ((z 0).1 + (1 * t) • (M *ᵥ (z 0).2))))
  have hr₂_deriv : ∀ t : ℝ, HasDerivAt r₂ (r₂' t) t := fun t ↦ by
    obtain ⟨hq, hp⟩ := (hasDerivAt_hamiltonianEquations_iff M V z t).mpr (hz t)
    have hs : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t :=
      ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hq_quad : HasDerivAt
        (fun s : ℝ ↦ (z 0).1 + (1 * s) • (M *ᵥ (z 0).2) -
          ((1 / 2 : ℝ) * s ^ 2) • (M *ᵥ coordGrad V (z 0).1))
        (M *ᵥ (z 0).2 - t • (M *ᵥ coordGrad V (z 0).1)) t :=
      (((hasDerivAt_const t (z 0).1).fun_add
        (((hasDerivAt_id t).const_mul 1).smul_const (M *ᵥ (z 0).2))).congr_deriv
          (by simp)).fun_sub (hs.smul_const (M *ᵥ coordGrad V (z 0).1))
    have hp_quad : HasDerivAt
        (fun s : ℝ ↦ (z 0).2 - (1 * s) • coordGrad V (z 0).1 -
          ((1 / 2 : ℝ) * s ^ 2) • H₀ (M *ᵥ (z 0).2))
        (-coordGrad V (z 0).1 - t • H₀ (M *ᵥ (z 0).2)) t :=
      (((hasDerivAt_const t (z 0).2).fun_sub
        (((hasDerivAt_id t).const_mul 1).smul_const (coordGrad V (z 0).1))).congr_deriv
          (by simp)).fun_sub (hs.smul_const (H₀ (M *ᵥ (z 0).2)))
    refine ((hq.fun_sub hq_quad).prodMk (hp.fun_sub hp_quad)).congr_deriv ?_
    ext i
    · simp only [r₂', one_mul, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply]
    · have hH : H₀ ((z t).1 - ((z 0).1 + (1 * t) • (M *ᵥ (z 0).2))) =
          H₀ ((z t).1 - (z 0).1) - t • H₀ (M *ᵥ (z 0).2) := by
        rw [one_mul, sub_add_eq_sub_sub, map_sub, map_smul]
      have hHi := congrFun hH i
      simp only [r₂', Pi.sub_apply, Pi.neg_apply, Pi.smul_apply] at hHi ⊢
      rw [hHi]; ring
  exact isBigO_pow_succ_of_hasDerivAt_isBigO (by ext <;> simp [quadApprox]) hr₂_deriv
    ((((massLinearMap M).isBigO_comp _ _).trans hr₁_snd).prod_left
      (((isBigO_grad_sub_fderiv_of_contDiff2 hgrad2 hq_O1).neg_left).sub
        ((H₀.isBigO_comp _ _).trans hr₁_fst)))

/-- Second-order local accuracy $\mathcal{O}(h^3)$ (convergence order $n \ge 2$) for any consistent
self-adjoint `NumericalAnalysis.forceGradientIntegrator` along a trajectory of Hamilton's equations
with $C^3$ potential `V`. -/
theorem forceGradientIntegrator_sub_trajectory_isBigO_cube (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V) {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) (hsym : IsSelfAdjointStages stages)
    {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ forceGradientIntegrator (massLinearMap M) (coordGrad V) stages h (z 0) - z h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  have hint := fold_fg_sub_quadApprox_isBigO_cube M hV (z 0) stages
  rw [bchFold_of_consistent_selfAdjoint hcons hsym] at hint
  convert hint.sub (trajectory_sub_quadApprox_isBigO_cube M hV hz) using 1
  funext h; abel

/-- Second-order local accuracy $\mathcal{O}(h^3)$ (convergence order $n \ge 2$) for any consistent
self-adjoint splitting method along a trajectory of Hamilton's equations with $C^3$ potential
`V`. -/
theorem IsSelfAdjointSplitting.splittingMethod_sub_trajectory_isBigO_cube
    {stages : List SplittingStage} (hsym : IsSelfAdjointSplitting stages)
    (hcons : IsConsistentSplitting stages) (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V) {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ splittingMethod M V stages h (z 0) - z h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  simp_rw [splittingMethod_eq_forceGradientIntegrator]
  exact forceGradientIntegrator_sub_trajectory_isBigO_cube M hV
    ((isConsistentSplitting_iff_isConsistentStages stages).mp hcons)
    ((isSelfAdjointSplitting_iff_isSelfAdjointStages stages).mp hsym) hz

end ConvergenceOrder

end Papers.arxiv_2506_08813
