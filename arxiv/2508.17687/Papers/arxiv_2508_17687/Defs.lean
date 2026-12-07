module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Magueresse, Santiago Badia, "A
   convergence framework for energy minimisation of linear self-adjoint elliptic PDEs in
   nonlinear approximation spaces", arXiv:2508.17687 (v2), https://arxiv.org/abs/2508.17687v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Definitions for Energy Minimisation in Nonlinear Approximation Spaces

Core definitions and foundational algebraic/variational identities for `arXiv:2508.17687v2`
(*A convergence framework for energy minimisation of linear self-adjoint elliptic PDEs in
nonlinear approximation spaces*, Alexandre Magueresse and Santiago Badia), formalized under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Continuous variational problem (`2.setting.tex`, §2.1)**:
  `isCoercive_of_coercive`, `exactSolution`, `energyNorm`, `dirichletEnergy_sub_exactSolution_eq`,
  `isMin_dirichletEnergy_exactSolution`.
- **Separated linear/nonlinear parameterisation (`2.setting.tex`, §2.2–§2.3)**:
  `realisation`, `approxSpace`, `fiberSubmodule`, `discreteEnergy`, `stiffnessMatrix`,
  `stiffnessCLM`, `loadVec`, `gramMatrix`, `gramMinEig`, `stiffnessMaxEig`, `stiffnessMinEig`,
  `bestLinearParams`, `reducedRealisation`, `reducedEnergy`.
- **Two-step alternating algorithm and mirror descent (`3.algorithm.tex`, §3)**:
  `linearResidual`, `steepestDescentStep`, `steepestDescentUpdate`, `fullLinearUpdate`,
  `mirrorProxSet`, `mirrorDescentStep`, `alternatingTrajectory`, `exactNonlinearTrajectory`.
- **Convergence and regularity quantities (`4.convergence.tex`, §4)**:
  `basisNorm`, `basisSupNorm`, `basisPartial`, `basisMatrixNorm`, `basisJacSupNorm`,
  `maxConditionBound`, `holderLipScale`, `gradientMap`, `IsQuasiStationaryPoint`,
  `discreteEnergyInf`, `bestNonlinearSet`, `bregmanDistBest`, `bregmanProjBest`, `bregmanBasin`,
  `IsDirectionallyConvexOn`.

## Source correspondence

- `2.setting.tex`: `\label{eq:energy-gap}`, `\label{eq:reduced-realisation}`.
- `3.algorithm.tex`: `\label{alg:optimiser}`, `\label{assumption:compact-convex}`.
- `4.convergence.tex`:
  `\label{assumption:linear-boundedness-regularity}`,
  `\label{assumption:nonlinear-boundedness-regularity}`.

## Formalization notes

In `4.convergence.tex` line 368, the condition-number upper bound `maxConditionBound` squares
`basisSupNorm ϕ X` (`(‖a‖ / α) * (basisSupNorm ϕ X ^ 2 / ω_min)`), matching the derivation in
`7.proofs.tex` lines 200–218 and Lemma 7. See
`Papers/arxiv_2508_17687/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17687

open Filter Matrix Optimization Set VariationalAnalysis
open scoped InnerProductSpace Topology

/-! ### Continuous variational problem (§2.1) -/
section ContinuousProblem

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Constructs `IsCoercive a` from an explicit coercivity constant `α > 0` satisfying
`∀ u : U, α * ‖u‖ ^ 2 ≤ a u u`. -/
theorem isCoercive_of_coercive {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) : IsCoercive a :=
  ⟨α, hα, fun u ↦ by simpa only [sq, mul_assoc] using ha_coer u⟩

/-- The energy norm `‖u‖_a = √(a(u, u))` induced by a bilinear form `a`. -/
def energyNorm (a : U →L[ℝ] U →L[ℝ] ℝ) (u : U) : ℝ :=
  Real.sqrt (a u u)
theorem energyNorm_def (a : U →L[ℝ] U →L[ℝ] ℝ) (u : U) :
    energyNorm a u = Real.sqrt (a u u) := by rfl
@[simp, grind =]
theorem energyNorm_zero (a : U →L[ℝ] U →L[ℝ] ℝ) : energyNorm a 0 = 0 := by
  simp [energyNorm_def]
@[simp, grind =]
theorem energyNorm_neg (a : U →L[ℝ] U →L[ℝ] ℝ) (u : U) :
    energyNorm a (-u) = energyNorm a u := by
  simp [energyNorm_def]

/-- Nonnegativity of `energyNorm a u`. -/
theorem energyNorm_nonneg (a : U →L[ℝ] U →L[ℝ] ℝ) (u : U) : 0 ≤ energyNorm a u :=
  Real.sqrt_nonneg _

/-- Squared energy norm identity `‖u‖_a ^ 2 = a(u, u)` when `0 ≤ a(u, u)`. -/
theorem energyNorm_sq {a : U →L[ℝ] U →L[ℝ] ℝ} {u : U} (hu : 0 ≤ a u u) :
    energyNorm a u ^ 2 = a u u :=
  Real.sq_sqrt hu

/-- Coercivity lower bound `√α * ‖u‖ ≤ ‖u‖_a`. -/
theorem sqrt_mul_norm_le_energyNorm {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (hα : 0 ≤ α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (u : U) :
    Real.sqrt α * ‖u‖ ≤ energyNorm a u := by
  rw [energyNorm_def, ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hα]
  exact Real.sqrt_le_sqrt (ha_coer u)

/-- Continuity upper bound `‖u‖_a ≤ √‖a‖ * ‖u‖`. -/
theorem energyNorm_le_sqrt_opNorm_mul_norm (a : U →L[ℝ] U →L[ℝ] ℝ) (u : U) :
    energyNorm a u ≤ Real.sqrt ‖a‖ * ‖u‖ := by
  rw [energyNorm_def, ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (norm_nonneg a)]
  refine Real.sqrt_le_sqrt ?_
  calc
    a u u ≤ |a u u| := le_abs_self _
    _ ≤ ‖a‖ * ‖u‖ * ‖u‖ := a.le_opNorm₂ u u
    _ = ‖a‖ * ‖u‖ ^ 2 := by ring
section CompleteHilbert

variable [CompleteSpace U]

/-- The unique weak Lax–Milgram solution `u★ ∈ U` satisfying `a(u★, v) = ℓ(v)` for all `v ∈ U`. -/
def exactSolution {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U) : U :=
  (isCoercive_of_coercive hα ha_coer).solutionOfFunctional ℓ
theorem exactSolution_def {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U) :
    exactSolution hα ha_coer ℓ = (isCoercive_of_coercive hα ha_coer).solutionOfFunctional ℓ := by
  rfl

@[simp, grind =]
theorem apply_exactSolution {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U) (v : U) :
    a (exactSolution hα ha_coer ℓ) v = ℓ v :=
  (isCoercive_of_coercive hα ha_coer).apply_solutionOfFunctional_eq ℓ v

/-- Uniqueness of the weak variational solution `u★`. -/
theorem eq_exactSolution {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) {ℓ : StrongDual ℝ U} {u : U}
    (hu : ∀ v : U, a u v = ℓ v) : u = exactSolution hα ha_coer ℓ :=
  (isCoercive_of_coercive hα ha_coer).eq_solutionOfFunctional hu

/-- Lax–Milgram a priori stability bound `‖u★‖_U ≤ ‖ℓ‖_U / α`. -/
theorem norm_exactSolution_le {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U) :
    ‖exactSolution hα ha_coer ℓ‖ ≤ ‖ℓ‖ / α :=
  (isCoercive_of_coercive hα ha_coer).norm_solutionOfFunctional_le hα ha_coer ℓ

/-- Energy-gap identity `J(u) - J(u★) = (1 / 2) * ‖u - u★‖_a ^ 2` for symmetric coercive forms. -/
theorem dirichletEnergy_sub_exactSolution_eq {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ}
    (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U) (u : U) :
    a.dirichletEnergy ℓ u - a.dirichletEnergy ℓ (exactSolution hα ha_coer ℓ) =
      (1 / 2 : ℝ) * energyNorm a (u - exactSolution hα ha_coer ℓ) ^ 2 := by
  set uStar := exactSolution hα ha_coer ℓ
  have hnonneg : 0 ≤ a (u - uStar) (u - uStar) :=
    (isCoercive_of_coercive hα ha_coer).apply_self_nonneg (u - uStar)
  rw [energyNorm_sq hnonneg, ContinuousLinearMap.dirichletEnergy_def,
    ContinuousLinearMap.dirichletEnergy_def]
  have h1 : ℓ u = a uStar u := (apply_exactSolution hα ha_coer ℓ u).symm
  have h2 : ℓ uStar = a uStar uStar := (apply_exactSolution hα ha_coer ℓ uStar).symm
  have h3 : a (u - uStar) (u - uStar) = a u u - 2 * a uStar u + a uStar uStar := by
    simp only [map_sub, sub_apply]
    linarith [ha_symm u uStar]
  linarith

/-- Global minimality of `u★` for the Dirichlet energy functional `J(u) = (1 / 2) a(u, u) - ℓ(u)`.
-/
theorem isMin_dirichletEnergy_exactSolution {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ}
    (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U) (u : U) :
    a.dirichletEnergy ℓ (exactSolution hα ha_coer ℓ) ≤ a.dirichletEnergy ℓ u := by
  have hgap := dirichletEnergy_sub_exactSolution_eq ha_symm hα ha_coer ℓ u
  have hsq : 0 ≤ (1 / 2 : ℝ) * energyNorm a (u - exactSolution hα ha_coer ℓ) ^ 2 := by positivity
  linarith
end CompleteHilbert
end ContinuousProblem

/-! ### Separation of linear and nonlinear parameters (§2.2–§2.3) -/
section ParameterSeparation

variable {U XAmb : Type*} {nL : ℕ}
section ModuleLevel

variable [AddCommGroup U] [Module ℝ U]

/-- The separated linear-nonlinear realisation map `R(w, ξ) = ∑ k, w_k • ϕ_k(ξ)`. -/
def realisation (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) : U :=
  ∑ k : Fin nL, w k • ϕ ξ k
theorem realisation_def (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    realisation ϕ w ξ = ∑ k : Fin nL, w k • ϕ ξ k := by rfl

@[simp, grind =]
theorem realisation_zero_left (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    realisation ϕ 0 ξ = 0 := by
  simp [realisation_def]

theorem realisation_add_left (ϕ : XAmb → Fin nL → U) (v w : EuclideanSpace ℝ (Fin nL))
    (ξ : XAmb) :
    realisation ϕ (v + w) ξ = realisation ϕ v ξ + realisation ϕ w ξ := by
  simp only [realisation_def, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

theorem realisation_sub_left (ϕ : XAmb → Fin nL → U) (v w : EuclideanSpace ℝ (Fin nL))
    (ξ : XAmb) :
    realisation ϕ (v - w) ξ = realisation ϕ v ξ - realisation ϕ w ξ := by
  simp only [realisation_def, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem realisation_smul_left (ϕ : XAmb → Fin nL → U) (c : ℝ) (w : EuclideanSpace ℝ (Fin nL))
    (ξ : XAmb) :
    realisation ϕ (c • w) ξ = c • realisation ϕ w ξ := by
  simp only [realisation_def, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

@[simp, grind =]
theorem realisation_single_left (ϕ : XAmb → Fin nL → U) (k : Fin nL) (c : ℝ) (ξ : XAmb) :
    realisation ϕ (EuclideanSpace.single k c) ξ = c • ϕ ξ k := by
  rw [realisation_def, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- The nonlinear approximation space `V = {R(w, ξ) : w ∈ W, ξ ∈ X} ⊆ U`. -/
def approxSpace (ϕ : XAmb → Fin nL → U) (X : Set XAmb) : Set U :=
  {v : U | ∃ (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb), ξ ∈ X ∧ realisation ϕ w ξ = v}
theorem approxSpace_def (ϕ : XAmb → Fin nL → U) (X : Set XAmb) :
    approxSpace ϕ X =
      {v : U | ∃ (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb), ξ ∈ X ∧ realisation ϕ w ξ = v} := by
  rfl
@[simp, grind =]
theorem mem_approxSpace_iff {ϕ : XAmb → Fin nL → U} {X : Set XAmb} {v : U} :
    v ∈ approxSpace ϕ X ↔
      ∃ (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb), ξ ∈ X ∧ realisation ϕ w ξ = v := by rfl

/-- The linear fiber subspace `V_ξ = Span(ϕ(ξ)) = {R(w, ξ) : w ∈ W} ≤ U` at parameter `ξ`. -/
def fiberSubmodule (ϕ : XAmb → Fin nL → U) (ξ : XAmb) : Submodule ℝ U :=
  Submodule.span ℝ (Set.range (ϕ ξ))
theorem fiberSubmodule_def (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    fiberSubmodule ϕ ξ = Submodule.span ℝ (Set.range (ϕ ξ)) := by rfl

/-- Membership in `fiberSubmodule ϕ ξ` coincides with the image `{R(w, ξ) : w ∈ W}`. -/
theorem mem_fiberSubmodule_iff {ϕ : XAmb → Fin nL → U} {ξ : XAmb} {v : U} :
    v ∈ fiberSubmodule ϕ ξ ↔ ∃ w : EuclideanSpace ℝ (Fin nL), realisation ϕ w ξ = v := by
  rw [fiberSubmodule_def, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨WithLp.toLp 2 c, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w.ofLp, rfl⟩
end ModuleLevel
section TopologicalLevel

variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The discrete energy functional `K(w, ξ) = J(R(w, ξ))`. -/
def discreteEnergy (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) : ℝ :=
  a.dirichletEnergy ℓ (realisation ϕ w ξ)
theorem discreteEnergy_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    discreteEnergy a ℓ ϕ w ξ = a.dirichletEnergy ℓ (realisation ϕ w ξ) := by rfl

@[simp, grind =]
theorem discreteEnergy_zero_left (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    discreteEnergy a ℓ ϕ 0 ξ = 0 := by
  simp [discreteEnergy_def]

/-- Conformity identity `K(w, ξ) = J(u★) + (1 / 2) * ‖R(w, ξ) - u★‖_a ^ 2`. -/
theorem discreteEnergy_eq_exact_add_half_energyNorm_sq [CompleteSpace U]
    {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    discreteEnergy a ℓ ϕ w ξ =
      a.dirichletEnergy ℓ (exactSolution hα ha_coer ℓ) +
        (1 / 2 : ℝ) * energyNorm a (realisation ϕ w ξ - exactSolution hα ha_coer ℓ) ^ 2 := by
  have h := dirichletEnergy_sub_exactSolution_eq ha_symm hα ha_coer ℓ (realisation ϕ w ξ)
  rw [discreteEnergy_def]
  linarith

/-- The parametric stiffness matrix `A(ξ)_{i,j} = a(ϕ_j(ξ), ϕ_i(ξ))` via
`Matrix.galerkinStiffness`. -/
def stiffnessMatrix (a : U →L[ℝ] U →L[ℝ] ℝ) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    Matrix (Fin nL) (Fin nL) ℝ :=
  Matrix.galerkinStiffness a.toLinearMap₁₂ (ϕ ξ)
theorem stiffnessMatrix_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    stiffnessMatrix a ϕ ξ = Matrix.galerkinStiffness a.toLinearMap₁₂ (ϕ ξ) := by rfl
@[simp, grind =]
theorem stiffnessMatrix_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (ϕ : XAmb → Fin nL → U) (ξ : XAmb)
    (i j : Fin nL) :
    stiffnessMatrix a ϕ ξ i j = a (ϕ ξ j) (ϕ ξ i) := by rfl

/-- The stiffness operator `A(ξ)` as a continuous linear operator on `EuclideanSpace ℝ (Fin nL)`. -/
def stiffnessCLM (a : U →L[ℝ] U →L[ℝ] ℝ) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    EuclideanSpace ℝ (Fin nL) →L[ℝ] EuclideanSpace ℝ (Fin nL) :=
  Matrix.toEuclideanCLM (n := Fin nL) (𝕜 := ℝ) (stiffnessMatrix a ϕ ξ)
theorem stiffnessCLM_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    stiffnessCLM a ϕ ξ = Matrix.toEuclideanCLM (n := Fin nL) (𝕜 := ℝ) (stiffnessMatrix a ϕ ξ) := by
  rfl

@[simp, grind =]
theorem stiffnessCLM_apply_coord (a : U →L[ℝ] U →L[ℝ] ℝ) (ϕ : XAmb → Fin nL → U) (ξ : XAmb)
    (w : EuclideanSpace ℝ (Fin nL)) (i : Fin nL) :
    stiffnessCLM a ϕ ξ w i = a (realisation ϕ w ξ) (ϕ ξ i) := by
  change (WithLp.ofLp
    (Matrix.toEuclideanCLM (n := Fin nL) (𝕜 := ℝ) (stiffnessMatrix a ϕ ξ) w)) i = _
  rw [Matrix.ofLp_toEuclideanCLM, stiffnessMatrix_def, Matrix.mulVec_galerkinStiffness_apply]
  rfl

/-- Bilinear form identity `⟪v, A(ξ) w⟫_2 = a(R(w, ξ), R(v, ξ))`. -/
theorem inner_stiffnessCLM_eq_bilin (a : U →L[ℝ] U →L[ℝ] ℝ) (ϕ : XAmb → Fin nL → U) (ξ : XAmb)
    (v w : EuclideanSpace ℝ (Fin nL)) :
    ⟪v, stiffnessCLM a ϕ ξ w⟫_ℝ = a (realisation ϕ w ξ) (realisation ϕ v ξ) := by
  rw [stiffnessCLM_def, Matrix.inner_toEuclideanCLM, stiffnessMatrix_def,
    Matrix.dotProduct_mulVec_galerkinStiffness]
  rfl

/-- Symmetry of `stiffnessMatrix a ϕ ξ` when `a` is symmetric. -/
theorem isSymm_stiffnessMatrix {a : U →L[ℝ] U →L[ℝ] ℝ} (ha_symm : ∀ x y : U, a x y = a y x)
    (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    (stiffnessMatrix a ϕ ξ).IsSymm :=
  Matrix.isSymm_galerkinStiffness (ϕ ξ) ha_symm

/-- The parametric load vector `ℓ(ξ)_j = ℓ(ϕ_j(ξ))` in `EuclideanSpace ℝ (Fin nL)`. -/
def loadVec (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    EuclideanSpace ℝ (Fin nL) :=
  WithLp.toLp 2 fun j ↦ ℓ (ϕ ξ j)
theorem loadVec_def (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    loadVec ℓ ϕ ξ = WithLp.toLp 2 fun j ↦ ℓ (ϕ ξ j) := by rfl
@[simp, grind =]
theorem loadVec_apply (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) (j : Fin nL) :
    loadVec ℓ ϕ ξ j = ℓ (ϕ ξ j) := by rfl

/-- Linear functional identity `⟪w, ℓ(ξ)⟫_2 = ℓ(R(w, ξ))`. -/
theorem inner_loadVec_eq_linear (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (ξ : XAmb)
    (w : EuclideanSpace ℝ (Fin nL)) :
    ⟪w, loadVec ℓ ϕ ξ⟫_ℝ = ℓ (realisation ϕ w ξ) := by
  rw [realisation_def, map_sum, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]
  simp [dotProduct, loadVec_def, smul_eq_mul]

/-- Parametric quadratic representation `K(w, ξ) = (1 / 2) ⟪w, A(ξ) w⟫_2 - ⟪w, ℓ(ξ)⟫_2`. -/
theorem discreteEnergy_eq_quad (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    discreteEnergy a ℓ ϕ w ξ =
      (1 / 2 : ℝ) * ⟪w, stiffnessCLM a ϕ ξ w⟫_ℝ - ⟪w, loadVec ℓ ϕ ξ⟫_ℝ := by
  rw [discreteEnergy_def, ContinuousLinearMap.dirichletEnergy_def, inner_stiffnessCLM_eq_bilin,
    inner_loadVec_eq_linear]

/-- The parametric Gram matrix `G(ξ)_{i,j} = ⟪ϕ_j(ξ), ϕ_i(ξ)⟫_U` via `Matrix.gramMass`. -/
def gramMatrix (ϕ : XAmb → Fin nL → U) (ξ : XAmb) : Matrix (Fin nL) (Fin nL) ℝ :=
  Matrix.gramMass LinearMap.id (ϕ ξ)
theorem gramMatrix_def (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    gramMatrix ϕ ξ = Matrix.gramMass LinearMap.id (ϕ ξ) := by rfl
@[simp, grind =]
theorem gramMatrix_apply (ϕ : XAmb → Fin nL → U) (ξ : XAmb) (i j : Fin nL) :
    gramMatrix ϕ ξ i j = ⟪ϕ ξ j, ϕ ξ i⟫_ℝ := by rfl

/-- Inner product representation `⟪R(v, ξ), R(w, ξ)⟫_U = v ⬝ᵥ G(ξ) *ᵥ w`. -/
theorem inner_realisation_eq_gramMatrix (ϕ : XAmb → Fin nL → U) (ξ : XAmb)
    (v w : EuclideanSpace ℝ (Fin nL)) :
    ⟪realisation ϕ w ξ, realisation ϕ v ξ⟫_ℝ = v.ofLp ⬝ᵥ (gramMatrix ϕ ξ *ᵥ w.ofLp) := by
  rw [gramMatrix_def, Matrix.dotProduct_mulVec_gramMass]
  rfl

/-- Norm squared representation `‖R(w, ξ)‖_U ^ 2 = w ⬝ᵥ G(ξ) *ᵥ w`. -/
theorem norm_realisation_sq_eq_gramMatrix (ϕ : XAmb → Fin nL → U) (ξ : XAmb)
    (w : EuclideanSpace ℝ (Fin nL)) :
    ‖realisation ϕ w ξ‖ ^ 2 = w.ofLp ⬝ᵥ (gramMatrix ϕ ξ *ᵥ w.ofLp) := by
  rw [gramMatrix_def, Matrix.dotProduct_mulVec_gramMass_self]
  rfl

/-- Smallest eigenvalue `ω(ξ) = λ_min(G(ξ))` of the parametric Gram matrix `G(ξ)`. -/
def gramMinEig (ϕ : XAmb → Fin nL → U) (ξ : XAmb) : ℝ :=
  (Matrix.isSymm_gramMass LinearMap.id (ϕ ξ)).minEigenvalue
theorem gramMinEig_def (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    gramMinEig ϕ ξ = (Matrix.isSymm_gramMass LinearMap.id (ϕ ξ)).minEigenvalue := by rfl

/-- Largest eigenvalue `λ_max(G(ξ))` of the parametric Gram matrix `G(ξ)`. -/
def gramMaxEig (ϕ : XAmb → Fin nL → U) (ξ : XAmb) : ℝ :=
  (Matrix.isSymm_gramMass LinearMap.id (ϕ ξ)).maxEigenvalue
theorem gramMaxEig_def (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    gramMaxEig ϕ ξ = (Matrix.isSymm_gramMass LinearMap.id (ϕ ξ)).maxEigenvalue := by rfl

/-- Largest eigenvalue `λ_max(A(ξ))` of the stiffness matrix `A(ξ)` (equal to `0` if `A(ξ)` is
not symmetric). -/
def stiffnessMaxEig (a : U →L[ℝ] U →L[ℝ] ℝ) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) : ℝ :=
  if h : (stiffnessMatrix a ϕ ξ).IsSymm then h.maxEigenvalue else 0
theorem stiffnessMaxEig_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    stiffnessMaxEig a ϕ ξ =
      if h : (stiffnessMatrix a ϕ ξ).IsSymm then h.maxEigenvalue else 0 := by rfl

theorem stiffnessMaxEig_eq {a : U →L[ℝ] U →L[ℝ] ℝ} (ha_symm : ∀ x y : U, a x y = a y x)
    (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    stiffnessMaxEig a ϕ ξ = (isSymm_stiffnessMatrix ha_symm ϕ ξ).maxEigenvalue := by
  simp [stiffnessMaxEig_def, isSymm_stiffnessMatrix ha_symm ϕ ξ]

/-- Smallest eigenvalue `λ_min(A(ξ))` of the stiffness matrix `A(ξ)` (equal to `0` if `A(ξ)` is
not symmetric). -/
def stiffnessMinEig (a : U →L[ℝ] U →L[ℝ] ℝ) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) : ℝ :=
  if h : (stiffnessMatrix a ϕ ξ).IsSymm then h.minEigenvalue else 0
theorem stiffnessMinEig_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    stiffnessMinEig a ϕ ξ =
      if h : (stiffnessMatrix a ϕ ξ).IsSymm then h.minEigenvalue else 0 := by rfl

theorem stiffnessMinEig_eq {a : U →L[ℝ] U →L[ℝ] ℝ} (ha_symm : ∀ x y : U, a x y = a y x)
    (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    stiffnessMinEig a ϕ ξ = (isSymm_stiffnessMatrix ha_symm ϕ ξ).minEigenvalue := by
  simp [stiffnessMinEig_def, isSymm_stiffnessMatrix ha_symm ϕ ξ]

/-- Best linear parameters map `w^best(ξ) = A(ξ)⁻¹ ℓ(ξ)` under uniform positive definiteness. -/
def bestLinearParams (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (ξ : XAmb) : EuclideanSpace ℝ (Fin nL) :=
  Matrix.toEuclideanCLM (n := Fin nL) (𝕜 := ℝ) (stiffnessMatrix a ϕ ξ)⁻¹ (loadVec ℓ ϕ ξ)
theorem bestLinearParams_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    bestLinearParams a ℓ ϕ ξ =
      Matrix.toEuclideanCLM (n := Fin nL) (𝕜 := ℝ) (stiffnessMatrix a ϕ ξ)⁻¹ (loadVec ℓ ϕ ξ) := by
  rfl

/-- Reduced realisation `R^red(ξ) = R(w^best(ξ), ξ)`. -/
def reducedRealisation (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (ξ : XAmb) : U :=
  realisation ϕ (bestLinearParams a ℓ ϕ ξ) ξ
theorem reducedRealisation_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    reducedRealisation a ℓ ϕ ξ = realisation ϕ (bestLinearParams a ℓ ϕ ξ) ξ := by rfl

/-- Reduced energy functional `K^red(ξ) = K(w^best(ξ), ξ)`. -/
def reducedEnergy (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (ξ : XAmb) : ℝ :=
  discreteEnergy a ℓ ϕ (bestLinearParams a ℓ ϕ ξ) ξ
theorem reducedEnergy_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    reducedEnergy a ℓ ϕ ξ = discreteEnergy a ℓ ϕ (bestLinearParams a ℓ ϕ ξ) ξ := by rfl
end TopologicalLevel
end ParameterSeparation

/-! ### Basis norms, Jacobian norms, and condition-number bound (§4.1, §4.4) -/
section BasisNorms

variable {U XAmb : Type*} {nL nNL : ℕ}

/-- Euclidean-Hilbert tuple norm `‖φ‖_{U, 2} = √(∑ i, ‖φ_i‖_U ^ 2)` on `U ^ nL`. -/
def basisNorm [SeminormedAddCommGroup U] (φ : Fin nL → U) : ℝ :=
  Real.sqrt (∑ i : Fin nL, ‖φ i‖ ^ 2)
theorem basisNorm_def [SeminormedAddCommGroup U] (φ : Fin nL → U) :
    basisNorm φ = Real.sqrt (∑ i : Fin nL, ‖φ i‖ ^ 2) := by rfl

theorem basisNorm_nonneg [SeminormedAddCommGroup U] (φ : Fin nL → U) : 0 ≤ basisNorm φ :=
  Real.sqrt_nonneg _

theorem basisNorm_sq [SeminormedAddCommGroup U] (φ : Fin nL → U) :
    basisNorm φ ^ 2 = ∑ i : Fin nL, ‖φ i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
@[simp, grind =]
theorem basisNorm_zero [SeminormedAddCommGroup U] : basisNorm (0 : Fin nL → U) = 0 := by
  simp [basisNorm_def]

/-- Uniform supremum norm `‖ϕ‖_{U, 2, ∞} = sup_{ξ ∈ X} ‖ϕ(ξ)‖_{U, 2}` over `X`. -/
def basisSupNorm [SeminormedAddCommGroup U] (ϕ : XAmb → Fin nL → U) (X : Set XAmb) : ℝ :=
  sSup ((fun ξ ↦ basisNorm (ϕ ξ)) '' X)
theorem basisSupNorm_def [SeminormedAddCommGroup U] (ϕ : XAmb → Fin nL → U) (X : Set XAmb) :
    basisSupNorm ϕ X = sSup ((fun ξ ↦ basisNorm (ϕ ξ)) '' X) := by rfl

/-- Partial derivative `∂_i ϕ_k(ξ) ∈ U` along the `i`-th coordinate of `ℝ ^ nNL`. -/
def basisPartial [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ϕ : EuclideanSpace ℝ (Fin nNL) → Fin nL → U)
    (ξ : EuclideanSpace ℝ (Fin nNL)) (i : Fin nNL) (k : Fin nL) : U :=
  fderiv ℝ (fun η ↦ ϕ η k) ξ (EuclideanSpace.single i 1)
theorem basisPartial_def [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ϕ : EuclideanSpace ℝ (Fin nNL) → Fin nL → U)
    (ξ : EuclideanSpace ℝ (Fin nNL)) (i : Fin nNL) (k : Fin nL) :
    basisPartial ϕ ξ i k = fderiv ℝ (fun η ↦ ϕ η k) ξ (EuclideanSpace.single i 1) := by rfl

/-- Matrix Hilbert–Schmidt norm `‖M‖_{U, 2, 2} = √(∑ i, ∑ k, ‖M_{i, k}‖_U ^ 2)` on
`U ^ (nNL × nL)`. -/
def basisMatrixNorm [SeminormedAddCommGroup U] (M : Fin nNL → Fin nL → U) : ℝ :=
  Real.sqrt (∑ i : Fin nNL, ∑ k : Fin nL, ‖M i k‖ ^ 2)
theorem basisMatrixNorm_def [SeminormedAddCommGroup U] (M : Fin nNL → Fin nL → U) :
    basisMatrixNorm M = Real.sqrt (∑ i : Fin nNL, ∑ k : Fin nL, ‖M i k‖ ^ 2) := by rfl

theorem basisMatrixNorm_nonneg [SeminormedAddCommGroup U] (M : Fin nNL → Fin nL → U) :
    0 ≤ basisMatrixNorm M :=
  Real.sqrt_nonneg _

theorem basisMatrixNorm_sq [SeminormedAddCommGroup U] (M : Fin nNL → Fin nL → U) :
    basisMatrixNorm M ^ 2 = ∑ i : Fin nNL, ∑ k : Fin nL, ‖M i k‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Uniform supremum norm `‖∇_X ϕ‖_{U, 2, 2, ∞} = sup_{ξ ∈ X} ‖∇_X ϕ(ξ)‖_{U, 2, 2}` over `X`. -/
def basisJacSupNorm [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ϕ : EuclideanSpace ℝ (Fin nNL) → Fin nL → U)
    (X : Set (EuclideanSpace ℝ (Fin nNL))) : ℝ :=
  sSup ((fun ξ ↦ basisMatrixNorm (basisPartial ϕ ξ)) '' X)
theorem basisJacSupNorm_def [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ϕ : EuclideanSpace ℝ (Fin nNL) → Fin nL → U)
    (X : Set (EuclideanSpace ℝ (Fin nNL))) :
    basisJacSupNorm ϕ X = sSup ((fun ξ ↦ basisMatrixNorm (basisPartial ϕ ξ)) '' X) := by rfl

/-- Uniform condition-number upper bound `κ_max = (‖a‖ / α) * (‖ϕ‖_{U, 2, ∞} ^ 2 / ω_min)`. -/
def maxConditionBound [NormedAddCommGroup U] [NormedSpace ℝ U]
    (a : U →L[ℝ] U →L[ℝ] ℝ) (α : ℝ) (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ω_min : ℝ) : ℝ :=
  (‖a‖ / α) * (basisSupNorm ϕ X ^ 2 / ω_min)
theorem maxConditionBound_def [NormedAddCommGroup U] [NormedSpace ℝ U]
    (a : U →L[ℝ] U →L[ℝ] ℝ) (α : ℝ) (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ω_min : ℝ) :
    maxConditionBound a α ϕ X ω_min = (‖a‖ / α) * (basisSupNorm ϕ X ^ 2 / ω_min) := by rfl
end BasisNorms

/-! ### Linear updates, mirror descent, Algorithm 1, and optimality notions (§3, §4.2, §4.3) -/
section AlgorithmAndOptimality
section LinearUpdatesAndInfimum

variable {U XAmb : Type*} {nL : ℕ}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The linear residual `r(w, ξ) = ℓ(ξ) - A(ξ) w = -∇_W K(w, ξ)` in `EuclideanSpace ℝ (Fin nL)`. -/
def linearResidual (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    EuclideanSpace ℝ (Fin nL) :=
  loadVec ℓ ϕ ξ - stiffnessCLM a ϕ ξ w
theorem linearResidual_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    linearResidual a ℓ ϕ w ξ = loadVec ℓ ϕ ξ - stiffnessCLM a ϕ ξ w := by rfl

/-- Exact Cauchy steepest-descent step size `β(w, ξ) = ⟪r, r⟫_2 / ⟪r, A(ξ) r⟫_2`. -/
def steepestDescentStep (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) : ℝ :=
  let r := linearResidual a ℓ ϕ w ξ
  ⟪r, r⟫_ℝ / ⟪r, stiffnessCLM a ϕ ξ r⟫_ℝ
theorem steepestDescentStep_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    steepestDescentStep a ℓ ϕ w ξ =
      ⟪linearResidual a ℓ ϕ w ξ, linearResidual a ℓ ϕ w ξ⟫_ℝ /
        ⟪linearResidual a ℓ ϕ w ξ, stiffnessCLM a ϕ ξ (linearResidual a ℓ ϕ w ξ)⟫_ℝ := by rfl

/-- Steepest-descent linear update `w_+ = w + β(w, ξ) • r(w, ξ)`. -/
def steepestDescentUpdate (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    EuclideanSpace ℝ (Fin nL) :=
  w + steepestDescentStep a ℓ ϕ w ξ • linearResidual a ℓ ϕ w ξ
theorem steepestDescentUpdate_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    steepestDescentUpdate a ℓ ϕ w ξ =
      w + steepestDescentStep a ℓ ϕ w ξ • linearResidual a ℓ ϕ w ξ := by rfl

/-- Full exact linear-solve update `UpdateLinear(w, ξ) = A(ξ)⁻¹ ℓ(ξ)`. -/
def fullLinearUpdate (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (_w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    EuclideanSpace ℝ (Fin nL) :=
  bestLinearParams a ℓ ϕ ξ
theorem fullLinearUpdate_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    fullLinearUpdate a ℓ ϕ w ξ = bestLinearParams a ℓ ϕ ξ := by rfl

/-- Global infimum `K★ = inf_{w ∈ W, ξ ∈ X} K(w, ξ)` of the discrete energy over `W × X`. -/
def discreteEnergyInf (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) : ℝ :=
  sInf {val : ℝ | ∃ (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb),
    ξ ∈ X ∧ discreteEnergy a ℓ ϕ w ξ = val}
theorem discreteEnergyInf_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) :
    discreteEnergyInf a ℓ ϕ X =
      sInf {val : ℝ | ∃ (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb),
        ξ ∈ X ∧ discreteEnergy a ℓ ϕ w ξ = val} := by rfl

/-- Set of best nonlinear parameters `X★ = {ξ ∈ X : K^red(ξ) = K★}`. -/
def bestNonlinearSet (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) : Set XAmb :=
  {ξ ∈ X | reducedEnergy a ℓ ϕ ξ = discreteEnergyInf a ℓ ϕ X}
theorem bestNonlinearSet_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) :
    bestNonlinearSet a ℓ ϕ X =
      {ξ ∈ X | reducedEnergy a ℓ ϕ ξ = discreteEnergyInf a ℓ ϕ X} := by rfl
@[simp, grind =]
theorem mem_bestNonlinearSet_iff {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : StrongDual ℝ U}
    {ϕ : XAmb → Fin nL → U} {X : Set XAmb} {ξ : XAmb} :
    ξ ∈ bestNonlinearSet a ℓ ϕ X ↔
      ξ ∈ X ∧ reducedEnergy a ℓ ϕ ξ = discreteEnergyInf a ℓ ϕ X := by rfl
end LinearUpdatesAndInfimum
section TrajectoryAndScale

variable {XAmb : Type*} {nL : ℕ}

/-- Unterminated alternating minimisation trajectory `(w_k, ξ_k)_{k ≥ 0}` updating `ξ_{k+1}` first
and `w_{k+1}` second at each step `k`. -/
def alternatingTrajectory
    (updateLin : EuclideanSpace ℝ (Fin nL) → XAmb → EuclideanSpace ℝ (Fin nL))
    (updateNonlin : EuclideanSpace ℝ (Fin nL) → XAmb → ℝ → XAmb)
    (γ : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin nL)) (ξ₀ : XAmb) :
    ℕ → EuclideanSpace ℝ (Fin nL) × XAmb
  | 0 => (w₀, ξ₀)
  | k + 1 =>
    let cur := alternatingTrajectory updateLin updateNonlin γ w₀ ξ₀ k
    let ξNext := updateNonlin cur.1 cur.2 (γ k)
    let wNext := updateLin cur.1 ξNext
    (wNext, ξNext)
@[simp, grind =]
theorem alternatingTrajectory_zero
    (updateLin : EuclideanSpace ℝ (Fin nL) → XAmb → EuclideanSpace ℝ (Fin nL))
    (updateNonlin : EuclideanSpace ℝ (Fin nL) → XAmb → ℝ → XAmb)
    (γ : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin nL)) (ξ₀ : XAmb) :
    alternatingTrajectory updateLin updateNonlin γ w₀ ξ₀ 0 = (w₀, ξ₀) := by rfl
@[simp, grind =]
theorem alternatingTrajectory_succ
    (updateLin : EuclideanSpace ℝ (Fin nL) → XAmb → EuclideanSpace ℝ (Fin nL))
    (updateNonlin : EuclideanSpace ℝ (Fin nL) → XAmb → ℝ → XAmb)
    (γ : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin nL)) (ξ₀ : XAmb) (k : ℕ) :
    alternatingTrajectory updateLin updateNonlin γ w₀ ξ₀ (k + 1) =
      let cur := alternatingTrajectory updateLin updateNonlin γ w₀ ξ₀ k
      let ξNext := updateNonlin cur.1 cur.2 (γ k)
      (updateLin cur.1 ξNext, ξNext) := by rfl

/-- Nesterov's inexact Lipschitz constant
`L_{ν, ε}(w) = ((1 / (2 ε)) * ((1 - ν) / (1 + ν))) ^ ((1 - ν) / (1 + ν)) * L(w) ^ (2 / (1 + ν))`
expressed via `Optimization.holderQuadraticScale ν L (2 * ε)`. -/
def holderLipScale (ν ε L : ℝ) : ℝ :=
  Optimization.holderQuadraticScale ν L (2 * ε)
theorem holderLipScale_def (ν ε L : ℝ) :
    holderLipScale ν ε L = Optimization.holderQuadraticScale ν L (2 * ε) := by rfl

theorem holderLipScale_eq (ν ε L : ℝ) :
    holderLipScale ν ε L =
      ((1 / (2 * ε)) * ((1 - ν) / (1 + ν))) ^ ((1 - ν) / (1 + ν)) * L ^ (2 / (1 + ν)) := by
  rw [holderLipScale_def, Optimization.holderQuadraticScale_def]
  congr 2
  rw [div_mul_eq_div_div]
  ring

@[simp, grind =]
theorem holderLipScale_one (ε L : ℝ) : holderLipScale 1 ε L = L := by
  simp [holderLipScale_def]
end TrajectoryAndScale
section NormedMirrorDescent

variable {U XAmb : Type*} {nL : ℕ}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb]

/-- Set-valued Bregman proximal map
`Prox_ψ(w, ξ, γ) = argmin_{η ∈ X} γ ⟨∇_X K(w, ξ), η⟩ + D_ψ(η; ξ)`. -/
def mirrorProxSet (ψ : XAmb → ℝ) (X : Set XAmb) (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) (γ : ℝ) : Set XAmb :=
  {η ∈ X | IsMinOn
    (Optimization.bregmanProxObj ψ (γ • fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ) 1 ξ) X η}
theorem mirrorProxSet_def (ψ : XAmb → ℝ) (X : Set XAmb) (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL))
    (ξ : XAmb) (γ : ℝ) :
    mirrorProxSet ψ X a ℓ ϕ w ξ γ =
      {η ∈ X | IsMinOn
        (Optimization.bregmanProxObj ψ (γ • fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ) 1 ξ) X η} := by rfl

/-- Mirror-descent nonlinear parameter update via `Optimization.bregmanProx`. -/
def mirrorDescentStep (ψ : XAmb → ℝ) (X : Set XAmb) (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL))
    (ξ : XAmb) (γ : ℝ) : XAmb :=
  Optimization.bregmanProx X ψ (γ • fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ) 1 ξ
theorem mirrorDescentStep_def (ψ : XAmb → ℝ) (X : Set XAmb) (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL))
    (ξ : XAmb) (γ : ℝ) :
    mirrorDescentStep ψ X a ℓ ϕ w ξ γ =
      Optimization.bregmanProx X ψ (γ • fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ) 1 ξ := by rfl

/-- Reduced nonlinear iterate sequence `(ξ_k)_{k ≥ 0}` under exact linear parameter updates. -/
def exactNonlinearTrajectory (ψ : XAmb → ℝ) (X : Set XAmb) (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (γ : ℕ → ℝ) (ξ₀ : XAmb) : ℕ → XAmb
  | 0 => ξ₀
  | k + 1 =>
    let ξk := exactNonlinearTrajectory ψ X a ℓ ϕ γ ξ₀ k
    mirrorDescentStep ψ X a ℓ ϕ (bestLinearParams a ℓ ϕ ξk) ξk (γ k)
@[simp, grind =]
theorem exactNonlinearTrajectory_zero (ψ : XAmb → ℝ) (X : Set XAmb) (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (γ : ℕ → ℝ) (ξ₀ : XAmb) :
    exactNonlinearTrajectory ψ X a ℓ ϕ γ ξ₀ 0 = ξ₀ := by rfl
@[simp, grind =]
theorem exactNonlinearTrajectory_succ (ψ : XAmb → ℝ) (X : Set XAmb) (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (γ : ℕ → ℝ) (ξ₀ : XAmb) (k : ℕ) :
    exactNonlinearTrajectory ψ X a ℓ ϕ γ ξ₀ (k + 1) =
      let ξk := exactNonlinearTrajectory ψ X a ℓ ϕ γ ξ₀ k
      mirrorDescentStep ψ X a ℓ ϕ (bestLinearParams a ℓ ϕ ξk) ξk (γ k) := by rfl

/-- `ε`-quasi-stationary point `(w, ξ) ∈ W × X`: `ξ ∈ X`, `‖∇_W K(w, ξ)‖_{2, *} ≤ ε`, and
`-∇_X K(w, ξ) ∈ N_X(ξ) + closedBall(0, ε)`. -/
def IsQuasiStationaryPoint (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) : Prop :=
  ξ ∈ X ∧ ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξ) w‖ ≤ ε ∧
    ∃ v ∈ VariationalAnalysis.frechetNormalCone X ξ,
      ‖-fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ - v‖ ≤ ε
theorem isQuasiStationaryPoint_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    IsQuasiStationaryPoint a ℓ ϕ X ε w ξ =
      (ξ ∈ X ∧ ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξ) w‖ ≤ ε ∧
        ∃ v ∈ VariationalAnalysis.frechetNormalCone X ξ,
          ‖-fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ - v‖ ≤ ε) := by rfl
@[simp, grind =]
theorem isQuasiStationaryPoint_iff {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : StrongDual ℝ U}
    {ϕ : XAmb → Fin nL → U} {X : Set XAmb} {ε : ℝ}
    {w : EuclideanSpace ℝ (Fin nL)} {ξ : XAmb} :
    IsQuasiStationaryPoint a ℓ ϕ X ε w ξ ↔
      ξ ∈ X ∧ ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξ) w‖ ≤ ε ∧
        ∃ v ∈ VariationalAnalysis.frechetNormalCone X ξ,
          ‖-fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ - v‖ ≤ ε := by rfl

/-- Bregman distance `δ_ψ★(ξ) = inf_{ξ★ ∈ X★} D_ψ(ξ★; ξ)` to the set of best nonlinear parameters.
-/
def bregmanDistBest (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ψ : XAmb → ℝ) (ξ : XAmb) : ℝ :=
  sInf ((fun ξStar ↦ bregmanDivergence ψ ξStar ξ) '' bestNonlinearSet a ℓ ϕ X)
theorem bregmanDistBest_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ψ : XAmb → ℝ) (ξ : XAmb) :
    bregmanDistBest a ℓ ϕ X ψ ξ =
      sInf ((fun ξStar ↦ bregmanDivergence ψ ξStar ξ) '' bestNonlinearSet a ℓ ϕ X) := by rfl

/-- Set-valued Bregman projection `Π_ψ★(ξ) = argmin_{ξ★ ∈ X★} D_ψ(ξ★; ξ)` onto `X★`. -/
def bregmanProjBest (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ψ : XAmb → ℝ) (ξ : XAmb) : Set XAmb :=
  {ξStar ∈ bestNonlinearSet a ℓ ϕ X |
    bregmanDivergence ψ ξStar ξ = bregmanDistBest a ℓ ϕ X ψ ξ}
theorem bregmanProjBest_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ψ : XAmb → ℝ) (ξ : XAmb) :
    bregmanProjBest a ℓ ϕ X ψ ξ =
      {ξStar ∈ bestNonlinearSet a ℓ ϕ X |
        bregmanDivergence ψ ξStar ξ = bregmanDistBest a ℓ ϕ X ψ ξ} := by rfl
@[simp, grind =]
theorem mem_bregmanProjBest_iff {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : StrongDual ℝ U}
    {ϕ : XAmb → Fin nL → U} {X : Set XAmb} {ψ : XAmb → ℝ} {ξ ξStar : XAmb} :
    ξStar ∈ bregmanProjBest a ℓ ϕ X ψ ξ ↔
      ξStar ∈ bestNonlinearSet a ℓ ϕ X ∧
        bregmanDivergence ψ ξStar ξ = bregmanDistBest a ℓ ϕ X ψ ξ := by rfl

/-- Bregman sublevel basin `Λ_ψ★(ρ) = {ξ ∈ X : δ_ψ★(ξ) ≤ ρ}` around `X★`. -/
def bregmanBasin (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ψ : XAmb → ℝ) (ρ : ℝ) : Set XAmb :=
  {ξ ∈ X | bregmanDistBest a ℓ ϕ X ψ ξ ≤ ρ}
theorem bregmanBasin_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ψ : XAmb → ℝ) (ρ : ℝ) :
    bregmanBasin a ℓ ϕ X ψ ρ = {ξ ∈ X | bregmanDistBest a ℓ ϕ X ψ ξ ≤ ρ} := by rfl
@[simp, grind =]
theorem mem_bregmanBasin_iff {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : StrongDual ℝ U}
    {ϕ : XAmb → Fin nL → U} {X : Set XAmb} {ψ : XAmb → ℝ} {ρ : ℝ} {ξ : XAmb} :
    ξ ∈ bregmanBasin a ℓ ϕ X ψ ρ ↔ ξ ∈ X ∧ bregmanDistBest a ℓ ϕ X ψ ξ ≤ ρ := by rfl

/-- Directional convexity of the reduced energy `K^red` in `S ⊆ X` (`4.convergence.tex`:256):
for all `ξ ∈ S`, there exists `ξ★ ∈ Π_ψ★(ξ)` such that `K^red` is convex on `[ξ, ξ★]`. -/
def IsDirectionallyConvexOn (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ψ : XAmb → ℝ) (S : Set XAmb) : Prop :=
  ∀ ξ ∈ S, ∃ ξStar ∈ bregmanProjBest a ℓ ϕ X ψ ξ,
    ConvexOn ℝ (segment ℝ ξ ξStar) (reducedEnergy a ℓ ϕ)
theorem isDirectionallyConvexOn_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (X : Set XAmb) (ψ : XAmb → ℝ) (S : Set XAmb) :
    IsDirectionallyConvexOn a ℓ ϕ X ψ S =
      (∀ ξ ∈ S, ∃ ξStar ∈ bregmanProjBest a ℓ ϕ X ψ ξ,
        ConvexOn ℝ (segment ℝ ξ ξStar) (reducedEnergy a ℓ ϕ)) := by rfl
@[simp, grind =]
theorem isDirectionallyConvexOn_iff {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : StrongDual ℝ U}
    {ϕ : XAmb → Fin nL → U} {X : Set XAmb} {ψ : XAmb → ℝ} {S : Set XAmb} :
    IsDirectionallyConvexOn a ℓ ϕ X ψ S ↔
      ∀ ξ ∈ S, ∃ ξStar ∈ bregmanProjBest a ℓ ϕ X ψ ξ,
        ConvexOn ℝ (segment ℝ ξ ξStar) (reducedEnergy a ℓ ϕ) := by rfl
end NormedMirrorDescent
section GradientMapping

variable {XAmb : Type*} {nL : ℕ}
  [NormedAddCommGroup XAmb] [InnerProductSpace ℝ XAmb] [CompleteSpace XAmb]

/-- The Riesz-mapped effective gradient mapping
`G_ψ(w, ξ, γ) = γ⁻¹ R_X (ξ - UpdateNonlinear(w, ξ, γ))` in `StrongDual ℝ XAmb`. -/
def gradientMap (updateNonlin : EuclideanSpace ℝ (Fin nL) → XAmb → ℝ → XAmb)
    (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) (γ : ℝ) : StrongDual ℝ XAmb :=
  γ⁻¹ • InnerProductSpace.toDual ℝ XAmb (ξ - updateNonlin w ξ γ)
theorem gradientMap_def (updateNonlin : EuclideanSpace ℝ (Fin nL) → XAmb → ℝ → XAmb)
    (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) (γ : ℝ) :
    gradientMap updateNonlin w ξ γ =
      γ⁻¹ • InnerProductSpace.toDual ℝ XAmb (ξ - updateNonlin w ξ γ) := by rfl

/-- Dual-norm isometry `‖G_ψ(w, ξ, γ)‖_{X, *} = |γ|⁻¹ * ‖ξ - UpdateNonlinear(w, ξ, γ)‖_X`. -/
theorem norm_gradientMap (updateNonlin : EuclideanSpace ℝ (Fin nL) → XAmb → ℝ → XAmb)
    (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) (γ : ℝ) :
    ‖gradientMap updateNonlin w ξ γ‖ = |γ|⁻¹ * ‖ξ - updateNonlin w ξ γ‖ := by
  rw [gradientMap_def, norm_smul, Real.norm_eq_abs, abs_inv, LinearIsometryEquiv.norm_map]
end GradientMapping
end AlgorithmAndOptimality
end Papers.arxiv_2508_17687
