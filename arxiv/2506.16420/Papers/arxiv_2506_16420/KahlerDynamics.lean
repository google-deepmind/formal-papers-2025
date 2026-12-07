module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Hermitian
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Symplectic.CompatibleMetric

/-!
# Hamiltonian Dynamics on Kähler Manifolds (Section 2.1–2.3)

Formalization under standard Lean axioms of the Kähler tangent structure, manifold Hamiltonian
dynamics, energy conservation, equilibrium characterization, linearized dynamics, and flat-space
Hamilton equations of Laura Grazioli, Yukuan Hu, and Eric Cancès (`arXiv:2506.16420v2`, Section 2).

## Main declarations

* `kahlerMetric`, `kahlerHermitian`, `kahlerMetric_symm`, `symplecticForm_antisymm`,
  `almostComplex_sq`, `kahlerMetric_apply_right_ortho`, `kahlerMetric_invariant`,
  `symplecticForm_invariant`, `symplecticForm_eq_neg_kahlerMetric_right`.
* `IsKahlerTrajectory`, `energy_conservation_along_kahler_trajectory`,
  `kahler_steady_state_iff_critical`, `hessianOperator`, `hessianOperator_symm`,
  `linearizedQuadraticHam`, `IsLinearizedKahlerTrajectory`, `linearizedQuadraticHam_conservation`.
* `flatSymplecticForm`, `flatAlmostComplex`, `flatSymplecticForm_compatible`,
  `realImagToComplex`, `complexToRealImag`, `classicalHamiltonian`,
  `euclidean_kahler_dynamics_iff_hamilton`, `euclidean_kahler_dynamics_conj_iff_hamilton`,
  `errata_classical_HD_sign_counterexample`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 2
  (`\label{sec:Kahler}`, lines 190–303).

## Formalization Notes

* In Eq., with `g(z, z') = \mathrm{Re}(z^* z')`,
  `\omega(z, z') = \mathrm{Im}(z^* z')`, `J z = i z`, `z = q + i p`, and
  `H_{\mathrm{cl}}(q, p) = \mathcal{E}(q + i p)`, `dz/dt = J \mathrm{grad}\,\mathcal{E}(z)` is
  equivalent to `dq/dt = -\partial H_{\mathrm{cl}}/\partial p` and
  `dp/dt = +\partial H_{\mathrm{cl}}/\partial q`, whereas Eq. states
  the opposite signs (which correspond to `z = q - i p`). Witnessed by
  `errata_classical_HD_sign_counterexample` on `n = 1`.
-/
public section
open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology
noncomputable section
namespace Papers.arxiv_2506_16420
/-! ### 1. Compatible Hermitian & Kähler Tangent Structure -/
section TangentKahler
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- The Riemannian metric `g(u, v) = ω(u, J v)` on a Kähler tangent space. -/
@[expose] def kahlerMetric (omegaForm : SymplecticForm V) (J : AlmostComplexStructure V) :
    LinearMap.BilinForm ℝ V := omegaForm.associatedBilinForm J
theorem kahlerMetric_def (ωF : SymplecticForm V) (J : AlmostComplexStructure V) :
    kahlerMetric ωF J = ωF.associatedBilinForm J := rfl
@[simp, grind =] theorem kahlerMetric_apply (ωF : SymplecticForm V) (J : AlmostComplexStructure V)
    (u v : V) : kahlerMetric ωF J u v = ωF u (J v) := rfl
/-- The Hermitian inner product `⟨u, v⟩ = g(u, v) + i ω(u, v)` on a Kähler tangent space. -/
@[expose] def kahlerHermitian (omegaForm : SymplecticForm V) (J : AlmostComplexStructure V)
    (u v : V) : ℂ := omegaForm.complexAssociatedForm J u v
theorem kahlerHermitian_def (ωF : SymplecticForm V) (J : AlmostComplexStructure V) (u v : V) :
    kahlerHermitian ωF J u v = ωF.complexAssociatedForm J u v := rfl
@[simp, grind =] theorem kahlerHermitian_apply (ωF : SymplecticForm V)
    (J : AlmostComplexStructure V) (u v : V) :
    kahlerHermitian ωF J u v = (kahlerMetric ωF J u v : ℂ) + Complex.I * (ωF u v : ℂ) := rfl
theorem kahlerHermitian_re (ωF : SymplecticForm V) (J : AlmostComplexStructure V)
    (u v : V) : (kahlerHermitian ωF J u v).re = kahlerMetric ωF J u v :=
  ωF.complexAssociatedForm_re J u v
theorem kahlerHermitian_im (ωF : SymplecticForm V) (J : AlmostComplexStructure V)
    (u v : V) : (kahlerHermitian ωF J u v).im = ωF u v := ωF.complexAssociatedForm_im J u v
theorem kahlerMetric_symm {ωF : SymplecticForm V} {J : AlmostComplexStructure V}
    (h : ωF.Compatible J) (u v : V) : kahlerMetric ωF J u v = kahlerMetric ωF J v u :=
  h.associatedBilinForm_apply_swap u v
theorem symplecticForm_antisymm (ωF : SymplecticForm V) (u v : V) : ωF u v = -ωF v u :=
  (ωF.neg_eq v u).symm
theorem almostComplex_sq (J : AlmostComplexStructure V) (u : V) : J (J u) = -u := J.apply_apply u
theorem kahlerMetric_apply_right_ortho (ωF : SymplecticForm V) (J : AlmostComplexStructure V)
    (u : V) : kahlerMetric ωF J u (J u) = 0 := by
  rw [kahlerMetric_apply, ← ωF.associatedBilinForm_apply, ωF.associatedBilinForm_apply_right_apply,
    ωF.self_eq_zero, neg_zero]
theorem kahlerMetric_invariant {ωF : SymplecticForm V} {J : AlmostComplexStructure V}
    (h : ωF.Compatible J) (u v : V) : kahlerMetric ωF J (J u) (J v) = kahlerMetric ωF J u v :=
  h.associatedBilinForm_invariant u v
theorem symplecticForm_invariant {ωF : SymplecticForm V} {J : AlmostComplexStructure V}
    (h : ωF.Compatible J) (u v : V) : ωF (J u) (J v) = ωF u v := h.invariant_apply u v
theorem symplecticForm_eq_neg_kahlerMetric_right (ωF : SymplecticForm V)
    (J : AlmostComplexStructure V) (u v : V) : ωF u v = -kahlerMetric ωF J u (J v) := by
  rw [kahlerMetric_apply, ← ωF.associatedBilinForm_apply, ωF.associatedBilinForm_apply_right_apply,
    neg_neg]
theorem kahlerHermitian_conj_symm {ωF : SymplecticForm V} {J : AlmostComplexStructure V}
    (h : ωF.Compatible J) (u v : V) :
    starRingEnd ℂ (kahlerHermitian ωF J v u) = kahlerHermitian ωF J u v :=
  h.complexAssociatedForm_conj_symm u v
theorem kahlerHermitian_self_pos {ωF : SymplecticForm V} {J : AlmostComplexStructure V}
    (h : ωF.Compatible J) {u : V} (hu : u ≠ 0) : 0 < (kahlerHermitian ωF J u u).re :=
  h.complexAssociatedForm_self_re_pos hu
end TangentKahler

/-! ### 2. Manifold-Level Kähler Hamiltonian Dynamics, Conservation & Linearization -/
section ManifoldKahler
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable (I) in
/-- A curve `x : ℝ → M` is a Kähler Hamiltonian trajectory for `E : M → ℝ` if it is
differentiable and satisfies `dx/dt(t) = J_{x(t)} \mathrm{grad}_{\mathcal{M}} E(x(t))`. -/
def IsKahlerTrajectory (J : SmoothAlmostComplexStructure I M) (E : M → ℝ) (x : ℝ → M) : Prop :=
  MDifferentiable 𝓘(ℝ) I x ∧ ∀ t : ℝ, mfderiv 𝓘(ℝ) I x t 1 = J (x t) (mgradient I E (x t))
variable (I) in
theorem isKahlerTrajectory_def (J : SmoothAlmostComplexStructure I M) (E : M → ℝ) (x : ℝ → M) :
    IsKahlerTrajectory I J E x ↔
      MDifferentiable 𝓘(ℝ) I x ∧ ∀ t : ℝ, mfderiv 𝓘(ℝ) I x t 1 = J (x t) (mgradient I E (x t)) :=
  Iff.rfl
variable (I) in
@[simp, grind =] theorem isKahlerTrajectory_iff (J : SmoothAlmostComplexStructure I M)
    (E : M → ℝ) (x : ℝ → M) : IsKahlerTrajectory I J E x ↔
      MDifferentiable 𝓘(ℝ) I x ∧ ∀ t : ℝ, mfderiv 𝓘(ℝ) I x t 1 = J (x t) (mgradient I E (x t)) :=
  Iff.rfl
omit [FiniteDimensional ℝ V] in
theorem inner_apply_right_eq_zero_of_compatible {omegaForm : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M}
    (hcompat : ∀ x u v, ⟪u, v⟫_ℝ = omegaForm.eval₂ x u (J x v))
    (x : M) (u : TangentSpace I x) : ⟪u, J x u⟫_ℝ = 0 := by
  rw [hcompat, J.apply_apply, SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_self,
    neg_zero]
omit [FiniteDimensional ℝ V] in
theorem inner_apply_left_eq_zero_of_compatible {omegaForm : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M}
    (hcompat : ∀ x u v, ⟪u, v⟫_ℝ = omegaForm.eval₂ x u (J x v))
    (x : M) (u : TangentSpace I x) : ⟪J x u, u⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact inner_apply_right_eq_zero_of_compatible hcompat x u
theorem hasDerivAt_comp_kahler_trajectory {omegaForm : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M}
    (hcompat : ∀ x u v, ⟪u, v⟫_ℝ = omegaForm.eval₂ x u (J x v)) {E : M → ℝ}
    (hE : ContMDiff I 𝓘(ℝ) 1 E) {x : ℝ → M} (hx : IsKahlerTrajectory I J E x) (t : ℝ) :
    HasDerivAt (E ∘ x) 0 t := by
  have hEx := hasDerivAt_comp_curve (hE.mdifferentiable one_ne_zero (x t))
    (hasMFDerivAt_curveVelocity (hx.1 t))
  have hzero : mvfderiv I E (x t) (curveVelocity I x t) = 0 := by
    erw [curveVelocity_apply, hx.2 t, ← inner_mgradient]
    exact inner_apply_right_eq_zero_of_compatible hcompat (x t) (mgradient I E (x t))
  rwa [hzero] at hEx
/-- **Energy Conservation**: for a `C¹` functional `E` and any Kähler Hamiltonian trajectory
`x : ℝ → M`, `E (x t) = E (x 0)` for all `t : ℝ`. -/
theorem energy_conservation_along_kahler_trajectory {omegaForm : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M}
    (hcompat : ∀ x u v, ⟪u, v⟫_ℝ = omegaForm.eval₂ x u (J x v)) {E : M → ℝ}
    (hE : ContMDiff I 𝓘(ℝ) 1 E) {x : ℝ → M} (hx : IsKahlerTrajectory I J E x) (t : ℝ) :
    E (x t) = E (x 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_comp_kahler_trajectory hcompat hE hx s).differentiableAt)
    (fun s ↦ (hasDerivAt_comp_kahler_trajectory hcompat hE hx s).deriv) t 0
theorem kahler_steady_state_iff_mgradient_eq_zero (J : SmoothAlmostComplexStructure I M)
    (E : M → ℝ) (x : M) : J x (mgradient I E x) = 0 ↔ mgradient I E x = 0 := by
  rw [← J.almostComplexStructureAt_apply x (mgradient I E x)]
  exact (J.almostComplexStructureAt x).map_eq_zero_iff
/-- **Characterization of Equilibrium Points**: `J_x \mathrm{grad}\, E(x) = 0` iff `dE(x) = 0`. -/
theorem kahler_steady_state_iff_critical (J : SmoothAlmostComplexStructure I M)
    (E : M → ℝ) (x : M) (_hE : ContMDiffAt I 𝓘(ℝ) 1 E x) :
    J x (mgradient I E x) = 0 ↔ mvfderiv I E x = 0 :=
  (kahler_steady_state_iff_mgradient_eq_zero J E x).trans mgradient_eq_zero_iff
section LinearizedDynamics
variable [IsContMDiffRiemannianBundle I 1 V (fun x : M ↦ TangentSpace I x)]
variable (I) in
private def hessianLinearMap (E : M → ℝ) (x₀ : M) (v : TangentSpace I x₀) :
    TangentSpace I x₀ →ₗ[ℝ] ℝ where
  toFun w :=
    let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
    hessian I E x₀ v w
  map_add' w₁ w₂ := by
    let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide);
      simp [hessian_def, inner_add_right]
  map_smul' c w := by
    let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide);
      simp [hessian_def, real_inner_smul_right]
variable (I) in
/-- The Riemannian Hessian linear operator `\mathrm{Hess}_{\mathcal{M}} E(x_0)` on `T_{x_0} M`
constructed via Riesz representation of `TauCeti.Manifold.hessian`. -/
def hessianOperator (E : M → ℝ) (x₀ : M) : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (InnerProductSpace.toDual ℝ (TangentSpace I x₀)).symm
        (LinearMap.toContinuousLinearMap (hessianLinearMap I E x₀ v))
      map_add' := fun v₁ v₂ ↦ by
        let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
        apply (InnerProductSpace.toDual ℝ (TangentSpace I x₀)).injective
        ext w; simp [hessianLinearMap, hessian_def, inner_add_left]
      map_smul' := fun c v ↦ by
        let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
        apply (InnerProductSpace.toDual ℝ (TangentSpace I x₀)).injective
        ext w; simp [hessianLinearMap, hessian_def, real_inner_smul_left] }
@[simp, grind =] theorem inner_hessianOperator_left (E : M → ℝ) (x₀ : M)
    (v w : TangentSpace I x₀) : ⟪hessianOperator I E x₀ v, w⟫_ℝ =
      (let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide);
        hessian I E x₀ v w) := by
  simp [hessianOperator, hessianLinearMap]
/-- Symmetry of the Riemannian Hessian operator for a `C²` functional. -/
theorem hessianOperator_symm {E : M → ℝ} {x₀ : M} (hE : ContMDiffAt I 𝓘(ℝ) 2 E x₀)
    (v w : TangentSpace I x₀) :
    ⟪hessianOperator I E x₀ v, w⟫_ℝ = ⟪v, hessianOperator I E x₀ w⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  rw [inner_hessianOperator_left, real_inner_comm, inner_hessianOperator_left]
  exact hessian_symm x₀ hE v w
theorem inner_hessianOperator_right {E : M → ℝ} {x₀ : M} (hE : ContMDiffAt I 𝓘(ℝ) 2 E x₀)
    (v w : TangentSpace I x₀) : ⟪v, hessianOperator I E x₀ w⟫_ℝ =
      (let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide);
        hessian I E x₀ v w) := by
  rw [← hessianOperator_symm hE v w, inner_hessianOperator_left]
theorem hessianOperator_eq_criticalHessian [I.Boundaryless] {E : M → ℝ} {x₀ : M}
    (hE : ContMDiffAt I 𝓘(ℝ) 2 E x₀) (hcrit : mgradient I E x₀ = 0)
    (v w : TangentSpace I x₀) :
    ⟪hessianOperator I E x₀ v, w⟫_ℝ = TauCeti.criticalHessian I E x₀ v w := by
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  rw [inner_hessianOperator_left]
  exact hessian_eq_criticalHessian hE (mgradient_eq_zero_iff.mp hcrit) v w
theorem hessianOperator_symm_at_critical [I.Boundaryless] {E : M → ℝ} {x₀ : M}
    (hE : ContMDiffAt I 𝓘(ℝ) 2 E x₀) (hcrit : mgradient I E x₀ = 0)
    (v w : TangentSpace I x₀) :
    ⟪hessianOperator I E x₀ v, w⟫_ℝ = ⟪v, hessianOperator I E x₀ w⟫_ℝ := by
  rw [hessianOperator_eq_criticalHessian hE hcrit, real_inner_comm,
    hessianOperator_eq_criticalHessian hE hcrit]
  exact criticalHessian_apply_swap hE v w
variable (I) in
/-- The quadratic Hamiltonian
`\mathfrak{h}_{x_0}(y) = \frac{1}{2} g_{x_0}(y, \mathrm{Hess}\, E(x_0) y)`
governing the linearized Kähler dynamics around `x_0`. -/
def linearizedQuadraticHam (E : M → ℝ) (x₀ : M) (y : TangentSpace I x₀) : ℝ :=
  (1 / 2 : ℝ) * ⟪y, hessianOperator I E x₀ y⟫_ℝ
theorem linearizedQuadraticHam_def (E : M → ℝ) (x₀ : M) (y : TangentSpace I x₀) :
    linearizedQuadraticHam I E x₀ y = (1 / 2 : ℝ) * ⟪y, hessianOperator I E x₀ y⟫_ℝ := by
  rw [linearizedQuadraticHam]
@[simp, grind =] theorem linearizedQuadraticHam_apply (E : M → ℝ) (x₀ : M)
    (y : TangentSpace I x₀) :
    linearizedQuadraticHam I E x₀ y = (1 / 2 : ℝ) * ⟪y, hessianOperator I E x₀ y⟫_ℝ := by
  rw [linearizedQuadraticHam]
variable (I) in
/-- A curve `y : ℝ → T_{x_0} M` is a linearized Kähler trajectory around `x_0` if
`dy/dt(t) = J_{x_0} \mathrm{Hess}_{\mathcal{M}} E(x_0) y(t)` for all `t : ℝ`. -/
def IsLinearizedKahlerTrajectory (J : SmoothAlmostComplexStructure I M) (E : M → ℝ) (x₀ : M)
    (y : ℝ → TangentSpace I x₀) : Prop :=
  ∀ t : ℝ, HasDerivAt y (J x₀ (hessianOperator I E x₀ (y t))) t
variable (I) in
theorem isLinearizedKahlerTrajectory_def (J : SmoothAlmostComplexStructure I M) (E : M → ℝ)
    (x₀ : M) (y : ℝ → TangentSpace I x₀) : IsLinearizedKahlerTrajectory I J E x₀ y ↔
      ∀ t : ℝ, HasDerivAt y (J x₀ (hessianOperator I E x₀ (y t))) t := Iff.rfl
variable (I) in
@[simp, grind =] theorem isLinearizedKahlerTrajectory_iff (J : SmoothAlmostComplexStructure I M)
    (E : M → ℝ) (x₀ : M) (y : ℝ → TangentSpace I x₀) : IsLinearizedKahlerTrajectory I J E x₀ y ↔
      ∀ t : ℝ, HasDerivAt y (J x₀ (hessianOperator I E x₀ (y t))) t := Iff.rfl
/-- Along any linearized Kähler trajectory, `\mathfrak{h}_{x_0}(y(t))` has derivative `0`. -/
theorem hasDerivAt_linearizedQuadraticHam {omegaForm : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M}
    (hcompat : ∀ x u v, ⟪u, v⟫_ℝ = omegaForm.eval₂ x u (J x v)) {E : M → ℝ} {x₀ : M}
    (hE : ContMDiffAt I 𝓘(ℝ) 2 E x₀) {y : ℝ → TangentSpace I x₀}
    (hy : IsLinearizedKahlerTrajectory I J E x₀ y) (t : ℝ) :
    HasDerivAt (fun s ↦ linearizedQuadraticHam I E x₀ (y s)) 0 t := by
  have hHy := (hessianOperator I E x₀).hasFDerivAt.comp_hasDerivAt t (hy t)
  have hinner := (hy t).inner ℝ hHy; dsimp only [Function.comp_def] at hinner
  have hsym1 : ⟪J x₀ (hessianOperator I E x₀ (y t)), hessianOperator I E x₀ (y t)⟫_ℝ = 0 :=
    inner_apply_left_eq_zero_of_compatible hcompat x₀ _
  have hsym2 : ⟪y t, hessianOperator I E x₀ (J x₀ (hessianOperator I E x₀ (y t)))⟫_ℝ = 0 := by
    rw [← hessianOperator_symm hE]; exact inner_apply_right_eq_zero_of_compatible hcompat x₀ _
  rw [hsym1, hsym2, add_zero] at hinner
  simpa [linearizedQuadraticHam] using hinner.const_mul (1 / 2 : ℝ)
/-- **Conservation of the Linearized Quadratic Hamiltonian**: `\mathfrak{h}_{x_0}(y(t))` is
constant along any linearized Kähler trajectory. -/
theorem linearizedQuadraticHam_conservation {omegaForm : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M}
    (hcompat : ∀ x u v, ⟪u, v⟫_ℝ = omegaForm.eval₂ x u (J x v)) {E : M → ℝ} {x₀ : M}
    (hE : ContMDiffAt I 𝓘(ℝ) 2 E x₀) {y : ℝ → TangentSpace I x₀}
    (hy : IsLinearizedKahlerTrajectory I J E x₀ y) (t : ℝ) :
    linearizedQuadraticHam I E x₀ (y t) = linearizedQuadraticHam I E x₀ (y 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_linearizedQuadraticHam hcompat hE hy s).differentiableAt)
    (fun s ↦ (hasDerivAt_linearizedQuadraticHam hcompat hE hy s).deriv) t 0
end LinearizedDynamics
end ManifoldKahler

/-! ### 3. Flat Space `ℂ^n` and Classical Hamilton Equations -/
section FlatEuclideanKahler
/-- The canonical symplectic real-bilinear form `(z, w) ↦ \mathrm{Im}\, \langle z, w \rangle`
on `ℂ^n`. -/
@[expose] def flatSymplecticBilin (n : ℕ) : LinearMap.BilinForm ℝ (EuclideanSpace ℂ (Fin n)) where
  toFun z :=
    { toFun := fun w ↦ RCLike.im ⟪z, w⟫_ℂ
      map_add' := fun w₁ w₂ ↦ by simp [inner_add_right, map_add]
      map_smul' := fun r w ↦ by
        have hr : (r : ℂ) • w = r • w := rfl
        simp only [RingHom.id_apply, smul_eq_mul, ← hr, inner_smul_right]
        exact Complex.im_ofReal_mul r ⟪z, w⟫_ℂ }
  map_add' z₁ z₂ := by ext w; simp [inner_add_left, map_add]
  map_smul' r z := by
    ext w; have hr : (r : ℂ) • z = r • z := rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← hr, inner_smul_left, Complex.conj_ofReal]
    exact Complex.im_ofReal_mul r ⟪z, w⟫_ℂ
/-- The canonical symplectic form `ω(z, z') = \mathrm{Im} ⟪z, z'⟫_ℂ` on `ℂ^n`. -/
@[expose] def flatSymplecticForm (n : ℕ) : SymplecticForm (EuclideanSpace ℂ (Fin n)) where
  toBilinForm := flatSymplecticBilin n
  isAlt z := inner_self_im (𝕜 := ℂ) z
  nondegenerate := by
    have hrefl : (flatSymplecticBilin n).IsRefl :=
      LinearMap.IsAlt.isRefl (fun z ↦ inner_self_im (𝕜 := ℂ) z)
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mpr fun z hz ↦ ?_
    have him : (Complex.I * ⟪z, z⟫_ℂ).im = 0 := by
      have h0 := hz (Complex.I • z)
      change RCLike.im ⟪z, Complex.I • z⟫_ℂ = 0 at h0
      simpa [inner_smul_right] using h0
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add] at him
    have hre : ‖z‖ ^ 2 = 0 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ)]; exact him
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre)
@[simp, grind =] theorem flatSymplecticForm_apply (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    flatSymplecticForm n z w = RCLike.im ⟪z, w⟫_ℂ := rfl
/-- The canonical almost complex structure `J z = i z` on `ℂ^n`. -/
@[expose] def flatAlmostComplex (n : ℕ) : AlmostComplexStructure (EuclideanSpace ℂ (Fin n)) :=
  AlmostComplexStructure.ofComplexModule (EuclideanSpace ℂ (Fin n))
@[simp, grind =] theorem flatAlmostComplex_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    flatAlmostComplex n z = Complex.I • z :=
  AlmostComplexStructure.ofComplexModule_apply (V := EuclideanSpace ℂ (Fin n)) z
/-- Compatibility of the canonical symplectic form and almost complex structure on `ℂ^n`. -/
theorem flatSymplecticForm_compatible (n : ℕ) :
    (flatSymplecticForm n).Compatible (flatAlmostComplex n) := by
  refine SymplecticForm.Compatible.of_tames ?_ ?_
  · rw [SymplecticForm.invariant_iff]; intro z w; simp [inner_smul_left, inner_smul_right]
  · intro z hz; simp only [flatSymplecticForm_apply, flatAlmostComplex_apply, inner_smul_right]
    change 0 < (Complex.I * ⟪z, z⟫_ℂ).im
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add]
    change 0 < RCLike.re ⟪z, z⟫_ℂ
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]; exact sq_pos_of_pos (norm_pos_iff.mpr hz)
private lemma complex_real_inner (a b : ℂ) : ⟪a, b⟫_ℝ = b.re * a.re + b.im * a.im := by
  change (b * starRingEnd ℂ a).re = b.re * a.re + b.im * a.im
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
theorem kahlerMetric_flat (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    kahlerMetric (flatSymplecticForm n) (flatAlmostComplex n) z w = ⟪z, w⟫_ℝ := by
  simp only [kahlerMetric_apply, flatSymplecticForm_apply, flatAlmostComplex_apply,
    inner_smul_right]
  change (Complex.I * ⟪z, w⟫_ℂ).im = ⟪z, w⟫_ℝ
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add,
    PiLp.inner_apply, Complex.re_sum, complex_real_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((w j * starRingEnd ℂ (z j))).re = _;
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
theorem kahlerHermitian_flat (n : ℕ) (z w : EuclideanSpace ℂ (Fin n)) :
    kahlerHermitian (flatSymplecticForm n) (flatAlmostComplex n) z w = ⟪z, w⟫_ℂ := by
  apply Complex.ext
  · simp only [kahlerHermitian_re, kahlerMetric_flat, PiLp.inner_apply, Complex.re_sum,
      complex_real_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = ((w j * starRingEnd ℂ (z j))).re;
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  · simp only [kahlerHermitian_im, flatSymplecticForm_apply]; rfl
/-- Continuous real-linear isomorphism `(q, p) ↦ q + i p` from `ℝ^n × ℝ^n` to `ℂ^n`. -/
@[expose] def realImagToComplex (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun qp ↦ WithLp.toLp 2 (fun j ↦ (qp.1 j : ℂ) + Complex.I * (qp.2 j : ℂ))
      map_add' := fun qp₁ qp₂ ↦ by
        ext j; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Complex.ofReal_add]; ring
      map_smul' := fun r qp ↦ by
        ext j; simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]; ring }
@[simp, grind =] theorem realImagToComplex_apply (n : ℕ) (q p : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : realImagToComplex n (q, p) j = (q j : ℂ) + Complex.I * (p j : ℂ) := rfl
/-- Continuous real-linear projection `z ↦ (\mathrm{Re}\, z, \mathrm{Im}\, z)` from `ℂ^n` to
`ℝ^n × ℝ^n`. -/
@[expose] def complexToRealImag (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (WithLp.toLp 2 (fun j ↦ (z j).re), WithLp.toLp 2 (fun j ↦ (z j).im))
      map_add' := fun z₁ z₂ ↦ by ext j <;> simp
      map_smul' := fun r z ↦ by ext j <;> simp [Complex.real_smul] }
theorem complexToRealImag_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    complexToRealImag n z =
      (WithLp.toLp 2 (fun j ↦ (z j).re), WithLp.toLp 2 (fun j ↦ (z j).im)) := rfl
@[simp] theorem realImagToComplex_complexToRealImag (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    realImagToComplex n (complexToRealImag n z) = z := by
  ext j; simp only [complexToRealImag_apply, realImagToComplex_apply]
  rw [mul_comm Complex.I]; exact Complex.re_add_im (z j)
@[simp] theorem complexToRealImag_realImagToComplex (n : ℕ)
    (qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    complexToRealImag n (realImagToComplex n qp) = qp := by
  rcases qp with ⟨q, p⟩
  ext j <;> simp [complexToRealImag_apply, realImagToComplex_apply]
theorem real_inner_realImagToComplex (n : ℕ) (q₁ p₁ q₂ p₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪realImagToComplex n (q₁, p₁), realImagToComplex n (q₂, p₂)⟫_ℝ = ⟪q₁, q₂⟫_ℝ + ⟪p₁, p₂⟫_ℝ := by
  simp only [PiLp.inner_apply, realImagToComplex_apply, real_inner_eq_re_inner,
    RCLike.inner_apply, conj_trivial, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring_nf; rw [Complex.I_sq];
    simp
theorem I_smul_realImagToComplex (n : ℕ) (q p : EuclideanSpace ℝ (Fin n)) :
    Complex.I • realImagToComplex n (q, p) = realImagToComplex n (-p, q) := by
  ext j; simp only [PiLp.smul_apply, smul_eq_mul, realImagToComplex_apply, PiLp.neg_apply,
    Complex.ofReal_neg]; ring_nf; rw [Complex.I_sq]; ring
/-- The classical Hamiltonian `H_{\mathrm{cl}}(q, p) = E(q + i p)` on `ℝ^n × ℝ^n`. -/
@[expose] def classicalHamiltonian {n : ℕ} (E : EuclideanSpace ℂ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) : ℝ := E (realImagToComplex n (q, p))
theorem classicalHamiltonian_def {n : ℕ} (E : EuclideanSpace ℂ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) :
    classicalHamiltonian E q p = E (realImagToComplex n (q, p)) := rfl
@[simp, grind =] theorem classicalHamiltonian_apply {n : ℕ} (E : EuclideanSpace ℂ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) :
    classicalHamiltonian E q p = E (realImagToComplex n (q, p)) := rfl
/-- The conjugate classical Hamiltonian `H_{\mathrm{cl}}^-(q, p) = E(q - i p)`. -/
@[expose] def classicalHamiltonianConj {n : ℕ} (E : EuclideanSpace ℂ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) : ℝ := E (realImagToComplex n (q, -p))
@[simp, grind =] theorem classicalHamiltonianConj_apply {n : ℕ}
    (E : EuclideanSpace ℂ (Fin n) → ℝ) (q p : EuclideanSpace ℝ (Fin n)) :
    classicalHamiltonianConj E q p = E (realImagToComplex n (q, -p)) := rfl
private lemma complexToRealImag_gradient {n : ℕ} (E : EuclideanSpace ℂ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) (hE : DifferentiableAt ℝ E (realImagToComplex n (q, p))) :
    complexToRealImag n (gradient E (realImagToComplex n (q, p))) =
      (gradient (fun q' ↦ classicalHamiltonian E q' p) q,
       gradient (fun p' ↦ classicalHamiltonian E q p') p) := by
  set g := gradient E (realImagToComplex n (q, p))
  obtain ⟨u, v, huv⟩ : ∃ u v, complexToRealImag n g = (u, v) := ⟨_, _, rfl⟩
  have hfg : HasFDerivAt E (InnerProductSpace.toDual ℝ _ (realImagToComplex n (u, v)))
      (realImagToComplex n (q, p)) := by
    rw [← huv, realImagToComplex_complexToRealImag]; exact hE.hasGradientAt.hasFDerivAt
  have hgq : HasGradientAt (fun q' ↦ classicalHamiltonian E q' p) u q := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hfg.comp q ((realImagToComplex n).hasFDerivAt.comp q
      ((hasFDerivAt_id q).prodMk (hasFDerivAt_const p q)))).congr_fderiv ?_
    ext δq; simp [InnerProductSpace.toDual_apply_apply, real_inner_realImagToComplex]
  have hgp : HasGradientAt (fun p' ↦ classicalHamiltonian E q p') v p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hfg.comp p ((realImagToComplex n).hasFDerivAt.comp p
      ((hasFDerivAt_const q p).prodMk (hasFDerivAt_id p)))).congr_fderiv ?_
    ext δp; simp [InnerProductSpace.toDual_apply_apply, real_inner_realImagToComplex]
  rw [huv, hgq.gradient, hgp.gradient]
/-- **Flat-Space Kähler Dynamics vs. Classical Hamilton Equations**: under `z = q + i p` and
`J z = i z`, `dz/dt = i \mathrm{grad}\, E(z)` is equivalent to
`dq/dt = -\mathrm{grad}_p H_{\mathrm{cl}}(q, p)` and
`dp/dt = +\mathrm{grad}_q H_{\mathrm{cl}}(q, p)`. -/
theorem euclidean_kahler_dynamics_iff_hamilton {n : ℕ} (E : EuclideanSpace ℂ (Fin n) → ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hE : DifferentiableAt ℝ E (realImagToComplex n (q t, p t))) :
    HasDerivAt (fun s ↦ realImagToComplex n (q s, p s))
        (Complex.I • gradient E (realImagToComplex n (q t, p t))) t ↔
      HasDerivAt q (-gradient (fun p' ↦ classicalHamiltonian E (q t) p') (p t)) t ∧
        HasDerivAt p (gradient (fun q' ↦ classicalHamiltonian E q' (p t)) (q t)) t := by
  set g := gradient E (realImagToComplex n (q t, p t))
  set u := gradient (fun q' ↦ classicalHamiltonian E q' (p t)) (q t)
  set v := gradient (fun p' ↦ classicalHamiltonian E (q t) p') (p t)
  have hg_eq : g = realImagToComplex n (u, v) := by
    rw [← complexToRealImag_gradient E (q t) (p t) hE, realImagToComplex_complexToRealImag]
  rw [show Complex.I • g = realImagToComplex n (-v, u) by rw [hg_eq, I_smul_realImagToComplex]]
  refine ⟨fun hz ↦ ?_, fun ⟨hq, hp⟩ ↦ (realImagToComplex n).hasFDerivAt.comp_hasDerivAt t
    (hq.prodMk hp)⟩
  have hcomp := (complexToRealImag n).hasFDerivAt.comp_hasDerivAt t hz
  simp only [Function.comp_def, complexToRealImag_realImagToComplex] at hcomp
  exact ⟨hcomp.fst, hcomp.snd⟩
/-- **Conjugate Decomposition Hamilton Equations**: under `z = q - i p` and `J z = i z`,
`dz/dt = i \mathrm{grad}\, E(z)` is equivalent to
`dq/dt = +\mathrm{grad}_p H_{\mathrm{cl}}^-(q, p)` and
`dp/dt = -\mathrm{grad}_q H_{\mathrm{cl}}^-(q, p)`. -/
theorem euclidean_kahler_dynamics_conj_iff_hamilton {n : ℕ} (E : EuclideanSpace ℂ (Fin n) → ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hE : DifferentiableAt ℝ E (realImagToComplex n (q t, -p t))) :
    HasDerivAt (fun s ↦ realImagToComplex n (q s, -p s))
        (Complex.I • gradient E (realImagToComplex n (q t, -p t))) t ↔
      HasDerivAt q (gradient (fun p' ↦ classicalHamiltonianConj E (q t) p') (p t)) t ∧
        HasDerivAt p (-gradient (fun q' ↦ classicalHamiltonianConj E q' (p t)) (q t)) t := by
  have hmain := euclidean_kahler_dynamics_iff_hamilton E q (-p) t hE
  have hgrad_p : -gradient (fun p' ↦ classicalHamiltonian E (q t) p') ((-p) t) =
      gradient (fun p' ↦ classicalHamiltonianConj E (q t) p') (p t) := by
    have hdiff : DifferentiableAt ℝ (fun p' ↦ classicalHamiltonian E (q t) p') (-p t) :=
      hE.comp (-p t) ((realImagToComplex n).differentiableAt.comp (-p t)
        ((differentiableAt_const (q t)).prodMk differentiableAt_id))
    refine HasGradientAt.gradient ?_ |>.symm
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hdiff.hasGradientAt.hasFDerivAt.comp (p t) (hasFDerivAt_id (p t)).neg).congr_fderiv ?_
    ext δp; simp
  rw [hgrad_p] at hmain
  exact hmain.trans (and_congr Iff.rfl ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩)
/-- **Erratum Counterexample for Eq. (`eq:classical_HD`)**: on `ℂ^1` with
`E(z) = \frac{1}{2} \|z\|^2`, `J z = i z`, and `z(t) = \cos t + i \sin t = e^{it}`, `z(t)` is a
Kähler trajectory for all `t`, satisfies `dq/dt = -\mathrm{grad}_p H_{\mathrm{cl}}` at
`t = \pi/2`, and violates `dq/dt = +\mathrm{grad}_p H_{\mathrm{cl}}` at `t = \pi/2` (`-1 ≠ 1`). -/
theorem errata_classical_HD_sign_counterexample :
    let E : EuclideanSpace ℂ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let q : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.cos t)
    let p : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.sin t)
    let z : ℝ → EuclideanSpace ℂ (Fin 1) := fun t ↦ realImagToComplex 1 (q t, p t)
    (∀ t : ℝ, HasDerivAt z (Complex.I • gradient E (z t)) t) ∧
      HasDerivAt q (-gradient (fun p' ↦ classicalHamiltonian E (q (Real.pi / 2)) p')
        (p (Real.pi / 2))) (Real.pi / 2) ∧
      ¬ HasDerivAt q (gradient (fun p' ↦ classicalHamiltonian E (q (Real.pi / 2)) p')
        (p (Real.pi / 2))) (Real.pi / 2) := by
  intro E q p z
  have hgradE : ∀ w : EuclideanSpace ℂ (Fin 1), gradient E w = w := fun w ↦ by
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
      (((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_))
    ext δw; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]; ring
  let toEuc := (WithLp.linearEquiv 2 ℝ (Fin 1 →
    ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hq : ∀ t, HasDerivAt q (WithLp.toLp 2 (fun _ ↦ -Real.sin t)) t :=
    fun t ↦ toEuc.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun _ ↦ Real.hasDerivAt_cos t)
  have hp : ∀ t, HasDerivAt p (WithLp.toLp 2 (fun _ ↦ Real.cos t)) t :=
    fun t ↦ toEuc.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun _ ↦ Real.hasDerivAt_sin t)
  have hz : ∀ t, HasDerivAt z (Complex.I • gradient E (z t)) t := fun t ↦ by
    rw [hgradE (z t)]
    refine ((realImagToComplex 1).hasFDerivAt.comp_hasDerivAt t ((hq t).prodMk (hp t))).congr_deriv
      ?_
    ext j; simp only [realImagToComplex_apply, PiLp.smul_apply, smul_eq_mul, z, q, p,
      Complex.ofReal_neg]; ring_nf; rw [Complex.I_sq]; ring
  have hEd : Differentiable ℝ E := (differentiable_id.norm_sq ℝ).const_mul (1 / 2 : ℝ)
  have hham := (euclidean_kahler_dynamics_iff_hamilton E q p (Real.pi / 2) (hEd _)).mp (hz (Real.pi
    / 2))
  refine ⟨hz, hham.1, fun hplus ↦ ?_⟩
  have heq := hham.1.unique hplus
  have hgp : gradient (fun p' ↦ classicalHamiltonian E (q (Real.pi / 2)) p') (p (Real.pi / 2)) =
      p (Real.pi / 2) := by
    have hc := complexToRealImag_gradient E (q (Real.pi / 2)) (p (Real.pi / 2)) (hEd _)
    rw [hgradE, complexToRealImag_realImagToComplex] at hc; exact (Prod.ext_iff.mp hc).2.symm
  rw [hgp] at heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  simp only [PiLp.neg_apply, p] at h0
  change -Real.sin (Real.pi / 2) = Real.sin (Real.pi / 2) at h0
  rw [Real.sin_pi_div_two] at h0; linarith
end FlatEuclideanKahler
end Papers.arxiv_2506_16420
