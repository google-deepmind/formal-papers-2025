module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin J. Zhang, Siting Liu, Stanley J.
   Osher, Markos A. Katsoulakis, "Probabilistic operator learning: generative modeling and
   uncertainty quantification for foundation models of differential equations", arXiv:2509.05186
   (v2), https://arxiv.org/abs/2509.05186v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Random Differential Equations Formalism for Probabilistic Operator Learning

This module formalizes the random differential equations (RDE) framework from Section 2 of
Zhang, Liu, Osher, and Katsoulakis, *Probabilistic operator learning: generative modeling and
uncertainty quantification for foundation models of differential equations* (`arXiv:2509.05186v2`),
under standard Lean axioms.

The random differential equations framework defines the data-generating probability measures on
function spaces and finite-horizon discretizations underlying probabilistic operator learning:
1. **General random evolution equations**: initial-boundary value problems on Banach spaces $V$
   and $W$ driven by a random evolution operator $\mathcal{A}$, boundary operator $\mathcal{B}$,
   random source term $F$, random boundary data $G$, and random initial condition $u_0$, together
   with almost-sure satisfaction, trajectory congruence, uniqueness when the operator agrees along
   trajectories, and linear superposition.
2. **Random ordinary differential equations**: reduction of random ODEs $\dot{u} = a(t, u, \omega)$
   to general random evolution equations with trivial boundary space, the deterministic one-step
   Markov transition kernel $\mathcal{K}(\mathrm{d}u_{n+1} \mid u_n, a) = \delta_{\Phi(a, u_n)}$,
   the discrete-time trajectory map and joint probability measure $\mathbb{Q}^N$ factored over
   independent parameter and initial-condition marginals $\mathcal{Q}_a \otimes \mathcal{Q}_0$,
   and the exact closed-form trajectory for the affine-linear random ODE family.
3. **Random boundary value problems**: abstract boundary value problem satisfaction, the
   one-dimensional reaction-diffusion boundary value problem on $[0, 1]$ with Dirichlet boundary
   conditions, explicit quadratic and affine solutions, and the three-point central-difference
   stencil residual, node solver, quadratic exactness, and conditional Dirac stencil kernel.
4. **Random conservation law PDEs**: one-dimensional conservation laws with cubic polynomial flux
   $f(u, \omega) = a(\omega) u^3 + b(\omega) u^2 + c(\omega) u$, flux derivatives and spatial chain
   rule, traveling-wave and spatially homogeneous solutions.

## Main declarations

* `Papers.arxiv_2509_05186.IsRandomEvolutionSol`: realization-wise solution predicate for the
  general random initial-boundary value evolution equation on $[0, T]$.
* `Papers.arxiv_2509_05186.IsAERandomEvolutionSol`: almost-sure solution predicate with respect
  to a probability measure $\mathbb{P}$ on $\Omega$.
* `Papers.arxiv_2509_05186.IsRandomEvolutionSol.unique_of_operator_eq`: uniqueness on $[0, T]$
  of solutions along which the evolution operator $\mathcal{A}$ agrees.
* `Papers.arxiv_2509_05186.IsRandomODESol`: realization-wise solution predicate for a random ODE
  $\frac{\mathrm{d}}{\mathrm{d}t} u(t, \omega) = a(t, u(t, \omega), \omega)$ on $[0, T]$.
* `Papers.arxiv_2509_05186.isRandomODESol_iff_isRandomEvolutionSol`: equivalence between random
  ODE solutions and general random evolution solutions with trivial boundary space `Unit` and
  $\mathcal{A}[t, u, \omega] = -a(t, u, \omega)$.
* `Papers.arxiv_2509_05186.odeStepKernel`, `odeDiscreteTrajectory`, `odeFiniteTrajectory`,
  `odeDiscreteJointMeasure`: deterministic Dirac transition kernel, discrete-time trajectories,
  and the finite-horizon joint distribution $\mathbb{Q}^N$ with its marginal and Markov-step laws.
* `Papers.arxiv_2509_05186.example1VectorField`, `example1ConstSol`,
  `isRandomODESol_example1ConstSol`: vector field and exact closed-form solution for the linear
  random ODE example.
* `Papers.arxiv_2509_05186.IsRandomBVPSol`, `reactionDiffusionOp`, `dirichletBoundaryOp`,
  `IsReactionDiffusionBVPSol`, `centralDiffReactionDiffusionStencil`,
  `centralDiffStencilNodeSol`, `centralDiffStencilMeasure`: abstract random BVP predicate,
  reaction-diffusion operator on $[0, 1]$, central-difference stencil residual, node solution,
  and deterministic Dirac kernel.
* `Papers.arxiv_2509_05186.cubicConservationFlux`, `hasDerivAt_cubicConservationFlux`,
  `hasDerivAt_comp_cubicConservationFlux`, `IsCubicConservationLawSol`,
  `isCubicConservationLawSol_travelingWave`: cubic conservation-law flux, chain rule, and
  traveling-wave solutions.

## Source correspondence

* Section 2, Subsection 2.1 (`\label{sec:rdes}`, lines 157–178):
  `IsRandomEvolutionSol`, `IsAERandomEvolutionSol`, `IsRandomEvolutionSol.unique_of_operator_eq`,
  `IsRandomEvolutionSol.linear_combination`.
* Section 2, Subsection 2.2 (`\label{sec:randomode}`, eq. (192), lines 180–215):
  `IsRandomODESol`, `isRandomODESol_iff_isRandomEvolutionSol`, `odeStepKernel`,
  `odeDiscreteTrajectory`, `odeFiniteTrajectory`, `odeDiscreteJointMeasure`,
  `example1VectorField`, `example1ConstSol`, `isRandomODESol_example1ConstSol`.
* Section 2, Subsection 2.3 (eq. (220), eqs. (235)–(239),
  lines 217–243):
  `IsRandomBVPSol`, `reactionDiffusionOp`, `dirichletBoundaryOp`, `IsReactionDiffusionBVPSol`,
  `isReactionDiffusionBVPSol_iff_isRandomBVPSol`, `centralDiffReactionDiffusionStencil`,
  `centralDiffStencilNodeSol`, `centralDiffStencilMeasure`.
* Section 2, Subsection 2.4 (eq. (249), Example 3, eqs. (259)–(262), lines 246–266):
  `cubicConservationFlux`, `hasDerivAt_cubicConservationFlux`,
  `hasDerivAt_comp_cubicConservationFlux`, `IsCubicConservationLawSol`,
  `isCubicConservationLawSol_travelingWave`.
-/

public section

namespace Papers.arxiv_2509_05186

open MeasureTheory ProbabilityTheory Set

/-! ### Subsection 2.1: General Random Differential Equations -/

/-- Realization-wise solution predicate for a random initial-boundary value evolution equation
$\partial_t u(t, \omega) + \mathcal{A}[t, u(t, \omega), \omega] = F(t, \omega)$ on $[0, T]$ with
boundary condition $\mathcal{B}[u(t, \omega), \omega] = G(\omega)$ and initial condition
$u(0, \omega) = u_0(\omega)$. -/
def IsRandomEvolutionSol {Ω V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℝ → V → Ω → V) (B : V → Ω → W) (F : ℝ → Ω → V) (G : Ω → W) (u₀ : Ω → V)
    (T : ℝ) (u : ℝ → Ω → V) (ω : Ω) : Prop :=
  0 ≤ T ∧ u 0 ω = u₀ ω ∧ (∀ t ∈ Set.Icc 0 T, B (u t ω) ω = G ω) ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ u s ω) (F t ω - A t (u t ω) ω) (Set.Icc 0 T) t

theorem isRandomEvolutionSol_def {Ω V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℝ → V → Ω → V) (B : V → Ω → W) (F : ℝ → Ω → V) (G : Ω → W) (u₀ : Ω → V)
    (T : ℝ) (u : ℝ → Ω → V) (ω : Ω) :
    IsRandomEvolutionSol A B F G u₀ T u ω =
      (0 ≤ T ∧ u 0 ω = u₀ ω ∧ (∀ t ∈ Set.Icc 0 T, B (u t ω) ω = G ω) ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun s ↦ u s ω) (F t ω - A t (u t ω) ω) (Set.Icc 0 T) t) := by
  rfl

@[simp, grind =]
theorem isRandomEvolutionSol_iff {Ω V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℝ → V → Ω → V) (B : V → Ω → W) (F : ℝ → Ω → V) (G : Ω → W) (u₀ : Ω → V)
    (T : ℝ) (u : ℝ → Ω → V) (ω : Ω) :
    IsRandomEvolutionSol A B F G u₀ T u ω ↔
      0 ≤ T ∧ u 0 ω = u₀ ω ∧ (∀ t ∈ Set.Icc 0 T, B (u t ω) ω = G ω) ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun s ↦ u s ω) (F t ω - A t (u t ω) ω) (Set.Icc 0 T) t := by
  rfl

/-- A realization-wise solution of a random evolution equation has a nonnegative time horizon
$T \ge 0$. -/
theorem IsRandomEvolutionSol.nonneg_horizon {Ω V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V → Ω → V} {B : V → Ω → W} {F : ℝ → Ω → V} {G : Ω → W} {u₀ : Ω → V}
    {T : ℝ} {u : ℝ → Ω → V} {ω : Ω}
    (h : IsRandomEvolutionSol A B F G u₀ T u ω) : 0 ≤ T :=
  h.1

/-- A realization-wise solution of a random evolution equation satisfies the initial condition
$u(0, \omega) = u_0(\omega)$. -/
theorem IsRandomEvolutionSol.init_eq {Ω V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V → Ω → V} {B : V → Ω → W} {F : ℝ → Ω → V} {G : Ω → W} {u₀ : Ω → V}
    {T : ℝ} {u : ℝ → Ω → V} {ω : Ω}
    (h : IsRandomEvolutionSol A B F G u₀ T u ω) : u 0 ω = u₀ ω :=
  h.2.1

/-- A realization-wise solution of a random evolution equation satisfies the boundary condition
$\mathcal{B}[u(t, \omega), \omega] = G(\omega)$ for all $t \in [0, T]$. -/
theorem IsRandomEvolutionSol.boundary_eq {Ω V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V → Ω → V} {B : V → Ω → W} {F : ℝ → Ω → V} {G : Ω → W} {u₀ : Ω → V}
    {T : ℝ} {u : ℝ → Ω → V} {ω : Ω}
    (h : IsRandomEvolutionSol A B F G u₀ T u ω) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    B (u t ω) ω = G ω :=
  h.2.2.1 t ht

/-- A realization-wise solution of a random evolution equation has time derivative
$F(t, \omega) - \mathcal{A}[t, u(t, \omega), \omega]$ within $[0, T]$ at every $t \in [0, T]$. -/
theorem IsRandomEvolutionSol.hasDerivWithinAt {Ω V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V → Ω → V} {B : V → Ω → W} {F : ℝ → Ω → V} {G : Ω → W} {u₀ : Ω → V}
    {T : ℝ} {u : ℝ → Ω → V} {ω : Ω}
    (h : IsRandomEvolutionSol A B F G u₀ T u ω) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ u s ω) (F t ω - A t (u t ω) ω) (Set.Icc 0 T) t :=
  h.2.2.2 t ht

/-- Every realization-wise solution of a random evolution equation is continuous on $[0, T]$. -/
theorem IsRandomEvolutionSol.continuousOn {Ω V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V → Ω → V} {B : V → Ω → W} {F : ℝ → Ω → V} {G : Ω → W} {u₀ : Ω → V}
    {T : ℝ} {u : ℝ → Ω → V} {ω : Ω}
    (h : IsRandomEvolutionSol A B F G u₀ T u ω) :
    ContinuousOn (fun s ↦ u s ω) (Set.Icc 0 T) :=
  fun _ ht ↦ (h.hasDerivWithinAt ht).continuousWithinAt

/-- Almost-sure solution predicate for a random initial-boundary value evolution equation on
$(\Omega, \mathcal{F}, \mathbb{P})$. -/
def IsAERandomEvolutionSol {Ω V W : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Measure Ω) (A : ℝ → V → Ω → V) (B : V → Ω → W) (F : ℝ → Ω → V) (G : Ω → W)
    (u₀ : Ω → V) (T : ℝ) (u : ℝ → Ω → V) : Prop :=
  ∀ᵐ ω ∂P, IsRandomEvolutionSol A B F G u₀ T u ω

theorem isAERandomEvolutionSol_def {Ω V W : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Measure Ω) (A : ℝ → V → Ω → V) (B : V → Ω → W) (F : ℝ → Ω → V) (G : Ω → W)
    (u₀ : Ω → V) (T : ℝ) (u : ℝ → Ω → V) :
    IsAERandomEvolutionSol P A B F G u₀ T u =
      (∀ᵐ ω ∂P, IsRandomEvolutionSol A B F G u₀ T u ω) := by
  rfl

@[simp, grind =]
theorem isAERandomEvolutionSol_iff {Ω V W : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Measure Ω) (A : ℝ → V → Ω → V) (B : V → Ω → W) (F : ℝ → Ω → V) (G : Ω → W)
    (u₀ : Ω → V) (T : ℝ) (u : ℝ → Ω → V) :
    IsAERandomEvolutionSol P A B F G u₀ T u ↔
      ∀ᵐ ω ∂P, IsRandomEvolutionSol A B F G u₀ T u ω := by
  rfl

/-- Pointwise realization-wise satisfaction across all $\omega \in \Omega$ implies almost-sure
satisfaction under any measure $\mathbb{P}$. -/
theorem IsAERandomEvolutionSol.of_forall {Ω V W : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Measure Ω) {A : ℝ → V → Ω → V} {B : V → Ω → W} {F : ℝ → Ω → V} {G : Ω → W}
    {u₀ : Ω → V} {T : ℝ} {u : ℝ → Ω → V}
    (h : ∀ ω, IsRandomEvolutionSol A B F G u₀ T u ω) :
    IsAERandomEvolutionSol P A B F G u₀ T u :=
  Filter.Eventually.of_forall h

/-- Deterministic coupling congruence: if two operators, boundary conditions, sources, and data
agree along a trajectory on $[0, T]$ at realization $\omega$, they have identical solution
predicates. -/
theorem IsRandomEvolutionSol.congr_data {Ω V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A₁ A₂ : ℝ → V → Ω → V} {B₁ B₂ : V → Ω → W} {F₁ F₂ : ℝ → Ω → V}
    {G₁ G₂ : Ω → W} {u₀₁ u₀₂ : Ω → V} {T : ℝ} {u : ℝ → Ω → V} {ω : Ω}
    (hA : ∀ t ∈ Set.Icc 0 T, A₁ t (u t ω) ω = A₂ t (u t ω) ω)
    (hB : ∀ t ∈ Set.Icc 0 T, B₁ (u t ω) ω = B₂ (u t ω) ω)
    (hF : ∀ t ∈ Set.Icc 0 T, F₁ t ω = F₂ t ω)
    (hG : G₁ ω = G₂ ω) (hu₀ : u₀₁ ω = u₀₂ ω) :
    IsRandomEvolutionSol A₁ B₁ F₁ G₁ u₀₁ T u ω ↔
      IsRandomEvolutionSol A₂ B₂ F₂ G₂ u₀₂ T u ω := by
  refine ⟨fun ⟨hT, h0, hBv, hD⟩ ↦ ⟨hT, ?_, ?_, ?_⟩,
    fun ⟨hT, h0, hBv, hD⟩ ↦ ⟨hT, ?_, ?_, ?_⟩⟩
  · rw [← hu₀, h0]
  · intro t ht
    rw [← hB t ht, hBv t ht, hG]
  · intro t ht
    rw [← hF t ht, ← hA t ht]
    exact hD t ht
  · rw [hu₀, h0]
  · intro t ht
    rw [hB t ht, hBv t ht, ← hG]
  · intro t ht
    rw [hF t ht, hA t ht]
    exact hD t ht

/-- Deterministic trajectory uniqueness on $[0, T]$: if two solutions $u_1$ and $u_2$ satisfy the
random evolution equation at realization $\omega$ with the same source $F$ and initial data $u_0$,
and the evolution operator takes equal values $\mathcal{A}[t, u_1(t, \omega), \omega] =
\mathcal{A}[t, u_2(t, \omega), \omega]$ along $[0, T]$, then $u_1(t, \omega) = u_2(t, \omega)$ for
all $t \in [0, T]$. -/
theorem IsRandomEvolutionSol.unique_of_operator_eq {Ω V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V → Ω → V} {B : V → Ω → W} {F : ℝ → Ω → V} {G : Ω → W} {u₀ : Ω → V}
    {T : ℝ} {u₁ u₂ : ℝ → Ω → V} {ω : Ω}
    (h₁ : IsRandomEvolutionSol A B F G u₀ T u₁ ω)
    (h₂ : IsRandomEvolutionSol A B F G u₀ T u₂ ω)
    (hA : ∀ t ∈ Set.Icc 0 T, A t (u₁ t ω) ω = A t (u₂ t ω) ω) :
    ∀ t ∈ Set.Icc 0 T, u₁ t ω = u₂ t ω := by
  intro t ht
  have hdiff_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ u₁ r ω - u₂ r ω) 0 (Set.Icc 0 T) s := by
    intro s hs
    have hsub := (h₁.hasDerivWithinAt hs).sub (h₂.hasDerivWithinAt hs)
    rw [hA s hs, sub_self] at hsub
    exact hsub
  have hle := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun _ ↦ (0 : V)) hdiff_deriv (fun _ _ ↦ norm_zero.le) t ht
  rw [h₁.init_eq, h₂.init_eq, sub_self, sub_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Linear superposition principle for random evolution equations: if
$\mathcal{A}(t, \cdot, \omega)$ and $\mathcal{B}(\cdot, \omega)$ are linear maps on $V$, then any
linear combination $c_1 u_1 + c_2 u_2$ of solutions for data $(F_1, G_1, u_{0,1})$ and
$(F_2, G_2, u_{0,2})$ solves the random evolution equation for
$(c_1 F_1 + c_2 F_2, c_1 G_1 + c_2 G_2, c_1 u_{0,1} + c_2 u_{0,2})$. -/
theorem IsRandomEvolutionSol.linear_combination {Ω V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup W] [Module ℝ W]
    (A : ℝ → Ω → V →ₗ[ℝ] V) (B : Ω → V →ₗ[ℝ] W)
    {F₁ F₂ : ℝ → Ω → V} {G₁ G₂ : Ω → W} {u₀₁ u₀₂ : Ω → V}
    {T : ℝ} {u₁ u₂ : ℝ → Ω → V} {ω : Ω} (c₁ c₂ : ℝ)
    (h₁ : IsRandomEvolutionSol (fun t v ω' ↦ A t ω' v) (fun v ω' ↦ B ω' v) F₁ G₁ u₀₁ T u₁ ω)
    (h₂ : IsRandomEvolutionSol (fun t v ω' ↦ A t ω' v) (fun v ω' ↦ B ω' v) F₂ G₂ u₀₂ T u₂ ω) :
    IsRandomEvolutionSol (fun t v ω' ↦ A t ω' v) (fun v ω' ↦ B ω' v)
      (fun t ω' ↦ c₁ • F₁ t ω' + c₂ • F₂ t ω')
      (fun ω' ↦ c₁ • G₁ ω' + c₂ • G₂ ω')
      (fun ω' ↦ c₁ • u₀₁ ω' + c₂ • u₀₂ ω')
      T (fun t ω' ↦ c₁ • u₁ t ω' + c₂ • u₂ t ω') ω := by
  refine ⟨h₁.nonneg_horizon, ?_, ?_, ?_⟩
  · dsimp only
    rw [h₁.init_eq, h₂.init_eq]
  · intro t ht
    dsimp only
    rw [map_add, map_smul, map_smul, h₁.boundary_eq ht, h₂.boundary_eq ht]
  · intro t ht
    have hd₁ := (h₁.hasDerivWithinAt ht).const_smul c₁
    have hd₂ := (h₂.hasDerivWithinAt ht).const_smul c₂
    refine (hd₁.add hd₂).congr_deriv ?_
    dsimp only
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    abel

/-! ### Subsection 2.2: Random ODEs, Discrete-Time Markov Kernels, and Example 1 -/

/-- Realization-wise solution predicate for a random ordinary differential equation
$\frac{\mathrm{d}}{\mathrm{d}t} u(t, \omega) = a(t, u(t, \omega), \omega)$ on $[0, T]$ with initial
condition $u(0, \omega) = u_0(\omega)$. -/
def IsRandomODESol {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ → V → Ω → V) (u₀ : Ω → V) (T : ℝ) (u : ℝ → Ω → V) (ω : Ω) : Prop :=
  0 ≤ T ∧ u 0 ω = u₀ ω ∧
    ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ u s ω) (a t (u t ω) ω) (Set.Icc 0 T) t

theorem isRandomODESol_def {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ → V → Ω → V) (u₀ : Ω → V) (T : ℝ) (u : ℝ → Ω → V) (ω : Ω) :
    IsRandomODESol a u₀ T u ω =
      (0 ≤ T ∧ u 0 ω = u₀ ω ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ u s ω) (a t (u t ω) ω) (Set.Icc 0 T) t) := by
  rfl

@[simp, grind =]
theorem isRandomODESol_iff {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ → V → Ω → V) (u₀ : Ω → V) (T : ℝ) (u : ℝ → Ω → V) (ω : Ω) :
    IsRandomODESol a u₀ T u ω ↔
      0 ≤ T ∧ u 0 ω = u₀ ω ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ u s ω) (a t (u t ω) ω) (Set.Icc 0 T) t := by
  rfl

/-- Almost-sure solution predicate for a random ordinary differential equation with respect to a
measure $\mathbb{P}$ on $\Omega$. -/
def IsAERandomODESol {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Measure Ω) (a : ℝ → V → Ω → V) (u₀ : Ω → V) (T : ℝ) (u : ℝ → Ω → V) : Prop :=
  ∀ᵐ ω ∂P, IsRandomODESol a u₀ T u ω

theorem isAERandomODESol_def {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Measure Ω) (a : ℝ → V → Ω → V) (u₀ : Ω → V) (T : ℝ) (u : ℝ → Ω → V) :
    IsAERandomODESol P a u₀ T u = (∀ᵐ ω ∂P, IsRandomODESol a u₀ T u ω) := by
  rfl

@[simp, grind =]
theorem isAERandomODESol_iff {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Measure Ω) (a : ℝ → V → Ω → V) (u₀ : Ω → V) (T : ℝ) (u : ℝ → Ω → V) :
    IsAERandomODESol P a u₀ T u ↔ ∀ᵐ ω ∂P, IsRandomODESol a u₀ T u ω := by
  rfl

/-- A random ODE with vector field $a(t, u, \omega)$ is equivalent to a general random evolution
equation with trivial boundary space `Unit`, evolution operator
$\mathcal{A}[t, u, \omega] = -a(t, u, \omega)$, zero source term $F = 0$, and trivial boundary
operators $\mathcal{B} = ()$ and $G = ()$. -/
theorem isRandomODESol_iff_isRandomEvolutionSol {Ω V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ → V → Ω → V) (u₀ : Ω → V) (T : ℝ) (u : ℝ → Ω → V) (ω : Ω) :
    IsRandomODESol a u₀ T u ω ↔
      IsRandomEvolutionSol (W := Unit) (fun t v ω' ↦ -a t v ω') (fun _ _ ↦ ())
        (fun _ _ ↦ 0) (fun _ ↦ ()) u₀ T u ω := by
  simp [IsRandomODESol, IsRandomEvolutionSol]

/-- Almost-sure equivalence between random ODE solutions and general random evolution solutions
with trivial boundary conditions and negated vector field operator. -/
theorem isAERandomODESol_iff_isAERandomEvolutionSol {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Measure Ω) (a : ℝ → V → Ω → V) (u₀ : Ω → V) (T : ℝ) (u : ℝ → Ω → V) :
    IsAERandomODESol P a u₀ T u ↔
      IsAERandomEvolutionSol (W := Unit) P (fun t v ω' ↦ -a t v ω') (fun _ _ ↦ ())
        (fun _ _ ↦ 0) (fun _ ↦ ()) u₀ T u := by
  simp only [IsAERandomODESol, IsAERandomEvolutionSol, isRandomODESol_iff_isRandomEvolutionSol]

/-- Deterministic one-step transition probability kernel
$\mathcal{K}(\mathrm{d}u_{n+1} \mid a, u_n) = \delta_{\Phi(a, u_n)}$ associated with a measurable
forward step operator $\Phi : A \times V \to V$. -/
noncomputable def odeStepKernel {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    (Φ : A × V → V) (hΦ : Measurable Φ) : Kernel (A × V) V :=
  Kernel.deterministic Φ hΦ

theorem odeStepKernel_def {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    (Φ : A × V → V) (hΦ : Measurable Φ) :
    odeStepKernel Φ hΦ = Kernel.deterministic Φ hΦ := by
  rfl

@[simp, grind =]
theorem odeStepKernel_apply {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    (Φ : A × V → V) (hΦ : Measurable Φ) (p : A × V) :
    odeStepKernel Φ hΦ p = Measure.dirac (Φ p) := by
  rw [odeStepKernel, Kernel.deterministic_apply]

/-- The deterministic one-step ODE transition kernel $\mathcal{K}(\mathrm{d}u_{n+1} \mid a, u_n)$
is a Markov kernel. -/
instance isMarkovKernel_odeStepKernel {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    (Φ : A × V → V) (hΦ : Measurable Φ) : IsMarkovKernel (odeStepKernel Φ hΦ) := by
  unfold odeStepKernel
  infer_instance

/-- Discrete-time trajectory $n \mapsto u_n$ generated by iterating the one-step evolution map
$u \mapsto \Phi(a, u)$ from initial state $u_0$. -/
def odeDiscreteTrajectory {A V : Type*} (Φ : A × V → V) (a : A) (u₀ : V) : ℕ → V :=
  fun n ↦ (fun u ↦ Φ (a, u))^[n] u₀

theorem odeDiscreteTrajectory_def {A V : Type*} (Φ : A × V → V) (a : A) (u₀ : V) :
    odeDiscreteTrajectory Φ a u₀ = fun n ↦ (fun u ↦ Φ (a, u))^[n] u₀ := by
  rfl

@[simp, grind =]
theorem odeDiscreteTrajectory_zero {A V : Type*} (Φ : A × V → V) (a : A) (u₀ : V) :
    odeDiscreteTrajectory Φ a u₀ 0 = u₀ := by
  rfl

@[simp, grind =]
theorem odeDiscreteTrajectory_succ {A V : Type*} (Φ : A × V → V) (a : A) (u₀ : V) (n : ℕ) :
    odeDiscreteTrajectory Φ a u₀ (n + 1) = Φ (a, odeDiscreteTrajectory Φ a u₀ n) :=
  Function.iterate_succ_apply' (fun u ↦ Φ (a, u)) n u₀

/-- Measurability of the $n$-th discrete-time ODE state $(a, u_0) \mapsto u_n$ when the one-step
evolution map $\Phi$ is measurable. -/
theorem measurable_odeDiscreteTrajectory {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    {Φ : A × V → V} (hΦ : Measurable Φ) (n : ℕ) :
    Measurable (fun p : A × V ↦ odeDiscreteTrajectory Φ p.1 p.2 n) := by
  induction n with
  | zero =>
    simpa [odeDiscreteTrajectory] using measurable_snd
  | succ k ih =>
    simp only [odeDiscreteTrajectory_succ]
    exact hΦ.comp (measurable_fst.prodMk ih)

/-- Finite-horizon discrete trajectory map $(a, u_0) \mapsto (u_0, u_1, \dots, u_N) \in V^{N+1}$. -/
def odeFiniteTrajectory {A V : Type*} (Φ : A × V → V) (N : ℕ) (p : A × V) :
    Fin (N + 1) → V :=
  fun i ↦ odeDiscreteTrajectory Φ p.1 p.2 i.1

theorem odeFiniteTrajectory_def {A V : Type*} (Φ : A × V → V) (N : ℕ) (p : A × V) :
    odeFiniteTrajectory Φ N p = fun i ↦ odeDiscreteTrajectory Φ p.1 p.2 i.1 := by
  rfl

@[simp, grind =]
theorem odeFiniteTrajectory_apply {A V : Type*} (Φ : A × V → V) (N : ℕ) (p : A × V)
    (i : Fin (N + 1)) :
    odeFiniteTrajectory Φ N p i = odeDiscreteTrajectory Φ p.1 p.2 i.1 := by
  rfl

@[grind =]
theorem odeFiniteTrajectory_zero {A V : Type*} (Φ : A × V → V) (N : ℕ) (p : A × V) :
    odeFiniteTrajectory Φ N p 0 = p.2 := by
  rfl

@[grind =]
theorem odeFiniteTrajectory_succ {A V : Type*} (Φ : A × V → V) (N : ℕ) (p : A × V)
    (i : Fin N) :
    odeFiniteTrajectory Φ N p i.succ =
      Φ (p.1, odeFiniteTrajectory Φ N p i.castSucc) := by
  simp [odeFiniteTrajectory, Fin.val_succ, Fin.val_castSucc]

/-- The finite-horizon discrete trajectory map $(a, u_0) \mapsto (u_0, \dots, u_N)$ is measurable
whenever the one-step map $\Phi$ is measurable. -/
theorem measurable_odeFiniteTrajectory {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    {Φ : A × V → V} (hΦ : Measurable Φ) (N : ℕ) :
    Measurable (odeFiniteTrajectory Φ N) :=
  measurable_pi_iff.mpr (fun i ↦ measurable_odeDiscreteTrajectory hΦ i.1)

/-- At every step $i \in \{0, \dots, N - 1\}$, the Dirac measure at the next trajectory state
$u_{i+1}$ coincides with the transition kernel $\mathcal{K}(\cdot \mid a, u_i)$. -/
theorem odeStepKernel_odeFiniteTrajectory {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    (Φ : A × V → V) (hΦ : Measurable Φ) (N : ℕ) (p : A × V) (i : Fin N) :
    odeStepKernel Φ hΦ (p.1, odeFiniteTrajectory Φ N p i.castSucc) =
      Measure.dirac (odeFiniteTrajectory Φ N p i.succ) := by
  rw [odeStepKernel_apply, odeFiniteTrajectory_succ]

/-- Discrete-time joint distribution
$\mathbb{Q}^N(\mathrm{d}a, \mathrm{d}u_0, \dots, \mathrm{d}u_N)$ on $A \times V^{N+1}$ induced by
independent marginal distributions $\mathcal{Q}_a$ on $A$ and $\mathcal{Q}_0$ on $V$ pushed forward
along the deterministic Markov recursion $u_{n+1} = \Phi(a, u_n)$. -/
noncomputable def odeDiscreteJointMeasure {A V : Type*}
    [MeasurableSpace A] [MeasurableSpace V]
    (Φ : A × V → V) (N : ℕ) (Q_a : Measure A) (Q_0 : Measure V) :
    Measure (A × (Fin (N + 1) → V)) :=
  (Q_a.prod Q_0).map (fun p ↦ (p.1, odeFiniteTrajectory Φ N p))

theorem odeDiscreteJointMeasure_def {A V : Type*}
    [MeasurableSpace A] [MeasurableSpace V]
    (Φ : A × V → V) (N : ℕ) (Q_a : Measure A) (Q_0 : Measure V) :
    odeDiscreteJointMeasure Φ N Q_a Q_0 =
      (Q_a.prod Q_0).map (fun p ↦ (p.1, odeFiniteTrajectory Φ N p)) := by
  rfl

/-- If $\mathcal{Q}_a$ and $\mathcal{Q}_0$ are probability measures and $\Phi$ is measurable, then
the discrete-time joint measure $\mathbb{Q}^N$ is a probability measure on $A \times V^{N+1}$. -/
theorem isProbabilityMeasure_odeDiscreteJointMeasure {A V : Type*}
    [MeasurableSpace A] [MeasurableSpace V]
    {Φ : A × V → V} (hΦ : Measurable Φ) (N : ℕ)
    (Q_a : Measure A) (Q_0 : Measure V)
    [IsProbabilityMeasure Q_a] [IsProbabilityMeasure Q_0] :
    IsProbabilityMeasure (odeDiscreteJointMeasure Φ N Q_a Q_0) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (measurable_odeFiniteTrajectory hΦ N)).aemeasurable).mpr inferInstance

/-- The parameter marginal of the discrete-time joint measure $\mathbb{Q}^N$ on $A$ is
$\mathcal{Q}_a$. -/
theorem odeDiscreteJointMeasure_map_fst {A V : Type*}
    [MeasurableSpace A] [MeasurableSpace V]
    {Φ : A × V → V} (hΦ : Measurable Φ) (N : ℕ)
    (Q_a : Measure A) (Q_0 : Measure V) [IsProbabilityMeasure Q_0] :
    (odeDiscreteJointMeasure Φ N Q_a Q_0).map Prod.fst = Q_a := by
  rw [odeDiscreteJointMeasure,
    Measure.map_map measurable_fst (measurable_fst.prodMk (measurable_odeFiniteTrajectory hΦ N))]
  change (Q_a.prod Q_0).fst = Q_a
  exact Measure.fst_prod

/-- The joint distribution of the vector field parameter and initial condition $(a, u_0)$ under
$\mathbb{Q}^N$ is the independent product measure $\mathcal{Q}_a \otimes \mathcal{Q}_0$. -/
theorem odeDiscreteJointMeasure_map_init {A V : Type*}
    [MeasurableSpace A] [MeasurableSpace V]
    {Φ : A × V → V} (hΦ : Measurable Φ) (N : ℕ)
    (Q_a : Measure A) (Q_0 : Measure V) :
    (odeDiscreteJointMeasure Φ N Q_a Q_0).map (fun q ↦ (q.1, q.2 0)) =
      Q_a.prod Q_0 := by
  have hm1 : Measurable (fun q : A × (Fin (N + 1) → V) ↦ (q.1, q.2 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hm2 : Measurable (fun p : A × V ↦ (p.1, odeFiniteTrajectory Φ N p)) :=
    measurable_fst.prodMk (measurable_odeFiniteTrajectory hΦ N)
  rw [odeDiscreteJointMeasure, Measure.map_map hm1 hm2]
  have hcomp : (fun q : A × (Fin (N + 1) → V) ↦ (q.1, q.2 0)) ∘
      (fun p : A × V ↦ (p.1, odeFiniteTrajectory Φ N p)) = id := by
    ext ⟨a, u₀⟩ <;> simp
  rw [hcomp, Measure.map_id]

/-- Under the discrete-time joint measure $\mathbb{Q}^N$, every transition step
$i \in \{0, \dots, N-1\}$ almost surely satisfies the deterministic update relation
$u_{i+1} = \Phi(a, u_i)$, matching the Dirac transition kernel
$\mathcal{K}(\mathrm{d}u_{i+1} \mid u_i, a) = \delta_{\Phi(a, u_i)}$. -/
theorem odeDiscreteJointMeasure_ae_step {A V : Type*}
    [MeasurableSpace A] [MeasurableSpace V] [MeasurableEq V]
    {Φ : A × V → V} (hΦ : Measurable Φ) (N : ℕ)
    (Q_a : Measure A) (Q_0 : Measure V) (i : Fin N) :
    ∀ᵐ q ∂(odeDiscreteJointMeasure Φ N Q_a Q_0),
      q.2 i.succ = Φ (q.1, q.2 i.castSucc) := by
  have hm_traj : Measurable (fun p : A × V ↦ (p.1, odeFiniteTrajectory Φ N p)) :=
    measurable_fst.prodMk (measurable_odeFiniteTrajectory hΦ N)
  have hm_lhs : Measurable (fun q : A × (Fin (N + 1) → V) ↦ q.2 i.succ) :=
    (measurable_pi_apply i.succ).comp measurable_snd
  have hm_rhs : Measurable (fun q : A × (Fin (N + 1) → V) ↦ Φ (q.1, q.2 i.castSucc)) :=
    hΦ.comp (measurable_fst.prodMk ((measurable_pi_apply i.castSucc).comp measurable_snd))
  rw [odeDiscreteJointMeasure, ae_map_iff hm_traj.aemeasurable (measurableSet_eq_fun hm_lhs hm_rhs)]
  exact Filter.Eventually.of_forall (fun p ↦ odeFiniteTrajectory_succ Φ N p i)

/-- Linear random ODE vector field $a(t, u) = \gamma_1 c(t) u + \gamma_2$ from the affine-linear
random ODE example. -/
def example1VectorField (γ₁ γ₂ : ℝ) (c : ℝ → ℝ) (t u : ℝ) : ℝ :=
  γ₁ * c t * u + γ₂

theorem example1VectorField_def (γ₁ γ₂ : ℝ) (c : ℝ → ℝ) (t u : ℝ) :
    example1VectorField γ₁ γ₂ c t u = γ₁ * c t * u + γ₂ := by
  rfl

@[simp, grind =]
theorem example1VectorField_apply (γ₁ γ₂ : ℝ) (c : ℝ → ℝ) (t u : ℝ) :
    example1VectorField γ₁ γ₂ c t u = γ₁ * c t * u + γ₂ := by
  rfl

/-- Exact closed-form trajectory for the affine-linear random ODE
$\frac{\mathrm{d}}{\mathrm{d}t} u(t) = \gamma_1 c_0 u(t) + \gamma_2$ with constant forcing
coefficient $c(t) = c_0$ and initial state $u(0) = u_0$, covering both the degenerate regime
$\gamma_1 c_0 = 0$ and the exponential regime $\gamma_1 c_0 \neq 0$. -/
noncomputable def example1ConstSol (γ₁ γ₂ c₀ u₀ t : ℝ) : ℝ :=
  if γ₁ * c₀ = 0 then u₀ + γ₂ * t
  else u₀ * Real.exp (γ₁ * c₀ * t) + γ₂ * (Real.exp (γ₁ * c₀ * t) - 1) / (γ₁ * c₀)

theorem example1ConstSol_def (γ₁ γ₂ c₀ u₀ t : ℝ) :
    example1ConstSol γ₁ γ₂ c₀ u₀ t =
      if γ₁ * c₀ = 0 then u₀ + γ₂ * t
      else u₀ * Real.exp (γ₁ * c₀ * t) + γ₂ * (Real.exp (γ₁ * c₀ * t) - 1) / (γ₁ * c₀) := by
  rfl

@[simp, grind =]
theorem example1ConstSol_zero (γ₁ γ₂ c₀ u₀ : ℝ) :
    example1ConstSol γ₁ γ₂ c₀ u₀ 0 = u₀ := by
  unfold example1ConstSol
  split_ifs <;> simp

/-- At every time $t \in \mathbb{R}$, the closed-form trajectory `example1ConstSol` has derivative
$\gamma_1 c_0 u(t) + \gamma_2$. -/
theorem hasDerivAt_example1ConstSol (γ₁ γ₂ c₀ u₀ t : ℝ) :
    HasDerivAt (example1ConstSol γ₁ γ₂ c₀ u₀)
      (example1VectorField γ₁ γ₂ (fun _ ↦ c₀) t (example1ConstSol γ₁ γ₂ c₀ u₀ t)) t := by
  unfold example1ConstSol example1VectorField
  split_ifs with h0
  · simp only [h0, zero_mul, zero_add]
    have hd : HasDerivAt (fun s ↦ u₀ + γ₂ * s) (0 + γ₂ * 1) t :=
      (hasDerivAt_const t u₀).add ((hasDerivAt_id t).const_mul γ₂)
    simpa using hd
  · have hexp : HasDerivAt (fun s ↦ Real.exp (γ₁ * c₀ * s))
        (Real.exp (γ₁ * c₀ * t) * (γ₁ * c₀)) t := by
      have hlin : HasDerivAt (fun s ↦ (γ₁ * c₀) * s) ((γ₁ * c₀) * 1) t :=
        (hasDerivAt_id t).const_mul (γ₁ * c₀)
      rw [mul_one] at hlin
      exact hlin.exp
    have hterm1 : HasDerivAt (fun s ↦ u₀ * Real.exp (γ₁ * c₀ * s))
        (u₀ * (Real.exp (γ₁ * c₀ * t) * (γ₁ * c₀))) t :=
      hexp.const_mul u₀
    have hterm2 : HasDerivAt
        (fun s ↦ γ₂ * (Real.exp (γ₁ * c₀ * s) - 1) / (γ₁ * c₀))
        (γ₂ * (Real.exp (γ₁ * c₀ * t) * (γ₁ * c₀)) / (γ₁ * c₀)) t := by
      have hsub : HasDerivAt (fun s ↦ Real.exp (γ₁ * c₀ * s) - 1)
          (Real.exp (γ₁ * c₀ * t) * (γ₁ * c₀) - 0) t :=
        hexp.sub (hasDerivAt_const t 1)
      rw [sub_zero] at hsub
      exact (hsub.const_mul γ₂).div_const (γ₁ * c₀)
    refine (hterm1.add hterm2).congr_deriv ?_
    have hdiv1 : γ₂ * (Real.exp (γ₁ * c₀ * t) * (γ₁ * c₀)) / (γ₁ * c₀) =
        γ₂ * Real.exp (γ₁ * c₀ * t) := by
      rw [← mul_assoc, mul_div_cancel_right₀ _ h0]
    have hdiv2 : γ₁ * c₀ * (γ₂ * (Real.exp (γ₁ * c₀ * t) - 1) / (γ₁ * c₀)) =
        γ₂ * (Real.exp (γ₁ * c₀ * t) - 1) :=
      mul_div_cancel₀ _ h0
    rw [hdiv1, mul_add, hdiv2]
    ring

/-- The closed-form trajectory `example1ConstSol` satisfies `IsRandomODESol` on $[0, T]$ for every
time horizon $T \ge 0$ and every random realization $\omega \in \Omega$. -/
theorem isRandomODESol_example1ConstSol {Ω : Type*}
    (γ₁ γ₂ c₀ u₀ : Ω → ℝ) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    IsRandomODESol
      (fun t u ω' ↦ example1VectorField (γ₁ ω') (γ₂ ω') (fun _ ↦ c₀ ω') t u)
      u₀ T (fun t ω' ↦ example1ConstSol (γ₁ ω') (γ₂ ω') (c₀ ω') (u₀ ω') t) ω := by
  refine ⟨hT, example1ConstSol_zero (γ₁ ω) (γ₂ ω) (c₀ ω) (u₀ ω), ?_⟩
  intro t _
  exact (hasDerivAt_example1ConstSol (γ₁ ω) (γ₂ ω) (c₀ ω) (u₀ ω) t).hasDerivWithinAt

/-- Non-vacuity of `IsRandomEvolutionSol`: the closed-form linear random ODE trajectory satisfies
the general random evolution equation on $[0, T]$ for every $T \ge 0$ and $\omega \in \Omega$. -/
theorem isRandomEvolutionSol_example1ConstSol {Ω : Type*}
    (γ₁ γ₂ c₀ u₀ : Ω → ℝ) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    IsRandomEvolutionSol (W := Unit)
      (fun t u ω' ↦ -example1VectorField (γ₁ ω') (γ₂ ω') (fun _ ↦ c₀ ω') t u)
      (fun _ _ ↦ ()) (fun _ _ ↦ 0) (fun _ ↦ ()) u₀ T
      (fun t ω' ↦ example1ConstSol (γ₁ ω') (γ₂ ω') (c₀ ω') (u₀ ω') t) ω :=
  (isRandomODESol_iff_isRandomEvolutionSol _ _ _ _ _).mp
    (isRandomODESol_example1ConstSol γ₁ γ₂ c₀ u₀ hT ω)

/-! ### Subsection 2.3: Random Boundary Value Problems and Example 2 -/

/-- Realization-wise solution predicate for a random boundary value problem
$\mathcal{A}[u(\omega), \omega] = F(\omega)$ and $\mathcal{B}[u(\omega), \omega] = G(\omega)$. -/
def IsRandomBVPSol {Ω V VF W : Type*}
    (A : V → Ω → VF) (B : V → Ω → W) (F : Ω → VF) (G : Ω → W)
    (u : Ω → V) (ω : Ω) : Prop :=
  A (u ω) ω = F ω ∧ B (u ω) ω = G ω

theorem isRandomBVPSol_def {Ω V VF W : Type*}
    (A : V → Ω → VF) (B : V → Ω → W) (F : Ω → VF) (G : Ω → W)
    (u : Ω → V) (ω : Ω) :
    IsRandomBVPSol A B F G u ω = (A (u ω) ω = F ω ∧ B (u ω) ω = G ω) := by
  rfl

@[simp, grind =]
theorem isRandomBVPSol_iff {Ω V VF W : Type*}
    (A : V → Ω → VF) (B : V → Ω → W) (F : Ω → VF) (G : Ω → W)
    (u : Ω → V) (ω : Ω) :
    IsRandomBVPSol A B F G u ω ↔ A (u ω) ω = F ω ∧ B (u ω) ω = G ω := by
  rfl

/-- Almost-sure solution predicate for a random boundary value problem under a measure
$\mathbb{P}$ on $\Omega$. -/
def IsAERandomBVPSol {Ω V VF W : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : V → Ω → VF) (B : V → Ω → W) (F : Ω → VF) (G : Ω → W)
    (u : Ω → V) : Prop :=
  ∀ᵐ ω ∂P, IsRandomBVPSol A B F G u ω

theorem isAERandomBVPSol_def {Ω V VF W : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : V → Ω → VF) (B : V → Ω → W) (F : Ω → VF) (G : Ω → W)
    (u : Ω → V) :
    IsAERandomBVPSol P A B F G u = (∀ᵐ ω ∂P, IsRandomBVPSol A B F G u ω) := by
  rfl

@[simp, grind =]
theorem isAERandomBVPSol_iff {Ω V VF W : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : V → Ω → VF) (B : V → Ω → W) (F : Ω → VF) (G : Ω → W)
    (u : Ω → V) :
    IsAERandomBVPSol P A B F G u ↔ ∀ᵐ ω ∂P, IsRandomBVPSol A B F G u ω := by
  rfl

/-- One-dimensional reaction-diffusion differential operator
$\mathcal{A}_{a, k}[u](x) = -\frac{1}{10} a u''(x) + k(x) u(x)$ on $\mathbb{R}$. -/
noncomputable def reactionDiffusionOp (a : ℝ) (k : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 10 : ℝ) * a * deriv (deriv u) x + k x * u x

theorem reactionDiffusionOp_def (a : ℝ) (k : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    reactionDiffusionOp a k u x = -(1 / 10 : ℝ) * a * deriv (deriv u) x + k x * u x := by
  rfl

@[simp, grind =]
theorem reactionDiffusionOp_apply (a : ℝ) (k : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    reactionDiffusionOp a k u x = -(1 / 10 : ℝ) * a * deriv (deriv u) x + k x * u x := by
  rfl

/-- Two-point Dirichlet boundary evaluation operator $\mathcal{B}[u] = (u(0), u(1))$ on the unit
interval $[0, 1]$. -/
def dirichletBoundaryOp (u : ℝ → ℝ) : ℝ × ℝ :=
  (u 0, u 1)

theorem dirichletBoundaryOp_def (u : ℝ → ℝ) :
    dirichletBoundaryOp u = (u 0, u 1) := by
  rfl

@[simp, grind =]
theorem dirichletBoundaryOp_apply (u : ℝ → ℝ) :
    dirichletBoundaryOp u = (u 0, u 1) := by
  rfl

/-- Solution predicate for the one-dimensional reaction-diffusion boundary value problem
$-\frac{1}{10} a u''(x) + k(x) u(x) = c(x)$ for $x \in [0, 1]$ with Dirichlet boundary conditions
$u(0) = u_0$ and $u(1) = u_L$. -/
def IsReactionDiffusionBVPSol (a : ℝ) (k c : ℝ → ℝ) (u₀ uL : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, reactionDiffusionOp a k u x = c x) ∧ u 0 = u₀ ∧ u 1 = uL

theorem isReactionDiffusionBVPSol_def (a : ℝ) (k c : ℝ → ℝ) (u₀ uL : ℝ) (u : ℝ → ℝ) :
    IsReactionDiffusionBVPSol a k c u₀ uL u =
      ((∀ x ∈ Set.Icc (0 : ℝ) 1, reactionDiffusionOp a k u x = c x) ∧ u 0 = u₀ ∧ u 1 = uL) := by
  rfl

@[simp, grind =]
theorem isReactionDiffusionBVPSol_iff (a : ℝ) (k c : ℝ → ℝ) (u₀ uL : ℝ) (u : ℝ → ℝ) :
    IsReactionDiffusionBVPSol a k c u₀ uL u ↔
      (∀ x ∈ Set.Icc (0 : ℝ) 1, reactionDiffusionOp a k u x = c x) ∧ u 0 = u₀ ∧ u 1 = uL := by
  rfl

/-- Equivalence between `IsReactionDiffusionBVPSol` on $[0, 1]$ and the abstract random boundary
value problem predicate `IsRandomBVPSol` with interior space `Set.Icc (0 : ℝ) 1 → ℝ` and boundary
space `ℝ × ℝ`. -/
theorem isReactionDiffusionBVPSol_iff_isRandomBVPSol {Ω : Type*}
    (a : Ω → ℝ) (k c : Ω → ℝ → ℝ) (u₀ uL : Ω → ℝ) (u : Ω → ℝ → ℝ) (ω : Ω) :
    IsReactionDiffusionBVPSol (a ω) (k ω) (c ω) (u₀ ω) (uL ω) (u ω) ↔
      IsRandomBVPSol
        (VF := Set.Icc (0 : ℝ) 1 → ℝ) (W := ℝ × ℝ)
        (fun v ω' (x : Set.Icc (0 : ℝ) 1) ↦ reactionDiffusionOp (a ω') (k ω') v x.1)
        (fun v _ ↦ dirichletBoundaryOp v)
        (fun ω' (x : Set.Icc (0 : ℝ) 1) ↦ c ω' x.1)
        (fun ω' ↦ (u₀ ω', uL ω')) u ω := by
  simp only [IsReactionDiffusionBVPSol, IsRandomBVPSol, dirichletBoundaryOp, Prod.mk.injEq,
    funext_iff, Subtype.forall]

/-- Explicit quadratic profile $u(x) = u_0 + (u_L - u_0 - \alpha) x + \alpha x^2$ interpolating
Dirichlet boundary data $u(0) = u_0$ and $u(1) = u_L$ with curvature parameter
$\alpha \in \mathbb{R}$. -/
def quadraticDirichletProfile (u₀ uL α x : ℝ) : ℝ :=
  u₀ + (uL - u₀ - α) * x + α * x ^ 2

@[simp, grind =]
theorem quadraticDirichletProfile_zero (u₀ uL α : ℝ) :
    quadraticDirichletProfile u₀ uL α 0 = u₀ := by
  simp [quadraticDirichletProfile]

@[simp, grind =]
theorem quadraticDirichletProfile_one (u₀ uL α : ℝ) :
    quadraticDirichletProfile u₀ uL α 1 = uL := by
  unfold quadraticDirichletProfile
  ring

/-- The first derivative of `quadraticDirichletProfile u₀ uL α` at $x$ is
$(u_L - u_0 - \alpha) + 2 \alpha x$. -/
theorem deriv_quadraticDirichletProfile (u₀ uL α : ℝ) :
    deriv (quadraticDirichletProfile u₀ uL α) = fun x ↦ (uL - u₀ - α) + 2 * α * x := by
  ext x
  have hd1 : HasDerivAt (fun y : ℝ ↦ u₀ + (uL - u₀ - α) * y) (0 + (uL - u₀ - α) * 1) x :=
    (hasDerivAt_const x u₀).add ((hasDerivAt_id x).const_mul (uL - u₀ - α))
  have hd2 : HasDerivAt (fun y : ℝ ↦ α * y ^ 2) (α * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul α
  have hd : HasDerivAt (quadraticDirichletProfile u₀ uL α)
      ((uL - u₀ - α) + 2 * α * x) x := by
    refine (hd1.add hd2).congr_deriv ?_
    push_cast
    ring
  exact hd.deriv

/-- The second derivative of `quadraticDirichletProfile u₀ uL α` is identically $2\alpha$. -/
theorem deriv_deriv_quadraticDirichletProfile (u₀ uL α x : ℝ) :
    deriv (deriv (quadraticDirichletProfile u₀ uL α)) x = 2 * α := by
  rw [deriv_quadraticDirichletProfile]
  have hd : HasDerivAt (fun y : ℝ ↦ (uL - u₀ - α) + 2 * α * y) (0 + 2 * α * 1) x :=
    (hasDerivAt_const x (uL - u₀ - α)).add ((hasDerivAt_id x).const_mul (2 * α))
  rw [hd.deriv]
  ring

/-- Non-vacuity of `IsReactionDiffusionBVPSol`: for any parameters
$a, u_0, u_L, \alpha \in \mathbb{R}$ and reaction coefficient $k : \mathbb{R} \to \mathbb{R}$, the
quadratic profile $u(x) = u_0 + (u_L - u_0 - \alpha) x + \alpha x^2$ solves the reaction-diffusion
boundary value problem on $[0, 1]$ with source $c(x) = -\frac{1}{5} a \alpha + k(x) u(x)$. -/
theorem isReactionDiffusionBVPSol_quadraticDirichletProfile
    (a u₀ uL α : ℝ) (k : ℝ → ℝ) :
    IsReactionDiffusionBVPSol a k
      (fun x ↦ -(1 / 5 : ℝ) * a * α + k x * quadraticDirichletProfile u₀ uL α x)
      u₀ uL (quadraticDirichletProfile u₀ uL α) := by
  refine ⟨?_, quadraticDirichletProfile_zero u₀ uL α, quadraticDirichletProfile_one u₀ uL α⟩
  intro x _
  rw [reactionDiffusionOp_apply, deriv_deriv_quadraticDirichletProfile]
  ring

/-- Central-difference stencil residual
$-\frac{1}{10} a \frac{u_{n+1} - 2 u_n + u_{n-1}}{h^2} + k_n u_n - c_n$ for the one-dimensional
reaction-diffusion equation on a uniform grid of step size $h$. -/
noncomputable def centralDiffReactionDiffusionStencil
    (h a k_n c_n u_prev u_curr u_next : ℝ) : ℝ :=
  -(1 / 10 : ℝ) * a * ((u_next - 2 * u_curr + u_prev) / h ^ 2) + k_n * u_curr - c_n

theorem centralDiffReactionDiffusionStencil_def
    (h a k_n c_n u_prev u_curr u_next : ℝ) :
    centralDiffReactionDiffusionStencil h a k_n c_n u_prev u_curr u_next =
      -(1 / 10 : ℝ) * a * ((u_next - 2 * u_curr + u_prev) / h ^ 2) + k_n * u_curr - c_n := by
  rfl

@[simp, grind =]
theorem centralDiffReactionDiffusionStencil_apply
    (h a k_n c_n u_prev u_curr u_next : ℝ) :
    centralDiffReactionDiffusionStencil h a k_n c_n u_prev u_curr u_next =
      -(1 / 10 : ℝ) * a * ((u_next - 2 * u_curr + u_prev) / h ^ 2) + k_n * u_curr - c_n := by
  rfl

/-- Exactness of the three-point central-difference stencil on quadratic profiles: for any nonzero
grid step $h \neq 0$, the central-difference stencil residual of `quadraticDirichletProfile`
coincides with the exact continuous reaction-diffusion residual $\mathcal{A}_{a,k}[u](x) - c(x)$. -/
theorem centralDiffReactionDiffusionStencil_quadraticDirichletProfile
    {h : ℝ} (hh : h ≠ 0) (a u₀ uL α x : ℝ) (k c : ℝ → ℝ) :
    centralDiffReactionDiffusionStencil h a (k x) (c x)
      (quadraticDirichletProfile u₀ uL α (x - h))
      (quadraticDirichletProfile u₀ uL α x)
      (quadraticDirichletProfile u₀ uL α (x + h)) =
    reactionDiffusionOp a k (quadraticDirichletProfile u₀ uL α) x - c x := by
  rw [centralDiffReactionDiffusionStencil_apply, reactionDiffusionOp_apply,
    deriv_deriv_quadraticDirichletProfile]
  have hdiff : (quadraticDirichletProfile u₀ uL α (x + h) -
      2 * quadraticDirichletProfile u₀ uL α x +
      quadraticDirichletProfile u₀ uL α (x - h)) / h ^ 2 = 2 * α := by
    unfold quadraticDirichletProfile
    have hpow : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    rw [div_eq_iff hpow]
    ring
  rw [hdiff]

/-- Explicit solution for the interior stencil node $u_n$ in terms of its neighbors
$(u_{n-1}, u_{n+1})$ and parameters $(a, k_n, c_n)$ when the three-point central-difference
stencil residual vanishes. -/
noncomputable def centralDiffStencilNodeSol
    (h a k_n c_n u_prev u_next : ℝ) : ℝ :=
  (c_n + (1 / 10 : ℝ) * a * ((u_next + u_prev) / h ^ 2)) /
    ((1 / 5 : ℝ) * a / h ^ 2 + k_n)

theorem centralDiffStencilNodeSol_def
    (h a k_n c_n u_prev u_next : ℝ) :
    centralDiffStencilNodeSol h a k_n c_n u_prev u_next =
      (c_n + (1 / 10 : ℝ) * a * ((u_next + u_prev) / h ^ 2)) /
        ((1 / 5 : ℝ) * a / h ^ 2 + k_n) := by
  rfl

/-- When the diagonal stencil coefficient $\frac{1}{5} a / h^2 + k_n$ is nonzero, the three-point
central-difference residual vanishes if and only if $u_n$ equals `centralDiffStencilNodeSol`. -/
theorem centralDiffReactionDiffusionStencil_eq_zero_iff
    {h a k_n c_n u_prev u_curr u_next : ℝ}
    (hdiag : (1 / 5 : ℝ) * a / h ^ 2 + k_n ≠ 0) :
    centralDiffReactionDiffusionStencil h a k_n c_n u_prev u_curr u_next = 0 ↔
      u_curr = centralDiffStencilNodeSol h a k_n c_n u_prev u_next := by
  rw [centralDiffReactionDiffusionStencil_apply, centralDiffStencilNodeSol_def]
  have hlin : -(1 / 10 : ℝ) * a * ((u_next - 2 * u_curr + u_prev) / h ^ 2) + k_n * u_curr - c_n =
      u_curr * ((1 / 5 : ℝ) * a / h ^ 2 + k_n) -
        (c_n + (1 / 10 : ℝ) * a * ((u_next + u_prev) / h ^ 2)) := by
    ring
  rw [hlin, sub_eq_zero, ← eq_div_iff hdiag]

/-- Deterministic Markov random field conditional Dirac measure
$K(\mathrm{d}u_n \mid u_{n-1}, u_{n+1}, a, c_n, k_n)$ concentrated at the unique stencil solution
`centralDiffStencilNodeSol`. -/
noncomputable def centralDiffStencilMeasure
    (h a k_n c_n u_prev u_next : ℝ) : Measure ℝ :=
  Measure.dirac (centralDiffStencilNodeSol h a k_n c_n u_prev u_next)

theorem centralDiffStencilMeasure_def
    (h a k_n c_n u_prev u_next : ℝ) :
    centralDiffStencilMeasure h a k_n c_n u_prev u_next =
      Measure.dirac (centralDiffStencilNodeSol h a k_n c_n u_prev u_next) := by
  rfl

/-- Under `centralDiffStencilMeasure`, the central-difference stencil equation holds almost
surely whenever the diagonal stencil coefficient $\frac{1}{5} a / h^2 + k_n$ is nonzero. -/
theorem centralDiffStencilMeasure_ae_eq_zero
    {h a k_n c_n u_prev u_next : ℝ}
    (hdiag : (1 / 5 : ℝ) * a / h ^ 2 + k_n ≠ 0) :
    ∀ᵐ u_curr ∂(centralDiffStencilMeasure h a k_n c_n u_prev u_next),
      centralDiffReactionDiffusionStencil h a k_n c_n u_prev u_curr u_next = 0 := by
  rw [centralDiffStencilMeasure_def, ae_dirac_iff]
  · exact (centralDiffReactionDiffusionStencil_eq_zero_iff hdiag).mpr rfl
  · unfold centralDiffReactionDiffusionStencil
    exact measurableSet_singleton 0 |>.preimage (by fun_prop)

/-! ### Subsection 2.4: Random Conservation Law PDEs and Example 3 -/

/-- Cubic polynomial conservation-law flux function
$f(u) = a u^3 + b u^2 + c u$ from Example 3. -/
def cubicConservationFlux (a b c : ℝ) (u : ℝ) : ℝ :=
  a * u ^ 3 + b * u ^ 2 + c * u

theorem cubicConservationFlux_def (a b c : ℝ) (u : ℝ) :
    cubicConservationFlux a b c u = a * u ^ 3 + b * u ^ 2 + c * u := by
  rfl

@[simp, grind =]
theorem cubicConservationFlux_apply (a b c : ℝ) (u : ℝ) :
    cubicConservationFlux a b c u = a * u ^ 3 + b * u ^ 2 + c * u := by
  rfl

@[grind =]
theorem cubicConservationFlux_zero (a b c : ℝ) :
    cubicConservationFlux a b c 0 = 0 := by
  simp [cubicConservationFlux]

/-- The derivative of the cubic conservation-law flux $f(u) = a u^3 + b u^2 + c u$ with respect to
$u$ is $f'(u) = 3 a u^2 + 2 b u + c$. -/
theorem hasDerivAt_cubicConservationFlux (a b c u : ℝ) :
    HasDerivAt (cubicConservationFlux a b c) (3 * a * u ^ 2 + 2 * b * u + c) u := by
  unfold cubicConservationFlux
  have h3 : HasDerivAt (fun v : ℝ ↦ a * v ^ 3) (a * ((3 : ℕ) * u ^ (3 - 1))) u :=
    (hasDerivAt_pow 3 u).const_mul a
  have h2 : HasDerivAt (fun v : ℝ ↦ b * v ^ 2) (b * ((2 : ℕ) * u ^ (2 - 1))) u :=
    (hasDerivAt_pow 2 u).const_mul b
  have h1 : HasDerivAt (fun v : ℝ ↦ c * v) (c * 1) u :=
    (hasDerivAt_id u).const_mul c
  refine ((h3.add h2).add h1).congr_deriv ?_
  push_cast
  ring

@[simp, grind =]
theorem deriv_cubicConservationFlux (a b c u : ℝ) :
    deriv (cubicConservationFlux a b c) u = 3 * a * u ^ 2 + 2 * b * u + c :=
  (hasDerivAt_cubicConservationFlux a b c u).deriv

/-- Spatial flux divergence chain rule for the cubic conservation law: if
$u : \mathbb{R} \to \mathbb{R}$ has spatial derivative $u'$ at $x$, then $y \mapsto f(u(y))$ has
spatial derivative $(3 a u(x)^2 + 2 b u(x) + c) u'$ at $x$. -/
theorem hasDerivAt_comp_cubicConservationFlux (a b c : ℝ) (u : ℝ → ℝ) (u' x : ℝ)
    (hu : HasDerivAt u u' x) :
    HasDerivAt (fun y ↦ cubicConservationFlux a b c (u y))
      ((3 * a * (u x) ^ 2 + 2 * b * (u x) + c) * u') x :=
  (hasDerivAt_cubicConservationFlux a b c (u x)).comp x hu

/-- Realization-wise solution predicate for the one-dimensional random cubic conservation law
$\partial_t u(t, x, \omega) + \partial_x (a(\omega) u^3 + b(\omega) u^2 + c(\omega) u) = 0$ on
$[0, T] \times \mathbb{R}$ with initial condition $u(0, x, \omega) = u_0(x, \omega)$. -/
def IsCubicConservationLawSol {Ω : Type*}
    (a b c : Ω → ℝ) (u₀ : ℝ → Ω → ℝ) (T : ℝ) (u : ℝ → ℝ → Ω → ℝ) (ω : Ω) : Prop :=
  0 ≤ T ∧ (∀ x : ℝ, u 0 x ω = u₀ x ω) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      DifferentiableAt ℝ (fun y ↦ u t y ω) x ∧
      HasDerivWithinAt (fun s ↦ u s x ω)
        (-deriv (fun y ↦ cubicConservationFlux (a ω) (b ω) (c ω) (u t y ω)) x)
        (Set.Icc 0 T) t

theorem isCubicConservationLawSol_def {Ω : Type*}
    (a b c : Ω → ℝ) (u₀ : ℝ → Ω → ℝ) (T : ℝ) (u : ℝ → ℝ → Ω → ℝ) (ω : Ω) :
    IsCubicConservationLawSol a b c u₀ T u ω =
      (0 ≤ T ∧ (∀ x : ℝ, u 0 x ω = u₀ x ω) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          DifferentiableAt ℝ (fun y ↦ u t y ω) x ∧
          HasDerivWithinAt (fun s ↦ u s x ω)
            (-deriv (fun y ↦ cubicConservationFlux (a ω) (b ω) (c ω) (u t y ω)) x)
            (Set.Icc 0 T) t) := by
  rfl

@[simp, grind =]
theorem isCubicConservationLawSol_iff {Ω : Type*}
    (a b c : Ω → ℝ) (u₀ : ℝ → Ω → ℝ) (T : ℝ) (u : ℝ → ℝ → Ω → ℝ) (ω : Ω) :
    IsCubicConservationLawSol a b c u₀ T u ω ↔
      0 ≤ T ∧ (∀ x : ℝ, u 0 x ω = u₀ x ω) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          DifferentiableAt ℝ (fun y ↦ u t y ω) x ∧
          HasDerivWithinAt (fun s ↦ u s x ω)
            (-deriv (fun y ↦ cubicConservationFlux (a ω) (b ω) (c ω) (u t y ω)) x)
            (Set.Icc 0 T) t := by
  rfl

/-- Characteristic speed form of `IsCubicConservationLawSol`: for a spatially differentiable state
$u(t, \cdot, \omega)$, the conservation-law time derivative equals
$-(3 a(\omega) u(t, x, \omega)^2 + 2 b(\omega) u(t, x, \omega) + c(\omega))
\partial_x u(t, x, \omega)$. -/
theorem IsCubicConservationLawSol.hasDerivWithinAt_time {Ω : Type*}
    {a b c : Ω → ℝ} {u₀ : ℝ → Ω → ℝ} {T : ℝ} {u : ℝ → ℝ → Ω → ℝ} {ω : Ω}
    (h : IsCubicConservationLawSol a b c u₀ T u ω) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ u s x ω)
      (-((3 * a ω * (u t x ω) ^ 2 + 2 * b ω * (u t x ω) + c ω) *
        deriv (fun y ↦ u t y ω) x))
      (Set.Icc 0 T) t := by
  obtain ⟨hdiff, hdt⟩ := h.2.2 t ht x
  have hflux := hasDerivAt_comp_cubicConservationFlux (a ω) (b ω) (c ω)
    (fun y ↦ u t y ω) (deriv (fun y ↦ u t y ω) x) x hdiff.hasDerivAt
  rwa [hflux.deriv] at hdt

/-- Non-vacuity of `IsCubicConservationLawSol` for nontrivial traveling waves: when the nonlinear
flux coefficients vanish ($a(\omega) = 0$ and $b(\omega) = 0$), any differentiable initial profile
$u_0(\cdot, \omega)$ transported along characteristics
$u(t, x, \omega) = u_0(x - c(\omega) t, \omega)$ solves the conservation law on $[0, T]$ for every
$T \ge 0$. -/
theorem isCubicConservationLawSol_travelingWave {Ω : Type*}
    (a b c : Ω → ℝ) (u₀ : ℝ → Ω → ℝ) {T : ℝ} (hT : 0 ≤ T) (ω : Ω)
    (ha : a ω = 0) (hb : b ω = 0)
    (hu₀ : Differentiable ℝ (fun z ↦ u₀ z ω)) :
    IsCubicConservationLawSol a b c u₀ T
      (fun t x ω' ↦ u₀ (x - c ω' * t) ω') ω := by
  refine ⟨hT, fun x ↦ by simp, ?_⟩
  intro t _ x
  have hshift_x : HasDerivAt (fun y : ℝ ↦ y - c ω * t) 1 x := by
    have hsub := (hasDerivAt_id x).sub (hasDerivAt_const x (c ω * t))
    rw [sub_zero] at hsub
    exact hsub
  have hux : HasDerivAt (fun y : ℝ ↦ u₀ (y - c ω * t) ω)
      (deriv (fun z ↦ u₀ z ω) (x - c ω * t)) x := by
    have hcomp := HasDerivAt.comp x (hu₀ (x - c ω * t)).hasDerivAt hshift_x
    rw [mul_one] at hcomp
    exact hcomp
  refine ⟨hux.differentiableAt, ?_⟩
  have hflux := hasDerivAt_comp_cubicConservationFlux (a ω) (b ω) (c ω)
    (fun y ↦ u₀ (y - c ω * t) ω) (deriv (fun z ↦ u₀ z ω) (x - c ω * t)) x hux
  rw [hflux.deriv, ha, hb]
  simp only [mul_zero, zero_mul, zero_add]
  have hshift_t : HasDerivAt (fun s : ℝ ↦ x - c ω * s) (-c ω) t := by
    have hm : HasDerivAt (fun s : ℝ ↦ c ω * s) (c ω * 1) t :=
      (hasDerivAt_id t).const_mul (c ω)
    rw [mul_one] at hm
    have hsub := (hasDerivAt_const t x).sub hm
    rw [zero_sub] at hsub
    exact hsub
  have hut : HasDerivAt (fun s : ℝ ↦ u₀ (x - c ω * s) ω)
      (-(c ω * deriv (fun z ↦ u₀ z ω) (x - c ω * t))) t := by
    have hcomp := HasDerivAt.comp t (hu₀ (x - c ω * t)).hasDerivAt hshift_t
    refine hcomp.congr_deriv ?_
    ring
  exact hut.hasDerivWithinAt

/-- Non-vacuity of `IsCubicConservationLawSol` for arbitrary cubic coefficients $a, b, c$: any
spatially homogeneous initial condition $u_0(x, \omega) = \bar{u}_0(\omega)$ gives a constant
solution $u(t, x, \omega) = \bar{u}_0(\omega)$ on $[0, T]$. -/
theorem isCubicConservationLawSol_const {Ω : Type*}
    (a b c : Ω → ℝ) (u_bar : Ω → ℝ) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    IsCubicConservationLawSol a b c (fun _ ω' ↦ u_bar ω') T
      (fun _ _ ω' ↦ u_bar ω') ω := by
  refine ⟨hT, fun _ ↦ rfl, ?_⟩
  intro t _ x
  refine ⟨differentiableAt_const (u_bar ω), ?_⟩
  rw [deriv_const]
  simp only [neg_zero]
  exact hasDerivWithinAt_const t (Set.Icc 0 T) (u_bar ω)

end Papers.arxiv_2509_05186
