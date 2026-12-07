module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bilinear Schrödinger PDEs, Propagator, and Small-Time Approximate Reachability

This module formalizes under standard Lean axioms the bilinear Schrödinger control-to-state
framework and the exact unitary propagator on the one-dimensional torus for
Eugenio Pozzoli and Alessandro Scagliotti, *Approximation of diffeomorphisms for quantum state
transfers* (`arXiv:2503.14450v3`).

## Main declarations

* `Papers.«arxiv-2503.14450».l2UnitSphere`: the unit sphere in $L^2(M, \mathbb{C})$.
* `Papers.«arxiv-2503.14450».complexLaplaceBeltrami`,
  `Papers.«arxiv-2503.14450».IsWeakSchrodingerSol`: weak distributional solutions of the
  controlled bilinear Schrödinger PDE on a smooth connected boundaryless Riemannian manifold.
* `Papers.«arxiv-2503.14450».IsRiemannianApproxReachable`,
  `Papers.«arxiv-2503.14450».IsRiemannianSmallTimeApproxReachable`,
  `Papers.«arxiv-2503.14450».IsRiemannianApproxControllable`,
  `Papers.«arxiv-2503.14450».IsRiemannianSmallTimeApproxControllable`: approximate and small-time
  approximate reachability and controllability on general Riemannian manifolds.
* `Papers.«arxiv-2503.14450».rotorFreq`, `Papers.«arxiv-2503.14450».rotorPotentials`:
  frequency vectors and trigonometric control potentials for the $d$-dimensional torus rotor
  system on $\mathbb{T}^d$.
* `Papers.«arxiv-2503.14450».freeSchrodingerGroup`,
  `Papers.«arxiv-2503.14450».freeSchrodingerVolGroup`: the strongly continuous unitary free
  Schrödinger group $e^{i t \partial_x^2}$ on $L^2(\mathbb{T}, \mathbb{C})$ constructed via
  Fourier series.
* `Papers.«arxiv-2503.14450».torusSchrodingerPropagator`: the exact unitary propagator of the
  controlled bilinear Schrödinger PDE on $\mathbb{T} = \mathrm{AddCircle}(2\pi)$ with $L^\infty$
  drift potential, continuous control potentials, and $L^1$ controls, constructed via the
  interaction-picture Carathéodory ODE.
* `Papers.«arxiv-2503.14450».IsTorusApproxReachable`,
  `Papers.«arxiv-2503.14450».IsTorusSmallTimeApproxReachable`,
  `Papers.«arxiv-2503.14450».IsTorusWeakSchrodingerSol`,
  `Papers.«arxiv-2503.14450».simplifiedPotentials`: approximate reachability on $\mathbb{T}$,
  equivalence with weak distributional PDE solutions, unitary smooth-ansatz residual bounds, and
  the four-mode trigonometric potential family.

## Source correspondence

* Section 1.1 (Eq. (1.1), Eq. (1.2), Definition 1, `main.tex:91–134`):
  `l2UnitSphere`, `IsWeakSchrodingerSol`, `IsRiemannianApproxReachable`,
  `IsRiemannianSmallTimeApproxReachable`, `IsRiemannianApproxControllable`,
  `IsRiemannianSmallTimeApproxControllable`.
* Section 1.2 (Eq. (1.3), `main.tex:148–153`): `rotorFreq`, `rotorPotentials`.
* Section 2 (`main.tex:197–225`): `freeSchrodingerGroup`,
  `freeSchrodingerVolGroup`, `torusSchrodingerPropagator`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle Complex ContinuousMap Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace Papers.arxiv_2503_14450

/-! ### Section 1.1: $L^2$ unit sphere and general Riemannian bilinear Schrödinger PDE -/

/-- The unit sphere $\mathcal{S} = \{\psi \in L^2(M, \mathbb{C}) \mid \|\psi\|_{L^2} = 1\}$. -/
@[expose] def l2UnitSphere {M : Type*} [MeasurableSpace M] (μ : Measure M) : Set (Lp ℂ 2 μ) :=
  {ψ | ‖ψ‖ = 1}

/-- Definitional unfolding of `l2UnitSphere`. -/
theorem l2UnitSphere_def {M : Type*} [MeasurableSpace M] (μ : Measure M) :
    l2UnitSphere μ = {ψ : Lp ℂ 2 μ | ‖ψ‖ = 1} := rfl

@[simp, grind =]
theorem mem_l2UnitSphere_iff {M : Type*} [MeasurableSpace M] {μ : Measure M} {ψ : Lp ℂ 2 μ} :
    ψ ∈ l2UnitSphere μ ↔ ‖ψ‖ = 1 := Iff.rfl

section RiemannianSchrodinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance riemannianContinuousBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The complexified Laplace–Beltrami operator acting separately on real and imaginary parts of
`φ : M → ℂ`. -/
@[expose] def complexLaplaceBeltrami (φ : M → ℂ) (x : M) : ℂ :=
  (TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (φ y).re) x : ℂ) +
    Complex.I * (TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (φ y).im) x : ℂ)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- Definitional unfolding of `complexLaplaceBeltrami`. -/
theorem complexLaplaceBeltrami_def (φ : M → ℂ) (x : M) :
    complexLaplaceBeltrami I φ x =
      (TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (φ y).re) x : ℂ) +
        Complex.I * (TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (φ y).im) x : ℂ) := rfl

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- Pointwise action of the formal Schrödinger Hamiltonian
$-\Delta + V(x) + \sum_{j=1}^m u_j(s) W_j(x)$ on a smooth test function $\varphi : M \to \mathbb{C}$
at time $s$. -/
@[expose] def schrodingerHamiltonianTest (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ)
    (u : ℝ → Fin m → ℝ) (s : ℝ) (φ : M → ℂ) (x : M) : ℂ :=
  -complexLaplaceBeltrami I φ x + ((V x + ∑ j : Fin m, u s j * W j x : ℝ) : ℂ) * φ x

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- Definitional unfolding of `schrodingerHamiltonianTest`. -/
theorem schrodingerHamiltonianTest_def (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ)
    (u : ℝ → Fin m → ℝ) (s : ℝ) (φ : M → ℂ) (x : M) :
    schrodingerHamiltonianTest I V W u s φ x =
      -complexLaplaceBeltrami I φ x + ((V x + ∑ j : Fin m, u s j * W j x : ℝ) : ℂ) * φ x := rfl

/-- Weak distributional solution on $[0, T]$ of the controlled bilinear Schrödinger PDE
$i \partial_t \psi = (-\Delta + V + \sum_j u_j(t) W_j) \psi$ on $(M, g)$ with initial datum
$\psi(0) = \psi_0$ in $L^2(M, \mathbb{C})$.

Against every smooth compactly supported test function $\varphi : M \to \mathbb{C}$, the curve
$\psi \in C([0, T], L^2(M, \mathbb{C}))$ satisfies
$i \langle \varphi, \psi(t) - \psi_0 \rangle_{L^2}
  = \int_0^t \langle H(s)\varphi, \psi(s) \rangle_{L^2}\, \mathrm{d}s$
for all $t \in [0, T]$, with $H(s)\varphi \in L^2(M, \mathbb{C})$ for a.e. $s \in (0, T)$ and
time-integrable pairing on $[0, T]$. -/
@[expose, nolint unusedArguments] def IsWeakSchrodingerSol
    [BoundarylessManifold I M] [ConnectedSpace M]
    (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ) (T : ℝ)
    (u : ℝ → Fin m → ℝ) (ψ₀ : Lp ℂ 2 (TauCeti.riemannianVolume I M))
    (ψ : ℝ → Lp ℂ 2 (TauCeti.riemannianVolume I M)) : Prop :=
  0 ≤ T ∧ ContinuousOn ψ (Icc 0 T) ∧ ψ 0 = ψ₀ ∧
    ∀ (φ : M → ℂ) (hφ : ContMDiff I 𝓘(ℝ, ℂ) ∞ φ) (hφc : HasCompactSupport φ),
      (∀ᵐ s ∂volume.restrict (Ioc 0 T),
        MemLp (schrodingerHamiltonianTest I V W u s φ) 2 (TauCeti.riemannianVolume I M)) ∧
      IntervalIntegrable
        (fun s ↦ ∫ x, conj (schrodingerHamiltonianTest I V W u s φ x) * (ψ s : M → ℂ) x
          ∂TauCeti.riemannianVolume I M) volume 0 T ∧
      ∀ t ∈ Icc 0 T,
        Complex.I *
            ⟪(hφ.continuous.memLp_of_hasCompactSupport hφc).toLp φ, ψ t - ψ₀⟫_ℂ =
          ∫ s in 0..t, ∫ x, conj (schrodingerHamiltonianTest I V W u s φ x) * (ψ s : M → ℂ) x
            ∂TauCeti.riemannianVolume I M

/-- Definitional unfolding of `IsWeakSchrodingerSol`. -/
theorem isWeakSchrodingerSol_def [BoundarylessManifold I M] [ConnectedSpace M]
    (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ) (T : ℝ)
    (u : ℝ → Fin m → ℝ) (ψ₀ : Lp ℂ 2 (TauCeti.riemannianVolume I M))
    (ψ : ℝ → Lp ℂ 2 (TauCeti.riemannianVolume I M)) :
    IsWeakSchrodingerSol I V W T u ψ₀ ψ ↔
      0 ≤ T ∧ ContinuousOn ψ (Icc 0 T) ∧ ψ 0 = ψ₀ ∧
        ∀ (φ : M → ℂ) (hφ : ContMDiff I 𝓘(ℝ, ℂ) ∞ φ) (hφc : HasCompactSupport φ),
          (∀ᵐ s ∂volume.restrict (Ioc 0 T),
            MemLp (schrodingerHamiltonianTest I V W u s φ) 2 (TauCeti.riemannianVolume I M)) ∧
          IntervalIntegrable
            (fun s ↦ ∫ x, conj (schrodingerHamiltonianTest I V W u s φ x) * (ψ s : M → ℂ) x
              ∂TauCeti.riemannianVolume I M) volume 0 T ∧
          ∀ t ∈ Icc 0 T,
            Complex.I *
                ⟪(hφ.continuous.memLp_of_hasCompactSupport hφc).toLp φ, ψ t - ψ₀⟫_ℂ =
              ∫ s in 0..t, ∫ x, conj (schrodingerHamiltonianTest I V W u s φ x) * (ψ s : M → ℂ) x
                ∂TauCeti.riemannianVolume I M := Iff.rfl

/-- Whenever $H(s)\varphi \in L^2(M, \mathbb{C})$, the spatial integral in `IsWeakSchrodingerSol`
coincides with the $L^2$ inner product
$\langle (H(s)\varphi)_{L^2}, \psi(s) \rangle_{\mathbb{C}}$. -/
theorem inner_toLp_schrodingerHamiltonianTest {V : M → ℝ} {m : ℕ} {W : Fin m → M → ℝ}
    {u : ℝ → Fin m → ℝ} {s : ℝ} {φ : M → ℂ}
    (hH : MemLp (schrodingerHamiltonianTest I V W u s φ) 2 (TauCeti.riemannianVolume I M))
    (ψs : Lp ℂ 2 (TauCeti.riemannianVolume I M)) :
    ⟪hH.toLp (schrodingerHamiltonianTest I V W u s φ), ψs⟫_ℂ =
      ∫ x, conj (schrodingerHamiltonianTest I V W u s φ x) * (ψs : M → ℂ) x
        ∂TauCeti.riemannianVolume I M := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hH.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, hx]
  exact mul_comm _ _

/-- On the trivial horizon $T = 0$, the constant trajectory $\psi(t) = \psi_0$ is a weak solution
for every control $u$. -/
theorem isWeakSchrodingerSol_zero [BoundarylessManifold I M] [ConnectedSpace M]
    (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ)
    (u : ℝ → Fin m → ℝ) (ψ₀ : Lp ℂ 2 (TauCeti.riemannianVolume I M)) :
    IsWeakSchrodingerSol I V W 0 u ψ₀ (fun _ ↦ ψ₀) := by
  refine ⟨le_rfl, continuousOn_const, rfl, fun φ _ _ ↦ ⟨?_, IntervalIntegrable.refl, ?_⟩⟩
  · simp
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    simp

section BoundarylessConnected

variable [BoundarylessManifold I M] [ConnectedSpace M]

/-- Approximate reachability of $\psi_1$ from $\psi_0$ up to global phase $\theta \in [0, 2\pi)$
for the bilinear Schrödinger system on $(M, g)$. -/
@[expose] def IsRiemannianApproxReachable (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ)
    (ψ₀ ψ₁ : Lp ℂ 2 (TauCeti.riemannianVolume I M)) : Prop :=
  ∀ ε > 0, ∃ T ≥ 0, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), ∃ u : ℝ → Fin m → ℝ,
    IntegrableOn u (Icc 0 T) ∧ ∃ ψ : ℝ → Lp ℂ 2 (TauCeti.riemannianVolume I M),
      IsWeakSchrodingerSol I V W T u ψ₀ ψ ∧
        ‖ψ T - Complex.exp (Complex.I * θ) • ψ₁‖ < ε

/-- Definitional unfolding of `IsRiemannianApproxReachable`. -/
theorem isRiemannianApproxReachable_def (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ)
    (ψ₀ ψ₁ : Lp ℂ 2 (TauCeti.riemannianVolume I M)) :
    IsRiemannianApproxReachable I V W ψ₀ ψ₁ =
      (∀ ε > 0, ∃ T ≥ 0, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), ∃ u : ℝ → Fin m → ℝ,
        IntegrableOn u (Icc 0 T) ∧ ∃ ψ : ℝ → Lp ℂ 2 (TauCeti.riemannianVolume I M),
          IsWeakSchrodingerSol I V W T u ψ₀ ψ ∧
            ‖ψ T - Complex.exp (Complex.I * θ) • ψ₁‖ < ε) := rfl

@[simp, grind =]
theorem isRiemannianApproxReachable_iff (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ)
    (ψ₀ ψ₁ : Lp ℂ 2 (TauCeti.riemannianVolume I M)) :
    IsRiemannianApproxReachable I V W ψ₀ ψ₁ ↔
      ∀ ε > 0, ∃ T ≥ 0, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), ∃ u : ℝ → Fin m → ℝ,
        IntegrableOn u (Icc 0 T) ∧ ∃ ψ : ℝ → Lp ℂ 2 (TauCeti.riemannianVolume I M),
          IsWeakSchrodingerSol I V W T u ψ₀ ψ ∧
            ‖ψ T - Complex.exp (Complex.I * θ) • ψ₁‖ < ε := Iff.rfl

/-- Small-time approximate reachability of $\psi_1$ from $\psi_0$ up to global phase
$\theta \in [0, 2\pi)$ for the bilinear Schrödinger system on $(M, g)$. -/
@[expose] def IsRiemannianSmallTimeApproxReachable (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ)
    (ψ₀ ψ₁ : Lp ℂ 2 (TauCeti.riemannianVolume I M)) : Prop :=
  ∀ ε > 0, ∃ τ ∈ Icc (0 : ℝ) ε, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), ∃ u : ℝ → Fin m → ℝ,
    IntegrableOn u (Icc 0 τ) ∧ ∃ ψ : ℝ → Lp ℂ 2 (TauCeti.riemannianVolume I M),
      IsWeakSchrodingerSol I V W τ u ψ₀ ψ ∧
        ‖ψ τ - Complex.exp (Complex.I * θ) • ψ₁‖ < ε

/-- Definitional unfolding of `IsRiemannianSmallTimeApproxReachable`. -/
theorem isRiemannianSmallTimeApproxReachable_def (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ)
    (ψ₀ ψ₁ : Lp ℂ 2 (TauCeti.riemannianVolume I M)) :
    IsRiemannianSmallTimeApproxReachable I V W ψ₀ ψ₁ =
      (∀ ε > 0, ∃ τ ∈ Icc (0 : ℝ) ε, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), ∃ u : ℝ → Fin m → ℝ,
        IntegrableOn u (Icc 0 τ) ∧ ∃ ψ : ℝ → Lp ℂ 2 (TauCeti.riemannianVolume I M),
          IsWeakSchrodingerSol I V W τ u ψ₀ ψ ∧
            ‖ψ τ - Complex.exp (Complex.I * θ) • ψ₁‖ < ε) := rfl

@[simp, grind =]
theorem isRiemannianSmallTimeApproxReachable_iff (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ)
    (ψ₀ ψ₁ : Lp ℂ 2 (TauCeti.riemannianVolume I M)) :
    IsRiemannianSmallTimeApproxReachable I V W ψ₀ ψ₁ ↔
      ∀ ε > 0, ∃ τ ∈ Icc (0 : ℝ) ε, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), ∃ u : ℝ → Fin m → ℝ,
        IntegrableOn u (Icc 0 τ) ∧ ∃ ψ : ℝ → Lp ℂ 2 (TauCeti.riemannianVolume I M),
          IsWeakSchrodingerSol I V W τ u ψ₀ ψ ∧
            ‖ψ τ - Complex.exp (Complex.I * θ) • ψ₁‖ < ε := Iff.rfl

/-- Approximate controllability on the unit sphere $\mathcal{S} \subset L^2(M, \mathbb{C})$. -/
@[expose] def IsRiemannianApproxControllable (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ) : Prop :=
  ∀ ψ₀ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
    ∀ ψ₁ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
      IsRiemannianApproxReachable I V W ψ₀ ψ₁

/-- Definitional unfolding of `IsRiemannianApproxControllable`. -/
theorem isRiemannianApproxControllable_def (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ) :
    IsRiemannianApproxControllable I V W =
      (∀ ψ₀ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
        ∀ ψ₁ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
          IsRiemannianApproxReachable I V W ψ₀ ψ₁) := rfl

@[simp, grind =]
theorem isRiemannianApproxControllable_iff (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ) :
    IsRiemannianApproxControllable I V W ↔
      ∀ ψ₀ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
        ∀ ψ₁ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
          IsRiemannianApproxReachable I V W ψ₀ ψ₁ := Iff.rfl

/-- Small-time approximate controllability on the unit sphere
$\mathcal{S} \subset L^2(M, \mathbb{C})$. -/
@[expose] def IsRiemannianSmallTimeApproxControllable (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ) :
    Prop :=
  ∀ ψ₀ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
    ∀ ψ₁ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
      IsRiemannianSmallTimeApproxReachable I V W ψ₀ ψ₁

/-- Definitional unfolding of `IsRiemannianSmallTimeApproxControllable`. -/
theorem isRiemannianSmallTimeApproxControllable_def (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ) :
    IsRiemannianSmallTimeApproxControllable I V W =
      (∀ ψ₀ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
        ∀ ψ₁ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
          IsRiemannianSmallTimeApproxReachable I V W ψ₀ ψ₁) := rfl

@[simp, grind =]
theorem isRiemannianSmallTimeApproxControllable_iff (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ) :
    IsRiemannianSmallTimeApproxControllable I V W ↔
      ∀ ψ₀ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
        ∀ ψ₁ ∈ l2UnitSphere (TauCeti.riemannianVolume I M),
          IsRiemannianSmallTimeApproxReachable I V W ψ₀ ψ₁ := Iff.rfl

/-- Small-time approximate reachability implies arbitrary-time approximate reachability. -/
theorem IsRiemannianSmallTimeApproxReachable.isRiemannianApproxReachable
    {V : M → ℝ} {m : ℕ} {W : Fin m → M → ℝ}
    {ψ₀ ψ₁ : Lp ℂ 2 (TauCeti.riemannianVolume I M)}
    (h : IsRiemannianSmallTimeApproxReachable I V W ψ₀ ψ₁) :
    IsRiemannianApproxReachable I V W ψ₀ ψ₁ := by
  intro ε hε
  obtain ⟨τ, hτ, θ, hθ, u, hu, ψ, hsol, hdist⟩ := h ε hε
  exact ⟨τ, hτ.1, θ, hθ, u, hu, ψ, hsol, hdist⟩

/-- Small-time approximate controllability implies arbitrary-time approximate controllability. -/
theorem IsRiemannianSmallTimeApproxControllable.isRiemannianApproxControllable
    {V : M → ℝ} {m : ℕ} {W : Fin m → M → ℝ}
    (h : IsRiemannianSmallTimeApproxControllable I V W) :
    IsRiemannianApproxControllable I V W :=
  fun ψ₀ h₀ ψ₁ h₁ ↦ (h ψ₀ h₀ ψ₁ h₁).isRiemannianApproxReachable

/-- Every state $\psi_0$ is small-time approximately reachable from itself via $T = 0$, $u = 0$,
and $\theta = 0$. -/
theorem IsRiemannianSmallTimeApproxReachable.refl (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ)
    (ψ₀ : Lp ℂ 2 (TauCeti.riemannianVolume I M)) :
    IsRiemannianSmallTimeApproxReachable I V W ψ₀ ψ₀ := by
  intro ε hε
  refine ⟨0, ⟨le_rfl, hε.le⟩, 0, ⟨le_rfl, Real.two_pi_pos⟩, 0, integrableOn_zero,
    fun _ ↦ ψ₀, isWeakSchrodingerSol_zero I V W 0 ψ₀, ?_⟩
  simpa using hε

/-- Every state $\psi_0$ is approximately reachable from itself. -/
theorem IsRiemannianApproxReachable.refl (V : M → ℝ) {m : ℕ} (W : Fin m → M → ℝ)
    (ψ₀ : Lp ℂ 2 (TauCeti.riemannianVolume I M)) :
    IsRiemannianApproxReachable I V W ψ₀ ψ₀ :=
  IsRiemannianSmallTimeApproxReachable.isRiemannianApproxReachable I
    (IsRiemannianSmallTimeApproxReachable.refl I V W ψ₀)

end BoundarylessConnected

end RiemannianSchrodinger

/-! ### Section 1.2: Multi-dimensional torus rotor system -/

/-- Frequency vectors $b_1, \dots, b_d \in \mathbb{R}^d$ of the $d$-dimensional torus rotor system:
$b_j = e_j$ for $j + 1 < d$, and $b_d = (1, \dots, 1)$ for the final index $j + 1 = d$. -/
@[expose] def rotorFreq (d : ℕ) (j : Fin d) : Fin d → ℝ :=
  if j.val + 1 < d then Pi.single j 1 else fun _ ↦ 1

/-- Definitional unfolding of `rotorFreq`. -/
theorem rotorFreq_def (d : ℕ) (j : Fin d) :
    rotorFreq d j = if j.val + 1 < d then Pi.single j 1 else fun _ ↦ 1 := rfl

theorem rotorFreq_of_lt {d : ℕ} {j : Fin d} (hj : j.val + 1 < d) :
    rotorFreq d j = Pi.single j 1 := by
  simp [rotorFreq, hj]

theorem rotorFreq_of_last {d : ℕ} {j : Fin d} (hj : j.val + 1 = d) :
    rotorFreq d j = fun _ ↦ 1 := by
  have hnot : ¬ j.val + 1 < d := by omega
  simp [rotorFreq, hnot]

@[simp]
theorem rotorFreq_one (j i : Fin 1) : rotorFreq 1 j i = 1 := by
  rw [rotorFreq_of_last (by omega)]

/-- The rotor frequency vectors $b_1, \dots, b_d$ form a linearly independent family in
$\mathbb{R}^d$ for every dimension $d$. -/
theorem linearIndependent_rotorFreq (d : ℕ) : LinearIndependent ℝ (rotorFreq d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  rcases d with _ | d'
  · exact j.elim0
  let lastIdx : Fin (d' + 1) := ⟨d', Nat.lt_succ_self d'⟩
  have hlast_val : lastIdx.val = d' := rfl
  have hsum_last : c lastIdx = 0 := by
    have heval := congrFun hc lastIdx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hsplit : (∑ i : Fin (d' + 1), c i * rotorFreq (d' + 1) i lastIdx) = c lastIdx := by
      rw [Finset.sum_eq_single lastIdx]
      · rw [rotorFreq_of_last (j := lastIdx) rfl, mul_one]
      · intro i _ hi
        have hilt : i.val + 1 < d' + 1 := by
          have : i.val ≠ d' := fun hv ↦ hi (Fin.ext (hv.trans hlast_val.symm))
          omega
        rw [rotorFreq_of_lt hilt, Pi.single_eq_of_ne' hi, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ lastIdx) hnot
    rwa [hsplit] at heval
  by_cases hj : j.val + 1 < d' + 1
  · have heval := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hsplit : (∑ i : Fin (d' + 1), c i * rotorFreq (d' + 1) i j) = c j := by
      rw [Finset.sum_eq_single j]
      · rw [rotorFreq_of_lt hj, Pi.single_eq_same, mul_one]
      · intro i _ hi
        by_cases hilt : i.val + 1 < d' + 1
        · rw [rotorFreq_of_lt hilt, Pi.single_eq_of_ne (Ne.symm hi), mul_zero]
        · have hi_eq : i = lastIdx := Fin.ext (by have := i.isLt; omega)
          rw [hi_eq, hsum_last, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
    rwa [hsplit] at heval
  · have hj_eq : j = lastIdx := Fin.ext (by have := j.isLt; omega)
    rwa [hj_eq]

/-- Angular phase $\langle b_j, x \rangle \in \mathbb{T}$ on $\mathbb{T}^d$, equal to $x_j$ when
$j + 1 < d$ and $\sum_{i=1}^d x_i$ when $j + 1 = d$. -/
def rotorPhase (d : ℕ) (j : Fin d) (x : Fin d → AddCircle (2 * Real.pi)) :
    AddCircle (2 * Real.pi) :=
  if j.val + 1 < d then x j else ∑ i : Fin d, x i

theorem rotorPhase_coe (d : ℕ) (j : Fin d) (x : Fin d → ℝ) :
    rotorPhase d j (fun i ↦ (x i : AddCircle (2 * Real.pi))) =
      ((∑ i : Fin d, rotorFreq d j i * x i : ℝ) : AddCircle (2 * Real.pi)) := by
  unfold rotorPhase rotorFreq
  split_ifs with hj
  · have hsum : (∑ i : Fin d, (Pi.single j (1 : ℝ) : Fin d → ℝ) i * x i) = x j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi, zero_mul]
      · simp
    rw [hsum]
  · simp only [one_mul]
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))) x Finset.univ).symm

/-- Control potentials $W_1, \dots, W_{2d} : \mathbb{T}^d \to \mathbb{R}$ of the $d$-dimensional
torus rotor system: in $0$-based indexing, $W_{2j}(x) = \sin\langle b_j, x\rangle$ and
$W_{2j+1}(x) = \cos\langle b_j, x\rangle$ for $j \in \mathrm{Fin}\,d$. -/
@[expose] def rotorPotentials (d : ℕ) (k : Fin (2 * d))
    (x : Fin d → AddCircle (2 * Real.pi)) : ℝ :=
  let j : Fin d := ⟨k.val / 2, by omega⟩
  if k.val % 2 = 0 then
    (fourier 1 (rotorPhase d j x)).im
  else
    (fourier 1 (rotorPhase d j x)).re

/-- Definitional unfolding of `rotorPotentials`. -/
theorem rotorPotentials_def (d : ℕ) (k : Fin (2 * d)) (x : Fin d → AddCircle (2 * Real.pi)) :
    rotorPotentials d k x =
      if k.val % 2 = 0 then
        (fourier 1 (rotorPhase d ⟨k.val / 2, by omega⟩ x)).im
      else
        (fourier 1 (rotorPhase d ⟨k.val / 2, by omega⟩ x)).re := rfl

private lemma fourier_one_two_pi_coe (θ : ℝ) :
    fourier 1 (θ : AddCircle (2 * Real.pi)) = Complex.exp (Complex.I * θ) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Even-indexed rotor potentials evaluate on lifted real coordinates to
$\sin\langle b_j, x\rangle$. -/
theorem rotorPotentials_even_coe {d : ℕ} (j : Fin d) (x : Fin d → ℝ) :
    rotorPotentials d ⟨2 * j.val, by omega⟩ (fun i ↦ (x i : AddCircle (2 * Real.pi))) =
      Real.sin (∑ i : Fin d, rotorFreq d j i * x i) := by
  have hmod : (2 * j.val) % 2 = 0 := by omega
  have hdiv : (⟨(2 * j.val) / 2, by omega⟩ : Fin d) = j := by ext; dsimp only; omega
  simp only [rotorPotentials_def, hmod, ↓reduceIte, hdiv, rotorPhase_coe, fourier_one_two_pi_coe]
  simpa [mul_comm Complex.I] using Complex.exp_ofReal_mul_I_im (∑ i : Fin d, rotorFreq d j i * x i)

/-- Odd-indexed rotor potentials evaluate on lifted real coordinates to
$\cos\langle b_j, x\rangle$. -/
theorem rotorPotentials_odd_coe {d : ℕ} (j : Fin d) (x : Fin d → ℝ) :
    rotorPotentials d ⟨2 * j.val + 1, by omega⟩ (fun i ↦ (x i : AddCircle (2 * Real.pi))) =
      Real.cos (∑ i : Fin d, rotorFreq d j i * x i) := by
  have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
  have hdiv : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin d) = j := by ext; dsimp only; omega
  simp only [rotorPotentials_def, hmod, ↓reduceIte, hdiv, rotorPhase_coe, fourier_one_two_pi_coe]
  simpa [mul_comm Complex.I] using Complex.exp_ofReal_mul_I_re (∑ i : Fin d, rotorFreq d j i * x i)

/-- Every rotor potential $W_k : \mathbb{T}^d \to \mathbb{R}$ is continuous. -/
theorem continuous_rotorPotentials (d : ℕ) (k : Fin (2 * d)) :
    Continuous (rotorPotentials d k) := by
  have hphase : Continuous (rotorPhase d ⟨k.val / 2, by omega⟩) := by
    unfold rotorPhase
    split_ifs
    · exact continuous_apply _
    · exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i
  unfold rotorPotentials; dsimp only; split_ifs
  · exact Complex.continuous_im.comp ((fourier 1).continuous.comp hphase)
  · exact Complex.continuous_re.comp ((fourier 1).continuous.comp hphase)

/-! ### Section 2: Free Schrödinger unitary group on $\mathbb{T} = \mathrm{AddCircle}(2\pi)$ -/

scoped instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have h : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma norm_freePhase (t : ℝ) (k : ℤ) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2)‖ = 1 := by
  have h : -Complex.I * (t : ℂ) * (k : ℂ) ^ 2 = -Complex.I * ((t * (k : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h]
  exact norm_exp_neg_I_mul_ofReal (t * (k : ℝ) ^ 2)

private def freePhaseSeqLI (t : ℝ) : lp (fun _ : ℤ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun c := ⟨fun k ↦ Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) * c k, by
    change Memℓp (fun k : ℤ ↦ Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) * c k) 2
    have hc : Memℓp (c : ℤ → ℂ) 2 := lp.memℓp c
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hc ⊢
    refine hc.congr fun k ↦ ?_
    rw [norm_mul, norm_freePhase, one_mul]⟩
  map_add' c₁ c₂ := by ext k; exact mul_add _ _ _
  map_smul' α c := by ext k; simp [mul_left_comm]
  norm_map' c := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    have h1 : ∀ d : lp (fun _ : ℤ ↦ ℂ) 2, ‖d‖ ^ 2 = ∑' k : ℤ, ‖d k‖ ^ 2 := fun d ↦ by
      have hs := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) d).tsum_eq.symm
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
    rw [h1, h1]
    refine tsum_congr fun k ↦ ?_
    change ‖Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) * c k‖ ^ 2 = ‖c k‖ ^ 2
    rw [norm_mul, norm_freePhase, one_mul]

private def freePhaseSeqLIE (t : ℝ) : lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearIsometryEquiv.ofLinearIsometry (freePhaseSeqLI t) (freePhaseSeqLI (-t)).toLinearMap
    (LinearMap.ext fun c ↦ by
      ext k
      change Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) *
        (Complex.exp (-Complex.I * ((-t : ℝ) : ℂ) * (k : ℂ) ^ 2) * c k) = c k
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : -Complex.I * (t : ℂ) * (k : ℂ) ^ 2 +
          -Complex.I * ((-t : ℝ) : ℂ) * (k : ℂ) ^ 2 = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, one_mul])
    (LinearMap.ext fun c ↦ by
      ext k
      change Complex.exp (-Complex.I * ((-t : ℝ) : ℂ) * (k : ℂ) ^ 2) *
        (Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) * c k) = c k
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : -Complex.I * ((-t : ℝ) : ℂ) * (k : ℂ) ^ 2 +
          -Complex.I * (t : ℂ) * (k : ℂ) ^ 2 = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, one_mul])

/-- The free Schrödinger unitary group $S_0(t) = e^{i t \partial_x^2}$ on
$L^2(\mathbb{T}, \mu_{\mathrm{Haar}})$, acting diagonally in the Fourier basis by multiplying the
$k$-th mode by $e^{-i t k^2}$. -/
def freeSchrodingerGroup (t : ℝ) :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
  fourierBasis.repr.trans ((freePhaseSeqLIE t).trans fourierBasis.repr.symm)

/-- Fourier coefficient formula for `freeSchrodingerGroup`. -/
@[simp]
theorem fourierBasis_repr_freeSchrodingerGroup (t : ℝ)
    (ψ : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) (k : ℤ) :
    fourierBasis.repr (freeSchrodingerGroup t ψ) k =
      Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) * fourierBasis.repr ψ k := by
  simp [freeSchrodingerGroup, freePhaseSeqLIE, freePhaseSeqLI]

/-- Action of `freeSchrodingerGroup` on the $k$-th Fourier basis mode. -/
@[simp]
theorem freeSchrodingerGroup_fourierLp (t : ℝ) (k : ℤ) :
    freeSchrodingerGroup t (@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ k) =
      Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) •
        @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ k := by
  apply fourierBasis.repr.injective
  ext m
  rw [fourierBasis_repr_freeSchrodingerGroup, map_smul, ← coe_fourierBasis,
    fourierBasis.repr_self]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hmk : m = k
  · subst hmk; simp
  · simp [Pi.single_eq_of_ne hmk]

@[simp]
theorem freeSchrodingerGroup_zero :
    freeSchrodingerGroup 0 =
      LinearIsometryEquiv.refl ℂ
        (Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) := by
  ext ψ : 1; apply fourierBasis.repr.injective; ext k; simp

theorem freeSchrodingerGroup_add (t s : ℝ) :
    freeSchrodingerGroup (t + s) = (freeSchrodingerGroup t).trans (freeSchrodingerGroup s) := by
  ext ψ : 1; apply fourierBasis.repr.injective; ext k
  simp only [LinearIsometryEquiv.trans_apply, fourierBasis_repr_freeSchrodingerGroup]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

@[simp]
theorem freeSchrodingerGroup_symm (t : ℝ) :
    (freeSchrodingerGroup t).symm = freeSchrodingerGroup (-t) := by
  ext ψ : 1; apply (freeSchrodingerGroup t).injective; rw [LinearIsometryEquiv.apply_symm_apply]
  have h := congrArg (fun U ↦ U ψ) (freeSchrodingerGroup_add (-t) t)
  simpa using h

/-- Strong continuity of the free Schrödinger unitary group on
$L^2(\mathbb{T}, \mu_{\mathrm{Haar}})$. -/
theorem continuous_freeSchrodingerGroup_apply
    (ψ : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    Continuous (fun t : ℝ ↦ freeSchrodingerGroup t ψ) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  let c : ℤ → ℂ := fun k ↦ (fourierBasis.repr ψ : ℤ → ℂ) k
  have hsum : Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) := by
    have hs := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (fourierBasis.repr ψ)).summable
    simpa only [c, ENNReal.toReal_ofNat, Real.rpow_two] using hs
  have hbound_sum : Summable (fun k : ℤ ↦ 4 * ‖c k‖ ^ 2) := hsum.mul_left 4
  have htend : Tendsto
      (fun t : ℝ ↦ ∑' k : ℤ,
        ‖(Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) -
            Complex.exp (-Complex.I * (t₀ : ℂ) * (k : ℂ) ^ 2)) * c k‖ ^ 2)
      (𝓝 t₀) (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun k ↦ ?_)
      (Eventually.of_forall fun t k ↦ ?_)
    · have hcont : Continuous (fun t : ℝ ↦
          ‖(Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) -
              Complex.exp (-Complex.I * (t₀ : ℂ) * (k : ℂ) ^ 2)) * c k‖ ^ 2) := by fun_prop
      simpa using hcont.tendsto t₀
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]; gcongr
      have hle : ‖Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) -
          Complex.exp (-Complex.I * (t₀ : ℂ) * (k : ℂ) ^ 2)‖ ≤ 2 := by
        calc ‖Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) -
              Complex.exp (-Complex.I * (t₀ : ℂ) * (k : ℂ) ^ 2)‖
          _ ≤ ‖Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2)‖ +
                ‖Complex.exp (-Complex.I * (t₀ : ℂ) * (k : ℂ) ^ 2)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_freePhase, norm_freePhase]; norm_num
      nlinarith [norm_nonneg (Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) -
        Complex.exp (-Complex.I * (t₀ : ℂ) * (k : ℂ) ^ 2))]
  rw [tsum_zero] at htend
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩; rw [dist_eq_norm]
  have hnorm_sq : ‖freeSchrodingerGroup t ψ - freeSchrodingerGroup t₀ ψ‖ ^ 2 =
      ∑' k : ℤ, ‖(Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) -
          Complex.exp (-Complex.I * (t₀ : ℂ) * (k : ℂ) ^ 2)) * c k‖ ^ 2 := by
    rw [← fourierBasis.repr.norm_map]
    have h1 := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (fourierBasis.repr (freeSchrodingerGroup t ψ - freeSchrodingerGroup t₀ ψ))).tsum_eq.symm
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    rw [h1]; refine tsum_congr fun k ↦ ?_
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, fourierBasis_repr_freeSchrodingerGroup,
      fourierBasis_repr_freeSchrodingerGroup, ← sub_mul]
  have hlt := hball ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _), ← hnorm_sq] at hlt
  nlinarith [norm_nonneg (freeSchrodingerGroup t ψ - freeSchrodingerGroup t₀ ψ)]

private lemma ae_vol_of_haar {p : AddCircle (2 * Real.pi) → Prop}
    (hp : ∀ᵐ x ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩, p x) :
    ∀ᵐ x ∂(volume : Measure (AddCircle (2 * Real.pi))), p x := by
  have h := Measure.ae_smul_measure hp (ENNReal.ofReal (2 * Real.pi))
  rwa [← AddCircle.volume_eq_smul_haarAddCircle] at h

private lemma ae_haar_of_vol {p : AddCircle (2 * Real.pi) → Prop}
    (hp : ∀ᵐ x ∂(volume : Measure (AddCircle (2 * Real.pi))), p x) :
    ∀ᵐ x ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩, p x := by
  have hv : (volume : Measure (AddCircle (2 * Real.pi))) =
      ENNReal.ofReal (2 * Real.pi) • @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ :=
    AddCircle.volume_eq_smul_haarAddCircle
  have hp' : ∀ᵐ x ∂(ENNReal.ofReal (2 * Real.pi) •
      @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩), p x := hv ▸ hp
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne').mp hp'

private def haarToVolLI :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) where
  toFun ψ := (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • (Lp.memLp ψ).of_haarAddCircle.toLp ψ
  map_add' ψ₁ ψ₂ := by
    rw [← smul_add]; congr 1; rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_vol_of_haar (Lp.coeFn_add ψ₁ ψ₂))
  map_smul' α ψ := by
    simp only [RingHom.id_apply]
    have hsmul : (Lp.memLp (α • ψ)).of_haarAddCircle.toLp (α • ψ) =
        α • (Lp.memLp ψ).of_haarAddCircle.toLp ψ := by
      rw [Lp.ext_iff]
      filter_upwards [(Lp.memLp (α • ψ)).of_haarAddCircle.coeFn_toLp,
        Lp.coeFn_smul α ((Lp.memLp ψ).of_haarAddCircle.toLp ψ),
        ae_vol_of_haar (Lp.coeFn_smul α ψ),
        (Lp.memLp ψ).of_haarAddCircle.coeFn_toLp] with x hx1 hx2 hx3 hx4
      simp only [Pi.smul_apply, smul_eq_mul] at hx2 hx3 ⊢
      rw [hx1, hx2, hx3, hx4]
    rw [hsmul, smul_comm]
  norm_map' ψ := by
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
    have hnorm : ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • (Lp.memLp ψ).of_haarAddCircle.toLp ψ‖ =
        ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)‖ *
          ‖(Lp.memLp ψ).of_haarAddCircle.toLp ψ‖ :=
      norm_smul _ _
    change ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • (Lp.memLp ψ).of_haarAddCircle.toLp ψ‖ =
      ‖ψ‖
    rw [hnorm, Lp.norm_def, Lp.norm_def]
    have hv := AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi)
    have hcongr : eLpNorm
        (((Lp.memLp ψ).of_haarAddCircle.toLp (ψ : AddCircle (2 * Real.pi) → ℂ)) :
          AddCircle (2 * Real.pi) → ℂ) 2 (volume : Measure (AddCircle (2 * Real.pi))) =
        eLpNorm (ψ : AddCircle (2 * Real.pi) → ℂ) 2
          (ENNReal.ofReal (2 * Real.pi) •
            @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
      rw [← hv]
      exact eLpNorm_congr_ae ((Lp.memLp ψ).of_haarAddCircle.coeFn_toLp)
    rw [hcongr, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne',
      smul_eq_mul, ENNReal.toReal_mul,
      show (ENNReal.ofReal (2 * Real.pi) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal =
          Real.sqrt (2 * Real.pi) by
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal Real.two_pi_pos.le,
          show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow],
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
      ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]

private def volToHaarLM :
    Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) →ₗ[ℂ]
      Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) where
  toFun φ := ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • (Lp.memLp φ).haarAddCircle.toLp φ
  map_add' φ₁ φ₂ := by
    rw [← smul_add]; congr 1; rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_haar_of_vol (Lp.coeFn_add φ₁ φ₂))
  map_smul' α φ := by
    simp only [RingHom.id_apply]
    have hsmul : (Lp.memLp (α • φ)).haarAddCircle.toLp (α • φ) =
        α • (Lp.memLp φ).haarAddCircle.toLp φ := by
      rw [Lp.ext_iff]
      filter_upwards [(Lp.memLp (α • φ)).haarAddCircle.coeFn_toLp,
        Lp.coeFn_smul α ((Lp.memLp φ).haarAddCircle.toLp φ),
        ae_haar_of_vol (Lp.coeFn_smul α φ),
        (Lp.memLp φ).haarAddCircle.coeFn_toLp] with x hx1 hx2 hx3 hx4
      simp only [Pi.smul_apply, smul_eq_mul] at hx2 hx3 ⊢
      rw [hx1, hx2, hx3, hx4]
    rw [hsmul, smul_comm]

private lemma coeFn_haarToVolLI
    (ψ : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    (haarToVolLI ψ : AddCircle (2 * Real.pi) → ℂ) =ᵐ[volume]
      fun x ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ψ x := by
  have h1 := Lp.coeFn_smul (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)
    ((Lp.memLp ψ).of_haarAddCircle.toLp ψ)
  have h2 := (Lp.memLp ψ).of_haarAddCircle.coeFn_toLp
  filter_upwards [h1, h2] with x hx1 hx2
  change ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) •
    (Lp.memLp ψ).of_haarAddCircle.toLp ψ : Lp ℂ 2 volume) x = _
  simp only [Pi.smul_apply, smul_eq_mul] at hx1
  rw [hx1, hx2]

private lemma coeFn_volToHaarLM
    (φ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    (volToHaarLM φ : AddCircle (2 * Real.pi) → ℂ) =ᵐ[
      @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩]
      fun x ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * φ x := by
  have h1 := Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
    ((Lp.memLp φ).haarAddCircle.toLp φ)
  have h2 := (Lp.memLp φ).haarAddCircle.coeFn_toLp
  filter_upwards [h1, h2] with x hx1 hx2
  change (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
    (Lp.memLp φ).haarAddCircle.toLp φ : Lp ℂ 2 AddCircle.haarAddCircle) x = _
  simp only [Pi.smul_apply, smul_eq_mul] at hx1
  rw [hx1, hx2]

/-- Isometric equivalence between $L^2(\mathbb{T}, \mu_{\mathrm{Haar}})$ and
$L^2(\mathbb{T}, \mathrm{volume})$ obtained by dividing by $\sqrt{2\pi}$. -/
def haarToVolL2 :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
  LinearIsometryEquiv.ofLinearIsometry haarToVolLI volToHaarLM
    (LinearMap.ext fun φ ↦ by
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
      have hc_inv : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) = 1 := by
        push_cast; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')
      rw [Lp.ext_iff]
      filter_upwards [coeFn_haarToVolLI (volToHaarLM φ),
        ae_vol_of_haar (coeFn_volToHaarLM φ)] with x hx1 hx2
      simp only [LinearMap.coe_comp, LinearIsometry.coe_toLinearMap, Function.comp_apply,
        LinearMap.id_apply]
      rw [hx1, hx2, ← mul_assoc, hc_inv, one_mul])
    (LinearMap.ext fun ψ ↦ by
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
      have hcinv_c : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) = 1 := by
        push_cast; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')
      rw [Lp.ext_iff]
      filter_upwards [coeFn_volToHaarLM (haarToVolLI ψ),
        ae_haar_of_vol (coeFn_haarToVolLI ψ)] with x hx1 hx2
      simp only [LinearMap.coe_comp, LinearIsometry.coe_toLinearMap, Function.comp_apply,
        LinearMap.id_apply]
      rw [hx1, hx2, ← mul_assoc, hcinv_c, one_mul])

theorem coeFn_haarToVolL2
    (ψ : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    (haarToVolL2 ψ : AddCircle (2 * Real.pi) → ℂ) =ᵐ[volume]
      fun x ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ψ x :=
  coeFn_haarToVolLI ψ

theorem coeFn_haarToVolL2_symm
    (φ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    (haarToVolL2.symm φ : AddCircle (2 * Real.pi) → ℂ) =ᵐ[
      @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩]
      fun x ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * φ x :=
  coeFn_volToHaarLM φ

/-- The free Schrödinger unitary group $S_0(t) = e^{i t \partial_x^2}$ on
$L^2(\mathbb{T}, \mathrm{volume})$. -/
@[expose] def freeSchrodingerVolGroup (t : ℝ) :
    Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
  haarToVolL2.symm.trans ((freeSchrodingerGroup t).trans haarToVolL2)

theorem freeSchrodingerVolGroup_apply (t : ℝ)
    (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    freeSchrodingerVolGroup t ψ =
      haarToVolL2 (freeSchrodingerGroup t (haarToVolL2.symm ψ)) := rfl

@[simp]
theorem freeSchrodingerVolGroup_zero :
    freeSchrodingerVolGroup 0 =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) := by
  ext ψ : 1; simp [freeSchrodingerVolGroup]

theorem freeSchrodingerVolGroup_add (t s : ℝ) :
    freeSchrodingerVolGroup (t + s) =
      (freeSchrodingerVolGroup t).trans (freeSchrodingerVolGroup s) := by
  ext ψ : 1; simp [freeSchrodingerVolGroup, freeSchrodingerGroup_add]

@[simp]
theorem freeSchrodingerVolGroup_symm (t : ℝ) :
    (freeSchrodingerVolGroup t).symm = freeSchrodingerVolGroup (-t) := by
  ext ψ : 1; simp [freeSchrodingerVolGroup]

/-- Strong continuity of `freeSchrodingerVolGroup` on $L^2(\mathbb{T}, \mathrm{volume})$. -/
theorem continuous_freeSchrodingerVolGroup_apply
    (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    Continuous (fun t : ℝ ↦ freeSchrodingerVolGroup t ψ) :=
  haarToVolL2.continuous.comp (continuous_freeSchrodingerGroup_apply (haarToVolL2.symm ψ))

/-- Joint continuity of `(t, ψ) ↦ freeSchrodingerVolGroup t ψ` on
$\mathbb{R} \times L^2(\mathbb{T})$. -/
theorem continuous_freeSchrodingerVolGroup_uncurry :
    Continuous (fun p : ℝ × Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) ↦
      freeSchrodingerVolGroup p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, ψ₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp
    (continuous_freeSchrodingerVolGroup_apply ψ₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun {p} hp ↦ ?_⟩
  rw [Prod.dist_eq] at hp
  have hpt : dist p.1 t₀ < δ₁ := (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
  have hpψ : dist p.2 ψ₀ < ε / 2 := (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _))
  have hpψ_norm : ‖p.2 - ψ₀‖ < ε / 2 := by rwa [← dist_eq_norm]
  rw [dist_eq_norm]
  calc ‖freeSchrodingerVolGroup p.1 p.2 - freeSchrodingerVolGroup t₀ ψ₀‖
    _ = ‖freeSchrodingerVolGroup p.1 (p.2 - ψ₀) +
          (freeSchrodingerVolGroup p.1 ψ₀ - freeSchrodingerVolGroup t₀ ψ₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖freeSchrodingerVolGroup p.1 (p.2 - ψ₀)‖ +
          ‖freeSchrodingerVolGroup p.1 ψ₀ - freeSchrodingerVolGroup t₀ ψ₀‖ := norm_add_le _ _
    _ = ‖p.2 - ψ₀‖ + dist (freeSchrodingerVolGroup p.1 ψ₀) (freeSchrodingerVolGroup t₀ ψ₀) := by
        rw [LinearIsometryEquiv.norm_map, dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add hpψ_norm (h₁ hpt)
    _ = ε := add_halves ε

/-! ### Bounded real potential multiplication operators and the exact torus propagator -/

private lemma ae_norm_le_lp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (V : Lp ℝ (∞ : ℝ≥0∞) μ) : ∀ᵐ x ∂μ, ‖V x‖ ≤ ‖V‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (V : α → ℝ)) (μ := μ)] with x hx
  have htop : eLpNormEssSup (V : α → ℝ) μ ≤ eLpNorm (V : α → ℝ) (∞ : ℝ≥0∞) μ :=
    eLpNormEssSup_le_eLpNorm_top
  have hlt : eLpNorm (V : α → ℝ) (∞ : ℝ≥0∞) μ < (∞ : ℝ≥0∞) := Lp.eLpNorm_lt_top V
  rw [Lp.norm_def, ← ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg),
    ENNReal.ofReal_toReal hlt.ne, ofReal_norm]
  exact hx.trans htop

private lemma memLp_mulLpTop (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    MemLp (fun x ↦ (V x : ℂ) * ψ x) 2 (volume : Measure (AddCircle (2 * Real.pi))) := by
  refine MemLp.of_le_mul (c := ‖V‖) (Lp.memLp ψ)
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable V)).mul
      (Lp.aestronglyMeasurable ψ)) ?_
  filter_upwards [ae_norm_le_lp_top V] with x hx
  rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Bounded $\mathbb{C}$-linear multiplication operator $\psi \mapsto V \psi$ on
$L^2(\mathbb{T}, \mathrm{volume})$ for $V \in L^\infty(\mathbb{T}, \mathbb{R})$. -/
def mulLpTopCLM (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi)))) :
    Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (memLp_mulLpTop V ψ).toLp (fun x ↦ (V x : ℂ) * ψ x)
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with x hx
        simp only [Pi.add_apply] at hx ⊢; rw [hx, mul_add]
      map_smul' := fun c ψ ↦ by
        simp only [RingHom.id_apply]; rw [← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c ψ] with x hx
        simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx, mul_left_comm] }
    ‖V‖ fun ψ ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [(memLp_mulLpTop V ψ).coeFn_toLp, ae_norm_le_lp_top V] with x hx1 hx2
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [hx1, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right hx2 (norm_nonneg _)

theorem coeFn_mulLpTopCLM (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    (mulLpTopCLM V ψ : AddCircle (2 * Real.pi) → ℂ) =ᵐ[volume] fun x ↦ (V x : ℂ) * ψ x :=
  (memLp_mulLpTop V ψ).coeFn_toLp

theorem norm_mulLpTopCLM_le (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi)))) :
    ‖mulLpTopCLM V‖ ≤ ‖V‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg V) _

theorem inner_mulLpTopCLM_self_re_im
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    (φ ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    ⟪mulLpTopCLM V φ, ψ⟫_ℂ = ⟪φ, mulLpTopCLM V ψ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulLpTopCLM V φ, coeFn_mulLpTopCLM V ψ] with x hx1 hx2
  simp only [RCLike.inner_apply, hx1, hx2, map_mul, Complex.conj_ofReal]; ring

private lemma memLp_mulCont (w : C(AddCircle (2 * Real.pi), ℝ))
    (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    MemLp (fun x ↦ (w x : ℂ) * ψ x) 2 (volume : Measure (AddCircle (2 * Real.pi))) := by
  refine MemLp.of_le_mul (c := ‖w‖) (Lp.memLp ψ)
    ((Complex.continuous_ofReal.comp w.continuous).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ)) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm x) (norm_nonneg _)

/-- Bounded $\mathbb{C}$-linear multiplication operator $\psi \mapsto w \psi$ on
$L^2(\mathbb{T}, \mathrm{volume})$ for $w \in C(\mathbb{T}, \mathbb{R})$. -/
def mulContCLM (w : C(AddCircle (2 * Real.pi), ℝ)) :
    Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (memLp_mulCont w ψ).toLp (fun x ↦ (w x : ℂ) * ψ x)
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with x hx
        simp only [Pi.add_apply] at hx ⊢; rw [hx, mul_add]
      map_smul' := fun c ψ ↦ by
        simp only [RingHom.id_apply]; rw [← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c ψ] with x hx
        simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx, mul_left_comm] }
    ‖w‖ fun ψ ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [(memLp_mulCont w ψ).coeFn_toLp] with x hx1
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [hx1, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm x) (norm_nonneg _)

theorem coeFn_mulContCLM (w : C(AddCircle (2 * Real.pi), ℝ))
    (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    (mulContCLM w ψ : AddCircle (2 * Real.pi) → ℂ) =ᵐ[volume] fun x ↦ (w x : ℂ) * ψ x :=
  (memLp_mulCont w ψ).coeFn_toLp

theorem norm_mulContCLM_le (w : C(AddCircle (2 * Real.pi), ℝ)) :
    ‖mulContCLM w‖ ≤ ‖w‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg w) _

theorem inner_mulContCLM_left (w : C(AddCircle (2 * Real.pi), ℝ))
    (φ ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    ⟪mulContCLM w φ, ψ⟫_ℂ = ⟪φ, mulContCLM w ψ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulContCLM w φ, coeFn_mulContCLM w ψ] with x hx1 hx2
  simp only [RCLike.inner_apply, hx1, hx2, map_mul, Complex.conj_ofReal]; ring

/-- Time-slice potential operator $B(u_s) = V + \sum_{j=1}^m u_{s,j} W_j$ on
$L^2(\mathbb{T}, \mathrm{volume})$. -/
def torusPotentialCLM (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (us : Fin m → ℝ) :
    Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
  mulLpTopCLM V + ∑ j : Fin m, (us j : ℂ) • mulContCLM (W j)

theorem torusPotentialCLM_apply
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (us : Fin m → ℝ)
    (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    torusPotentialCLM V W us ψ =
      mulLpTopCLM V ψ + ∑ j : Fin m, (us j : ℂ) • mulContCLM (W j) ψ := by
  unfold torusPotentialCLM; simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply]

theorem coeFn_torusPotentialCLM (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (us : Fin m → ℝ)
    (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    (torusPotentialCLM V W us ψ : AddCircle (2 * Real.pi) → ℂ) =ᵐ[volume]
      fun x ↦ ((V x + ∑ j : Fin m, us j * W j x : ℝ) : ℂ) * ψ x := by
  unfold torusPotentialCLM; rw [_root_.add_apply]
  have hsum : ∀ (s : Finset (Fin m)),
      ((∑ j ∈ s, (us j : ℂ) • mulContCLM (W j)) ψ : AddCircle (2 * Real.pi) → ℂ) =ᵐ[volume]
        fun x ↦ ∑ j ∈ s, (us j : ℂ) * ((W j x : ℂ) * ψ x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, _root_.zero_apply]; exact Lp.coeFn_zero _ _ _
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, _root_.add_apply, _root_.smul_apply]
      filter_upwards [Lp.coeFn_add ((us i : ℂ) • mulContCLM (W i) ψ)
          ((∑ j ∈ s, (us j : ℂ) • mulContCLM (W j)) ψ),
        Lp.coeFn_smul (us i : ℂ) (mulContCLM (W i) ψ),
        coeFn_mulContCLM (W i) ψ, ih] with x hx1 hx2 hx3 hx4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_insert hi] at hx1 hx2 ⊢
      rw [hx1, hx2, hx3, hx4]
  filter_upwards [Lp.coeFn_add (mulLpTopCLM V ψ) ((∑ j : Fin m, (us j : ℂ) • mulContCLM (W j)) ψ),
    coeFn_mulLpTopCLM V ψ, hsum Finset.univ] with x hx1 hx2 hx3
  rw [hx1, Pi.add_apply, hx2, hx3]; push_cast; rw [add_mul, Finset.sum_mul]; simp_rw [mul_assoc]

theorem inner_torusPotentialCLM_left
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (us : Fin m → ℝ)
    (φ ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    ⟪torusPotentialCLM V W us φ, ψ⟫_ℂ = ⟪φ, torusPotentialCLM V W us ψ⟫_ℂ := by
  unfold torusPotentialCLM
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, inner_add_left,
    inner_add_right, inner_sum, sum_inner, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_mulLpTopCLM_self_re_im, inner_mulContCLM_left]

theorem norm_torusPotentialCLM_le
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (us : Fin m → ℝ) :
    ‖torusPotentialCLM V W us‖ ≤ ‖V‖ + ∑ j : Fin m, |us j| * ‖W j‖ := by
  unfold torusPotentialCLM
  calc ‖mulLpTopCLM V + ∑ j : Fin m, (us j : ℂ) • mulContCLM (W j)‖
    _ ≤ ‖mulLpTopCLM V‖ + ‖∑ j : Fin m, (us j : ℂ) • mulContCLM (W j)‖ := norm_add_le _ _
    _ ≤ ‖V‖ + ∑ j : Fin m, ‖(us j : ℂ) • mulContCLM (W j)‖ :=
        add_le_add (norm_mulLpTopCLM_le V) (norm_sum_le _ _)
    _ ≤ ‖V‖ + ∑ j : Fin m, |us j| * ‖W j‖ := by
        gcongr with j; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_mulContCLM_le (W j)) (abs_nonneg _)

/-- Interaction-picture vector field
$F(s, \tilde\psi) = -i S_0(-s) B(u(s)) S_0(s) \tilde\psi$ on $L^2(\mathbb{T}, \mathrm{volume})$. -/
@[expose] def interactionVectorField
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (u : ℝ → Fin m → ℝ)
    (s : ℝ) (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
  (-Complex.I) • freeSchrodingerVolGroup (-s)
    (torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s ψ))

theorem interactionVectorField_apply
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (u : ℝ → Fin m → ℝ)
    (s : ℝ) (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    interactionVectorField V W u s ψ =
      (-Complex.I) • freeSchrodingerVolGroup (-s)
        (torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s ψ)) := rfl

/-- Pointwise Carathéodory Lipschitz weight
$\|V\|_{L^\infty} + \sum_{j=1}^m |u_j(s)|\,\|W_j\|_{C^0}$ for `interactionVectorField`. -/
@[expose] def interactionWeight
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (u : ℝ → Fin m → ℝ) (s : ℝ) : ℝ :=
  ‖V‖ + ∑ j : Fin m, |u s j| * ‖W j‖

lemma isCaratheodoryLipschitzOn_interactionVectorField
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ))
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin m → ℝ} (hu : IntegrableOn u (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (interactionVectorField V W u) 0 T
      (interactionWeight V W u) := by
  have hu_coord : ∀ j : Fin m, IntegrableOn (fun s ↦ u s j) (Icc 0 T) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).integrable_comp hu
  have hk_int : IntegrableOn (interactionWeight V W u) (Icc 0 T) :=
    (integrableOn_const (C := ‖V‖) (hs := measure_Icc_lt_top.ne)).add
      (integrable_finsetSum Finset.univ fun j _ ↦ (hu_coord j).norm.mul_const ‖W j‖)
  have hk_nn : ∀ s : ℝ, 0 ≤ interactionWeight V W u s := fun s ↦
    add_nonneg (norm_nonneg V) (Finset.sum_nonneg fun j _ ↦ by positivity)
  refine ⟨hT, hk_int, Eventually.of_forall hk_nn, fun ψ ↦ ?_, ?_,
    Eventually.of_forall fun s x y ↦ ?_⟩
  · have hdecomp : (fun s ↦ interactionVectorField V W u s ψ) = fun s ↦
        (-Complex.I) • freeSchrodingerVolGroup (-s) (mulLpTopCLM V (freeSchrodingerVolGroup s ψ)) +
          ∑ j : Fin m, (u s j : ℂ) • ((-Complex.I) •
            freeSchrodingerVolGroup (-s) (mulContCLM (W j) (freeSchrodingerVolGroup s ψ))) := by
      funext s
      simp only [interactionVectorField, torusPotentialCLM, _root_.add_apply, _root_.sum_apply,
        _root_.smul_apply, map_add, map_sum, LinearIsometryEquiv.map_smul, smul_add,
        Finset.smul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _)
    rw [hdecomp]
    have hcontV : Continuous (fun s : ℝ ↦
        (-Complex.I) • freeSchrodingerVolGroup (-s)
          (mulLpTopCLM V (freeSchrodingerVolGroup s ψ))) :=
      Continuous.const_smul (continuous_freeSchrodingerVolGroup_uncurry.comp
        (continuous_neg.prodMk
          ((mulLpTopCLM V).continuous.comp (continuous_freeSchrodingerVolGroup_apply ψ))))
        (-Complex.I)
    refine hcontV.aestronglyMeasurable.add (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_)
    have hcontW : Continuous (fun s : ℝ ↦
        (-Complex.I) • freeSchrodingerVolGroup (-s)
          (mulContCLM (W j) (freeSchrodingerVolGroup s ψ))) :=
      Continuous.const_smul (continuous_freeSchrodingerVolGroup_uncurry.comp
        (continuous_neg.prodMk
          ((mulContCLM (W j)).continuous.comp (continuous_freeSchrodingerVolGroup_apply ψ))))
        (-Complex.I)
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hu_coord j).aestronglyMeasurable).smul hcontW.aestronglyMeasurable
  · have hzero : (fun s ↦ interactionVectorField V W u s 0) = 0 := by
      funext s; simp [interactionVectorField]
    rw [hzero]; exact integrableOn_zero
  · have hlin : interactionVectorField V W u s x - interactionVectorField V W u s y =
        (-Complex.I) • freeSchrodingerVolGroup (-s)
          (torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s (x - y))) := by
      simp only [interactionVectorField, map_sub, smul_sub]
    rw [hlin, norm_smul, norm_neg, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map]
    calc ‖torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s (x - y))‖
      _ ≤ ‖torusPotentialCLM V W (u s)‖ * ‖freeSchrodingerVolGroup s (x - y)‖ :=
          (torusPotentialCLM V W (u s)).le_opNorm _
      _ ≤ interactionWeight V W u s * ‖x - y‖ := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_right (norm_torusPotentialCLM_le V W (u s)) (norm_nonneg _)

private lemma integrableOn_max_zero {m : ℕ} {T : ℝ} {u : ℝ → Fin m → ℝ}
    (hu : IntegrableOn u (Icc 0 T)) : IntegrableOn u (Icc 0 (max T 0)) := by
  rcases le_or_gt 0 T with hT | hT
  · rwa [max_eq_left hT]
  · rw [max_eq_right hT.le, Icc_self]; exact integrableOn_singleton (hx := by simp)

/-- Interaction-picture solution $\tilde\psi(t)$ on $[0, \max(T, 0)]$ solving
$\tilde\psi(t) = \psi_0 + \int_0^t (-i) S_0(-s) B(u(s)) S_0(s) \tilde\psi(s)\, \mathrm{d}s$. -/
def torusInteractionPropagator (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (T : ℝ)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
  (isCaratheodoryLipschitzOn_interactionVectorField V W (le_max_right T 0)
    (integrableOn_max_zero hu)).forwardSol ψ₀

/-- Exact unitary propagator $\psi(t) = S_0(t) \tilde\psi(t)$ of the controlled bilinear
Schrödinger PDE $i \partial_t \psi = (-\partial_x^2 + V + \sum_j u_j(t) W_j) \psi$ on
$L^2(\mathbb{T}, \mathrm{volume})$. -/
@[expose] def torusSchrodingerPropagator
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (T : ℝ)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) (t : ℝ) :
    Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
  freeSchrodingerVolGroup t (torusInteractionPropagator V W T u hu ψ₀ t)

/-- Definitional unfolding of `torusSchrodingerPropagator`. -/
theorem torusSchrodingerPropagator_def
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (T : ℝ)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) (t : ℝ) :
    torusSchrodingerPropagator V W T u hu ψ₀ t =
      freeSchrodingerVolGroup t (torusInteractionPropagator V W T u hu ψ₀ t) := rfl

@[simp]
theorem torusInteractionPropagator_zero
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (T : ℝ)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    torusInteractionPropagator V W T u hu ψ₀ 0 = ψ₀ :=
  (isCaratheodoryLipschitzOn_interactionVectorField V W (le_max_right T 0)
    (integrableOn_max_zero hu)).forwardSol_initial ψ₀

/-- Initial condition $\psi(0) = \psi_0$ for `torusSchrodingerPropagator`. -/
@[simp]
theorem torusSchrodingerPropagator_zero
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (T : ℝ)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    torusSchrodingerPropagator V W T u hu ψ₀ 0 = ψ₀ := by simp [torusSchrodingerPropagator]

theorem torusInteractionPropagator_eq_add_intervalIntegral
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    ∀ t ∈ Icc 0 T, torusInteractionPropagator V W T u hu ψ₀ t =
      ψ₀ + ∫ s in 0..t, interactionVectorField V W u s
        (torusInteractionPropagator V W T u hu ψ₀ s) := fun t ht ↦
  (isCaratheodoryLipschitzOn_interactionVectorField V W (le_max_right T 0)
    (integrableOn_max_zero hu)).forwardSol_eq_add_intervalIntegral ψ₀ t (by rwa [max_eq_left hT])

theorem continuousOn_torusInteractionPropagator
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (T : ℝ)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    ContinuousOn (torusInteractionPropagator V W T u hu ψ₀) (Icc 0 T) :=
  ((isCaratheodoryLipschitzOn_interactionVectorField V W (le_max_right T 0)
    (integrableOn_max_zero hu)).continuousOn_forwardSol ψ₀).mono
    (Icc_subset_Icc_right (le_max_left T 0))

private lemma continuousOn_freeSchrodingerVolGroup_comp
    {f : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))} {s : Set ℝ}
    (hf : ContinuousOn f s) : ContinuousOn (fun t ↦ freeSchrodingerVolGroup t (f t)) s :=
  Continuous.comp_continuousOn' (g := fun p : ℝ × Lp ℂ 2 volume ↦ freeSchrodingerVolGroup p.1 p.2)
    (f := fun t : ℝ ↦ (t, f t)) continuous_freeSchrodingerVolGroup_uncurry
    (continuousOn_id.prodMk hf)

/-- Continuity of `torusSchrodingerPropagator` on $[0, T]$. -/
theorem continuousOn_torusSchrodingerPropagator
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (T : ℝ)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    ContinuousOn (torusSchrodingerPropagator V W T u hu ψ₀) (Icc 0 T) := by
  have hfun : torusSchrodingerPropagator V W T u hu ψ₀ =
      fun t ↦ freeSchrodingerVolGroup t (torusInteractionPropagator V W T u hu ψ₀ t) :=
    funext (torusSchrodingerPropagator_def V W T u hu ψ₀)
  rw [hfun]
  exact continuousOn_freeSchrodingerVolGroup_comp
    (continuousOn_torusInteractionPropagator V W T u hu ψ₀)

private lemma interactionVectorField_smul
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (u : ℝ → Fin m → ℝ)
    (s : ℝ) (c : ℂ) (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    interactionVectorField V W u s (c • ψ) = c • interactionVectorField V W u s ψ := by
  simp only [interactionVectorField, map_smul]; exact smul_comm (-Complex.I) c _

private lemma interactionVectorField_add
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (u : ℝ → Fin m → ℝ)
    (s : ℝ) (ψ₁ ψ₂ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    interactionVectorField V W u s (ψ₁ + ψ₂) =
      interactionVectorField V W u s ψ₁ + interactionVectorField V W u s ψ₂ := by
  simp [interactionVectorField, map_add, smul_add]

/-- $\mathbb{C}$-homogeneity of `torusSchrodingerPropagator` in the initial state $\psi_0$. -/
theorem torusSchrodingerPropagator_smul
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T)) (c : ℂ)
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    torusSchrodingerPropagator V W T u hu (c • ψ₀) t =
      c • torusSchrodingerPropagator V W T u hu ψ₀ t := by
  unfold torusSchrodingerPropagator torusInteractionPropagator
  let hf := isCaratheodoryLipschitzOn_interactionVectorField V W (le_max_right T 0)
    (integrableOn_max_zero hu)
  have hsol_cont : ContinuousOn (fun r ↦ c • hf.forwardSol ψ₀ r) (Icc 0 (max T 0)) :=
    ContinuousOn.const_smul (hf.continuousOn_forwardSol ψ₀) c
  have hsol_int : ∀ r ∈ Icc 0 (max T 0), c • hf.forwardSol ψ₀ r =
        c • ψ₀ + ∫ s in 0..r, interactionVectorField V W u s (c • hf.forwardSol ψ₀ s) := by
    intro r hr; rw [hf.forwardSol_eq_add_intervalIntegral ψ₀ r hr, smul_add]; congr 1
    simp_rw [interactionVectorField_smul]; exact (intervalIntegral.integral_smul c _).symm
  have heq :=
    hf.eqOn_forwardSol_of_eq_add_intervalIntegral hsol_cont hsol_int (by rwa [max_eq_left hT])
  change freeSchrodingerVolGroup t (hf.forwardSol (c • ψ₀) t) =
    c • freeSchrodingerVolGroup t (hf.forwardSol ψ₀ t)
  rw [← heq, LinearIsometryEquiv.map_smul]

/-- Additivity of `torusSchrodingerPropagator` in the initial state. -/
theorem torusSchrodingerPropagator_add
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    torusSchrodingerPropagator V W T u hu (ψ₀ + ψ₁) t =
      torusSchrodingerPropagator V W T u hu ψ₀ t +
        torusSchrodingerPropagator V W T u hu ψ₁ t := by
  unfold torusSchrodingerPropagator torusInteractionPropagator
  let hf := isCaratheodoryLipschitzOn_interactionVectorField V W (le_max_right T 0)
    (integrableOn_max_zero hu)
  have hcont : ContinuousOn (fun r ↦ hf.forwardSol ψ₀ r + hf.forwardSol ψ₁ r) (Icc 0 (max T 0)) :=
    ContinuousOn.add (hf.continuousOn_forwardSol ψ₀) (hf.continuousOn_forwardSol ψ₁)
  have hint : ∀ r ∈ Icc 0 (max T 0), hf.forwardSol ψ₀ r + hf.forwardSol ψ₁ r = (ψ₀ + ψ₁) +
        ∫ s in 0..r, interactionVectorField V W u s
          (hf.forwardSol ψ₀ s + hf.forwardSol ψ₁ s) := fun r hr ↦ by
    have hi (z : Lp ℂ 2 volume) : IntervalIntegrable
        (fun s ↦ interactionVectorField V W u s (hf.forwardSol z s)) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hf.integrableOn_comp (hf.continuousOn_forwardSol z)).mono_set
          (Icc_subset_Icc_right hr.2))
    simp_rw [interactionVectorField_add]
    rw [intervalIntegral.integral_add (hi ψ₀) (hi ψ₁),
      hf.forwardSol_eq_add_intervalIntegral ψ₀ r hr,
      hf.forwardSol_eq_add_intervalIntegral ψ₁ r hr]; abel
  have heq := hf.eqOn_forwardSol_of_eq_add_intervalIntegral hcont hint (by rwa [max_eq_left hT])
  change freeSchrodingerVolGroup t (hf.forwardSol (ψ₀ + ψ₁) t) =
    freeSchrodingerVolGroup t (hf.forwardSol ψ₀ t) +
      freeSchrodingerVolGroup t (hf.forwardSol ψ₁ t)
  rw [← heq, map_add]

private lemma re_inner_interactionVectorField_self
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (u : ℝ → Fin m → ℝ)
    (s : ℝ) (ψ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    (⟪ψ, interactionVectorField V W u s ψ⟫_ℂ).re = 0 := by
  unfold interactionVectorField; rw [inner_smul_right]
  have hiso : ⟪ψ, freeSchrodingerVolGroup (-s)
      (torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s ψ))⟫_ℂ =
      ⟪freeSchrodingerVolGroup s ψ,
        torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s ψ)⟫_ℂ := by
    rw [← freeSchrodingerVolGroup_symm s]
    exact ((freeSchrodingerVolGroup s).inner_map_eq_flip ψ _).symm
  rw [hiso]; set z := freeSchrodingerVolGroup s ψ
  have hsymm : ⟪z, torusPotentialCLM V W (u s) z⟫_ℂ =
      conj ⟪z, torusPotentialCLM V W (u s) z⟫_ℂ := by
    rw [inner_conj_symm]; exact (inner_torusPotentialCLM_left V W (u s) z z).symm
  have him : (⟪z, torusPotentialCLM V W (u s) z⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hsymm.symm
  simp [Complex.mul_re, him]

/-- Unitarity of `torusSchrodingerPropagator`: the $L^2$-norm is conserved throughout $[0, T]$. -/
theorem norm_torusSchrodingerPropagator
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖torusSchrodingerPropagator V W T u hu ψ₀ t‖ = ‖ψ₀‖ := by
  let _ : InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :=
    InnerProductSpace.complexToReal
  rw [torusSchrodingerPropagator, LinearIsometryEquiv.norm_map]
  have hf := isCaratheodoryLipschitzOn_interactionVectorField V W hT hu
  let sol := torusInteractionPropagator V W T u hu ψ₀
  have hcont : ContinuousOn sol (Icc 0 T) := continuousOn_torusInteractionPropagator V W T u hu ψ₀
  have hsol : ∀ r ∈ Icc 0 T, sol r = ψ₀ + ∫ s in 0..r, interactionVectorField V W u s (sol s) :=
    torusInteractionPropagator_eq_add_intervalIntegral V W hT u hu ψ₀
  have hsol0 : sol 0 = ψ₀ := torusInteractionPropagator_zero V W T u hu ψ₀
  have hac_pair :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral (x := sol) hT
      (hf.integrableOn_comp hcont)).mpr fun r hr ↦ by rw [hsol0]; exact hsol r hr
  have hsq_ac : AbsolutelyContinuousOnInterval (fun r ↦ ‖sol r‖ ^ 2) 0 T :=
    hac_pair.1.comp_of_contDiffAt (φ := fun z : Lp ℂ 2 volume ↦ ‖z‖ ^ 2)
      fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt
  have hderiv_zero : ∀ᵐ r, r ∈ uIcc 0 T → HasDerivAt (fun s ↦ ‖sol s‖ ^ 2) 0 r := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hac_pair.2] with r hr hru
    have hd := (hr (uIcc_of_le hT ▸ hru)).norm_sq
    have hinner_eq : (Inner.rclikeToReal ℂ (Lp ℂ 2 volume)).inner (sol r)
        (interactionVectorField V W u r (sol r)) =
        (⟪sol r, interactionVectorField V W u r (sol r)⟫_ℂ).re := rfl
    rw [hinner_eq, re_inner_interactionVectorField_self, mul_zero] at hd; exact hd
  obtain ⟨C, hC⟩ := hsq_ac.const_of_ae_hasDerivAt_zero hderiv_zero
  have h0 : ‖sol 0‖ ^ 2 = C := hC 0 left_mem_uIcc
  have ht_sq : ‖sol t‖ ^ 2 = C := hC t (uIcc_of_le hT ▸ ht)
  rw [hsol0] at h0; exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp (ht_sq.trans h0.symm)

/-- Concatenation of two integrable controls on $[0, T_1]$ and $[0, T_2]$ is integrable on
$[0, T_1 + T_2]$. -/
theorem integrableOn_concatControl {m : ℕ} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {u₁ u₂ : ℝ → Fin m → ℝ} (hu₁ : IntegrableOn u₁ (Icc 0 T₁))
    (hu₂ : IntegrableOn u₂ (Icc 0 T₂)) :
    IntegrableOn (fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)) (Icc 0 (T₁ + T₂)) := by
  have hunion : Icc 0 (T₁ + T₂) = Icc 0 T₁ ∪ Ioc T₁ (T₁ + T₂) := by
    ext t; simp only [mem_Icc, mem_union, mem_Ioc]
    exact ⟨fun ⟨h0, h2⟩ ↦ le_or_gt t T₁ |>.imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, h2⟩),
      fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩) (fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩)⟩
  rw [hunion, integrableOn_union]
  refine ⟨hu₁.congr_fun (fun t ht ↦ by simp [ht.2]) measurableSet_Icc, ?_⟩
  have hpre : (fun t : ℝ ↦ t + (-T₁)) ⁻¹' Ioc 0 T₂ = Ioc T₁ (T₁ + T₂) := by
    ext t; simp only [mem_preimage, mem_Ioc, ← sub_eq_add_neg]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun t : ℝ ↦ t + (-T₁))
      (volume.restrict (Ioc T₁ (T₁ + T₂))) (volume.restrict (Ioc 0 T₂)) := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) (-T₁)).restrict_preimage
      (s := Ioc 0 T₂) measurableSet_Ioc
    rwa [hpre] at h
  have hshift : IntegrableOn (fun t ↦ u₂ (t - T₁)) (Ioc T₁ (T₁ + T₂)) := by
    change Integrable (u₂ ∘ fun t : ℝ ↦ t - T₁) (volume.restrict (Ioc T₁ (T₁ + T₂)))
    simpa only [← sub_eq_add_neg] using
      hmp.integrable_comp_of_integrable (hu₂.mono_set Ioc_subset_Icc_self)
  refine hshift.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc; simp [not_le.mpr ht.1]

/-- Time-concatenation property of `torusSchrodingerPropagator` across $[0, T_1]$ and
$[0, T_2]$. -/
theorem torusSchrodingerPropagator_concat
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ))
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {u₁ u₂ : ℝ → Fin m → ℝ} (hu₁ : IntegrableOn u₁ (Icc 0 T₁))
    (hu₂ : IntegrableOn u₂ (Icc 0 T₂))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    torusSchrodingerPropagator V W (T₁ + T₂)
        (fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁))
        (integrableOn_concatControl hT₁ hT₂ hu₁ hu₂) ψ₀ (T₁ + T₂) =
      torusSchrodingerPropagator V W T₂ u₂ hu₂
        (torusSchrodingerPropagator V W T₁ u₁ hu₁ ψ₀ T₁) T₂ := by
  let ucat : ℝ → Fin m → ℝ := fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)
  have hucat : IntegrableOn ucat (Icc 0 (T₁ + T₂)) := integrableOn_concatControl hT₁ hT₂ hu₁ hu₂
  have hT₁₂ : 0 ≤ T₁ + T₂ := add_nonneg hT₁ hT₂
  let ψ₁ := torusSchrodingerPropagator V W T₁ u₁ hu₁ ψ₀
  let w : ℝ → Lp ℂ 2 volume := fun t ↦
    if t ≤ T₁ then torusInteractionPropagator V W T₁ u₁ hu₁ ψ₀ t
    else freeSchrodingerVolGroup (-T₁)
      (torusInteractionPropagator V W T₂ u₂ hu₂ (ψ₁ T₁) (t - T₁))
  have hw_match : freeSchrodingerVolGroup (-T₁)
      (torusInteractionPropagator V W T₂ u₂ hu₂ (ψ₁ T₁) (T₁ - T₁)) =
      torusInteractionPropagator V W T₁ u₁ hu₁ ψ₀ T₁ := by
    rw [sub_self, torusInteractionPropagator_zero]; dsimp [ψ₁, torusSchrodingerPropagator]
    rw [← freeSchrodingerVolGroup_symm, LinearIsometryEquiv.symm_apply_apply]
  have hw_cont : ContinuousOn w (Icc 0 (T₁ + T₂)) := by
    rw [(Icc_union_Icc_eq_Icc hT₁ (by linarith : T₁ ≤ T₁ + T₂)).symm]
    refine ContinuousOn.union_of_isClosed
      ((continuousOn_torusInteractionPropagator V W T₁ u₁ hu₁ ψ₀).congr fun t ht ↦ by
        simp [w, ht.2])
      (((freeSchrodingerVolGroup (-T₁)).continuous.comp_continuousOn
        ((continuousOn_torusInteractionPropagator V W T₂ u₂ hu₂ (ψ₁ T₁)).comp
          (continuousOn_id.sub (continuousOn_const (c := T₁))) fun t ht ↦
            ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩)).congr fun t ht ↦ by
        dsimp [w]; split_ifs with hle
        · have ht_eq : t = T₁ := le_antisymm hle ht.1; subst ht_eq; exact hw_match.symm
        · rfl) isClosed_Icc isClosed_Icc
  have hf_cat := isCaratheodoryLipschitzOn_interactionVectorField V W hT₁₂ hucat
  have hw_sol : ∀ t ∈ Icc 0 (T₁ + T₂),
      w t = ψ₀ + ∫ s in 0..t, interactionVectorField V W ucat s (w s) := fun t ht ↦ by
    by_cases hle : t ≤ T₁
    · have ht₁ : t ∈ Icc 0 T₁ := ⟨ht.1, hle⟩
      have heq_t : w t = torusInteractionPropagator V W T₁ u₁ hu₁ ψ₀ t := by simp [w, hle]
      rw [heq_t, torusInteractionPropagator_eq_add_intervalIntegral V W hT₁ u₁ hu₁ ψ₀ t ht₁]
      congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le ht.1] at hs; have hs_le : s ≤ T₁ := hs.2.trans hle
      have hucat_s : ucat s = u₁ s := by simp [ucat, hs_le]
      have hw_s : w s = torusInteractionPropagator V W T₁ u₁ hu₁ ψ₀ s := by simp [w, hs_le]
      simp only [interactionVectorField, hucat_s, hw_s]
    · have ht_gt : T₁ < t := not_le.mp hle
      have hts : t - T₁ ∈ Icc 0 T₂ := ⟨by linarith, by linarith [ht.2]⟩
      have hint_cat : IntegrableOn (fun s ↦ interactionVectorField V W ucat s (w s))
          (Icc 0 (T₁ + T₂)) := hf_cat.integrableOn_comp hw_cont
      have hi1 : IntervalIntegrable (fun s ↦ interactionVectorField V W ucat s (w s))
          volume 0 T₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hT₁).mpr
            (hint_cat.mono_set (Icc_subset_Icc_right (by linarith)))
      have hi2 : IntervalIntegrable (fun s ↦ interactionVectorField V W ucat s (w s))
          volume T₁ t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht_gt.le).mpr
            (hint_cat.mono_set (Icc_subset_Icc hT₁ ht.2))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hpart1 : ψ₀ + (∫ s in 0..T₁, interactionVectorField V W ucat s (w s)) =
          torusInteractionPropagator V W T₁ u₁ hu₁ ψ₀ T₁ := by
        rw [torusInteractionPropagator_eq_add_intervalIntegral V W hT₁ u₁ hu₁ ψ₀ T₁ ⟨hT₁, le_rfl⟩]
        congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hT₁] at hs
        have hucat_s : ucat s = u₁ s := by simp [ucat, hs.2]
        have hw_s : w s = torusInteractionPropagator V W T₁ u₁ hu₁ ψ₀ s := by simp [w, hs.2]
        simp only [interactionVectorField, hucat_s, hw_s]
      have hpart2 : (∫ s in T₁..t, interactionVectorField V W ucat s (w s)) =
          freeSchrodingerVolGroup (-T₁)
            (∫ τ in 0..(t - T₁), interactionVectorField V W u₂ τ
              (torusInteractionPropagator V W T₂ u₂ hu₂ (ψ₁ T₁) τ)) := by
        have hcongr : (∫ s in T₁..t, interactionVectorField V W ucat s (w s)) =
            ∫ s in T₁..t, freeSchrodingerVolGroup (-T₁)
              (interactionVectorField V W u₂ (s - T₁)
                (torusInteractionPropagator V W T₂ u₂ hu₂ (ψ₁ T₁) (s - T₁))) := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
          rw [uIoc_of_le ht_gt.le] at hs; have hs_not : ¬ s ≤ T₁ := not_le.mpr hs.1
          have hucat_s : ucat s = u₂ (s - T₁) := by simp [ucat, hs_not]
          have hw_s : w s = freeSchrodingerVolGroup (-T₁)
              (torusInteractionPropagator V W T₂ u₂ hu₂ (ψ₁ T₁) (s - T₁)) := by simp [w, hs_not]
          simp only [interactionVectorField, hucat_s, hw_s, LinearIsometryEquiv.map_smul]; congr 1
          have hgrp1 : freeSchrodingerVolGroup (-s) =
              (freeSchrodingerVolGroup (-(s - T₁))).trans (freeSchrodingerVolGroup (-T₁)) := by
            rw [← freeSchrodingerVolGroup_add]; congr 1; ring
          have hgrp2 : freeSchrodingerVolGroup s (freeSchrodingerVolGroup (-T₁)
                (torusInteractionPropagator V W T₂ u₂ hu₂ (ψ₁ T₁) (s - T₁))) =
              freeSchrodingerVolGroup (s - T₁)
                (torusInteractionPropagator V W T₂ u₂ hu₂ (ψ₁ T₁) (s - T₁)) := by
            simpa [sub_eq_add_neg, add_comm] using (congrArg
              (fun U ↦ U (torusInteractionPropagator V W T₂ u₂ hu₂ (ψ₁ T₁) (s - T₁)))
              (freeSchrodingerVolGroup_add (-T₁) s)).symm
          rw [hgrp2, hgrp1, LinearIsometryEquiv.trans_apply]
        rw [hcongr]
        have hshift := intervalIntegral.integral_comp_sub_right
          (fun τ ↦ freeSchrodingerVolGroup (-T₁) (interactionVectorField V W u₂ τ
            (torusInteractionPropagator V W T₂ u₂ hu₂ (ψ₁ T₁) τ))) T₁ (a := T₁) (b := t)
        rw [sub_self] at hshift; rw [hshift]
        exact (freeSchrodingerVolGroup (-T₁)).toLinearIsometry.intervalIntegral_comp_comm _
      rw [← add_assoc, hpart1, hpart2, ← hw_match, sub_self, torusInteractionPropagator_zero,
        ← map_add, ← torusInteractionPropagator_eq_add_intervalIntegral V W hT₂ u₂ hu₂ (ψ₁ T₁)
          (t - T₁) hts]; simp [w, hle]
  let hf_max := isCaratheodoryLipschitzOn_interactionVectorField V W (le_max_right (T₁ + T₂) 0)
    (integrableOn_max_zero hucat)
  have hmax_eq : max (T₁ + T₂) 0 = T₁ + T₂ := max_eq_left hT₁₂
  have hw_eq : w (T₁ + T₂) = torusInteractionPropagator V W (T₁ + T₂) ucat hucat ψ₀ (T₁ + T₂) :=
    hf_max.eqOn_forwardSol_of_eq_add_intervalIntegral
      (by rwa [hmax_eq] : ContinuousOn w (Icc 0 (max (T₁ + T₂) 0)))
      (by rwa [hmax_eq] : ∀ t ∈ Icc 0 (max (T₁ + T₂) 0),
        w t = ψ₀ + ∫ s in 0..t, interactionVectorField V W ucat s (w s))
      ⟨hT₁₂, le_max_left _ _⟩
  change freeSchrodingerVolGroup (T₁ + T₂)
    (torusInteractionPropagator V W (T₁ + T₂) ucat hucat ψ₀ (T₁ + T₂)) = _
  rw [← hw_eq]
  by_cases hT₂_zero : T₂ = 0
  · subst hT₂_zero; simp [w, ψ₁, torusSchrodingerPropagator]
  · have hnot : ¬ T₁ + T₂ ≤ T₁ := by linarith [lt_of_le_of_ne hT₂ (Ne.symm hT₂_zero)]
    simp only [w, hnot, ↓reduceIte, add_sub_cancel_left]
    rw [freeSchrodingerVolGroup_add T₁ T₂, LinearIsometryEquiv.trans_apply,
      ← freeSchrodingerVolGroup_symm T₁, LinearIsometryEquiv.apply_symm_apply]; rfl

end Papers.arxiv_2503_14450
