module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Papers.arxiv_2508_18412.HermiteBasis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Vlasov–Poisson Systems, Moment Hierarchy, Convection/Source Matrices, and Bounds

This module formalizes the $d$-dimensional and one-dimensional Vlasov–Poisson systems, the
macroscopic Euler–Poisson balance laws, the Hermite moment hierarchy and its vector-matrix
representation, spectral and determinantal properties of the convection and source matrices, the
spatial-velocity $L^2$ perturbation estimate, and the kinetic/moment control formulations from
Sections 1–2 of `arXiv:2508.18412v1`, proven under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_18412.isVlasovPoissonSol`,
  `Papers.arxiv_2508_18412.homogeneous_equilibrium_isVlasovPoissonSol`: $d$-dimensional
  Vlasov–Poisson system (`eq:vlasov poisson`) and charge-neutrality equilibrium theorem.
- `Papers.arxiv_2508_18412.isVlasovPoisson1DSol`: predicate for classical solutions of the 1D
  Vlasov–Poisson system (`eq:1d vlasov poisson`).
- `Papers.arxiv_2508_18412.homogeneous_equilibrium_isVlasovPoisson1DSol`: any spatially
  homogeneous velocity profile $\mu(v)$ satisfying charge neutrality
  $\int \mu(v)\,dv = \rho_{\mathrm{ion}}$ is a stationary equilibrium with $E = \phi = H = 0$.
- `Papers.arxiv_2508_18412.eulerPoisson_mass_balance`,
  `Papers.arxiv_2508_18412.eulerPoisson_momentum_balance`,
  `Papers.arxiv_2508_18412.eulerPoisson_energy_balance`: macroscopic Euler–Poisson balance laws
  (`eq:Euler Poisson`).
- `Papers.arxiv_2508_18412.convectionMatrix`, `Papers.arxiv_2508_18412.sourceMatrix`:
  tridiagonal convection matrix $A_N$ (`eq:mom convec mat`) and lower-subdiagonal source matrix
  $D_N$ (`eq:mom source mat`).
- `Papers.arxiv_2508_18412.convectionMatrix_isHermitian`,
  `Papers.arxiv_2508_18412.det_convectionMatrix_add_two`,
  `Papers.arxiv_2508_18412.det_convectionMatrix_even`,
  `Papers.arxiv_2508_18412.det_convectionMatrix_odd_ne_zero`,
  `Papers.arxiv_2508_18412.convectionMatrix_even_zero_eigenvalue`,
  `Papers.arxiv_2508_18412.convectionMatrix_odd_eigenvalue_ne_zero`: symmetry/hyperbolicity,
  determinantal parity, and eigenvalue zero/non-zero properties of $A_N$.
- `Papers.arxiv_2508_18412.vp_moment_eqn`, `Papers.arxiv_2508_18412.vp_moment_eqn_of_pde`,
  `Papers.arxiv_2508_18412.vp_moment_sys`: infinite and truncated-vector Hermite moment equations
  (`eq:VP moment eqn`, `eq:VP moment sys`).
- `Papers.arxiv_2508_18412.l2_perturb_le_tsum_moment_sq`: spatial-velocity $L^2$ perturbation
  bound in terms of Hermite moment deviations (`eq:L^2 perturb bound`).
- `Papers.arxiv_2508_18412.vpControlObjective`,
  `Papers.arxiv_2508_18412.infiniteMomentControlObjective`,
  `Papers.arxiv_2508_18412.isInfiniteMomentSol`,
  `Papers.arxiv_2508_18412.vpControlObjective_le_infiniteMomentControlObjective`: full kinetic
  and infinite moment control objectives (`obj`, `eq:optimization with VP`,
  `eq:optimization with moments`).
- `Papers.arxiv_2508_18412.momentControlObjective`,
  `Papers.arxiv_2508_18412.isTruncatedMomentSol`: truncated moment control objective and PDE
  constraints (`eq:optimization with truncated moments`).

## Source correspondence

- $d$-dimensional and 1D Vlasov–Poisson systems and homogeneous equilibria (`eq:vlasov poisson`,
  `eq:1d vlasov poisson`, Section 1, lines 190–210, 232–241): `isVlasovPoissonSol`,
  `homogeneous_equilibrium_isVlasovPoissonSol`, `isVlasovPoisson1DSol`,
  `homogeneous_equilibrium_isVlasovPoisson1DSol`.
- Macroscopic Euler–Poisson equations (`eq:Euler Poisson`, Section 1, lines 252–264):
  `eulerPoisson_mass_balance`, `eulerPoisson_momentum_balance`, `eulerPoisson_energy_balance`.
- Hermite moment hierarchy and vector-matrix form (`eq:VP moment eqn`, `eq:VP moment sys`,
  Section 2, lines 372–384): `vp_moment_eqn`, `vp_moment_eqn_of_pde`, `vp_moment_sys`.
- Convection and source matrices, symmetry, eigenvalues, and determinant parity
  (`eq:mom convec mat`, `eq:mom source mat`, Section 2, lines 386–426): `convectionMatrix`,
  `sourceMatrix`, `convectionMatrix_eq_sourceMatrix_add_transpose`,
  `convectionMatrix_isHermitian`, `det_convectionMatrix_zero`, `det_convectionMatrix_one`,
  `det_convectionMatrix_add_two`, `det_convectionMatrix_even`, `det_convectionMatrix_odd_ne_zero`,
  `convectionMatrix_even_zero_eigenvalue`, `convectionMatrix_odd_eigenvalue_ne_zero`.
- Spatial-velocity $L^2$ perturbation bound (`eq:L^2 perturb bound`, Section 2, lines 431–439):
  `vel_l2_le_weightedVelNormSq`, `vel_l2_le_tsum_sq_hermiteMoment`, `l2_perturb_le_tsum_moment_sq`.
- Kinetic, infinite moment, and truncated moment control problems (`obj`,
  `eq:optimization with moments`, `eq:optimization with VP`,
  `eq:optimization with truncated moments`, Section 1–2, lines 222–224, 445–507):
  `vpControlObjective`, `infiniteMomentControlObjective`, `isInfiniteMomentSol`,
  `vpControlObjective_le_infiniteMomentControlObjective`, `momentControlObjective`,
  `momentControlObjective_nonneg`, `isTruncatedMomentSol`,
  `homogeneous_equilibrium_isTruncatedMomentSol`.

## Formalization Notes

- In `eq:Euler Poisson` (`main_v1.tex:259`), the macroscopic energy equation is written with zero
  right-hand side $\partial_t \mathcal{E} + \partial_x((\mathcal{E}+p)u + q) = 0$; integrating
  $\frac{v^2}{2}(E+H)\partial_v f$ by parts yields the exact Lorentz/electrostatic work source
  term $\rho u(E+H)$, formalized in `eulerPoisson_energy_balance`.
- In the Section 2 footnote (`main_v1.tex:413`), the principal-minor determinant recurrence omits
  the minus sign from the $2 \times 2$ antidiagonal block; the exact recurrence for $A_N$ is
  $\det(A_{N+2}) = -(N+2)\det(A_N)$, formalized in `det_convectionMatrix_add_two`.
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Matrix Finset

/-! ### 1. Vlasov–Poisson Systems and Macroscopic Euler–Poisson Balance Laws -/

/-- Classical solution predicate for the $d$-dimensional Vlasov–Poisson system (`eq:vlasov poisson`,
`main_v1.tex:190-202`):
$\partial_t f + \mathbf{v} \cdot \nabla_{\mathbf{x}} f +$
$\mathbf{E} \cdot \nabla_{\mathbf{v}} f = 0$,
$\mathbf{E} = -\nabla_{\mathbf{x}} \phi$, and
$\nabla_{\mathbf{x}} \cdot \mathbf{E} = \rho - \rho_{\mathrm{ion}}$ with
$\rho(\mathbf{x}, t) = \int_{\mathbb{R}^d} f(\mathbf{x}, \mathbf{v}, t)\,d\mathbf{v}$. -/
def isVlasovPoissonSol (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_ion : ℝ) : Prop :=
  (∀ x v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, DifferentiableAt ℝ (fun s ↦ f x v s) t) ∧
  (∀ x v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, DifferentiableAt ℝ (fun y ↦ f y v t) x) ∧
  (∀ x v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, DifferentiableAt ℝ (fun w ↦ f x w t) v) ∧
  (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, DifferentiableAt ℝ (fun y ↦ φ y t) x) ∧
  (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, DifferentiableAt ℝ (fun y ↦ E y t) x) ∧
  (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ f x v t) volume) ∧
  (∀ x v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
    deriv (fun s ↦ f x v s) t +
      fderiv ℝ (fun y ↦ f y v t) x v +
      fderiv ℝ (fun w ↦ f x w t) v (E x t) = 0) ∧
  (∀ x w : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
    inner ℝ (E x t) w = -fderiv ℝ (fun y ↦ φ y t) x w) ∧
  (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (fun y ↦ E y t) x).toLinearMap =
      (∫ v : EuclideanSpace ℝ (Fin d), f x v t) - ρ_ion)

theorem isVlasovPoissonSol_def (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ρ_ion : ℝ) :
    isVlasovPoissonSol d f E φ ρ_ion =
      ((∀ x v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, DifferentiableAt ℝ (fun s ↦ f x v s) t) ∧
      (∀ x v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, DifferentiableAt ℝ (fun y ↦ f y v t) x) ∧
      (∀ x v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, DifferentiableAt ℝ (fun w ↦ f x w t) v) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, DifferentiableAt ℝ (fun y ↦ φ y t) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, DifferentiableAt ℝ (fun y ↦ E y t) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ f x v t) volume) ∧
      (∀ x v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
        deriv (fun s ↦ f x v s) t +
          fderiv ℝ (fun y ↦ f y v t) x v +
          fderiv ℝ (fun w ↦ f x w t) v (E x t) = 0) ∧
      (∀ x w : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
        inner ℝ (E x t) w = -fderiv ℝ (fun y ↦ φ y t) x w) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y ↦ E y t) x).toLinearMap =
          (∫ v : EuclideanSpace ℝ (Fin d), f x v t) - ρ_ion)) := by
  unfold isVlasovPoissonSol; rfl

/-- Any spatially homogeneous velocity distribution $\mu(\mathbf{v})$ satisfying charge
neutrality $\int_{\mathbb{R}^d} \mu(\mathbf{v})\,d\mathbf{v} = \rho_{\mathrm{ion}}$ solves
`eq:vlasov poisson` with $\mathbf{E} = 0$ and $\phi = 0$ (`main_v1.tex:206-210`). -/
theorem homogeneous_equilibrium_isVlasovPoissonSol {d : ℕ}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ_ion : ℝ}
    (hμ_diff : Differentiable ℝ μ) (hμ_int : Integrable μ volume)
    (hneutral : ∫ v : EuclideanSpace ℝ (Fin d), μ v = ρ_ion) :
    isVlasovPoissonSol d (fun _ v _ ↦ μ v) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ρ_ion := by
  refine ⟨fun _ v _ ↦ differentiableAt_const (μ v),
    fun _ v _ ↦ differentiableAt_const (μ v),
    fun _ v _ ↦ hμ_diff v,
    fun _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ differentiableAt_const (0 : EuclideanSpace ℝ (Fin d)),
    fun _ _ ↦ hμ_int,
    fun _ v _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · simp
  · simp
  · have hconst : (fun y : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) = 0 := rfl
    simp [hconst, hneutral]

/-- Classical solution predicate for the 1D Vlasov–Poisson system (`eq:1d vlasov poisson`,
`main_v1.tex:232-241`):
$\partial_t f + v\partial_x f + (E + H)\partial_v f = 0$, $E = -\partial_x\phi$, and
$\partial_x E = \rho - \rho_{\mathrm{ion}}$ with $\rho(x,t) = \int_{\mathbb{R}} f(x,v,t)\,dv$. -/
def isVlasovPoisson1DSol (f : ℝ → ℝ → ℝ → ℝ) (E φ H : ℝ → ℝ → ℝ) (ρ_ion : ℝ) : Prop :=
  (∀ x v t : ℝ, DifferentiableAt ℝ (fun s ↦ f x v s) t) ∧
  (∀ x v t : ℝ, DifferentiableAt ℝ (fun y ↦ f y v t) x) ∧
  (∀ x v t : ℝ, DifferentiableAt ℝ (fun w ↦ f x w t) v) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ φ y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ E y t) x) ∧
  (∀ x t : ℝ, Integrable (fun v ↦ f x v t) volume) ∧
  (∀ x v t : ℝ,
    deriv (fun s ↦ f x v s) t + v * deriv (fun y ↦ f y v t) x +
      (E x t + H x t) * deriv (fun w ↦ f x w t) v = 0) ∧
  (∀ x t : ℝ, E x t = -deriv (fun y ↦ φ y t) x) ∧
  (∀ x t : ℝ, deriv (fun y ↦ E y t) x = macroDensity (fun v ↦ f x v t) - ρ_ion)

theorem isVlasovPoisson1DSol_def (f : ℝ → ℝ → ℝ → ℝ) (E φ H : ℝ → ℝ → ℝ) (ρ_ion : ℝ) :
    isVlasovPoisson1DSol f E φ H ρ_ion =
      ((∀ x v t : ℝ, DifferentiableAt ℝ (fun s ↦ f x v s) t) ∧
      (∀ x v t : ℝ, DifferentiableAt ℝ (fun y ↦ f y v t) x) ∧
      (∀ x v t : ℝ, DifferentiableAt ℝ (fun w ↦ f x w t) v) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ φ y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ E y t) x) ∧
      (∀ x t : ℝ, Integrable (fun v ↦ f x v t) volume) ∧
      (∀ x v t : ℝ,
        deriv (fun s ↦ f x v s) t + v * deriv (fun y ↦ f y v t) x +
          (E x t + H x t) * deriv (fun w ↦ f x w t) v = 0) ∧
      (∀ x t : ℝ, E x t = -deriv (fun y ↦ φ y t) x) ∧
      (∀ x t : ℝ, deriv (fun y ↦ E y t) x = macroDensity (fun v ↦ f x v t) - ρ_ion)) := by
  unfold isVlasovPoisson1DSol; rfl

/-- Any spatially homogeneous velocity distribution $\mu(v)$ satisfying charge neutrality
$\int_{\mathbb{R}} \mu(v)\,dv = \rho_{\mathrm{ion}}$ solves `eq:1d vlasov poisson` with
$E = 0$, $\phi = 0$, and $H = 0$ (`main_v1.tex:206-210`). -/
theorem homogeneous_equilibrium_isVlasovPoisson1DSol {μ : ℝ → ℝ} {ρ_ion : ℝ}
    (hμ_diff : Differentiable ℝ μ) (hμ_int : Integrable μ volume)
    (hneutral : macroDensity μ = ρ_ion) :
    isVlasovPoisson1DSol (fun _ v _ ↦ μ v) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ρ_ion := by
  refine ⟨fun _ v _ ↦ differentiableAt_const (μ v),
    fun _ v _ ↦ differentiableAt_const (μ v),
    fun _ v _ ↦ hμ_diff v,
    fun _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ hμ_int,
    fun _ v _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · simp
  · simp
  · simp [hneutral]

/-- Dominated differentiation under the integral sign for Hermite moments (`main_v1.tex:362-365`).
-/
theorem hasDerivAt_hermiteMoment_of_dominated {g g' : ℝ → ℝ → ℝ} {s₀ : ℝ} {n : ℕ}
    {bound : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg_meas : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (fun v ↦ g s v * normProbHermite n v) volume)
    (hg_int : Integrable (fun v ↦ g s₀ v * normProbHermite n v) volume)
    (hg'_meas : AEStronglyMeasurable (fun v ↦ g' s₀ v * normProbHermite n v) volume)
    (h_bound : ∀ᵐ v ∂volume, ∀ s ∈ Metric.ball s₀ ε,
      ‖g' s v * normProbHermite n v‖ ≤ bound v)
    (h_bound_int : Integrable bound volume)
    (h_diff : ∀ᵐ v ∂volume, ∀ s ∈ Metric.ball s₀ ε, HasDerivAt (fun r ↦ g r v) (g' s v) s) :
    HasDerivAt (fun s ↦ hermiteMoment n (g s))
      (∫ v : ℝ, g' s₀ v * normProbHermite n v) s₀ := by
  have hball : Metric.ball s₀ ε ∈ nhds s₀ := Metric.ball_mem_nhds s₀ hε
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s v ↦ g s v * normProbHermite n v)
    (F' := fun s v ↦ g' s v * normProbHermite n v)
    hball hg_meas hg_int hg'_meas h_bound h_bound_int ?_).2
  · have hfn : (fun s ↦ hermiteMoment n (g s)) =
        fun s ↦ ∫ v : ℝ, g s v * normProbHermite n v := by
      ext s; exact hermiteMoment_def n (g s)
    rw [hfn]
    exact hmain
  · filter_upwards [h_diff] with v hv s hs
    exact (hv s hs).mul_const (normProbHermite n v)

/-- Scalar Hermite moment hierarchy (`eq:VP moment eqn`, `main_v1.tex:372-380`):
$\partial_t m_n + \sqrt{n}\partial_x m_{n-1} + \sqrt{n+1}\partial_x m_{n+1}
= \sqrt{n}(E + H) m_{n-1}$ for all $n \in \mathbb{N}$ (at $n = 0$, $\sqrt{0} = 0$ recovers
$\partial_t m_0 + \partial_x m_1 = 0$). -/
theorem vp_moment_eqn {f : ℝ → ℝ → ℝ → ℝ} {E H : ℝ → ℝ → ℝ} {x t : ℝ} (n : ℕ)
    (hvp : ∀ v : ℝ,
      deriv (fun s ↦ f x v s) t + v * deriv (fun y ↦ f y v t) x +
        (E x t + H x t) * deriv (fun w ↦ f x w t) v = 0)
    (hfv_diff : ∀ v : ℝ, DifferentiableAt ℝ (fun w ↦ f x w t) v)
    (h_ibp_uv' : Integrable (fun v ↦ normProbHermite n v * deriv (fun w ↦ f x w t) v) volume)
    (h_ibp_u'v : Integrable (fun v ↦
      (Real.sqrt (n : ℝ) * normProbHermite (n - 1) v) * f x v t) volume)
    (h_ibp_uv : Integrable (fun v ↦ normProbHermite n v * f x v t) volume)
    (ht_int : Integrable (fun v ↦ normProbHermite n v * deriv (fun s ↦ f x v s) t) volume)
    (hx_int_prev : Integrable (fun v ↦
      normProbHermite (n - 1) v * deriv (fun y ↦ f y v t) x) volume)
    (hx_int_next : Integrable (fun v ↦
      normProbHermite (n + 1) v * deriv (fun y ↦ f y v t) x) volume)
    (ht_deriv : HasDerivAt (fun s ↦ hermiteMoment n (fun v ↦ f x v s))
      (∫ v : ℝ, deriv (fun s ↦ f x v s) t * normProbHermite n v) t)
    (hx_deriv_prev : HasDerivAt (fun y ↦ hermiteMoment (n - 1) (fun v ↦ f y v t))
      (∫ v : ℝ, deriv (fun y ↦ f y v t) x * normProbHermite (n - 1) v) x)
    (hx_deriv_next : HasDerivAt (fun y ↦ hermiteMoment (n + 1) (fun v ↦ f y v t))
      (∫ v : ℝ, deriv (fun y ↦ f y v t) x * normProbHermite (n + 1) v) x) :
    deriv (fun s ↦ hermiteMoment n (fun v ↦ f x v s)) t +
      Real.sqrt (n : ℝ) * deriv (fun y ↦ hermiteMoment (n - 1) (fun v ↦ f y v t)) x +
      Real.sqrt ((n : ℝ) + 1) * deriv (fun y ↦ hermiteMoment (n + 1) (fun v ↦ f y v t)) x =
    Real.sqrt (n : ℝ) * (E x t + H x t) * hermiteMoment (n - 1) (fun v ↦ f x v t) := by
  have hibp : ∫ v : ℝ, normProbHermite n v * deriv (fun w ↦ f x w t) v =
      -(Real.sqrt (n : ℝ) * hermiteMoment (n - 1) (fun v ↦ f x v t)) := by
    have h := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := normProbHermite n) (u' := fun v ↦ Real.sqrt (n : ℝ) * normProbHermite (n - 1) v)
      (v := fun w ↦ f x w t) (v' := fun w ↦ deriv (fun z ↦ f x z t) w)
      (fun v _ ↦ hasDerivAt_normProbHermite n v)
      (fun w _ ↦ (hfv_diff w).hasDerivAt)
      h_ibp_uv' h_ibp_u'v h_ibp_uv
    have hr : (fun v : ℝ ↦ (Real.sqrt (n : ℝ) * normProbHermite (n - 1) v) * f x v t) =
        fun v : ℝ ↦ Real.sqrt (n : ℝ) * (f x v t * normProbHermite (n - 1) v) := by
      ext v; ring
    rw [h, hr, integral_const_mul, hermiteMoment_def]
  have hconv_rew : (fun v : ℝ ↦ normProbHermite n v * (v * deriv (fun y ↦ f y v t) x)) =
      fun v : ℝ ↦
        Real.sqrt ((n : ℝ) + 1) * (normProbHermite (n + 1) v * deriv (fun y ↦ f y v t) x) +
        Real.sqrt (n : ℝ) * (normProbHermite (n - 1) v * deriv (fun y ↦ f y v t) x) := by
    ext v
    have hrec := normProbHermite_three_term_rec n v
    calc
      normProbHermite n v * (v * deriv (fun y ↦ f y v t) x)
          = (v * normProbHermite n v) * deriv (fun y ↦ f y v t) x := by ring
      _ = (Real.sqrt ((n : ℝ) + 1) * normProbHermite (n + 1) v +
            Real.sqrt (n : ℝ) * normProbHermite (n - 1) v) * deriv (fun y ↦ f y v t) x := by
          congr 1
          linarith
      _ = Real.sqrt ((n : ℝ) + 1) * (normProbHermite (n + 1) v * deriv (fun y ↦ f y v t) x) +
            Real.sqrt (n : ℝ) * (normProbHermite (n - 1) v * deriv (fun y ↦ f y v t) x) := by
          ring
  have hconv_int : Integrable (fun v : ℝ ↦
      normProbHermite n v * (v * deriv (fun y ↦ f y v t) x)) volume := by
    rw [hconv_rew]
    exact (hx_int_next.const_mul _).add (hx_int_prev.const_mul _)
  have hsum_int :
      ∫ v : ℝ, normProbHermite n v * (deriv (fun s ↦ f x v s) t +
        v * deriv (fun y ↦ f y v t) x + (E x t + H x t) * deriv (fun w ↦ f x w t) v) = 0 := by
    simp [hvp]
  have hsplit : (fun v : ℝ ↦ normProbHermite n v * (deriv (fun s ↦ f x v s) t +
      v * deriv (fun y ↦ f y v t) x + (E x t + H x t) * deriv (fun w ↦ f x w t) v)) =
      fun v : ℝ ↦ (normProbHermite n v * deriv (fun s ↦ f x v s) t +
        normProbHermite n v * (v * deriv (fun y ↦ f y v t) x)) +
        (E x t + H x t) * (normProbHermite n v * deriv (fun w ↦ f x w t) v) := by
    ext v; ring
  have h12_int : Integrable (fun v : ℝ ↦
      normProbHermite n v * deriv (fun s ↦ f x v s) t +
        normProbHermite n v * (v * deriv (fun y ↦ f y v t) x)) volume :=
    ht_int.add hconv_int
  rw [hsplit, integral_add h12_int (h_ibp_uv'.const_mul (E x t + H x t)),
    integral_add ht_int hconv_int, integral_const_mul, hibp] at hsum_int
  have hconv_val : ∫ v : ℝ, normProbHermite n v * (v * deriv (fun y ↦ f y v t) x) =
      Real.sqrt ((n : ℝ) + 1) * deriv (fun y ↦ hermiteMoment (n + 1) (fun v ↦ f y v t)) x +
      Real.sqrt (n : ℝ) * deriv (fun y ↦ hermiteMoment (n - 1) (fun v ↦ f y v t)) x := by
    rw [hconv_rew, integral_add (hx_int_next.const_mul _) (hx_int_prev.const_mul _),
      integral_const_mul, integral_const_mul, hx_deriv_next.deriv, hx_deriv_prev.deriv]
    have hc1 : (∫ v : ℝ, normProbHermite (n + 1) v * deriv (fun y ↦ f y v t) x) =
        ∫ v : ℝ, deriv (fun y ↦ f y v t) x * normProbHermite (n + 1) v := by
      congr 1 with v; ring
    have hc2 : (∫ v : ℝ, normProbHermite (n - 1) v * deriv (fun y ↦ f y v t) x) =
        ∫ v : ℝ, deriv (fun y ↦ f y v t) x * normProbHermite (n - 1) v := by
      congr 1 with v; ring
    rw [hc1, hc2]
  have ht_val : (∫ v : ℝ, normProbHermite n v * deriv (fun s ↦ f x v s) t) =
      deriv (fun s ↦ hermiteMoment n (fun v ↦ f x v s)) t := by
    rw [ht_deriv.deriv]
    congr 1 with v; ring
  rw [ht_val, hconv_val] at hsum_int
  linarith

/-- Scalar Hermite moment hierarchy (`eq:VP moment eqn`, `main_v1.tex:372-380`) derived directly
from a 1D Vlasov–Poisson solution `isVlasovPoisson1DSol`. -/
theorem vp_moment_eqn_of_pde {f : ℝ → ℝ → ℝ → ℝ} {E φ H : ℝ → ℝ → ℝ} {ρ_ion x t : ℝ} (n : ℕ)
    (hsol : isVlasovPoisson1DSol f E φ H ρ_ion)
    (h_ibp_uv' : Integrable (fun v ↦ normProbHermite n v * deriv (fun w ↦ f x w t) v) volume)
    (h_ibp_u'v : Integrable (fun v ↦
      (Real.sqrt (n : ℝ) * normProbHermite (n - 1) v) * f x v t) volume)
    (h_ibp_uv : Integrable (fun v ↦ normProbHermite n v * f x v t) volume)
    (ht_int : Integrable (fun v ↦ normProbHermite n v * deriv (fun s ↦ f x v s) t) volume)
    (hx_int_prev : Integrable (fun v ↦
      normProbHermite (n - 1) v * deriv (fun y ↦ f y v t) x) volume)
    (hx_int_next : Integrable (fun v ↦
      normProbHermite (n + 1) v * deriv (fun y ↦ f y v t) x) volume)
    (ht_deriv : HasDerivAt (fun s ↦ hermiteMoment n (fun v ↦ f x v s))
      (∫ v : ℝ, deriv (fun s ↦ f x v s) t * normProbHermite n v) t)
    (hx_deriv_prev : HasDerivAt (fun y ↦ hermiteMoment (n - 1) (fun v ↦ f y v t))
      (∫ v : ℝ, deriv (fun y ↦ f y v t) x * normProbHermite (n - 1) v) x)
    (hx_deriv_next : HasDerivAt (fun y ↦ hermiteMoment (n + 1) (fun v ↦ f y v t))
      (∫ v : ℝ, deriv (fun y ↦ f y v t) x * normProbHermite (n + 1) v) x) :
    deriv (fun s ↦ hermiteMoment n (fun v ↦ f x v s)) t +
      Real.sqrt (n : ℝ) * deriv (fun y ↦ hermiteMoment (n - 1) (fun v ↦ f y v t)) x +
      Real.sqrt ((n : ℝ) + 1) * deriv (fun y ↦ hermiteMoment (n + 1) (fun v ↦ f y v t)) x =
    Real.sqrt (n : ℝ) * (E x t + H x t) * hermiteMoment (n - 1) (fun v ↦ f x v t) := by
  rcases hsol with ⟨_, _, hfv_diff, _, _, _, hvp, _, _⟩
  exact vp_moment_eqn n (fun v ↦ hvp x v t) (fun v ↦ hfv_diff x v t)
    h_ibp_uv' h_ibp_u'v h_ibp_uv ht_int hx_int_prev hx_int_next
    ht_deriv hx_deriv_prev hx_deriv_next

/-- Macroscopic mass conservation (`eq:Euler Poisson`, `main_v1.tex:255`):
$\partial_t \rho + \partial_x(\rho u) = 0$, derived from the zeroth-order Hermite moment equation
$\partial_t m_0 + \partial_x m_1 = 0$. -/
theorem eulerPoisson_mass_balance {f : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hm0_eqn :
      deriv (fun s ↦ hermiteMoment 0 (fun v ↦ f x v s)) t +
        deriv (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x = 0)
    (hmom : ∀ y : ℝ, macroMomentum (fun v ↦ f y v t) = macroDensity (fun v ↦ f y v t) * u y t)
    (ht_diff0 : DifferentiableAt ℝ (fun s ↦ hermiteMoment 0 (fun v ↦ f x v s)) t)
    (hx_diff1 : DifferentiableAt ℝ (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x) :
    deriv (fun s ↦ macroDensity (fun v ↦ f x v s)) t +
      deriv (fun y ↦ macroDensity (fun v ↦ f y v t) * u y t) x = 0 := by
  let c0 : ℝ := Real.sqrt (Real.sqrt (2 * Real.pi))
  have hc0_pos : 0 < c0 := by positivity
  have hrho_fn : (fun s : ℝ ↦ macroDensity (fun v ↦ f x v s)) =
      fun s : ℝ ↦ c0 * hermiteMoment 0 (fun v ↦ f x v s) := by
    ext s
    rw [hermiteMoment_zero_eq_mass]
    simp only [c0]
    field_simp [hc0_pos.ne']
  have hmom_fn : (fun y : ℝ ↦ macroDensity (fun v ↦ f y v t) * u y t) =
      fun y : ℝ ↦ c0 * hermiteMoment 1 (fun v ↦ f y v t) := by
    ext y
    rw [← hmom y, hermiteMoment_one_eq_momentum]
    simp only [c0]
    field_simp [hc0_pos.ne']
  rw [hrho_fn, hmom_fn, deriv_const_mul c0 ht_diff0, deriv_const_mul c0 hx_diff1, ← mul_add,
    hm0_eqn, mul_zero]

/-- Macroscopic momentum balance (`eq:Euler Poisson`, `main_v1.tex:257`):
$\partial_t(\rho u) + \partial_x(\rho u^2 + p) = \rho(E + H)$, derived from the first-order
Hermite moment equation $\partial_t m_1 + \partial_x m_0 + \sqrt{2}\partial_x m_2 = (E+H)m_0$. -/
theorem eulerPoisson_momentum_balance {f : ℝ → ℝ → ℝ → ℝ} {E H u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hm1_eqn :
      deriv (fun s ↦ hermiteMoment 1 (fun v ↦ f x v s)) t +
        deriv (fun y ↦ hermiteMoment 0 (fun v ↦ f y v t)) x +
        Real.sqrt 2 * deriv (fun y ↦ hermiteMoment 2 (fun v ↦ f y v t)) x =
      (E x t + H x t) * hermiteMoment 0 (fun v ↦ f x v t))
    (hmom : ∀ y s : ℝ,
      macroMomentum (fun v ↦ f y v s) = macroDensity (fun v ↦ f y v s) * u y s)
    (h0_int : ∀ y : ℝ, Integrable (fun v ↦ f y v t) volume)
    (h1_int : ∀ y : ℝ, Integrable (fun v ↦ v * f y v t) volume)
    (h2_int : ∀ y : ℝ, Integrable (fun v ↦ v ^ 2 * f y v t) volume)
    (ht_diff1 : DifferentiableAt ℝ (fun s ↦ hermiteMoment 1 (fun v ↦ f x v s)) t)
    (hx_diff0 : DifferentiableAt ℝ (fun y ↦ hermiteMoment 0 (fun v ↦ f y v t)) x)
    (hx_diff2 : DifferentiableAt ℝ (fun y ↦ hermiteMoment 2 (fun v ↦ f y v t)) x) :
    deriv (fun s ↦ macroDensity (fun v ↦ f x v s) * u x s) t +
      deriv (fun y ↦ macroDensity (fun v ↦ f y v t) * u y t ^ 2 +
        macroPressure (fun v ↦ f y v t) (u y t)) x =
      macroDensity (fun v ↦ f x v t) * (E x t + H x t) := by
  let c0 : ℝ := Real.sqrt (Real.sqrt (2 * Real.pi))
  have hc0_pos : 0 < c0 := by positivity
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hmom_t : (fun s : ℝ ↦ macroDensity (fun v ↦ f x v s) * u x s) =
      fun s : ℝ ↦ c0 * hermiteMoment 1 (fun v ↦ f x v s) := by
    ext s
    rw [← hmom x s, hermiteMoment_one_eq_momentum]
    simp only [c0]
    field_simp [hc0_pos.ne']
  have hflux_x : (fun y : ℝ ↦ macroDensity (fun v ↦ f y v t) * u y t ^ 2 +
      macroPressure (fun v ↦ f y v t) (u y t)) =
      fun y : ℝ ↦ c0 * hermiteMoment 0 (fun v ↦ f y v t) +
        (c0 * Real.sqrt 2) * hermiteMoment 2 (fun v ↦ f y v t) := by
    ext y
    have he := macroEnergy_eq_half_pressure_add_kinetic (h0_int y) (h1_int y) (h2_int y) (hmom y t)
    have hm0 := hermiteMoment_zero_eq_mass (fun v ↦ f y v t)
    have hm2 := hermiteMoment_two_eq_energy (h0_int y) (h2_int y)
    have hsqrt_prod : Real.sqrt (2 * Real.sqrt (2 * Real.pi)) = c0 * Real.sqrt 2 := by
      simp only [c0]
      rw [Real.sqrt_mul (by positivity)]
      ring
    rw [hsqrt_prod] at hm2
    have hr0 : macroDensity (fun v ↦ f y v t) = c0 * hermiteMoment 0 (fun v ↦ f y v t) := by
      rw [hm0]; simp only [c0]; field_simp [hc0_pos.ne']
    have hr2 : 2 * macroEnergy (fun v ↦ f y v t) - macroDensity (fun v ↦ f y v t) =
        (c0 * Real.sqrt 2) * hermiteMoment 2 (fun v ↦ f y v t) := by
      rw [hm2]; field_simp [hc0_pos.ne', hs2_pos.ne']
    linarith
  have hrho_x : macroDensity (fun v ↦ f x v t) = c0 * hermiteMoment 0 (fun v ↦ f x v t) := by
    rw [hermiteMoment_zero_eq_mass]; simp only [c0]; field_simp [hc0_pos.ne']
  have hx_lhs : deriv (fun y ↦ c0 * hermiteMoment 0 (fun v ↦ f y v t) +
      (c0 * Real.sqrt 2) * hermiteMoment 2 (fun v ↦ f y v t)) x =
      c0 * deriv (fun y ↦ hermiteMoment 0 (fun v ↦ f y v t)) x +
        (c0 * Real.sqrt 2) * deriv (fun y ↦ hermiteMoment 2 (fun v ↦ f y v t)) x := by
    have hd := (hx_diff0.hasDerivAt.const_mul c0).fun_add
      (hx_diff2.hasDerivAt.const_mul (c0 * Real.sqrt 2))
    simpa [deriv_const_mul c0 hx_diff0, deriv_const_mul (c0 * Real.sqrt 2) hx_diff2] using hd.deriv
  rw [hmom_t, hflux_x, hrho_x, deriv_const_mul c0 ht_diff1, hx_lhs]
  calc
    c0 * deriv (fun s ↦ hermiteMoment 1 (fun v ↦ f x v s)) t +
        (c0 * deriv (fun y ↦ hermiteMoment 0 (fun v ↦ f y v t)) x +
          c0 * Real.sqrt 2 * deriv (fun y ↦ hermiteMoment 2 (fun v ↦ f y v t)) x)
        = c0 * (deriv (fun s ↦ hermiteMoment 1 (fun v ↦ f x v s)) t +
            deriv (fun y ↦ hermiteMoment 0 (fun v ↦ f y v t)) x +
            Real.sqrt 2 * deriv (fun y ↦ hermiteMoment 2 (fun v ↦ f y v t)) x) := by ring
    _ = c0 * ((E x t + H x t) * hermiteMoment 0 (fun v ↦ f x v t)) := by rw [hm1_eqn]
    _ = c0 * hermiteMoment 0 (fun v ↦ f x v t) * (E x t + H x t) := by ring

/-- Macroscopic energy balance (`eq:Euler Poisson`, `main_v1.tex:259` corrected for $E + H \ne 0$):
$\partial_t \mathcal{E} + \partial_x((\mathcal{E} + p) u + q) = \rho u (E + H)$, derived from the
zeroth- and second-order Hermite moment equations. -/
theorem eulerPoisson_energy_balance {f : ℝ → ℝ → ℝ → ℝ} {E H u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hm0_eqn :
      deriv (fun s ↦ hermiteMoment 0 (fun v ↦ f x v s)) t +
        deriv (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x = 0)
    (hm2_eqn :
      deriv (fun s ↦ hermiteMoment 2 (fun v ↦ f x v s)) t +
        Real.sqrt 2 * deriv (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x +
        Real.sqrt 3 * deriv (fun y ↦ hermiteMoment 3 (fun v ↦ f y v t)) x =
      Real.sqrt 2 * (E x t + H x t) * hermiteMoment 1 (fun v ↦ f x v t))
    (hmom : ∀ y : ℝ, macroMomentum (fun v ↦ f y v t) = macroDensity (fun v ↦ f y v t) * u y t)
    (h0_int_t : ∀ s : ℝ, Integrable (fun v ↦ f x v s) volume)
    (h2_int_t : ∀ s : ℝ, Integrable (fun v ↦ v ^ 2 * f x v s) volume)
    (h0_int_x : ∀ y : ℝ, Integrable (fun v ↦ f y v t) volume)
    (h1_int_x : ∀ y : ℝ, Integrable (fun v ↦ v * f y v t) volume)
    (h2_int_x : ∀ y : ℝ, Integrable (fun v ↦ v ^ 2 * f y v t) volume)
    (h3_int_x : ∀ y : ℝ, Integrable (fun v ↦ v ^ 3 * f y v t) volume)
    (ht_diff0 : DifferentiableAt ℝ (fun s ↦ hermiteMoment 0 (fun v ↦ f x v s)) t)
    (ht_diff2 : DifferentiableAt ℝ (fun s ↦ hermiteMoment 2 (fun v ↦ f x v s)) t)
    (hx_diff1 : DifferentiableAt ℝ (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x)
    (hx_diff3 : DifferentiableAt ℝ (fun y ↦ hermiteMoment 3 (fun v ↦ f y v t)) x) :
    deriv (fun s ↦ macroEnergy (fun v ↦ f x v s)) t +
      deriv (fun y ↦
        (macroEnergy (fun v ↦ f y v t) + macroPressure (fun v ↦ f y v t) (u y t)) * u y t +
          macroHeatFlux (fun v ↦ f y v t) (u y t)) x =
      macroDensity (fun v ↦ f x v t) * u x t * (E x t + H x t) := by
  let c0 : ℝ := Real.sqrt (Real.sqrt (2 * Real.pi))
  have hc0_pos : 0 < c0 := by positivity
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hs6_pos : 0 < Real.sqrt 6 := by positivity
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have hs23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by positivity)]; norm_num
  have hsqrt2_prod : Real.sqrt (2 * Real.sqrt (2 * Real.pi)) = c0 * Real.sqrt 2 := by
    simp only [c0]; rw [Real.sqrt_mul (by positivity)]; ring
  have hsqrt6_prod : Real.sqrt (6 * Real.sqrt (2 * Real.pi)) = c0 * Real.sqrt 6 := by
    simp only [c0]; rw [Real.sqrt_mul (by positivity)]; ring
  have hen_t : (fun s : ℝ ↦ macroEnergy (fun v ↦ f x v s)) =
      fun s : ℝ ↦ (c0 * Real.sqrt 2 / 2) * hermiteMoment 2 (fun v ↦ f x v s) +
        (c0 / 2) * hermiteMoment 0 (fun v ↦ f x v s) := by
    ext s
    have hm0 := hermiteMoment_zero_eq_mass (fun v ↦ f x v s)
    have hm2 := hermiteMoment_two_eq_energy (h0_int_t s) (h2_int_t s)
    rw [hsqrt2_prod] at hm2
    have hr0 : macroDensity (fun v ↦ f x v s) = c0 * hermiteMoment 0 (fun v ↦ f x v s) := by
      rw [hm0]; simp only [c0]; field_simp [hc0_pos.ne']
    have hr2 : 2 * macroEnergy (fun v ↦ f x v s) - macroDensity (fun v ↦ f x v s) =
        (c0 * Real.sqrt 2) * hermiteMoment 2 (fun v ↦ f x v s) := by
      rw [hm2]; field_simp [hc0_pos.ne', hs2_pos.ne']
    linarith
  have hflux_x : (fun y : ℝ ↦
      (macroEnergy (fun v ↦ f y v t) + macroPressure (fun v ↦ f y v t) (u y t)) * u y t +
        macroHeatFlux (fun v ↦ f y v t) (u y t)) =
      fun y : ℝ ↦ (c0 * Real.sqrt 6 / 2) * hermiteMoment 3 (fun v ↦ f y v t) +
        (3 * c0 / 2) * hermiteMoment 1 (fun v ↦ f y v t) := by
    ext y
    have he := macroEnergy_eq_half_pressure_add_kinetic
      (h0_int_x y) (h1_int_x y) (h2_int_x y) (hmom y)
    have hm1 := hermiteMoment_one_eq_momentum (fun v ↦ f y v t)
    have hm3 := hermiteMoment_three_eq_flux
      (h0_int_x y) (h1_int_x y) (h2_int_x y) (h3_int_x y) (hmom y)
    rw [hsqrt6_prod] at hm3
    have hr1 : macroDensity (fun v ↦ f y v t) * u y t =
        c0 * hermiteMoment 1 (fun v ↦ f y v t) := by
      rw [← hmom y, hm1]; simp only [c0]; field_simp [hc0_pos.ne']
    have hr3 : 2 * macroHeatFlux (fun v ↦ f y v t) (u y t) +
        3 * macroPressure (fun v ↦ f y v t) (u y t) * u y t +
        macroDensity (fun v ↦ f y v t) * u y t ^ 3 -
        3 * macroDensity (fun v ↦ f y v t) * u y t =
        (c0 * Real.sqrt 6) * hermiteMoment 3 (fun v ↦ f y v t) := by
      rw [hm3]; field_simp [hc0_pos.ne', hs6_pos.ne']
    have halg :
        2 * ((macroEnergy (fun v ↦ f y v t) + macroPressure (fun v ↦ f y v t) (u y t)) * u y t +
          macroHeatFlux (fun v ↦ f y v t) (u y t)) =
        (2 * macroHeatFlux (fun v ↦ f y v t) (u y t) +
          3 * macroPressure (fun v ↦ f y v t) (u y t) * u y t +
          macroDensity (fun v ↦ f y v t) * u y t ^ 3 -
          3 * macroDensity (fun v ↦ f y v t) * u y t) +
        3 * (macroDensity (fun v ↦ f y v t) * u y t) := by
      rw [he]
      ring
    linarith
  have hmom_x : macroDensity (fun v ↦ f x v t) * u x t =
      c0 * hermiteMoment 1 (fun v ↦ f x v t) := by
    rw [← hmom x, hermiteMoment_one_eq_momentum]; simp only [c0]; field_simp [hc0_pos.ne']
  have ht_lhs : deriv (fun s ↦ (c0 * Real.sqrt 2 / 2) * hermiteMoment 2 (fun v ↦ f x v s) +
      (c0 / 2) * hermiteMoment 0 (fun v ↦ f x v s)) t =
      (c0 * Real.sqrt 2 / 2) * deriv (fun s ↦ hermiteMoment 2 (fun v ↦ f x v s)) t +
        (c0 / 2) * deriv (fun s ↦ hermiteMoment 0 (fun v ↦ f x v s)) t := by
    have hd := (ht_diff2.hasDerivAt.const_mul (c0 * Real.sqrt 2 / 2)).fun_add
      (ht_diff0.hasDerivAt.const_mul (c0 / 2))
    simpa [deriv_const_mul _ ht_diff2, deriv_const_mul _ ht_diff0] using hd.deriv
  have hx_lhs : deriv (fun y ↦ (c0 * Real.sqrt 6 / 2) * hermiteMoment 3 (fun v ↦ f y v t) +
      (3 * c0 / 2) * hermiteMoment 1 (fun v ↦ f y v t)) x =
      (c0 * Real.sqrt 6 / 2) * deriv (fun y ↦ hermiteMoment 3 (fun v ↦ f y v t)) x +
        (3 * c0 / 2) * deriv (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x := by
    have hd := (hx_diff3.hasDerivAt.const_mul (c0 * Real.sqrt 6 / 2)).fun_add
      (hx_diff1.hasDerivAt.const_mul (3 * c0 / 2))
    simpa [deriv_const_mul _ hx_diff3, deriv_const_mul _ hx_diff1] using hd.deriv
  rw [hen_t, hflux_x, hmom_x, ht_lhs, hx_lhs]
  have hcomb :
      (c0 * Real.sqrt 2 / 2) * deriv (fun s ↦ hermiteMoment 2 (fun v ↦ f x v s)) t +
        (c0 / 2) * deriv (fun s ↦ hermiteMoment 0 (fun v ↦ f x v s)) t +
        ((c0 * Real.sqrt 6 / 2) * deriv (fun y ↦ hermiteMoment 3 (fun v ↦ f y v t)) x +
          (3 * c0 / 2) * deriv (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x) =
      (c0 * Real.sqrt 2 / 2) *
        (deriv (fun s ↦ hermiteMoment 2 (fun v ↦ f x v s)) t +
          Real.sqrt 2 * deriv (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x +
          Real.sqrt 3 * deriv (fun y ↦ hermiteMoment 3 (fun v ↦ f y v t)) x) +
      (c0 / 2) *
        (deriv (fun s ↦ hermiteMoment 0 (fun v ↦ f x v s)) t +
          deriv (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x) := by
    calc
      (c0 * Real.sqrt 2 / 2) * deriv (fun s ↦ hermiteMoment 2 (fun v ↦ f x v s)) t +
          (c0 / 2) * deriv (fun s ↦ hermiteMoment 0 (fun v ↦ f x v s)) t +
          ((c0 * Real.sqrt 6 / 2) * deriv (fun y ↦ hermiteMoment 3 (fun v ↦ f y v t)) x +
            (3 * c0 / 2) * deriv (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x)
          = (c0 * Real.sqrt 2 / 2) * deriv (fun s ↦ hermiteMoment 2 (fun v ↦ f x v s)) t +
              (c0 / 2) * (Real.sqrt 2 * Real.sqrt 2) *
                deriv (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x +
              (c0 * (Real.sqrt 2 * Real.sqrt 3) / 2) *
                deriv (fun y ↦ hermiteMoment 3 (fun v ↦ f y v t)) x +
              (c0 / 2) * (deriv (fun s ↦ hermiteMoment 0 (fun v ↦ f x v s)) t +
                deriv (fun y ↦ hermiteMoment 1 (fun v ↦ f y v t)) x) := by
            rw [hs2_sq, hs23]; ring
      _ = _ := by ring
  rw [hcomb, hm2_eqn, hm0_eqn, mul_zero, add_zero]
  calc
    (c0 * Real.sqrt 2 / 2) *
        (Real.sqrt 2 * (E x t + H x t) * hermiteMoment 1 (fun v ↦ f x v t))
        = (c0 * (Real.sqrt 2 * Real.sqrt 2) / 2) *
            hermiteMoment 1 (fun v ↦ f x v t) * (E x t + H x t) := by ring
    _ = c0 * hermiteMoment 1 (fun v ↦ f x v t) * (E x t + H x t) := by rw [hs2_sq]; ring

/-! ### 2. Convection and Source Matrices (`eq:mom convec mat`, `eq:mom source mat`) -/

/-- Symmetric tridiagonal convection matrix $A_N \in \mathbb{R}^{(N+1)\times(N+1)}$
(`eq:mom convec mat`, `main_v1.tex:386-398`) with zero diagonal and off-diagonal entries
$\sqrt{k + 1}$. -/
noncomputable def convectionMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.tridiagonalMatrix
    (fun k ↦ Real.sqrt ((k : ℝ) + 1)) (fun _ ↦ 0) (fun k ↦ Real.sqrt ((k : ℝ) + 1)) (N + 1)

theorem convectionMatrix_def (N : ℕ) :
    convectionMatrix N =
      Matrix.tridiagonalMatrix
        (fun k ↦ Real.sqrt ((k : ℝ) + 1)) (fun _ ↦ 0)
        (fun k ↦ Real.sqrt ((k : ℝ) + 1)) (N + 1) := by
  unfold convectionMatrix; rfl

@[simp]
theorem convectionMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    convectionMatrix N i j =
      if (i : ℕ) = j then 0
      else if (i : ℕ) + 1 = j then Real.sqrt ((i : ℝ) + 1)
      else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt ((j : ℝ) + 1)
      else 0 := by
  rw [convectionMatrix_def, Matrix.tridiagonalMatrix_apply]

/-- Lower-subdiagonal source matrix $D_N \in \mathbb{R}^{(N+1)\times(N+1)}$
(`eq:mom source mat`, `main_v1.tex:400-411`) with subdiagonal entries $\sqrt{j + 1}$ at $(j+1, j)$.
-/
noncomputable def sourceMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.tridiagonalMatrix
    (fun k ↦ Real.sqrt ((k : ℝ) + 1)) (fun _ ↦ 0) (fun _ ↦ 0) (N + 1)

theorem sourceMatrix_def (N : ℕ) :
    sourceMatrix N =
      Matrix.tridiagonalMatrix
        (fun k ↦ Real.sqrt ((k : ℝ) + 1)) (fun _ ↦ 0) (fun _ ↦ 0) (N + 1) := by
  unfold sourceMatrix; rfl

@[simp]
theorem sourceMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    sourceMatrix N i j =
      if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt ((j : ℝ) + 1) else 0 := by
  rw [sourceMatrix_def, Matrix.tridiagonalMatrix_apply]
  split_ifs <;> first | rfl | omega

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-- Decomposition $A_N = D_N + D_N^\top$. -/
theorem convectionMatrix_eq_sourceMatrix_add_transpose (N : ℕ) :
    convectionMatrix N = sourceMatrix N + (sourceMatrix N)ᵀ := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, convectionMatrix_apply,
    sourceMatrix_apply, sourceMatrix_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [ite_true_eq hij, ite_false_eq (by omega), ite_false_eq (by omega), add_zero]
  · by_cases hip : (i : ℕ) + 1 = (j : ℕ)
    · rw [ite_false_eq hij, ite_true_eq hip, ite_false_eq (by omega),
        ite_true_eq hip.symm, zero_add]
    · by_cases hjp : (i : ℕ) = (j : ℕ) + 1
      · rw [ite_false_eq hij, ite_false_eq hip, ite_true_eq hjp,
          ite_false_eq (by omega), add_zero]
      · rw [ite_false_eq hij, ite_false_eq hip, ite_false_eq hjp,
          ite_false_eq (by omega), add_zero]

/-- Symmetry $A_N^\top = A_N$ (`main_v1.tex:413`). -/
theorem convectionMatrix_transpose (N : ℕ) :
    (convectionMatrix N)ᵀ = convectionMatrix N := by
  rw [convectionMatrix_def, Matrix.tridiagonalMatrix_transpose]

/-- Real Hermitian property of $A_N$, guaranteeing real eigenvalues
(`Matrix.IsHermitian.eigenvalues`) and hyperbolicity of the truncated moment system
(`main_v1.tex:413`). -/
theorem convectionMatrix_isHermitian (N : ℕ) :
    (convectionMatrix N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact convectionMatrix_transpose N

/-- Base determinant $\det(A_0) = 0$ (`main_v1.tex:422-425`). -/
theorem det_convectionMatrix_zero :
    (convectionMatrix 0).det = 0 := by
  rw [convectionMatrix_def, Matrix.det_tridiagonalMatrix_one]

/-- Base determinant $\det(A_1) = -1$ (`main_v1.tex:413-416`). -/
theorem det_convectionMatrix_one :
    (convectionMatrix 1).det = -1 := by
  rw [convectionMatrix_def, Matrix.det_tridiagonalMatrix_add_two (n := 0),
    Matrix.det_tridiagonalMatrix_one, Matrix.det_tridiagonalMatrix_zero]
  norm_num

/-- Two-step determinant recurrence $\det(A_{N+2}) = -(N + 2)\det(A_N)$ (`main_v1.tex:413`). -/
theorem det_convectionMatrix_add_two (N : ℕ) :
    (convectionMatrix (N + 2)).det = -((N : ℝ) + 2) * (convectionMatrix N).det := by
  rw [convectionMatrix_def, Matrix.det_tridiagonalMatrix_add_two (n := N + 1)]
  have hsq : Real.sqrt (((N + 1 : ℕ) : ℝ) + 1) * Real.sqrt (((N + 1 : ℕ) : ℝ) + 1) =
      (N : ℝ) + 2 := by
    rw [Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  rw [zero_mul, zero_sub, hsq, ← convectionMatrix_def]
  ring

/-- For every even order $N = 2m$, $\det(A_{2m}) = 0$ (`main_v1.tex:413`). -/
theorem det_convectionMatrix_even (m : ℕ) :
    (convectionMatrix (2 * m)).det = 0 := by
  induction m with
  | zero => exact det_convectionMatrix_zero
  | succ k ih =>
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hidx, det_convectionMatrix_add_two, ih, mul_zero]

/-- For every odd order $N = 2m + 1$, $\det(A_{2m+1}) \ne 0$, so $A_{2m+1}$ has no zero eigenvalue
(`main_v1.tex:413`). -/
theorem det_convectionMatrix_odd_ne_zero (m : ℕ) :
    (convectionMatrix (2 * m + 1)).det ≠ 0 := by
  induction m with
  | zero =>
    simp [det_convectionMatrix_one]
  | succ k ih =>
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hidx, det_convectionMatrix_add_two]
    have hnonneg : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcoeff : -(((2 * k + 1 : ℕ) : ℝ) + 2) ≠ 0 := by linarith
    exact mul_ne_zero hcoeff ih

/-- When $N = 2m$ is even, $A_{2m}$ has a zero eigenvalue (`main_v1.tex:413`). -/
theorem convectionMatrix_even_zero_eigenvalue (m : ℕ) :
    ∃ i : Fin (2 * m + 1), (convectionMatrix_isHermitian (2 * m)).eigenvalues i = 0 := by
  have hdet := (convectionMatrix_isHermitian (2 * m)).det_eq_prod_eigenvalues
  rw [det_convectionMatrix_even m] at hdet
  have hprod : ∏ i : Fin (2 * m + 1), (convectionMatrix_isHermitian (2 * m)).eigenvalues i = 0 := by
    simpa using hdet.symm
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  exact ⟨i, hi⟩

/-- When $N = 2m + 1$ is odd, every eigenvalue of $A_{2m+1}$ is non-zero (`main_v1.tex:413`). -/
theorem convectionMatrix_odd_eigenvalue_ne_zero (m : ℕ) (i : Fin (2 * m + 2)) :
    (convectionMatrix_isHermitian (2 * m + 1)).eigenvalues i ≠ 0 := by
  have hdet := (convectionMatrix_isHermitian (2 * m + 1)).det_eq_prod_eigenvalues
  have hne : (convectionMatrix (2 * m + 1)).det ≠ 0 := det_convectionMatrix_odd_ne_zero m
  rw [hdet] at hne
  have hprod :
      ∏ j : Fin (2 * m + 2), (convectionMatrix_isHermitian (2 * m + 1)).eigenvalues j ≠ 0 := by
    simpa using hne
  exact Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)

/-- Entrywise action of the convection matrix $A_N$. -/
theorem convectionMatrix_mulVec_apply (N : ℕ) (w : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (convectionMatrix N *ᵥ w) i =
      (if h0 : 0 < (i : ℕ) then Real.sqrt (i : ℝ) * w ⟨(i : ℕ) - 1, by omega⟩ else 0) +
      (if hN : (i : ℕ) < N then Real.sqrt ((i : ℝ) + 1) * w ⟨(i : ℕ) + 1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin (N + 1),
      convectionMatrix N i j * w j =
        (if (j : ℕ) + 1 = (i : ℕ) then Real.sqrt ((j : ℝ) + 1) * w j else 0) +
        (if (j : ℕ) = (i : ℕ) + 1 then Real.sqrt ((i : ℝ) + 1) * w j else 0) := by
    intro j
    rw [convectionMatrix_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [ite_true_eq hij, ite_false_eq (by omega), ite_false_eq (by omega)]; ring
    · by_cases hip : (i : ℕ) + 1 = (j : ℕ)
      · rw [ite_false_eq hij, ite_true_eq hip, ite_false_eq (by omega),
          ite_true_eq hip.symm]; ring
      · by_cases hjp : (i : ℕ) = (j : ℕ) + 1
        · rw [ite_false_eq hij, ite_false_eq hip, ite_true_eq hjp,
            ite_true_eq hjp.symm, ite_false_eq (by omega)]; ring
        · rw [ite_false_eq hij, ite_false_eq hip, ite_false_eq hjp,
            ite_false_eq (by omega), ite_false_eq (by omega)]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h0
    · let j0 : Fin (N + 1) := ⟨(i : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single j0]
      · have hj0_eq : (j0 : ℕ) + 1 = (i : ℕ) := by dsimp [j0]; omega
        have hj0_cast : ((j0 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast hj0_eq
        rw [ite_true_eq hj0_eq, hj0_cast]
      · intro j _ hne
        have hne_val : (j : ℕ) + 1 ≠ (i : ℕ) := by
          intro h
          apply hne
          ext
          dsimp [j0]
          omega
        rw [ite_false_eq hne_val]
      · intro hmem; exact absurd (Finset.mem_univ j0) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ite_false_eq (by omega)]
  · split_ifs with hN
    · let j1 : Fin (N + 1) := ⟨(i : ℕ) + 1, by omega⟩
      rw [Finset.sum_eq_single j1]
      · have hj1_eq : (j1 : ℕ) = (i : ℕ) + 1 := rfl
        rw [ite_true_eq hj1_eq]
      · intro j _ hne
        have hne_val : (j : ℕ) ≠ (i : ℕ) + 1 := by
          intro h
          apply hne
          ext
          dsimp [j1]
          exact h
        rw [ite_false_eq hne_val]
      · intro hmem; exact absurd (Finset.mem_univ j1) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ite_false_eq (by omega)]

/-- Entrywise action of the source matrix $D_N$. -/
theorem sourceMatrix_mulVec_apply (N : ℕ) (w : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (sourceMatrix N *ᵥ w) i =
      if h0 : 0 < (i : ℕ) then Real.sqrt (i : ℝ) * w ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin (N + 1),
      sourceMatrix N i j * w j =
        if (j : ℕ) + 1 = (i : ℕ) then Real.sqrt ((j : ℝ) + 1) * w j else 0 := by
    intro j
    rw [sourceMatrix_apply]
    by_cases h : (j : ℕ) + 1 = (i : ℕ)
    · rw [ite_true_eq h.symm, ite_true_eq h]
    · rw [ite_false_eq (by omega), ite_false_eq h]; ring
  simp_rw [hsplit]
  split_ifs with h0
  · let j0 : Fin (N + 1) := ⟨(i : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single j0]
    · have hj0_eq : (j0 : ℕ) + 1 = (i : ℕ) := by dsimp [j0]; omega
      have hj0_cast : ((j0 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast hj0_eq
      rw [ite_true_eq hj0_eq, hj0_cast]
    · intro j _ hne
      have hne_val : (j : ℕ) + 1 ≠ (i : ℕ) := by
        intro h
        apply hne
        ext
        dsimp [j0]
        omega
      rw [ite_false_eq hne_val]
    · intro hmem; exact absurd (Finset.mem_univ j0) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_false_eq (by omega)]

/-! ### 3. Vector-Matrix Hermite Moment System (`eq:VP moment sys`) -/

/-- Vector-matrix Hermite moment system (`eq:VP moment sys`, `main_v1.tex:381-384`):
$\partial_t \mathbf{m}_N + A_N \partial_x \mathbf{m}_N
= -\sqrt{N + 1}\,\partial_x m_{N+1}\,\mathbf{e}_{N+1} + (E + H) D_N \mathbf{m}_N$. -/
theorem vp_moment_sys (N : ℕ) {f : ℝ → ℝ → ℝ → ℝ} {E H : ℝ → ℝ → ℝ} {x t : ℝ}
    (hmom_eqn : ∀ n : ℕ, n ≤ N →
      deriv (fun s ↦ hermiteMoment n (fun v ↦ f x v s)) t +
        Real.sqrt (n : ℝ) * deriv (fun y ↦ hermiteMoment (n - 1) (fun v ↦ f y v t)) x +
        Real.sqrt ((n : ℝ) + 1) * deriv (fun y ↦ hermiteMoment (n + 1) (fun v ↦ f y v t)) x =
      Real.sqrt (n : ℝ) * (E x t + H x t) * hermiteMoment (n - 1) (fun v ↦ f x v t)) :
    (fun i : Fin (N + 1) ↦ deriv (fun s ↦ hermiteMoment (i : ℕ) (fun v ↦ f x v s)) t) +
      convectionMatrix N *ᵥ
        (fun i : Fin (N + 1) ↦ deriv (fun y ↦ hermiteMoment (i : ℕ) (fun v ↦ f y v t)) x) =
    -(Real.sqrt ((N : ℝ) + 1) * deriv (fun y ↦ hermiteMoment (N + 1) (fun v ↦ f y v t)) x) •
        Pi.single ⟨N, Nat.lt_succ_self N⟩ 1 +
      (E x t + H x t) •
        (sourceMatrix N *ᵥ fun i : Fin (N + 1) ↦ hermiteMoment (i : ℕ) (fun v ↦ f x v t)) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, convectionMatrix_mulVec_apply,
    sourceMatrix_mulVec_apply]
  have hi_le : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.isLt
  have heq := hmom_eqn (i : ℕ) hi_le
  split_ifs with h0 hN h0'
  · have hne_last : i ≠ ⟨N, Nat.lt_succ_self N⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [Pi.single_eq_of_ne hne_last, mul_zero, zero_add]
    linarith
  · have hi_eq_N : (i : ℕ) = N := by omega
    have heq_last : i = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hi_eq_N
    simp only [heq_last, Pi.single_eq_same, mul_one] at heq ⊢
    linarith
  · have hi_eq_zero : (i : ℕ) = 0 := by omega
    have hne_last : i ≠ ⟨N, Nat.lt_succ_self N⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [hi_eq_zero, Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_add,
      Pi.single_eq_of_ne hne_last, mul_zero] at heq ⊢
    linarith
  · have hi_eq_zero : (i : ℕ) = 0 := by omega
    have hN_eq_zero : N = 0 := by omega
    have heq_last : i = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by omega)
    simp only [hN_eq_zero, Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_add,
      add_zero, heq_last, Pi.single_eq_same, mul_one] at heq ⊢
    linarith

/-! ### 4. Spatial-Velocity $L^2$ Perturbation Bound (`eq:L^2 perturb bound`) -/

/-- Velocity $L^2$ norm squared is bounded by the inverse-Gaussian weighted norm squared
(`eq:L^2 perturb bound`, `main_v1.tex:434-435`):
$\int_{\mathbb{R}} |g(v)|^2\,dv \le \|g\|_{w_v^{-1}}^2$. -/
theorem vel_l2_le_weightedVelNormSq {g : ℝ → ℝ}
    (hg_int : Integrable (fun v : ℝ ↦ g v ^ 2 * invGaussianWeight v) volume) :
    ∫ v : ℝ, g v ^ 2 ≤ weightedVelNormSq g := by
  rw [weightedVelNormSq_def]
  refine MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun v ↦ sq_nonneg (g v)) hg_int
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hw : 1 ≤ invGaussianWeight v := by
    rw [invGaussianWeight_def]
    exact Real.one_le_exp (by positivity)
  calc
    g v ^ 2 = g v ^ 2 * 1 := (mul_one _).symm
    _ ≤ g v ^ 2 * invGaussianWeight v := mul_le_mul_of_nonneg_left hw (sq_nonneg (g v))

/-- Velocity $L^2$ norm squared is bounded by the sum of squared Hermite moments
(`eq:L^2 perturb bound`, `main_v1.tex:433-437`):
$\int_{\mathbb{R}} |g(v)|^2\,dv \le \sum_{n=0}^{\infty} m_n(g)^2$. -/
theorem vel_l2_le_tsum_sq_hermiteMoment {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun v : ℝ ↦ g v ^ 2 * invGaussianWeight v) volume) :
    ∫ v : ℝ, g v ^ 2 ≤ ∑' n : ℕ, hermiteMoment n g ^ 2 := by
  calc
    ∫ v : ℝ, g v ^ 2 ≤ weightedVelNormSq g := vel_l2_le_weightedVelNormSq hg_int
    _ = ∑' n : ℕ, hermiteMoment n g ^ 2 := (tsum_sq_hermiteMoment_eq hg_meas hg_int).symm

/-- Spatial-velocity $L^2$ perturbation bound (`eq:L^2 perturb bound`, `main_v1.tex:431-439`):
$\int_s \int_{\mathbb{R}} |f(x,v) - \mu(x,v)|^2\,dv\,dx
\le \sum_{n=0}^{\infty} \int_s |m_n(f(x)) - m_n(\mu(x))|^2\,dx$. -/
theorem l2_perturb_le_tsum_moment_sq {s : Set ℝ} {f μ : ℝ → ℝ → ℝ}
    (hf_mom : ∀ x : ℝ, ∀ n : ℕ, Integrable (fun v : ℝ ↦ f x v * normProbHermite n v) volume)
    (hμ_mom : ∀ x : ℝ, ∀ n : ℕ, Integrable (fun v : ℝ ↦ μ x v * normProbHermite n v) volume)
    (hdiff_meas : ∀ x : ℝ, AEStronglyMeasurable (fun v : ℝ ↦ f x v - μ x v) volume)
    (hdiff_int : ∀ x : ℝ,
      Integrable (fun v : ℝ ↦ (f x v - μ x v) ^ 2 * invGaussianWeight v) volume)
    (hspatial_int : IntegrableOn (fun x : ℝ ↦ weightedVelNormSq (fun v : ℝ ↦ f x v - μ x v)) s)
    (hmom_meas : ∀ n : ℕ,
      AEStronglyMeasurable
        (fun x : ℝ ↦ (hermiteMoment n (f x) - hermiteMoment n (μ x)) ^ 2)
        (volume.restrict s)) :
    ∫ x in s, ∫ v : ℝ, (f x v - μ x v) ^ 2 ≤
      ∑' n : ℕ, ∫ x in s, (hermiteMoment n (f x) - hermiteMoment n (μ x)) ^ 2 := by
  have hmom_sub : ∀ x : ℝ, ∀ n : ℕ,
      hermiteMoment n (fun v ↦ f x v - μ x v) = hermiteMoment n (f x) - hermiteMoment n (μ x) := by
    intro x n
    have hrew : (fun v : ℝ ↦ (f x v - μ x v) * normProbHermite n v) =
        fun v : ℝ ↦ f x v * normProbHermite n v - μ x v * normProbHermite n v := by
      ext v; ring
    rw [hermiteMoment_def, hermiteMoment_def, hermiteMoment_def, hrew,
      integral_sub (hf_mom x n) (hμ_mom x n)]
  have hpointwise : ∀ x : ℝ,
      ∫ v : ℝ, (f x v - μ x v) ^ 2 ≤ weightedVelNormSq (fun v ↦ f x v - μ x v) :=
    fun x ↦ vel_l2_le_weightedVelNormSq (hdiff_int x)
  have hspatial_le :
      ∫ x in s, ∫ v : ℝ, (f x v - μ x v) ^ 2 ≤
        ∫ x in s, weightedVelNormSq (fun v ↦ f x v - μ x v) := by
    refine MeasureTheory.setIntegral_mono_of_nonneg
      (fun x _ ↦ integral_nonneg fun v ↦ sq_nonneg _)
      (fun x _ ↦ hpointwise x)
      hspatial_int
  have hparseval_x : ∀ x : ℝ,
      weightedVelNormSq (fun v ↦ f x v - μ x v) =
        ∑' n : ℕ, (hermiteMoment n (f x) - hermiteMoment n (μ x)) ^ 2 := by
    intro x
    rw [← tsum_sq_hermiteMoment_eq (hdiff_meas x) (hdiff_int x)]
    congr 1 with n
    rw [hmom_sub x n]
  have hfinite :
      (∑' n : ℕ, ∫⁻ x in s,
        ‖(hermiteMoment n (f x) - hermiteMoment n (μ x)) ^ 2‖ₑ) ≠ ⊤ := by
    rw [← lintegral_tsum fun n ↦ (hmom_meas n).eNorm]
    have hlin_rew :
        (fun x : ℝ ↦ ∑' n : ℕ, ‖(hermiteMoment n (f x) - hermiteMoment n (μ x)) ^ 2‖ₑ) =
        fun x : ℝ ↦ ENNReal.ofReal (weightedVelNormSq (fun v ↦ f x v - μ x v)) := by
      ext x
      have hsumm : Summable (fun n : ℕ ↦ (hermiteMoment n (f x) - hermiteMoment n (μ x)) ^ 2) := by
        have hs := summable_sq_hermiteMoment (hdiff_meas x) (hdiff_int x)
        have hsr : (fun n : ℕ ↦ hermiteMoment n (fun v ↦ f x v - μ x v) ^ 2) =
            fun n : ℕ ↦ (hermiteMoment n (f x) - hermiteMoment n (μ x)) ^ 2 := by
          ext n; rw [hmom_sub x n]
        rwa [hsr] at hs
      have henorm : ∀ n : ℕ,
          ‖(hermiteMoment n (f x) - hermiteMoment n (μ x)) ^ 2‖ₑ =
            ENNReal.ofReal ((hermiteMoment n (f x) - hermiteMoment n (μ x)) ^ 2) :=
        fun n ↦ Real.eNorm_eq_ofReal_abs _ |>.trans (by rw [abs_of_nonneg (sq_nonneg _)])
      simp_rw [henorm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm, hparseval_x x]
    rw [hlin_rew]
    exact hspatial_int.lintegral_lt_top.ne
  calc
    ∫ x in s, ∫ v : ℝ, (f x v - μ x v) ^ 2
        ≤ ∫ x in s, weightedVelNormSq (fun v ↦ f x v - μ x v) := hspatial_le
    _ = ∫ x in s, ∑' n : ℕ, (hermiteMoment n (f x) - hermiteMoment n (μ x)) ^ 2 := by
          congr 1 with x; exact hparseval_x x
    _ = ∑' n : ℕ, ∫ x in s, (hermiteMoment n (f x) - hermiteMoment n (μ x)) ^ 2 :=
          MeasureTheory.integral_tsum hmom_meas hfinite

/-! ### 5. Truncated Moment Control Problem (`eq:optimization with truncated moments`) -/

/-- Truncated moment tracking objective (`eq:optim target`, `main_v1.tex:494`):
$\mathcal{J}_N(\mathbf{m}_N(T), \overline{\mathbf{m}}_N)
= \frac{1}{2} \sum_{n=0}^{N} \int_s |m_n^N(x, T) - \overline{m}_n(x)|^2\,dx$. -/
noncomputable def momentControlObjective (N : ℕ) (s : Set ℝ)
    (m_T : ℝ → Fin (N + 1) → ℝ) (m_eq : ℝ → Fin (N + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n : Fin (N + 1), ∫ x in s, (m_T x n - m_eq x n) ^ 2

theorem momentControlObjective_def (N : ℕ) (s : Set ℝ)
    (m_T : ℝ → Fin (N + 1) → ℝ) (m_eq : ℝ → Fin (N + 1) → ℝ) :
    momentControlObjective N s m_T m_eq =
      (1 / 2 : ℝ) * ∑ n : Fin (N + 1), ∫ x in s, (m_T x n - m_eq x n) ^ 2 := by
  unfold momentControlObjective; rfl

/-- Nonnegativity of the truncated moment tracking objective. -/
theorem momentControlObjective_nonneg (N : ℕ) (s : Set ℝ)
    (m_T : ℝ → Fin (N + 1) → ℝ) (m_eq : ℝ → Fin (N + 1) → ℝ) :
    0 ≤ momentControlObjective N s m_T m_eq := by
  rw [momentControlObjective_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Truncated moment PDE-Poisson constraint predicate (`eq:optim constraint`,
`main_v1.tex:498-505`):
$\partial_t \mathbf{m}_N^N + A_N\partial_x \mathbf{m}_N^N
+ \sqrt{N+1}\,\partial_x\overline{m}_{N+1}\mathbf{e}_{N+1} = (E_N + H) D_N \mathbf{m}_N^N$,
$E_N = -\partial_x \phi_N$, and $\partial_x E_N = (2\pi)^{1/4} m_0^N - \rho_{\mathrm{ion}}$. -/
def isTruncatedMomentSol (N : ℕ) (mN : ℝ → ℝ → Fin (N + 1) → ℝ)
    (mEqNext : ℝ → ℝ) (EN φN H : ℝ → ℝ → ℝ) (ρ_ion : ℝ) : Prop :=
  (∀ x t : ℝ, ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun s ↦ mN x s i) t) ∧
  (∀ x t : ℝ, ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun y ↦ mN y t i) x) ∧
  Differentiable ℝ mEqNext ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ φN y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ EN y t) x) ∧
  (∀ x t : ℝ,
    (fun i : Fin (N + 1) ↦ deriv (fun s ↦ mN x s i) t) +
      convectionMatrix N *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ mN y t i) x) +
      (Real.sqrt ((N : ℝ) + 1) * deriv mEqNext x) • Pi.single ⟨N, Nat.lt_succ_self N⟩ 1 =
    (EN x t + H x t) • (sourceMatrix N *ᵥ mN x t)) ∧
  (∀ x t : ℝ, EN x t = -deriv (fun y ↦ φN y t) x) ∧
  (∀ x t : ℝ, deriv (fun y ↦ EN y t) x = (2 * Real.pi) ^ ((1 : ℝ) / 4) * mN x t 0 - ρ_ion)

theorem isTruncatedMomentSol_def (N : ℕ) (mN : ℝ → ℝ → Fin (N + 1) → ℝ)
    (mEqNext : ℝ → ℝ) (EN φN H : ℝ → ℝ → ℝ) (ρ_ion : ℝ) :
    isTruncatedMomentSol N mN mEqNext EN φN H ρ_ion =
      ((∀ x t : ℝ, ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun s ↦ mN x s i) t) ∧
      (∀ x t : ℝ, ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun y ↦ mN y t i) x) ∧
      Differentiable ℝ mEqNext ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ φN y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ EN y t) x) ∧
      (∀ x t : ℝ,
        (fun i : Fin (N + 1) ↦ deriv (fun s ↦ mN x s i) t) +
          convectionMatrix N *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ mN y t i) x) +
          (Real.sqrt ((N : ℝ) + 1) * deriv mEqNext x) • Pi.single ⟨N, Nat.lt_succ_self N⟩ 1 =
        (EN x t + H x t) • (sourceMatrix N *ᵥ mN x t)) ∧
      (∀ x t : ℝ, EN x t = -deriv (fun y ↦ φN y t) x) ∧
      (∀ x t : ℝ,
        deriv (fun y ↦ EN y t) x = (2 * Real.pi) ^ ((1 : ℝ) / 4) * mN x t 0 - ρ_ion)) := by
  unfold isTruncatedMomentSol; rfl

/-- Any spatially homogeneous equilibrium moment vector $\overline{\mathbf{m}}_N$ with
$(2\pi)^{1/4}\overline{m}_0 = \rho_{\mathrm{ion}}$ solves the truncated moment system with
$E_N = 0$, $\phi_N = 0$, and $H = 0$ (`main_v1.tex:508`). -/
theorem homogeneous_equilibrium_isTruncatedMomentSol (N : ℕ)
    {mEq : Fin (N + 1) → ℝ} {mEqNextVal ρ_ion : ℝ}
    (hneutral : (2 * Real.pi) ^ ((1 : ℝ) / 4) * mEq 0 = ρ_ion) :
    isTruncatedMomentSol N (fun _ _ ↦ mEq) (fun _ ↦ mEqNextVal)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ρ_ion := by
  refine ⟨fun _ _ i ↦ differentiableAt_const (mEq i),
    fun _ _ i ↦ differentiableAt_const (mEq i),
    differentiable_const mEqNextVal,
    fun _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ differentiableAt_const 0,
    fun x t ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · ext i
    simp [convectionMatrix_mulVec_apply]
  · simp
  · dsimp only
    rw [deriv_const, eq_comm, sub_eq_zero]
    exact hneutral

/-- Full Vlasov–Poisson tracking objective (`obj`, `eq:optimization with VP`,
`main_v1.tex:223, 460`):
$\frac{1}{2} \int_s \int_{\mathbb{R}} |f_T(x, v) - \mu(x, v)|^2\,dv\,dx$. -/
noncomputable def vpControlObjective (s : Set ℝ) (f_T μ : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in s, ∫ v : ℝ, (f_T x v - μ x v) ^ 2

theorem vpControlObjective_def (s : Set ℝ) (f_T μ : ℝ → ℝ → ℝ) :
    vpControlObjective s f_T μ =
      (1 / 2 : ℝ) * ∫ x in s, ∫ v : ℝ, (f_T x v - μ x v) ^ 2 := by
  unfold vpControlObjective; rfl

/-- Infinite-hierarchy moment tracking objective (`eq:optimization with moments`,
`main_v1.tex:286, 447`):
$\frac{1}{2} \sum_{n=0}^{\infty} \int_s |m_n(x, T) - \bar{m}_n(x)|^2\,dx$. -/
noncomputable def infiniteMomentControlObjective (s : Set ℝ) (m_T m_eq : ℕ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' n : ℕ, ∫ x in s, (m_T n x - m_eq n x) ^ 2

theorem infiniteMomentControlObjective_def (s : Set ℝ) (m_T m_eq : ℕ → ℝ → ℝ) :
    infiniteMomentControlObjective s m_T m_eq =
      (1 / 2 : ℝ) * ∑' n : ℕ, ∫ x in s, (m_T n x - m_eq n x) ^ 2 := by
  unfold infiniteMomentControlObjective; rfl

/-- Infinite moment-system PDE-Poisson constraint (`eq:optimization with moments`,
`main_v1.tex:449-451`). -/
def isInfiniteMomentSol (m : ℕ → ℝ → ℝ → ℝ) (E φ H : ℝ → ℝ → ℝ) (ρ_ion : ℝ) : Prop :=
  (∀ k : ℕ, ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ m k x s) t) ∧
  (∀ k : ℕ, ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ m k y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ φ y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ E y t) x) ∧
  (∀ k : ℕ, ∀ x t : ℝ,
    deriv (fun s ↦ m k x s) t +
      Real.sqrt (k : ℝ) * deriv (fun y ↦ m (k - 1) y t) x +
      Real.sqrt ((k : ℝ) + 1) * deriv (fun y ↦ m (k + 1) y t) x =
    Real.sqrt (k : ℝ) * (E x t + H x t) * m (k - 1) x t) ∧
  (∀ x t : ℝ, E x t = -deriv (fun y ↦ φ y t) x) ∧
  (∀ x t : ℝ, deriv (fun y ↦ E y t) x = (2 * Real.pi) ^ ((1 : ℝ) / 4) * m 0 x t - ρ_ion)

theorem isInfiniteMomentSol_def (m : ℕ → ℝ → ℝ → ℝ) (E φ H : ℝ → ℝ → ℝ) (ρ_ion : ℝ) :
    isInfiniteMomentSol m E φ H ρ_ion =
      ((∀ k : ℕ, ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ m k x s) t) ∧
      (∀ k : ℕ, ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ m k y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ φ y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ E y t) x) ∧
      (∀ k : ℕ, ∀ x t : ℝ,
        deriv (fun s ↦ m k x s) t +
          Real.sqrt (k : ℝ) * deriv (fun y ↦ m (k - 1) y t) x +
          Real.sqrt ((k : ℝ) + 1) * deriv (fun y ↦ m (k + 1) y t) x =
        Real.sqrt (k : ℝ) * (E x t + H x t) * m (k - 1) x t) ∧
      (∀ x t : ℝ, E x t = -deriv (fun y ↦ φ y t) x) ∧
      (∀ x t : ℝ,
        deriv (fun y ↦ E y t) x = (2 * Real.pi) ^ ((1 : ℝ) / 4) * m 0 x t - ρ_ion)) := by
  unfold isInfiniteMomentSol; rfl

/-- The full Vlasov–Poisson tracking objective (`eq:optimization with VP`) is bounded above by the
infinite moment tracking objective (`eq:optimization with moments`). -/
theorem vpControlObjective_le_infiniteMomentControlObjective {s : Set ℝ} {f_T μ : ℝ → ℝ → ℝ}
    (hf_mom : ∀ x : ℝ, ∀ n : ℕ, Integrable (fun v : ℝ ↦ f_T x v * normProbHermite n v) volume)
    (hμ_mom : ∀ x : ℝ, ∀ n : ℕ, Integrable (fun v : ℝ ↦ μ x v * normProbHermite n v) volume)
    (hdiff_meas : ∀ x : ℝ, AEStronglyMeasurable (fun v : ℝ ↦ f_T x v - μ x v) volume)
    (hdiff_int : ∀ x : ℝ,
      Integrable (fun v : ℝ ↦ (f_T x v - μ x v) ^ 2 * invGaussianWeight v) volume)
    (hspatial_int : IntegrableOn (fun x : ℝ ↦ weightedVelNormSq (fun v : ℝ ↦ f_T x v - μ x v)) s)
    (hmom_meas : ∀ n : ℕ,
      AEStronglyMeasurable
        (fun x : ℝ ↦ (hermiteMoment n (f_T x) - hermiteMoment n (μ x)) ^ 2)
        (volume.restrict s)) :
    vpControlObjective s f_T μ ≤
      infiniteMomentControlObjective s
        (fun n x ↦ hermiteMoment n (f_T x)) (fun n x ↦ hermiteMoment n (μ x)) := by
  rw [vpControlObjective_def, infiniteMomentControlObjective_def]
  exact mul_le_mul_of_nonneg_left
    (l2_perturb_le_tsum_moment_sq hf_mom hμ_mom hdiff_meas hdiff_int hspatial_int hmom_meas)
    (by positivity)

end Papers.arxiv_2508_18412
