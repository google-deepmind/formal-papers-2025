module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Eduardo Villanueva, Juraj Oravec,
   Radoslav Paulen, Boris Houska, "Feedback Synthesis for Nonlinear Systems Via Convex Control
   Lyapunov Functions", arXiv:2512.11256 (v2), https://arxiv.org/abs/2512.11256v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Papers.arxiv_2512_11256.OptimalControl
public import Papers.arxiv_2512_11256.DesignProblem
import Papers.arxiv_2512_11256.VanDerPolLipProof
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Van der Pol Oscillator RK4 Model and Regularity Verification

Formalization of the Section 4 numerical case-study model from
Villanueva, Oravec, Paulen, and Houska, *Feedback Synthesis for Nonlinear Systems Via Convex Control
Lyapunov Functions* (`arXiv:2512.11256v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_11256.vdpVectorField`, `Papers.arxiv_2512_11256.vdpPerturbedVectorField`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics`,
  `Papers.arxiv_2512_11256.vdpPerturbedRK4Dynamics`, `Papers.arxiv_2512_11256.vdpStageCost`:
  nominal and piecewise-constant-disturbed continuous-time Van der Pol oscillator dynamics,
  fourth-order Runge–Kutta discretizations via `_root_.rk4Step`, and quadratic stage cost
  $L(x, u) = \frac{\tau}{2}(x_2^2 + u^2)$.
- `Papers.arxiv_2512_11256.vdpStateSet`, `Papers.arxiv_2512_11256.vdpInputSet`,
  `Papers.arxiv_2512_11256.vdpDisturbanceSet`, `Papers.arxiv_2512_11256.vdpSystem`,
  `Papers.arxiv_2512_11256.vdpPerturbedRK4Dynamics_sub_nominal_mem`:
  Euclidean disk state constraint $\mathbb{X}$, input interval $\mathbb{U}$, disturbance box
  $\mathbb{W}$, compactness/convexity proofs, `DisturbedControlSystem 2 1` at $\tau = 0.05$, and
  conservative over-approximation showing the disturbed-ODE RK4 discretization is contained in
  `vdpSystem` (`vdpSystem.f x u + w'` for $w' \in \mathbb{W}$).
- `Papers.arxiv_2512_11256.vdpDiscreteDynamics_contDiff`,
  `Papers.arxiv_2512_11256.vdpPerturbedRK4Dynamics_contDiff_top`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics_simplexJensenErrorBound`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics_simplexJensenErrorBound_ge_pointZeroFive`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics_lipschitz_fderiv_euclid`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics_lipschitz_fderiv_euclid_threeTenths`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics_simplexJensenErrorBound_euclid_pointZeroFive`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics_simplexJensenErrorBound_threeTwentieths`,
  `Papers.arxiv_2512_11256.vdpDiscreteDynamics_not_simplexJensenErrorBound_pointZeroFive`:
  smoothness of nominal and disturbed RK4 dynamics, qualitative Assumption 1, certified
  Euclidean Lipschitz derivative constant $M = 3/10$ and tight Euclidean simplex Jensen bound
  $\gamma = 0.05$ (`1 / 20`) with $\alpha = 2$, implied product-$\ell_\infty$ Assumption 1
  bound $\gamma = 3/20$, and product-$\ell_\infty$ counterexample at $\gamma = 0.05$.
- `Papers.arxiv_2512_11256.vdpStageCost_nonneg`,
  `Papers.arxiv_2512_11256.vdpStageCost_concavityDefectBound`,
  `Papers.arxiv_2512_11256.vdp_designProblem_varCount`,
  `Papers.arxiv_2512_11256.vdpSystem_bellmanValue_nonneg`,
  `Papers.arxiv_2512_11256.vdpSystem_bellmanValue_lowerSemicontinuous`:
  non-negativity and Assumption 2 with $\sigma = 0, \beta = 2$, the 2-hemisphere
  NLP variable count ($2618$), and well-posedness of the finite-horizon HJB iterates.

## Source correspondence

In `CLF.tex` (`arXiv:2512.11256v2`, Section 4, lines 586–626):
- Continuous disturbed dynamics $\dot{x}_1 = x_2 + w_1$,
  $\dot{x}_2 = -x_1 - \frac{1}{2} x_2 (1 - x_1^2) + x_1 u + w_2$ and RK4 discretization with
  $\tau = 0.05$ embedded conservatively into Eq. (1): `vdpVectorField`,
  `vdpPerturbedVectorField`, `vdpDiscreteDynamics`, `vdpPerturbedRK4Dynamics`, `vdpSystem`,
  `vdpPerturbedRK4Dynamics_sub_nominal_mem`.
- Stage cost $L(x, u) = \frac{\tau}{2}(x_2^2 + u^2)$ and constraint sets
  $\mathbb{X} = \{x \in \mathbb{R}^2 \mid x^\top x \le 9\}$, $\mathbb{U} = [-2, 2]$,
  $\mathbb{W} = [-0.005, 0.005]^2$: `vdpStageCost`, `vdpStateSet`, `vdpInputSet`,
  `vdpDisturbanceSet`.
- Twice continuous differentiability, certified Euclidean bound $\gamma = 0.05$ ($\alpha = 2$)
  from `CLF.tex:617` (`M = 3 / 10`), product-$\ell_\infty$ bound $\gamma = 3/20$, and
  product-$\ell_\infty$ separation at $\gamma = 0.05$:
  `vdpDiscreteDynamics_contDiff`, `vdpDiscreteDynamics_lipschitz_fderiv_euclid_threeTenths`,
  `vdpDiscreteDynamics_simplexJensenErrorBound_euclid_pointZeroFive`,
  `vdpDiscreteDynamics_simplexJensenErrorBound_threeTwentieths`,
  `vdpDiscreteDynamics_not_simplexJensenErrorBound_pointZeroFive`.
- Joint convexity of $L$ (Assumption 2, $\sigma = 0, \beta = 2$) and
  2-hemisphere NLP variable count ($\mathsf{f}_1 = 48$, $\mathsf{f}_2 = 265$, $\mathsf{v} = 576$,
  $n_{\mathrm{u}} = 1$): `vdpStageCost_concavityDefectBound`, `vdp_designProblem_varCount`.
-/

public section

namespace Papers.arxiv_2512_11256

open Matrix Filter Topology

/-! ### Van der Pol Vector Field, RK4 Discretization, and Stage Cost -/

/-- Nominal continuous-time Van der Pol oscillator vector field:
$\dot{x}_1 = x_2$, $\dot{x}_2 = -x_1 - \frac{1}{2} x_2 (1 - x_1^2) + x_1 u$. -/
noncomputable def vdpVectorField (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -x 0 - (1 / 2) * x 1 * (1 - (x 0) ^ 2) + x 0 * u 0]

/-- Function-level unfolding of `vdpVectorField`. -/
theorem vdpVectorField_def :
    vdpVectorField = fun x u ↦ ![x 1, -x 0 - (1 / 2) * x 1 * (1 - (x 0) ^ 2) + x 0 * u 0] := by
  unfold vdpVectorField
  rfl

/-- Pointwise evaluation of `vdpVectorField`. -/
@[simp]
theorem vdpVectorField_apply (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vdpVectorField x u = ![x 1, -x 0 - (1 / 2) * x 1 * (1 - (x 0) ^ 2) + x 0 * u 0] := by
  unfold vdpVectorField
  rfl

/-- Discrete-time RK4 Van der Pol map $f(x, u)$ with sampling period $\tau$, defined via the
canonical 4-stage Runge–Kutta step `_root_.rk4Step`. -/
noncomputable def vdpDiscreteDynamics (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  _root_.rk4Step (fun _ z ↦ vdpVectorField z u) τ 0 x

/-- Function-level unfolding of `vdpDiscreteDynamics`. -/
theorem vdpDiscreteDynamics_def (τ : ℝ) :
    vdpDiscreteDynamics τ =
      fun x u ↦ _root_.rk4Step (fun _ z ↦ vdpVectorField z u) τ 0 x := by
  unfold vdpDiscreteDynamics
  rfl

/-- Pointwise evaluation of `vdpDiscreteDynamics`. -/
theorem vdpDiscreteDynamics_apply (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vdpDiscreteDynamics τ x u = _root_.rk4Step (fun _ z ↦ vdpVectorField z u) τ 0 x := by
  unfold vdpDiscreteDynamics
  rfl

/-- Explicit 4-stage expansion of `vdpDiscreteDynamics` in terms of `vdpVectorField`. -/
theorem vdpDiscreteDynamics_eq_stages (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    let k₁ := vdpVectorField x u
    let k₂ := vdpVectorField (x + (τ / 2) • k₁) u
    let k₃ := vdpVectorField (x + (τ / 2) • k₂) u
    let k₄ := vdpVectorField (x + τ • k₃) u
    vdpDiscreteDynamics τ x u =
      x + (τ / 6 : ℝ) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := by
  dsimp only
  rw [vdpDiscreteDynamics_apply, rk4Step_eq_add_div_six_smul, rk4Stage4_apply, rk4Stage3_apply,
    rk4Stage2_apply, rk4Stage1_apply]

/-- Perturbed continuous-time Van der Pol oscillator vector field (`CLF.tex:600-601`):
$\dot{x}_1 = x_2 + w_1$, $\dot{x}_2 = -x_1 - \frac{1}{2} x_2 (1 - x_1^2) + x_1 u + w_2$. -/
noncomputable def vdpPerturbedVectorField
    (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  vdpVectorField x u + w

/-- Function-level unfolding of `vdpPerturbedVectorField`. -/
theorem vdpPerturbedVectorField_def :
    vdpPerturbedVectorField = fun x u w ↦ vdpVectorField x u + w := by
  unfold vdpPerturbedVectorField
  rfl

/-- Pointwise evaluation of `vdpPerturbedVectorField`. -/
@[simp]
theorem vdpPerturbedVectorField_apply (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) (w : Fin 2 → ℝ) :
    vdpPerturbedVectorField x u w = vdpVectorField x u + w := by
  unfold vdpPerturbedVectorField
  rfl

/-- Discrete-time RK4 map for the disturbed Van der Pol ODE with piecewise-constant control `u`
and disturbance `w` (`CLF.tex:600-606`), via `_root_.rk4Step`. -/
noncomputable def vdpPerturbedRK4Dynamics
    (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  _root_.rk4Step (fun _ z ↦ vdpPerturbedVectorField z u w) τ 0 x

/-- Function-level unfolding of `vdpPerturbedRK4Dynamics`. -/
theorem vdpPerturbedRK4Dynamics_def (τ : ℝ) :
    vdpPerturbedRK4Dynamics τ =
      fun x u w ↦ _root_.rk4Step (fun _ z ↦ vdpPerturbedVectorField z u w) τ 0 x := by
  unfold vdpPerturbedRK4Dynamics
  rfl

/-- Pointwise evaluation of `vdpPerturbedRK4Dynamics`. -/
theorem vdpPerturbedRK4Dynamics_apply
    (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) (w : Fin 2 → ℝ) :
    vdpPerturbedRK4Dynamics τ x u w =
      _root_.rk4Step (fun _ z ↦ vdpPerturbedVectorField z u w) τ 0 x := by
  unfold vdpPerturbedRK4Dynamics
  rfl

/-- At zero disturbance `w = 0`, `vdpPerturbedRK4Dynamics` reduces to `vdpDiscreteDynamics`. -/
@[simp]
theorem vdpPerturbedRK4Dynamics_zero (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vdpPerturbedRK4Dynamics τ x u 0 = vdpDiscreteDynamics τ x u := by
  simp [vdpPerturbedRK4Dynamics_apply, vdpDiscreteDynamics_apply]

/-- Explicit 4-stage expansion of `vdpPerturbedRK4Dynamics`. -/
theorem vdpPerturbedRK4Dynamics_eq_stages
    (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) (w : Fin 2 → ℝ) :
    let k₁ := vdpPerturbedVectorField x u w
    let k₂ := vdpPerturbedVectorField (x + (τ / 2) • k₁) u w
    let k₃ := vdpPerturbedVectorField (x + (τ / 2) • k₂) u w
    let k₄ := vdpPerturbedVectorField (x + τ • k₃) u w
    vdpPerturbedRK4Dynamics τ x u w =
      x + (τ / 6 : ℝ) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := by
  dsimp only
  rw [vdpPerturbedRK4Dynamics_apply, rk4Step_eq_add_div_six_smul, rk4Stage4_apply, rk4Stage3_apply,
    rk4Stage2_apply, rk4Stage1_apply]

/-- Quadratic stage cost $L(x, u) = \frac{\tau}{2}(x_2^2 + u^2)$. -/
noncomputable def vdpStageCost (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : ℝ :=
  (τ / 2) * ((x 1) ^ 2 + (u 0) ^ 2)

/-- Function-level unfolding of `vdpStageCost`. -/
theorem vdpStageCost_def (τ : ℝ) :
    vdpStageCost τ = fun x u ↦ (τ / 2) * ((x 1) ^ 2 + (u 0) ^ 2) := by
  unfold vdpStageCost
  rfl

/-- Pointwise evaluation of `vdpStageCost`. -/
@[simp]
theorem vdpStageCost_apply (τ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vdpStageCost τ x u = (τ / 2) * ((x 1) ^ 2 + (u 0) ^ 2) := by
  unfold vdpStageCost
  rfl

/-- Non-negativity of the quadratic stage cost `vdpStageCost` whenever $\tau \ge 0$. -/
theorem vdpStageCost_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    0 ≤ vdpStageCost τ x u := by
  rw [vdpStageCost_apply]
  positivity

/-! ### State, Input, and Disturbance Constraint Sets -/

/-- Euclidean disk state constraint set
$\mathbb{X} = \{x \in \mathbb{R}^2 \mid x^\top x \le 9\}$. -/
def vdpStateSet : Set (Fin 2 → ℝ) :=
  {x | (x 0) ^ 2 + (x 1) ^ 2 ≤ 9}

/-- Membership characterization for `vdpStateSet`. -/
@[simp]
theorem mem_vdpStateSet_iff (x : Fin 2 → ℝ) :
    x ∈ vdpStateSet ↔ (x 0) ^ 2 + (x 1) ^ 2 ≤ 9 := by
  unfold vdpStateSet
  rfl

/-- Control constraint interval $\mathbb{U} = [-2, 2]$. -/
def vdpInputSet : Set (Fin 1 → ℝ) :=
  {u | u 0 ∈ Set.Icc (-2) 2}

/-- Membership characterization for `vdpInputSet`. -/
@[simp]
theorem mem_vdpInputSet_iff (u : Fin 1 → ℝ) :
    u ∈ vdpInputSet ↔ u 0 ∈ Set.Icc (-2) 2 := by
  unfold vdpInputSet
  rfl

/-- Disturbance box $\mathbb{W} = [-0.005, 0.005]^2$. -/
def vdpDisturbanceSet : Set (Fin 2 → ℝ) :=
  {w | w 0 ∈ Set.Icc (-0.005) 0.005 ∧ w 1 ∈ Set.Icc (-0.005) 0.005}

/-- Membership characterization for `vdpDisturbanceSet`. -/
@[simp]
theorem mem_vdpDisturbanceSet_iff (w : Fin 2 → ℝ) :
    w ∈ vdpDisturbanceSet ↔
      w 0 ∈ Set.Icc (-0.005) 0.005 ∧ w 1 ∈ Set.Icc (-0.005) 0.005 := by
  unfold vdpDisturbanceSet
  rfl

/-- Closedness of the state constraint set $\mathbb{X}$. -/
theorem isClosed_vdpStateSet : IsClosed vdpStateSet := by
  have heq : vdpStateSet = {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 ≤ 9} := by
    ext x
    exact mem_vdpStateSet_iff x
  rw [heq]
  exact isClosed_le (by fun_prop) continuous_const

/-- Containment of the Euclidean disk $\mathbb{X}$ in the $\ell_\infty$ closed ball of
radius $3$. -/
theorem vdpStateSet_subset_closedBall : vdpStateSet ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 3 := by
  intro x hx
  rw [mem_vdpStateSet_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · have h0 : x 0 ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' h0 (by norm_num))
  · have h1 : x 1 ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (by norm_num))

/-- Compactness of the state constraint set $\mathbb{X}$. -/
theorem isCompact_vdpStateSet : IsCompact vdpStateSet :=
  (isCompact_closedBall (0 : Fin 2 → ℝ) 3).of_isClosed_subset
    isClosed_vdpStateSet vdpStateSet_subset_closedBall

/-- Convexity of the state constraint set $\mathbb{X}$. -/
theorem convex_vdpStateSet : Convex ℝ vdpStateSet := by
  intro x hx y hy a b ha hb hab
  simp only [mem_vdpStateSet_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have hid :
      (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 +
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) =
      (a + b) * (a * ((x 0) ^ 2 + (x 1) ^ 2) + b * ((y 0) ^ 2 + (y 1) ^ 2)) := by ring
  rw [hab, one_mul] at hid
  have hsq : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
  nlinarith

/-- Nonemptiness of the state constraint set $\mathbb{X}$ ($0 \in \mathbb{X}$). -/
theorem nonempty_vdpStateSet : vdpStateSet.Nonempty := by
  refine ⟨0, ?_⟩
  simp only [mem_vdpStateSet_iff, Pi.zero_apply]
  norm_num

/-- Compactness of the control constraint set $\mathbb{U} = [-2, 2]$. -/
theorem isCompact_vdpInputSet : IsCompact vdpInputSet := by
  have heq : vdpInputSet = (Homeomorph.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (-2) 2 := by
    ext u
    simp [mem_vdpInputSet_iff]
  rw [heq]
  exact (Homeomorph.funUnique (Fin 1) ℝ).isCompact_preimage.mpr isCompact_Icc

/-- Convexity of the control constraint set $\mathbb{U} = [-2, 2]$. -/
theorem convex_vdpInputSet : Convex ℝ vdpInputSet := by
  intro u hu v hv a b ha hb hab
  simp only [mem_vdpInputSet_iff, Set.mem_Icc, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hu hv ⊢
  constructor <;> nlinarith

/-- Nonemptiness of the control constraint set $\mathbb{U}$ ($0 \in \mathbb{U}$). -/
theorem nonempty_vdpInputSet : vdpInputSet.Nonempty := by
  refine ⟨0, ?_⟩
  simp only [mem_vdpInputSet_iff, Pi.zero_apply, Set.mem_Icc]
  constructor <;> norm_num

/-- Compactness of the disturbance box $\mathbb{W} = [-0.005, 0.005]^2$. -/
theorem isCompact_vdpDisturbanceSet : IsCompact vdpDisturbanceSet := by
  have heq : vdpDisturbanceSet =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-0.005) 0.005) := by
    ext w
    simp only [mem_vdpDisturbanceSet_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Convexity of the disturbance box $\mathbb{W} = [-0.005, 0.005]^2$. -/
theorem convex_vdpDisturbanceSet : Convex ℝ vdpDisturbanceSet := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  simp only [mem_vdpDisturbanceSet_iff, Set.mem_Icc, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hw₁ hw₂ ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [hw₁.1.1, hw₁.1.2, hw₁.2.1, hw₁.2.2,
    hw₂.1.1, hw₂.1.2, hw₂.2.1, hw₂.2.2]

/-- Nonemptiness of the disturbance box $\mathbb{W}$ ($0 \in \mathbb{W}$). -/
theorem nonempty_vdpDisturbanceSet : vdpDisturbanceSet.Nonempty := by
  refine ⟨0, ?_⟩
  simp only [mem_vdpDisturbanceSet_iff, Pi.zero_apply, Set.mem_Icc]
  constructor <;> constructor <;> norm_num

/-- Complete Van der Pol `DisturbedControlSystem` with sampling period $\tau = 0.05 = 1 / 20$. -/
noncomputable def vdpSystem : DisturbedControlSystem 2 1 where
  f := vdpDiscreteDynamics (1 / 20)
  𝕏 := vdpStateSet
  𝕌 := vdpInputSet
  𝕎 := vdpDisturbanceSet
  isClosed_𝕏 := isClosed_vdpStateSet
  convex_𝕏 := convex_vdpStateSet
  isCompact_𝕌 := isCompact_vdpInputSet
  convex_𝕌 := convex_vdpInputSet
  isCompact_𝕎 := isCompact_vdpDisturbanceSet
  convex_𝕎 := convex_vdpDisturbanceSet
  nonempty_𝕎 := nonempty_vdpDisturbanceSet

@[simp]
theorem vdpSystem_f : vdpSystem.f = vdpDiscreteDynamics (1 / 20) := by
  unfold vdpSystem
  rfl

@[simp]
theorem vdpSystem_𝕏 : vdpSystem.𝕏 = vdpStateSet := by
  unfold vdpSystem
  rfl

@[simp]
theorem vdpSystem_𝕌 : vdpSystem.𝕌 = vdpInputSet := by
  unfold vdpSystem
  rfl

@[simp]
theorem vdpSystem_𝕎 : vdpSystem.𝕎 = vdpDisturbanceSet := by
  unfold vdpSystem
  rfl

/-! ### $C^2$ Regularity and Assumption 1 Verification -/

/-- Smoothness of the continuous-time Van der Pol vector field in $(x, u)$. -/
theorem vdpVectorField_contDiff_top :
    ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpVectorField p.1 p.2) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h0 : (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpVectorField p.1 p.2 0) =
        fun p ↦ p.1 1 := by
      ext p
      simp [vdpVectorField_apply]
    rw [h0]
    fun_prop
  · have h1 : (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpVectorField p.1 p.2 1) =
        fun p ↦ -p.1 0 - (1 / 2) * p.1 1 * (1 - (p.1 0) ^ 2) + p.1 0 * p.2 0 := by
      ext p
      simp [vdpVectorField_apply]
    rw [h1]
    fun_prop

/-- Smoothness ($C^\omega / C^\infty$) of the RK4 discrete-time map `vdpDiscreteDynamics τ`
in $(x, u)$. -/
theorem vdpDiscreteDynamics_contDiff_top (τ : ℝ) :
    ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpDiscreteDynamics τ p.1 p.2) := by
  have h_eq : (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpDiscreteDynamics τ p.1 p.2) =
      fun p ↦ p.1 + (τ / 6 : ℝ) •
        (vdpVectorField p.1 p.2 +
          (2 : ℝ) • vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2 +
          (2 : ℝ) • vdpVectorField
            (p.1 + (τ / 2) • vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2) p.2 +
          vdpVectorField (p.1 + τ • vdpVectorField
            (p.1 + (τ / 2) • vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2)
            p.2) p.2) := by
    funext p
    exact vdpDiscreteDynamics_eq_stages τ p.1 p.2
  rw [h_eq]
  have hf := vdpVectorField_contDiff_top
  have hk₁ : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpVectorField p.1 p.2) := hf
  have hk₂ : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
      vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2) :=
    hf.comp ((contDiff_fst.add (hk₁.const_smul (τ / 2))).prodMk contDiff_snd)
  have hk₃ : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
      vdpVectorField (p.1 + (τ / 2) •
        vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2) p.2) :=
    hf.comp ((contDiff_fst.add (hk₂.const_smul (τ / 2))).prodMk contDiff_snd)
  have hk₄ : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
      vdpVectorField (p.1 + τ • vdpVectorField
        (p.1 + (τ / 2) • vdpVectorField (p.1 + (τ / 2) • vdpVectorField p.1 p.2) p.2) p.2)
        p.2) :=
    hf.comp ((contDiff_fst.add (hk₃.const_smul τ)).prodMk contDiff_snd)
  exact contDiff_fst.add
    ((((hk₁.add (hk₂.const_smul 2)).add (hk₃.const_smul 2)).add hk₄).const_smul (τ / 6))

/-- Twice continuous differentiability ($C^2$) of `vdpDiscreteDynamics τ` in $(x, u)$. -/
theorem vdpDiscreteDynamics_contDiff (τ : ℝ) :
    ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpDiscreteDynamics τ p.1 p.2) :=
  (vdpDiscreteDynamics_contDiff_top τ).of_le le_top

/-- Continuity of `vdpDiscreteDynamics τ` on `(Fin 2 → ℝ) × (Fin 1 → ℝ)`. -/
theorem vdpDiscreteDynamics_continuous (τ : ℝ) :
    Continuous (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpDiscreteDynamics τ p.1 p.2) :=
  (vdpDiscreteDynamics_contDiff τ).continuous

/-- Smoothness of the disturbed continuous-time Van der Pol vector field in $(x, u, w)$. -/
theorem vdpPerturbedVectorField_contDiff_top :
    ContDiff ℝ ⊤
      (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
        vdpPerturbedVectorField p.1 p.2.1 p.2.2) := by
  simp only [vdpPerturbedVectorField_def]
  exact (vdpVectorField_contDiff_top.comp (contDiff_fst.prodMk contDiff_snd.fst)).add
    contDiff_snd.snd

/-- Smoothness ($C^\infty$) of the disturbed RK4 discrete-time map
`vdpPerturbedRK4Dynamics τ` in $(x, u, w)$. -/
theorem vdpPerturbedRK4Dynamics_contDiff_top (τ : ℝ) :
    ContDiff ℝ ⊤
      (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
        vdpPerturbedRK4Dynamics τ p.1 p.2.1 p.2.2) := by
  have h_eq :
      (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
        vdpPerturbedRK4Dynamics τ p.1 p.2.1 p.2.2) =
      fun p ↦ p.1 + (τ / 6 : ℝ) •
        (vdpPerturbedVectorField p.1 p.2.1 p.2.2 +
          (2 : ℝ) • vdpPerturbedVectorField
            (p.1 + (τ / 2) • vdpPerturbedVectorField p.1 p.2.1 p.2.2) p.2.1 p.2.2 +
          (2 : ℝ) • vdpPerturbedVectorField
            (p.1 + (τ / 2) • vdpPerturbedVectorField
              (p.1 + (τ / 2) • vdpPerturbedVectorField p.1 p.2.1 p.2.2) p.2.1 p.2.2)
            p.2.1 p.2.2 +
          vdpPerturbedVectorField
            (p.1 + τ • vdpPerturbedVectorField
              (p.1 + (τ / 2) • vdpPerturbedVectorField
                (p.1 + (τ / 2) • vdpPerturbedVectorField p.1 p.2.1 p.2.2) p.2.1 p.2.2)
              p.2.1 p.2.2)
            p.2.1 p.2.2) := by
    funext p
    exact vdpPerturbedRK4Dynamics_eq_stages τ p.1 p.2.1 p.2.2
  rw [h_eq]
  have hf := vdpPerturbedVectorField_contDiff_top
  have hk₁ := hf
  have hk₂ : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
      vdpPerturbedVectorField
        (p.1 + (τ / 2) • vdpPerturbedVectorField p.1 p.2.1 p.2.2) p.2.1 p.2.2) :=
    hf.comp ((contDiff_fst.add (hk₁.const_smul (τ / 2))).prodMk contDiff_snd)
  have hk₃ : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
      vdpPerturbedVectorField
        (p.1 + (τ / 2) • vdpPerturbedVectorField
          (p.1 + (τ / 2) • vdpPerturbedVectorField p.1 p.2.1 p.2.2) p.2.1 p.2.2)
        p.2.1 p.2.2) :=
    hf.comp ((contDiff_fst.add (hk₂.const_smul (τ / 2))).prodMk contDiff_snd)
  have hk₄ : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
      vdpPerturbedVectorField
        (p.1 + τ • vdpPerturbedVectorField
          (p.1 + (τ / 2) • vdpPerturbedVectorField
            (p.1 + (τ / 2) • vdpPerturbedVectorField p.1 p.2.1 p.2.2) p.2.1 p.2.2)
          p.2.1 p.2.2)
        p.2.1 p.2.2) :=
    hf.comp ((contDiff_fst.add (hk₃.const_smul τ)).prodMk contDiff_snd)
  exact contDiff_fst.add
    ((((hk₁.add (hk₂.const_smul 2)).add (hk₃.const_smul 2)).add hk₄).const_smul (τ / 6))

private theorem vdpVectorField_box_bound {z : Fin 2 → ℝ} {u : Fin 1 → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hz0 : |z 0| ≤ 4) (hz1 : |z 1| ≤ B) (hu : |u 0| ≤ 2) :
    |vdpVectorField z u 0| ≤ B ∧ |vdpVectorField z u 1| ≤ 12 + (17 / 2) * B := by
  refine ⟨by simpa using hz1, ?_⟩
  simp only [vdpVectorField_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hz0_sq : (z 0) ^ 2 ≤ 16 := by nlinarith [abs_le.mp hz0]
  have h1z0 : |1 - (z 0) ^ 2| ≤ 17 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z 0)]
  have hterm1 : |(1 / 2 : ℝ) * z 1 * (1 - (z 0) ^ 2)| ≤ (17 / 2) * B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [abs_nonneg (z 1), abs_nonneg (1 - (z 0) ^ 2)]
  have hterm2 : |z 0 * u 0| ≤ 8 := by
    rw [abs_mul]; nlinarith [abs_nonneg (z 0), abs_nonneg (u 0)]
  have h_tri := abs_add_le (-z 0 - (1 / 2) * z 1 * (1 - (z 0) ^ 2)) (z 0 * u 0)
  have h_tri2 : |-z 0 - (1 / 2) * z 1 * (1 - (z 0) ^ 2)| ≤
      |z 0| + |(1 / 2) * z 1 * (1 - (z 0) ^ 2)| := by
    have h := abs_sub_le (-z 0) 0 ((1 / 2) * z 1 * (1 - (z 0) ^ 2))
    rwa [sub_zero, zero_sub, abs_neg, abs_neg] at h
  linarith

private theorem vdpVectorField_lip_on_box {a b : Fin 2 → ℝ} {u : Fin 1 → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (ha0 : |a 0| ≤ 4) (hb0 : |b 0| ≤ 4) (hb1 : |b 1| ≤ 6)
    (hu : |u 0| ≤ 2) (hdiff0 : |a 0 - b 0| ≤ d) (hdiff1 : |a 1 - b 1| ≤ d) :
    |vdpVectorField a u 0 - vdpVectorField b u 0| ≤ 36 * d ∧
      |vdpVectorField a u 1 - vdpVectorField b u 1| ≤ 36 * d := by
  refine ⟨by simp only [vdpVectorField_apply, Matrix.cons_val_zero]; linarith, ?_⟩
  have hid : vdpVectorField a u 1 - vdpVectorField b u 1 =
      (a 0 - b 0) * (-1 + (1 / 2) * b 1 * (a 0 + b 0) + u 0) -
        (a 1 - b 1) * ((1 / 2) * (1 - (a 0) ^ 2)) := by
    simp only [vdpVectorField_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hc1 : |-1 + (1 / 2) * b 1 * (a 0 + b 0) + u 0| ≤ 27 := by
    have hab : |b 1 * (a 0 + b 0)| ≤ 48 := by
      rw [abs_mul]
      have ha0b0 : |a 0 + b 0| ≤ 8 := (abs_add_le (a 0) (b 0)).trans (by linarith)
      nlinarith [abs_nonneg (b 1), abs_nonneg (a 0 + b 0)]
    rw [abs_le] at hab ⊢; constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2]
  have hc2 : |(1 / 2 : ℝ) * (1 - (a 0) ^ 2)| ≤ 17 / 2 := by
    have ha0_sq : (a 0) ^ 2 ≤ 16 := by nlinarith [abs_le.mp ha0]
    have h1a0 : |1 - (a 0) ^ 2| ≤ 17 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a 0)]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  rw [hid]
  have htri :
      |(a 0 - b 0) * (-1 + (1 / 2) * b 1 * (a 0 + b 0) + u 0) -
          (a 1 - b 1) * ((1 / 2) * (1 - (a 0) ^ 2))| ≤
        |a 0 - b 0| * |-1 + (1 / 2) * b 1 * (a 0 + b 0) + u 0| +
          |a 1 - b 1| * |(1 / 2) * (1 - (a 0) ^ 2)| := by
    have h := abs_sub_le ((a 0 - b 0) * (-1 + (1 / 2) * b 1 * (a 0 + b 0) + u 0)) 0
      ((a 1 - b 1) * ((1 / 2) * (1 - (a 0) ^ 2)))
    rwa [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul] at h
  have hm1 : |a 0 - b 0| * |-1 + (1 / 2) * b 1 * (a 0 + b 0) + u 0| ≤ d * 27 :=
    mul_le_mul hdiff0 hc1 (abs_nonneg _) hd
  have hm2 : |a 1 - b 1| * |(1 / 2 : ℝ) * (1 - (a 0) ^ 2)| ≤ d * (17 / 2) :=
    mul_le_mul hdiff1 hc2 (abs_nonneg _) hd
  linarith

private theorem abs_add_smul_le {a b c B₁ B₂ : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ B₁) (hb : |b| ≤ B₂) :
    |a + c * b| ≤ B₁ + c * B₂ := by
  have htri := abs_add_le a (c * b)
  rw [abs_mul, abs_of_nonneg hc] at htri
  nlinarith

/-- Sound conservative embedding of the disturbed-ODE RK4 discretization (`CLF.tex:600-606`)
into `vdpSystem` (Eq. (1)): on $\mathbb{X} \times \mathbb{U} \times \mathbb{W}$ at
$\tau = 0.05$, integrating piecewise-constant $w \in \mathbb{W}$ inside RK4 differs from the
nominal RK4 map by at most $O(\tau \|w\|_\infty) < 0.005$, so the discrepancy lies inside
$\mathbb{W} = [-0.005, 0.005]^2$. -/
theorem vdpPerturbedRK4Dynamics_sub_nominal_mem
    {x : Fin 2 → ℝ} (hx : x ∈ vdpStateSet) {u : Fin 1 → ℝ} (hu : u ∈ vdpInputSet)
    {w : Fin 2 → ℝ} (hw : w ∈ vdpDisturbanceSet) :
    vdpPerturbedRK4Dynamics (1 / 20) x u w - vdpDiscreteDynamics (1 / 20) x u ∈
      vdpDisturbanceSet := by
  have hx_ball := vdpStateSet_subset_closedBall hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hx_ball
  have hx0 : |x 0| ≤ 3 := by simpa [Real.norm_eq_abs] using hx_ball 0
  have hx1 : |x 1| ≤ 3 := by simpa [Real.norm_eq_abs] using hx_ball 1
  have hu0 : |u 0| ≤ 2 := abs_le.mpr (mem_vdpInputSet_iff u |>.mp hu)
  have hw_mem := (mem_vdpDisturbanceSet_iff w).mp hw
  have hw0 : |w 0| ≤ 1 / 200 := abs_le.mpr (by constructor <;> linarith [hw_mem.1.1, hw_mem.1.2])
  have hw1 : |w 1| ≤ 1 / 200 := abs_le.mpr (by constructor <;> linarith [hw_mem.2.1, hw_mem.2.2])
  let k₁ := vdpVectorField x u
  let k₂ := vdpVectorField (x + ((1 / 20 : ℝ) / 2) • k₁) u
  let k₃ := vdpVectorField (x + ((1 / 20 : ℝ) / 2) • k₂) u
  let k₄ := vdpVectorField (x + (1 / 20 : ℝ) • k₃) u
  let kp₁ := vdpPerturbedVectorField x u w
  let kp₂ := vdpPerturbedVectorField (x + ((1 / 20 : ℝ) / 2) • kp₁) u w
  let kp₃ := vdpPerturbedVectorField (x + ((1 / 20 : ℝ) / 2) • kp₂) u w
  let kp₄ := vdpPerturbedVectorField (x + (1 / 20 : ℝ) • kp₃) u w
  have hk₁_b := vdpVectorField_box_bound (by norm_num) (by linarith) hx1 hu0
  have hkp₁_0 : |kp₁ 0| ≤ 3 + 1 / 200 := by
    have := abs_add_le (k₁ 0) (w 0)
    change |k₁ 0 + w 0| ≤ _; linarith [hk₁_b.1]
  have hkp₁_1 : |kp₁ 1| ≤ 12 + (17 / 2) * 3 + 1 / 200 := by
    have := abs_add_le (k₁ 1) (w 1)
    change |k₁ 1 + w 1| ≤ _; linarith [hk₁_b.2]
  have hx₂_0 : |(x + ((1 / 20 : ℝ) / 2) • k₁) 0| ≤ 4 :=
    (abs_add_smul_le (by norm_num) hx0 hk₁_b.1).trans (by norm_num)
  have hx₂_1 : |(x + ((1 / 20 : ℝ) / 2) • k₁) 1| ≤ 4 :=
    (abs_add_smul_le (by norm_num) hx1 hk₁_b.2).trans (by norm_num)
  have hxp₂_0 : |(x + ((1 / 20 : ℝ) / 2) • kp₁) 0| ≤ 4 :=
    (abs_add_smul_le (by norm_num) hx0 hkp₁_0).trans (by norm_num)
  have hxp₂_1 : |(x + ((1 / 20 : ℝ) / 2) • kp₁) 1| ≤ 4 :=
    (abs_add_smul_le (by norm_num) hx1 hkp₁_1).trans (by norm_num)
  have hk₂_b := vdpVectorField_box_bound (by norm_num) hx₂_0 hx₂_1 hu0
  have hkp₂_f := vdpVectorField_box_bound (by norm_num) hxp₂_0 hxp₂_1 hu0
  have hkp₂_0 : |kp₂ 0| ≤ 4 + 1 / 200 := by
    have := abs_add_le (vdpVectorField (x + ((1 / 20 : ℝ) / 2) • kp₁) u 0) (w 0)
    change |vdpVectorField _ u 0 + w 0| ≤ _; linarith [hkp₂_f.1]
  have hkp₂_1 : |kp₂ 1| ≤ 12 + (17 / 2) * 4 + 1 / 200 := by
    have := abs_add_le (vdpVectorField (x + ((1 / 20 : ℝ) / 2) • kp₁) u 1) (w 1)
    change |vdpVectorField _ u 1 + w 1| ≤ _; linarith [hkp₂_f.2]
  have hx₃_0 : |(x + ((1 / 20 : ℝ) / 2) • k₂) 0| ≤ 4 :=
    (abs_add_smul_le (by norm_num) hx0 hk₂_b.1).trans (by norm_num)
  have hx₃_1 : |(x + ((1 / 20 : ℝ) / 2) • k₂) 1| ≤ 5 :=
    (abs_add_smul_le (by norm_num) hx1 hk₂_b.2).trans (by norm_num)
  have hxp₃_0 : |(x + ((1 / 20 : ℝ) / 2) • kp₂) 0| ≤ 4 :=
    (abs_add_smul_le (by norm_num) hx0 hkp₂_0).trans (by norm_num)
  have hxp₃_1 : |(x + ((1 / 20 : ℝ) / 2) • kp₂) 1| ≤ 5 :=
    (abs_add_smul_le (by norm_num) hx1 hkp₂_1).trans (by norm_num)
  have hk₃_b := vdpVectorField_box_bound (by norm_num) hx₃_0 hx₃_1 hu0
  have hkp₃_f := vdpVectorField_box_bound (by norm_num) hxp₃_0 hxp₃_1 hu0
  have hkp₃_0 : |kp₃ 0| ≤ 5 + 1 / 200 := by
    have := abs_add_le (vdpVectorField (x + ((1 / 20 : ℝ) / 2) • kp₂) u 0) (w 0)
    change |vdpVectorField _ u 0 + w 0| ≤ _; linarith [hkp₃_f.1]
  have hx₄_0 : |(x + (1 / 20 : ℝ) • k₃) 0| ≤ 4 :=
    (abs_add_smul_le (by norm_num) hx0 hk₃_b.1).trans (by norm_num)
  have hx₄_1 : |(x + (1 / 20 : ℝ) • k₃) 1| ≤ 6 :=
    (abs_add_smul_le (by norm_num) hx1 hk₃_b.2).trans (by norm_num)
  have hxp₄_0 : |(x + (1 / 20 : ℝ) • kp₃) 0| ≤ 4 :=
    (abs_add_smul_le (by norm_num) hx0 hkp₃_0).trans (by norm_num)
  have hdx₂_0 : |(x + ((1 / 20 : ℝ) / 2) • kp₁) 0 - (x + ((1 / 20 : ℝ) / 2) • k₁) 0| ≤
      (1 / 40 : ℝ) * (1 / 200) := by
    have h : (x + ((1 / 20 : ℝ) / 2) • kp₁) 0 - (x + ((1 / 20 : ℝ) / 2) • k₁) 0 =
        (1 / 40 : ℝ) * w 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [kp₁, k₁]; rw [vdpPerturbedVectorField_apply, Pi.add_apply]; ring
    rw [h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40)]; linarith
  have hdx₂_1 : |(x + ((1 / 20 : ℝ) / 2) • kp₁) 1 - (x + ((1 / 20 : ℝ) / 2) • k₁) 1| ≤
      (1 / 40 : ℝ) * (1 / 200) := by
    have h : (x + ((1 / 20 : ℝ) / 2) • kp₁) 1 - (x + ((1 / 20 : ℝ) / 2) • k₁) 1 =
        (1 / 40 : ℝ) * w 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [kp₁, k₁]; rw [vdpPerturbedVectorField_apply, Pi.add_apply]; ring
    rw [h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40)]; linarith
  have hlip₂ := vdpVectorField_lip_on_box (by norm_num) hxp₂_0 hx₂_0 (by linarith)
    hu0 hdx₂_0 hdx₂_1
  have hdk₂_0 : |kp₂ 0 - k₂ 0| ≤ 2 * (1 / 200 : ℝ) := by
    have h : kp₂ 0 - k₂ 0 =
        (vdpVectorField (x + ((1 / 20 : ℝ) / 2) • kp₁) u 0 -
          vdpVectorField (x + ((1 / 20 : ℝ) / 2) • k₁) u 0) + w 0 := by
      dsimp only [kp₂, k₂]; rw [vdpPerturbedVectorField_apply, Pi.add_apply]; ring
    rw [h]; exact (abs_add_le _ _).trans (by linarith [hlip₂.1])
  have hdk₂_1 : |kp₂ 1 - k₂ 1| ≤ 2 * (1 / 200 : ℝ) := by
    have h : kp₂ 1 - k₂ 1 =
        (vdpVectorField (x + ((1 / 20 : ℝ) / 2) • kp₁) u 1 -
          vdpVectorField (x + ((1 / 20 : ℝ) / 2) • k₁) u 1) + w 1 := by
      dsimp only [kp₂, k₂]; rw [vdpPerturbedVectorField_apply, Pi.add_apply]; ring
    rw [h]; exact (abs_add_le _ _).trans (by linarith [hlip₂.2])
  have hdx₃_0 : |(x + ((1 / 20 : ℝ) / 2) • kp₂) 0 - (x + ((1 / 20 : ℝ) / 2) • k₂) 0| ≤
      (1 / 20 : ℝ) * (1 / 200) := by
    have h : (x + ((1 / 20 : ℝ) / 2) • kp₂) 0 - (x + ((1 / 20 : ℝ) / 2) • k₂) 0 =
        (1 / 40 : ℝ) * (kp₂ 0 - k₂ 0) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40)]; linarith
  have hdx₃_1 : |(x + ((1 / 20 : ℝ) / 2) • kp₂) 1 - (x + ((1 / 20 : ℝ) / 2) • k₂) 1| ≤
      (1 / 20 : ℝ) * (1 / 200) := by
    have h : (x + ((1 / 20 : ℝ) / 2) • kp₂) 1 - (x + ((1 / 20 : ℝ) / 2) • k₂) 1 =
        (1 / 40 : ℝ) * (kp₂ 1 - k₂ 1) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40)]; linarith
  have hlip₃ := vdpVectorField_lip_on_box (by norm_num) hxp₃_0 hx₃_0 (by linarith)
    hu0 hdx₃_0 hdx₃_1
  have hdk₃_0 : |kp₃ 0 - k₃ 0| ≤ 3 * (1 / 200 : ℝ) := by
    have h : kp₃ 0 - k₃ 0 =
        (vdpVectorField (x + ((1 / 20 : ℝ) / 2) • kp₂) u 0 -
          vdpVectorField (x + ((1 / 20 : ℝ) / 2) • k₂) u 0) + w 0 := by
      dsimp only [kp₃, k₃]; rw [vdpPerturbedVectorField_apply, Pi.add_apply]; ring
    rw [h]; exact (abs_add_le _ _).trans (by linarith [hlip₃.1])
  have hdk₃_1 : |kp₃ 1 - k₃ 1| ≤ 3 * (1 / 200 : ℝ) := by
    have h : kp₃ 1 - k₃ 1 =
        (vdpVectorField (x + ((1 / 20 : ℝ) / 2) • kp₂) u 1 -
          vdpVectorField (x + ((1 / 20 : ℝ) / 2) • k₂) u 1) + w 1 := by
      dsimp only [kp₃, k₃]; rw [vdpPerturbedVectorField_apply, Pi.add_apply]; ring
    rw [h]; exact (abs_add_le _ _).trans (by linarith [hlip₃.2])
  have hdx₄_0 : |(x + (1 / 20 : ℝ) • kp₃) 0 - (x + (1 / 20 : ℝ) • k₃) 0| ≤
      (3 / 20 : ℝ) * (1 / 200) := by
    have h : (x + (1 / 20 : ℝ) • kp₃) 0 - (x + (1 / 20 : ℝ) • k₃) 0 =
        (1 / 20 : ℝ) * (kp₃ 0 - k₃ 0) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]; linarith
  have hdx₄_1 : |(x + (1 / 20 : ℝ) • kp₃) 1 - (x + (1 / 20 : ℝ) • k₃) 1| ≤
      (3 / 20 : ℝ) * (1 / 200) := by
    have h : (x + (1 / 20 : ℝ) • kp₃) 1 - (x + (1 / 20 : ℝ) • k₃) 1 =
        (1 / 20 : ℝ) * (kp₃ 1 - k₃ 1) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]; linarith
  have hlip₄ := vdpVectorField_lip_on_box (by norm_num) hxp₄_0 hx₄_0 hx₄_1
    hu0 hdx₄_0 hdx₄_1
  have hdk₄_0 : |kp₄ 0 - k₄ 0| ≤ 7 * (1 / 200 : ℝ) := by
    have h : kp₄ 0 - k₄ 0 =
        (vdpVectorField (x + (1 / 20 : ℝ) • kp₃) u 0 -
          vdpVectorField (x + (1 / 20 : ℝ) • k₃) u 0) + w 0 := by
      dsimp only [kp₄, k₄]; rw [vdpPerturbedVectorField_apply, Pi.add_apply]; ring
    rw [h]; exact (abs_add_le _ _).trans (by linarith [hlip₄.1])
  have hdk₄_1 : |kp₄ 1 - k₄ 1| ≤ 7 * (1 / 200 : ℝ) := by
    have h : kp₄ 1 - k₄ 1 =
        (vdpVectorField (x + (1 / 20 : ℝ) • kp₃) u 1 -
          vdpVectorField (x + (1 / 20 : ℝ) • k₃) u 1) + w 1 := by
      dsimp only [kp₄, k₄]; rw [vdpPerturbedVectorField_apply, Pi.add_apply]; ring
    rw [h]; exact (abs_add_le _ _).trans (by linarith [hlip₄.2])
  rw [mem_vdpDisturbanceSet_iff, vdpPerturbedRK4Dynamics_eq_stages, vdpDiscreteDynamics_eq_stages]
  change (x 0 + (1 / 20 / 6) * (kp₁ 0 + 2 * kp₂ 0 + 2 * kp₃ 0 + kp₄ 0)) -
        (x 0 + (1 / 20 / 6) * (k₁ 0 + 2 * k₂ 0 + 2 * k₃ 0 + k₄ 0)) ∈ Set.Icc (-0.005) 0.005 ∧
      (x 1 + (1 / 20 / 6) * (kp₁ 1 + 2 * kp₂ 1 + 2 * kp₃ 1 + kp₄ 1)) -
        (x 1 + (1 / 20 / 6) * (k₁ 1 + 2 * k₂ 1 + 2 * k₃ 1 + k₄ 1)) ∈ Set.Icc (-0.005) 0.005
  have hdk₁_0 : |kp₁ 0 - k₁ 0| ≤ 1 / 200 := by
    dsimp only [kp₁, k₁]; rw [vdpPerturbedVectorField_apply, Pi.add_apply, add_sub_cancel_left]
    exact hw0
  have hdk₁_1 : |kp₁ 1 - k₁ 1| ≤ 1 / 200 := by
    dsimp only [kp₁, k₁]; rw [vdpPerturbedVectorField_apply, Pi.add_apply, add_sub_cancel_left]
    exact hw1
  rw [abs_le] at hdk₁_0 hdk₁_1 hdk₂_0 hdk₂_1 hdk₃_0 hdk₃_1 hdk₄_0 hdk₄_1
  have h_hi : (1 / 20 / 6 : ℝ) * (1 / 200 + 2 * (2 * (1 / 200)) + 2 * (3 * (1 / 200)) +
      7 * (1 / 200)) ≤ 0.005 := by norm_num
  have h_lo : (-0.005 : ℝ) ≤ (1 / 20 / 6 : ℝ) * (-(1 / 200) + 2 * (-(2 * (1 / 200))) +
      2 * (-(3 * (1 / 200))) + -(7 * (1 / 200))) := by norm_num
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every one-step state of the disturbed-ODE RK4 discretization (`CLF.tex:600-606`) on
$\mathbb{X} \times \mathbb{U} \times \mathbb{W}$ lies in the one-step reachable set of
`vdpSystem` (Eq. (1)). -/
theorem vdpPerturbedRK4Dynamics_mem_reachable
    {x : Fin 2 → ℝ} (hx : x ∈ vdpSystem.𝕏) {u : Fin 1 → ℝ} (hu : u ∈ vdpSystem.𝕌)
    {w : Fin 2 → ℝ} (hw : w ∈ vdpSystem.𝕎) :
    ∃ w' ∈ vdpSystem.𝕎, vdpPerturbedRK4Dynamics (1 / 20) x u w = vdpSystem.f x u + w' := by
  refine ⟨vdpPerturbedRK4Dynamics (1 / 20) x u w - vdpDiscreteDynamics (1 / 20) x u,
    vdpPerturbedRK4Dynamics_sub_nominal_mem hx hu hw, ?_⟩
  simp [vdpSystem_f]

/-- Qualitative $C^2$ Assumption 1 for the Section 4 Van der Pol system with
exponent $\alpha = 2$ and $\gamma \ge 0$. -/
theorem vdpDiscreteDynamics_simplexJensenErrorBound :
    ∃ γ ≥ (0 : ℝ), HasSimplexJensenErrorBound vdpSystem.f vdpSystem.𝕏 vdpSystem.𝕌 γ 2 := by
  rw [vdpSystem_f, vdpSystem_𝕏, vdpSystem_𝕌]
  have hf2 : ContDiff ℝ 2 (Function.uncurry (vdpDiscreteDynamics (1 / 20))) :=
    vdpDiscreteDynamics_contDiff (1 / 20)
  exact hasSimplexJensenErrorBound_of_contDiff isCompact_vdpStateSet convex_vdpStateSet
    isCompact_vdpInputSet convex_vdpInputSet hf2 0

/-- Qualitative $C^2$ Assumption 1 for the Section 4 Van der Pol system with $\alpha = 2$
and explicit lower bound $\gamma \ge 0.05$ (`1 / 20`), matching `CLF.tex:617`. -/
theorem vdpDiscreteDynamics_simplexJensenErrorBound_ge_pointZeroFive :
    ∃ γ ≥ (1 / 20 : ℝ), HasSimplexJensenErrorBound vdpSystem.f vdpSystem.𝕏 vdpSystem.𝕌 γ 2 := by
  rw [vdpSystem_f, vdpSystem_𝕏, vdpSystem_𝕌]
  have hf2 : ContDiff ℝ 2 (Function.uncurry (vdpDiscreteDynamics (1 / 20))) :=
    vdpDiscreteDynamics_contDiff (1 / 20)
  exact hasSimplexJensenErrorBound_of_contDiff isCompact_vdpStateSet convex_vdpStateSet
    isCompact_vdpInputSet convex_vdpInputSet hf2 (1 / 20)

/-- Existence of a Fréchet derivative with Lipschitz constant $\gamma \ge 0$ on
Euclidean pair coordinates `euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌)`. -/
theorem vdpDiscreteDynamics_lipschitz_fderiv_euclid :
    ∃ γ ≥ (0 : ℝ),
      ∃ DF : EuclideanSpace ℝ (Fin (2 + 1)) → EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] (Fin 2 → ℝ),
        (∀ p ∈ euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌),
          HasFDerivAt (Function.uncurry vdpSystem.f ∘ euclidPairEquiv.symm) (DF p) p) ∧
        (∀ p ∈ euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌),
          ∀ q ∈ euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌),
            ‖DF p - DF q‖ ≤ γ * ‖p - q‖) := by
  rw [vdpSystem_f, vdpSystem_𝕏, vdpSystem_𝕌]
  have hf2 : ContDiff ℝ 2 (Function.uncurry (vdpDiscreteDynamics (1 / 20))) :=
    vdpDiscreteDynamics_contDiff (1 / 20)
  obtain ⟨M, hM, hDF⟩ := exists_lipschitz_fderiv_euclid_of_contDiff_isCompact
    hf2 isCompact_vdpStateSet convex_vdpStateSet isCompact_vdpInputSet convex_vdpInputSet
  have hcomp : ContDiff ℝ 2 (Function.uncurry (vdpDiscreteDynamics (1 / 20)) ∘
      euclidPairEquiv.symm) :=
    euclidPairEquiv.symm.toContinuousLinearEquiv.contDiff_comp_iff.mpr hf2
  exact ⟨M, hM,
    fderiv ℝ (Function.uncurry (vdpDiscreteDynamics (1 / 20)) ∘ euclidPairEquiv.symm),
    fun p _ ↦ (hcomp.differentiable (by norm_num) p).hasFDerivAt, hDF⟩

/-! ### Certified Euclidean Hessian Bound (`M = 3 / 10`) and `γ = 0.05` (`CLF.tex:617`) -/

private theorem vdpInEuclidDom_of_mem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌)) : vdpInEuclidDom p := by
  rcases hp with ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
  rw [vdpSystem_𝕏, mem_vdpStateSet_iff] at hx
  rw [vdpSystem_𝕌, mem_vdpInputSet_iff] at hu
  have h0 : euclidPairEquiv (x, u) 0 = x 0 := euclidPairEquiv_apply_castAdd x u 0
  have h1 : euclidPairEquiv (x, u) 1 = x 1 := euclidPairEquiv_apply_castAdd x u 1
  have h2 : euclidPairEquiv (x, u) 2 = u 0 := euclidPairEquiv_apply_natAdd x u 0
  rw [vdpInEuclidDom_iff, h0, h1, h2]
  exact ⟨hx, abs_le.mpr hu⟩

private theorem vdpDiscreteDynamics_eq_vdpRK4Map :
    Function.uncurry (vdpDiscreteDynamics (1 / 20)) ∘ euclidPairEquiv.symm = vdpRK4Map := by
  ext p k
  rw [Function.comp_apply, euclidPairEquiv_symm_apply, Function.uncurry_apply_pair,
    vdpDiscreteDynamics_eq_stages, vdpRK4Map_eq]
  have hx_eq : (fun i ↦ p (Fin.castAdd 1 i)) = ![p 0, p 1] := by
    ext i; fin_cases i <;> simp
  have hu_eq : (fun j ↦ p (Fin.natAdd 2 j)) = ![p 2] := by
    ext j; fin_cases j; simp
  have hvf_eq : vdpVectorField =
      fun x u ↦ ![x 1, -x 0 - (1 / 2) * x 1 * (1 - (x 0) ^ 2) + x 0 * u 0] :=
    vdpVectorField_def
  rw [hx_eq, hu_eq, hvf_eq]
  norm_num

/-- Certified Euclidean Fréchet-derivative Lipschitz constant $M = 3/10$ on
`euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌)`, certifying the Euclidean Assumption 1 bound
$\gamma = 0.05$ (`1 / 20`) from `CLF.tex:617`. -/
theorem vdpDiscreteDynamics_lipschitz_fderiv_euclid_threeTenths :
    ∃ DF : EuclideanSpace ℝ (Fin (2 + 1)) → EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] (Fin 2 → ℝ),
      (∀ p ∈ euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌),
        HasFDerivAt (Function.uncurry vdpSystem.f ∘ euclidPairEquiv.symm) (DF p) p) ∧
      (∀ p ∈ euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌),
        ∀ q ∈ euclidPairEquiv '' (vdpSystem.𝕏 ×ˢ vdpSystem.𝕌),
          ‖DF p - DF q‖ ≤ (3 / 10 : ℝ) * ‖p - q‖) := by
  refine ⟨vdpDiscreteDF, fun p _ ↦ ?_, fun p hp q hq ↦ ?_⟩
  · rw [vdpSystem_f, vdpDiscreteDynamics_eq_vdpRK4Map]
    exact vdpRK4Map_hasFDerivAt p
  · exact vdpDiscreteDF_lipschitz_threeTenths (vdpInEuclidDom_of_mem hp) (vdpInEuclidDom_of_mem hq)

/-- Certified quantitative Euclidean Assumption 1 bound (`CLF.tex:617`) with exact parameter
$\gamma = 0.05$ (`1 / 20`) and $\alpha = 2$ in the Euclidean pair diameter. -/
theorem vdpDiscreteDynamics_simplexJensenErrorBound_euclid_pointZeroFive
    (v : Fin 3 → (Fin 2 → ℝ)) (hv : ∀ i, v i ∈ vdpSystem.𝕏)
    (u : Fin 3 → (Fin 1 → ℝ)) (hu : ∀ i, u i ∈ vdpSystem.𝕌)
    {θ : Fin 3 → ℝ} (hθ : θ ∈ UnitSimplex 3) :
    ‖(∑ i, θ i • vdpSystem.f (v i) (u i)) -
        vdpSystem.f (∑ i, θ i • v i) (∑ i, θ i • u i)‖ ≤
      (1 / 20 : ℝ) *
        (Finset.sup' Finset.univ Finset.univ_nonempty
          fun q : Fin 3 × Fin 3 ↦
            ‖euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2)‖) ^ 2 := by
  obtain ⟨DF, hDF_deriv, hDF_lip⟩ := vdpDiscreteDynamics_lipschitz_fderiv_euclid_threeTenths
  have h𝕏 : Convex ℝ vdpSystem.𝕏 := by rw [vdpSystem_𝕏]; exact convex_vdpStateSet
  have h𝕌 : Convex ℝ vdpSystem.𝕌 := by rw [vdpSystem_𝕌]; exact convex_vdpInputSet
  have h := norm_simplex_jensen_euclid_le_of_lipschitz_fderiv h𝕏 h𝕌 hDF_deriv
    (by norm_num : (0 : ℝ) ≤ 3 / 10) hDF_lip v hv u hu hθ
  have hfac : ((3 / 10 : ℝ) * (2 : ℝ) / (4 * ((2 : ℝ) + 1))) = 1 / 20 := by norm_num
  simpa [hfac] using h

/-- Certified quantitative Assumption 1 (`HasSimplexJensenErrorBound`) in the product
$\ell_\infty$ pair diameter `simplexPairDiameter` with $\gamma = 3/20$ and $\alpha = 2$,
implied by the certified Euclidean bound $\gamma_{\mathrm{euclid}} = 1/20$ via
$\| (x, u) \|_{\ell_2}^2 \le 3 \| (x, u) \|_{\ell_\infty}^2$. -/
theorem vdpDiscreteDynamics_simplexJensenErrorBound_threeTwentieths :
    HasSimplexJensenErrorBound vdpSystem.f vdpSystem.𝕏 vdpSystem.𝕌 (3 / 20) 2 := by
  rw [hasSimplexJensenErrorBound_def]
  refine ⟨by norm_num, by norm_num, fun v hv u hu θ hθ ↦ ?_⟩
  have heuc := vdpDiscreteDynamics_simplexJensenErrorBound_euclid_pointZeroFive v hv u hu hθ
  have hdiam_le :
      (Finset.sup' Finset.univ Finset.univ_nonempty
        fun q : Fin 3 × Fin 3 ↦
          ‖euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2)‖) ^ 2 ≤
        3 * (simplexPairDiameter v u) ^ (2 : ℝ) := by
    have hpair : ∀ q : Fin 3 × Fin 3,
        ‖euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2)‖ ≤
          Real.sqrt 3 * simplexPairDiameter v u := by
      intro q
      have hsq : ‖euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2)‖ ^ 2 ≤
          (Real.sqrt 3 * simplexPairDiameter v u) ^ 2 := by
        have hle_diam : ‖(v q.1 - v q.2, u q.1 - u q.2)‖ ≤ simplexPairDiameter v u := by
          rw [simplexPairDiameter_def]
          exact Finset.le_sup'
            (fun p : Fin 3 × Fin 3 ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖) (Finset.mem_univ q)
        have h0 : |v q.1 0 - v q.2 0| ≤ simplexPairDiameter v u :=
          (norm_le_pi_norm (v q.1 - v q.2) 0).trans (le_max_left _ _ |>.trans hle_diam)
        have h1 : |v q.1 1 - v q.2 1| ≤ simplexPairDiameter v u :=
          (norm_le_pi_norm (v q.1 - v q.2) 1).trans (le_max_left _ _ |>.trans hle_diam)
        have h2 : |u q.1 0 - u q.2 0| ≤ simplexPairDiameter v u :=
          (norm_le_pi_norm (u q.1 - u q.2) 0).trans (le_max_right _ _ |>.trans hle_diam)
        have hd_nn : 0 ≤ simplexPairDiameter v u := simplexPairDiameter_nonneg v u
        have h0s : (v q.1 0 - v q.2 0) ^ 2 ≤ (simplexPairDiameter v u) ^ 2 := by
          rw [← sq_abs (v q.1 0 - v q.2 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
        have h1s : (v q.1 1 - v q.2 1) ^ 2 ≤ (simplexPairDiameter v u) ^ 2 := by
          rw [← sq_abs (v q.1 1 - v q.2 1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h2s : (u q.1 0 - u q.2 0) ^ 2 ≤ (simplexPairDiameter v u) ^ 2 := by
          rw [← sq_abs (u q.1 0 - u q.2 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        have he0 : euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2) 0 = v q.1 0 - v q.2 0 :=
          euclidPairEquiv_apply_castAdd _ _ 0
        have he1 : euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2) 1 = v q.1 1 - v q.2 1 :=
          euclidPairEquiv_apply_castAdd _ _ 1
        have he2 : euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2) 2 = u q.1 0 - u q.2 0 :=
          euclidPairEquiv_apply_natAdd _ _ 0
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, he0, he1, he2, mul_pow,
          Real.sq_sqrt (by norm_num)]
        linarith
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (simplexPairDiameter_nonneg v u)))
    have hsup : (Finset.sup' Finset.univ Finset.univ_nonempty
        fun q : Fin 3 × Fin 3 ↦
          ‖euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2)‖) ≤
        Real.sqrt 3 * simplexPairDiameter v u :=
      Finset.sup'_le _ _ fun q _ ↦ hpair q
    have hpow := pow_le_pow_left₀
      (le_trans (norm_nonneg _) (Finset.le_sup' (fun q : Fin 3 × Fin 3 ↦
        ‖euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2)‖) (Finset.mem_univ (0, 0))))
      hsup 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hpow
    simpa [show (simplexPairDiameter v u) ^ (2 : ℝ) = (simplexPairDiameter v u) ^ (2 : ℕ) by
      norm_num] using hpow
  have h1 : (1 / 20 : ℝ) * (Finset.sup' Finset.univ Finset.univ_nonempty
      fun q : Fin 3 × Fin 3 ↦
        ‖euclidPairEquiv (v q.1 - v q.2, u q.1 - u q.2)‖) ^ 2 ≤
      (1 / 20 : ℝ) * (3 * (simplexPairDiameter v u) ^ (2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hdiam_le (by norm_num)
  linarith [heuc, h1]

/-- Under the product $\ell_\infty$ pair diameter `simplexPairDiameter` used in
`HasSimplexJensenErrorBound`, the value $\gamma = 0.05$ (`1 / 20`) from `CLF.tex:617` does not
hold on `vdpSystem.𝕏 × vdpSystem.𝕌` (where `CLF.tex:617` bounds the Euclidean Hessian spectral
norm rather than the product $\ell_\infty$ norm). -/
theorem vdpDiscreteDynamics_not_simplexJensenErrorBound_pointZeroFive :
    ¬ HasSimplexJensenErrorBound vdpSystem.f vdpSystem.𝕏 vdpSystem.𝕌 (1 / 20) 2 := by
  intro h
  rw [hasSimplexJensenErrorBound_def] at h
  let v : Fin 3 → (Fin 2 → ℝ) :=
    ![![53 / 20, 5 / 4], ![51 / 20, 23 / 20], ![51 / 20, 23 / 20]]
  let u : Fin 3 → (Fin 1 → ℝ) := ![![39 / 20], ![37 / 20], ![37 / 20]]
  let θ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  have hv : ∀ i, v i ∈ vdpSystem.𝕏 := by
    intro i
    rw [vdpSystem_𝕏, mem_vdpStateSet_iff]
    fin_cases i <;> norm_num [v]
  have hu : ∀ i, u i ∈ vdpSystem.𝕌 := by
    intro i
    rw [vdpSystem_𝕌, mem_vdpInputSet_iff]
    fin_cases i <;> norm_num [u]
  have hθ : θ ∈ UnitSimplex 3 := by
    rw [mem_unitSimplex_iff]
    refine ⟨fun i ↦ ?_, by norm_num [Fin.sum_univ_three, θ]⟩
    fin_cases i <;> norm_num [θ]
  have hle := h.2.2 v hv u hu θ hθ
  have hdiam : simplexPairDiameter v u ≤ 1 / 10 := by
    rw [simplexPairDiameter_def]
    refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_
    rw [Prod.norm_def, max_le_iff]
    constructor <;>
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [v, u]
  have hbound : (1 / 20 : ℝ) * (simplexPairDiameter v u) ^ (2 : ℝ) ≤ 1 / 2000 := by
    have hsq : (simplexPairDiameter v u) ^ (2 : ℝ) = (simplexPairDiameter v u) ^ (2 : ℕ) := by
      norm_num
    rw [hsq]
    have h0 := simplexPairDiameter_nonneg v u
    nlinarith
  have hcoord :
      ‖(∑ i, θ i • vdpSystem.f (v i) (u i)) -
          vdpSystem.f (∑ i, θ i • v i) (∑ i, θ i • u i)‖ ≥
        |(∑ i, θ i • vdpSystem.f (v i) (u i)) 1 -
          vdpSystem.f (∑ i, θ i • v i) (∑ i, θ i • u i) 1| := by
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm ((∑ i, θ i • vdpSystem.f (v i) (u i)) -
        vdpSystem.f (∑ i, θ i • v i) (∑ i, θ i • u i)) 1
  have hgap : (1 / 2000 : ℝ) <
      |(∑ i, θ i • vdpSystem.f (v i) (u i)) 1 -
        vdpSystem.f (∑ i, θ i • v i) (∑ i, θ i • u i) 1| := by
    simp only [vdpSystem_f, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      vdpDiscreteDynamics_eq_stages, vdpVectorField_apply, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, v, u, θ]
    norm_num
  linarith

/-! ### Stage Cost Regularity, Bellman Well-Posedness, and NLP Dimension Count -/

/-- Continuity of the Van der Pol quadratic stage cost `vdpStageCost τ`. -/
theorem vdpStageCost_continuous (τ : ℝ) :
    Continuous (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ vdpStageCost τ p.1 p.2) := by
  simp only [vdpStageCost_apply]
  fun_prop

/-- Because $L(x, u) = \frac{\tau}{2}(x_2^2 + u^2)$ is jointly convex, Assumption 2
holds with $\sigma = 0$ and $\beta = 2$. -/
theorem vdpStageCost_concavityDefectBound {τ : ℝ} (hτ : 0 ≤ τ) :
    HasStageCostConcavityDefectBound (vdpStageCost τ) vdpStateSet vdpInputSet 0 2 := by
  refine hasStageCostConcavityDefectBound_of_convex ?_ (by norm_num)
  refine ⟨convex_vdpStateSet.prod convex_vdpInputSet, ?_⟩
  rintro ⟨x₁, u₁⟩ _ ⟨x₂, u₂⟩ _ a b ha hb hab
  simp only [vdpStageCost_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, Pi.add_apply, Pi.smul_apply]
  have hid :
      (a * x₁ 1 + b * x₂ 1) ^ 2 + (a * u₁ 0 + b * u₂ 0) ^ 2 +
        a * b * ((x₁ 1 - x₂ 1) ^ 2 + (u₁ 0 - u₂ 0) ^ 2) =
      (a + b) * (a * ((x₁ 1) ^ 2 + (u₁ 0) ^ 2) + b * ((x₂ 1) ^ 2 + (u₂ 0) ^ 2)) := by ring
  rw [hab, one_mul] at hid
  have hsq : 0 ≤ a * b * ((x₁ 1 - x₂ 1) ^ 2 + (u₁ 0 - u₂ 0) ^ 2) := by positivity
  have hτ2 : 0 ≤ τ / 2 := by linarith
  nlinarith

/-- Decision-variable count $1 + 576(1 + 3) + (48 + 265) = 2618$ for the Van der Pol
2-hemisphere configuration ($\mathsf{f}_1 = 48, \mathsf{f}_2 = 265, \mathsf{v} = 576$). -/
theorem vdp_designProblem_varCount : designProblemVarCount 1 48 265 576 = 2618 := by
  rw [designProblemVarCount_def]

/-- Non-negativity of the finite-horizon HJB value functions for `vdpSystem`. -/
theorem vdpSystem_bellmanValue_nonneg (k : ℕ) (x : Fin 2 → ℝ) :
    0 ≤ bellmanValue vdpSystem.f (vdpStageCost (1 / 20)) vdpSystem.𝕏 vdpSystem.𝕌 vdpSystem.𝕎 k x :=
  bellmanValue_nonneg (fun _ _ _ _ ↦ vdpStageCost_nonneg (by norm_num) _ _)
    nonempty_vdpDisturbanceSet k x

/-- Lower semicontinuity of every finite-horizon HJB value function for `vdpSystem`. -/
theorem vdpSystem_bellmanValue_lowerSemicontinuous (k : ℕ) :
    LowerSemicontinuous
      (bellmanValue vdpSystem.f (vdpStageCost (1 / 20)) vdpSystem.𝕏 vdpSystem.𝕌 vdpSystem.𝕎 k) :=
  bellmanValue_lowerSemicontinuous (vdpDiscreteDynamics_continuous (1 / 20))
    (vdpStageCost_continuous (1 / 20)).lowerSemicontinuous isClosed_vdpStateSet
    isCompact_vdpInputSet (fun _ _ _ _ ↦ vdpStageCost_nonneg (by norm_num) _ _)
    nonempty_vdpDisturbanceSet k

/-- Monotonicity of the finite-horizon HJB value sequence for `vdpSystem`. -/
theorem vdpSystem_bellmanValue_mono (x : Fin 2 → ℝ) :
    Monotone
      (fun k ↦ bellmanValue vdpSystem.f (vdpStageCost (1 / 20))
        vdpSystem.𝕏 vdpSystem.𝕌 vdpSystem.𝕎 k x) :=
  bellmanValue_mono (fun _ _ _ _ ↦ vdpStageCost_nonneg (by norm_num) _ _)
    nonempty_vdpDisturbanceSet x

end Papers.arxiv_2512_11256
