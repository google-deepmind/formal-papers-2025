module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Krausch, Martin Doff-Sotta, Mark
   Cannon, Peter Neubauer, Mariano Nicolas Cruz Bournazou, "Deep learning adaptive Model
   Predictive Control of Fed-Batch Cultivations", arXiv:2502.01488,
   https://arxiv.org/abs/2502.01488v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01488.BioreactorModel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# DC-TMPC Framework with Simplex Uncertainty Tubes

Formalizes Section 3 of Niels Krausch, Martin Doff-Sotta, Mark Cannon,
Peter Neubauer, and Mariano Nicolas Cruz Bournazou, *"Deep learning adaptive Model Predictive
Control of Fed-Batch Cultivations"* (`arXiv:2502.01488v2`, `batch_bioreactor_tmpc.tex:345-459`).

## Main declarations

- `dcDiscreteStep`, `twoDofControl`, `dcPerturbationStep`, `dcPerturbationStep_eq_sub_euler`,
  `feedbackJacobian`:
  discrete-time DC system (`\label{eq:dc_dt_model}`, `batch_bioreactor_tmpc.tex:350-353`),
  two-degree-of-freedom control perturbation `v_k = K_k s_k + c_k`
  (`batch_bioreactor_tmpc.tex:367-370`), state perturbation evolution, and linearized feedback
  matrix `F_{i,k} = \delta (A_{i,k} + B_{i,k} K_k)` (`batch_bioreactor_tmpc.tex:390`).
- `IsFirstOrderLowerBound`, `jacobianRowCLM`, `isFirstOrderLowerBound_of_convexOn_hasFDerivAt`,
  `convexOn_comp_twoDof`:
  derives the first-order convexity supporting hyperplane lower bound
  `F_{i,k} s_k + B_{i,k} c_k \le
    \delta (f_i(x_k^\circ + s_k, u_k^\circ + v_k) - f_i(x_k^\circ, u_k^\circ))`
  directly from `ConvexOn` and `HasFDerivAt` (`ConvexOn.le_slope_of_hasDerivAt`).
- `IsSection3Standing`, `sDynamicsUpperRHS`, `sDynamicsLowerRHS`,
  `not_literal_eq_s_dynamics_direction`, `exists_dc_perturbation_standing_hypotheses`,
  `s_dynamics_repaired_upper_bound`, `s_dynamics_repaired_lower_bound`:
  formal disproof of the reversed inequality directions printed in display equations
  `\label{eq:s_dynamics}`(a)--(b) (`batch_bioreactor_tmpc.tex:374-383`), paired with a joint
  standing-hypothesis non-vacuity witness (including constraint sets `\mathbb{X}, \mathbb{U}`,
  exact `HasFDerivAt` Jacobians, and exact `IsLeast`/`IsGreatest` disturbance extrema) and the
  sharp repaired bounds yielding `\label{eq:S_dyn}`(a)--(b).
- `simplexTube`, `isClosed_simplexTube`, `isCompact_simplexTube`, `simplexTube_nonempty_iff`,
  `convex_simplexTube`: simplex cross-section
  `\mathbb{S}_k =
    \{ s \in \mathbb{R}^{n_x} : -s \le \alpha_k \wedge \underline{1}^\top s \le \beta_k \}`
  (`\label{eq:S_def}`, `batch_bioreactor_tmpc.tex:393-398`), closedness, compactness, nonemptiness
  characterization (`0 \le \beta_k + \underline{1}^\top \alpha_k`), and convexity.
- `simplexVertex`, `card_simplexVertex_index`, `eq_sum_simplexVertex_of_mem_simplexTube`,
  `simplexTube_eq_convexHull_vertices`, `forall_mem_simplexTube_le_iff_vertices`:
  explicit `n_x + 1` vertex representation
  `\mathbb{S}_k = \mathrm{conv}\{s_k^0, \ldots, s_k^{n_x}\}`
  (`\label{eq:simplex_vertices}`, `batch_bioreactor_tmpc.tex:420-427`) and vertex maximization
  equivalence for convex functions.
- `tubeAlphaRHS`, `tubeBetaRHS`, `tubeAlpha_forall_simplexTube_iff_vertices`,
  `tubeBeta_forall_simplexTube_iff_vertices`, `simplexTube_step_of_vertex_constraints`,
  `simplexTube_step_of_vertex_constraints_hasFDerivAt`,
  `simplexTube_step_of_vertex_constraints_icnn`:
  equivalence of `\label{eq:S_dyn}`(a)--(b) with the `n_x + 1` convex vertex inequalities
  (`batch_bioreactor_tmpc.tex:403-441`) and one-step robust simplex tube containment for
  differentiable DC maps and ReLU ICNNs.

## Source correspondence

- `\label{eq:dc_dt_model}` (`batch_bioreactor_tmpc.tex:350-353`) -> `dcDiscreteStep`
- `\label{eq:s_dynamics}`(a)--(b) (`batch_bioreactor_tmpc.tex:372-390`) ->
  `sDynamicsUpperRHS`, `sDynamicsLowerRHS`, `IsSection3Standing`,
  `not_literal_eq_s_dynamics_direction`, `s_dynamics_repaired_upper_bound`,
  `s_dynamics_repaired_lower_bound`, `isFirstOrderLowerBound_of_convexOn_hasFDerivAt`
- `\label{eq:S_def}` (`batch_bioreactor_tmpc.tex:393-398`) -> `simplexTube`,
  `isClosed_simplexTube`, `isCompact_simplexTube`, `simplexTube_nonempty_iff`, `convex_simplexTube`
- `\label{eq:S_dyn}`(a)--(b) (`batch_bioreactor_tmpc.tex:402-416`) -> `tubeAlphaRHS`,
  `tubeBetaRHS`, `tube_step_mem_simplexTube_of_eq_S_dyn`
- `\label{eq:simplex_vertices}` and vertex constraints (`batch_bioreactor_tmpc.tex:418-458`) ->
  `simplexVertex`, `card_simplexVertex_index`, `eq_sum_simplexVertex_of_mem_simplexTube`,
  `simplexTube_eq_convexHull_vertices`, `forall_mem_simplexTube_le_iff_vertices`,
  `tubeAlpha_forall_simplexTube_iff_vertices`, `tubeBeta_forall_simplexTube_iff_vertices`,
  `simplexTube_step_of_vertex_constraints`, `simplexTube_step_of_vertex_constraints_icnn`

## Formalization Notes

In `batch_bioreactor_tmpc.tex:371-383` (`arXiv:2502.01488v2`), the prose states that convexity
of `f_i` implies each component is "upper-bounded" by its Jacobian linearisation and prints `≥`
in `\label{eq:s_dynamics}`(a) (which carries `+\delta \max_{w \in \mathbb{W}} w_k`) and `≤` in
`\label{eq:s_dynamics}`(b) (which carries `+\delta \min_{w \in \mathbb{W}} w_k`). Because a
convex function is lower-bounded by its first-order Taylor linearisation, `\label{eq:s_dynamics}`(a)
is an upper bound (`≤`) on `s_{k+1}` and `\label{eq:s_dynamics}`(b) is a lower bound (`≥`) on
`s_{k+1}`. The paper itself immediately uses the repaired directions (`≤` for (7a) and `≥` for
(7b)) when deriving the simplex tube recursion `\label{eq:S_dyn}`(a)--(b) at lines 403--416.
We prove a counterexample (`not_literal_eq_s_dynamics_direction`) to the literal printed signs,
a non-vacuity witness (`exists_dc_perturbation_standing_hypotheses`), and the sharp repaired
bounds (`s_dynamics_repaired_upper_bound`, `s_dynamics_repaired_lower_bound`).
-/

public section

open Matrix Set BigOperators

namespace Papers.arxiv_2502_01488

/-! ### 1. Discrete-Time DC Model and Two-Degree-of-Freedom Perturbation Dynamics -/

/-- Discrete-time difference-of-convex (DC) state transition equation
`x_{k+1} = \delta (f_1(x_k, u_k) - f_2(x_k, u_k)) + w_k` (`\label{eq:dc_dt_model}`,
`batch_bioreactor_tmpc.tex:350-353`). -/
def dcDiscreteStep {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (x : Fin nx → ℝ) (u : ℝ) (w : Fin nx → ℝ) : Fin nx → ℝ :=
  δ • (f₁ x u - f₂ x u) + w

theorem dcDiscreteStep_def {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (x : Fin nx → ℝ) (u : ℝ) (w : Fin nx → ℝ) :
    dcDiscreteStep δ f₁ f₂ x u w = δ • (f₁ x u - f₂ x u) + w := by
  rfl

@[simp, grind =]
theorem dcDiscreteStep_apply {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (x : Fin nx → ℝ) (u : ℝ) (w : Fin nx → ℝ) (i : Fin nx) :
    dcDiscreteStep δ f₁ f₂ x u w i = δ * (f₁ x u i - f₂ x u i) + w i := by
  simp [dcDiscreteStep, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Two-degree-of-freedom control perturbation law `v_k = K_k s_k + c_k`
(`batch_bioreactor_tmpc.tex:369`), where `K_k : Fin nx → ℝ` is the feedback gain row vector and
`c_k : ℝ` is the feedforward control perturbation. -/
def twoDofControl {nx : ℕ} (K : Fin nx → ℝ) (c : ℝ) (s : Fin nx → ℝ) : ℝ :=
  K ⬝ᵥ s + c

theorem twoDofControl_def {nx : ℕ} (K : Fin nx → ℝ) (c : ℝ) (s : Fin nx → ℝ) :
    twoDofControl K c s = K ⬝ᵥ s + c := by
  rfl

@[simp, grind =]
theorem twoDofControl_apply {nx : ℕ} (K : Fin nx → ℝ) (c : ℝ) (s : Fin nx → ℝ) :
    twoDofControl K c s = K ⬝ᵥ s + c := by
  rfl

theorem twoDofControl_zero_state {nx : ℕ} (K : Fin nx → ℝ) (c : ℝ) :
    twoDofControl K c 0 = c := by
  simp

/-- Closed-loop linearized Jacobian matrix `F_{i,k} = \delta (A_{i,k} + B_{i,k} K_k)`
(`batch_bioreactor_tmpc.tex:390`), where
`A_{i,k} = \frac{\partial f_i}{\partial x}(x_k^\circ, u_k^\circ)` is `nx × nx` and
`B_{i,k} = \frac{\partial f_i}{\partial u}(x_k^\circ, u_k^\circ)` is `nx × 1`. -/
def feedbackJacobian {nx : ℕ} (δ : ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B K : Fin nx → ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.of fun r col ↦ δ * (A r col + B r * K col)

theorem feedbackJacobian_def {nx : ℕ} (δ : ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B K : Fin nx → ℝ) :
    feedbackJacobian δ A B K = Matrix.of fun r col ↦ δ * (A r col + B r * K col) := by
  rfl

@[simp, grind =]
theorem feedbackJacobian_apply {nx : ℕ} (δ : ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B K : Fin nx → ℝ) (r col : Fin nx) :
    feedbackJacobian δ A B K r col = δ * (A r col + B r * K col) := by
  rfl

/-- Matrix-vector product `(F_{i,k} s)_r = \delta ((A_{i,k} s)_r + B_{i,k,r} (K_k^\top s))`. -/
theorem feedbackJacobian_mulVec_apply {nx : ℕ} (δ : ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B K s : Fin nx → ℝ) (r : Fin nx) :
    (feedbackJacobian δ A B K *ᵥ s) r = δ * ((A *ᵥ s) r + B r * (K ⬝ᵥ s)) := by
  simp only [mulVec, dotProduct, feedbackJacobian_apply]
  have hsum :
      ∑ col : Fin nx, δ * (A r col + B r * K col) * s col =
        ∑ col : Fin nx, (δ * (A r col * s col) + (δ * B r) * (K col * s col)) := by
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Forward-Euler state perturbation step relative to a nominal trajectory `(x_k^\circ, u_k^\circ)`:
`s_{k+1} = s_k + \delta (f_1(x_k^\circ + s_k, u_k^\circ + v_k) - f_1(x_k^\circ, u_k^\circ))
  - \delta (f_2(x_k^\circ + s_k, u_k^\circ + v_k) - f_2(x_k^\circ, u_k^\circ)) + \delta w_k`
underlying equations `\label{eq:s_dynamics}` and `\label{eq:S_dyn}`
(`batch_bioreactor_tmpc.tex:367-416`). -/
def dcPerturbationStep {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (s : Fin nx → ℝ) (v : ℝ) (w : Fin nx → ℝ) : Fin nx → ℝ :=
  s + δ • (f₁ (xNom + s) (uNom + v) - f₁ xNom uNom) -
    δ • (f₂ (xNom + s) (uNom + v) - f₂ xNom uNom) + δ • w

theorem dcPerturbationStep_def {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (s : Fin nx → ℝ) (v : ℝ) (w : Fin nx → ℝ) :
    dcPerturbationStep δ f₁ f₂ xNom uNom s v w =
      s + δ • (f₁ (xNom + s) (uNom + v) - f₁ xNom uNom) -
        δ • (f₂ (xNom + s) (uNom + v) - f₂ xNom uNom) + δ • w := by
  rfl

@[simp, grind =]
theorem dcPerturbationStep_apply {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (s : Fin nx → ℝ) (v : ℝ) (w : Fin nx → ℝ) (i : Fin nx) :
    dcPerturbationStep δ f₁ f₂ xNom uNom s v w i =
      s i + δ * (f₁ (xNom + s) (uNom + v) i - f₁ xNom uNom i) -
        δ * (f₂ (xNom + s) (uNom + v) i - f₂ xNom uNom i) + δ * w i := by
  simp [dcPerturbationStep, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Exact Euler perturbation identity: subtracting the nominal forward-Euler update
`x_k^\circ + \delta (f_1(x_k^\circ, u_k^\circ) - f_2(x_k^\circ, u_k^\circ))` from the perturbed
forward-Euler state `(x_k^\circ + s) + \delta (f_1 - f_2 + w)` equals `dcPerturbationStep`
(`batch_bioreactor_tmpc.tex:350-383`). -/
theorem dcPerturbationStep_eq_sub_euler {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (s : Fin nx → ℝ) (v : ℝ) (w : Fin nx → ℝ) :
    (xNom + s + δ • (f₁ (xNom + s) (uNom + v) - f₂ (xNom + s) (uNom + v)) + δ • w) -
      (xNom + δ • (f₁ xNom uNom - f₂ xNom uNom)) =
      dcPerturbationStep δ f₁ f₂ xNom uNom s v w := by
  ext i
  simp only [dcPerturbationStep_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Lifting componentwise convexity on `Fin (nx + 1) → ℝ` along the two-degree-of-freedom affine
perturbation map `s \mapsto (x^\circ + s, u^\circ + K \cdot s + c)`. -/
theorem convexOn_comp_twoDof {nx : ℕ}
    {f : (Fin nx → ℝ) → ℝ → Fin nx → ℝ}
    (hf : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ f (fun r ↦ y r.castSucc) (y (Fin.last nx)) i))
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ) (c : ℝ) (i : Fin nx) :
    ConvexOn ℝ univ (fun s : Fin nx → ℝ ↦ f (xNom + s) (uNom + twoDofControl K c s) i) := by
  have hconv := convexOn_comp_twoDof_affine (hf i) xNom uNom K c
  have heq :
      (fun s : Fin nx → ℝ ↦
        f (fun r ↦ joinStateControl (xNom + s) (uNom + (K ⬝ᵥ s + c)) r.castSucc)
          (joinStateControl (xNom + s) (uNom + (K ⬝ᵥ s + c)) (Fin.last nx)) i) =
      (fun s : Fin nx → ℝ ↦ f (xNom + s) (uNom + twoDofControl K c s) i) := by
    ext s
    have hx :
        (fun r : Fin nx ↦ joinStateControl (xNom + s) (uNom + (K ⬝ᵥ s + c)) r.castSucc) =
          xNom + s := by
      ext r
      exact joinStateControl_castSucc _ _ r
    rw [hx, joinStateControl_last, twoDofControl_apply]
  rw [← heq]
  exact hconv

/-- First-order convexity lower-bound condition for a componentwise convex map `f` linearized
around `(x_k^\circ, u_k^\circ)` under control law `v_k = K_k s_k + c_k`:
`F_{i,k} s_k + B_{i,k} c_k \le
  \delta (f_i(x_k^\circ + s_k, u_k^\circ + K_k s_k + c_k) - f_i(x_k^\circ, u_k^\circ))`
(`batch_bioreactor_tmpc.tex:371-390`). -/
def IsFirstOrderLowerBound {nx : ℕ} (δ : ℝ)
    (f : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F : Matrix (Fin nx) (Fin nx) ℝ) (B : Fin nx → ℝ) : Prop :=
  ∀ (s : Fin nx → ℝ) (c : ℝ) (i : Fin nx),
    (F *ᵥ s) i + B i * c ≤
      δ * (f (xNom + s) (uNom + twoDofControl K c s) i - f xNom uNom i)

theorem isFirstOrderLowerBound_def {nx : ℕ} (δ : ℝ)
    (f : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F : Matrix (Fin nx) (Fin nx) ℝ) (B : Fin nx → ℝ) :
    IsFirstOrderLowerBound δ f xNom uNom K F B =
      (∀ (s : Fin nx → ℝ) (c : ℝ) (i : Fin nx),
        (F *ᵥ s) i + B i * c ≤
          δ * (f (xNom + s) (uNom + twoDofControl K c s) i - f xNom uNom i)) := by
  rfl

@[simp, grind =]
theorem isFirstOrderLowerBound_iff {nx : ℕ} (δ : ℝ)
    (f : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F : Matrix (Fin nx) (Fin nx) ℝ) (B : Fin nx → ℝ) :
    IsFirstOrderLowerBound δ f xNom uNom K F B ↔
      ∀ (s : Fin nx → ℝ) (c : ℝ) (i : Fin nx),
        (F *ᵥ s) i + B i * c ≤
          δ * (f (xNom + s) (uNom + twoDofControl K c s) i - f xNom uNom i) := by
  rfl

/-- If `f` satisfies the standard first-order supporting hyperplane inequality of a differentiable
convex function around `(x_k^\circ, u_k^\circ)` with state Jacobian `A` and input Jacobian `B_u`,
and `\delta \ge 0`, then `F = \mathrm{feedbackJacobian}\;\delta\;A\;B_u\;K` and
`B = \delta \cdot B_u` (which equals `B_u` for `\delta = 1` as in
`batch_bioreactor_tmpc.tex:353, 390`) satisfy `IsFirstOrderLowerBound`. -/
theorem isFirstOrderLowerBound_of_supporting_increment {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f : (Fin nx → ℝ) → ℝ → Fin nx → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {Bu : Fin nx → ℝ}
    (hsupp : ∀ (s : Fin nx → ℝ) (v : ℝ) (i : Fin nx),
      (A *ᵥ s) i + Bu i * v ≤ f (xNom + s) (uNom + v) i - f xNom uNom i) :
    IsFirstOrderLowerBound δ f xNom uNom K (feedbackJacobian δ A Bu K) (δ • Bu) := by
  intro s c i
  have hstep := mul_le_mul_of_nonneg_left (hsupp s (twoDofControl K c s) i) hδ
  rw [twoDofControl_apply] at hstep
  rw [feedbackJacobian_mulVec_apply, Pi.smul_apply, smul_eq_mul, twoDofControl_apply]
  linarith

/-- Continuous linear functional on `Fin (nx + 1) → ℝ` representing row `i` of the joint Jacobian
`[A \;\; B_u]` around `(x^\circ, u^\circ)` (`batch_bioreactor_tmpc.tex:390`). -/
noncomputable def jacobianRowCLM {nx : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (Bu : Fin nx → ℝ) (i : Fin nx) :
    (Fin (nx + 1) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ (∑ r : Fin nx, A i r * y r.castSucc) + Bu i * y (Fin.last nx)
      map_add' := fun y₁ y₂ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ r : Fin nx, A i r * (c * y r.castSucc) =
            c * ∑ r : Fin nx, A i r * y r.castSucc := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
        rw [hsum]
        ring }

theorem jacobianRowCLM_apply {nx : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (Bu : Fin nx → ℝ) (i : Fin nx) (y : Fin (nx + 1) → ℝ) :
    jacobianRowCLM A Bu i y = (∑ r : Fin nx, A i r * y r.castSucc) + Bu i * y (Fin.last nx) := by
  rfl

theorem jacobianRowCLM_joinStateControl {nx : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (Bu s : Fin nx → ℝ) (v : ℝ) (i : Fin nx) :
    jacobianRowCLM A Bu i (joinStateControl s v) = (A *ᵥ s) i + Bu i * v := by
  rw [jacobianRowCLM_apply]
  simp only [joinStateControl_castSucc, joinStateControl_last, Matrix.mulVec, dotProduct]

/-- **First-Order Convexity Supporting Bound from `ConvexOn` and `HasFDerivAt`**
(`batch_bioreactor_tmpc.tex:371-390`):
Any componentwise convex map `f` differentiable at `(x^\circ, u^\circ)` with state Jacobian `A`
and input Jacobian `B_u` satisfies `IsFirstOrderLowerBound` for `\delta \ge 0`, proved via the
directional convex-slope inequality `ConvexOn.le_slope_of_hasDerivAt`. -/
theorem isFirstOrderLowerBound_of_convexOn_hasFDerivAt {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f : (Fin nx → ℝ) → ℝ → Fin nx → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {Bu : Fin nx → ℝ}
    (hf_conv : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ f (fun r ↦ y r.castSucc) (y (Fin.last nx)) i))
    (hf_deriv : ∀ i : Fin nx,
      HasFDerivAt (fun y : Fin (nx + 1) → ℝ ↦ f (fun r ↦ y r.castSucc) (y (Fin.last nx)) i)
        (jacobianRowCLM A Bu i) (joinStateControl xNom uNom)) :
    IsFirstOrderLowerBound δ f xNom uNom K (feedbackJacobian δ A Bu K) (δ • Bu) := by
  refine isFirstOrderLowerBound_of_supporting_increment hδ fun s v i ↦ ?_
  let y₀ := joinStateControl xNom uNom
  let dy := joinStateControl s v
  let g : (Fin (nx + 1) → ℝ) → ℝ :=
    fun y ↦ f (fun r ↦ y r.castSucc) (y (Fin.last nx)) i
  let φ : ℝ → ℝ := fun t ↦ g (y₀ + t • dy)
  have hφ_conv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hcomb : y₀ + (a * t₁ + b * t₂) • dy = a • (y₀ + t₁ • dy) + b • (y₀ + t₂ • dy) := by
      have hy₀ : y₀ = a • y₀ + b • y₀ := by
        rw [← add_smul, hab, one_smul]
      calc y₀ + (a * t₁ + b * t₂) • dy
          = (a • y₀ + b • y₀) + (a • (t₁ • dy) + b • (t₂ • dy)) := by
              rw [← hy₀, add_smul, mul_smul, mul_smul]
        _ = a • (y₀ + t₁ • dy) + b • (y₀ + t₂ • dy) := by
              rw [smul_add, smul_add]
              abel
    dsimp only [φ]
    simp only [smul_eq_mul]
    rw [hcomb]
    exact (hf_conv i).2 (mem_univ _) (mem_univ _) ha hb hab
  have hγ : HasDerivAt (fun t : ℝ ↦ y₀ + t • dy) dy 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const dy).const_add y₀
    rwa [one_smul] at h1
  have hφ_deriv : HasDerivAt φ ((jacobianRowCLM A Bu i) dy) 0 := by
    have hfy : (fun t : ℝ ↦ y₀ + t • dy) 0 = y₀ := by simp
    have hderiv0 : HasFDerivAt g (jacobianRowCLM A Bu i) ((fun t : ℝ ↦ y₀ + t • dy) 0) := by
      rw [hfy]
      exact hf_deriv i
    exact hderiv0.comp_hasDerivAt 0 hγ
  have hslope := hφ_conv.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one
    hφ_deriv
  have hslope_eq : slope φ 0 1 = φ 1 - φ 0 := by
    simp [slope_def_field]
  have hφ0 : φ 0 = f xNom uNom i := by
    have hx : (fun r : Fin nx ↦ y₀ r.castSucc) = xNom := by
      ext r
      exact joinStateControl_castSucc xNom uNom r
    simp only [φ, g, zero_smul, add_zero, y₀, joinStateControl_last]
    rw [hx]
  have hφ1 : φ 1 = f (xNom + s) (uNom + v) i := by
    have hsum : y₀ + (1 : ℝ) • dy = joinStateControl (xNom + s) (uNom + v) := by
      rw [one_smul]
      ext k
      refine Fin.lastCases ?_ (fun r ↦ ?_) k
      · simp [y₀, dy]
      · simp [y₀, dy]
    have hx :
        (fun r : Fin nx ↦ joinStateControl (xNom + s) (uNom + v) r.castSucc) = xNom + s := by
      ext r
      exact joinStateControl_castSucc (xNom + s) (uNom + v) r
    dsimp only [φ, g]
    rw [hsum, joinStateControl_last, hx]
  have hj := jacobianRowCLM_joinStateControl A Bu s v i
  dsimp only [dy] at hslope
  rw [hslope_eq, hφ1, hφ0, hj] at hslope
  exact hslope

/-! ### 2. Case 1 Errata Disproof and Sharp Repair for Display Equation (7a)--(7b) -/

/-- Right-hand side expression of `\label{eq:s_dynamics}`(a) (`batch_bioreactor_tmpc.tex:374-377`):
`s_k + \delta (f_1(x_k^\circ + s_k, u_k^\circ + v_k) - f_1(x_k^\circ, u_k^\circ))
  - F_{2,k} s_k - B_{2,k} c_k + \delta w_{\max}^{\mathrm{vec}}`. -/
def sDynamicsUpperRHS {nx : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ wMaxVec : Fin nx → ℝ)
    (s : Fin nx → ℝ) (c : ℝ) : Fin nx → ℝ :=
  s + δ • (f₁ (xNom + s) (uNom + twoDofControl K c s) - f₁ xNom uNom) -
    F₂ *ᵥ s - c • B₂ + δ • wMaxVec

theorem sDynamicsUpperRHS_def {nx : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ wMaxVec : Fin nx → ℝ)
    (s : Fin nx → ℝ) (c : ℝ) :
    sDynamicsUpperRHS δ f₁ xNom uNom K F₂ B₂ wMaxVec s c =
      s + δ • (f₁ (xNom + s) (uNom + twoDofControl K c s) - f₁ xNom uNom) -
        F₂ *ᵥ s - c • B₂ + δ • wMaxVec := by
  rfl

@[simp, grind =]
theorem sDynamicsUpperRHS_apply {nx : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ wMaxVec : Fin nx → ℝ)
    (s : Fin nx → ℝ) (c : ℝ) (i : Fin nx) :
    sDynamicsUpperRHS δ f₁ xNom uNom K F₂ B₂ wMaxVec s c i =
      s i + δ * (f₁ (xNom + s) (uNom + twoDofControl K c s) i - f₁ xNom uNom i) -
        (F₂ *ᵥ s) i - B₂ i * c + δ * wMaxVec i := by
  simp only [sDynamicsUpperRHS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Right-hand side expression of `\label{eq:s_dynamics}`(b) (`batch_bioreactor_tmpc.tex:379-382`):
`s_k + F_{1,k} s_k + B_{1,k} c_k
  - \delta (f_2(x_k^\circ + s_k, u_k^\circ + v_k) - f_2(x_k^\circ, u_k^\circ))
  + \delta w_{\min}`. -/
def sDynamicsLowerRHS {nx : ℕ} (δ : ℝ)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (s : Fin nx → ℝ) (c : ℝ) : Fin nx → ℝ :=
  s + F₁ *ᵥ s + c • B₁ -
    δ • (f₂ (xNom + s) (uNom + twoDofControl K c s) - f₂ xNom uNom) + δ • wMinVec

theorem sDynamicsLowerRHS_def {nx : ℕ} (δ : ℝ)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (s : Fin nx → ℝ) (c : ℝ) :
    sDynamicsLowerRHS δ f₂ xNom uNom K F₁ B₁ wMinVec s c =
      s + F₁ *ᵥ s + c • B₁ -
        δ • (f₂ (xNom + s) (uNom + twoDofControl K c s) - f₂ xNom uNom) + δ • wMinVec := by
  rfl

@[simp, grind =]
theorem sDynamicsLowerRHS_apply {nx : ℕ} (δ : ℝ)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (s : Fin nx → ℝ) (c : ℝ) (i : Fin nx) :
    sDynamicsLowerRHS δ f₂ xNom uNom K F₁ B₁ wMinVec s c i =
      s i + (F₁ *ᵥ s) i + B₁ i * c -
        δ * (f₂ (xNom + s) (uNom + twoDofControl K c s) i - f₂ xNom uNom i) + δ * wMinVec i := by
  simp only [sDynamicsLowerRHS, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Standing hypotheses for the Section 3 discrete-time DC perturbation linearization on the
four-state bioreactor carrier `Fin 4 → ℝ`: positive step `\delta > 0`, admissible nominal point
`(x_k^\circ, u_k^\circ) \in \mathbb{X} \times \mathbb{U}`, componentwise convex maps `f_1, f_2`,
exact Fréchet Jacobian derivatives `(A_{i,k}, B_{i,k})` yielding
`F_{i,k} = \delta (A_{i,k} + B_{i,k} K_k)` and `B_{i,k}^{\mathrm{step}} = \delta B_{i,k}`, and a
nonempty compact convex disturbance set `\mathbb{W}` with exact coordinatewise extrema
`w_{\min}` (`IsLeast`) and `w_{\max}` (`IsGreatest`). -/
def IsSection3Standing
    (δ : ℝ) (f₁ f₂ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
    (xNom : Fin 4 → ℝ) (uNom : ℝ) (K : Fin 4 → ℝ)
    (F₁ F₂ : Matrix (Fin 4) (Fin 4) ℝ) (B₁ B₂ : Fin 4 → ℝ)
    (W : Set (Fin 4 → ℝ)) (wMinVec wMaxVec : Fin 4 → ℝ) : Prop :=
  0 < δ ∧
    xNom ∈ stateConstraintSet ∧
    uNom ∈ controlConstraintSet ∧
    (∀ i : Fin 4,
      ConvexOn ℝ univ (fun y : Fin 5 → ℝ ↦ f₁ (fun j ↦ y j.castSucc) (y (Fin.last 4)) i)) ∧
    (∀ i : Fin 4,
      ConvexOn ℝ univ (fun y : Fin 5 → ℝ ↦ f₂ (fun j ↦ y j.castSucc) (y (Fin.last 4)) i)) ∧
    (∃ (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℝ) (Bu₁ Bu₂ : Fin 4 → ℝ),
      (∀ i : Fin 4,
        HasFDerivAt (fun y : Fin 5 → ℝ ↦ f₁ (fun j ↦ y j.castSucc) (y (Fin.last 4)) i)
          (jacobianRowCLM A₁ Bu₁ i) (joinStateControl xNom uNom)) ∧
      (∀ i : Fin 4,
        HasFDerivAt (fun y : Fin 5 → ℝ ↦ f₂ (fun j ↦ y j.castSucc) (y (Fin.last 4)) i)
          (jacobianRowCLM A₂ Bu₂ i) (joinStateControl xNom uNom)) ∧
      F₁ = feedbackJacobian δ A₁ Bu₁ K ∧ B₁ = δ • Bu₁ ∧
      F₂ = feedbackJacobian δ A₂ Bu₂ K ∧ B₂ = δ • Bu₂) ∧
    W.Nonempty ∧ IsCompact W ∧ Convex ℝ W ∧
    (∀ i : Fin 4,
      IsLeast ((fun w : Fin 4 → ℝ ↦ w i) '' W) (wMinVec i) ∧
        IsGreatest ((fun w : Fin 4 → ℝ ↦ w i) '' W) (wMaxVec i))

/-- First-order convexity lower bound for `f_1` derived directly from `IsSection3Standing`. -/
theorem IsSection3Standing.isFirstOrderLowerBound₁
    {δ : ℝ} {f₁ f₂ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ}
    {xNom : Fin 4 → ℝ} {uNom : ℝ} {K : Fin 4 → ℝ}
    {F₁ F₂ : Matrix (Fin 4) (Fin 4) ℝ} {B₁ B₂ : Fin 4 → ℝ}
    {W : Set (Fin 4 → ℝ)} {wMinVec wMaxVec : Fin 4 → ℝ}
    (h : IsSection3Standing δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ W wMinVec wMaxVec) :
    IsFirstOrderLowerBound δ f₁ xNom uNom K F₁ B₁ := by
  rcases h with ⟨hδ, _, _, hf₁, _, ⟨A₁, _, Bu₁, _, hd₁, _, hF₁, hB₁, _⟩, _⟩
  rw [hF₁, hB₁]
  exact isFirstOrderLowerBound_of_convexOn_hasFDerivAt (le_of_lt hδ) hf₁ hd₁

/-- First-order convexity lower bound for `f_2` derived directly from `IsSection3Standing`. -/
theorem IsSection3Standing.isFirstOrderLowerBound₂
    {δ : ℝ} {f₁ f₂ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ}
    {xNom : Fin 4 → ℝ} {uNom : ℝ} {K : Fin 4 → ℝ}
    {F₁ F₂ : Matrix (Fin 4) (Fin 4) ℝ} {B₁ B₂ : Fin 4 → ℝ}
    {W : Set (Fin 4 → ℝ)} {wMinVec wMaxVec : Fin 4 → ℝ}
    (h : IsSection3Standing δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ W wMinVec wMaxVec) :
    IsFirstOrderLowerBound δ f₂ xNom uNom K F₂ B₂ := by
  rcases h with ⟨hδ, _, _, _, hf₂, ⟨_, A₂, _, Bu₂, _, hd₂, _, _, hF₂, hB₂⟩, _⟩
  rw [hF₂, hB₂]
  exact isFirstOrderLowerBound_of_convexOn_hasFDerivAt (le_of_lt hδ) hf₂ hd₂

private lemma convexOn_coord_sq (i : Fin 4) :
    ConvexOn ℝ univ (fun y : Fin 5 → ℝ ↦ (y i.castSucc) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff : 0 ≤ a * b * (x i.castSucc - y i.castSucc) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  nlinarith

private lemma hasFDerivAt_coord_sq (xNom : Fin 4 → ℝ) (uNom : ℝ) (i : Fin 4) :
    HasFDerivAt (fun y : Fin 5 → ℝ ↦ (y i.castSucc) ^ 2)
      (jacobianRowCLM (Matrix.diagonal (fun r ↦ 2 * xNom r)) 0 i)
      (joinStateControl xNom uNom) := by
  let y₀ := joinStateControl xNom uNom
  have hproj : HasFDerivAt (fun y : Fin 5 → ℝ ↦ y i.castSucc)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i.castSucc) y₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i.castSucc).hasFDerivAt
  have hpow := hproj.pow 2
  have hderiv_eq :
      ((2 • y₀ i.castSucc ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i.castSucc) =
        jacobianRowCLM (Matrix.diagonal (fun r ↦ 2 * xNom r)) 0 i := by
    ext y
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      jacobianRowCLM_apply, Pi.zero_apply, zero_mul, add_zero, Matrix.diagonal_apply, ite_mul,
      zero_mul]
    rw [Finset.sum_eq_single i]
    · simp [y₀, joinStateControl_castSucc]
    · intro r _ hri
      simp [Ne.symm hri]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rwa [hderiv_eq] at hpow

/-- **Joint Non-Vacuity Witness for Section 3 Standing Assumptions**:
The full standing assumptions of Section 3 (`IsSection3Standing`) are jointly inhabited on the
four-state carrier `Fin 4 → ℝ` at the nonzero nominal state-control pair
`(initialBioreactorState, 0.1) ∈ \mathbb{X} \times \mathbb{U}` with `\delta = 1`, nontrivial
quadratic convex maps `f_1(x, u)_i = f_2(x, u)_i = x_i^2`, nonzero Jacobian
`F_1 = F_2 = \mathrm{diag}(2 x_0^\circ)`, and the disturbance box `[-10^{-2}, 10^{-2}]^4`. -/
theorem exists_dc_perturbation_standing_hypotheses :
    ∃ (δ : ℝ) (f₁ f₂ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
      (xNom : Fin 4 → ℝ) (uNom : ℝ) (K : Fin 4 → ℝ)
      (F₁ F₂ : Matrix (Fin 4) (Fin 4) ℝ) (B₁ B₂ : Fin 4 → ℝ)
      (W : Set (Fin 4 → ℝ)) (wMinVec wMaxVec : Fin 4 → ℝ),
      IsSection3Standing δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ W wMinVec wMaxVec := by
  let f : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ := fun x _ i ↦ (x i) ^ 2
  let xNom := initialBioreactorState
  let uNom : ℝ := 0.1
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (fun r ↦ 2 * xNom r)
  let F := feedbackJacobian 1 A 0 0
  let wMax : Fin 4 → ℝ := fun _ ↦ (1 / 100 : ℝ)
  let wMin : Fin 4 → ℝ := fun _ ↦ (-1 / 100 : ℝ)
  let W : Set (Fin 4 → ℝ) := Icc wMin wMax
  refine ⟨1, f, f, xNom, uNom, 0, F, F, 0, 0, W, wMin, wMax, ?_⟩
  have hxNom : xNom ∈ stateConstraintSet := initialBioreactorState_mem_stateConstraintSet
  have huNom : uNom ∈ controlConstraintSet := by
    rw [mem_controlConstraintSet_iff]
    norm_num [uNom]
  have hwMin_mem : wMin ∈ W := by
    constructor <;> intro i <;> norm_num [wMin, wMax]
  have hwMax_mem : wMax ∈ W := by
    constructor <;> intro i <;> norm_num [wMin, wMax]
  refine ⟨by norm_num, hxNom, huNom, convexOn_coord_sq, convexOn_coord_sq,
    ⟨A, A, 0, 0, fun i ↦ hasFDerivAt_coord_sq xNom uNom i,
      fun i ↦ hasFDerivAt_coord_sq xNom uNom i, rfl, (smul_zero _).symm, rfl,
      (smul_zero _).symm⟩,
    ⟨0, by constructor <;> intro i <;> norm_num [wMin, wMax]⟩,
    isCompact_Icc, convex_Icc wMin wMax, fun i ↦ ⟨?_, ?_⟩⟩
  · refine ⟨⟨wMin, hwMin_mem, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hw.1 i
  · refine ⟨⟨wMax, hwMax_mem, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hw.2 i

/-- **Disproof of Literal Display Inequality Directions in `\label{eq:s_dynamics}`(a)--(b)**
(`batch_bioreactor_tmpc.tex:374-383`, `arXiv:2502.01488v2`):
Under all standing Section 3 assumptions on `Fin 4 → ℝ` (including admissible nominal and
perturbed states/inputs in `\mathbb{X} \times \mathbb{U}`, exact `HasFDerivAt` Jacobians, and
exact `IsLeast`/`IsGreatest` disturbance extrema), the literal printed directions
`s_{k+1} \ge \mathrm{RHS}_{\mathrm{7a}}` and `s_{k+1} \le \mathrm{RHS}_{\mathrm{7b}}` fail
simultaneously. -/
theorem not_literal_eq_s_dynamics_direction :
    ∃ (δ : ℝ) (f₁ f₂ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
      (xNom : Fin 4 → ℝ) (uNom : ℝ) (K : Fin 4 → ℝ)
      (F₁ F₂ : Matrix (Fin 4) (Fin 4) ℝ) (B₁ B₂ : Fin 4 → ℝ)
      (W : Set (Fin 4 → ℝ)) (wMinVec wMaxVec : Fin 4 → ℝ)
      (s : Fin 4 → ℝ) (c : ℝ) (w : Fin 4 → ℝ),
      IsSection3Standing δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ W wMinVec wMaxVec ∧
        xNom + s ∈ stateConstraintSet ∧
        uNom + twoDofControl K c s ∈ controlConstraintSet ∧
        w ∈ W ∧
        ¬ (sDynamicsUpperRHS δ f₁ xNom uNom K F₂ B₂ wMaxVec s c 0 ≤
            dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w 0) ∧
        ¬ (dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w 0 ≤
            sDynamicsLowerRHS δ f₂ xNom uNom K F₁ B₁ wMinVec s c 0) := by
  let f : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ := fun x _ i ↦ (x i) ^ 2
  let xNom := initialBioreactorState
  let uNom : ℝ := 0.1
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (fun r ↦ 2 * xNom r)
  let F := feedbackJacobian 1 A 0 0
  let wMax : Fin 4 → ℝ := fun _ ↦ (1 / 100 : ℝ)
  let wMin : Fin 4 → ℝ := fun _ ↦ (-1 / 100 : ℝ)
  let W : Set (Fin 4 → ℝ) := Icc wMin wMax
  let s : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hxNom : xNom ∈ stateConstraintSet := initialBioreactorState_mem_stateConstraintSet
  have huNom : uNom ∈ controlConstraintSet := by
    rw [mem_controlConstraintSet_iff]
    norm_num [uNom]
  have hwMin_mem : wMin ∈ W := by
    constructor <;> intro i <;> norm_num [wMin, wMax]
  have hwMax_mem : wMax ∈ W := by
    constructor <;> intro i <;> norm_num [wMin, wMax]
  have hFs : (F *ᵥ s) 0 = 2 := by
    rw [feedbackJacobian_mulVec_apply]
    simp only [Matrix.mulVec, dotProduct, A, Matrix.diagonal_apply, ite_mul, zero_mul,
      Pi.zero_apply, add_zero, mul_zero, one_mul, Fin.sum_univ_four, s, xNom,
      initialBioreactorState_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  refine ⟨1, f, f, xNom, uNom, 0, F, F, 0, 0, W, wMin, wMax, s, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, hxNom, huNom, convexOn_coord_sq, convexOn_coord_sq,
      ⟨A, A, 0, 0, fun i ↦ hasFDerivAt_coord_sq xNom uNom i,
        fun i ↦ hasFDerivAt_coord_sq xNom uNom i, rfl, (smul_zero _).symm, rfl,
        (smul_zero _).symm⟩,
      ⟨0, by constructor <;> intro i <;> norm_num [wMin, wMax]⟩,
      isCompact_Icc, convex_Icc wMin wMax, fun i ↦ ⟨?_, ?_⟩⟩
    · refine ⟨⟨wMin, hwMin_mem, rfl⟩, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hw.1 i
    · refine ⟨⟨wMax, hwMax_mem, rfl⟩, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hw.2 i
  · rw [mem_stateConstraintSet_iff]
    constructor
    · intro i
      fin_cases i <;> simp [xNom, s]
      norm_num
    · intro i
      fin_cases i <;> simp [xNom, s] <;> norm_num
  · rw [mem_controlConstraintSet_iff]
    norm_num [uNom]
  · constructor <;> intro i <;> norm_num [wMin, wMax]
  · simp only [sDynamicsUpperRHS_apply, dcPerturbationStep_apply, hFs, Pi.zero_apply, Pi.add_apply,
      mul_zero, one_mul, f, xNom, s, wMax, initialBioreactorState_zero, Matrix.cons_val_zero]
    norm_num
  · simp only [sDynamicsLowerRHS_apply, dcPerturbationStep_apply, hFs, Pi.zero_apply, Pi.add_apply,
      mul_zero, one_mul, f, xNom, s, wMin, initialBioreactorState_zero, Matrix.cons_val_zero]
    norm_num

/-- **Sharp Repaired Upper Bound for `\label{eq:s_dynamics}`(a)**
(`batch_bioreactor_tmpc.tex:374-377`):
By the first-order convexity lower bound on `f_2` and `w_k \le w_{\max}^{\mathrm{vec}}` for
`w_k \in \mathbb{W}`, the state perturbation `s_{k+1}` is componentwise **upper-bounded** (`≤`) by
`sDynamicsUpperRHS`:
`s_{k+1} \le s_k + \delta (f_1(x_k^\circ + s_k, u_k^\circ + v_k) - f_1(x_k^\circ, u_k^\circ))
  - F_{2,k} s_k - B_{2,k} c_k + \delta w_{\max}^{\mathrm{vec}}`. -/
theorem s_dynamics_repaired_upper_bound {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ wMaxVec : Fin nx → ℝ)
    (hf₂ : IsFirstOrderLowerBound δ f₂ xNom uNom K F₂ B₂)
    (s : Fin nx → ℝ) (c : ℝ) {w : Fin nx → ℝ} (hw : ∀ i, w i ≤ wMaxVec i) (i : Fin nx) :
    dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w i ≤
      sDynamicsUpperRHS δ f₁ xNom uNom K F₂ B₂ wMaxVec s c i := by
  have h2 := hf₂ s c i
  have hw_step := mul_le_mul_of_nonneg_left (hw i) hδ
  simp only [dcPerturbationStep_apply, sDynamicsUpperRHS_apply]
  linarith

/-- **Sharp Repaired Lower Bound for `\label{eq:s_dynamics}`(b)**
(`batch_bioreactor_tmpc.tex:379-383`):
By the first-order convexity lower bound on `f_1` and `w_{\min} \le w_k` for `w_k \in \mathbb{W}`,
the state perturbation `s_{k+1}` is componentwise **lower-bounded** (`≥`) by `sDynamicsLowerRHS`:
`s_{k+1} \ge s_k + F_{1,k} s_k + B_{1,k} c_k
  - \delta (f_2(x_k^\circ + s_k, u_k^\circ + v_k) - f_2(x_k^\circ, u_k^\circ))
  + \delta w_{\min}`. -/
theorem s_dynamics_repaired_lower_bound {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (hf₁ : IsFirstOrderLowerBound δ f₁ xNom uNom K F₁ B₁)
    (s : Fin nx → ℝ) (c : ℝ) {w : Fin nx → ℝ} (hw : ∀ i, wMinVec i ≤ w i) (i : Fin nx) :
    sDynamicsLowerRHS δ f₂ xNom uNom K F₁ B₁ wMinVec s c i ≤
      dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w i := by
  have h1 := hf₁ s c i
  have hw_step := mul_le_mul_of_nonneg_left (hw i) hδ
  simp only [dcPerturbationStep_apply, sDynamicsLowerRHS_apply]
  linarith

/-! ### 3. Simplex Tube Parameterization `\mathbb{S}_k` and Vertex Representation -/

/-- Simplex tube cross-section
`\mathbb{S}_k =
  \{ s \in \mathbb{R}^{n_x} : -s \le \alpha_k \wedge \underline{1}^\top s \le \beta_k \}`
(`\label{eq:S_def}`, `batch_bioreactor_tmpc.tex:393-398`). -/
def simplexTube {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) : Set (Fin nx → ℝ) :=
  {s | (∀ i : Fin nx, -s i ≤ α i) ∧ ∑ i : Fin nx, s i ≤ β}

theorem simplexTube_def {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) :
    simplexTube α β = {s | (∀ i : Fin nx, -s i ≤ α i) ∧ ∑ i : Fin nx, s i ≤ β} := by
  rfl

@[simp, grind =]
theorem mem_simplexTube_iff {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) (s : Fin nx → ℝ) :
    s ∈ simplexTube α β ↔ (∀ i : Fin nx, -s i ≤ α i) ∧ ∑ i : Fin nx, s i ≤ β := by
  rfl

/-- Equivalent coordinatewise lower-bound characterization of membership in `simplexTube α β`:
`s \in \mathbb{S}(\alpha, \beta) \iff
  (\forall i, -\alpha_i \le s_i) \wedge \sum_i s_i \le \beta`. -/
theorem mem_simplexTube_iff_neg_le {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) (s : Fin nx → ℝ) :
    s ∈ simplexTube α β ↔ (∀ i : Fin nx, -α i ≤ s i) ∧ ∑ i : Fin nx, s i ≤ β := by
  rw [mem_simplexTube_iff]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h i ↦ by linarith [h i], fun h i ↦ by linarith [h i]⟩

/-- The simplex tube cross-section `\mathbb{S}(\alpha, \beta)` is a convex set in
`\mathbb{R}^{n_x}`. -/
theorem convex_simplexTube {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) :
    Convex ℝ (simplexTube α β) := by
  intro x hx y hy a b ha hb hab
  rw [mem_simplexTube_iff] at hx hy ⊢
  constructor
  · intro i
    have hxi := hx.1 i
    have hyi := hy.1 i
    have hcomb : -(a * x i + b * y i) ≤ a * α i + b * α i := by
      nlinarith
    have hα : a * α i + b * α i = α i := by
      rw [← add_mul, hab, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum : a * ∑ i, x i + b * ∑ i, y i ≤ a * β + b * β := by
      nlinarith [hx.2, hy.2]
    have hβ : a * β + b * β = β := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- Any element `s \in \mathbb{S}(\alpha, \beta)` forces
`0 \le \beta + \underline{1}^\top \alpha`. -/
theorem nonneg_beta_add_sum_alpha_of_mem_simplexTube {nx : ℕ} {α : Fin nx → ℝ} {β : ℝ}
    {s : Fin nx → ℝ} (hs : s ∈ simplexTube α β) :
    0 ≤ β + ∑ i : Fin nx, α i := by
  rw [mem_simplexTube_iff_neg_le] at hs
  have hsum : ∑ i : Fin nx, (-α i) ≤ ∑ i : Fin nx, s i :=
    Finset.sum_le_sum fun i _ ↦ hs.1 i
  rw [Finset.sum_neg_distrib] at hsum
  linarith [hs.2]

/-- The `n_x + 1` vertices `\{s_k^j\}_{j=0:n_x}` of the simplex `\mathbb{S}(\alpha_k, \beta_k)`
(`\label{eq:simplex_vertices}`, `batch_bioreactor_tmpc.tex:420-427`), indexed by
`j : Option (Fin nx)` where `none` represents `j = 0` (`s_k^0 = -\alpha_k`) and `some r`
represents `j \in \{1, \ldots, n_x\}`
(`s_k^j = -\alpha_k + (\beta_k + \underline{1}^\top \alpha_k) \underline{e}_j`). -/
def simplexVertex {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) : Option (Fin nx) → Fin nx → ℝ
  | none => -α
  | some j => -α + (β + ∑ i : Fin nx, α i) • Pi.single j 1

theorem simplexVertex_def {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) (j : Option (Fin nx)) :
    simplexVertex α β j =
      match j with
      | none => -α
      | some r => -α + (β + ∑ i : Fin nx, α i) • Pi.single r 1 := by
  rfl

@[simp, grind =]
theorem simplexVertex_none {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) :
    simplexVertex α β none = -α := by
  rfl

@[simp, grind =]
theorem simplexVertex_some {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) (j : Fin nx) :
    simplexVertex α β (some j) = -α + (β + ∑ i : Fin nx, α i) • Pi.single j 1 := by
  rfl

@[simp, grind =]
theorem simplexVertex_none_apply {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) (i : Fin nx) :
    simplexVertex α β none i = -α i := by
  rfl

theorem simplexVertex_some_apply {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) (j i : Fin nx) :
    simplexVertex α β (some j) i =
      -α i + (β + ∑ r : Fin nx, α r) * (Pi.single j (1 : ℝ) : Fin nx → ℝ) i := by
  simp [simplexVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Every vertex `s_k^j` belongs to `\mathbb{S}(\alpha_k, \beta_k)` whenever
`0 \le \beta_k + \underline{1}^\top \alpha_k`. -/
theorem simplexVertex_mem_simplexTube {nx : ℕ} {α : Fin nx → ℝ} {β : ℝ}
    (hαβ : 0 ≤ β + ∑ i : Fin nx, α i) (j : Option (Fin nx)) :
    simplexVertex α β j ∈ simplexTube α β := by
  cases j with
  | none =>
    rw [mem_simplexTube_iff]
    refine ⟨fun i ↦ by simp, ?_⟩
    simp only [simplexVertex_none_apply, Finset.sum_neg_distrib]
    linarith
  | some r =>
    rw [mem_simplexTube_iff]
    constructor
    · intro i
      rw [simplexVertex_some_apply]
      have hsingle : 0 ≤ (Pi.single r (1 : ℝ) : Fin nx → ℝ) i := by
        by_cases h : i = r
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      have hprod : 0 ≤ (β + ∑ m : Fin nx, α m) * (Pi.single r (1 : ℝ) : Fin nx → ℝ) i :=
        mul_nonneg hαβ hsingle
      linarith
    · have hsum_single : ∑ i : Fin nx, (Pi.single r (1 : ℝ) : Fin nx → ℝ) i = 1 := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro i _ hir; simp [Pi.single_eq_of_ne hir]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      simp only [simplexVertex_some_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
      rw [hsum_single, mul_one]
      linarith

/-- Characterization of nonemptiness of `\mathbb{S}(\alpha, \beta)`:
`\mathbb{S}(\alpha, \beta)` is nonempty if and only if `0 \le \beta + \underline{1}^\top \alpha`. -/
theorem simplexTube_nonempty_iff {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) :
    (simplexTube α β).Nonempty ↔ 0 ≤ β + ∑ i : Fin nx, α i :=
  ⟨fun ⟨_, hs⟩ ↦ nonneg_beta_add_sum_alpha_of_mem_simplexTube hs,
   fun h ↦ ⟨simplexVertex α β none, simplexVertex_mem_simplexTube h none⟩⟩

/-- **Explicit Barycentric Vertex Decomposition of the Simplex Tube `\mathbb{S}_k`**
(`batch_bioreactor_tmpc.tex:418-428`):
Every vector `s \in \mathbb{S}(\alpha, \beta)` can be written explicitly as a convex combination
of the `n_x + 1` vertices `\{s^j(\alpha, \beta)\}_{j=0:n_x}` with nonnegative barycentric weights
summing to `1`. -/
theorem eq_sum_simplexVertex_of_mem_simplexTube {nx : ℕ} {α : Fin nx → ℝ} {β : ℝ}
    {s : Fin nx → ℝ} (hs : s ∈ simplexTube α β) :
    ∃ w : Option (Fin nx) → ℝ,
      (∀ j, 0 ≤ w j) ∧
        (∑ j : Option (Fin nx), w j = 1) ∧
        (∑ j : Option (Fin nx), w j • simplexVertex α β j = s) := by
  have hΔ : 0 ≤ β + ∑ i : Fin nx, α i := nonneg_beta_add_sum_alpha_of_mem_simplexTube hs
  rw [mem_simplexTube_iff_neg_le] at hs
  by_cases hzero : β + ∑ i : Fin nx, α i = 0
  · refine ⟨fun j ↦ match j with | none => 1 | some _ => 0, ?_, ?_, ?_⟩
    · intro j; cases j <;> norm_num
    · simp [Fintype.sum_option]
    · ext i
      have hle : s i + α i ≤ ∑ r : Fin nx, (s r + α r) := by
        refine Finset.single_le_sum (f := fun r : Fin nx ↦ s r + α r)
          (fun r _ ↦ ?_) (Finset.mem_univ i)
        linarith [hs.1 r]
      have hsum_le : ∑ r : Fin nx, (s r + α r) ≤ 0 := by
        rw [Finset.sum_add_distrib]
        linarith [hs.2, hzero]
      have hsi : s i = -α i := by linarith [hs.1 i, hle, hsum_le]
      simp [Fintype.sum_option, hsi]
  · have hΔ_pos : 0 < β + ∑ i : Fin nx, α i := lt_of_le_of_ne hΔ (Ne.symm hzero)
    let Δ := β + ∑ i : Fin nx, α i
    let w : Option (Fin nx) → ℝ := fun j ↦
      match j with
      | none => (β - ∑ i : Fin nx, s i) / Δ
      | some r => (s r + α r) / Δ
    refine ⟨w, ?_, ?_, ?_⟩
    · intro j
      cases j with
      | none =>
        exact div_nonneg (by linarith [hs.2]) (le_of_lt hΔ_pos)
      | some r =>
        exact div_nonneg (by linarith [hs.1 r]) (le_of_lt hΔ_pos)
    · simp only [Fintype.sum_option, w, ← Finset.sum_div, ← add_div, Finset.sum_add_distrib]
      have hnum : β - ∑ i : Fin nx, s i + (∑ i : Fin nx, s i + ∑ i : Fin nx, α i) = Δ := by
        dsimp [Δ]; ring
      rw [hnum, div_self hzero]
    · ext i
      have hsum_w :
          w none + ∑ r : Fin nx, w (some r) = 1 := by
        simp only [w, ← Finset.sum_div, ← add_div, Finset.sum_add_distrib]
        have hnum : β - ∑ m : Fin nx, s m + (∑ m : Fin nx, s m + ∑ m : Fin nx, α m) = Δ := by
          dsimp [Δ]; ring
        rw [hnum, div_self hzero]
      simp only [Fintype.sum_option, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        simplexVertex_none_apply, simplexVertex_some_apply]
      have hsplit :
          ∑ r : Fin nx, w (some r) * (-α i + Δ * (Pi.single r (1 : ℝ) : Fin nx → ℝ) i) =
            (∑ r : Fin nx, w (some r)) * (-α i) + w (some i) * Δ := by
        have h1 :
            ∑ r : Fin nx, w (some r) * (-α i + Δ * (Pi.single r (1 : ℝ) : Fin nx → ℝ) i) =
              ∑ r : Fin nx, (w (some r) * (-α i)) +
                ∑ r : Fin nx, w (some r) * Δ * (Pi.single r (1 : ℝ) : Fin nx → ℝ) i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
        rw [h1, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hri
          simp [Pi.single_eq_of_ne (Ne.symm hri)]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsplit]
      have hwi : w (some i) * Δ = s i + α i := div_mul_cancel₀ (s i + α i) hzero
      have hcomb :
          w none * -α i + ((∑ r : Fin nx, w (some r)) * -α i + w (some i) * Δ) =
            (w none + ∑ r : Fin nx, w (some r)) * (-α i) + w (some i) * Δ := by
        ring
      rw [hcomb, hsum_w, one_mul, hwi]
      ring

/-- **Simplex Tube Convex Hull Theorem** (`batch_bioreactor_tmpc.tex:418-428`):
Whenever `0 \le \beta + \underline{1}^\top \alpha`, the simplex tube cross-section
`\mathbb{S}(\alpha, \beta)` is the convex hull of its `n_x + 1` vertices
`\{s^0(\alpha, \beta), \ldots, s^{n_x}(\alpha, \beta)\}`. -/
theorem simplexTube_eq_convexHull_vertices {nx : ℕ} {α : Fin nx → ℝ} {β : ℝ}
    (hαβ : 0 ≤ β + ∑ i : Fin nx, α i) :
    simplexTube α β = convexHull ℝ (range (simplexVertex α β)) := by
  apply Subset.antisymm
  · intro s hs
    obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := eq_sum_simplexVertex_of_mem_simplexTube hs
    rw [← hw_eq]
    exact (convex_convexHull ℝ (range (simplexVertex α β))).sum_mem
      (fun j _ ↦ hw_nonneg j) hw_sum
      (fun j _ ↦ subset_convexHull ℝ _ (mem_range_self j))
  · exact convexHull_min
      (by rintro _ ⟨j, rfl⟩; exact simplexVertex_mem_simplexTube hαβ j)
      (convex_simplexTube α β)

/-- **Simplex Vertex Maximization Equivalence Theorem** (`batch_bioreactor_tmpc.tex:418-441`):
For any function `\Psi : (Fin nx → ℝ) → ℝ` convex on `\mathbb{S}(\alpha, \beta)` with
`0 \le \beta + \underline{1}^\top \alpha`, `\Psi(s) \le c` holds for all
`s \in \mathbb{S}(\alpha, \beta)` if and only if `\Psi(s^j(\alpha, \beta)) \le c` holds at each
of the `n_x + 1` vertices `j : Option (Fin nx)`. -/
theorem forall_mem_simplexTube_le_iff_vertices {nx : ℕ} {α : Fin nx → ℝ} {β : ℝ}
    (hαβ : 0 ≤ β + ∑ i : Fin nx, α i)
    {Ψ : (Fin nx → ℝ) → ℝ} (hΨ : ConvexOn ℝ (simplexTube α β) Ψ) (c : ℝ) :
    (∀ s ∈ simplexTube α β, Ψ s ≤ c) ↔ ∀ j : Option (Fin nx), Ψ (simplexVertex α β j) ≤ c := by
  constructor
  · intro h j
    exact h (simplexVertex α β j) (simplexVertex_mem_simplexTube hαβ j)
  · intro hvert s hs
    obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := eq_sum_simplexVertex_of_mem_simplexTube hs
    have hjensen := hΨ.map_sum_le (t := Finset.univ) (w := w) (p := simplexVertex α β)
      (fun j _ ↦ hw_nonneg j) hw_sum
      (fun j _ ↦ simplexVertex_mem_simplexTube hαβ j)
    rw [hw_eq] at hjensen
    refine hjensen.trans ?_
    calc ∑ j : Option (Fin nx), w j * Ψ (simplexVertex α β j)
        ≤ ∑ j : Option (Fin nx), w j * c :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvert j) (hw_nonneg j)
      _ = (∑ j : Option (Fin nx), w j) * c := (Finset.sum_mul _ _ _).symm
      _ = c := by rw [hw_sum, one_mul]

/-! ### 4. Equivalence of Tube Recursion (9a)--(9b) and Vertex Constraints -/

/-- Expression maximized over `s \in \mathbb{S}_k` in the `\alpha_{k+1}` tube condition
`\label{eq:S_dyn}`(a) (`batch_bioreactor_tmpc.tex:405-409, 432-435`):
`-s + \delta f_2(x_k^\circ + s, u_k^\circ + K_k s + c_k) - \delta f_2(x_k^\circ, u_k^\circ)
  - F_{1,k} s - B_{1,k} c_k - \delta w_{\min}`. -/
def tubeAlphaRHS {nx : ℕ} (δ : ℝ)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (c : ℝ) (s : Fin nx → ℝ) : Fin nx → ℝ :=
  -s + δ • (f₂ (xNom + s) (uNom + twoDofControl K c s) - f₂ xNom uNom) -
    F₁ *ᵥ s - c • B₁ - δ • wMinVec

theorem tubeAlphaRHS_def {nx : ℕ} (δ : ℝ)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (c : ℝ) (s : Fin nx → ℝ) :
    tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s =
      -s + δ • (f₂ (xNom + s) (uNom + twoDofControl K c s) - f₂ xNom uNom) -
        F₁ *ᵥ s - c • B₁ - δ • wMinVec := by
  rfl

@[simp, grind =]
theorem tubeAlphaRHS_apply {nx : ℕ} (δ : ℝ)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (c : ℝ) (s : Fin nx → ℝ) (i : Fin nx) :
    tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s i =
      -s i + δ * (f₂ (xNom + s) (uNom + twoDofControl K c s) i - f₂ xNom uNom i) -
        (F₁ *ᵥ s) i - B₁ i * c - δ * wMinVec i := by
  simp only [tubeAlphaRHS, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact algebraic relation `tubeAlphaRHS = -sDynamicsLowerRHS`. -/
theorem tubeAlphaRHS_eq_neg_sDynamicsLowerRHS {nx : ℕ} (δ : ℝ)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (c : ℝ) (s : Fin nx → ℝ) (i : Fin nx) :
    tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s i =
      -sDynamicsLowerRHS δ f₂ xNom uNom K F₁ B₁ wMinVec s c i := by
  simp only [tubeAlphaRHS_apply, sDynamicsLowerRHS_apply]
  ring

/-- Expression maximized over `s \in \mathbb{S}_k` in the `\beta_{k+1}` tube condition
`\label{eq:S_dyn}`(b) (`batch_bioreactor_tmpc.tex:411-415, 437-440`):
`\underline{1}^\top (s + \delta f_1(x_k^\circ + s, u_k^\circ + K_k s + c_k)
  - \delta f_1(x_k^\circ, u_k^\circ) - F_{2,k} s - B_{2,k} c_k) + \delta w_{\max}`. -/
def tubeBetaRHS {nx : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ : Fin nx → ℝ) (wMax : ℝ)
    (c : ℝ) (s : Fin nx → ℝ) : ℝ :=
  (∑ i : Fin nx,
    (s i + δ * (f₁ (xNom + s) (uNom + twoDofControl K c s) i - f₁ xNom uNom i) -
      (F₂ *ᵥ s) i - B₂ i * c)) + δ * wMax

theorem tubeBetaRHS_def {nx : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ : Fin nx → ℝ) (wMax : ℝ)
    (c : ℝ) (s : Fin nx → ℝ) :
    tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c s =
      (∑ i : Fin nx,
        (s i + δ * (f₁ (xNom + s) (uNom + twoDofControl K c s) i - f₁ xNom uNom i) -
          (F₂ *ᵥ s) i - B₂ i * c)) + δ * wMax := by
  rfl

/-- If `f_2` is componentwise convex along the affine trajectory perturbation
`s \mapsto (x_k^\circ + s, u_k^\circ + K_k s + c_k)` and `\delta \ge 0`, then each coordinate of
`tubeAlphaRHS` is convex on any convex set `S \subseteq \mathbb{R}^{n_x}`
(`batch_bioreactor_tmpc.tex:428`). -/
theorem convexOn_tubeAlphaRHS {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ) (c : ℝ)
    {S : Set (Fin nx → ℝ)} (hS : Convex ℝ S)
    (hf₂ : ∀ i : Fin nx, ConvexOn ℝ S (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i))
    (i : Fin nx) :
    ConvexOn ℝ S (fun s ↦ tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s i) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hf := (hf₂ i).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hf
  have hstep := mul_le_mul_of_nonneg_left hf hδ
  have hF :
      (F₁ *ᵥ (a • x + b • y)) i = a * (F₁ *ᵥ x) i + b * (F₁ *ᵥ y) i := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hconst :
      ∀ q : ℝ, q = a * q + b * q := fun q ↦ by rw [← add_mul, hab, one_mul]
  simp only [tubeAlphaRHS_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hF]
  have hc1 := hconst (δ * f₂ xNom uNom i)
  have hc2 := hconst (B₁ i * c)
  have hc3 := hconst (δ * wMinVec i)
  linarith

/-- If `f_1` is componentwise convex along `s \mapsto (x_k^\circ + s, u_k^\circ + K_k s + c_k)` and
`\delta \ge 0`, then `tubeBetaRHS` is convex on any convex set `S \subseteq \mathbb{R}^{n_x}`
(`batch_bioreactor_tmpc.tex:428`). -/
theorem convexOn_tubeBetaRHS {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ : Fin nx → ℝ) (wMax : ℝ) (c : ℝ)
    {S : Set (Fin nx → ℝ)} (hS : Convex ℝ S)
    (hf₁ : ∀ i : Fin nx, ConvexOn ℝ S (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i)) :
    ConvexOn ℝ S (fun s ↦ tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c s) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [tubeBetaRHS_def, smul_eq_mul]
  have hsum :
      ∑ i : Fin nx,
        ((a • x + b • y) i +
          δ * (f₁ (xNom + (a • x + b • y)) (uNom + twoDofControl K c (a • x + b • y)) i -
            f₁ xNom uNom i) -
          (F₂ *ᵥ (a • x + b • y)) i - B₂ i * c) ≤
      ∑ i : Fin nx,
        (a * (x i + δ * (f₁ (xNom + x) (uNom + twoDofControl K c x) i - f₁ xNom uNom i) -
            (F₂ *ᵥ x) i - B₂ i * c) +
          b * (y i + δ * (f₁ (xNom + y) (uNom + twoDofControl K c y) i - f₁ xNom uNom i) -
            (F₂ *ᵥ y) i - B₂ i * c)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hf := (hf₁ i).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hf
    have hstep := mul_le_mul_of_nonneg_left hf hδ
    have hF :
        (F₂ *ᵥ (a • x + b • y)) i = a * (F₂ *ᵥ x) i + b * (F₂ *ᵥ y) i := by
      rw [mulVec_add, mulVec_smul, mulVec_smul]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc1 : δ * f₁ xNom uNom i = a * (δ * f₁ xNom uNom i) + b * (δ * f₁ xNom uNom i) := by
      rw [← add_mul, hab, one_mul]
    have hc2 : B₂ i * c = a * (B₂ i * c) + b * (B₂ i * c) := by
      rw [← add_mul, hab, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hF]
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hw : δ * wMax = a * (δ * wMax) + b * (δ * wMax) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- **Equivalence of `\label{eq:S_dyn}`(a) and the `n_x + 1` Vertex Constraints for `\alpha_{k+1}`**
(`batch_bioreactor_tmpc.tex:418-441`):
When `0 \le \beta_k + \underline{1}^\top \alpha_k`, `\delta \ge 0`, and `f_2` is componentwise
convex along `s \mapsto (x_k^\circ + s, u_k^\circ + K_k s + c_k)`, the uniform condition
`\forall s \in \mathbb{S}_k, \mathrm{tubeAlphaRHS}(s) \le \alpha_{k+1}` in `\label{eq:S_dyn}`(a)
is equivalent to the `n_x + 1` vertex inequalities at
`s_k^j = \mathrm{simplexVertex}\;\alpha_k\;\beta_k\;j`. -/
theorem tubeAlpha_forall_simplexTube_iff_vertices {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ) (c : ℝ)
    {α : Fin nx → ℝ} {β : ℝ} (hαβ : 0 ≤ β + ∑ i : Fin nx, α i)
    (hf₂ : ∀ i : Fin nx,
      ConvexOn ℝ (simplexTube α β) (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i))
    (αNext : Fin nx → ℝ) :
    (∀ s ∈ simplexTube α β, ∀ i : Fin nx,
      tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s i ≤ αNext i) ↔
    (∀ j : Option (Fin nx), ∀ i : Fin nx,
      tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c (simplexVertex α β j) i ≤ αNext i) := by
  constructor
  · intro h j i
    exact h (simplexVertex α β j) (simplexVertex_mem_simplexTube hαβ j) i
  · intro hvert s hs i
    have hconv := convexOn_tubeAlphaRHS hδ F₁ B₁ wMinVec c (convex_simplexTube α β) hf₂ i
    exact (forall_mem_simplexTube_le_iff_vertices hαβ hconv (αNext i)).mpr
      (fun j ↦ hvert j i) s hs

/-- **Equivalence of `\label{eq:S_dyn}`(b) and the `n_x + 1` Vertex Constraints for `\beta_{k+1}`**
(`batch_bioreactor_tmpc.tex:418-441`):
When `0 \le \beta_k + \underline{1}^\top \alpha_k`, `\delta \ge 0`, and `f_1` is componentwise
convex along `s \mapsto (x_k^\circ + s, u_k^\circ + K_k s + c_k)`, the uniform condition
`\forall s \in \mathbb{S}_k, \mathrm{tubeBetaRHS}(s) \le \beta_{k+1}` in `\label{eq:S_dyn}`(b)
is equivalent to the `n_x + 1` vertex inequalities at
`s_k^j = \mathrm{simplexVertex}\;\alpha_k\;\beta_k\;j`. -/
theorem tubeBeta_forall_simplexTube_iff_vertices {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ : Fin nx → ℝ) (wMax : ℝ) (c : ℝ)
    {α : Fin nx → ℝ} {β : ℝ} (hαβ : 0 ≤ β + ∑ i : Fin nx, α i)
    (hf₁ : ∀ i : Fin nx,
      ConvexOn ℝ (simplexTube α β) (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i))
    (βNext : ℝ) :
    (∀ s ∈ simplexTube α β, tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c s ≤ βNext) ↔
    (∀ j : Option (Fin nx),
      tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c (simplexVertex α β j) ≤ βNext) := by
  exact forall_mem_simplexTube_le_iff_vertices hαβ
    (convexOn_tubeBetaRHS hδ F₂ B₂ wMax c (convex_simplexTube α β) hf₁) βNext

/-- **One-Step Tube Containment from `\label{eq:S_dyn}`(a)--(b)**
(`batch_bioreactor_tmpc.tex:400-416`):
If `s_k \in \mathbb{S}(\alpha_k, \beta_k)`, the disturbance `w_k` satisfies `w_{\min} \le w_k`
and `\underline{1}^\top w_k \le w_{\max}`, `f_1, f_2` satisfy their first-order convexity lower
bounds, and `\alpha_{k+1}, \beta_{k+1}` satisfy `\label{eq:S_dyn}`(a)--(b) at `s_k`, then
`s_{k+1} \in \mathbb{S}(\alpha_{k+1}, \beta_{k+1})`. -/
theorem tube_step_mem_simplexTube_of_eq_S_dyn {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (hf₁ : IsFirstOrderLowerBound δ f₁ xNom uNom K F₁ B₁)
    (hf₂ : IsFirstOrderLowerBound δ f₂ xNom uNom K F₂ B₂)
    {s : Fin nx → ℝ} (c : ℝ) {w : Fin nx → ℝ}
    (hw_min : ∀ i : Fin nx, wMinVec i ≤ w i)
    (hw_max : ∑ i : Fin nx, w i ≤ wMax)
    {αNext : Fin nx → ℝ} {βNext : ℝ}
    (hα : ∀ i : Fin nx, tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s i ≤ αNext i)
    (hβ : tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c s ≤ βNext) :
    dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w ∈
      simplexTube αNext βNext := by
  rw [mem_simplexTube_iff]
  constructor
  · intro i
    have hlow := s_dynamics_repaired_lower_bound hδ f₁ f₂ xNom uNom K F₁ B₁ wMinVec hf₁ s c hw_min i
    have hrel := tubeAlphaRHS_eq_neg_sDynamicsLowerRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s i
    have hαi := hα i
    linarith
  · have hsum_step :
        ∑ i : Fin nx, dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w i ≤
          tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c s := by
      rw [tubeBetaRHS_def]
      have hterm :
          ∑ i : Fin nx, dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w i ≤
            ∑ i : Fin nx,
              ((s i + δ * (f₁ (xNom + s) (uNom + twoDofControl K c s) i - f₁ xNom uNom i) -
                (F₂ *ᵥ s) i - B₂ i * c) + δ * w i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h2 := hf₂ s c i
        simp only [dcPerturbationStep_apply]
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hterm
      have hw_step := mul_le_mul_of_nonneg_left hw_max hδ
      linarith
    exact hsum_step.trans hβ

/-- **One-Step Simplex Tube Invariance from Vertex Constraints**
(`batch_bioreactor_tmpc.tex:418-441`):
If `s_k \in \mathbb{S}(\alpha_k, \beta_k)`, `f_1, f_2` are componentwise convex with first-order
supporting bounds `(F_{1,k}, B_{1,k})` and `(F_{2,k}, B_{2,k})`, and `\alpha_{k+1}, \beta_{k+1}`
satisfy the `n_x + 1` vertex inequalities at `s_k^j = \mathrm{simplexVertex}\;\alpha_k\;\beta_k\;j`,
then `s_{k+1} \in \mathbb{S}(\alpha_{k+1}, \beta_{k+1})` for every disturbance
`w_k \in \mathbb{W}`. -/
theorem simplexTube_step_of_vertex_constraints {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ) (c : ℝ)
    (hf₁_conv : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i))
    (hf₂_conv : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i))
    (hf₁_lb : IsFirstOrderLowerBound δ f₁ xNom uNom K F₁ B₁)
    (hf₂_lb : IsFirstOrderLowerBound δ f₂ xNom uNom K F₂ B₂)
    {α : Fin nx → ℝ} {β : ℝ} {s : Fin nx → ℝ} (hs : s ∈ simplexTube α β)
    {w : Fin nx → ℝ} (hw_min : ∀ i : Fin nx, wMinVec i ≤ w i) (hw_max : ∑ i : Fin nx, w i ≤ wMax)
    {αNext : Fin nx → ℝ} {βNext : ℝ}
    (hα_vert : ∀ j : Option (Fin nx), ∀ i : Fin nx,
      tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c (simplexVertex α β j) i ≤ αNext i)
    (hβ_vert : ∀ j : Option (Fin nx),
      tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c (simplexVertex α β j) ≤ βNext) :
    dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w ∈
      simplexTube αNext βNext := by
  have hαβ : 0 ≤ β + ∑ i : Fin nx, α i := nonneg_beta_add_sum_alpha_of_mem_simplexTube hs
  have hf₁_sub : ∀ i : Fin nx,
      ConvexOn ℝ (simplexTube α β) (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i) :=
    fun i ↦ (hf₁_conv i).subset (subset_univ _) (convex_simplexTube α β)
  have hf₂_sub : ∀ i : Fin nx,
      ConvexOn ℝ (simplexTube α β) (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i) :=
    fun i ↦ (hf₂_conv i).subset (subset_univ _) (convex_simplexTube α β)
  have hα_all :=
    (tubeAlpha_forall_simplexTube_iff_vertices hδ F₁ B₁ wMinVec c hαβ hf₂_sub αNext).mpr hα_vert
  have hβ_all :=
    (tubeBeta_forall_simplexTube_iff_vertices hδ F₂ B₂ wMax c hαβ hf₁_sub βNext).mpr hβ_vert
  exact tube_step_mem_simplexTube_of_eq_S_dyn hδ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax
    hf₁_lb hf₂_lb c hw_min hw_max (hα_all s hs) (hβ_all s hs)

/-- The simplex tube cross-section `\mathbb{S}(\alpha, \beta)` is closed in `\mathbb{R}^{n_x}`. -/
theorem isClosed_simplexTube {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) :
    IsClosed (simplexTube α β) := by
  have heq : simplexTube α β =
      (⋂ i : Fin nx, {s : Fin nx → ℝ | -s i ≤ α i}) ∩ {s : Fin nx → ℝ | ∑ i, s i ≤ β} := by
    ext s
    simp [mem_simplexTube_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) ?_
  · exact isClosed_le (continuous_apply i).neg continuous_const
  · exact isClosed_le (by fun_prop) continuous_const

/-- The simplex tube cross-section `\mathbb{S}(\alpha, \beta)` is compact in
`\mathbb{R}^{n_x}`. -/
theorem isCompact_simplexTube {nx : ℕ} (α : Fin nx → ℝ) (β : ℝ) :
    IsCompact (simplexTube α β) := by
  by_cases hαβ : 0 ≤ β + ∑ i : Fin nx, α i
  · rw [simplexTube_eq_convexHull_vertices hαβ]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range (simplexVertex α β))
  · have hempty : simplexTube α β = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro s hs
      exact hαβ (nonneg_beta_add_sum_alpha_of_mem_simplexTube hs)
    rw [hempty]
    exact isCompact_empty

/-- The simplex `\mathbb{S}_k` is parameterized by `n_x + 1` vertices (`Option (Fin nx)`),
giving `O(n_x)` constraints (`batch_bioreactor_tmpc.tex:227, 392, 418`). -/
theorem card_simplexVertex_index (nx : ℕ) :
    Fintype.card (Option (Fin nx)) = nx + 1 := by
  simp

/-- **One-Step Simplex Tube Invariance from `ConvexOn` and `HasFDerivAt` Jacobians**:
derives the first-order convexity supporting lower bounds automatically via
`isFirstOrderLowerBound_of_convexOn_hasFDerivAt`. -/
theorem simplexTube_step_of_vertex_constraints_hasFDerivAt {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (A₁ A₂ : Matrix (Fin nx) (Fin nx) ℝ) (Bu₁ Bu₂ wMinVec : Fin nx → ℝ)
    (wMax : ℝ) (c : ℝ)
    (hf₁_conv : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ f₁ (fun r ↦ y r.castSucc) (y (Fin.last nx)) i))
    (hf₂_conv : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ f₂ (fun r ↦ y r.castSucc) (y (Fin.last nx)) i))
    (hf₁_deriv : ∀ i : Fin nx,
      HasFDerivAt (fun y : Fin (nx + 1) → ℝ ↦ f₁ (fun r ↦ y r.castSucc) (y (Fin.last nx)) i)
        (jacobianRowCLM A₁ Bu₁ i) (joinStateControl xNom uNom))
    (hf₂_deriv : ∀ i : Fin nx,
      HasFDerivAt (fun y : Fin (nx + 1) → ℝ ↦ f₂ (fun r ↦ y r.castSucc) (y (Fin.last nx)) i)
        (jacobianRowCLM A₂ Bu₂ i) (joinStateControl xNom uNom))
    {α : Fin nx → ℝ} {β : ℝ} {s : Fin nx → ℝ} (hs : s ∈ simplexTube α β)
    {w : Fin nx → ℝ} (hw_min : ∀ i : Fin nx, wMinVec i ≤ w i) (hw_max : ∑ i : Fin nx, w i ≤ wMax)
    {αNext : Fin nx → ℝ} {βNext : ℝ}
    (hα_vert : ∀ j : Option (Fin nx), ∀ i : Fin nx,
      tubeAlphaRHS δ f₂ xNom uNom K (feedbackJacobian δ A₁ Bu₁ K) (δ • Bu₁) wMinVec c
        (simplexVertex α β j) i ≤ αNext i)
    (hβ_vert : ∀ j : Option (Fin nx),
      tubeBetaRHS δ f₁ xNom uNom K (feedbackJacobian δ A₂ Bu₂ K) (δ • Bu₂) wMax c
        (simplexVertex α β j) ≤ βNext) :
    dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w ∈
      simplexTube αNext βNext :=
  simplexTube_step_of_vertex_constraints hδ f₁ f₂ xNom uNom K
    (feedbackJacobian δ A₁ Bu₁ K) (feedbackJacobian δ A₂ Bu₂ K) (δ • Bu₁) (δ • Bu₂)
    wMinVec wMax c (convexOn_comp_twoDof hf₁_conv xNom uNom K c)
    (convexOn_comp_twoDof hf₂_conv xNom uNom K c)
    (isFirstOrderLowerBound_of_convexOn_hasFDerivAt hδ hf₁_conv hf₁_deriv)
    (isFirstOrderLowerBound_of_convexOn_hasFDerivAt hδ hf₂_conv hf₂_deriv)
    hs hw_min hw_max hα_vert hβ_vert

/-- **One-Step Simplex Tube Invariance for ReLU ICNN DC Models**:
instantiates `simplexTube_step_of_vertex_constraints` directly on a pair of ReLU ICNNs
`net₁, net₂ : Optimization.Ficnn (nx + 1) nx width` with nonnegative kernel weights
`IsNonnegWeights`. -/
theorem simplexTube_step_of_vertex_constraints_icnn {k₁ k₂ nx : ℕ}
    {width₁ : Fin (k₁ + 1) → ℕ} {width₂ : Fin (k₂ + 1) → ℕ}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (net₁ : Optimization.Ficnn (nx + 1) nx width₁)
    (net₂ : Optimization.Ficnn (nx + 1) nx width₂)
    (hW₁ : net₁.IsNonnegWeights) (hW₂ : net₂.IsNonnegWeights)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ) (c : ℝ)
    (hf₁_lb : IsFirstOrderLowerBound δ
      (fun x u ↦ icnnOutputEval net₁ Real.relu (joinStateControl x u)) xNom uNom K F₁ B₁)
    (hf₂_lb : IsFirstOrderLowerBound δ
      (fun x u ↦ icnnOutputEval net₂ Real.relu (joinStateControl x u)) xNom uNom K F₂ B₂)
    {α : Fin nx → ℝ} {β : ℝ} {s : Fin nx → ℝ} (hs : s ∈ simplexTube α β)
    {w : Fin nx → ℝ} (hw_min : ∀ i : Fin nx, wMinVec i ≤ w i) (hw_max : ∑ i : Fin nx, w i ≤ wMax)
    {αNext : Fin nx → ℝ} {βNext : ℝ}
    (hα_vert : ∀ j : Option (Fin nx), ∀ i : Fin nx,
      tubeAlphaRHS δ (fun x u ↦ icnnOutputEval net₂ Real.relu (joinStateControl x u))
        xNom uNom K F₁ B₁ wMinVec c (simplexVertex α β j) i ≤ αNext i)
    (hβ_vert : ∀ j : Option (Fin nx),
      tubeBetaRHS δ (fun x u ↦ icnnOutputEval net₁ Real.relu (joinStateControl x u))
        xNom uNom K F₂ B₂ wMax c (simplexVertex α β j) ≤ βNext) :
    dcPerturbationStep δ
      (fun x u ↦ icnnOutputEval net₁ Real.relu (joinStateControl x u))
      (fun x u ↦ icnnOutputEval net₂ Real.relu (joinStateControl x u))
      xNom uNom s (twoDofControl K c s) w ∈ simplexTube αNext βNext :=
  simplexTube_step_of_vertex_constraints hδ _ _ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax c
    (fun i ↦ convexOn_icnnOutputEval_relu_twoDof net₁ hW₁ xNom uNom K c i)
    (fun i ↦ convexOn_icnnOutputEval_relu_twoDof net₂ hW₂ xNom uNom K c i)
    hf₁_lb hf₂_lb hs hw_min hw_max hα_vert hβ_vert

end Papers.arxiv_2502_01488
