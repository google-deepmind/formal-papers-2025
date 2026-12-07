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
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.StateRollout
public import Papers.arxiv_2512_11256.SimplexCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.MulAction

/-!
# Nonlinear Discrete-Time Control Systems and Simplex Regularity Bounds

Formalization of the discrete-time disturbed nonlinear control system model and simplex
regularity assumptions
from Villanueva, Oravec, Paulen, and Houska, *Feedback Synthesis for Nonlinear Systems Via Convex
Control Lyapunov Functions* (`arXiv:2512.11256v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_11256.DisturbedControlSystem`: discrete-time disturbed nonlinear system
  $x_{k+1} = f(x_k, u_k) + w_k$ with closed convex state constraints $\mathbb{X}$ and compact
  convex control and disturbance sets $\mathbb{U}, \mathbb{W}$, together with `.step`,
  `.closedLoopStep`, `.openLoopTraj`, `.closedLoopTraj`, and `.closedLoopTraj_feasible`.
- `Papers.arxiv_2512_11256.HasSimplexJensenErrorBound`: simplex Jensen error bound on $f$
  (Assumption 1), together with linear, Lipschitz, Lipschitz-derivative
  ($\alpha = 2$), and $C^2$ sufficiency criteria.
- `Papers.arxiv_2512_11256.HasStageCostConcavityDefectBound`: simplex concavity-defect bound on
  the stage cost $L$ (Assumption 2), together with convex, Lipschitz,
  Lipschitz-derivative ($\beta = 2$), and $C^2$ sufficiency criteria.

## Source correspondence

In `CLF.tex` (`arXiv:2512.11256v2`, Section 2):
- Eq. (1): `DisturbedControlSystem`, `DisturbedControlSystem.step`,
  `DisturbedControlSystem.closedLoopStep`, `DisturbedControlSystem.openLoopTraj`,
  `DisturbedControlSystem.closedLoopTraj`, `DisturbedControlSystem.closedLoopTraj_feasible`.
- Assumption 1: `HasSimplexJensenErrorBound`, `hasSimplexJensenErrorBound_def`,
  `hasSimplexJensenErrorBound_of_linear`, `hasSimplexJensenErrorBound_of_lipschitz`,
  `hasSimplexJensenErrorBound_of_lipschitz_fderiv`, `hasSimplexJensenErrorBound_of_contDiff`.
- Assumption 2: `HasStageCostConcavityDefectBound`, `hasStageCostConcavityDefectBound_def`,
  `hasStageCostConcavityDefectBound_of_convex`, `hasStageCostConcavityDefectBound_of_lipschitz`,
  `hasStageCostConcavityDefectBound_of_lipschitz_fderiv`,
  `hasStageCostConcavityDefectBound_of_contDiff`.
-/

public section

namespace Papers.arxiv_2512_11256

/-! ### Disturbed Nonlinear Discrete-Time System Model -/

/-- Discrete-time nonlinear system $x_{k+1} = f(x_k, u_k) + w_k$ with closed
convex state constraint set `𝕏` and compact convex control and disturbance sets `𝕌`, `𝕎`. -/
structure DisturbedControlSystem (n_x n_u : ℕ) where
  /-- State transition map $f : \mathbb{R}^{n_{\mathrm{x}}} \times \mathbb{R}^{n_{\mathrm{u}}}
  \to \mathbb{R}^{n_{\mathrm{x}}}$. -/
  f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)
  /-- State constraint set $\mathbb{X} \subseteq \mathbb{R}^{n_{\mathrm{x}}}$. -/
  𝕏 : Set (Fin n_x → ℝ)
  /-- Control constraint set $\mathbb{U} \subseteq \mathbb{R}^{n_{\mathrm{u}}}$. -/
  𝕌 : Set (Fin n_u → ℝ)
  /-- Disturbance set $\mathbb{W} \subseteq \mathbb{R}^{n_{\mathrm{x}}}$. -/
  𝕎 : Set (Fin n_x → ℝ)
  isClosed_𝕏 : IsClosed 𝕏
  convex_𝕏 : Convex ℝ 𝕏
  isCompact_𝕌 : IsCompact 𝕌
  convex_𝕌 : Convex ℝ 𝕌
  isCompact_𝕎 : IsCompact 𝕎
  convex_𝕎 : Convex ℝ 𝕎
  nonempty_𝕎 : 𝕎.Nonempty

/-- Single-step disturbed transition $f(x, u) + w$. -/
def DisturbedControlSystem.step {n_x n_u : ℕ} (sys : DisturbedControlSystem n_x n_u)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_x → ℝ) : Fin n_x → ℝ :=
  sys.f x u + w

/-- Definitional unfolding of `DisturbedControlSystem.step`. -/
theorem DisturbedControlSystem.step_def {n_x n_u : ℕ}
    (sys : DisturbedControlSystem n_x n_u)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_x → ℝ) :
    sys.step x u w = sys.f x u + w := by
  unfold DisturbedControlSystem.step
  rfl

/-- Closed-loop single-step transition $f(x, \mu(x)) + w$ under a state-feedback law $\mu$. -/
def DisturbedControlSystem.closedLoopStep {n_x n_u : ℕ} (sys : DisturbedControlSystem n_x n_u)
    (μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (x : Fin n_x → ℝ) (w : Fin n_x → ℝ) : Fin n_x → ℝ :=
  sys.f x (μ x) + w

/-- Definitional unfolding of `DisturbedControlSystem.closedLoopStep`. -/
theorem DisturbedControlSystem.closedLoopStep_def {n_x n_u : ℕ}
    (sys : DisturbedControlSystem n_x n_u)
    (μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (x : Fin n_x → ℝ) (w : Fin n_x → ℝ) :
    sys.closedLoopStep μ x w = sys.f x (μ x) + w := by
  unfold DisturbedControlSystem.closedLoopStep
  rfl

/-- Open-loop disturbed state trajectory via `Dynamics.stateRollout`. -/
def DisturbedControlSystem.openLoopTraj {n_x n_u : ℕ} (sys : DisturbedControlSystem n_x n_u)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (w : ℕ → Fin n_x → ℝ) : ℕ → Fin n_x → ℝ :=
  PaperLib.Dynamics.stateRollout (fun k x uk ↦ sys.step x uk (w k)) x₀ u

/-- Closed-loop disturbed state trajectory under state feedback $\mu$. -/
def DisturbedControlSystem.closedLoopTraj {n_x n_u : ℕ} (sys : DisturbedControlSystem n_x n_u)
    (μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (x₀ : Fin n_x → ℝ) (w : ℕ → Fin n_x → ℝ) :
    ℕ → Fin n_x → ℝ :=
  PaperLib.Dynamics.stateRollout (fun k x _ ↦ sys.closedLoopStep μ x (w k)) x₀ (fun _ ↦ ())

@[simp]
theorem DisturbedControlSystem.openLoopTraj_zero {n_x n_u : ℕ}
    (sys : DisturbedControlSystem n_x n_u) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (w : ℕ → Fin n_x → ℝ) :
    sys.openLoopTraj x₀ u w 0 = x₀ :=
  PaperLib.Dynamics.stateRollout_zero _ _ _

@[simp]
theorem DisturbedControlSystem.openLoopTraj_succ {n_x n_u : ℕ}
    (sys : DisturbedControlSystem n_x n_u) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (w : ℕ → Fin n_x → ℝ) (k : ℕ) :
    sys.openLoopTraj x₀ u w (k + 1) =
      sys.f (sys.openLoopTraj x₀ u w k) (u k) + w k :=
  PaperLib.Dynamics.stateRollout_succ _ _ _ k

@[simp]
theorem DisturbedControlSystem.closedLoopTraj_zero {n_x n_u : ℕ}
    (sys : DisturbedControlSystem n_x n_u) (μ : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (x₀ : Fin n_x → ℝ) (w : ℕ → Fin n_x → ℝ) :
    sys.closedLoopTraj μ x₀ w 0 = x₀ :=
  PaperLib.Dynamics.stateRollout_zero _ _ _

@[simp]
theorem DisturbedControlSystem.closedLoopTraj_succ {n_x n_u : ℕ}
    (sys : DisturbedControlSystem n_x n_u) (μ : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (x₀ : Fin n_x → ℝ) (w : ℕ → Fin n_x → ℝ) (k : ℕ) :
    sys.closedLoopTraj μ x₀ w (k + 1) =
      sys.f (sys.closedLoopTraj μ x₀ w k) (μ (sys.closedLoopTraj μ x₀ w k)) + w k :=
  PaperLib.Dynamics.stateRollout_succ _ _ _ k

/-- Robust positive invariance of `Ω` for `sys.closedLoopStep μ` implies all closed-loop states
and inputs remain feasible for every disturbance sequence in `𝕎`. -/
theorem DisturbedControlSystem.closedLoopTraj_feasible {n_x n_u : ℕ}
    (sys : DisturbedControlSystem n_x n_u) {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {Ω : Set (Fin n_x → ℝ)}
    (hinv : Dynamics.IsRobustPositiveInvariantSet (sys.closedLoopStep μ) sys.𝕏 sys.𝕎 Ω)
    (hμ : ∀ x ∈ Ω, μ x ∈ sys.𝕌) {x₀ : Fin n_x → ℝ} (hx₀ : x₀ ∈ Ω)
    {w : ℕ → Fin n_x → ℝ} (hw : ∀ k, w k ∈ sys.𝕎) (k : ℕ) :
    sys.closedLoopTraj μ x₀ w k ∈ Ω ∧
      sys.closedLoopTraj μ x₀ w k ∈ sys.𝕏 ∧
      μ (sys.closedLoopTraj μ x₀ w k) ∈ sys.𝕌 := by
  have hmem : ∀ m, sys.closedLoopTraj μ x₀ w m ∈ Ω := by
    intro m
    induction m with
    | zero => simpa using hx₀
    | succ m ih =>
      rw [sys.closedLoopTraj_succ]
      exact hinv.step_mem ih (hw m)
  refine ⟨hmem k, hinv.subset (hmem k), hμ _ (hmem k)⟩

/-! ### Simplex Jensen Error Bound on Dynamics (Assumption 1) -/

/-- Assumption 1: there exist $\gamma, \alpha \ge 0$ bounding the simplex
Jensen defect of $f$ in $\|\cdot\|_\infty$ (the canonical sup norm on `Fin n_x → ℝ`) by
$\gamma \cdot \max_{i,j} \|(v_i - v_j, u_i - u_j)\|^\alpha$. -/
def HasSimplexJensenErrorBound {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (γ α : ℝ) : Prop :=
  0 ≤ γ ∧ 0 ≤ α ∧
    ∀ (v : Fin (n_x + 1) → (Fin n_x → ℝ)), (∀ i, v i ∈ 𝕏) →
    ∀ (u : Fin (n_x + 1) → (Fin n_u → ℝ)), (∀ i, u i ∈ 𝕌) →
    ∀ θ ∈ UnitSimplex (n_x + 1),
      ‖(∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i)‖ ≤
        γ * (simplexPairDiameter v u) ^ α

/-- Definitional unfolding of `HasSimplexJensenErrorBound`. -/
theorem hasSimplexJensenErrorBound_def {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (γ α : ℝ) :
    HasSimplexJensenErrorBound f 𝕏 𝕌 γ α =
      (0 ≤ γ ∧ 0 ≤ α ∧
        ∀ (v : Fin (n_x + 1) → (Fin n_x → ℝ)), (∀ i, v i ∈ 𝕏) →
        ∀ (u : Fin (n_x + 1) → (Fin n_u → ℝ)), (∀ i, u i ∈ 𝕌) →
        ∀ θ ∈ UnitSimplex (n_x + 1),
          ‖(∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i)‖ ≤
            γ * (simplexPairDiameter v u) ^ α) := by
  unfold HasSimplexJensenErrorBound
  rfl

/-- If $f$ is affine/linear in $(x, u)$, Assumption 1 holds with $\gamma = 0$. -/
theorem hasSimplexJensenErrorBound_of_linear {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    (hlin : ∀ (θ : Fin (n_x + 1) → ℝ) (v : Fin (n_x + 1) → (Fin n_x → ℝ))
      (u : Fin (n_x + 1) → (Fin n_u → ℝ)),
      ∑ i, θ i = 1 → f (∑ i, θ i • v i) (∑ i, θ i • u i) = ∑ i, θ i • f (v i) (u i))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) {α : ℝ} (hα : 0 ≤ α) :
    HasSimplexJensenErrorBound f 𝕏 𝕌 0 α := by
  refine ⟨le_rfl, hα, fun v _ u _ θ hθ ↦ ?_⟩
  rw [hlin θ v u (mem_unitSimplex_iff.mp hθ).2]
  simp

/-- If $f$ is $K$-Lipschitz on $\mathbb{X} \times \mathbb{U}$, Assumption 1 holds with
$\alpha = 1$ and $\gamma = K$. -/
theorem hasSimplexJensenErrorBound_of_lipschitz {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      ‖f x₁ u₁ - f x₂ u₂‖ ≤ K * ‖(x₁ - x₂, u₁ - u₂)‖) :
    HasSimplexJensenErrorBound f 𝕏 𝕌 K 1 := by
  refine ⟨hK, zero_le_one, fun v hv u hu θ hθ ↦ ?_⟩
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hv_bar : ∑ i, θ i • v i ∈ 𝕏 :=
    h𝕏.sum_mem (fun i _ ↦ hθ_nonneg i) hθ_sum (fun i _ ↦ hv i)
  have hu_bar : ∑ i, θ i • u i ∈ 𝕌 :=
    h𝕌.sum_mem (fun i _ ↦ hθ_nonneg i) hθ_sum (fun i _ ↦ hu i)
  have hdiff :
      (∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i) =
        ∑ i, θ i • (f (v i) (u i) - f (∑ j, θ j • v j) (∑ j, θ j • u j)) := by
    calc
      (∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i)
        = (∑ i, θ i • f (v i) (u i)) -
            (∑ i, θ i) • f (∑ j, θ j • v j) (∑ j, θ j • u j) := by rw [hθ_sum, one_smul]
      _ = ∑ i, θ i • (f (v i) (u i) - f (∑ j, θ j • v j) (∑ j, θ j • u j)) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_sub]
  rw [hdiff, Real.rpow_one]
  calc
    ‖∑ i, θ i • (f (v i) (u i) - f (∑ j, θ j • v j) (∑ j, θ j • u j))‖
      ≤ ∑ i, ‖θ i • (f (v i) (u i) - f (∑ j, θ j • v j) (∑ j, θ j • u j))‖ := norm_sum_le _ _
    _ = ∑ i, θ i * ‖f (v i) (u i) - f (∑ j, θ j • v j) (∑ j, θ j • u j)‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hθ_nonneg i)]
    _ ≤ ∑ i, θ i * (K * ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hlip (v i) (hv i) (u i) (hu i) _ hv_bar _ hu_bar)
        (hθ_nonneg i)
    _ ≤ ∑ i, θ i * (K * simplexPairDiameter v u) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK) (hθ_nonneg i)
      have hsymm :
          ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ =
            ‖((∑ j, θ j • v j) - v i, (∑ j, θ j • u j) - u i)‖ := by
        rw [← norm_neg]
        congr 1
        ext k <;> simp
      rw [hsymm]
      exact norm_sub_convexComb_le_simplexPairDiameter v u hθ i
    _ = K * simplexPairDiameter v u := by
      rw [← Finset.sum_mul, hθ_sum, one_mul]

/-- If `Function.uncurry f` has an `M`-Lipschitz Fréchet derivative on `𝕏 ×ˢ 𝕌`, Assumption 1
holds with exponent $\alpha = 2$ and constant $\gamma = M$. -/
theorem hasSimplexJensenErrorBound_of_lipschitz_fderiv {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    (hf : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry f) (DF p) p)
    {M : ℝ} (hM : 0 ≤ M)
    (hDF : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DF p - DF q‖ ≤ M * ‖p - q‖) :
    HasSimplexJensenErrorBound f 𝕏 𝕌 M 2 :=
  ⟨hM, by norm_num, fun v hv u hu θ hθ ↦
    (norm_simplex_jensen_le_sum_sq_of_lipschitz_fderiv h𝕏 h𝕌 hf hDF v hv u hu hθ).trans
      (sum_mul_sq_le_simplexPairDiameter_sq v u hθ hM)⟩

/-- If $f \in C^2$ and $\mathbb{X}, \mathbb{U}$ are compact and convex, then for any lower
bound $c \in \mathbb{R}$ there exists $\gamma \ge c$ such that Assumption 1
holds with exponent $\alpha = 2$. -/
theorem hasSimplexJensenErrorBound_of_contDiff {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏_cpt : IsCompact 𝕏) (h𝕏_conv : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌_cpt : IsCompact 𝕌) (h𝕌_conv : Convex ℝ 𝕌)
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (c : ℝ) :
    ∃ γ ≥ c, HasSimplexJensenErrorBound f 𝕏 𝕌 γ 2 := by
  obtain ⟨M, hM, hDF⟩ :=
    exists_lipschitz_fderiv_of_contDiff_isCompact hf (h𝕏_cpt.prod h𝕌_cpt) (h𝕏_conv.prod h𝕌_conv)
  refine ⟨max M c, le_max_right M c,
    hasSimplexJensenErrorBound_of_lipschitz_fderiv h𝕏_conv h𝕌_conv
      (fun p _ ↦ (hf.differentiable (by norm_num) p).hasFDerivAt)
      (le_max_of_le_left hM) fun p hp q hq ↦
        (hDF p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_left M c) (norm_nonneg _))⟩

/-! ### Stage Cost Concavity-Defect Bound (Assumption 2) -/

/-- Assumption 2: there exist $\sigma \ge 0$ and $\beta \ge 1$ bounding the
non-convexity defect of $L$ on simplices by
$\sigma \cdot \max_{i,j} \|(v_i - v_j, u_i - u_j)\|^\beta$. -/
def HasStageCostConcavityDefectBound {n_x n_u : ℕ}
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (σ β : ℝ) : Prop :=
  0 ≤ σ ∧ 1 ≤ β ∧
    ∀ (v : Fin (n_x + 1) → (Fin n_x → ℝ)), (∀ i, v i ∈ 𝕏) →
    ∀ (u : Fin (n_x + 1) → (Fin n_u → ℝ)), (∀ i, u i ∈ 𝕌) →
    ∀ θ ∈ UnitSimplex (n_x + 1),
      L (∑ i, θ i • v i) (∑ i, θ i • u i) - ∑ i, θ i * L (v i) (u i) ≤
        σ * (simplexPairDiameter v u) ^ β

/-- Definitional unfolding of `HasStageCostConcavityDefectBound`. -/
theorem hasStageCostConcavityDefectBound_def {n_x n_u : ℕ}
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (σ β : ℝ) :
    HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β =
      (0 ≤ σ ∧ 1 ≤ β ∧
        ∀ (v : Fin (n_x + 1) → (Fin n_x → ℝ)), (∀ i, v i ∈ 𝕏) →
        ∀ (u : Fin (n_x + 1) → (Fin n_u → ℝ)), (∀ i, u i ∈ 𝕌) →
        ∀ θ ∈ UnitSimplex (n_x + 1),
          L (∑ i, θ i • v i) (∑ i, θ i • u i) - ∑ i, θ i * L (v i) (u i) ≤
            σ * (simplexPairDiameter v u) ^ β) := by
  unfold HasStageCostConcavityDefectBound
  rfl

/-- If $L$ is jointly convex on $\mathbb{X} \times \mathbb{U}$, Assumption 2 holds with
$\sigma = 0$. -/
theorem hasStageCostConcavityDefectBound_of_convex {n_x n_u : ℕ}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)}
    (hconv : ConvexOn ℝ (𝕏 ×ˢ 𝕌) (fun p : (Fin n_x → ℝ) × (Fin n_u → ℝ) ↦ L p.1 p.2))
    {β : ℝ} (hβ : 1 ≤ β) :
    HasStageCostConcavityDefectBound L 𝕏 𝕌 0 β := by
  refine ⟨le_rfl, hβ, fun v hv u hu θ hθ ↦ ?_⟩
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hle := ConvexOn.map_sum_le hconv (p := fun i ↦ (v i, u i))
    (fun i _ ↦ hθ_nonneg i) hθ_sum (fun i _ ↦ ⟨hv i, hu i⟩)
  have hsum_pair : ∑ i, θ i • (v i, u i) = (∑ i, θ i • v i, ∑ i, θ i • u i) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hsum_pair] at hle
  simp only [smul_eq_mul] at hle
  linarith

/-- If $L$ is $K$-Lipschitz on $\mathbb{X} \times \mathbb{U}$, Assumption 2 holds with
$\beta = 1$ and $\sigma = K$. -/
theorem hasStageCostConcavityDefectBound_of_lipschitz {n_x n_u : ℕ}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      |L x₁ u₁ - L x₂ u₂| ≤ K * ‖(x₁ - x₂, u₁ - u₂)‖) :
    HasStageCostConcavityDefectBound L 𝕏 𝕌 K 1 := by
  refine ⟨hK, le_rfl, fun v hv u hu θ hθ ↦ ?_⟩
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hv_bar : ∑ i, θ i • v i ∈ 𝕏 :=
    h𝕏.sum_mem (fun i _ ↦ hθ_nonneg i) hθ_sum (fun i _ ↦ hv i)
  have hu_bar : ∑ i, θ i • u i ∈ 𝕌 :=
    h𝕌.sum_mem (fun i _ ↦ hθ_nonneg i) hθ_sum (fun i _ ↦ hu i)
  rw [Real.rpow_one]
  calc
    L (∑ i, θ i • v i) (∑ i, θ i • u i) - ∑ i, θ i * L (v i) (u i)
      = (∑ i, θ i) * L (∑ j, θ j • v j) (∑ j, θ j • u j) - ∑ i, θ i * L (v i) (u i) := by
        rw [hθ_sum, one_mul]
    _ = ∑ i, θ i * (L (∑ j, θ j • v j) (∑ j, θ j • u j) - L (v i) (u i)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ ≤ ∑ i, θ i * |L (∑ j, θ j • v j) (∑ j, θ j • u j) - L (v i) (u i)| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (hθ_nonneg i)
    _ ≤ ∑ i, θ i * (K * ‖((∑ j, θ j • v j) - v i, (∑ j, θ j • u j) - u i)‖) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hlip _ hv_bar _ hu_bar (v i) (hv i) (u i) (hu i))
        (hθ_nonneg i)
    _ ≤ ∑ i, θ i * (K * simplexPairDiameter v u) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK) (hθ_nonneg i)
      exact norm_sub_convexComb_le_simplexPairDiameter v u hθ i
    _ = K * simplexPairDiameter v u := by
      rw [← Finset.sum_mul, hθ_sum, one_mul]

/-- If `Function.uncurry L` has an `M`-Lipschitz Fréchet derivative on `𝕏 ×ˢ 𝕌`, Assumption 2
holds with exponent $\beta = 2$ and constant $\sigma = M$. -/
theorem hasStageCostConcavityDefectBound_of_lipschitz_fderiv {n_x n_u : ℕ}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {DL : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    (hL : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry L) (DL p) p)
    {M : ℝ} (hM : 0 ≤ M)
    (hDL : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DL p - DL q‖ ≤ M * ‖p - q‖) :
    HasStageCostConcavityDefectBound L 𝕏 𝕌 M 2 :=
  ⟨hM, by norm_num, fun v hv u hu θ hθ ↦
    (stageCost_simplex_defect_le_sum_sq_of_lipschitz_fderiv h𝕏 h𝕌 hL hDL v hv u hu hθ).trans
      (sum_mul_sq_le_simplexPairDiameter_sq v u hθ hM)⟩

/-- If $L \in C^2$ and $\mathbb{X}, \mathbb{U}$ are compact and convex, then for any lower
bound $c \in \mathbb{R}$ there exists $\sigma \ge c$ such that Assumption 2
holds with exponent $\beta = 2$. -/
theorem hasStageCostConcavityDefectBound_of_contDiff {n_x n_u : ℕ}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏_cpt : IsCompact 𝕏) (h𝕏_conv : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌_cpt : IsCompact 𝕌) (h𝕌_conv : Convex ℝ 𝕌)
    (hL : ContDiff ℝ 2 (Function.uncurry L)) (c : ℝ) :
    ∃ σ ≥ c, HasStageCostConcavityDefectBound L 𝕏 𝕌 σ 2 := by
  obtain ⟨M, hM, hDL⟩ :=
    exists_lipschitz_fderiv_of_contDiff_isCompact hL (h𝕏_cpt.prod h𝕌_cpt) (h𝕏_conv.prod h𝕌_conv)
  refine ⟨max M c, le_max_right M c,
    hasStageCostConcavityDefectBound_of_lipschitz_fderiv h𝕏_conv h𝕌_conv
      (fun p _ ↦ (hL.differentiable (by norm_num) p).hasFDerivAt)
      (le_max_of_le_left hM) fun p hp q hq ↦
        (hDL p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_left M c) (norm_nonneg _))⟩

end Papers.arxiv_2512_11256
