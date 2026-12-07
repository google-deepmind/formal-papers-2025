module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara,
   Jean-Christophe Pesquet, "An adaptive forward-backward-forward splitting algorithm for
   solving pseudo-monotone inclusions", arXiv:2503.01070 (v1), https://arxiv.org/abs/2503.01070v1,
   DOI: https://doi.org/10.1287/moor.2025.0931. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01070.Defs
public import Papers.arxiv_2503_01070.StepsizeChoice2Roots
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2503_01070.StepAnalysis

/-!
# Adaptive Forward-Backward-Forward Splitting: Stepsize Choice 2 and Iteration Complexity

Formalization of Subsection 4.3 of Chorobura, Necoara, and Pesquet (`arXiv:2503.01070v1`), proved
under standard Lean axioms:
- **Stepsize Choice 2 ($\mu \in (0, 2)$)**: state-dependent roots `afbfBarGamma2_1`,
  `afbfBarGamma2_2`, and `afbfBarGamma2`, trajectory predicate `IsStepsizeChoice2`, auxiliary
  nonpositivity inequalities, upper bounds $\bar{\gamma}_k^{(1)} \le \eta$ and
  $\bar{\gamma}_k^{(2)} \le \bar{\eta}$, and canonical state-feedback realizations
  (`isStepsizeChoice2_exact`, `isStepsizeChoice2_clamp`, `isStepsizeChoice2_min`).
- **Two-case displacement analysis**: dimension-free Hilbert-space analysis of both the
  small-displacement regime $\gamma_k^{-1} \|x_k - p_k\| \le \epsilon / 2$ (yielding
  $\|A(p_k) + B(p_k) - A(x_k) - B(x_k)\| \le \epsilon / 2$ and $\|u_k\| \le \epsilon$) and the
  large-displacement regime $\epsilon / 2 < \gamma_k^{-1} \|x_k - p_k\|$ (yielding the
  single-step Lipschitz bound, ball containment, finite-window dissipation, and minimum
  squared-residual rate).
- **Iteration complexity and uniform $\epsilon^{(2 - \mu)/\mu}$ scaling**: parameterized Hilbert
  complexity (`afbfStepsize2_iteration_complexity_of_bounds`), $\epsilon$-independent compact-ball
  envelope existence (`exists_stepsize2_ball_envelope_bounds`), two-sided
  $\Theta(\epsilon^{(2 - \mu)/\mu})$ stepsize-bound scaling, uniform
  $\mathcal{O}(\epsilon^{-4/\mu})$ iteration complexity on proper and Euclidean spaces
  (`afbfStepsize2_iteration_complexity`, `afbfStepsize2_iteration_complexity_euclideanSpace`), and
  a concrete $1/2$-Hölder ($\mu = 1$) non-vacuity witness
  (`exists_nontrivial_isStepsizeChoice2_holder`).

## Main declarations

- `afbfBarGamma2_1`, `afbfBarGamma2_2`, `afbfBarGamma2`, `afbfBarGamma2_eq_min`,
  `IsStepsizeChoice2`, `isStepsizeChoice2_exact`, `isStepsizeChoice2_clamp`,
  `isStepsizeChoice2_min`.
- `IsStepsizeChoice2.gamma_le_barGamma`, `IsStepsizeChoice2.min_sigma_barGamma_le_gamma`,
  `IsStepsizeChoice2.barGamma_pos`, `IsStepsizeChoice2.gamma_pos`,
  `IsStepsizeChoice2.stepsize2AuxFun1_gamma_nonpos`,
  `IsStepsizeChoice2.stepsize2AuxFun2_gamma_nonpos`,
  `IsStepsizeChoice2.barGamma1_le_stepsizeEta`,
  `IsStepsizeChoice2.barGamma2_le_stepsize2BarEta`.
- `IsStepsizeChoice2.norm_forward_diff_le_half_eps_of_small_step`,
  `IsStepsizeChoice2.norm_afbfResidualSeq_le_eps_of_small_step`,
  `IsStepsizeChoice2.mul_sq_norm_forward_diff_le_of_large_step`,
  `IsStepsizeChoice2.ball_mem_and_sum_sq_le_of_forall_large_step`,
  `IsStepsizeChoice2.min_residual_sq_le_of_forall_large_step`.
- `afbfStepsize2_iteration_complexity_of_weakMinty_zero_of_bounds`,
  `afbfStepsize2_iteration_complexity_of_bounds`,
  `afbfStepsize2_iteration_complexity_of_bounds_of_ne`,
  `stepsize2MinBound_le_mul_rpow`, `exists_stepsize2_ball_envelope_bounds`,
  `afbfStepsize2_iteration_complexity_of_weakMinty_zero`,
  `afbfStepsize2_iteration_complexity`, `afbfStepsize2_iteration_complexity_of_ne`,
  `afbfStepsize2_iteration_complexity_euclideanSpace`,
  `afbfStepsize2_iteration_complexity_euclideanSpace_of_ne`,
  `stepsize2_zero_iterations_boundary_counterexample`,
  `exists_nontrivial_isStepsizeChoice2_holder`.

## Source correspondence

Anchored to `MOR_feb25_vers1.tex` (`arXiv:2503.01070v1`):
- Subsection 4.3, Stepsize Choice 2 and upper bounds (lines 1597–1665): `afbfBarGamma2_1`,
  `afbfBarGamma2_2`, `afbfBarGamma2`, `afbfBarGamma2_eq_min`, `IsStepsizeChoice2`,
  `isStepsizeChoice2_exact`, `isStepsizeChoice2_clamp`, `isStepsizeChoice2_min`,
  `IsStepsizeChoice2.stepsize2AuxFun1_gamma_nonpos`,
  `IsStepsizeChoice2.stepsize2AuxFun2_gamma_nonpos`,
  `IsStepsizeChoice2.barGamma1_le_stepsizeEta`, `IsStepsizeChoice2.barGamma2_le_stepsize2BarEta`.
- Theorem 4 and telescoping bound (lines 1667–1775):
  `IsStepsizeChoice2.norm_forward_diff_le_half_eps_of_small_step`,
  `IsStepsizeChoice2.norm_afbfResidualSeq_le_eps_of_small_step`,
  `IsStepsizeChoice2.mul_sq_norm_forward_diff_le_of_large_step`,
  `IsStepsizeChoice2.ball_mem_and_sum_sq_le_of_forall_large_step`,
  `IsStepsizeChoice2.min_residual_sq_le_of_forall_large_step`,
  `afbfStepsize2_iteration_complexity_of_weakMinty_zero_of_bounds`,
  `afbfStepsize2_iteration_complexity_of_bounds`,
  `afbfStepsize2_iteration_complexity_of_bounds_of_ne`,
  `stepsize2MinBound_le_mul_rpow`, `exists_stepsize2_ball_envelope_bounds`,
  `afbfStepsize2_iteration_complexity`, `afbfStepsize2_iteration_complexity_of_ne`,
  `afbfStepsize2_iteration_complexity_euclideanSpace`,
  `afbfStepsize2_iteration_complexity_euclideanSpace_of_ne`,
  `stepsize2_zero_iterations_boundary_counterexample`,
  `exists_nontrivial_isStepsizeChoice2_holder`.

## Formalization Notes

- **Nonempty iteration horizon $K > 0$ in Theorem 4 (`MOR_feb25_vers1.tex`, lines 1667–1675,
  `arXiv:2503.01070v1`)**: Theorem 4 states that performing $K \ge \frac{1}{\epsilon^2}
  \frac{(1 + \sqrt{\alpha_{\max}})^2}{\gamma_{\min}(\epsilon)^2 (1 - \alpha_{\max})}
  \|x_0 - \bar{z}\|^2$ iterations ensures there exists $k \in \{0, \dots, K - 1\}$ with
  $\|u_k\| \le \epsilon$. Whenever $x_0 \ne \bar{z}$, the right-hand side is strictly positive,
  so $0 < K$ holds automatically without extra hypotheses
  (`afbfStepsize2_iteration_complexity_of_bounds_of_ne`,
  `afbfStepsize2_iteration_complexity_of_ne`, and
  `afbfStepsize2_iteration_complexity_euclideanSpace_of_ne`). When $x_0 = \bar{z}$, the
  right-hand side vanishes and $K = 0$ makes $\{k : \mathbb{N} \mid k < K\}$ empty
  (`stepsize2_zero_iterations_boundary_counterexample`), so the general `K : ℕ` statements
  include the implicit positive-iteration guard `0 < K`.
-/

public section

namespace Papers.arxiv_2503_01070

open Filter Finset MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### Stepsize Choice 2 Specification and Canonical Realizations -/

section StepsizeChoice2RootsState
variable {H : Type*} [NormedAddCommGroup H]

/-- First state-dependent stepsize root $\bar{\gamma}^{(1)}(x)$ in Stepsize Choice 2, solving
$L_B^2 \gamma^2 + b(x) d(x)^{\theta - 2} \gamma^\theta + c(x) d(x)^{\beta - 2} \gamma^\beta +
2^{2 - \mu} a(x) \gamma^\mu \epsilon^{\mu - 2} = \alpha / 2$ with
$d(x) = \zeta \|A(x) + B(x)\| + \tau$. -/
noncomputable def afbfBarGamma2_1 (A B : H → H) (LB ζ τ : ℝ) (a b c : H → ℝ) (μ θ β ε α : ℝ)
    (x : H) : ℝ :=
  stepsize2Root1 LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) μ θ β ε α

/-- Definitional unfolding of `afbfBarGamma2_1`. -/
theorem afbfBarGamma2_1_def (A B : H → H) (LB ζ τ : ℝ) (a b c : H → ℝ) (μ θ β ε α : ℝ) :
    afbfBarGamma2_1 A B LB ζ τ a b c μ θ β ε α = fun x ↦
      stepsize2Root1 LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) μ θ β ε α := by rfl

@[grind =] theorem afbfBarGamma2_1_apply (A B : H → H) (LB ζ τ : ℝ) (a b c : H → ℝ)
    (μ θ β ε α : ℝ) (x : H) :
    afbfBarGamma2_1 A B LB ζ τ a b c μ θ β ε α x =
      stepsize2Root1 LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) μ θ β ε α := by rfl

/-- Second state-dependent stepsize root $\bar{\gamma}^{(2)}(x)$ in Stepsize Choice 2, solving
$L_B^2 d(x)^{2 - \mu} \gamma^2 + b(x) d(x)^{\theta - \mu} \gamma^\theta +
c(x) d(x)^{\beta - \mu} \gamma^\beta + a(x) \gamma^\mu =
(\epsilon^{2 - \mu} / 2^{3 - \mu}) \alpha$ with $d(x) = \zeta \|A(x) + B(x)\| + \tau$. -/
noncomputable def afbfBarGamma2_2 (A B : H → H) (LB ζ τ : ℝ) (a b c : H → ℝ) (μ θ β ε α : ℝ)
    (x : H) : ℝ :=
  stepsize2Root2 LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) μ θ β ε α

/-- Definitional unfolding of `afbfBarGamma2_2`. -/
theorem afbfBarGamma2_2_def (A B : H → H) (LB ζ τ : ℝ) (a b c : H → ℝ) (μ θ β ε α : ℝ) :
    afbfBarGamma2_2 A B LB ζ τ a b c μ θ β ε α = fun x ↦
      stepsize2Root2 LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) μ θ β ε α := by rfl

@[grind =] theorem afbfBarGamma2_2_apply (A B : H → H) (LB ζ τ : ℝ) (a b c : H → ℝ)
    (μ θ β ε α : ℝ) (x : H) :
    afbfBarGamma2_2 A B LB ζ τ a b c μ θ β ε α x =
      stepsize2Root2 LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) μ θ β ε α := by rfl

/-- Combined state-dependent stepsize threshold
$\bar{\gamma}(x) = \min\{\bar{\gamma}^{(1)}(x), \bar{\gamma}^{(2)}(x)\}$ in Stepsize Choice 2. -/
noncomputable def afbfBarGamma2 (A B : H → H) (LB ζ τ : ℝ) (a b c : H → ℝ) (μ θ β ε α : ℝ)
    (x : H) : ℝ :=
  stepsize2Root LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) μ θ β ε α

/-- Definitional unfolding of `afbfBarGamma2`. -/
theorem afbfBarGamma2_def (A B : H → H) (LB ζ τ : ℝ) (a b c : H → ℝ) (μ θ β ε α : ℝ) :
    afbfBarGamma2 A B LB ζ τ a b c μ θ β ε α = fun x ↦
      stepsize2Root LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) μ θ β ε α := by rfl

@[grind =] theorem afbfBarGamma2_apply (A B : H → H) (LB ζ τ : ℝ) (a b c : H → ℝ)
    (μ θ β ε α : ℝ) (x : H) :
    afbfBarGamma2 A B LB ζ τ a b c μ θ β ε α x =
      stepsize2Root LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) μ θ β ε α := by rfl

/-- Pointwise decomposition
$\bar{\gamma}(x) = \min(\bar{\gamma}^{(1)}(x), \bar{\gamma}^{(2)}(x))$. -/
theorem afbfBarGamma2_eq_min (A B : H → H) (LB ζ τ : ℝ) (a b c : H → ℝ) (μ θ β ε α : ℝ) (x : H) :
    afbfBarGamma2 A B LB ζ τ a b c μ θ β ε α x =
      min (afbfBarGamma2_1 A B LB ζ τ a b c μ θ β ε α x)
        (afbfBarGamma2_2 A B LB ζ τ a b c μ θ β ε α x) := by
  rw [afbfBarGamma2_apply, afbfBarGamma2_1_apply, afbfBarGamma2_2_apply, stepsize2Root_def]

end StepsizeChoice2RootsState

section StepsizeChoice2Spec
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Adaptive stepsize selection rule for $\mu \in (0, 2)$ and accuracy $\epsilon \in (0, 1)$:
tolerances $0 < \alpha_{\min} \le \alpha_{\max} < 1$, safeguard $\sigma > 0$,
$\alpha_k \in [\alpha_{\min}, \alpha_{\max}]$, and $\gamma_k \in [\sigma, \bar{\gamma}_k]$ when
$\sigma \le \bar{\gamma}_k$, otherwise $\gamma_k = \bar{\gamma}_k$. -/
structure IsStepsizeChoice2 (A B : H → H) (C : H → Set H) (LB ζ τ μ θ β : ℝ) (a b c : H → ℝ)
    (ε αMin αMax σ : ℝ) (α γ : ℕ → ℝ) (x₀ : H) : Prop where
  /-- The target accuracy $\epsilon$ is strictly positive. -/
  pos_ε : 0 < ε
  /-- The target accuracy satisfies $\epsilon < 1$. -/
  ε_lt_one : ε < 1
  /-- The lower tolerance bound $\alpha_{\min}$ is strictly positive. -/
  pos_αMin : 0 < αMin
  /-- The tolerance bounds satisfy $\alpha_{\min} \le \alpha_{\max}$. -/
  αMin_le_αMax : αMin ≤ αMax
  /-- The upper tolerance bound satisfies $\alpha_{\max} < 1$. -/
  αMax_lt_one : αMax < 1
  /-- The stepsize safeguard parameter $\sigma$ is strictly positive. -/
  pos_σ : 0 < σ
  /-- At each step $k$, $\alpha_k \in [\alpha_{\min}, \alpha_{\max}]$. -/
  α_mem : ∀ k, αMin ≤ α k ∧ α k ≤ αMax
  /-- At each step $k$, $\gamma_k \in [\sigma, \bar{\gamma}_k]$ if $\sigma \le \bar{\gamma}_k$,
  and $\gamma_k = \bar{\gamma}_k$ otherwise. -/
  γ_choice : ∀ k,
    let γBar := afbfBarGamma2 A B LB ζ τ a b c μ θ β ε (α k) (afbfIter A B C γ x₀ k)
    if σ ≤ γBar then σ ≤ γ k ∧ γ k ≤ γBar else γ k = γBar

/-- Strict positivity $\alpha_k > 0$ along any trajectory satisfying `IsStepsizeChoice2`. -/
theorem IsStepsizeChoice2.α_pos {A B : H → H} {C : H → Set H} {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (h : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) (k : ℕ) :
    0 < α k :=
  h.pos_αMin.trans_le (h.α_mem k).1

/-- Strict upper bound $\alpha_k < 1$ along any trajectory satisfying `IsStepsizeChoice2`. -/
theorem IsStepsizeChoice2.α_lt_one {A B : H → H} {C : H → Set H} {LB ζ τ μ θ β : ℝ}
    {a b c : H → ℝ} {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (h : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) (k : ℕ) :
    α k < 1 :=
  (h.α_mem k).2.trans_lt h.αMax_lt_one

/-- Every stepsize chosen by `IsStepsizeChoice2` satisfies $\gamma_k \le \bar{\gamma}_k$. -/
theorem IsStepsizeChoice2.gamma_le_barGamma {A B : H → H} {C : H → Set H} {LB ζ τ μ θ β : ℝ}
    {a b c : H → ℝ} {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (h : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) (k : ℕ) :
    γ k ≤ afbfBarGamma2 A B LB ζ τ a b c μ θ β ε (α k) (afbfIter A B C γ x₀ k) := by
  have hk := h.γ_choice k; dsimp only at hk
  split_ifs at hk with hσ
  · exact hk.2
  · exact hk.le

/-- Every stepsize chosen by `IsStepsizeChoice2` satisfies
$\min(\sigma, \bar{\gamma}_k) \le \gamma_k$. -/
theorem IsStepsizeChoice2.min_sigma_barGamma_le_gamma {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ} {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (h : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) (k : ℕ) :
    min σ (afbfBarGamma2 A B LB ζ τ a b c μ θ β ε (α k) (afbfIter A B C γ x₀ k)) ≤ γ k := by
  have hk := h.γ_choice k; dsimp only at hk
  split_ifs at hk with hσ
  · exact (min_le_left _ _).trans hk.1
  · exact (min_le_right _ _).trans hk.symm.le

/-- Canonical exact-root adaptive trajectory $\gamma_k = \bar{\gamma}_k$ satisfies
`IsStepsizeChoice2` for any valid $(\epsilon, \alpha_{\min}, \alpha_{\max}, \sigma, \alpha)$. -/
theorem isStepsizeChoice2_exact (A B : H → H) (C : H → Set H) (LB ζ τ μ θ β : ℝ) (a b c : H → ℝ)
    {ε αMin αMax σ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hαMin : 0 < αMin)
    (hαLe : αMin ≤ αMax) (hαMax : αMax < 1) (hσ : 0 < σ) {α : ℕ → ℝ}
    (hα : ∀ k, αMin ≤ α k ∧ α k ≤ αMax) (x₀ : H) :
    IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α
      (afbfAdaptiveGamma A B C
        (fun k x ↦ afbfBarGamma2 A B LB ζ τ a b c μ θ β ε (α k) x) x₀) x₀ :=
  { pos_ε := hε₀, ε_lt_one := hε₁, pos_αMin := hαMin, αMin_le_αMax := hαLe,
    αMax_lt_one := hαMax, pos_σ := hσ, α_mem := hα
    γ_choice := fun k ↦ by
      have hfix := afbfAdaptiveGamma_eq_stepGamma A B C
        (fun k x ↦ afbfBarGamma2 A B LB ζ τ a b c μ θ β ε (α k) x) x₀ k
      dsimp only; split_ifs with hσk
      · exact ⟨hfix ▸ hσk, hfix.le⟩
      · exact hfix }

/-- Clamping any candidate selector `cand : ℕ → H → ℝ` into $[\sigma, \bar{\gamma}_k]$ when
$\sigma \le \bar{\gamma}_k$ and $\bar{\gamma}_k$ otherwise satisfies `IsStepsizeChoice2`. -/
theorem isStepsizeChoice2_clamp (A B : H → H) (C : H → Set H) (LB ζ τ μ θ β : ℝ) (a b c : H → ℝ)
    (cand : ℕ → H → ℝ) {ε αMin αMax σ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hαMin : 0 < αMin)
    (hαLe : αMin ≤ αMax) (hαMax : αMax < 1) (hσ : 0 < σ) {α : ℕ → ℝ}
    (hα : ∀ k, αMin ≤ α k ∧ α k ≤ αMax) (x₀ : H) :
    IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α
      (afbfAdaptiveGamma A B C (fun k x ↦
        let γBar := afbfBarGamma2 A B LB ζ τ a b c μ θ β ε (α k) x
        if σ ≤ γBar then min γBar (max σ (cand k x)) else γBar) x₀) x₀ :=
  { pos_ε := hε₀, ε_lt_one := hε₁, pos_αMin := hαMin, αMin_le_αMax := hαLe,
    αMax_lt_one := hαMax, pos_σ := hσ, α_mem := hα
    γ_choice := fun k ↦ by
      have hfix := afbfAdaptiveGamma_eq_stepGamma A B C (fun k x ↦
        let γBar := afbfBarGamma2 A B LB ζ τ a b c μ θ β ε (α k) x
        if σ ≤ γBar then min γBar (max σ (cand k x)) else γBar) x₀ k
      dsimp only at hfix ⊢; rw [hfix]; split_ifs with hσk
      · exact ⟨le_min hσk (le_max_left _ _), min_le_left _ _⟩
      · rfl }

/-- Choosing $\gamma_k = \min(\sigma', \bar{\gamma}_k)$ with $\sigma \le \sigma'$ satisfies
`IsStepsizeChoice2`. -/
theorem isStepsizeChoice2_min (A B : H → H) (C : H → Set H) (LB ζ τ μ θ β : ℝ) (a b c : H → ℝ)
    {ε αMin αMax σ σ' : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hαMin : 0 < αMin)
    (hαLe : αMin ≤ αMax) (hαMax : αMax < 1) (hσ : 0 < σ) (hσ' : σ ≤ σ') {α : ℕ → ℝ}
    (hα : ∀ k, αMin ≤ α k ∧ α k ≤ αMax) (x₀ : H) :
    IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α
      (afbfAdaptiveGamma A B C
        (fun k x ↦ min σ' (afbfBarGamma2 A B LB ζ τ a b c μ θ β ε (α k) x)) x₀) x₀ :=
  { pos_ε := hε₀, ε_lt_one := hε₁, pos_αMin := hαMin, αMin_le_αMax := hαLe,
    αMax_lt_one := hαMax, pos_σ := hσ, α_mem := hα
    γ_choice := fun k ↦ by
      have hfix := afbfAdaptiveGamma_eq_stepGamma A B C
        (fun k x ↦ min σ' (afbfBarGamma2 A B LB ζ τ a b c μ θ β ε (α k) x)) x₀ k
      dsimp only at hfix ⊢; rw [hfix]; split_ifs with hσk
      · exact ⟨le_min hσ' hσk, min_le_right _ _⟩
      · exact min_eq_right ((not_le.mp hσk).le.trans hσ') }

end StepsizeChoice2Spec

/-! ### Stepsize Positivity, Auxiliary Inequalities, and Upper Bounds -/

section StepsizeChoice2InnerBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strict positivity $\bar{\gamma}_k > 0$ of the combined root along any `IsStepsizeChoice2`
trajectory under `IsAFBFBaseSplitting` with $\mu < 2$. -/
theorem IsStepsizeChoice2.barGamma_pos {A B : H → H} {C : H → Set H} {LB ζ τ μ θ β : ℝ}
    {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) (k : ℕ) :
    0 < afbfBarGamma2 A B LB ζ τ a b c μ θ β ε (α k) (afbfIter A B C γ x₀ k) := by
  rw [afbfBarGamma2_apply]
  exact stepsize2Root_pos hBase.pos_LB (hBase.gen_lipschitz_A.a_nonneg _)
    (hBase.gen_lipschitz_A.b_nonneg _) (hBase.gen_lipschitz_A.c_nonneg _)
    (hBase.afbfDirBound_pos _) hBase.pos_μ hμ₂ hBase.two_le_θ hBase.two_le_β
    hstep.pos_ε hstep.ε_lt_one (hstep.α_pos k)

/-- Strict positivity $\gamma_k > 0$ along any `IsStepsizeChoice2` trajectory under
`IsAFBFBaseSplitting` with $\mu < 2$. -/
theorem IsStepsizeChoice2.gamma_pos {A B : H → H} {C : H → Set H} {LB ζ τ μ θ β : ℝ}
    {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) (k : ℕ) :
    0 < γ k := by
  have hk := hstep.γ_choice k; dsimp only at hk
  split_ifs at hk with hσ
  · exact hstep.pos_σ.trans_le hk.1
  · rw [hk]; exact hstep.barGamma_pos hBase hμ₂ k

/-- Nonpositivity $h(\gamma_k) \le 0$ of `stepsize2AuxFun1` along any `IsStepsizeChoice2`
trajectory under `IsAFBFBaseSplitting` with $\mu < 2$. -/
theorem IsStepsizeChoice2.stepsize2AuxFun1_gamma_nonpos {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) (k : ℕ) :
    stepsize2AuxFun1 LB (a (afbfIter A B C γ x₀ k)) (b (afbfIter A B C γ x₀ k))
      (c (afbfIter A B C γ x₀ k)) (afbfDirBound A B ζ τ (afbfIter A B C γ x₀ k)) μ θ β ε (α k)
      (γ k) ≤ 0 := by
  set x := afbfIter A B C γ x₀ k
  have hiff := (stepsize2AuxFun_nonpos_iff_le_stepsize2Root hBase.pos_LB
    (hBase.gen_lipschitz_A.a_nonneg x) (hBase.gen_lipschitz_A.b_nonneg x)
    (hBase.gen_lipschitz_A.c_nonneg x) (hBase.afbfDirBound_pos x) hBase.pos_μ hμ₂
    hBase.two_le_θ hBase.two_le_β hstep.pos_ε hstep.ε_lt_one (hstep.α_pos k)
    (hstep.gamma_pos hBase hμ₂ k).le).mpr
  exact (hiff (by simpa only [afbfBarGamma2_apply] using hstep.gamma_le_barGamma k)).1

/-- Nonpositivity $r(\gamma_k) \le 0$ of `stepsize2AuxFun2` along any `IsStepsizeChoice2`
trajectory under `IsAFBFBaseSplitting` with $\mu < 2$. -/
theorem IsStepsizeChoice2.stepsize2AuxFun2_gamma_nonpos {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) (k : ℕ) :
    stepsize2AuxFun2 LB (a (afbfIter A B C γ x₀ k)) (b (afbfIter A B C γ x₀ k))
      (c (afbfIter A B C γ x₀ k)) (afbfDirBound A B ζ τ (afbfIter A B C γ x₀ k)) μ θ β ε (α k)
      (γ k) ≤ 0 := by
  set x := afbfIter A B C γ x₀ k
  have hiff := (stepsize2AuxFun_nonpos_iff_le_stepsize2Root hBase.pos_LB
    (hBase.gen_lipschitz_A.a_nonneg x) (hBase.gen_lipschitz_A.b_nonneg x)
    (hBase.gen_lipschitz_A.c_nonneg x) (hBase.afbfDirBound_pos x) hBase.pos_μ hμ₂
    hBase.two_le_θ hBase.two_le_β hstep.pos_ε hstep.ε_lt_one (hstep.α_pos k)
    (hstep.gamma_pos hBase hμ₂ k).le).mpr
  exact (hiff (by simpa only [afbfBarGamma2_apply] using hstep.gamma_le_barGamma k)).2

/-- Upper bound $\bar{\gamma}_k^{(1)} \le \eta = \sqrt{\alpha_{\max} / (2 L_B^2)}$ along any
`IsStepsizeChoice2` trajectory under `IsAFBFBaseSplitting`. -/
theorem IsStepsizeChoice2.barGamma1_le_stepsizeEta {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) (k : ℕ) :
    afbfBarGamma2_1 A B LB ζ τ a b c μ θ β ε (α k) (afbfIter A B C γ x₀ k) ≤
      stepsizeEta LB αMax := by
  rw [afbfBarGamma2_1_apply]
  exact stepsize2Root1_le_stepsizeEta hBase.pos_LB (hBase.gen_lipschitz_A.a_nonneg _)
    (hBase.gen_lipschitz_A.b_nonneg _) (hBase.gen_lipschitz_A.c_nonneg _)
    (hBase.afbfDirBound_pos _).le hBase.pos_μ hBase.two_le_θ hBase.two_le_β hstep.pos_ε.le
    (hstep.α_pos k) (hstep.α_mem k).2

/-- Upper bound $\bar{\gamma}_k^{(2)} \le \bar{\eta}$ along any `IsStepsizeChoice2` trajectory
under `IsAFBFBaseSplitting` with $\mu < 2$. -/
theorem IsStepsizeChoice2.barGamma2_le_stepsize2BarEta {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) (k : ℕ) :
    afbfBarGamma2_2 A B LB ζ τ a b c μ θ β ε (α k) (afbfIter A B C γ x₀ k) ≤
      stepsize2BarEta LB τ μ ε αMax := by
  rw [afbfBarGamma2_2_apply]
  exact stepsize2Root2_le_stepsize2BarEta hBase.pos_LB hBase.pos_τ (hBase.le_afbfDirBound _)
    (hBase.gen_lipschitz_A.a_nonneg _) (hBase.gen_lipschitz_A.b_nonneg _)
    (hBase.gen_lipschitz_A.c_nonneg _) hBase.pos_μ hμ₂ hBase.two_le_θ hBase.two_le_β
    hstep.pos_ε hstep.ε_lt_one (hstep.α_pos k) (hstep.α_mem k).2

private lemma stepsize2MinBound_pos_of_point {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀)
    {R₁ R₂ R₃ R₄ R₅ R₆ : ℝ}
    (hbd0 : a x₀ ≤ R₁ ∧ b x₀ * afbfDirBound A B ζ τ x₀ ^ (θ - 2) ≤ R₂ ∧
      c x₀ * afbfDirBound A B ζ τ x₀ ^ (β - 2) ≤ R₃ ∧
      afbfDirBound A B ζ τ x₀ ^ (2 - μ) ≤ R₄ ∧
      b x₀ * afbfDirBound A B ζ τ x₀ ^ (θ - μ) ≤ R₅ ∧
      c x₀ * afbfDirBound A B ζ τ x₀ ^ (β - μ) ≤ R₆) :
    0 < stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax := by
  have hd0 := hBase.afbfDirBound_pos x₀
  exact stepsize2MinBound_pos hBase.pos_LB hBase.pos_τ hstep.pos_αMin
    (hstep.pos_αMin.trans_le hstep.αMin_le_αMax) hstep.pos_σ
    ((hBase.gen_lipschitz_A.a_nonneg x₀).trans hbd0.1)
    ((mul_nonneg (hBase.gen_lipschitz_A.b_nonneg x₀) (Real.rpow_nonneg hd0.le _)).trans hbd0.2.1)
    ((mul_nonneg (hBase.gen_lipschitz_A.c_nonneg x₀) (Real.rpow_nonneg hd0.le _)).trans
      hbd0.2.2.1)
    ((Real.rpow_pos_of_pos hd0 _).trans_le hbd0.2.2.2.1)
    ((mul_nonneg (hBase.gen_lipschitz_A.b_nonneg x₀) (Real.rpow_nonneg hd0.le _)).trans
      hbd0.2.2.2.2.1)
    ((mul_nonneg (hBase.gen_lipschitz_A.c_nonneg x₀) (Real.rpow_nonneg hd0.le _)).trans
      hbd0.2.2.2.2.2)
    hstep.pos_ε

end StepsizeChoice2InnerBounds

/-! ### Private Scalar Power Helpers -/

section PrivateScalarPowerHelpers

private lemma rpow_sub_mul_rpow_eq {t μ s : ℝ} (ht : 0 < t) : t ^ s = t ^ (s - μ) * t ^ μ := by
  rw [← Real.rpow_add ht]; ring_nf

private lemma rpow_sub_le_mul_rpow_sub {t γ d μ s : ℝ} (ht : 0 ≤ t) (hγ : 0 < γ) (hd : 0 < d)
    (htd : t ≤ γ * d) (hμs : μ ≤ s) :
    t ^ (s - μ) ≤ d ^ (s - μ) * γ ^ (s - μ) := by
  calc t ^ (s - μ) ≤ (γ * d) ^ (s - μ) := Real.rpow_le_rpow ht htd (by linarith)
    _ = γ ^ (s - μ) * d ^ (s - μ) := Real.mul_rpow hγ.le hd.le
    _ = d ^ (s - μ) * γ ^ (s - μ) := mul_comm _ _

private lemma rpow_sub_mul_rpow_gamma {γ μ s : ℝ} (hγ : 0 < γ) :
    γ ^ (s - μ) * γ ^ μ = γ ^ s := by
  rw [← Real.rpow_add hγ]; ring_nf

private lemma mul_sq_rpow_le_of_large_disp {t γ ε μ : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hμ₂ : μ < 2)
    (hgt : γ * (ε / 2) < t) :
    γ ^ 2 * t ^ μ ≤ (2 : ℝ) ^ (2 - μ) * γ ^ μ * ε ^ (μ - 2) * t ^ 2 := by
  have ht : 0 < t := lt_trans (by positivity) hgt
  have ht_split : t ^ μ = t ^ (μ - 2) * t ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add ht]; ring_nf
  have hpos_pow : (γ * (ε / 2)) ^ (2 - μ) ≤ t ^ (2 - μ) :=
    Real.rpow_le_rpow (by positivity) hgt.le (by linarith)
  have hneg_pow : t ^ (μ - 2) ≤ (γ * (ε / 2)) ^ (μ - 2) := by
    have h1 : t ^ (μ - 2) = (t ^ (2 - μ))⁻¹ := by
      rw [← Real.rpow_neg ht.le]; congr 1; ring
    have h2 : (γ * (ε / 2)) ^ (μ - 2) = ((γ * (ε / 2)) ^ (2 - μ))⁻¹ := by
      rw [← Real.rpow_neg (by positivity)]; congr 1; ring
    rw [h1, h2]; exact inv_anti₀ (by positivity) hpos_pow
  have hrhs_eq : γ ^ 2 * (γ * (ε / 2)) ^ (μ - 2) =
      (2 : ℝ) ^ (2 - μ) * γ ^ μ * ε ^ (μ - 2) := by
    have hmul : (γ * (ε / 2)) ^ (μ - 2) = γ ^ (μ - 2) * (ε / 2) ^ (μ - 2) :=
      Real.mul_rpow hγ.le (by positivity)
    have hdiv : (ε / 2) ^ (μ - 2) = ε ^ (μ - 2) * (2 : ℝ) ^ (2 - μ) := by
      rw [Real.div_rpow hε.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
      congr 2; ring
    have hγμ : γ ^ 2 * γ ^ (μ - 2) = γ ^ μ := by
      rw [← Real.rpow_two, ← Real.rpow_add hγ]; congr 1; ring
    calc γ ^ 2 * (γ * (ε / 2)) ^ (μ - 2)
        = (γ ^ 2 * γ ^ (μ - 2)) * (ε / 2) ^ (μ - 2) := by rw [hmul]; ring
      _ = (2 : ℝ) ^ (2 - μ) * γ ^ μ * ε ^ (μ - 2) := by rw [hγμ, hdiv]; ring
  calc γ ^ 2 * t ^ μ = (γ ^ 2 * t ^ (μ - 2)) * t ^ 2 := by rw [ht_split]; ring
    _ ≤ (γ ^ 2 * (γ * (ε / 2)) ^ (μ - 2)) * t ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hneg_pow (sq_nonneg γ)) (sq_nonneg t)
    _ = (2 : ℝ) ^ (2 - μ) * γ ^ μ * ε ^ (μ - 2) * t ^ 2 := by rw [hrhs_eq]

private lemma eps_rpow_factor_le_quarter_sq {ε μ α : ℝ} (hε : 0 < ε) (hα_le : α ≤ 1) :
    2 * (ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α) * (ε / 2) ^ μ ≤ (ε / 2) ^ 2 := by
  have hdiv : (ε / 2) ^ μ = ε ^ μ / (2 : ℝ) ^ μ := Real.div_rpow hε.le zero_le_two μ
  have hε2 : ε ^ (2 - μ) * ε ^ μ = ε ^ 2 := by
    rw [← Real.rpow_add hε, show 2 - μ + μ = (2 : ℝ) by ring, Real.rpow_two]
  have h23 : (2 : ℝ) ^ (3 - μ) * (2 : ℝ) ^ μ = 8 := by
    rw [← Real.rpow_add zero_lt_two, show 3 - μ + μ = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hne1 : (2 : ℝ) ^ (3 - μ) ≠ 0 := by positivity
  have hne2 : (2 : ℝ) ^ μ ≠ 0 := by positivity
  have heq : 2 * (ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α) * (ε / 2) ^ μ =
      α * (ε / 2) ^ 2 := by
    rw [hdiv]
    calc 2 * (ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α) * (ε ^ μ / (2 : ℝ) ^ μ)
        = 2 * α * (ε ^ (2 - μ) * ε ^ μ) / ((2 : ℝ) ^ (3 - μ) * (2 : ℝ) ^ μ) := by ring
      _ = 2 * α * ε ^ 2 / 8 := by rw [hε2, h23]
      _ = α * (ε / 2) ^ 2 := by ring
  rw [heq]; exact mul_le_of_le_one_left (sq_nonneg _) hα_le

private lemma complexity_bound_le_rpow_neg_four_div {cScale γMin μ ε αMax dSq : ℝ}
    (hC : 0 < cScale) (hμ₀ : 0 < μ) (hε : 0 < ε) (hαMax1 : αMax < 1)
    (hscale : cScale * ε ^ ((2 - μ) / μ) ≤ γMin) (hdSq : 0 ≤ dSq) :
    (1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) * dSq ≤
      ((1 + Real.sqrt αMax) ^ 2 / (cScale ^ 2 * (1 - αMax))) * dSq * ε ^ (-4 / μ) := by
  have h1m : 0 < 1 - αMax := sub_pos.mpr hαMax1
  have hlhs_pos : 0 < cScale * ε ^ ((2 - μ) / μ) := by positivity
  have hγMin_pos : 0 < γMin := hlhs_pos.trans_le hscale
  have hsq_le : (cScale * ε ^ ((2 - μ) / μ)) ^ 2 ≤ γMin ^ 2 :=
    pow_le_pow_left₀ hlhs_pos.le hscale 2
  have hε_prod : ε ^ 2 * (ε ^ ((2 - μ) / μ)) ^ 2 = ε ^ (4 / μ) := by
    have h1 : (ε ^ ((2 - μ) / μ)) ^ 2 = ε ^ (((2 - μ) / μ) * 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hε.le]
    have h2 : (2 : ℝ) + (2 - μ) / μ * 2 = 4 / μ := by
      have hμ_ne : μ ≠ 0 := hμ₀.ne'; field_simp; ring
    rw [h1, ← Real.rpow_two ε, ← Real.rpow_add hε, h2]
  have hden_le : cScale ^ 2 * ε ^ (4 / μ) * (1 - αMax) ≤ ε ^ 2 * (γMin ^ 2 * (1 - αMax)) := by
    have hmul := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg ε)
    have hrew : ε ^ 2 * (cScale * ε ^ ((2 - μ) / μ)) ^ 2 = cScale ^ 2 * ε ^ (4 / μ) := by
      calc ε ^ 2 * (cScale * ε ^ ((2 - μ) / μ)) ^ 2
          = cScale ^ 2 * (ε ^ 2 * (ε ^ ((2 - μ) / μ)) ^ 2) := by ring
        _ = cScale ^ 2 * ε ^ (4 / μ) := by rw [hε_prod]
    rw [hrew] at hmul
    exact (mul_le_mul_of_nonneg_right hmul h1m.le).trans_eq (mul_assoc _ _ _)
  have hinv_eq : ε ^ (-4 / μ) = (ε ^ (4 / μ))⁻¹ := by
    rw [show -4 / μ = -(4 / μ) by ring, Real.rpow_neg hε.le]
  rw [hinv_eq]
  have hnum_nn : 0 ≤ (1 + Real.sqrt αMax) ^ 2 * dSq := by positivity
  calc (1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) * dSq
      = ((1 + Real.sqrt αMax) ^ 2 * dSq) / (ε ^ 2 * (γMin ^ 2 * (1 - αMax))) := by
          rw [div_mul_div_comm, one_mul, div_mul_eq_mul_div]
    _ ≤ ((1 + Real.sqrt αMax) ^ 2 * dSq) / (cScale ^ 2 * ε ^ (4 / μ) * (1 - αMax)) :=
        div_le_div_of_nonneg_left hnum_nn (by positivity) hden_le
    _ = ((1 + Real.sqrt αMax) ^ 2 / (cScale ^ 2 * (1 - αMax))) * dSq * (ε ^ (4 / μ))⁻¹ := by
        rw [show cScale ^ 2 * ε ^ (4 / μ) * (1 - αMax) =
          (cScale ^ 2 * (1 - αMax)) * ε ^ (4 / μ) by ring,
          ← div_div, mul_div_right_comm, div_eq_mul_inv]

end PrivateScalarPowerHelpers

/-! ### Two-Case Step Analysis on Hilbert Spaces -/

section TwoCaseStepAnalysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Small-displacement forward-difference bound (Case (ii)): if $\mu < 2$ and
$\gamma_k^{-1} \|x_k - p_k\| \le \epsilon / 2$, then
$\|A(p_k) + B(p_k) - A(x_k) - B(x_k)\| \le \epsilon / 2$. -/
theorem IsStepsizeChoice2.norm_forward_diff_le_half_eps_of_small_step {A B : H → H}
    {C : H → Set H} {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C) {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) {k : ℕ}
    (hsmall : (γ k)⁻¹ * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ≤ ε / 2) :
    ‖A (afbfPSeq A B C γ x₀ k) + B (afbfPSeq A B C γ x₀ k) -
      A (afbfIter A B C γ x₀ k) - B (afbfIter A B C γ x₀ k)‖ ≤ ε / 2 := by
  set x := afbfIter A B C γ x₀ k
  set p := afbfPSeq A B C γ x₀ k
  set d := afbfDirBound A B ζ τ x
  set t := ‖x - p‖
  have hε : 0 < ε := hstep.pos_ε
  rcases eq_or_lt_of_le (norm_nonneg (x - p)) with ht0 | ht_pos
  · have hxp : x = p := sub_eq_zero.mp (norm_eq_zero.mp ht0.symm)
    rw [← hxp, show A x + B x - A x - B x = (0 : H) by abel, norm_zero]
    linarith
  · have hx : x ∈ effectiveDomain C :=
      afbfIter_mem_effectiveDomain A B hBase.dom_closed hBase.dom_convex γ hx₀ k
    have hγ : 0 < γ k := hstep.gamma_pos hBase hμ₂ k
    have hp : p ∈ effectiveDomain C :=
      afbfPSeq_mem_effectiveDomain A B hBase.maximalMonotone_C x₀ hγ
    have ht_eps : t ≤ γ k * (ε / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsmall hγ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hmul
    have ht_dir : t ≤ γ k * d := by
      simpa only [t, x, p, d, afbfPSeq_apply] using hBase.norm_sub_afbfBackward_le hx hγ
    have hd_pos : 0 < d := hBase.afbfDirBound_pos x
    have hdiff_sq : ‖A p + B p - A x - B x‖ ^ 2 ≤
        2 * LB ^ 2 * t ^ (2 : ℝ) + 2 * a x * t ^ μ + 2 * b x * t ^ θ + 2 * c x * t ^ β := by
      have hrev : A p + B p - A x - B x = -((B x - B p) + (A x - A p)) := by abel
      rw [hrev, norm_neg]
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (B x - B p) (A x - A p)) 2
      have hB : ‖B x - B p‖ ^ 2 ≤ LB ^ 2 * t ^ 2 := by
        calc ‖B x - B p‖ ^ 2 ≤ (LB * t) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hBase.lipschitz_B hx hp) 2
          _ = LB ^ 2 * t ^ 2 := mul_pow LB t 2
      have hA := hBase.gen_lipschitz_A.norm_sub_sq_le hx hp
      rw [Real.rpow_two t]
      nlinarith [sq_nonneg (‖B x - B p‖ - ‖A x - A p‖)]
    have hs2 := rpow_sub_le_mul_rpow_sub ht_pos.le hγ hd_pos ht_dir hμ₂.le
    have hsθ := rpow_sub_le_mul_rpow_sub ht_pos.le hγ hd_pos ht_dir (hμ₂.le.trans hBase.two_le_θ)
    have hsβ := rpow_sub_le_mul_rpow_sub ht_pos.le hγ hd_pos ht_dir (hμ₂.le.trans hBase.two_le_β)
    have ht2 := rpow_sub_mul_rpow_eq (s := 2) (μ := μ) ht_pos
    have htθ := rpow_sub_mul_rpow_eq (s := θ) (μ := μ) ht_pos
    have htβ := rpow_sub_mul_rpow_eq (s := β) (μ := μ) ht_pos
    have hbrack : 2 * LB ^ 2 * t ^ (2 : ℝ) + 2 * a x * t ^ μ + 2 * b x * t ^ θ +
        2 * c x * t ^ β ≤
        2 * (LB ^ 2 * d ^ (2 - μ) * γ k ^ (2 - μ) + b x * d ^ (θ - μ) * γ k ^ (θ - μ) +
          c x * d ^ (β - μ) * γ k ^ (β - μ) + a x) * t ^ μ := by
      have htμ_nn : 0 ≤ t ^ μ := Real.rpow_nonneg ht_pos.le μ
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 2 * LB ^ 2)) htμ_nn
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsθ
          (mul_nonneg zero_le_two (hBase.gen_lipschitz_A.b_nonneg x))) htμ_nn
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsβ
          (mul_nonneg zero_le_two (hBase.gen_lipschitz_A.c_nonneg x))) htμ_nn
      rw [ht2, htθ, htβ]; linarith
    have htμ_le : t ^ μ ≤ γ k ^ μ * (ε / 2) ^ μ := by
      calc t ^ μ ≤ (γ k * (ε / 2)) ^ μ := Real.rpow_le_rpow ht_pos.le ht_eps hBase.pos_μ.le
        _ = γ k ^ μ * (ε / 2) ^ μ := Real.mul_rpow hγ.le (by positivity)
    set Q := LB ^ 2 * d ^ (2 - μ) * γ k ^ (2 - μ) + b x * d ^ (θ - μ) * γ k ^ (θ - μ) +
      c x * d ^ (β - μ) * γ k ^ (β - μ) + a x
    have hQ_nn : 0 ≤ Q := by
      have ha := hBase.gen_lipschitz_A.a_nonneg x
      have hb := hBase.gen_lipschitz_A.b_nonneg x
      have hc := hBase.gen_lipschitz_A.c_nonneg x
      dsimp only [Q]; positivity
    have hQγ : Q * γ k ^ μ = LB ^ 2 * d ^ (2 - μ) * γ k ^ 2 + b x * d ^ (θ - μ) * γ k ^ θ +
        c x * d ^ (β - μ) * γ k ^ β + a x * γ k ^ μ := by
      have hg2 : γ k ^ (2 - μ) * γ k ^ μ = γ k ^ 2 := by
        rw [rpow_sub_mul_rpow_gamma hγ, Real.rpow_two]
      have hgθ := rpow_sub_mul_rpow_gamma (s := θ) (μ := μ) hγ
      have hgβ := rpow_sub_mul_rpow_gamma (s := β) (μ := μ) hγ
      calc Q * γ k ^ μ
          = LB ^ 2 * d ^ (2 - μ) * (γ k ^ (2 - μ) * γ k ^ μ) +
              b x * d ^ (θ - μ) * (γ k ^ (θ - μ) * γ k ^ μ) +
              c x * d ^ (β - μ) * (γ k ^ (β - μ) * γ k ^ μ) + a x * γ k ^ μ := by
                dsimp only [Q]; ring
        _ = _ := by rw [hg2, hgθ, hgβ]
    have haux2 := hstep.stepsize2AuxFun2_gamma_nonpos hBase hμ₂ k
    rw [stepsize2AuxFun2_apply] at haux2
    have hQγ_le : Q * γ k ^ μ ≤ ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α k := by
      rw [hQγ]; dsimp only [x, d]; linarith
    have hsq_final : ‖A p + B p - A x - B x‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      calc ‖A p + B p - A x - B x‖ ^ 2
          ≤ 2 * Q * t ^ μ := hdiff_sq.trans hbrack
        _ ≤ 2 * Q * (γ k ^ μ * (ε / 2) ^ μ) :=
            mul_le_mul_of_nonneg_left htμ_le (mul_nonneg zero_le_two hQ_nn)
        _ = 2 * (Q * γ k ^ μ) * (ε / 2) ^ μ := by ring
        _ ≤ 2 * (ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α k) * (ε / 2) ^ μ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQγ_le zero_le_two)
              (by positivity)
        _ ≤ (ε / 2) ^ 2 := eps_rpow_factor_le_quarter_sq hε (hstep.α_lt_one k).le
    have hhalf_nn : 0 ≤ ε / 2 := by positivity
    nlinarith [norm_nonneg (A p + B p - A x - B x)]

/-- Small-displacement residual certificate (Case (ii)): if $\mu < 2$ and
$\gamma_k^{-1} \|x_k - p_k\| \le \epsilon / 2$, then $u_k \in (A + B + C)(p_k)$ and
$\|u_k\| \le \epsilon$. -/
theorem IsStepsizeChoice2.norm_afbfResidualSeq_le_eps_of_small_step {A B : H → H}
    {C : H → Set H} {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C) {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) {k : ℕ}
    (hsmall : (γ k)⁻¹ * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ≤ ε / 2) :
    afbfResidualSeq A B C γ x₀ k ∈ threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
      ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε := by
  have hγ : 0 < γ k := hstep.gamma_pos hBase hμ₂ k
  refine ⟨afbfResidualSeq_mem_threeOpSum A B hBase.maximalMonotone_C x₀ hγ, ?_⟩
  have hfd := hstep.norm_forward_diff_le_half_eps_of_small_step hBase hμ₂ hx₀ hsmall
  set x := afbfIter A B C γ x₀ k
  set p := afbfPSeq A B C γ x₀ k
  have halt : afbfResidualSeq A B C γ x₀ k =
      (γ k)⁻¹ • (x - p) + (A p + B p - A x - B x) := by
    rw [afbfResidualSeq_apply, afbfResidual_eq_alt hγ.ne']; dsimp only [x, p]; rw [afbfPSeq_apply]
    abel
  rw [halt]
  calc ‖(γ k)⁻¹ • (x - p) + (A p + B p - A x - B x)‖
      ≤ ‖(γ k)⁻¹ • (x - p)‖ + ‖A p + B p - A x - B x‖ := norm_add_le _ _
    _ = (γ k)⁻¹ * ‖x - p‖ + ‖A p + B p - A x - B x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    _ ≤ ε / 2 + ε / 2 := add_le_add hsmall hfd
    _ = ε := add_halves ε

/-- Large-displacement single-step Lipschitz inequality (Case (i)): if $\mu < 2$ and
$\epsilon / 2 < \gamma_k^{-1} \|x_k - p_k\|$, then
$\gamma_k^2 \|A(x_k) + B(x_k) - A(p_k) - B(p_k)\|^2 \le \alpha_k \|x_k - p_k\|^2$. -/
theorem IsStepsizeChoice2.mul_sq_norm_forward_diff_le_of_large_step {A B : H → H}
    {C : H → Set H} {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C) {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) {k : ℕ}
    (hlarge : ε / 2 < (γ k)⁻¹ * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖) :
    γ k ^ 2 * ‖A (afbfIter A B C γ x₀ k) + B (afbfIter A B C γ x₀ k) -
        A (afbfPSeq A B C γ x₀ k) - B (afbfPSeq A B C γ x₀ k)‖ ^ 2 ≤
      α k * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 := by
  set x := afbfIter A B C γ x₀ k
  set p := afbfPSeq A B C γ x₀ k
  set d := afbfDirBound A B ζ τ x
  have hx : x ∈ effectiveDomain C :=
    afbfIter_mem_effectiveDomain A B hBase.dom_closed hBase.dom_convex γ hx₀ k
  have hγ : 0 < γ k := hstep.gamma_pos hBase hμ₂ k
  have hgt : γ k * (ε / 2) < ‖x - p‖ := by
    have hmul := mul_lt_mul_of_pos_left hlarge hγ
    rwa [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hmul
  have hfd := hBase.mul_sq_norm_forward_diff_le hx hγ
  have hθ := hBase.mul_sq_afbfBackward_rpow_le hx hγ hBase.two_le_θ
  have hβ := hBase.mul_sq_afbfBackward_rpow_le hx hγ hBase.two_le_β
  rw [← afbfPSeq_apply] at hfd hθ hβ
  have hμ_term : 2 * γ k ^ 2 * a x * ‖x - p‖ ^ μ ≤
      2 * ((2 : ℝ) ^ (2 - μ) * a x * γ k ^ μ * ε ^ (μ - 2)) * ‖x - p‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left
      (mul_sq_rpow_le_of_large_disp hγ hstep.pos_ε hμ₂ hgt)
      (mul_nonneg zero_le_two (hBase.gen_lipschitz_A.a_nonneg x))
    linarith
  have hb_term : 2 * γ k ^ 2 * b x * ‖x - p‖ ^ θ ≤
      2 * (b x * d ^ (θ - 2) * γ k ^ θ) * ‖x - p‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hθ
      (mul_nonneg zero_le_two (hBase.gen_lipschitz_A.b_nonneg x))
    linarith
  have hc_term : 2 * γ k ^ 2 * c x * ‖x - p‖ ^ β ≤
      2 * (c x * d ^ (β - 2) * γ k ^ β) * ‖x - p‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hβ
      (mul_nonneg zero_le_two (hBase.gen_lipschitz_A.c_nonneg x))
    linarith
  have haux1 := hstep.stepsize2AuxFun1_gamma_nonpos hBase hμ₂ k
  rw [stepsize2AuxFun1_apply] at haux1
  have hsum_le : 2 * (LB ^ 2 * γ k ^ 2 + b x * d ^ (θ - 2) * γ k ^ θ +
      c x * d ^ (β - 2) * γ k ^ β + (2 : ℝ) ^ (2 - μ) * a x * γ k ^ μ * ε ^ (μ - 2)) ≤ α k := by
    dsimp only [x, d]; linarith
  have hcomb : γ k ^ 2 * ‖A x + B x - A p - B p‖ ^ 2 ≤
      2 * (LB ^ 2 * γ k ^ 2 + b x * d ^ (θ - 2) * γ k ^ θ +
        c x * d ^ (β - 2) * γ k ^ β +
        (2 : ℝ) ^ (2 - μ) * a x * γ k ^ μ * ε ^ (μ - 2)) * ‖x - p‖ ^ 2 := by
    dsimp only [x, p] at hfd; linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _))

/-- Finite-horizon ball containment and telescoping dissipation (Case (i)): if
$\epsilon / 2 < \gamma_j^{-1} \|x_j - p_j\|$ holds for all $j < K$, then under the $0$-weak Minty
condition every iterate $x_j$ ($j \le K$) remains inside
$\overline{B}(\bar{z}, \|x_0 - \bar{z}\|) \cap \mathrm{dom}(C)$ and
$(1 - \alpha_{\max}) \sum_{j = 0}^{K - 1} \|x_j - p_j\|^2 \le \|x_0 - \bar{z}\|^2$. -/
theorem IsStepsizeChoice2.ball_mem_and_sum_sq_le_of_forall_large_step {A B : H → H}
    {C : H → Set H} {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀) {K : ℕ}
    (hlarge : ∀ j < K, ε / 2 < (γ j)⁻¹ * ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) :
    (∀ j ≤ K, ‖afbfIter A B C γ x₀ j - zBar‖ ≤ ‖x₀ - zBar‖ ∧
      afbfIter A B C γ x₀ j ∈ Metric.closedBall zBar ‖x₀ - zBar‖ ∩ effectiveDomain C) ∧
      (1 - αMax) * ∑ j ∈ Finset.range K, ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 ≤
        ‖x₀ - zBar‖ ^ 2 := by
  have hnorm_le : ∀ j ≤ K, ‖afbfIter A B C γ x₀ j - zBar‖ ≤ ‖x₀ - zBar‖ := by
    intro j hj
    induction j with
    | zero => rw [afbfIter_zero]
    | succ m ih =>
      have hm_lt : m < K := Nat.lt_of_succ_le hj
      have hlip := hstep.mul_sq_norm_forward_diff_le_of_large_step hBase hμ₂ hx₀ (hlarge m hm_lt)
      rw [afbfPSeq_apply] at hlip
      have hdesc := norm_afbfStep_sub_sq_le_of_weakMinty_zero hBase.dom_closed hBase.dom_convex
        hBase.maximalMonotone_C hwm hzBar (hstep.gamma_pos hBase hμ₂ m) hlip
      have hnn : 0 ≤ (1 - α m) *
          ‖afbfIter A B C γ x₀ m - afbfBackward A B C (γ m) (afbfIter A B C γ x₀ m)‖ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr (hstep.α_lt_one m).le) (sq_nonneg _)
      have hsq : ‖afbfIter A B C γ x₀ (m + 1) - zBar‖ ^ 2 ≤
          ‖afbfIter A B C γ x₀ m - zBar‖ ^ 2 := by rw [afbfIter_succ]; linarith
      have hstep_le : ‖afbfIter A B C γ x₀ (m + 1) - zBar‖ ≤ ‖afbfIter A B C γ x₀ m - zBar‖ := by
        nlinarith [norm_nonneg (afbfIter A B C γ x₀ (m + 1) - zBar),
          norm_nonneg (afbfIter A B C γ x₀ m - zBar)]
      exact hstep_le.trans (ih hm_lt.le)
  refine ⟨fun j hj ↦ ⟨hnorm_le j hj, ?_⟩, ?_⟩
  · exact ⟨by simpa only [Metric.mem_closedBall, dist_eq_norm] using hnorm_le j hj,
      afbfIter_mem_effectiveDomain A B hBase.dom_closed hBase.dom_convex γ hx₀ j⟩
  · have hwin := sum_Ico_norm_afbfIter_sub_afbfPSeq_sq_le hBase.dom_closed hBase.dom_convex
      hBase.maximalMonotone_C hwm hzBar x₀ 0 K (fun j _ ↦ hstep.gamma_pos hBase hμ₂ j)
      fun j hj ↦ by
        have hj_lt : j < K := by simpa only [zero_add, Finset.mem_Ico, zero_le, true_and] using hj
        exact (hstep.mul_sq_norm_forward_diff_le_of_large_step
          hBase hμ₂ hx₀ (hlarge j hj_lt)).trans
          (mul_le_mul_of_nonneg_right (hstep.α_mem j).2 (sq_nonneg _))
    simpa only [zero_add, Nat.Ico_zero_eq_range, afbfIter_zero] using hwin

/-- Large-displacement stepsize lower bound and minimum squared-residual rate (Case (i)): if
$\epsilon / 2 < \gamma_j^{-1} \|x_j - p_j\|$ for all $j < K$ ($K > 0$) and $(R_1, \dots, R_6)$
bounds the localized smoothness moduli on
$\overline{B}(\bar{z}, \|x_0 - \bar{z}\|) \cap \mathrm{dom}(C)$, then $\gamma_{\min}(\epsilon) \le
\gamma_j$ for all $j < K$ and
$\min_{0 \le j < K} \|u_j\|^2 \le \frac{1}{K}
\frac{(1 + \sqrt{\alpha_{\max}})^2}{\gamma_{\min}(\epsilon)^2 (1 - \alpha_{\max})}
\|x_0 - \bar{z}\|^2$. -/
theorem IsStepsizeChoice2.min_residual_sq_le_of_forall_large_step {A B : H → H}
    {C : H → Set H} {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀)
    {R₁ R₂ R₃ R₄ R₅ R₆ : ℝ}
    (hbound : ∀ x ∈ Metric.closedBall zBar ‖x₀ - zBar‖ ∩ effectiveDomain C,
      a x ≤ R₁ ∧ b x * afbfDirBound A B ζ τ x ^ (θ - 2) ≤ R₂ ∧
        c x * afbfDirBound A B ζ τ x ^ (β - 2) ≤ R₃ ∧
        afbfDirBound A B ζ τ x ^ (2 - μ) ≤ R₄ ∧
        b x * afbfDirBound A B ζ τ x ^ (θ - μ) ≤ R₅ ∧
        c x * afbfDirBound A B ζ τ x ^ (β - μ) ≤ R₆)
    {K : ℕ} (hK : 0 < K)
    (hlarge : ∀ j < K, ε / 2 < (γ j)⁻¹ * ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) :
    let γMin := stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax
    let s := Finset.range K
    let hs : s.Nonempty := Finset.nonempty_range_iff.mpr hK.ne'
    0 < γMin ∧ (∀ j < K, γMin ≤ γ j) ∧
      (∀ j < K, ‖afbfResidualSeq A B C γ x₀ j‖ ≤
        γMin⁻¹ * (1 + Real.sqrt αMax) * ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ∧
      s.inf' hs (fun j ↦ ‖afbfResidualSeq A B C γ x₀ j‖ ^ 2) ≤
        (1 / (K : ℝ)) * ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) *
          ‖x₀ - zBar‖ ^ 2 := by
  intro γMin s hs
  obtain ⟨hmem_ball, hsum_xp⟩ :=
    hstep.ball_mem_and_sum_sq_le_of_forall_large_step hBase hμ₂ hwm hzBar hx₀ hlarge
  have hbd0 := hbound x₀ (by simpa only [afbfIter_zero] using (hmem_ball 0 (Nat.zero_le K)).2)
  have hγMin_pos : 0 < γMin := stepsize2MinBound_pos_of_point hBase hstep hbd0
  have hγ_lb : ∀ j < K, γMin ≤ γ j := fun j hj ↦ by
    have hbd := hbound _ (hmem_ball j hj.le).2
    have hroot := stepsize2MinBound_le_stepsize2Root_min_sigma
      (σ := σ) (αMax := αMax) (α := α j) hBase.pos_LB hBase.pos_τ (hBase.le_afbfDirBound _)
      (hBase.gen_lipschitz_A.a_nonneg _) (hBase.gen_lipschitz_A.b_nonneg _)
      (hBase.gen_lipschitz_A.c_nonneg _) hBase.pos_μ hμ₂ hBase.two_le_θ hBase.two_le_β
      hstep.pos_ε hstep.ε_lt_one hstep.pos_αMin (hstep.α_mem j).1 (hstep.α_mem j).2
      hbd.1 hbd.2.1 hbd.2.2.1 hbd.2.2.2.1 hbd.2.2.2.2.1 hbd.2.2.2.2.2
    rw [← afbfBarGamma2_apply] at hroot
    exact hroot.trans (hstep.min_sigma_barGamma_le_gamma j)
  have hu_le : ∀ j < K, ‖afbfResidualSeq A B C γ x₀ j‖ ≤
      γMin⁻¹ * (1 + Real.sqrt αMax) * ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ :=
    fun j hj ↦ by
      have hlip := hstep.mul_sq_norm_forward_diff_le_of_large_step hBase hμ₂ hx₀ (hlarge j hj)
      rw [afbfPSeq_apply] at hlip
      have hres := norm_afbfResidual_le (hstep.gamma_pos hBase hμ₂ j) (hstep.α_pos j).le hlip
      have hinv : (γ j)⁻¹ ≤ γMin⁻¹ := inv_anti₀ hγMin_pos (hγ_lb j hj)
      have hsqrt : 1 + Real.sqrt (α j) ≤ 1 + Real.sqrt αMax := by
        linarith [Real.sqrt_le_sqrt (hstep.α_mem j).2]
      have hcoef : (γ j)⁻¹ * (1 + Real.sqrt (α j)) ≤ γMin⁻¹ * (1 + Real.sqrt αMax) :=
        mul_le_mul hinv hsqrt (by positivity) (inv_nonneg.mpr hγMin_pos.le)
      rw [afbfResidualSeq_apply, afbfPSeq_apply]
      exact hres.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  set mSq := s.inf' hs (fun j ↦ ‖afbfResidualSeq A B C γ x₀ j‖ ^ 2)
  have h1m : 0 < 1 - αMax := sub_pos.mpr hstep.αMax_lt_one
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsum_u : (K : ℝ) * mSq ≤
      ((1 + Real.sqrt αMax) ^ 2 / γMin ^ 2) *
        ∑ j ∈ s, ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 := by
    calc (K : ℝ) * mSq = ∑ _ ∈ s, mSq := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      _ ≤ ∑ j ∈ s, ‖afbfResidualSeq A B C γ x₀ j‖ ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ Finset.inf'_le _ hj
      _ ≤ ∑ j ∈ s, ((1 + Real.sqrt αMax) ^ 2 / γMin ^ 2) *
            ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (hu_le j (Finset.mem_range.mp hj)) 2
          exact hsq.trans_eq (by ring)
      _ = ((1 + Real.sqrt αMax) ^ 2 / γMin ^ 2) *
            ∑ j ∈ s, ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
  have hxp_div : ∑ j ∈ s, ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 ≤
      ‖x₀ - zBar‖ ^ 2 / (1 - αMax) := (le_div_iff₀' h1m).mpr hsum_xp
  have hKmSq : (K : ℝ) * mSq ≤
      ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) * ‖x₀ - zBar‖ ^ 2 := by
    calc (K : ℝ) * mSq
        ≤ ((1 + Real.sqrt αMax) ^ 2 / γMin ^ 2) * (‖x₀ - zBar‖ ^ 2 / (1 - αMax)) :=
          hsum_u.trans (mul_le_mul_of_nonneg_left hxp_div (by positivity))
      _ = ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) * ‖x₀ - zBar‖ ^ 2 := by
          rw [div_mul_div_comm, mul_div_right_comm]
  refine ⟨hγMin_pos, hγ_lb, hu_le, ?_⟩
  have hdiv : mSq ≤ (((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) * ‖x₀ - zBar‖ ^ 2) /
      (K : ℝ) := (le_div_iff₀' hK_pos).mpr hKmSq
  exact hdiv.trans_eq (by ring)

end TwoCaseStepAnalysis

/-! ### Iteration Complexity and Uniform $\epsilon^{(2 - \mu)/\mu}$ Scaling -/

section ParameterizedIterationComplexity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Parameterized Hilbert-space iteration complexity under the $0$-weak Minty condition and
`IsStepsizeChoice2` ($\mu \in (0, 2)$): given localized bounds $(R_1, \dots, R_6)$ on
$\overline{B}(\bar{z}, \|x_0 - \bar{z}\|) \cap \mathrm{dom}(C)$ and
$\gamma_{\min}(\epsilon) = \mathrm{stepsize2MinBound}(\dots) > 0$, any $K > 0$ satisfying
$\frac{1}{\epsilon^2}
\frac{(1 + \sqrt{\alpha_{\max}})^2}{\gamma_{\min}(\epsilon)^2 (1 - \alpha_{\max})}
\|x_0 - \bar{z}\|^2 \le K$ yields $k < K$ with $u_k \in (A + B + C)(p_k)$ and
$\|u_k\| \le \epsilon$. -/
theorem afbfStepsize2_iteration_complexity_of_weakMinty_zero_of_bounds {A B : H → H}
    {C : H → Set H} {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀)
    {R₁ R₂ R₃ R₄ R₅ R₆ : ℝ}
    (hbound : ∀ x ∈ Metric.closedBall zBar ‖x₀ - zBar‖ ∩ effectiveDomain C,
      a x ≤ R₁ ∧ b x * afbfDirBound A B ζ τ x ^ (θ - 2) ≤ R₂ ∧
        c x * afbfDirBound A B ζ τ x ^ (β - 2) ≤ R₃ ∧
        afbfDirBound A B ζ τ x ^ (2 - μ) ≤ R₄ ∧
        b x * afbfDirBound A B ζ τ x ^ (θ - μ) ≤ R₅ ∧
        c x * afbfDirBound A B ζ τ x ^ (β - μ) ≤ R₆) :
    let γMin := stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax
    0 < γMin ∧ ∀ {K : ℕ}, 0 < K →
      (1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) *
          ‖x₀ - zBar‖ ^ 2 ≤ (K : ℝ) →
        ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈ threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
          ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε := by
  intro γMin
  have hx₀_ball : x₀ ∈ Metric.closedBall zBar ‖x₀ - zBar‖ ∩ effectiveDomain C :=
    ⟨by simp only [Metric.mem_closedBall, dist_eq_norm, le_refl], hx₀⟩
  have hγMin_pos : 0 < γMin := stepsize2MinBound_pos_of_point hBase hstep (hbound x₀ hx₀_ball)
  refine ⟨hγMin_pos, fun {K} hK hK_ge ↦ ?_⟩
  by_cases hcase : ∃ k < K, (γ k)⁻¹ * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ≤ ε / 2
  · obtain ⟨k, hk, hsmall⟩ := hcase
    exact ⟨k, hk, hstep.norm_afbfResidualSeq_le_eps_of_small_step hBase hμ₂ hx₀ hsmall⟩
  · push Not at hcase
    obtain ⟨_, _, _, hmin_sq⟩ := hstep.min_residual_sq_le_of_forall_large_step
      hBase hμ₂ hwm hzBar hx₀ hbound hK hcase
    set s := Finset.range K
    have hs : s.Nonempty := Finset.nonempty_range_iff.mpr hK.ne'
    obtain ⟨k, hk_mem, hk_min⟩ := s.exists_min_image
      (fun j ↦ ‖afbfResidualSeq A B C γ x₀ j‖ ^ 2) hs
    have hk_eq : ‖afbfResidualSeq A B C γ x₀ k‖ ^ 2 ≤
        s.inf' hs (fun j ↦ ‖afbfResidualSeq A B C γ x₀ j‖ ^ 2) :=
      Finset.le_inf' hs _ hk_min
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hε_pos : 0 < ε := hstep.pos_ε
    have hrhs_le_eps : (1 / (K : ℝ)) *
        ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) * ‖x₀ - zBar‖ ^ 2 ≤ ε ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hK_ge (sq_nonneg ε)
      have hne : ε ^ 2 ≠ 0 := by positivity
      have h1 : ε ^ 2 * ((1 / ε ^ 2) *
          ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) * ‖x₀ - zBar‖ ^ 2) =
          ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) * ‖x₀ - zBar‖ ^ 2 := by
        field_simp
      rw [h1] at hmul
      have hdiv := (div_le_iff₀ hK_pos).mpr (show
        ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) * ‖x₀ - zBar‖ ^ 2 ≤
          ε ^ 2 * (K : ℝ) by linarith)
      have heq_k : (1 / (K : ℝ)) *
          ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) * ‖x₀ - zBar‖ ^ 2 =
          (((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) * ‖x₀ - zBar‖ ^ 2) /
            (K : ℝ) := by ring
      exact heq_k.trans_le hdiv
    have hu_sq_le : ‖afbfResidualSeq A B C γ x₀ k‖ ^ 2 ≤ ε ^ 2 :=
      (hk_eq.trans hmin_sq).trans hrhs_le_eps
    refine ⟨k, Finset.mem_range.mp hk_mem,
      afbfResidualSeq_mem_threeOpSum A B hBase.maximalMonotone_C x₀
        (hstep.gamma_pos hBase hμ₂ k), ?_⟩
    nlinarith [norm_nonneg (afbfResidualSeq A B C γ x₀ k)]

/-- Parameterized Hilbert-space iteration complexity under set-valued pseudo-monotonicity
(`IsAFBFStandingSplitting`) and `IsStepsizeChoice2` ($\mu \in (0, 2)$). -/
theorem afbfStepsize2_iteration_complexity_of_bounds {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hStand : IsAFBFStandingSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀)
    {R₁ R₂ R₃ R₄ R₅ R₆ : ℝ}
    (hbound : ∀ x ∈ Metric.closedBall zBar ‖x₀ - zBar‖ ∩ effectiveDomain C,
      a x ≤ R₁ ∧ b x * afbfDirBound A B ζ τ x ^ (θ - 2) ≤ R₂ ∧
        c x * afbfDirBound A B ζ τ x ^ (β - 2) ≤ R₃ ∧
        afbfDirBound A B ζ τ x ^ (2 - μ) ≤ R₄ ∧
        b x * afbfDirBound A B ζ τ x ^ (θ - μ) ≤ R₅ ∧
        c x * afbfDirBound A B ζ τ x ^ (β - μ) ≤ R₆) :
    let γMin := stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax
    0 < γMin ∧ ∀ {K : ℕ}, 0 < K →
      (1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) *
          ‖x₀ - zBar‖ ^ 2 ≤ (K : ℝ) →
        ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈ threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
          ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε :=
  afbfStepsize2_iteration_complexity_of_weakMinty_zero_of_bounds hStand.toIsAFBFBaseSplitting
    hμ₂ hStand.satisfiesWeakMintyOn_zero hzBar hx₀ hstep hbound

/-- When $x_0 \ne \bar{z}$, the iteration-count lower bound is strictly positive, so $K > 0$ holds
automatically without a separate positivity assumption on $K$. -/
theorem afbfStepsize2_iteration_complexity_of_bounds_of_ne {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hStand : IsAFBFStandingSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    (hne : x₀ ≠ zBar) {ε αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀)
    {R₁ R₂ R₃ R₄ R₅ R₆ : ℝ}
    (hbound : ∀ x ∈ Metric.closedBall zBar ‖x₀ - zBar‖ ∩ effectiveDomain C,
      a x ≤ R₁ ∧ b x * afbfDirBound A B ζ τ x ^ (θ - 2) ≤ R₂ ∧
        c x * afbfDirBound A B ζ τ x ^ (β - 2) ≤ R₃ ∧
        afbfDirBound A B ζ τ x ^ (2 - μ) ≤ R₄ ∧
        b x * afbfDirBound A B ζ τ x ^ (θ - μ) ≤ R₅ ∧
        c x * afbfDirBound A B ζ τ x ^ (β - μ) ≤ R₆)
    {K : ℕ}
    (hK_ge : (1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 /
        (stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax ^ 2 * (1 - αMax))) *
        ‖x₀ - zBar‖ ^ 2 ≤ (K : ℝ)) :
    ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈ threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
      ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε := by
  obtain ⟨hγMin_pos, hcomp⟩ :=
    afbfStepsize2_iteration_complexity_of_bounds hStand hμ₂ hzBar hx₀ hstep hbound
  have h1m : 0 < 1 - αMax := sub_pos.mpr hstep.αMax_lt_one
  have hε : 0 < ε := hstep.pos_ε
  have hd_pos : 0 < ‖x₀ - zBar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hlhs_pos : 0 < (1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 /
      (stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax ^ 2 * (1 - αMax))) *
      ‖x₀ - zBar‖ ^ 2 := by positivity
  exact hcomp (Nat.cast_pos.mp (hlhs_pos.trans_le hK_ge)) hK_ge

end ParameterizedIterationComplexity

/-- Upper $\mathcal{O}(\epsilon^{(2 - \mu)/\mu})$ bound on `stepsize2MinBound` when $R_1 > 0$:
for every $\epsilon > 0$,
$\gamma_{\min}(\epsilon) \le
(\alpha_{\min} / (2^{3 - \mu} R_1))^{1/\mu} \epsilon^{(2 - \mu)/\mu}$,
pairing with `stepsize2ScalingConst_mul_rpow_le_stepsize2MinBound` to show
$\gamma_{\min}(\epsilon) = \Theta(\epsilon^{(2 - \mu)/\mu})$ on $(0, 1)$. -/
theorem stepsize2MinBound_le_mul_rpow {LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax : ℝ}
    (hLB : 0 < LB) (hτ : 0 < τ) (hαMin : 0 < αMin) (hαMax : 0 < αMax)
    (hR₁ : 0 < R₁) (hR₄ : 0 < R₄) (hR₅ : 0 ≤ R₅) (hR₆ : 0 ≤ R₆)
    (hμ₀ : 0 < μ) (hε : 0 < ε) :
    stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax ≤
      (αMin / ((2 : ℝ) ^ (3 - μ) * R₁)) ^ (1 / μ) * ε ^ ((2 - μ) / μ) := by
  have hbar := stepsize2BarEta_pos μ hLB hτ hε hαMax
  have hden_ge : (2 : ℝ) ^ (3 - μ) * R₁ ≤ (2 : ℝ) ^ (3 - μ) *
      (R₁ + LB ^ 2 * stepsize2BarEta LB τ μ ε αMax ^ (2 - μ) * R₄ +
        R₅ * stepsize2BarEta LB τ μ ε αMax ^ (θ - μ) +
        R₆ * stepsize2BarEta LB τ μ ε αMax ^ (β - μ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ht1 : 0 ≤ LB ^ 2 * stepsize2BarEta LB τ μ ε αMax ^ (2 - μ) * R₄ := by positivity
    have ht2 : 0 ≤ R₅ * stepsize2BarEta LB τ μ ε αMax ^ (θ - μ) := by positivity
    have ht3 : 0 ≤ R₆ * stepsize2BarEta LB τ μ ε αMax ^ (β - μ) := by positivity
    linarith
  have hdiv : ε ^ (2 - μ) * αMin / ((2 : ℝ) ^ (3 - μ) *
      (R₁ + LB ^ 2 * stepsize2BarEta LB τ μ ε αMax ^ (2 - μ) * R₄ +
        R₅ * stepsize2BarEta LB τ μ ε αMax ^ (θ - μ) +
        R₆ * stepsize2BarEta LB τ μ ε αMax ^ (β - μ))) ≤
      (αMin / ((2 : ℝ) ^ (3 - μ) * R₁)) * ε ^ (2 - μ) := by
    calc ε ^ (2 - μ) * αMin / _
        ≤ ε ^ (2 - μ) * αMin / ((2 : ℝ) ^ (3 - μ) * R₁) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (αMin / ((2 : ℝ) ^ (3 - μ) * R₁)) * ε ^ (2 - μ) := by ring
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / μ)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hε.le,
    show (2 - μ) * (1 / μ) = (2 - μ) / μ by ring] at hrpow
  rw [stepsize2MinBound_def]
  exact ((min_le_left _ _).trans (min_le_right _ _)).trans
    (by rwa [stepsize2MinBound2_def])

section ProperIterationComplexity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- Existence of $\epsilon$-independent envelope bounds $(R_1, \dots, R_6)$ on the compact ball
intersection $\overline{B}(\bar{z}, \|x_0 - \bar{z}\|) \cap \mathrm{dom}(C)$ in a proper real
inner product space. -/
theorem exists_stepsize2_ball_envelope_bounds {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (zBar : H)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C) :
    ∃ R₁ R₂ R₃ R₄ R₅ R₆ : ℝ,
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧ 0 ≤ R₃ ∧ 0 < R₄ ∧ 0 ≤ R₅ ∧ 0 ≤ R₆ ∧
      ∀ x ∈ Metric.closedBall zBar ‖x₀ - zBar‖ ∩ effectiveDomain C,
        a x ≤ R₁ ∧ b x * afbfDirBound A B ζ τ x ^ (θ - 2) ≤ R₂ ∧
          c x * afbfDirBound A B ζ τ x ^ (β - 2) ≤ R₃ ∧
          afbfDirBound A B ζ τ x ^ (2 - μ) ≤ R₄ ∧
          b x * afbfDirBound A B ζ τ x ^ (θ - μ) ≤ R₅ ∧
          c x * afbfDirBound A B ζ τ x ^ (β - μ) ≤ R₆ := by
  set D := Metric.closedBall zBar ‖x₀ - zBar‖ ∩ effectiveDomain C
  have hD_ne : D.Nonempty :=
    ⟨x₀, by simp only [Metric.mem_closedBall, dist_eq_norm, le_refl], hx₀⟩
  have hD_comp : IsCompact D :=
    (isCompact_closedBall zBar ‖x₀ - zBar‖).inter_right hBase.dom_closed
  have hd_cont : ContinuousOn (afbfDirBound A B ζ τ) D :=
    hBase.continuousOn_afbfDirBound.mono Set.inter_subset_right
  have hd_rpow : ∀ p : ℝ, ContinuousOn (fun x ↦ afbfDirBound A B ζ τ x ^ p) D :=
    fun p ↦ hd_cont.rpow_const fun x _ ↦ Or.inl (hBase.afbfDirBound_pos x).ne'
  obtain ⟨m₁, _, hm₁⟩ :=
    hD_comp.exists_isMaxOn hD_ne hBase.gen_lipschitz_A.continuous_a.continuousOn
  obtain ⟨m₂, _, hm₂⟩ := hD_comp.exists_isMaxOn hD_ne
    (hBase.gen_lipschitz_A.continuous_b.continuousOn.mul (hd_rpow (θ - 2)))
  obtain ⟨m₃, _, hm₃⟩ := hD_comp.exists_isMaxOn hD_ne
    (hBase.gen_lipschitz_A.continuous_c.continuousOn.mul (hd_rpow (β - 2)))
  obtain ⟨m₄, _, hm₄⟩ := hD_comp.exists_isMaxOn hD_ne (hd_rpow (2 - μ))
  obtain ⟨m₅, _, hm₅⟩ := hD_comp.exists_isMaxOn hD_ne
    (hBase.gen_lipschitz_A.continuous_b.continuousOn.mul (hd_rpow (θ - μ)))
  obtain ⟨m₆, _, hm₆⟩ := hD_comp.exists_isMaxOn hD_ne
    (hBase.gen_lipschitz_A.continuous_c.continuousOn.mul (hd_rpow (β - μ)))
  refine ⟨a m₁, b m₂ * afbfDirBound A B ζ τ m₂ ^ (θ - 2),
    c m₃ * afbfDirBound A B ζ τ m₃ ^ (β - 2), afbfDirBound A B ζ τ m₄ ^ (2 - μ),
    b m₅ * afbfDirBound A B ζ τ m₅ ^ (θ - μ), c m₆ * afbfDirBound A B ζ τ m₆ ^ (β - μ),
    hBase.gen_lipschitz_A.a_nonneg m₁,
    mul_nonneg (hBase.gen_lipschitz_A.b_nonneg m₂)
      (Real.rpow_nonneg (hBase.afbfDirBound_pos m₂).le _),
    mul_nonneg (hBase.gen_lipschitz_A.c_nonneg m₃)
      (Real.rpow_nonneg (hBase.afbfDirBound_pos m₃).le _),
    Real.rpow_pos_of_pos (hBase.afbfDirBound_pos m₄) _,
    mul_nonneg (hBase.gen_lipschitz_A.b_nonneg m₅)
      (Real.rpow_nonneg (hBase.afbfDirBound_pos m₅).le _),
    mul_nonneg (hBase.gen_lipschitz_A.c_nonneg m₆)
      (Real.rpow_nonneg (hBase.afbfDirBound_pos m₆).le _),
    fun x hx ↦ ⟨hm₁ hx, hm₂ hx, hm₃ hx, hm₄ hx, hm₅ hx, hm₆ hx⟩⟩

/-- Uniform $\epsilon$-scaling iteration complexity under the $0$-weak Minty condition on a proper
real inner product space: there exist $\epsilon$-independent envelope constants
$(R_1, \dots, R_6)$ and $C_{\mathrm{scale}} = \mathrm{stepsize2ScalingConst}(\dots) > 0$ such that
for all $\epsilon \in (0, 1)$,
$C_{\mathrm{scale}} \epsilon^{(2 - \mu)/\mu} \le \gamma_{\min}(\epsilon)$ and both the
$\gamma_{\min}(\epsilon)^{-2} \epsilon^{-2}$ and explicit $\epsilon^{-4/\mu}$ iteration-count
bounds ensure an iterate $k < K$ with $u_k \in (A + B + C)(p_k)$ and $\|u_k\| \le \epsilon$. -/
theorem afbfStepsize2_iteration_complexity_of_weakMinty_zero {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} (hαMin : 0 < αMin) (hαLe : αMin ≤ αMax) (hαMax : αMax < 1)
    (hσ : 0 < σ) :
    ∃ R₁ R₂ R₃ R₄ R₅ R₆ : ℝ,
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧ 0 ≤ R₃ ∧ 0 < R₄ ∧ 0 ≤ R₅ ∧ 0 ≤ R₆ ∧
      (let cScale := stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax
      0 < cScale ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        let γMin := stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax
        cScale * ε ^ ((2 - μ) / μ) ≤ γMin ∧
          ∀ {α γ : ℕ → ℝ},
            IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀ →
              ∀ {K : ℕ}, 0 < K →
                (((1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) *
                    ‖x₀ - zBar‖ ^ 2 ≤ (K : ℝ) →
                  ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈
                      threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
                    ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε) ∧
                (((1 + Real.sqrt αMax) ^ 2 / (cScale ^ 2 * (1 - αMax))) *
                    ‖x₀ - zBar‖ ^ 2 * ε ^ (-4 / μ) ≤ (K : ℝ) →
                  ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈
                      threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
                    ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε))) := by
  obtain ⟨R₁, R₂, R₃, R₄, R₅, R₆, hR₁, hR₂, hR₃, hR₄, hR₅, hR₆, hbound⟩ :=
    exists_stepsize2_ball_envelope_bounds hBase zBar hx₀
  have hαMax_pos : 0 < αMax := hαMin.trans_le hαLe
  have hC_pos := stepsize2ScalingConst_pos μ θ β hBase.pos_LB hBase.pos_τ hαMin hαMax_pos hσ
    hR₁ hR₂ hR₃ hR₄ hR₅ hR₆
  refine ⟨R₁, R₂, R₃, R₄, R₅, R₆, hR₁, hR₂, hR₃, hR₄, hR₅, hR₆, hC_pos,
    fun {ε} hε₀ hε₁ ↦ ?_⟩
  have hscale := stepsize2ScalingConst_mul_rpow_le_stepsize2MinBound hBase.pos_LB hBase.pos_τ
    hαMin hαMax_pos hσ hR₁ hR₂ hR₃ hR₄ hR₅ hR₆ hBase.pos_μ hμ₂ hBase.two_le_θ hBase.two_le_β
    hε₀ hε₁
  refine ⟨hscale, fun {α γ} hstep {K} hK ↦ ?_⟩
  have hmain := (afbfStepsize2_iteration_complexity_of_weakMinty_zero_of_bounds
    hBase hμ₂ hwm hzBar hx₀ hstep hbound).2 hK
  refine ⟨hmain, fun hK_pow ↦ hmain ?_⟩
  exact (complexity_bound_le_rpow_neg_four_div hC_pos hBase.pos_μ hε₀ hαMax hscale
    (sq_nonneg _)).trans hK_pow

/-- Uniform $\epsilon$-scaling iteration complexity under set-valued pseudo-monotonicity
(`IsAFBFStandingSplitting`) on a proper real inner product space, establishing both the
$\gamma_{\min}(\epsilon) \ge C_{\mathrm{scale}} \epsilon^{(2 - \mu)/\mu}$ stepsize scaling and
$\mathcal{O}(\epsilon^{-4/\mu})$ iteration complexity uniformly over all $\epsilon \in (0, 1)$. -/
theorem afbfStepsize2_iteration_complexity {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hStand : IsAFBFStandingSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} (hαMin : 0 < αMin) (hαLe : αMin ≤ αMax) (hαMax : αMax < 1)
    (hσ : 0 < σ) :
    ∃ R₁ R₂ R₃ R₄ R₅ R₆ : ℝ,
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧ 0 ≤ R₃ ∧ 0 < R₄ ∧ 0 ≤ R₅ ∧ 0 ≤ R₆ ∧
      (let cScale := stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax
      0 < cScale ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        let γMin := stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax
        cScale * ε ^ ((2 - μ) / μ) ≤ γMin ∧
          ∀ {α γ : ℕ → ℝ},
            IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀ →
              ∀ {K : ℕ}, 0 < K →
                (((1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) *
                    ‖x₀ - zBar‖ ^ 2 ≤ (K : ℝ) →
                  ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈
                      threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
                    ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε) ∧
                (((1 + Real.sqrt αMax) ^ 2 / (cScale ^ 2 * (1 - αMax))) *
                    ‖x₀ - zBar‖ ^ 2 * ε ^ (-4 / μ) ≤ (K : ℝ) →
                  ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈
                      threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
                    ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε))) :=
  afbfStepsize2_iteration_complexity_of_weakMinty_zero hStand.toIsAFBFBaseSplitting hμ₂
    hStand.satisfiesWeakMintyOn_zero hzBar hx₀ hαMin hαLe hαMax hσ

/-- When $x_0 \ne \bar{z}$, both uniform $\epsilon$-scaling iteration-complexity bounds hold for
every `K : ℕ` without a separate `0 < K` hypothesis, because the iteration-count lower bound is
strictly positive. -/
theorem afbfStepsize2_iteration_complexity_of_ne {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hStand : IsAFBFStandingSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    (hne : x₀ ≠ zBar) {αMin αMax σ : ℝ} (hαMin : 0 < αMin) (hαLe : αMin ≤ αMax)
    (hαMax : αMax < 1) (hσ : 0 < σ) :
    ∃ R₁ R₂ R₃ R₄ R₅ R₆ : ℝ,
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧ 0 ≤ R₃ ∧ 0 < R₄ ∧ 0 ≤ R₅ ∧ 0 ≤ R₆ ∧
      (let cScale := stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax
      0 < cScale ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        let γMin := stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax
        cScale * ε ^ ((2 - μ) / μ) ≤ γMin ∧
          ∀ {α γ : ℕ → ℝ},
            IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀ →
              ∀ {K : ℕ},
                (((1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) *
                    ‖x₀ - zBar‖ ^ 2 ≤ (K : ℝ) →
                  ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈
                      threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
                    ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε) ∧
                (((1 + Real.sqrt αMax) ^ 2 / (cScale ^ 2 * (1 - αMax))) *
                    ‖x₀ - zBar‖ ^ 2 * ε ^ (-4 / μ) ≤ (K : ℝ) →
                  ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈
                      threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
                    ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε))) := by
  obtain ⟨R₁, R₂, R₃, R₄, R₅, R₆, hR₁, hR₂, hR₃, hR₄, hR₅, hR₆, hcScale_pos, hfor⟩ :=
    afbfStepsize2_iteration_complexity hStand hμ₂ hzBar hx₀ hαMin hαLe hαMax hσ
  refine ⟨R₁, R₂, R₃, R₄, R₅, R₆, hR₁, hR₂, hR₃, hR₄, hR₅, hR₆, hcScale_pos,
    fun {ε} hε₀ hε₁ ↦ ?_⟩
  obtain ⟨hscale, hstep_for⟩ := hfor hε₀ hε₁
  refine ⟨hscale, fun {α γ} hstep {K} ↦ ?_⟩
  have h1m : 0 < 1 - αMax := sub_pos.mpr hαMax
  have hd_pos : 0 < ‖x₀ - zBar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hγMin_pos :
      0 < stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax :=
    stepsize2MinBound_pos hStand.pos_LB hStand.pos_τ hαMin (hαMin.trans_le hαLe) hσ
      hR₁ hR₂ hR₃ hR₄ hR₅ hR₆ hε₀
  refine ⟨fun hK ↦ ?_, fun hK ↦ ?_⟩
  · have hlhs : 0 < (1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 /
        (stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax ^ 2 * (1 - αMax))) *
        ‖x₀ - zBar‖ ^ 2 := by positivity
    exact (hstep_for hstep (Nat.cast_pos.mp (hlhs.trans_le hK))).1 hK
  · have hlhs : 0 < ((1 + Real.sqrt αMax) ^ 2 /
        (stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax ^ 2 *
          (1 - αMax))) * ‖x₀ - zBar‖ ^ 2 * ε ^ (-4 / μ) := by positivity
    exact (hstep_for hstep (Nat.cast_pos.mp (hlhs.trans_le hK))).2 hK

end ProperIterationComplexity

/-- Specialization of uniform $\epsilon$-scaling iteration complexity under
`IsAFBFStandingSplitting` and `IsStepsizeChoice2` ($\mu \in (0, 2)$) to finite-dimensional
Euclidean space `EuclideanSpace ℝ (Fin n)`. -/
theorem afbfStepsize2_iteration_complexity_euclideanSpace {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} {LB ζ τ μ θ β : ℝ}
    {a b c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hStand : IsAFBFStandingSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {zBar x₀ : EuclideanSpace ℝ (Fin n)} (hzBar : zBar ∈ zeroSet (threeOpSum A B C))
    (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} (hαMin : 0 < αMin)
    (hαLe : αMin ≤ αMax) (hαMax : αMax < 1) (hσ : 0 < σ) :
    ∃ R₁ R₂ R₃ R₄ R₅ R₆ : ℝ,
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧ 0 ≤ R₃ ∧ 0 < R₄ ∧ 0 ≤ R₅ ∧ 0 ≤ R₆ ∧
      (let cScale := stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax
      0 < cScale ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        let γMin := stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax
        cScale * ε ^ ((2 - μ) / μ) ≤ γMin ∧
          ∀ {α γ : ℕ → ℝ},
            IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀ →
              ∀ {K : ℕ}, 0 < K →
                (((1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) *
                    ‖x₀ - zBar‖ ^ 2 ≤ (K : ℝ) →
                  ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈
                      threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
                    ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε) ∧
                (((1 + Real.sqrt αMax) ^ 2 / (cScale ^ 2 * (1 - αMax))) *
                    ‖x₀ - zBar‖ ^ 2 * ε ^ (-4 / μ) ≤ (K : ℝ) →
                  ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈
                      threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
                    ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε))) :=
  afbfStepsize2_iteration_complexity hStand hμ₂ hzBar hx₀ hαMin hαLe hαMax hσ

/-- Specialization of `afbfStepsize2_iteration_complexity_of_ne` ($x_0 \ne \bar{z}$) to
`EuclideanSpace ℝ (Fin n)`, discharging `0 < K` automatically. -/
theorem afbfStepsize2_iteration_complexity_euclideanSpace_of_ne {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} {LB ζ τ μ θ β : ℝ}
    {a b c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hStand : IsAFBFStandingSplitting A B C LB ζ τ μ θ β a b c) (hμ₂ : μ < 2)
    {zBar x₀ : EuclideanSpace ℝ (Fin n)} (hzBar : zBar ∈ zeroSet (threeOpSum A B C))
    (hx₀ : x₀ ∈ effectiveDomain C) (hne : x₀ ≠ zBar) {αMin αMax σ : ℝ} (hαMin : 0 < αMin)
    (hαLe : αMin ≤ αMax) (hαMax : αMax < 1) (hσ : 0 < σ) :
    ∃ R₁ R₂ R₃ R₄ R₅ R₆ : ℝ,
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧ 0 ≤ R₃ ∧ 0 < R₄ ∧ 0 ≤ R₅ ∧ 0 ≤ R₆ ∧
      (let cScale := stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax
      0 < cScale ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        let γMin := stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax
        cScale * ε ^ ((2 - μ) / μ) ≤ γMin ∧
          ∀ {α γ : ℕ → ℝ},
            IsStepsizeChoice2 A B C LB ζ τ μ θ β a b c ε αMin αMax σ α γ x₀ →
              ∀ {K : ℕ},
                (((1 / ε ^ 2) * ((1 + Real.sqrt αMax) ^ 2 / (γMin ^ 2 * (1 - αMax))) *
                    ‖x₀ - zBar‖ ^ 2 ≤ (K : ℝ) →
                  ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈
                      threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
                    ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε) ∧
                (((1 + Real.sqrt αMax) ^ 2 / (cScale ^ 2 * (1 - αMax))) *
                    ‖x₀ - zBar‖ ^ 2 * ε ^ (-4 / μ) ≤ (K : ℝ) →
                  ∃ k < K, afbfResidualSeq A B C γ x₀ k ∈
                      threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
                    ‖afbfResidualSeq A B C γ x₀ k‖ ≤ ε))) :=
  afbfStepsize2_iteration_complexity_of_ne hStand hμ₂ hzBar hx₀ hne hαMin hαLe hαMax hσ

/-! ### Non-Vacuity Witness for $\mu = 1 \in (0, 2)$ -/

section NonVacuity

private lemma sq_sub_sqrt_le_abs_sub {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (Real.sqrt s - Real.sqrt t) ^ 2 ≤ |s - t| := by
  have hord : ∀ {u v : ℝ}, 0 ≤ v → v ≤ u → (Real.sqrt u - Real.sqrt v) ^ 2 ≤ u - v := by
    intro u v hv huv
    have hu : 0 ≤ u := hv.trans huv
    have hle : Real.sqrt v ≤ Real.sqrt u := Real.sqrt_le_sqrt huv
    nlinarith [mul_nonneg (Real.sqrt_nonneg v) (sub_nonneg.mpr hle),
      Real.sq_sqrt hu, Real.sq_sqrt hv]
  rcases le_total t s with hts | hst
  · exact (hord ht hts).trans (le_abs_self _)
  · rw [show (Real.sqrt s - Real.sqrt t) ^ 2 = (Real.sqrt t - Real.sqrt s) ^ 2 by ring,
      abs_sub_comm]
    exact (hord hs hst).trans (le_abs_self _)

private lemma fin1_euclidean_norm_eq (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Concrete $1/2$-Hölder ($\mu = 1 \in (0, 2)$) non-vacuity witness on
`EuclideanSpace ℝ (Fin 1)`: with $D = \overline{B}(e / 2, 1 / 2) = [0, 1]$, $A(x)_0 = \sqrt{x_0}$,
$B = \mathrm{id}$, $C = N_D$, $\bar{z} = 0$, $x_0 = e \ne \bar{z}$, and exact adaptive stepsize
$\gamma_k = \bar{\gamma}_k$, all hypotheses of `IsAFBFStandingSplitting` with $\mu = 1 < 2$ and
`IsStepsizeChoice2` are jointly satisfied and produce a finite-horizon $\epsilon$-approximate
solution. -/
theorem exists_nontrivial_isStepsizeChoice2_holder :
    ∃ (A B : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (C : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (zBar x₀ : EuclideanSpace ℝ (Fin 1)) (α γ : ℕ → ℝ) (K k : ℕ),
      IsAFBFStandingSplitting A B C 1 1 1 1 2 2 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      zBar ∈ zeroSet (threeOpSum A B C) ∧
      x₀ ∈ effectiveDomain C ∧
      x₀ ≠ zBar ∧
      IsStepsizeChoice2 A B C 1 1 1 1 2 2 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (1 / 2) (1 / 2) (1 / 2) 1 α γ x₀ ∧
      k < K ∧
      afbfResidualSeq A B C γ x₀ k ∈ threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
      ‖afbfResidualSeq A B C γ x₀ k‖ ≤ 1 / 2 := by
  let E := EuclideanSpace ℝ (Fin 1)
  let e : E := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let center : E := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  let D : Set E := Metric.closedBall center (1 / 2)
  let A : E → E := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sqrt (x.ofLp 0))
  let B : E → E := id
  let C : E → Set E := VariationalAnalysis.convexNormalCone D
  have hD_ne : D.Nonempty := ⟨center, Metric.mem_closedBall_self (by norm_num)⟩
  have hD_closed : IsClosed D := Metric.isClosed_closedBall
  have hD_conv : Convex ℝ D := convex_closedBall center (1 / 2)
  have hdom : effectiveDomain C = D := effectiveDomain_convexNormalCone D
  have hC_max : IsMaximalMonotone C := isMaximalMonotone_convexNormalCone hD_ne hD_closed hD_conv
  have hA_cont : Continuous A :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ ↦ Real.continuous_sqrt.comp
        ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)))
  have hA_gen : IsGeneralizedLipschitzOn (effectiveDomain C) A
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) 1 2 2 := by
    have hz_nonneg : ∀ z ∈ effectiveDomain C, 0 ≤ z.ofLp 0 := by
      intro z hz
      rw [hdom, Metric.mem_closedBall, dist_eq_norm, fin1_euclidean_norm_eq] at hz
      change |z.ofLp 0 - 1 / 2| ≤ 1 / 2 at hz
      linarith [(abs_le.mp hz).1]
    rw [isGeneralizedLipschitzOn_iff]; refine ⟨continuous_const, continuous_const, continuous_const,
      fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    have hnA : ‖A z₁ - A z₂‖ = |Real.sqrt (z₁.ofLp 0) - Real.sqrt (z₂.ofLp 0)| :=
      fin1_euclidean_norm_eq (A z₁ - A z₂)
    have hnz : ‖z₁ - z₂‖ = |z₁.ofLp 0 - z₂.ofLp 0| := fin1_euclidean_norm_eq (z₁ - z₂)
    rw [hnA, sq_abs, Real.rpow_one, hnz]
    linarith [sq_sub_sqrt_le_abs_sub (hz_nonneg z₁ hz₁) (hz_nonneg z₂ hz₂)]
  have hA_mono : IsMonotoneOperator A := by
    rw [isMonotoneOperator_iff]; intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial]
    change 0 ≤ (x.ofLp 0 - y.ofLp 0) * (Real.sqrt (x.ofLp 0) - Real.sqrt (y.ofLp 0))
    rcases le_total (y.ofLp 0) (x.ofLp 0) with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hyx)
        (sub_nonpos.mpr (Real.sqrt_le_sqrt hyx))
  have hB_mono : IsMonotoneOperator B := by
    rw [isMonotoneOperator_iff]; intro x y; simp only [B, id_eq]; exact real_inner_self_nonneg
  have hbase : IsAFBFBaseSplitting A B C 1 1 1 1 2 2 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) :=
    { dom_nonempty := hdom ▸ hD_ne, dom_closed := hdom ▸ hD_closed, dom_convex := hdom ▸ hD_conv
      maximalMonotone_C := hC_max, continuousOn_A := hA_cont.continuousOn, pos_LB := zero_lt_one
      lipschitz_B := fun _ _ _ _ ↦ by simp only [B, id_eq, one_mul, le_refl]
      pos_ζ := zero_lt_one, pos_τ := zero_lt_one
      resolvent_growth := hasResolventProjGrowth_convexNormalCone hD_ne hD_closed hD_conv
        le_rfl zero_le_one
      pos_μ := zero_lt_one, μ_le_two := by norm_num, two_le_θ := le_rfl, two_le_β := le_rfl
      gen_lipschitz_A := hA_gen }
  have hstand : IsAFBFStandingSplitting A B C 1 1 1 1 2 2 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) :=
    { toIsAFBFBaseSplitting := hbase
      pseudoMonotone_sum :=
        isSetPseudoMonotone_threeOpSum_of_isSetMonotone hA_mono hB_mono hC_max.isSetMonotone }
  have h0_mem : (0 : E) ∈ D := by
    rw [Metric.mem_closedBall, dist_eq_norm, fin1_euclidean_norm_eq]
    change |(0 : ℝ) - 1 / 2| ≤ 1 / 2
    norm_num
  have hzBar : (0 : E) ∈ zeroSet (threeOpSum A B C) := by
    rw [mem_zeroSet_threeOpSum_iff]
    have hA0 : A 0 = 0 := by ext i; simp [A]
    rw [hA0, show B 0 = 0 from rfl, add_zero, neg_zero]
    exact VariationalAnalysis.zero_mem_convexNormalCone h0_mem
  have he_mem : e ∈ effectiveDomain C := by
    rw [hdom, Metric.mem_closedBall, dist_eq_norm, fin1_euclidean_norm_eq]
    change |(1 : ℝ) - 1 / 2| ≤ 1 / 2
    norm_num
  have he_ne : e ≠ (0 : E) := fun h ↦ by
    have := congrArg (fun v : E ↦ v.ofLp 0) h; simp [e] at this
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let γ : ℕ → ℝ := afbfAdaptiveGamma A B C
    (fun k x ↦ afbfBarGamma2 A B 1 1 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) 1 2 2 (1 / 2)
      (α k) x) e
  have hstep : IsStepsizeChoice2 A B C 1 1 1 1 2 2 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (1 / 2) (1 / 2) (1 / 2) 1 α γ e :=
    isStepsizeChoice2_exact A B C 1 1 1 1 2 2 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num) zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) e
  obtain ⟨R₁, R₂, R₃, R₄, R₅, R₆, _, _, _, _, _, _, _, hcomp⟩ :=
    afbfStepsize2_iteration_complexity_euclideanSpace hstand (by norm_num) hzBar he_mem
      (αMin := 1 / 2) (αMax := 1 / 2) (σ := 1) (by norm_num) le_rfl (by norm_num) zero_lt_one
  obtain ⟨_, hfor_γ⟩ := hcomp (ε := 1 / 2) (by norm_num) (by norm_num)
  set Bnd := ((1 + Real.sqrt (1 / 2)) ^ 2 /
    (stepsize2ScalingConst 1 1 (1 / 2) 1 R₁ R₂ R₃ R₄ R₅ R₆ 1 2 2 (1 / 2) ^ 2 * (1 - 1 / 2))) *
    ‖e - (0 : E)‖ ^ 2 * (1 / 2 : ℝ) ^ (-4 / (1 : ℝ))
  let K : ℕ := Nat.ceil Bnd + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : Bnd ≤ (K : ℝ) :=
    (Nat.le_ceil Bnd).trans (by exact_mod_cast Nat.le_succ (Nat.ceil Bnd))
  obtain ⟨k, hkK, hu_mem, hu_le⟩ := (hfor_γ hstep hK_pos).2 hK_ge
  exact ⟨A, B, C, 0, e, α, γ, K, k, hstand, hzBar, he_mem, he_ne, hstep, hkK, hu_mem, hu_le⟩

/-- Boundary witness on `EuclideanSpace ℝ (Fin 1)` showing why `0 < K` is required in Theorem 4
whenever $x_0 = \bar{z}$ is not excluded: with $A = 0$, $B = \mathrm{id}$, $C = \{0\}$,
$x_0 = \bar{z} = 0$, and $K = 0$, all standing splitting and `IsStepsizeChoice2` hypotheses hold
for $\mu = 1 \in (0, 2)$ and every stepsize lower bound $\gamma_{\min} > 0$ gives
$\mathrm{RHS} = 0 \le (K : \mathbb{R})$, yet `{k : ℕ | k < 0}` is empty. -/
theorem stepsize2_zero_iterations_boundary_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let A : E → E := 0
    let B : E → E := id
    let C : E → Set E := ofFun 0
    let a : E → ℝ := fun _ ↦ 0
    let b : E → ℝ := fun _ ↦ 0
    let c : E → ℝ := fun _ ↦ 0
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let x₀ : E := 0
    let γ : ℕ → ℝ := afbfAdaptiveGamma A B C
      (fun k x ↦ afbfBarGamma2 A B 1 1 1 a b c 1 2 2 (1 / 2) (α k) x) x₀
    IsAFBFStandingSplitting A B C 1 1 1 1 2 2 a b c ∧
      x₀ ∈ zeroSet (threeOpSum A B C) ∧
      x₀ ∈ effectiveDomain C ∧
      IsStepsizeChoice2 A B C 1 1 1 1 2 2 a b c (1 / 2) (1 / 2) (1 / 2) 1 α γ x₀ ∧
      (∀ γMin : ℝ,
        (1 / (1 / 2 : ℝ) ^ 2) * ((1 + Real.sqrt (1 / 2)) ^ 2 / (γMin ^ 2 * (1 - 1 / 2))) *
          ‖x₀ - x₀‖ ^ 2 ≤ ((0 : ℕ) : ℝ)) ∧
      ¬ ∃ k < (0 : ℕ), afbfResidualSeq A B C γ x₀ k ∈
          threeOpSum A B C (afbfPSeq A B C γ x₀ k) ∧
        ‖afbfResidualSeq A B C γ x₀ k‖ ≤ 1 / 2 := by
  intro E A B C a b c α x₀ γ
  have hC_max : IsMaximalMonotone C := isMaximalMonotone_zero
  have hdom : effectiveDomain C = Set.univ := effectiveDomain_ofFun 0
  have hres : HasResolventProjGrowth C 1 1 := by
    rw [hasResolventProjGrowth_iff]; intro u w t ht_pos
    set q := Metric.nearestPointProj (effectiveDomain C) w
    have hres_eq : resolvent C t (q - t • u) = q - t • u := by
      symm; rw [hC_max.eq_resolvent_iff ht_pos]; simp only [C, mem_ofFun_iff, Pi.zero_apply]
      exact ⟨0, rfl, by rw [smul_zero, add_zero]⟩
    rw [hres_eq, sub_sub_self, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg u]) ht_pos.le
  have hbase : IsAFBFBaseSplitting A B C 1 1 1 1 2 2 a b c :=
    { dom_nonempty := by rw [hdom]; exact Set.univ_nonempty
      dom_closed := by rw [hdom]; exact isClosed_univ
      dom_convex := by rw [hdom]; exact convex_univ
      maximalMonotone_C := hC_max, continuousOn_A := continuous_const.continuousOn
      pos_LB := zero_lt_one
      lipschitz_B := fun _ _ _ _ ↦ by simp only [B, id_eq, one_mul, le_refl]
      pos_ζ := zero_lt_one, pos_τ := zero_lt_one, resolvent_growth := hres
      pos_μ := zero_lt_one, μ_le_two := by norm_num, two_le_θ := le_rfl, two_le_β := le_rfl
      gen_lipschitz_A := by
        rw [isGeneralizedLipschitzOn_iff]; refine ⟨continuous_const, continuous_const,
          continuous_const, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ _ _ ↦ ?_⟩
        simp only [A, Pi.zero_apply, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, a, b, c, zero_mul, add_zero, le_refl] }
  have hstand : IsAFBFStandingSplitting A B C 1 1 1 1 2 2 a b c :=
    { toIsAFBFBaseSplitting := hbase
      pseudoMonotone_sum := isSetPseudoMonotone_threeOpSum_of_isSetMonotone
        (fun _ _ ↦ by simp [A]) (fun _ _ ↦ by simp only [B, id_eq]; exact real_inner_self_nonneg)
        hC_max.isSetMonotone }
  have hz : x₀ ∈ zeroSet (threeOpSum A B C) := by
    rw [mem_zeroSet_threeOpSum_iff]
    simp only [A, B, C, x₀, Pi.zero_apply, id_eq, add_zero, neg_zero, mem_ofFun_iff]
  have hstep : IsStepsizeChoice2 A B C 1 1 1 1 2 2 a b c (1 / 2) (1 / 2) (1 / 2) 1 α γ x₀ :=
    isStepsizeChoice2_exact A B C 1 1 1 1 2 2 a b c (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num) zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) x₀
  refine ⟨hstand, hz, by rw [hdom]; trivial, hstep, ?_, ?_⟩
  · intro γMin; simp
  · rintro ⟨k, hk, _⟩; exact Nat.not_lt_zero k hk

end NonVacuity

end Papers.arxiv_2503_01070
