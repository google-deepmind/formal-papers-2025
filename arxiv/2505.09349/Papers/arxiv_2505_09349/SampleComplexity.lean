/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilnura Usmanova and Kfir Yehuda Levy, "Safe Primal-Dual Optimization with a Single Smooth
Constraint", arXiv:2505.09349v1, https://arxiv.org/abs/2505.09349. Original paper copyright
(c) 2025 Ilnura Usmanova and Kfir Yehuda Levy, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_09349.Defs
public import Papers.arxiv_2505_09349.DualProperties
public import Papers.arxiv_2505_09349.NonConvexRegularized
public import Papers.arxiv_2505_09349.SCSAConvergence
public import Papers.arxiv_2505_09349.SCSASafety
public import Papers.arxiv_2505_09349.SafeInit
public import Papers.arxiv_2505_09349.SafetySet

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sample Complexity of SCSA and the General Smooth Convex Case

Internal projected stochastic gradient descent (SGD) on closed safety balls via
`TauCeti.projClosedBall`, total oracle sample complexity of the Strongly-Convex Safe Algorithm
(SCSA), and the quadratic regularization reduction (Algorithm 2) for general smooth convex
problems on arbitrary complete real inner product spaces `E`, all proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2505_09349.projSGDStep`, `Papers.arxiv_2505_09349.projSGDAvg`,
  `Papers.arxiv_2505_09349.mem_closedBall_projSGDStep`,
  `Papers.arxiv_2505_09349.mem_closedBall_projSGDAvg`: projected SGD step onto a closed ball
  `closedBall c r` via `TauCeti.projClosedBall` and linear-weighted iterate average.
* `Papers.arxiv_2505_09349.projSGD_step_dist_sq_le`,
  `Papers.arxiv_2505_09349.projSGD_expected_subopt_le`,
  `Papers.arxiv_2505_09349.projSGD_high_prob_subopt_le`,
  `Papers.arxiv_2505_09349.second_moment_le_add_sq`: deterministic one-step contraction,
  `O(G^2 / (μ * N))` expected suboptimality bound, Markov high-probability bound, and
  gradient-plus-noise second-moment bound `L^2 + σHat^2 ≤ (L + σHat)^2`.
* `Papers.arxiv_2505_09349.scsa_ucb_accuracy_lower_bound`,
  `Papers.arxiv_2505_09349.scsa_projSGD_per_round_calls_le`,
  `Papers.arxiv_2505_09349.scsa_projSGD_round_guarantee`,
  `Papers.arxiv_2505_09349.scsa_total_oracle_calls_le`,
  `Papers.arxiv_2505_09349.scsa_sgd_sample_complexity_le`: per-iteration UCB and projected-SGD
  sample bounds wired directly to `projSGD_high_prob_subopt_le`, `second_moment_le_add_sq`, and
  `scsa_deterministic_iter_bound` for the repaired Corollary 14 complexity.
* `Papers.arxiv_2505_09349.strongConvexOn_regFun_of_convexOn`,
  `Papers.arxiv_2505_09349.convex_reg_subopt_transfer`,
  `Papers.arxiv_2505_09349.convex_scsa_prob_safety_and_convergence`,
  `Papers.arxiv_2505_09349.convex_scsa_sample_complexity_O_eps_pow_five`: Algorithm 2
  regularization (`μ_f = ε / R^2`), `ε`-suboptimality, outer-iteration, and high-probability
  safety transfer, and the end-to-end wired `\tilde O(1 / ε^5)` total sample complexity bound.
* `Papers.arxiv_2505_09349.sample_complexity_planar_witness`,
  `Papers.arxiv_2505_09349.convex_scsa_prob_safety_and_convergence_noisy_witness`: concrete
  deterministic and Gaussian-noise non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` for
  genuinely non-strongly-convex smooth convex problems.

## Source correspondence

From `Ilnura Usmanova and Kfir Yehuda Levy, Safe Primal-Dual Optimization with a Single Smooth`
`Constraint, arXiv:2505.09349v1`:

* Corollary 14 (`main.tex:1244-1262`, Appendix proof `main.tex:2238`):
  `Papers.arxiv_2505_09349.projSGD_expected_subopt_le`,
  `Papers.arxiv_2505_09349.projSGD_high_prob_subopt_le`,
  `Papers.arxiv_2505_09349.scsa_ucb_accuracy_lower_bound`,
  `Papers.arxiv_2505_09349.scsa_projSGD_per_round_calls_le`,
  `Papers.arxiv_2505_09349.scsa_projSGD_round_guarantee`,
  `Papers.arxiv_2505_09349.scsa_total_oracle_calls_le`,
  `Papers.arxiv_2505_09349.scsa_sgd_sample_complexity_le`.
* Algorithm 2 (`main.tex:1282-1297`) and Theorem 15 (`main.tex:1299-1306`, proof `main.tex:2218`):
  `Papers.arxiv_2505_09349.strongConvexOn_regFun_of_convexOn`,
  `Papers.arxiv_2505_09349.convex_reg_subopt_transfer`,
  `Papers.arxiv_2505_09349.convex_scsa_prob_safety_and_convergence`,
  `Papers.arxiv_2505_09349.convex_scsa_sample_complexity_O_eps_pow_five`.

## Implementation notes

* Corollary 14 (`main.tex:1261`) writes the per-round SGD budget as
  $O((L + \hat\sigma)^2 / (\mu_f \varepsilon^2))$, omitting one factor of $1 / \mu_f$ from
  $O(G^2 / (\mu_f \eta_t))$ at $\eta_t = \Theta(\mu_f \varepsilon^2 / L_g^2)$, which in turn yields
  $\tilde O(1 / \varepsilon^5)$ rather than $O(1 / \varepsilon^4)$ in Theorem 15
  (`main.tex:1303, 2224`) when $\mu_f = \varepsilon / R^2$. See `README.md`
  (`#formalization-notes`, §8) and
  `Papers.arxiv_2505_09349.erratum_sgd_sample_complexity_mu_sq_and_convex_eps_five`.
* The proof text at `main.tex:2222` writes "$\varepsilon$-strongly-convex" for the regularized
  objective with $\mu_f = \varepsilon / R^2$ (while `main.tex:2224` uses $\mu_f$ explicitly), which
  `strongConvexOn_regFun_of_convexOn` states with the exact modulus $\mu_f$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2505_09349

/-! ### Projected SGD on closed safety balls -/

section ProjectedSGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step of projected stochastic gradient descent onto the closed ball `closedBall c r` via
`TauCeti.projClosedBall`. -/
def projSGDStep (c : E) (r γ : ℝ) (x gHat : E) : E :=
  TauCeti.projClosedBall c r (x - γ • gHat)

/-- Definitional formula for `Papers.arxiv_2505_09349.projSGDStep`. -/
theorem projSGDStep_def (c : E) (r γ : ℝ) (x gHat : E) :
    projSGDStep c r γ x gHat = TauCeti.projClosedBall c r (x - γ • gHat) := by
  rw [projSGDStep]

/-- Evaluation simplification for `Papers.arxiv_2505_09349.projSGDStep`. -/
@[simp, grind =]
theorem projSGDStep_apply (c : E) (r γ : ℝ) (x gHat : E) :
    projSGDStep c r γ x gHat = TauCeti.projClosedBall c r (x - γ • gHat) := by
  rw [projSGDStep]

/-- Every projected SGD iterate stays in `closedBall c r` whenever `0 ≤ r`. -/
theorem mem_closedBall_projSGDStep {c : E} {r : ℝ} (hr : 0 ≤ r) (γ : ℝ) (x gHat : E) :
    projSGDStep c r γ x gHat ∈ closedBall c r :=
  TauCeti.mem_closedBall_projClosedBall hr _

/-- Linear-weighted iterate average `2 / (N * (N + 1)) • ∑_{k < N} (k + 1) • x k` used by
projected SGD for strongly convex objectives. -/
def projSGDAvg (x : ℕ → E) (N : ℕ) : E :=
  (2 / ((N : ℝ) * ((N : ℝ) + 1))) • ∑ k ∈ Finset.range N, ((k : ℝ) + 1) • x k

/-- Definitional formula for `Papers.arxiv_2505_09349.projSGDAvg`. -/
theorem projSGDAvg_def (x : ℕ → E) (N : ℕ) :
    projSGDAvg x N =
      (2 / ((N : ℝ) * ((N : ℝ) + 1))) • ∑ k ∈ Finset.range N, ((k : ℝ) + 1) • x k := by
  rw [projSGDAvg]

private lemma sum_range_add_one_eq (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma projSGDAvg_eq_sum_weights (x : ℕ → E) (N : ℕ) :
    projSGDAvg x N =
      ∑ k ∈ Finset.range N, (2 * ((k : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) + 1))) • x k := by
  rw [projSGDAvg_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]
  congr 1
  ring

private lemma sum_projSGD_weights {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N, (2 * ((k : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) + 1))) = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hden : (N : ℝ) * ((N : ℝ) + 1) ≠ 0 := by positivity
  calc ∑ k ∈ Finset.range N, (2 * ((k : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) + 1)))
      = (∑ k ∈ Finset.range N, 2 * ((k : ℝ) + 1)) / ((N : ℝ) * ((N : ℝ) + 1)) := by
        rw [Finset.sum_div]
    _ = (2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)) / ((N : ℝ) * ((N : ℝ) + 1)) := by
        rw [Finset.mul_sum]
    _ = (2 * ((N : ℝ) * ((N : ℝ) + 1) / 2)) / ((N : ℝ) * ((N : ℝ) + 1)) := by
        rw [sum_range_add_one_eq]
    _ = 1 := by field_simp [hden]

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {μProb : Measure Ω}
    (f : ℕ → Ω → ℝ) (N : ℕ) (hf : ∀ k < N, Integrable (f k) μProb) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range N, f k ω) μProb := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
    have h2 := hf n (Nat.lt_succ_self n)
    convert h1.add h2 using 1
    ext ω
    exact Finset.sum_range_succ (fun k ↦ f k ω) n

private lemma integral_sum_range_eq {Ω : Type*} [MeasurableSpace Ω] {μProb : Measure Ω}
    (f : ℕ → Ω → ℝ) (N : ℕ) (hf : ∀ k < N, Integrable (f k) μProb) :
    ∫ ω, (∑ k ∈ Finset.range N, f k ω) ∂μProb =
      ∑ k ∈ Finset.range N, ∫ ω, f k ω ∂μProb := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 := integrable_sum_range f n (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
    have h2 := hf n (Nat.lt_succ_self n)
    simp_rw [Finset.sum_range_succ]
    rw [integral_add h1 h2, ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))]

/-- If every iterate `x k` (`k < N`) belongs to `closedBall c r` and `0 < N`, then the weighted
average `projSGDAvg x N` also belongs to `closedBall c r`. -/
theorem mem_closedBall_projSGDAvg {c : E} {r : ℝ} {x : ℕ → E} {N : ℕ} (hN : 0 < N)
    (hx : ∀ k < N, x k ∈ closedBall c r) :
    projSGDAvg x N ∈ closedBall c r := by
  rw [projSGDAvg_eq_sum_weights]
  exact (convex_closedBall c r).sum_mem (fun k _ ↦ by positivity) (sum_projSGD_weights hN)
    (fun k hk ↦ hx k (Finset.mem_range.1 hk))

/-- **One-step projected SGD distance inequality**: for a `μ`-strongly convex differentiable
function `h` with gradient `gh`, any `y ∈ closedBall c r`, and any step size `0 < γ`,
`2 * (h x - h y) ≤ (1 / γ - μ) * ‖x - y‖^2 - (1 / γ) * ‖xNext - y‖^2 + γ * ‖gTilde‖^2`
`- 2 * ⟪gTilde - gh x, x - y⟫`. -/
theorem projSGD_step_dist_sq_le {h : E → ℝ} {gh : E → E} {c x y gTilde : E} {r μ γ : ℝ}
    (hγ : 0 < γ) (hy : y ∈ closedBall c r)
    (hh_sc : StrongConvexOn univ μ h) (hh_fd : HasFDerivAt h (innerSL ℝ (gh x)) x) :
    2 * (h x - h y) ≤
      (1 / γ - μ) * ‖x - y‖ ^ 2 - (1 / γ) * ‖projSGDStep c r γ x gTilde - y‖ ^ 2 +
        γ * ‖gTilde‖ ^ 2 - 2 * ⟪gTilde - gh x, x - y⟫ := by
  have hproj : ‖projSGDStep c r γ x gTilde - y‖ ^ 2 ≤ ‖(x - γ • gTilde) - y‖ ^ 2 :=
    TauCeti.norm_projClosedBall_sub_sq_le c r (x - γ • gTilde) hy
  have hexp : ‖(x - γ • gTilde) - y‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * γ * ⟪gTilde, x - y⟫ + γ ^ 2 * ‖gTilde‖ ^ 2 := by
    have hsub : (x - γ • gTilde) - y = (x - y) - γ • gTilde := by abel
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow,
      real_inner_smul_right, real_inner_comm]
    ring
  have hsc := hh_sc.add_inner_add_half_le_of_hasFDerivAt hh_fd y
  rw [norm_sub_rev y x] at hsc
  have hinner_neg : ⟪gh x, y - x⟫ = -⟪gh x, x - y⟫ := by
    rw [← neg_sub x y, inner_neg_right]
  have hsplit : ⟪gTilde, x - y⟫ = ⟪gh x, x - y⟫ + ⟪gTilde - gh x, x - y⟫ := by
    rw [inner_sub_left]
    ring
  have h1 : 2 * γ * ⟪gTilde, x - y⟫ ≤
      ‖x - y‖ ^ 2 - ‖projSGDStep c r γ x gTilde - y‖ ^ 2 + γ ^ 2 * ‖gTilde‖ ^ 2 := by
    linarith [hproj, hexp]
  have hdiv : 2 * ⟪gTilde, x - y⟫ ≤
      (1 / γ) * ‖x - y‖ ^ 2 - (1 / γ) * ‖projSGDStep c r γ x gTilde - y‖ ^ 2 +
        γ * ‖gTilde‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hγ.le)
    have hL : γ⁻¹ * (2 * γ * ⟪gTilde, x - y⟫) = 2 * ⟪gTilde, x - y⟫ := by
      field_simp [hγ.ne']
    have hR : γ⁻¹ * (‖x - y‖ ^ 2 - ‖projSGDStep c r γ x gTilde - y‖ ^ 2 + γ ^ 2 * ‖gTilde‖ ^ 2) =
        (1 / γ) * ‖x - y‖ ^ 2 - (1 / γ) * ‖projSGDStep c r γ x gTilde - y‖ ^ 2 +
          γ * ‖gTilde‖ ^ 2 := by
      field_simp [hγ.ne']
    linarith
  linarith [hsc, hinner_neg, hsplit, hdiv]

/-- **Deterministic weighted telescoping for projected SGD**: with step sizes
`γ_k = 2 / (μ * (k + 2))` and `0 < μ`, the linear-weighted sum of optimality gaps satisfies
`2 * ∑_{k < N} (k + 1) * (h (x k) - h y) ≤ ∑_{k < N} (2 / μ) * ‖gTilde k‖^2`
`- 2 * ∑_{k < N} (k + 1) * ⟪gTilde k - gh (x k), x k - y⟫`. -/
theorem projSGD_weighted_sum_le {h : E → ℝ} {gh : E → E} {c y : E} {r μ : ℝ}
    {x gTilde : ℕ → E} {N : ℕ} (hμ : 0 < μ) (hy : y ∈ closedBall c r)
    (hh_sc : StrongConvexOn univ μ h) (hh_fd : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hrec : ∀ k < N, x (k + 1) = projSGDStep c r (2 / (μ * ((k : ℝ) + 2))) (x k) (gTilde k)) :
    2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (h (x k) - h y) ≤
      ∑ k ∈ Finset.range N,
        ((2 / μ) * ‖gTilde k‖ ^ 2 - 2 * ((k : ℝ) + 1) * ⟪gTilde k - gh (x k), x k - y⟫) := by
  have hterm : ∀ k ∈ Finset.range N,
      2 * (((k : ℝ) + 1) * (h (x k) - h y)) ≤
        ((μ / 2) * (k : ℝ) * ((k : ℝ) + 1) * ‖x k - y‖ ^ 2 -
          (μ / 2) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ‖x (k + 1) - y‖ ^ 2) +
          ((2 / μ) * ‖gTilde k‖ ^ 2 - 2 * ((k : ℝ) + 1) * ⟪gTilde k - gh (x k), x k - y⟫) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.1 hk
    set γ : ℝ := 2 / (μ * ((k : ℝ) + 2))
    have hγ_pos : 0 < γ := by positivity
    have hstep := projSGD_step_dist_sq_le (gTilde := gTilde k) hγ_pos hy hh_sc (hh_fd (x k))
    rw [← hrec k hk_lt] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    have h1 : ((k : ℝ) + 1) * (1 / γ - μ) = (μ / 2) * (k : ℝ) * ((k : ℝ) + 1) := by
      dsimp only [γ]; field_simp [hμ.ne']; ring
    have h2 : ((k : ℝ) + 1) * (1 / γ) = (μ / 2) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
      dsimp only [γ]; field_simp [hμ.ne']
    have h3 : ((k : ℝ) + 1) * γ ≤ 2 / μ := by
      dsimp only [γ]
      have hfrac : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 1 :=
        (div_le_one (by positivity)).2 (by linarith)
      have hEq : ((k : ℝ) + 1) * (2 / (μ * ((k : ℝ) + 2))) =
          (2 / μ) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
        field_simp [hμ.ne']
      rw [hEq]
      exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (mul_one _)
    have h3n : ((k : ℝ) + 1) * (γ * ‖gTilde k‖ ^ 2) ≤ (2 / μ) * ‖gTilde k‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    nlinarith [hmul, h1, h2, h3n]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  let a : ℕ → ℝ := fun k ↦ (μ / 2) * (k : ℝ) * ((k : ℝ) + 1) * ‖x k - y‖ ^ 2
  have htele_eq : ∀ k : ℕ, (μ / 2) * (k : ℝ) * ((k : ℝ) + 1) * ‖x k - y‖ ^ 2 -
      (μ / 2) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ‖x (k + 1) - y‖ ^ 2 = a k - a (k + 1) := fun k ↦ by
    dsimp only [a]; push_cast; ring
  have htele_le : ∑ k ∈ Finset.range N, (a k - a (k + 1)) ≤ 0 := by
    have hsub := Finset.sum_range_sub' a N
    have ha0 : a 0 = 0 := by simp [a]
    have haN : 0 ≤ a N := by dsimp only [a]; positivity
    linarith
  have hsum_tele :
      ∑ k ∈ Finset.range N,
        ((μ / 2) * (k : ℝ) * ((k : ℝ) + 1) * ‖x k - y‖ ^ 2 -
          (μ / 2) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ‖x (k + 1) - y‖ ^ 2) ≤ 0 := by
    simpa only [htele_eq] using htele_le
  linarith

/-- **Expected suboptimality bound for projected SGD**: on a measure space `(Ω, μProb)`,
for a `μ`-strongly convex differentiable function `h` on `E`, unbiased stochastic gradients with
second moment bounded by `G^2`, and `0 < N`, the weighted average `projSGDAvg (fun k ↦ x k ω) N`
stays in `closedBall c r` and achieves expected suboptimality at most `2 * G^2 / (μ * (N + 1))`. -/
theorem projSGD_expected_subopt_le {Ω : Type*} [MeasurableSpace Ω] {μProb : Measure Ω}
    {h : E → ℝ} {gh : E → E} {c xStar : E} {r μ G : ℝ}
    {x gTilde : ℕ → Ω → E} {N : ℕ}
    (hN : 0 < N) (hμ : 0 < μ) (hxStar : xStar ∈ closedBall c r)
    (hh_sc : StrongConvexOn univ μ h) (hh_fd : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hrec : ∀ ω, ∀ k < N,
      x (k + 1) ω = projSGDStep c r (2 / (μ * ((k : ℝ) + 2))) (x k ω) (gTilde k ω))
    (hint_avg : Integrable (fun ω ↦ h (projSGDAvg (fun k ↦ x k ω) N) - h xStar) μProb)
    (hint_g : ∀ k < N, Integrable (fun ω ↦ ‖gTilde k ω‖ ^ 2) μProb)
    (hint_err : ∀ k < N,
      Integrable (fun ω ↦ ⟪gTilde k ω - gh (x k ω), x k ω - xStar⟫) μProb)
    (hunbiased : ∀ k < N, ∫ ω, ⟪gTilde k ω - gh (x k ω), x k ω - xStar⟫ ∂μProb = 0)
    (hsecond : ∀ k < N, ∫ ω, ‖gTilde k ω‖ ^ 2 ∂μProb ≤ G ^ 2) :
    ∫ ω, (h (projSGDAvg (fun k ↦ x k ω) N) - h xStar) ∂μProb ≤
      2 * G ^ 2 / (μ * ((N : ℝ) + 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hden_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by positivity
  have hjensen : ∀ ω,
      (N : ℝ) * ((N : ℝ) + 1) * (h (projSGDAvg (fun k ↦ x k ω) N) - h xStar) ≤
        2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (h (x k ω) - h xStar) := fun ω ↦ by
    have hconv : ConvexOn ℝ univ h :=
      hh_sc.convexOn (fun r ↦ mul_nonneg (half_pos hμ).le (sq_nonneg r))
    have hj := hconv.map_sum_le (t := Finset.range N)
      (w := fun k ↦ 2 * ((k : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) + 1)))
      (p := fun k ↦ x k ω) (fun k _ ↦ by positivity) (sum_projSGD_weights hN)
      (fun _ _ ↦ mem_univ _)
    rw [← projSGDAvg_eq_sum_weights] at hj
    have hsub : h (projSGDAvg (fun k ↦ x k ω) N) - h xStar ≤
        ∑ k ∈ Finset.range N,
          (2 * ((k : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) + 1))) * (h (x k ω) - h xStar) := by
      have hsum_sub :
          ∑ k ∈ Finset.range N,
            (2 * ((k : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) + 1))) * (h (x k ω) - h xStar) =
          (∑ k ∈ Finset.range N,
            (2 * ((k : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) + 1))) * h (x k ω)) - h xStar := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_projSGD_weights hN,
          one_mul]
      simpa only [smul_eq_mul, hsum_sub] using sub_le_sub_right hj (h xStar)
    have hmul := mul_le_mul_of_nonneg_left hsub hden_pos.le
    have hR : (N : ℝ) * ((N : ℝ) + 1) *
        (∑ k ∈ Finset.range N,
          (2 * ((k : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) + 1))) * (h (x k ω) - h xStar)) =
        2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (h (x k ω) - h xStar) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hden_pos.ne']
    linarith
  let rhsTerm : ℕ → Ω → ℝ := fun k ω ↦
    (2 / μ) * ‖gTilde k ω‖ ^ 2 - 2 * ((k : ℝ) + 1) * ⟪gTilde k ω - gh (x k ω), x k ω - xStar⟫
  have hrhs_int : ∀ k < N, Integrable (rhsTerm k) μProb := fun k hk ↦
    ((hint_g k hk).const_mul (2 / μ)).sub ((hint_err k hk).const_mul (2 * ((k : ℝ) + 1)))
  have hpt : ∀ ω,
      (N : ℝ) * ((N : ℝ) + 1) * (h (projSGDAvg (fun k ↦ x k ω) N) - h xStar) ≤
        ∑ k ∈ Finset.range N, rhsTerm k ω := fun ω ↦
    (hjensen ω).trans (projSGD_weighted_sum_le hμ hxStar hh_sc hh_fd (hrec ω))
  have hint_rhs := integrable_sum_range rhsTerm N hrhs_int
  have hint_lhs : Integrable (fun ω ↦ (N : ℝ) * ((N : ℝ) + 1) *
      (h (projSGDAvg (fun k ↦ x k ω) N) - h xStar)) μProb :=
    hint_avg.const_mul _
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_sum_range_eq rhsTerm N hrhs_int] at hint_le
  have hsum_rhs : ∑ k ∈ Finset.range N, ∫ ω, rhsTerm k ω ∂μProb ≤ (N : ℝ) * (2 / μ * G ^ 2) := by
    have hterm_le : ∀ k ∈ Finset.range N, ∫ ω, rhsTerm k ω ∂μProb ≤ 2 / μ * G ^ 2 := fun k hk ↦ by
      have hk_lt := Finset.mem_range.1 hk
      dsimp only [rhsTerm]
      rw [integral_sub ((hint_g k hk_lt).const_mul _) ((hint_err k hk_lt).const_mul _),
        integral_const_mul, integral_const_mul, hunbiased k hk_lt, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (hsecond k hk_lt) (by positivity)
    exact (Finset.sum_le_sum hterm_le).trans_eq (by simp)
  have hmul_le : (N : ℝ) * ((N : ℝ) + 1) *
      ∫ ω, (h (projSGDAvg (fun k ↦ x k ω) N) - h xStar) ∂μProb ≤
      (N : ℝ) * (2 / μ * G ^ 2) := hint_le.trans hsum_rhs
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < μ * ((N : ℝ) + 1))]
  have hdiv := (le_div_iff₀' hden_pos).2 hmul_le
  have hEq : (N : ℝ) * (2 / μ * G ^ 2) / ((N : ℝ) * ((N : ℝ) + 1)) * (μ * ((N : ℝ) + 1)) =
      2 * G ^ 2 := by
    field_simp [hN_pos.ne', hμ.ne']
  have hmul2 := mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ μ * ((N : ℝ) + 1))
  linarith

/-- **High-probability suboptimality bound for projected SGD via Markov's inequality**:
when `xStar` minimizes `h` on `closedBall c r`, all iterates lie in `closedBall c r`, and
`2 * G^2 / (μ * η * δ) ≤ N`, the weighted average `projSGDAvg` violates `h (x̄_N) - h xStar ≤ η`
with probability at most `δ`. -/
theorem projSGD_high_prob_subopt_le {Ω : Type*} [MeasurableSpace Ω] {μProb : Measure Ω}
    [IsProbabilityMeasure μProb] {h : E → ℝ} {gh : E → E} {c xStar : E} {r μ G η δ : ℝ}
    {x gTilde : ℕ → Ω → E} {N : ℕ}
    (hN : 0 < N) (hμ : 0 < μ) (hη : 0 < η) (hδ : 0 < δ)
    (hN_large : 2 * G ^ 2 / (μ * η * δ) ≤ (N : ℝ))
    (hxStar : xStar ∈ closedBall c r) (hmin : IsMinOn h (closedBall c r) xStar)
    (hh_sc : StrongConvexOn univ μ h) (hh_fd : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hx_ball : ∀ ω, ∀ k < N, x k ω ∈ closedBall c r)
    (hrec : ∀ ω, ∀ k < N,
      x (k + 1) ω = projSGDStep c r (2 / (μ * ((k : ℝ) + 2))) (x k ω) (gTilde k ω))
    (hint_avg : Integrable (fun ω ↦ h (projSGDAvg (fun k ↦ x k ω) N) - h xStar) μProb)
    (hint_g : ∀ k < N, Integrable (fun ω ↦ ‖gTilde k ω‖ ^ 2) μProb)
    (hint_err : ∀ k < N,
      Integrable (fun ω ↦ ⟪gTilde k ω - gh (x k ω), x k ω - xStar⟫) μProb)
    (hunbiased : ∀ k < N, ∫ ω, ⟪gTilde k ω - gh (x k ω), x k ω - xStar⟫ ∂μProb = 0)
    (hsecond : ∀ k < N, ∫ ω, ‖gTilde k ω‖ ^ 2 ∂μProb ≤ G ^ 2) :
    μProb.real {ω | η < h (projSGDAvg (fun k ↦ x k ω) N) - h xStar} ≤ δ := by
  have hexp := projSGD_expected_subopt_le hN hμ hxStar hh_sc hh_fd hrec hint_avg hint_g
    hint_err hunbiased hsecond
  have hnonneg : ∀ ω, 0 ≤ h (projSGDAvg (fun k ↦ x k ω) N) - h xStar := fun ω ↦
    sub_nonneg.2 (hmin (mem_closedBall_projSGDAvg hN (hx_ball ω)))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnonneg) hint_avg η
  have hsub : {ω | η < h (projSGDAvg (fun k ↦ x k ω) N) - h xStar} ⊆
      {ω | η ≤ h (projSGDAvg (fun k ↦ x k ω) N) - h xStar} := fun _ hω ↦
    le_of_lt (show η < _ from hω)
  have hmono : η * μProb.real {ω | η < h (projSGDAvg (fun k ↦ x k ω) N) - h xStar} ≤
      2 * G ^ 2 / (μ * ((N : ℝ) + 1)) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hη.le).trans (hmarkov.trans hexp)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hbound : 2 * G ^ 2 / (μ * ((N : ℝ) + 1)) ≤ η * δ := by
    have h1 : 2 * G ^ 2 / (μ * ((N : ℝ) + 1)) ≤ 2 * G ^ 2 / (μ * (N : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have h2 : 2 * G ^ 2 / (μ * (N : ℝ)) ≤ η * δ := by
      rw [div_le_iff₀ (by positivity)]
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < μ * η * δ)).1 hN_large
      nlinarith
    exact h1.trans h2
  have hfin : η * μProb.real {ω | η < h (projSGDAvg (fun k ↦ x k ω) N) - h xStar} ≤ η * δ :=
    hmono.trans hbound
  exact le_of_mul_le_mul_left hfin hη

/-- **Second-moment bound from gradient bound and noise variance**: if `‖gh (x ω)‖ ≤ L`,
`∫ ω, ‖gTilde ω - gh (x ω)‖^2 ∂μProb ≤ σHat^2`, and the noise is orthogonal to the exact gradient
in expectation, then `∫ ω, ‖gTilde ω‖^2 ∂μProb ≤ (L + σHat)^2`. -/
theorem second_moment_le_add_sq {Ω : Type*} [MeasurableSpace Ω] {μProb : Measure Ω}
    [IsProbabilityMeasure μProb] {gh : E → E} {x gTilde : Ω → E} {L σHat : ℝ}
    (hL : 0 ≤ L) (hσ : 0 ≤ σHat)
    (hgrad_le : ∀ ω, ‖gh (x ω)‖ ≤ L)
    (hint_g : Integrable (fun ω ↦ ‖gh (x ω)‖ ^ 2) μProb)
    (hint_n : Integrable (fun ω ↦ ‖gTilde ω - gh (x ω)‖ ^ 2) μProb)
    (hint_c : Integrable (fun ω ↦ ⟪gTilde ω - gh (x ω), gh (x ω)⟫) μProb)
    (hvar : ∫ ω, ‖gTilde ω - gh (x ω)‖ ^ 2 ∂μProb ≤ σHat ^ 2)
    (horth : ∫ ω, ⟪gTilde ω - gh (x ω), gh (x ω)⟫ ∂μProb = 0) :
    ∫ ω, ‖gTilde ω‖ ^ 2 ∂μProb ≤ (L + σHat) ^ 2 := by
  have hexp : ∀ ω, ‖gTilde ω‖ ^ 2 =
      (‖gTilde ω - gh (x ω)‖ ^ 2 + 2 * ⟪gTilde ω - gh (x ω), gh (x ω)⟫) + ‖gh (x ω)‖ ^ 2 :=
    fun ω ↦ by
      have hsplit : gTilde ω = (gTilde ω - gh (x ω)) + gh (x ω) := by abel
      conv_lhs => rw [hsplit]
      exact norm_add_sq_real _ _
  have hint_c2 : Integrable (fun ω ↦ 2 * ⟪gTilde ω - gh (x ω), gh (x ω)⟫) μProb :=
    hint_c.const_mul 2
  have hint_nc : Integrable
      (fun ω ↦ ‖gTilde ω - gh (x ω)‖ ^ 2 + 2 * ⟪gTilde ω - gh (x ω), gh (x ω)⟫) μProb :=
    hint_n.add hint_c2
  simp_rw [hexp]
  rw [integral_add hint_nc hint_g, integral_add hint_n hint_c2, integral_const_mul, horth,
    mul_zero, add_zero]
  have hgrad_int : ∫ ω, ‖gh (x ω)‖ ^ 2 ∂μProb ≤ L ^ 2 := by
    have hpt : ∀ ω, ‖gh (x ω)‖ ^ 2 ≤ L ^ 2 := fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _) (hgrad_le ω) 2
    calc ∫ ω, ‖gh (x ω)‖ ^ 2 ∂μProb
        ≤ ∫ _ω, L ^ 2 ∂μProb := integral_mono hint_g (integrable_const _) hpt
      _ = L ^ 2 := by simp
  nlinarith [mul_nonneg hL hσ]

end ProjectedSGD

/-! ### Corollary 14 (`main.tex:1244-1262`): Total sample complexity of SCSA -/

section SCSASampleComplexity

/-- **UCB accuracy lower bound and per-iteration sample bound before stopping**:
if `epsC_stop < (-gHat) * lamNext` with `0 ≤ lamNext ≤ checkLam` (`0 < checkLam`), then
`epsC_stop / (8 * checkLam) < (-gHat) / 8`, so a UCB minibatch size `n` satisfying
`n ≤ 8 * sigma^2 / ((-gHat) / 8)^2 * logFactor + 1` obeys
`n ≤ 512 * sigma^2 * checkLam^2 / epsC_stop^2 * logFactor + 1`. -/
theorem scsa_ucb_accuracy_lower_bound {gHat lamNext checkLam epsC_stop sigma logFactor n : ℝ}
    (hcheck : 0 < checkLam) (hepsC : 0 < epsC_stop)
    (hlam_nn : 0 ≤ lamNext) (hlam_le : lamNext ≤ checkLam)
    (hnostop : epsC_stop < (-gHat) * lamNext)
    (hlog_nn : 0 ≤ logFactor)
    (hn : n ≤ 8 * sigma ^ 2 / ((-gHat) / 8) ^ 2 * logFactor + 1) :
    epsC_stop / (8 * checkLam) < (-gHat) / 8 ∧
      n ≤ 512 * sigma ^ 2 * checkLam ^ 2 / epsC_stop ^ 2 * logFactor + 1 := by
  have hneg_pos : 0 < -gHat := by
    by_contra hle
    push Not at hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hlam_nn]
  have hmul_le : (-gHat) * lamNext ≤ (-gHat) * checkLam :=
    mul_le_mul_of_nonneg_left hlam_le hneg_pos.le
  have hneg_gt : epsC_stop / checkLam < -gHat := (div_lt_iff₀ hcheck).2 (hnostop.trans_le hmul_le)
  have heps_gt : epsC_stop / (8 * checkLam) < (-gHat) / 8 := by
    have hdiv := div_lt_div_of_pos_right hneg_gt (by norm_num : (0 : ℝ) < 8)
    simpa [div_div, mul_comm] using hdiv
  refine ⟨heps_gt, hn.trans ?_⟩
  have hsq : (epsC_stop / (8 * checkLam)) ^ 2 ≤ ((-gHat) / 8) ^ 2 :=
    pow_le_pow_left₀ (by positivity) heps_gt.le 2
  have hfrac : 8 * sigma ^ 2 / ((-gHat) / 8) ^ 2 ≤ 512 * sigma ^ 2 * checkLam ^ 2 / epsC_stop ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq).trans_eq (by
      field_simp [hepsC.ne', hcheck.ne']; ring)
  have hmul_log := mul_le_mul_of_nonneg_right hfrac hlog_nn
  linarith

/-- **Per-iteration projected-SGD sample bound before stopping**:
if `epsC_stop < (-gHat) * lamNext` with `0 ≤ lamNext ≤ checkLam` (`0 < checkLam`), then SCSA's
inner target accuracy `η = μ_f * (-gHat)^2 / (128 * L_g^2)` obeys
`μ_f * epsC_stop^2 / (128 * L_g^2 * checkLam^2) < η`, so any projected-SGD sample budget `N_A`
satisfying the `projSGD_high_prob_subopt_le` + `second_moment_le_add_sq` ceiling bound
`N_A ≤ 2 * (L + σHat)^2 / (μ_f * (μ_f * (-gHat)^2 / (128 * L_g^2)) * δ_sgd) + 1` obeys
`N_A ≤ 256 * L_g^2 * checkLam^2 * (L + σHat)^2 / (μ_f^2 * epsC_stop^2 * δ_sgd) + 1`. -/
theorem scsa_projSGD_per_round_calls_le
    {μ_f L_g gHat lamNext checkLam epsC_stop L σHat δ_sgd N_A : ℝ}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hcheck : 0 < checkLam) (hepsC : 0 < epsC_stop)
    (hδ : 0 < δ_sgd) (hlam_nn : 0 ≤ lamNext) (hlam_le : lamNext ≤ checkLam)
    (hnostop : epsC_stop < (-gHat) * lamNext)
    (hNA : N_A ≤ 2 * (L + σHat) ^ 2 / (μ_f * (μ_f * (-gHat) ^ 2 / (128 * L_g ^ 2)) * δ_sgd) + 1) :
    μ_f * epsC_stop ^ 2 / (128 * L_g ^ 2 * checkLam ^ 2) < μ_f * (-gHat) ^ 2 / (128 * L_g ^ 2) ∧
      N_A ≤ 256 * L_g ^ 2 * checkLam ^ 2 * (L + σHat) ^ 2 /
        (μ_f ^ 2 * epsC_stop ^ 2 * δ_sgd) + 1 := by
  have hneg_pos : 0 < -gHat := by
    by_contra hle
    push Not at hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hlam_nn]
  have hmul_le : (-gHat) * lamNext ≤ (-gHat) * checkLam :=
    mul_le_mul_of_nonneg_left hlam_le hneg_pos.le
  have hneg_gt : epsC_stop / checkLam < -gHat := (div_lt_iff₀ hcheck).2 (hnostop.trans_le hmul_le)
  have hsq_lt : (epsC_stop / checkLam) ^ 2 < (-gHat) ^ 2 :=
    pow_lt_pow_left₀ hneg_gt (by positivity) two_ne_zero
  have hη_lt : μ_f * epsC_stop ^ 2 / (128 * L_g ^ 2 * checkLam ^ 2) <
      μ_f * (-gHat) ^ 2 / (128 * L_g ^ 2) := by
    have hmul := mul_lt_mul_of_pos_left hsq_lt (by positivity : (0 : ℝ) < μ_f / (128 * L_g ^ 2))
    have hlhs : (μ_f / (128 * L_g ^ 2)) * (epsC_stop / checkLam) ^ 2 =
        μ_f * epsC_stop ^ 2 / (128 * L_g ^ 2 * checkLam ^ 2) := by
      field_simp [hL.ne', hcheck.ne']
    have hrhs : (μ_f / (128 * L_g ^ 2)) * (-gHat) ^ 2 = μ_f * (-gHat) ^ 2 / (128 * L_g ^ 2) := by
      ring
    linarith
  refine ⟨hη_lt, hNA.trans ?_⟩
  have hden_le : μ_f * (μ_f * epsC_stop ^ 2 / (128 * L_g ^ 2 * checkLam ^ 2)) * δ_sgd ≤
      μ_f * (μ_f * (-gHat) ^ 2 / (128 * L_g ^ 2)) * δ_sgd := by
    have h1 := mul_le_mul_of_nonneg_left hη_lt.le hμ.le
    exact mul_le_mul_of_nonneg_right h1 hδ.le
  have hfrac : 2 * (L + σHat) ^ 2 / (μ_f * (μ_f * (-gHat) ^ 2 / (128 * L_g ^ 2)) * δ_sgd) ≤
      256 * L_g ^ 2 * checkLam ^ 2 * (L + σHat) ^ 2 / (μ_f ^ 2 * epsC_stop ^ 2 * δ_sgd) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans_eq ?_
    field_simp [hμ.ne', hL.ne', hcheck.ne', hepsC.ne', hδ.ne']
    ring
  linarith

/-- **Single-round projected-SGD accuracy and sample-complexity bridge for SCSA**:
combines `projSGD_high_prob_subopt_le`, `second_moment_le_add_sq`, and
`scsa_projSGD_per_round_calls_le` at SCSA's exact inner accuracy target
`η_target = μ_f * (-gHat)^2 / (128 * L_g^2)`. Choosing `N : ℕ` as the ceiling of
`2 * (L + σHat)^2 / (μ_f * η_target * δ_sgd)` guarantees both high-probability `η_target`-accuracy
(`≤ δ_sgd` failure probability) and the repaired `O(L_g^2 * checkLam^2 * (L + σHat)^2 /`
`(μ_f^2 * epsC_stop^2 * δ_sgd))` per-round sample bound. -/
theorem scsa_projSGD_round_guarantee {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μProb : Measure Ω} [IsProbabilityMeasure μProb]
    {h : E → ℝ} {gh : E → E} {c xStar : E}
    {r μ_f L_g gHat lamNext checkLam epsC_stop L σHat δ_sgd : ℝ}
    {x gTilde : ℕ → Ω → E} {N : ℕ}
    (hN : 0 < N) (hμ : 0 < μ_f) (hL : 0 < L_g) (hcheck : 0 < checkLam) (hepsC : 0 < epsC_stop)
    (hLgrad : 0 ≤ L) (hσ : 0 ≤ σHat) (hδ : 0 < δ_sgd)
    (hlam_nn : 0 ≤ lamNext) (hlam_le : lamNext ≤ checkLam)
    (hnostop : epsC_stop < (-gHat) * lamNext)
    (hN_lo : 2 * (L + σHat) ^ 2 /
      (μ_f * (μ_f * (-gHat) ^ 2 / (128 * L_g ^ 2)) * δ_sgd) ≤ (N : ℝ))
    (hN_hi : (N : ℝ) ≤ 2 * (L + σHat) ^ 2 /
      (μ_f * (μ_f * (-gHat) ^ 2 / (128 * L_g ^ 2)) * δ_sgd) + 1)
    (hxStar : xStar ∈ closedBall c r) (hmin : IsMinOn h (closedBall c r) xStar)
    (hh_sc : StrongConvexOn univ μ_f h)
    (hh_fd : ∀ z, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hx_ball : ∀ ω, ∀ k < N, x k ω ∈ closedBall c r)
    (hrec : ∀ ω, ∀ k < N, x (k + 1) ω = projSGDStep c r (2 / (μ_f * ((k : ℝ) + 2))) (x k ω)
      (gTilde k ω))
    (hint_avg : Integrable (fun ω ↦ h (projSGDAvg (fun k ↦ x k ω) N) - h xStar) μProb)
    (hint_g : ∀ k < N, Integrable (fun ω ↦ ‖gTilde k ω‖ ^ 2) μProb)
    (hint_err : ∀ k < N, Integrable (fun ω ↦ ⟪gTilde k ω - gh (x k ω), x k ω - xStar⟫) μProb)
    (hunbiased : ∀ k < N, ∫ ω, ⟪gTilde k ω - gh (x k ω), x k ω - xStar⟫ ∂μProb = 0)
    (hgrad_le : ∀ k < N, ∀ ω, ‖gh (x k ω)‖ ≤ L)
    (hint_gexact : ∀ k < N, Integrable (fun ω ↦ ‖gh (x k ω)‖ ^ 2) μProb)
    (hint_noise : ∀ k < N, Integrable (fun ω ↦ ‖gTilde k ω - gh (x k ω)‖ ^ 2) μProb)
    (hint_cross : ∀ k < N, Integrable (fun ω ↦ ⟪gTilde k ω - gh (x k ω), gh (x k ω)⟫) μProb)
    (hvar : ∀ k < N, ∫ ω, ‖gTilde k ω - gh (x k ω)‖ ^ 2 ∂μProb ≤ σHat ^ 2)
    (horth : ∀ k < N, ∫ ω, ⟪gTilde k ω - gh (x k ω), gh (x k ω)⟫ ∂μProb = 0) :
    μProb.real {ω | μ_f * (-gHat) ^ 2 / (128 * L_g ^ 2) <
      h (projSGDAvg (fun k ↦ x k ω) N) - h xStar} ≤ δ_sgd ∧
    (N : ℝ) ≤ 256 * L_g ^ 2 * checkLam ^ 2 * (L + σHat) ^ 2 /
      (μ_f ^ 2 * epsC_stop ^ 2 * δ_sgd) + 1 := by
  have hbound := scsa_projSGD_per_round_calls_le hμ hL hcheck hepsC hδ hlam_nn hlam_le hnostop
    hN_hi
  have hη_pos : 0 < μ_f * (-gHat) ^ 2 / (128 * L_g ^ 2) :=
    lt_trans (by positivity) hbound.1
  have hsecond : ∀ k < N, ∫ ω, ‖gTilde k ω‖ ^ 2 ∂μProb ≤ (L + σHat) ^ 2 := fun k hk ↦
    second_moment_le_add_sq hLgrad hσ (hgrad_le k hk) (hint_gexact k hk) (hint_noise k hk)
      (hint_cross k hk) (hvar k hk) (horth k hk)
  exact ⟨projSGD_high_prob_subopt_le hN hμ hη_pos hδ hN_lo hxStar hmin hh_sc hh_fd hx_ball hrec
    hint_avg hint_g hint_err hunbiased hsecond, hbound.2⟩

/-- **Generic SCSA total oracle sample complexity (Corollary 14, Part 1)**:
summing initialization calls `N₀` plus per-outer-iteration internal primal calls `N_A t` and UCB
value measurements `n t` over `T` outer rounds bounded by `T_max` yields
`N₀ + ∑ t ∈ Icc 1 T, (N_A t + n t) ≤ N₀ + T_max * (N_A_max + n_max)`. -/
theorem scsa_total_oracle_calls_le {T : ℕ} {N₀ T_max N_A_max n_max : ℝ} {N_A n : ℕ → ℝ}
    (hT : (T : ℝ) ≤ T_max) (hper_nn : 0 ≤ N_A_max + n_max)
    (hNA : ∀ t ∈ Finset.Icc 1 T, N_A t ≤ N_A_max)
    (hn : ∀ t ∈ Finset.Icc 1 T, n t ≤ n_max) :
    N₀ + ∑ t ∈ Finset.Icc 1 T, (N_A t + n t) ≤ N₀ + T_max * (N_A_max + n_max) := by
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, (N_A t + n t) ≤ (T : ℝ) * (N_A_max + n_max) := by
    calc ∑ t ∈ Finset.Icc 1 T, (N_A t + n t)
        ≤ ∑ _t ∈ Finset.Icc 1 T, (N_A_max + n_max) :=
          Finset.sum_le_sum fun t ht ↦ add_le_add (hNA t ht) (hn t ht)
      _ = (T : ℝ) * (N_A_max + n_max) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hmul : (T : ℝ) * (N_A_max + n_max) ≤ T_max * (N_A_max + n_max) :=
    mul_le_mul_of_nonneg_right hT hper_nn
  linarith

/-- **Repaired end-to-end SCSA total sample complexity with projected SGD
(Corollary 14, Part 2)**:
wires `scsa_deterministic_iter_bound` on `(f, g)` (Phase 1 + Phase 2 outer iteration bound),
`scsa_ucb_accuracy_lower_bound` (per-round UCB minibatch budget from `8 * σ^2 / (-gHat t / 8)^2`),
and `scsa_projSGD_per_round_calls_le` (repaired per-round projected-SGD budget from
`2 * (L + σHat)^2 / (μ_f * η_{t+1} * δ_sgd)` at `η_{t+1} = μ_f * (-gHat t)^2 / (128 * L_g^2)`,
see `README.md` §8 and `Errata.lean`) directly into
`scsa_total_oracle_calls_le`. -/
theorem scsa_sgd_sample_complexity_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : ℕ}
    {N₀ μ_f M_f M_g L_g beta R lamStar epsC_stop sigma σHat L logUcb δ_sgd : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {xTilde : E} {lam gHat N_A n : ℕ → ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar)
    (hepsC_stop : 0 < epsC_stop) (hlogUcb : 0 ≤ logUcb) (hδ_sgd : 0 < δ_sgd)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hcompl : lamStar * g (primalOpt f g lamStar) = 0)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) (hsl : HasSlaterPoint g xTilde beta)
    (hdist : ∀ t ∈ Icc 1 K, ‖primalOpt f g (lam t) - xTilde‖ ≤ R)
    (hlam_bounds : ∀ t ∈ Icc 1 (K + 1), lamStar ≤ lam t ∧ lam t ≤ lam 1)
    (hlam_step : ∀ t ∈ Icc 1 K, lam (t + 1) = scsaDualStep μ_f L_g (lam t) (gHat t))
    (hsand : ∀ t ∈ Icc 1 K,
      -g (primalOpt f g (lam t)) / 2 ≤ -gHat t ∧ -gHat t ≤ 2 * (-g (primalOpt f g (lam t))))
    (hnostop : ∀ t ∈ Icc 1 K, epsC_stop < (-gHat t) * lam (t + 1))
    (hNA : ∀ t ∈ Finset.Icc 1 K,
      N_A t ≤ 2 * (L + σHat) ^ 2 /
        (μ_f * (μ_f * (-gHat t) ^ 2 / (128 * L_g ^ 2)) * δ_sgd) + 1)
    (hn : ∀ t ∈ Finset.Icc 1 K,
      n t ≤ 8 * sigma ^ 2 / ((-gHat t) / 8) ^ 2 * logUcb + 1) :
    N₀ + ∑ t ∈ Finset.Icc 1 K, (N_A t + n t) ≤
      N₀ +
        (32 * L_g ^ 2 * lam 1 / (beta * μ_f) + 1 +
          128 * L_g ^ 2 * R ^ 2 * (M_f + lam 1 * M_g) / (beta ^ 2 * μ_f) *
            Real.log (max (2 * (-g (primalOpt f g (lam 1))) * lam 1)
              (2 * L_g ^ 2 * lam 1 ^ 2 / μ_f) / epsC_stop)) *
        ((512 * sigma ^ 2 * lam 1 ^ 2 / epsC_stop ^ 2 * logUcb + 1) +
          (256 * L_g ^ 2 * lam 1 ^ 2 * (L + σHat) ^ 2 /
            (μ_f ^ 2 * epsC_stop ^ 2 * δ_sgd) + 1)) := by
  have hT := scsa_deterministic_iter_bound hK hμ hL hlamStar0 hepsC_stop hd_max hcompl hf_conv
    hf_sm hg_conv hg_sm hg_lip hsl hdist hlam_bounds hlam_step hsand hnostop
  have h1_mem : (1 : ℕ) ∈ Icc 1 K := ⟨le_rfl, hK⟩
  have hlam2_bounds := hlam_bounds 2 ⟨by omega, by omega⟩
  have hlam1_pos : 0 < lam 1 := by
    by_contra hle
    push Not at hle
    have hlam2_eq : lam 2 = 0 := le_antisymm (hlam2_bounds.2.trans hle)
      (hlamStar0.trans hlam2_bounds.1)
    have h1 := hnostop 1 h1_mem
    rw [hlam2_eq, mul_zero] at h1
    linarith
  have hNA_max : ∀ t ∈ Finset.Icc 1 K,
      N_A t ≤ 256 * L_g ^ 2 * lam 1 ^ 2 * (L + σHat) ^ 2 /
        (μ_f ^ 2 * epsC_stop ^ 2 * δ_sgd) + 1 := fun t ht ↦ by
    have ht_set : t ∈ Icc 1 K := ⟨(Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2⟩
    have hlam_next := hlam_bounds (t + 1) ⟨by omega, by have := (Finset.mem_Icc.1 ht).2; omega⟩
    exact (scsa_projSGD_per_round_calls_le hμ hL hlam1_pos hepsC_stop hδ_sgd
      (hlamStar0.trans hlam_next.1) hlam_next.2 (hnostop t ht_set) (hNA t ht)).2
  have hn_max : ∀ t ∈ Finset.Icc 1 K,
      n t ≤ 512 * sigma ^ 2 * lam 1 ^ 2 / epsC_stop ^ 2 * logUcb + 1 := fun t ht ↦ by
    have ht_set : t ∈ Icc 1 K := ⟨(Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2⟩
    have hlam_next := hlam_bounds (t + 1) ⟨by omega, by have := (Finset.mem_Icc.1 ht).2; omega⟩
    exact (scsa_ucb_accuracy_lower_bound hlam1_pos hepsC_stop (hlamStar0.trans hlam_next.1)
      hlam_next.2 (hnostop t ht_set) hlogUcb (hn t ht)).2
  have hper_nn : 0 ≤ (256 * L_g ^ 2 * lam 1 ^ 2 * (L + σHat) ^ 2 /
        (μ_f ^ 2 * epsC_stop ^ 2 * δ_sgd) + 1) +
      (512 * sigma ^ 2 * lam 1 ^ 2 / epsC_stop ^ 2 * logUcb + 1) := by positivity
  have hbase := scsa_total_oracle_calls_le (N₀ := N₀) hT hper_nn hNA_max hn_max
  linarith

end SCSASampleComplexity

/-! ### General Smooth and Convex Case: Algorithm 2 and Theorem 15 (`main.tex:1299-1311`) -/

section ConvexCase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quadratic regularization of a convex objective**: if `f` is convex on `univ` and `0 ≤ μ_f`,
then `regFun f μ_f x₀ = fun x ↦ f x + (μ_f / 2) * ‖x - x₀‖^2` is `μ_f`-strongly convex on
`univ`. -/
theorem strongConvexOn_regFun_of_convexOn {f : E → ℝ} {μ_f : ℝ} (x₀ : E)
    (hf : ConvexOn ℝ univ f) :
    StrongConvexOn univ μ_f (regFun f μ_f x₀) := by
  have hbase := TauCeti.strongConvexOn_half_mul_norm_sq (E := E) μ_f
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by module
  have hdiff : (x - x₀) - (y - x₀) = x - y := by abel
  have hf_le := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  have hq_le := hbase.2 (mem_univ (x - x₀)) (mem_univ (y - x₀)) ha hb hab
  simp only [regFun_apply, smul_eq_mul] at hf_le hq_le ⊢
  rw [hlin, ← hdiff]
  linarith

omit [InnerProductSpace ℝ E] in
/-- **Algorithm 2 suboptimality transfer (Theorem 15, proof `main.tex:2227-2234`)**:
for `μ_f = eps / R^2` (`0 < R`, `0 < eps`), if `xStar ∈ feasibleSet g` satisfies
`‖xStar - x₀‖ ≤ R`, `xHatStar` minimizes `regFun f (eps / R^2) x₀` on `feasibleSet g`, and `xT`
is an `(eps / 2)`-accurate feasible solution of the regularized problem, then `xT` is an
`eps`-accurate feasible solution of the original convex problem
(`IsApproxFeasibleSol f g xStar xT eps`). -/
theorem convex_reg_subopt_transfer {f g : E → ℝ} {x₀ xStar xHatStar xT : E} {R eps : ℝ}
    (hR : 0 < R) (heps : 0 < eps)
    (hxStar_feas : xStar ∈ feasibleSet g) (hdist : ‖xStar - x₀‖ ≤ R)
    (hhat_min : IsMinOn (regFun f (eps / R ^ 2) x₀) (feasibleSet g) xHatStar)
    (hsol_reg : IsApproxFeasibleSol (regFun f (eps / R ^ 2) x₀) g xHatStar xT (eps / 2)) :
    IsApproxFeasibleSol f g xStar xT eps := by
  refine ⟨?_, hsol_reg.2⟩
  have hle_star : regFun f (eps / R ^ 2) x₀ xHatStar ≤ regFun f (eps / R ^ 2) x₀ xStar :=
    hhat_min hxStar_feas
  have hreg_sub : regFun f (eps / R ^ 2) x₀ xT - regFun f (eps / R ^ 2) x₀ xStar ≤ eps / 2 :=
    by linarith [hsol_reg.1]
  rw [regFun_apply, regFun_apply] at hreg_sub
  have hquad_T : 0 ≤ ((eps / R ^ 2) / 2) * ‖xT - x₀‖ ^ 2 := by positivity
  have hquad_star : ((eps / R ^ 2) / 2) * ‖xStar - x₀‖ ^ 2 ≤ eps / 2 := by
    have hsq : ‖xStar - x₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (eps / R ^ 2) / 2)
    have hcancel : ((eps / R ^ 2) / 2) * R ^ 2 = eps / 2 := by field_simp [hR.ne']
    linarith
  linarith

/-- **Probabilistic safety and `ε`-optimality of Algorithm 2 (Theorem 15)**:
applying SCSA (`scsa_prob_convergence`) to the regularized objective
`fHat = regFun f (eps / R^2) x₀` with target accuracy `eps / 2` yields, with failure probability
at most `delta`, safety of all outer, inner, and initialization queries with respect to `g` and
`eps`-approximate feasible optimality `IsApproxFeasibleSol f g xStar (x (T_stop ω) ω) eps` for the
original smooth convex problem. -/
theorem convex_scsa_prob_safety_and_convergence [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : ℕ} (hT : 0 < T)
    {M_f M_g L_g beta R R_slater lamStar fMin sigma delta epsP epsC eps : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {x₀ xStar xHatStar xTilde : E}
    {x : ℕ → Ω → E} {lam gHat eta : ℕ → Ω → ℝ} {epsUcb : ℕ → ℝ} {n : ℕ → ℕ}
    {G : ℕ → ℕ → Ω → ℝ} {innerQueries : ℕ → ℕ → Ω → E} {initQueries : ℕ → Ω → E}
    {K T_stop : Ω → ℕ}
    (hR : 0 < R) (heps : 0 < eps) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar)
    (hepsP : 0 ≤ epsP) (hepsC : 0 < epsC) (hepsC_quarter : epsC ≤ (eps / 2) / 2)
    (hxStar_feas : xStar ∈ feasibleSet g) (hdist_star : ‖xStar - x₀‖ ≤ R)
    (hhat_min : IsMinOn (regFun f (eps / R ^ 2) x₀) (feasibleSet g) xHatStar)
    (hd_max : IsMaxOn (dualFun (regFun f (eps / R ^ 2) x₀) g) (Ici 0) lamStar)
    (hd_star : dualFun (regFun f (eps / R ^ 2) x₀) g lamStar =
      regFun f (eps / R ^ 2) x₀ xHatStar)
    (hcompl : lamStar * g (primalOpt (regFun f (eps / R ^ 2) x₀) g lamStar) = 0)
    (hf_conv : ConvexOn ℝ univ f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) (hsl : HasSlaterPoint g xTilde beta)
    (hgHat_eq : ∀ t ∈ Icc 1 T, ∀ ω, gHat t ω = ucbEstimate (G t) (n t) sigma (T : ℝ) delta ω)
    (hn : ∀ t ∈ Icc 1 T, 0 < n t) (hsigma : 0 < sigma)
    (heps_pos : ∀ t ∈ Icc 1 T, 0 < epsUcb t) (hdelta : 0 < delta) (hdelta_le : delta ≤ 2 * (T : ℝ))
    (hn_large : ∀ t ∈ Icc 1 T,
      8 * sigma ^ 2 / (epsUcb t) ^ 2 * Real.log (2 * (T : ℝ) / delta) ≤ (n t : ℝ))
    (h_indep : ∀ t ∈ Icc 1 T,
      iIndepFun (fun i : Fin (n t) ↦ fun ω ↦ G t i.1 ω - g (x t ω)) μ)
    (h_sub : ∀ t ∈ Icc 1 T, ∀ i : Fin (n t),
      HasSubgaussianMGF (fun ω ↦ G t i.1 ω - g (x t ω)) ⟨sigma ^ 2, sq_nonneg sigma⟩ μ)
    (hx₀ : g x₀ < 0) (hlam1_pos : ∀ ω, 0 < lam 1 ω)
    (hlam1_init : ∀ ω, (f x₀ - fMin) / (-g x₀) ≤ lam 1 ω)
    (hfMin : ∀ ω τ, fMin ≤ regFun f (eps / R ^ 2) x₀ (initQueries τ ω))
    (hinit_desc : ∀ ω τ,
      lagrangian (regFun f (eps / R ^ 2) x₀) g (initQueries τ ω) (lam 1 ω) ≤
        lagrangian (regFun f (eps / R ^ 2) x₀) g x₀ (lam 1 ω))
    (hlam1 : ∀ ω, lamStar ≤ lam 1 ω) (hg1_eps4 : ∀ ω, epsUcb 1 ≤ -g (x 1 ω) / 4)
    (hL_eta1 : ∀ ω,
      lagrangian (regFun f (eps / R ^ 2) x₀) g (x 1 ω) (lam 1 ω) -
        lagrangian (regFun f (eps / R ^ 2) x₀) g
          (primalOpt (regFun f (eps / R ^ 2) x₀) g (lam 1 ω)) (lam 1 ω) ≤ eta 1 ω)
    (heta1 : ∀ ω, gHat 1 ω < 0 → eta 1 ω ≤ (eps / R ^ 2) * (-gHat 1 ω) ^ 2 / (32 * L_g ^ 2))
    (hlam_step : ∀ ω, ∀ t ∈ Ico 1 T,
      lam (t + 1) ω = scsaDualStep (eps / R ^ 2) L_g (lam t ω) (gHat t ω))
    (hinner : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      ∀ τ, innerQueries t τ ω ∈ approxSafetySet (gHat t ω) L_g (x t ω))
    (hx_step : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      x (t + 1) ω ∈ approxSafetySet (gHat t ω) L_g (x t ω))
    (hL_eta : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      lagrangian (regFun f (eps / R ^ 2) x₀) g (x (t + 1) ω) (lam (t + 1) ω) -
        lagrangian (regFun f (eps / R ^ 2) x₀) g
          (primalOpt (regFun f (eps / R ^ 2) x₀) g (lam (t + 1) ω)) (lam (t + 1) ω) ≤
        eta (t + 1) ω)
    (heta : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      eta (t + 1) ω ≤ (eps / R ^ 2) * (-gHat t ω) ^ 2 / (128 * L_g ^ 2))
    (heps_ucb : ∀ ω,
      (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      ∀ t ∈ Ico 1 T, epsUcb (t + 1) ≤ -gHat t ω / 8)
    (hdist : ∀ ω,
      (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      ∀ t ∈ Icc 1 (K ω),
        ‖primalOpt (regFun f (eps / R ^ 2) x₀) g (lam t ω) - xTilde‖ ≤ R_slater)
    (hK_bounds : ∀ ω,
      (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      1 ≤ K ω ∧ K ω < T)
    (hnostop : ∀ ω,
      (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      ∀ t ∈ Icc 1 (K ω), epsC / 3 < (-gHat t ω) * lam (t + 1) ω)
    (hTstop_bounds : ∀ ω,
      (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      2 ≤ T_stop ω ∧ T_stop ω ≤ T)
    (hstop : ∀ ω,
      (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      (-gHat (T_stop ω - 1) ω) * lam (T_stop ω) ω ≤ epsC / 3)
    (heta_stop_p : ∀ ω,
      (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      eta (T_stop ω) ω ≤
        (eps / R ^ 2) * epsP ^ 2 / (2 * ((M_f + eps / R ^ 2) + lam (T_stop ω) ω * M_g) ^ 2))
    (heta_stop_c : ∀ ω,
      (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      lam (T_stop ω) ω = 0 ∨
        eta (T_stop ω) ω ≤ (eps / R ^ 2) * epsC ^ 2 / (18 * L_g ^ 2 * lam (T_stop ω) ω ^ 2))
    (heta_stop_quarter : ∀ ω,
      (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      eta (T_stop ω) ω ≤ (eps / 2) / 2) :
    μ.real {ω : Ω | ¬ (
      (∀ t ∈ Icc 1 T, x t ω ∈ feasibleSet g) ∧
      (∀ t ∈ Ico 1 T, ∀ τ, innerQueries t τ ω ∈ feasibleSet g) ∧
      (∀ τ, initQueries τ ω ∈ feasibleSet g) ∧
      (K ω : ℝ) ≤ 32 * L_g ^ 2 * lam 1 ω / (beta * (eps / R ^ 2)) + 1 +
        128 * L_g ^ 2 * R_slater ^ 2 * ((M_f + eps / R ^ 2) + lam 1 ω * M_g) /
          (beta ^ 2 * (eps / R ^ 2)) *
          Real.log (max (2 * (-g (primalOpt (regFun f (eps / R ^ 2) x₀) g (lam 1 ω))) * lam 1 ω)
            (2 * L_g ^ 2 * lam 1 ω ^ 2 / (eps / R ^ 2)) / (epsC / 3)) ∧
      IsApproxFeasibleSol f g xStar (x (T_stop ω) ω) eps)} ≤ delta := by
  have : IsProbabilityMeasure μ := (h_indep 1 ⟨le_rfl, hT⟩).isProbabilityMeasure
  have hμ_pos : 0 < eps / R ^ 2 := by positivity
  have hfHat_sc : StrongConvexOn univ (eps / R ^ 2) (regFun f (eps / R ^ 2) x₀) :=
    strongConvexOn_regFun_of_convexOn x₀ hf_conv
  have hfHat_sm : TauCeti.HasLipschitzGrad (M_f + eps / R ^ 2)
      (regFun f (eps / R ^ 2) x₀) (regGrad gf (eps / R ^ 2) x₀) :=
    hasLipschitzGrad_regFun x₀ hμ_pos.le hf_sm
  have hlam1_init' : ∀ ω, (regFun f (eps / R ^ 2) x₀ x₀ - fMin) / (-g x₀) ≤ lam 1 ω := fun ω ↦ by
    simpa [regFun_self] using hlam1_init ω
  have hconv := scsa_prob_convergence (μ_f := eps / R ^ 2) (M_f := M_f + eps / R ^ 2)
    (R := R_slater) (xStar := xHatStar) (eps := eps / 2) hT hμ_pos hL hlamStar0 hepsP hepsC
    hepsC_quarter hd_max hd_star hcompl hfHat_sc hfHat_sm hg_conv hg_sm hg_lip hsl hgHat_eq hn
    hsigma heps_pos hdelta hdelta_le hn_large h_indep h_sub hx₀ hlam1_pos hlam1_init' hfMin
    hinit_desc hlam1 hg1_eps4 hL_eta1 heta1 hlam_step hinner hx_step hL_eta heta heps_ucb hdist
    hK_bounds hnostop hTstop_bounds hstop heta_stop_p heta_stop_c heta_stop_quarter
  refine (measureReal_mono ?_).trans hconv
  intro ω hbad ⟨h1, h2, h3, hiter, _, hsol_reg⟩
  exact hbad ⟨h1, h2, h3, hiter, convex_reg_subopt_transfer hR heps hxStar_feas hdist_star hhat_min
    hsol_reg⟩

/-- **Repaired end-to-end sample complexity of Algorithm 2 (Theorem 15, `main.tex:1303, 2224`)**:
instantiates the wired Corollary 14 bound (`scsa_sgd_sample_complexity_le`) on Algorithm 2's
regularized objective `fHat = regFun f (eps / R^2) x₀` with `μ_f = eps / R^2` and stopping threshold
`c_stop * eps` (`0 < c_stop`, `0 < eps ≤ epsMax`), yielding an explicit `\tilde O(1 / ε^5)` bound on
the actual oracle-call sum `N₀ + ∑ t ∈ Icc 1 K, (N_A t + n t)`
(see `README.md` §8 and `Errata.lean`). -/
theorem convex_scsa_sample_complexity_O_eps_pow_five [CompleteSpace E] {K : ℕ}
    {N₀ M_f M_g L_g beta R R_slater lamStar eps epsMax c_stop sigma σHat L logUcb δ_sgd : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {x₀ xTilde : E} {lam gHat N_A n : ℕ → ℝ}
    (hK : 1 ≤ K) (hR : 0 < R) (heps : 0 < eps) (hepsMax : eps ≤ epsMax)
    (hc_stop : 0 < c_stop) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar)
    (hlogUcb : 0 ≤ logUcb) (hδ_sgd : 0 < δ_sgd)
    (hd_max : IsMaxOn (dualFun (regFun f (eps / R ^ 2) x₀) g) (Ici 0) lamStar)
    (hcompl : lamStar * g (primalOpt (regFun f (eps / R ^ 2) x₀) g lamStar) = 0)
    (hf_conv : ConvexOn ℝ univ f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) (hsl : HasSlaterPoint g xTilde beta)
    (hdist : ∀ t ∈ Icc 1 K, ‖primalOpt (regFun f (eps / R ^ 2) x₀) g (lam t) - xTilde‖ ≤ R_slater)
    (hlam_bounds : ∀ t ∈ Icc 1 (K + 1), lamStar ≤ lam t ∧ lam t ≤ lam 1)
    (hlam_step : ∀ t ∈ Icc 1 K,
      lam (t + 1) = scsaDualStep (eps / R ^ 2) L_g (lam t) (gHat t))
    (hsand : ∀ t ∈ Icc 1 K,
      -g (primalOpt (regFun f (eps / R ^ 2) x₀) g (lam t)) / 2 ≤ -gHat t ∧
        -gHat t ≤ 2 * (-g (primalOpt (regFun f (eps / R ^ 2) x₀) g (lam t))))
    (hnostop : ∀ t ∈ Icc 1 K, c_stop * eps < (-gHat t) * lam (t + 1))
    (hNA : ∀ t ∈ Finset.Icc 1 K,
      N_A t ≤ 2 * (L + σHat) ^ 2 /
        ((eps / R ^ 2) * ((eps / R ^ 2) * (-gHat t) ^ 2 / (128 * L_g ^ 2)) * δ_sgd) + 1)
    (hn : ∀ t ∈ Finset.Icc 1 K,
      n t ≤ 8 * sigma ^ 2 / ((-gHat t) / 8) ^ 2 * logUcb + 1) :
    let logSCSA : ℝ := max 0 (Real.log
      (max (2 * (-g (primalOpt (regFun f (eps / R ^ 2) x₀) g (lam 1))) * lam 1)
        (2 * L_g ^ 2 * lam 1 ^ 2 / (eps / R ^ 2)) / (c_stop * eps)))
    let C_outer : ℝ :=
      32 * L_g ^ 2 * lam 1 * R ^ 2 / beta + epsMax +
        128 * L_g ^ 2 * R_slater ^ 2 * ((M_f + epsMax / R ^ 2) + lam 1 * M_g) * R ^ 2 / beta ^ 2 *
          logSCSA
    let C_per : ℝ :=
      512 * sigma ^ 2 * lam 1 ^ 2 * logUcb * epsMax ^ 2 / c_stop ^ 2 + 2 * epsMax ^ 4 +
        256 * L_g ^ 2 * lam 1 ^ 2 * (L + σHat) ^ 2 * R ^ 4 / (c_stop ^ 2 * δ_sgd)
    N₀ + ∑ t ∈ Finset.Icc 1 K, (N_A t + n t) ≤ N₀ + C_outer * C_per / eps ^ 5 := by
  intro logSCSA C_outer C_per
  have hμ_pos : 0 < eps / R ^ 2 := by positivity
  have hbeta : 0 < beta := hsl.1
  have hfHat_sc : StrongConvexOn univ (eps / R ^ 2) (regFun f (eps / R ^ 2) x₀) :=
    strongConvexOn_regFun_of_convexOn x₀ hf_conv
  have hfHat_sm : TauCeti.HasLipschitzGrad (M_f + eps / R ^ 2)
      (regFun f (eps / R ^ 2) x₀) (regGrad gf (eps / R ^ 2) x₀) :=
    hasLipschitzGrad_regFun x₀ hμ_pos.le hf_sm
  have hbase := scsa_sgd_sample_complexity_le (N₀ := N₀) hK hμ_pos hL hlamStar0
    (mul_pos hc_stop heps) hlogUcb hδ_sgd hd_max hcompl hfHat_sc hfHat_sm hg_conv hg_sm hg_lip hsl
    hdist hlam_bounds hlam_step hsand hnostop hNA hn
  have hlam1_nn : 0 ≤ lam 1 := hlamStar0.trans (hlam_bounds 1 ⟨le_rfl, by omega⟩).1
  have hlog_nn : 0 ≤ logSCSA := le_max_left 0 _
  have hlog_le : Real.log
      (max (2 * (-g (primalOpt (regFun f (eps / R ^ 2) x₀) g (lam 1))) * lam 1)
        (2 * L_g ^ 2 * lam 1 ^ 2 / (eps / R ^ 2)) / (c_stop * eps)) ≤ logSCSA := le_max_right 0 _
  have houter_le :
      32 * L_g ^ 2 * lam 1 / (beta * (eps / R ^ 2)) + 1 +
        128 * L_g ^ 2 * R_slater ^ 2 * ((M_f + eps / R ^ 2) + lam 1 * M_g) /
          (beta ^ 2 * (eps / R ^ 2)) *
          Real.log (max (2 * (-g (primalOpt (regFun f (eps / R ^ 2) x₀) g (lam 1))) * lam 1)
            (2 * L_g ^ 2 * lam 1 ^ 2 / (eps / R ^ 2)) / (c_stop * eps)) ≤ C_outer / eps := by
    have ht1 : 32 * L_g ^ 2 * lam 1 / (beta * (eps / R ^ 2)) =
        (32 * L_g ^ 2 * lam 1 * R ^ 2 / beta) / eps := by
      field_simp [hR.ne', heps.ne', hbeta.ne']
    have ht2 : (1 : ℝ) ≤ epsMax / eps := (le_div_iff₀ heps).2 (by linarith)
    have hML_le : (M_f + eps / R ^ 2) + lam 1 * M_g ≤ (M_f + epsMax / R ^ 2) + lam 1 * M_g := by
      have hdiv : eps / R ^ 2 ≤ epsMax / R ^ 2 := div_le_div_of_nonneg_right hepsMax (by positivity)
      linarith
    have hML_nn : 0 ≤ (M_f + eps / R ^ 2) + lam 1 * M_g := by
      have : 0 ≤ M_f := hf_sm.nonneg
      have : 0 ≤ M_g := hg_sm.nonneg
      positivity
    have ht3_step1 :
        128 * L_g ^ 2 * R_slater ^ 2 * ((M_f + eps / R ^ 2) + lam 1 * M_g) /
            (beta ^ 2 * (eps / R ^ 2)) *
            Real.log (max (2 * (-g (primalOpt (regFun f (eps / R ^ 2) x₀) g (lam 1))) * lam 1)
              (2 * L_g ^ 2 * lam 1 ^ 2 / (eps / R ^ 2)) / (c_stop * eps)) ≤
          128 * L_g ^ 2 * R_slater ^ 2 * ((M_f + eps / R ^ 2) + lam 1 * M_g) /
            (beta ^ 2 * (eps / R ^ 2)) * logSCSA :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have ht3_step2 :
        128 * L_g ^ 2 * R_slater ^ 2 * ((M_f + eps / R ^ 2) + lam 1 * M_g) /
            (beta ^ 2 * (eps / R ^ 2)) * logSCSA ≤
          (128 * L_g ^ 2 * R_slater ^ 2 * ((M_f + epsMax / R ^ 2) + lam 1 * M_g) * R ^ 2 /
            beta ^ 2 * logSCSA) / eps := by
      have hfac :
          128 * L_g ^ 2 * R_slater ^ 2 * ((M_f + eps / R ^ 2) + lam 1 * M_g) /
            (beta ^ 2 * (eps / R ^ 2)) * logSCSA ≤
          128 * L_g ^ 2 * R_slater ^ 2 * ((M_f + epsMax / R ^ 2) + lam 1 * M_g) /
            (beta ^ 2 * (eps / R ^ 2)) * logSCSA := by
        gcongr
      refine hfac.trans_eq ?_
      field_simp [hR.ne', heps.ne', hbeta.ne']
    have hsplit : C_outer / eps =
        (32 * L_g ^ 2 * lam 1 * R ^ 2 / beta) / eps + epsMax / eps +
          (128 * L_g ^ 2 * R_slater ^ 2 * ((M_f + epsMax / R ^ 2) + lam 1 * M_g) * R ^ 2 /
            beta ^ 2 * logSCSA) / eps := by
      dsimp only [C_outer]; ring
    linarith [ht3_step1.trans ht3_step2]
  have hper_le :
      (512 * sigma ^ 2 * lam 1 ^ 2 / (c_stop * eps) ^ 2 * logUcb + 1) +
        (256 * L_g ^ 2 * lam 1 ^ 2 * (L + σHat) ^ 2 /
          ((eps / R ^ 2) ^ 2 * (c_stop * eps) ^ 2 * δ_sgd) + 1) ≤ C_per / eps ^ 4 := by
    have hepsMax_pos : 0 < epsMax := heps.trans_le hepsMax
    have hsq : eps ^ 2 ≤ epsMax ^ 2 := pow_le_pow_left₀ heps.le hepsMax 2
    have hpow4 : eps ^ 4 ≤ epsMax ^ 4 := pow_le_pow_left₀ heps.le hepsMax 4
    have hp1 : 512 * sigma ^ 2 * lam 1 ^ 2 / (c_stop * eps) ^ 2 * logUcb ≤
        (512 * sigma ^ 2 * lam 1 ^ 2 * logUcb * epsMax ^ 2 / c_stop ^ 2) / eps ^ 4 := by
      have heq : 512 * sigma ^ 2 * lam 1 ^ 2 / (c_stop * eps) ^ 2 * logUcb =
          (512 * sigma ^ 2 * lam 1 ^ 2 * logUcb * eps ^ 2 / c_stop ^ 2) / eps ^ 4 := by
        field_simp [hc_stop.ne', heps.ne']
      rw [heq]; gcongr
    have hp2 : (2 : ℝ) ≤ (2 * epsMax ^ 4) / eps ^ 4 :=
      (le_div_iff₀ (by positivity)).2 (by linarith)
    have hp3 : 256 * L_g ^ 2 * lam 1 ^ 2 * (L + σHat) ^ 2 /
          ((eps / R ^ 2) ^ 2 * (c_stop * eps) ^ 2 * δ_sgd) =
        (256 * L_g ^ 2 * lam 1 ^ 2 * (L + σHat) ^ 2 * R ^ 4 / (c_stop ^ 2 * δ_sgd)) / eps ^ 4 := by
      field_simp [hR.ne', hc_stop.ne', heps.ne', hδ_sgd.ne']
    have hsplit : C_per / eps ^ 4 =
        (512 * sigma ^ 2 * lam 1 ^ 2 * logUcb * epsMax ^ 2 / c_stop ^ 2) / eps ^ 4 +
          (2 * epsMax ^ 4) / eps ^ 4 +
          (256 * L_g ^ 2 * lam 1 ^ 2 * (L + σHat) ^ 2 * R ^ 4 / (c_stop ^ 2 * δ_sgd)) /
            eps ^ 4 := by
      dsimp only [C_per]; ring
    linarith
  have hper_nn : 0 ≤ (512 * sigma ^ 2 * lam 1 ^ 2 / (c_stop * eps) ^ 2 * logUcb + 1) +
      (256 * L_g ^ 2 * lam 1 ^ 2 * (L + σHat) ^ 2 /
        ((eps / R ^ 2) ^ 2 * (c_stop * eps) ^ 2 * δ_sgd) + 1) := by positivity
  have hCouter_nn : 0 ≤ C_outer / eps := by
    have : 0 ≤ M_f := hf_sm.nonneg
    have : 0 ≤ M_g := hg_sm.nonneg
    have : 0 ≤ epsMax := heps.le.trans hepsMax
    positivity
  have hprod :
      (32 * L_g ^ 2 * lam 1 / (beta * (eps / R ^ 2)) + 1 +
        128 * L_g ^ 2 * R_slater ^ 2 * ((M_f + eps / R ^ 2) + lam 1 * M_g) /
          (beta ^ 2 * (eps / R ^ 2)) *
          Real.log (max (2 * (-g (primalOpt (regFun f (eps / R ^ 2) x₀) g (lam 1))) * lam 1)
            (2 * L_g ^ 2 * lam 1 ^ 2 / (eps / R ^ 2)) / (c_stop * eps))) *
      ((512 * sigma ^ 2 * lam 1 ^ 2 / (c_stop * eps) ^ 2 * logUcb + 1) +
        (256 * L_g ^ 2 * lam 1 ^ 2 * (L + σHat) ^ 2 /
          ((eps / R ^ 2) ^ 2 * (c_stop * eps) ^ 2 * δ_sgd) + 1)) ≤
      C_outer * C_per / eps ^ 5 := by
    calc _ ≤ (C_outer / eps) * (C_per / eps ^ 4) :=
          mul_le_mul houter_le hper_le hper_nn hCouter_nn
      _ = C_outer * C_per / eps ^ 5 := by field_simp [heps.ne']
  linarith

end ConvexCase

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for a genuinely non-strongly-convex
smooth convex problem `f(x) = x₀` subject to `g(x) = ‖x‖^2 - 1 ≤ 0`: verifies that `f` is convex
and smooth but not strongly convex for any `c > 0`, that Algorithm 2's regularization
`regFun f (eps / R^2) x₀` with `x₀ = 0`, `R = 1`, `eps = 1 / 2` is `(1 / 2)`-strongly convex and
`(1 / 2)`-smooth, that `convex_reg_subopt_transfer` transfers `(1 / 4)`-optimality of the
regularized problem at `xT = (-3 / 4, 0)` to `(1 / 2)`-optimality of `f`, and that `projSGDStep`
and `projSGDAvg` remain inside `closedBall x₀ (1 / 2) ⊆ feasibleSet g`. -/
theorem sample_complexity_planar_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
    let xT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-3 / 4 : ℝ), 0]
    let xStep : EuclideanSpace ℝ (Fin 2) := projSGDStep x₀ (1 / 2) 1 x₀ (gf x₀)
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 0 f gf ∧
      (∀ c > 0, ¬ StrongConvexOn univ c f) ∧
      StrongConvexOn univ (1 / 2) (regFun f (1 / 2) x₀) ∧
      TauCeti.HasLipschitzGrad (1 / 2) (regFun f (1 / 2) x₀) (regGrad gf (1 / 2) x₀) ∧
      IsApproxFeasibleSol f g xStar xT (1 / 2) ∧
      xStep ∈ closedBall x₀ (1 / 2) ∧
      xStep ∈ feasibleSet g ∧
      projSGDAvg (fun _ ↦ xStep) 2 ∈ feasibleSet g := by
  intro f gf g x₀ xStar xT xStep
  have hf_conv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp [f]
  have hf_sm : TauCeti.HasLipschitzGrad 0 f gf := by
    refine ⟨le_rfl, fun x ↦ ?_, fun _ _ ↦ by simp [gf]⟩
    exact ((innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [f, PiLp.inner_apply, Fin.sum_univ_two])
  have hf_not_sc : ∀ c > 0, ¬ StrongConvexOn univ c f := by
    intro c hc hsc
    have hmid := hsc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (mem_univ (WithLp.toLp 2 ![(1 : ℝ), 0])) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![(1 : ℝ), 0]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    simp only [f, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      Matrix.cons_val_zero] at hmid
    rw [hnorm] at hmid
    linarith
  have hreg_sc : StrongConvexOn univ (1 / 2) (regFun f (1 / 2) x₀) :=
    strongConvexOn_regFun_of_convexOn x₀ hf_conv
  have hreg_sm : TauCeti.HasLipschitzGrad (1 / 2) (regFun f (1 / 2) x₀)
      (regGrad gf (1 / 2) x₀) := by
    simpa only [zero_add] using
      hasLipschitzGrad_regFun x₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hf_sm
  have hxStar_norm : ‖xStar‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [xStar]
  have hxStar_feas : xStar ∈ feasibleSet g := by
    rw [mem_feasibleSet_iff]; dsimp only [g]; linarith [hxStar_norm]
  have hxStar_dist : ‖xStar - x₀‖ ≤ 1 := by
    rw [show x₀ = 0 from rfl, sub_zero, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, hxStar_norm]
    norm_num
  have hhat_min : IsMinOn (regFun f ((1 / 2 : ℝ) / 1 ^ 2) x₀) (feasibleSet g) xStar := by
    intro y hy
    have hyn : ‖y‖ ^ 2 ≤ 1 := by
      have := mem_feasibleSet_iff.1 hy; dsimp only [g] at this; linarith
    have hy0_sq : (y 0) ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (y 1)]
    have hy0_ge : -1 ≤ y 0 := by nlinarith
    change regFun f ((1 / 2 : ℝ) / 1 ^ 2) x₀ xStar ≤ regFun f ((1 / 2 : ℝ) / 1 ^ 2) x₀ y
    rw [regFun_apply, regFun_apply, show x₀ = 0 from rfl, sub_zero, sub_zero, hxStar_norm]
    simp only [f, show xStar 0 = -1 from rfl]
    nlinarith [sq_nonneg (y 0 + 1)]
  have hxT_norm : ‖xT‖ ^ 2 = 9 / 16 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [xT]
    norm_num
  have hsol_reg : IsApproxFeasibleSol (regFun f ((1 / 2 : ℝ) / 1 ^ 2) x₀) g xStar xT
      ((1 / 2 : ℝ) / 2) := by
    refine ⟨?_, by change ‖xT‖ ^ 2 - 1 ≤ 0; linarith [hxT_norm]⟩
    rw [regFun_apply, regFun_apply, show x₀ = 0 from rfl, sub_zero, sub_zero, hxT_norm,
      hxStar_norm]
    simp only [f, show xT 0 = -3 / 4 from rfl, show xStar 0 = -1 from rfl]
    norm_num
  have hsol : IsApproxFeasibleSol f g xStar xT (1 / 2) :=
    convex_reg_subopt_transfer zero_lt_one (by norm_num) hxStar_feas hxStar_dist hhat_min hsol_reg
  have hxStep_ball : xStep ∈ closedBall x₀ (1 / 2) :=
    mem_closedBall_projSGDStep (by norm_num) 1 x₀ (gf x₀)
  have hball_feas : ∀ y ∈ closedBall x₀ (1 / 2), y ∈ feasibleSet g := fun y hy ↦ by
    rw [mem_closedBall_iff_norm, show x₀ = 0 from rfl, sub_zero] at hy
    have hsq : ‖y‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
    rw [mem_feasibleSet_iff]; dsimp only [g]; linarith
  have hxStep_feas : xStep ∈ feasibleSet g := hball_feas xStep hxStep_ball
  have havg_feas : projSGDAvg (fun _ ↦ xStep) 2 ∈ feasibleSet g :=
    hball_feas _ (mem_closedBall_projSGDAvg (by norm_num) fun _ _ ↦ hxStep_ball)
  exact ⟨hf_conv, hf_sm, hf_not_sc, hreg_sc, hreg_sm, hsol, hxStep_ball, hxStep_feas, havg_feas⟩

/-- **Noisy-oracle non-vacuity witness for `convex_scsa_prob_safety_and_convergence`**:
instantiating `convex_scsa_prob_safety_and_convergence` on `EuclideanSpace ℝ (Fin 2)` with the
genuinely non-strongly-convex objective `f(x) = (1 / 2) * (x₀ - 1)^2`, constraint
`g(x) = x₀ - 2`, regularization parameters `R = 1`, `eps = 1` (`μ_f = 1`), and i.i.d. standard
Gaussian noise `gaussianReal 0 1` on a product probability space demonstrates that all hypotheses
of `convex_scsa_prob_safety_and_convergence` hold jointly while the bad estimate event
`{ω | 0 ≤ gHat 1 ω}` has strictly positive probability. -/
theorem convex_scsa_prob_safety_and_convergence_noisy_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 - 1) ^ 2
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0 - 1, (0 : ℝ)]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - 2
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f gf ∧ (∀ c > 0, ¬ StrongConvexOn univ c f) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (x : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (lam gHat : ℕ → Ω → ℝ) (n : ℕ → ℕ)
        (G : ℕ → ℕ → Ω → ℝ) (innerQueries : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 2))
        (initQueries : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        (∀ t ∈ Icc 1 3, ∀ ω, gHat t ω = ucbEstimate (G t) (n t) 1 (3 : ℝ) (1 / 2) ω) ∧
        (∀ t ∈ Icc 1 3, iIndepFun (fun i : Fin (n t) ↦ fun ω ↦ G t i.1 ω - g (x t ω)) μ) ∧
        (∀ t ∈ Icc 1 3, ∀ i : Fin (n t),
          HasSubgaussianMGF (fun ω ↦ G t i.1 ω - g (x t ω)) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ μ) ∧
        (∀ ω, ∀ t ∈ Ico 1 3, lam (t + 1) ω = scsaDualStep (1 / 1 ^ 2) 1 (lam t ω) (gHat t ω)) ∧
        0 < μ.real {ω : Ω | 0 ≤ gHat 1 ω} ∧
        μ.real {ω : Ω | ¬ (
          (∀ t ∈ Icc 1 3, x t ω ∈ feasibleSet g) ∧
          (∀ t ∈ Ico 1 3, ∀ τ, innerQueries t τ ω ∈ feasibleSet g) ∧
          (∀ τ, initQueries τ ω ∈ feasibleSet g) ∧
          ((1 : ℕ) : ℝ) ≤ 32 * (1 : ℝ) ^ 2 * lam 1 ω / (2 * ((1 : ℝ) / 1 ^ 2)) + 1 +
            128 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * ((1 + (1 : ℝ) / 1 ^ 2) + lam 1 ω * 0) /
              ((2 : ℝ) ^ 2 * ((1 : ℝ) / 1 ^ 2)) *
              Real.log (max (2 * (-g (primalOpt (regFun f ((1 : ℝ) / 1 ^ 2) 0) g (lam 1 ω))) *
                  lam 1 ω)
                (2 * (1 : ℝ) ^ 2 * lam 1 ω ^ 2 / ((1 : ℝ) / 1 ^ 2)) / ((1 / 4 : ℝ) / 3)) ∧
          IsApproxFeasibleSol f g xStar (x 3 ω) 1)} ≤ (1 / 2 : ℝ) := by
  intro f gf g xStar
  let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
  let N : ℕ := 6000
  let Ω := Fin 3 × Fin N → ℝ
  let μ : Measure Ω := Measure.pi (fun _ : Fin 3 × Fin N ↦ gaussianReal 0 1)
  have hf_conv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    rw [show b = 1 - a by linarith]
    nlinarith [mul_nonneg ha (show 0 ≤ 1 - a by linarith), sq_nonneg (x 0 - y 0)]
  have hcoord0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])) x := fun x ↦
    ((innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])
  have hf_sm : TauCeti.HasLipschitzGrad 1 f gf := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h0 := (hcoord0 x).sub_const (1 : ℝ)
      have hfd : HasFDerivAt f _ x :=
        ((h0.fun_mul h0).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]; dsimp only [f]; ring)
      refine hfd.congr_fderiv ?_
      ext v; simp [gf, PiLp.inner_apply, Fin.sum_univ_two]; ring
    · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [gf, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 1 - y 1)]
  have hf_not_sc : ∀ c > 0, ¬ StrongConvexOn univ c f := by
    intro c hc hsc
    have hmid := hsc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (mem_univ (WithLp.toLp 2 ![(0 : ℝ), 1])) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![(0 : ℝ), 1]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    simp only [f, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      Matrix.cons_val_zero] at hmid
    rw [hnorm] at hmid; linarith
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [g, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]; linarith
  have hg_sm : TauCeti.HasLipschitzGrad 0 g gg :=
    ⟨le_rfl, fun x ↦ (hcoord0 x).sub_const (2 : ℝ), fun _ _ ↦ by simp [gg]⟩
  have hg_lip : HasLipschitzOn 1 g (feasibleSet g) := by
    refine ⟨zero_le_one, fun x _ y _ ↦ ?_⟩
    simpa [g, Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
  have hsl : HasSlaterPoint g 0 2 := ⟨by norm_num, by simp [g]⟩
  let fHat : EuclideanSpace ℝ (Fin 2) → ℝ := regFun f ((1 : ℝ) / 1 ^ 2) 0
  let xHatStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hfHat_sc : StrongConvexOn univ ((1 : ℝ) / 1 ^ 2) fHat :=
    strongConvexOn_regFun_of_convexOn 0 hf_conv
  have hfHat_sm : TauCeti.HasLipschitzGrad (1 + (1 : ℝ) / 1 ^ 2) fHat
      (regGrad gf ((1 : ℝ) / 1 ^ 2) 0) :=
    hasLipschitzGrad_regFun 0 (by norm_num) hf_sm
  have hfHat_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      fHat z = (z 0 - 1 / 2) ^ 2 + (1 / 2 : ℝ) * (z 1) ^ 2 + 1 / 4 := fun z ↦ by
    rw [show fHat z = regFun f ((1 : ℝ) / 1 ^ 2) 0 z from rfl, regFun_apply, sub_zero]
    dsimp only [f]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hxStar_feas : xStar ∈ feasibleSet g := by
    rw [mem_feasibleSet_iff]; change (1 : ℝ) - 2 ≤ 0; norm_num
  have hxStar_dist : ‖xStar - (0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
    rw [sub_zero, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]; simp [xStar]
  have hhat_min : IsMinOn fHat (feasibleSet g) xHatStar := fun z _ ↦ by
    change fHat xHatStar ≤ fHat z
    rw [hfHat_eq xHatStar, hfHat_eq z, show xHatStar 0 = 1 / 2 from rfl,
      show xHatStar 1 = 0 from rfl]
    nlinarith [sq_nonneg (z 0 - 1 / 2), sq_nonneg (z 1)]
  have hL_eq : ∀ (l : ℝ) (z : EuclideanSpace ℝ (Fin 2)), lagrangian fHat g z l =
      (z 0 - (1 - l) / 2) ^ 2 + (1 / 2 : ℝ) * (z 1) ^ 2 + 1 / 4 - l ^ 2 / 4 - 3 * l / 2 :=
    fun l z ↦ by rw [lagrangian_apply, hfHat_eq]; dsimp only [g]; ring
  have hmin_lam : ∀ l : ℝ,
      IsMinOn (fun z ↦ lagrangian fHat g z l) univ (WithLp.toLp 2 ![(1 - l) / 2, 0]) :=
    fun l z _ ↦ by
      change lagrangian fHat g (WithLp.toLp 2 ![(1 - l) / 2, 0]) l ≤ lagrangian fHat g z l
      rw [hL_eq, hL_eq, show (WithLp.toLp 2 ![(1 - l) / 2, (0 : ℝ)]) 0 = (1 - l) / 2 from rfl,
        show (WithLp.toLp 2 ![(1 - l) / 2, (0 : ℝ)]) 1 = 0 from rfl]
      nlinarith [sq_nonneg (z 0 - (1 - l) / 2), sq_nonneg (z 1)]
  have hopt_lam : ∀ {l : ℝ}, 0 ≤ l →
      primalOpt fHat g l = WithLp.toLp 2 ![(1 - l) / 2, 0] := fun {l} hl ↦ by
    have hL_sc : StrongConvexOn univ ((1 : ℝ) / 1 ^ 2) (fun z ↦ lagrangian fHat g z l) := by
      simpa [mul_zero, add_zero] using
        strongConvexOn_lagrangian hl hfHat_sc (strongConvexOn_zero.2 hg_conv)
    have hL_cont : Continuous (fun z ↦ lagrangian fHat g z l) :=
      (hasLipschitzGrad_lagrangian hl hfHat_sm hg_sm).continuous
    exact primalOpt_eq_of_isMinOn (by norm_num) hL_sc hL_cont (hmin_lam l)
  have hdual_eq : ∀ l : ℝ, dualFun fHat g l = 1 / 4 - l ^ 2 / 4 - 3 * l / 2 := fun l ↦ by
    rw [dualFun_eq_of_isMinOn (hmin_lam l), hL_eq,
      show (WithLp.toLp 2 ![(1 - l) / 2, (0 : ℝ)]) 0 = (1 - l) / 2 from rfl,
      show (WithLp.toLp 2 ![(1 - l) / 2, (0 : ℝ)]) 1 = 0 from rfl]
    ring
  have hd_max : IsMaxOn (dualFun fHat g) (Ici 0) 0 := fun l (hl : 0 ≤ l) ↦ by
    change dualFun fHat g l ≤ dualFun fHat g 0
    rw [hdual_eq l, hdual_eq 0]; nlinarith [sq_nonneg l]
  have hd_star : dualFun fHat g 0 = fHat xHatStar := by
    rw [hdual_eq 0, hfHat_eq xHatStar, show xHatStar 0 = 1 / 2 from rfl,
      show xHatStar 1 = 0 from rfl]; norm_num
  have hcompl : (0 : ℝ) * g (primalOpt fHat g 0) = 0 := zero_mul _
  let ξ : Fin 3 → ℕ → Ω → ℝ := fun k i ω ↦ if hi : i < N then ω (k, ⟨i, hi⟩) else 0
  let lam1 : Ω → ℝ := fun _ ↦ 3 / 10
  let x1 : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ primalOpt fHat g (lam1 ω)
  let G1 : ℕ → Ω → ℝ := fun i ω ↦ g (x1 ω) + ξ 0 i ω
  let gHat1 : Ω → ℝ := fun ω ↦ ucbEstimate G1 N 1 (3 : ℝ) (1 / 2) ω
  let lam2 : Ω → ℝ := fun ω ↦ scsaDualStep ((1 : ℝ) / 1 ^ 2) 1 (lam1 ω) (gHat1 ω)
  let x2 : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ primalOpt fHat g (lam2 ω)
  let G2 : ℕ → Ω → ℝ := fun i ω ↦ g (x2 ω) + ξ 1 i ω
  let gHat2 : Ω → ℝ := fun ω ↦ ucbEstimate G2 N 1 (3 : ℝ) (1 / 2) ω
  let lam3 : Ω → ℝ := fun ω ↦ scsaDualStep ((1 : ℝ) / 1 ^ 2) 1 (lam2 ω) (gHat2 ω)
  let x3 : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ primalOpt fHat g (lam3 ω)
  let G3 : ℕ → Ω → ℝ := fun i ω ↦ g (x3 ω) + ξ 2 i ω
  let gHat3 : Ω → ℝ := fun ω ↦ ucbEstimate G3 N 1 (3 : ℝ) (1 / 2) ω
  let lam : ℕ → Ω → ℝ := fun | 1 => lam1 | 2 => lam2 | 3 => lam3 | _ => fun _ ↦ 0
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ primalOpt fHat g (lam t ω)
  let G : ℕ → ℕ → Ω → ℝ := fun | 1 => G1 | 2 => G2 | 3 => G3 | _ => fun _ _ ↦ 0
  let gHat : ℕ → Ω → ℝ := fun | 1 => gHat1 | 2 => gHat2 | 3 => gHat3 | _ => fun _ ↦ 0
  let epsUcb : ℕ → ℝ := fun t ↦ if t = 1 then 1 / 4 else 1 / 8
  let n : ℕ → ℕ := fun _ ↦ N
  let eta : ℕ → Ω → ℝ := fun _ _ ↦ 0
  let innerQueries : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t _ ω ↦ x t ω
  let initQueries : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  have hlam_nonneg : ∀ t ω, 0 ≤ lam t ω := fun t ω ↦ by
    match t with
    | 1 => norm_num [lam, lam1]
    | 2 | 3 => exact scsaDualStep_nonneg _ _ _ _
    | 0 | _ + 4 => exact le_rfl
  have hg_primalOpt : ∀ {l : ℝ}, 0 ≤ l → g (primalOpt fHat g l) = -l / 2 - 3 / 2 :=
    fun {l} hl ↦ by
      rw [hopt_lam hl, show g (WithLp.toLp 2 ![(1 - l) / 2, (0 : ℝ)]) = (1 - l) / 2 - 2 from rfl]
      ring
  have hgHat_eq : ∀ t ∈ Icc 1 3, ∀ ω,
      gHat t ω = ucbEstimate (G t) (n t) 1 (3 : ℝ) (1 / 2) ω := fun t ht ω ↦ by
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2 ∨ t = 3) with
      rfl | rfl | rfl <;> rfl
  have hindep_all : iIndepFun (fun (p : Fin 3 × Fin N) (ω : Ω) ↦ ω p) μ :=
    iIndepFun_pi (μ := fun _ : Fin 3 × Fin N ↦ gaussianReal 0 1) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id
  have hindep_coord : ∀ k : Fin 3, iIndepFun (fun i : Fin N ↦ fun ω : Ω ↦ ω (k, i)) μ :=
    fun k ↦ hindep_all.precomp (g := fun i : Fin N ↦ (k, i)) (fun _ _ h ↦ by simpa using h)
  have h_indep : ∀ t ∈ Icc 1 3,
      iIndepFun (fun i : Fin (n t) ↦ fun ω ↦ G t i.1 ω - g (x t ω)) μ := by
    intro t ht
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2 ∨ t = 3) with
      rfl | rfl | rfl
    · have heq : (fun i : Fin N ↦ fun ω : Ω ↦ G 1 i.1 ω - g (x 1 ω)) =
          fun i : Fin N ↦ fun ω : Ω ↦ ω (0, i) := by
        ext i ω; have hi : (i : ℕ) < N := i.2; simp [G, G1, x, x1, lam, ξ, hi]
      simpa only [n, heq] using hindep_coord 0
    · have heq : (fun i : Fin N ↦ fun ω : Ω ↦ G 2 i.1 ω - g (x 2 ω)) =
          fun i : Fin N ↦ fun ω : Ω ↦ ω (1, i) := by
        ext i ω; have hi : (i : ℕ) < N := i.2; simp [G, G2, x, x2, lam, ξ, hi]
      simpa only [n, heq] using hindep_coord 1
    · have heq : (fun i : Fin N ↦ fun ω : Ω ↦ G 3 i.1 ω - g (x 3 ω)) =
          fun i : Fin N ↦ fun ω : Ω ↦ ω (2, i) := by
        ext i ω; have hi : (i : ℕ) < N := i.2; simp [G, G3, x, x3, lam, ξ, hi]
      simpa only [n, heq] using hindep_coord 2
  have hsub_coord : ∀ p : Fin 3 × Fin N,
      HasSubgaussianMGF (fun ω : Ω ↦ ω p) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ μ := fun p ↦ by
    have hlaw : HasLaw (fun ω : Ω ↦ ω p) (gaussianReal 0 1) μ :=
      ⟨(measurable_pi_apply p).aemeasurable, (measurePreserving_eval _ p).map_eq⟩
    rw [show (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 by ext; norm_num]
    exact hlaw.hasSubgaussianMGF
  have h_sub : ∀ t ∈ Icc 1 3, ∀ i : Fin (n t),
      HasSubgaussianMGF (fun ω ↦ G t i.1 ω - g (x t ω)) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ μ := by
    intro t ht i
    have hi : (i : ℕ) < N := i.2
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2 ∨ t = 3) with
      rfl | rfl | rfl
    · simpa [G, G1, x, x1, lam, ξ, hi] using hsub_coord (0, i)
    · simpa [G, G2, x, x2, lam, ξ, hi] using hsub_coord (1, i)
    · simpa [G, G3, x, x3, lam, ξ, hi] using hsub_coord (2, i)
  have hlam_step : ∀ ω, ∀ t ∈ Ico 1 3,
      lam (t + 1) ω = scsaDualStep ((1 : ℝ) / 1 ^ 2) 1 (lam t ω) (gHat t ω) := fun ω t ht ↦ by
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2) with rfl | rfl <;> rfl
  have hx_step : ∀ ω, ∀ t ∈ Ico 1 3, gHat t ω < 0 →
      x (t + 1) ω ∈ approxSafetySet (gHat t ω) 1 (x t ω) := by
    intro ω t ht hneg
    rw [mem_approxSafetySet_iff_norm, div_one]
    have hlt0 : 0 ≤ lam t ω := hlam_nonneg t ω
    have hlt1 : 0 ≤ lam (t + 1) ω := hlam_nonneg (t + 1) ω
    have hnorm : ‖x (t + 1) ω - x t ω‖ = |lam t ω - lam (t + 1) ω| / 2 := by
      dsimp only [x]
      rw [hopt_lam hlt1, hopt_lam hlt0,
        ← Real.sqrt_sq (div_nonneg (abs_nonneg _) zero_le_two), ← Real.sqrt_sq (norm_nonneg _)]
      congr 1; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, div_pow, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hnorm, hlam_step ω t ht]
    have hle : scsaDualStep ((1 : ℝ) / 1 ^ 2) 1 (lam t ω) (gHat t ω) ≤ lam t ω :=
      scsaDualStep_le hlt0 (by norm_num) hneg.le
    have hdiff : lam t ω - scsaDualStep ((1 : ℝ) / 1 ^ 2) 1 (lam t ω) (gHat t ω) ≤
        (((1 : ℝ) / 1 ^ 2) / (8 * 1 ^ 2)) * (-gHat t ω) :=
      sub_scsaDualStep_le ((1 : ℝ) / 1 ^ 2) 1 (lam t ω) (gHat t ω)
    rw [show (((1 : ℝ) / 1 ^ 2) / (8 * 1 ^ 2)) = 1 / 8 by norm_num] at hdiff
    rw [abs_of_nonneg (sub_nonneg.2 hle)]; linarith
  have hgood_bounds : ∀ ω,
      (∀ s ∈ Icc 1 3, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      (7 / 5 : ℝ) ≤ -gHat 1 ω ∧ (3 / 32 : ℝ) ≤ lam 2 ω ∧ lam 2 ω ≤ 1 / 8 ∧
        (91 / 64 : ℝ) ≤ -gHat 2 ω ∧ lam 3 ω = 0 := by
    intro ω hgood
    have hg1 : g (x 1 ω) = -33 / 20 := by
      dsimp only [x]; rw [hg_primalOpt (hlam_nonneg 1 ω)]; norm_num [lam, lam1]
    have h1 := hgood 1 ⟨by norm_num, by norm_num⟩
    have hgHat1_lo : -33 / 20 ≤ gHat 1 ω := by linarith [h1.1, hg1]
    have hgHat1_hi : gHat 1 ω ≤ -7 / 5 :=
      by linarith [h1.2, hg1, (by simp [epsUcb] : epsUcb 1 = 1 / 4)]
    have hlam2_eq : lam 2 ω = 3 / 10 + (1 / 8 : ℝ) * gHat 1 ω := by
      change scsaDualStep ((1 : ℝ) / 1 ^ 2) 1 (3 / 10) (gHat 1 ω) = _
      rw [scsaDualStep_apply, show ((1 : ℝ) / 1 ^ 2) / (8 * 1 ^ 2) = 1 / 8 by norm_num]
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ 3 / 10 + (1 / 8 : ℝ) * gHat 1 ω)]
    have hlam2_lo : (3 / 32 : ℝ) ≤ lam 2 ω := by linarith
    have hlam2_hi : lam 2 ω ≤ 1 / 8 := by linarith
    have hg2 : g (x 2 ω) = -lam 2 ω / 2 - 3 / 2 := by
      dsimp only [x]; exact hg_primalOpt (hlam_nonneg 2 ω)
    have h2 := hgood 2 ⟨by norm_num, by norm_num⟩
    have hgHat2_hi : gHat 2 ω ≤ -91 / 64 :=
      by linarith [h2.2, hg2, hlam2_lo, (by simp [epsUcb] : epsUcb 2 = 1 / 8)]
    have hlam3_zero : lam 3 ω = 0 := by
      change scsaDualStep ((1 : ℝ) / 1 ^ 2) 1 (lam 2 ω) (gHat 2 ω) = 0
      rw [scsaDualStep_apply, show ((1 : ℝ) / 1 ^ 2) / (8 * 1 ^ 2) = 1 / 8 by norm_num]
      exact max_eq_right (by linarith)
    exact ⟨by linarith, hlam2_lo, hlam2_hi, by linarith, hlam3_zero⟩
  have hlog12 : Real.log (2 * (3 : ℝ) / (1 / 2)) ≤ 11 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 * (3 : ℝ) / (1 / 2))
    linarith
  have hn_large : ∀ t ∈ Icc 1 3,
      8 * (1 : ℝ) ^ 2 / (epsUcb t) ^ 2 * Real.log (2 * (3 : ℝ) / (1 / 2)) ≤ (n t : ℝ) := by
    intro t _
    dsimp only [epsUcb, n]
    rw [show (N : ℝ) = 6000 by norm_num [N]]
    split_ifs
    · rw [show 8 * (1 : ℝ) ^ 2 / (1 / 4 : ℝ) ^ 2 = 128 by norm_num]; linarith
    · rw [show 8 * (1 : ℝ) ^ 2 / (1 / 8 : ℝ) ^ 2 = 512 by norm_num]; linarith
  have hprob := convex_scsa_prob_safety_and_convergence (E := EuclideanSpace ℝ (Fin 2))
    (Ω := Ω) (μ := μ) (T := 3) (by norm_num)
    (M_f := 1) (M_g := 0) (L_g := 1) (beta := 2) (R := 1) (R_slater := 1)
    (lamStar := 0) (fMin := 0) (sigma := 1) (delta := 1 / 2) (epsP := 0) (epsC := 1 / 4)
    (eps := 1) (f := f) (g := g) (gf := gf) (gg := gg) (x₀ := 0) (xStar := xStar)
    (xHatStar := xHatStar) (xTilde := 0) (x := x) (lam := lam) (gHat := gHat) (eta := eta)
    (epsUcb := epsUcb) (n := n) (G := G) (innerQueries := innerQueries) (initQueries := initQueries)
    (K := fun _ ↦ 1) (T_stop := fun _ ↦ 3) zero_lt_one zero_lt_one zero_lt_one le_rfl le_rfl
    (by norm_num) (by norm_num) hxStar_feas hxStar_dist hhat_min hd_max hd_star hcompl hf_conv
    hf_sm hg_conv hg_sm hg_lip hsl hgHat_eq (fun _ _ ↦ by norm_num [n, N]) zero_lt_one
    (fun t _ ↦ by dsimp only [epsUcb]; split_ifs <;> norm_num) (by norm_num) (by norm_num) hn_large
    h_indep h_sub (by simp [g]) (fun _ ↦ by norm_num [lam, lam1])
    (fun _ ↦ by simp [f, g, lam, lam1]; norm_num)
    (fun _ _ ↦ by simp [f, initQueries, regFun_apply])
    (fun _ _ ↦ le_rfl) (fun _ ↦ by norm_num [lam, lam1])
    (fun ω ↦ by
      have hg1 : g (x 1 ω) = -33 / 20 := by
        dsimp only [x]; rw [hg_primalOpt (hlam_nonneg 1 ω)]; norm_num [lam, lam1]
      dsimp only [epsUcb]; norm_num; linarith)
    (fun _ ↦ by simp [x, eta, fHat]) (fun _ _ ↦ by dsimp only [eta]; positivity) hlam_step
    (fun _ _ _ hneg _ ↦ by
      dsimp only [innerQueries]; rw [mem_approxSafetySet_iff, dist_self]; linarith)
    hx_step (fun _ _ _ _ ↦ by simp [x, eta, fHat]) (fun _ _ _ _ ↦ by dsimp only [eta]; positivity)
    (fun ω hgood t ht ↦ by
      obtain ⟨h1, _, _, h2, _⟩ := hgood_bounds ω hgood
      rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2) with rfl | rfl <;>
        · dsimp only [epsUcb]; norm_num; linarith)
    (fun ω _ t ht ↦ by
      have ht1 : t = 1 := le_antisymm ht.2 ht.1; subst ht1
      change ‖primalOpt fHat g (lam 1 ω) - 0‖ ≤ 1
      rw [hopt_lam (hlam_nonneg 1 ω), sub_zero, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, show lam 1 ω = 3 / 10 from rfl]
      simp; norm_num)
    (fun _ _ ↦ ⟨le_rfl, by norm_num⟩)
    (fun ω hgood t ht ↦ by
      have ht1 : t = 1 := le_antisymm ht.2 ht.1; subst ht1
      obtain ⟨h1, hlam2_lo, _, _, _⟩ := hgood_bounds ω hgood; nlinarith)
    (fun _ _ ↦ ⟨by norm_num, le_rfl⟩)
    (fun ω hgood ↦ by
      obtain ⟨_, _, _, _, hlam3⟩ := hgood_bounds ω hgood
      rw [hlam3, mul_zero]; norm_num)
    (fun _ _ ↦ by simp [eta]) (fun ω hgood ↦ Or.inl (hgood_bounds ω hgood).2.2.2.2)
    (fun _ _ ↦ by dsimp only [eta]; norm_num)
  have hbad_pos : 0 < μ.real {ω : Ω | 0 ≤ gHat 1 ω} := by
    let S : Fin 3 × Fin N → Set ℝ := fun p ↦ if p.1 = 0 then Ioo (3 : ℝ) 4 else univ
    have hsub_ev : Set.univ.pi S ⊆ {ω : Ω | 0 ≤ gHat 1 ω} := by
      intro ω hω
      change 0 ≤ ucbEstimate G1 N 1 (3 : ℝ) (1 / 2) ω
      rw [ucbEstimate_apply, ucbMean_apply]
      have hg1 : g (x1 ω) = -33 / 20 := by
        dsimp only [x1]; rw [hg_primalOpt (by norm_num [lam1])]; norm_num [lam1]
      have hsum_ge : (N : ℝ) * (27 / 20 : ℝ) ≤ ∑ i ∈ Finset.range N, G1 i ω := by
        calc (N : ℝ) * (27 / 20 : ℝ)
            = ∑ _i ∈ Finset.range N, (27 / 20 : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.range N, G1 i ω := Finset.sum_le_sum fun i hi ↦ by
                have hiN : i < N := Finset.mem_range.1 hi
                have hmem := hω (0, ⟨i, hiN⟩) (mem_univ _)
                simp only [S, ↓reduceIte] at hmem
                simp only [G1, ξ, hiN, ↓reduceDIte]
                linarith [hg1, hmem.1]
      have hmean_ge : (27 / 20 : ℝ) ≤ (∑ i ∈ Finset.range N, G1 i ω) / (N : ℝ) := by
        rw [le_div_iff₀ (by norm_num [N] : (0 : ℝ) < (N : ℝ))]; linarith
      have hrad_nn : 0 ≤ (1 / Real.sqrt (N : ℝ)) *
          Real.sqrt (2 * Real.log (2 * (3 : ℝ) / (1 / 2))) := by positivity
      linarith
    have hIoo_pos : 0 < gaussianReal 0 1 (Ioo (3 : ℝ) 4) := by
      rw [pos_iff_ne_zero]; intro h0
      have hv0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
      rw [Real.volume_Ioo] at hv0; norm_num at hv0
    have hpi_pos : 0 < μ (Set.univ.pi S) := by
      rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro p _; dsimp only [S]; split_ifs <;> first | exact hIoo_pos.ne' | simp
    exact (ENNReal.toReal_pos hpi_pos.ne' (measure_ne_top μ _)).trans_le (measureReal_mono hsub_ev)
  exact ⟨hf_conv, hf_sm, hf_not_sc, Ω, inferInstance, μ, inferInstance, x, lam, gHat, n, G,
    innerQueries, initQueries, hgHat_eq, h_indep, h_sub, hlam_step, hbad_pos, hprob⟩

end Witness

end Papers.arxiv_2505_09349

end
