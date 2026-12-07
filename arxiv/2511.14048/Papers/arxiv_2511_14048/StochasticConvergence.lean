module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Georgios Pantazis, Sergio
   Grammatico, Michael M. Zavlanos, Karl H. Johansson, "Wasserstein Distributionally Robust Nash
   Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach", arXiv:2511.14048,
   https://arxiv.org/abs/2511.14048. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2511_14048.StochasticContraction

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ergodic Convergence Guarantees for Stochastic DRNE Seeking

This module completes the formalization of Section 3.2 of Zifan Wang, Georgios Pantazis, Sergio
Grammatico, Michael M. Zavlanos, and Karl H. Johansson, *Wasserstein Distributionally Robust Nash
Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach* (`arXiv:2511.14048v2`), in Lean
with standard axioms (building on `Papers.arxiv_2511_14048.StochasticContraction`):

1. **Ergodic $\mathcal{O}(1/\sqrt{T} + \epsilon)$ convergence rates (Theorem 13)**: telescoped
   ergodic averages (`avg_expected_sq_dist_range_le`, `avg_expected_sq_dist_shifted_le`), the
   explicit $\eta_0 = 1/\sqrt{T}$ finite-time bound `avg_expected_sq_dist_inv_sqrt_le`, and the
   asymptotic `IsBigO` bound `exists_bigO_bound_avg_expected_sq_dist`.
2. **Sharpness counterexample**: explicit 1-agent smooth game
   (`counterexampleNoStrongMono_const_avg_sq_dist`) satisfying all hypotheses explicitly listed in
   Theorem 13 (Assumptions 5, 7, 10, compact supports, and gradient bound $U = 0$) and showing
   that strong monotonicity is required for Theorem 13's ergodic convergence guarantee.

## Main declarations

- `Papers.arxiv_2511_14048.avg_expected_sq_dist_range_le`,
  `Papers.arxiv_2511_14048.avg_expected_sq_dist_shifted_le`,
  `Papers.arxiv_2511_14048.avg_expected_sq_dist_inv_sqrt_le`,
  `Papers.arxiv_2511_14048.exists_bigO_bound_avg_expected_sq_dist`.
- `Papers.arxiv_2511_14048.counterexampleNoStrongMono_const_avg_sq_dist`.

## Source correspondence

Source file: `ifacconf.tex` (`\label{sec:algorithm}`, lines
389–449):

- Theorem 13 (`\label{thm:convergence}`, lines 389–448): `avg_expected_sq_dist_range_le`,
  `avg_expected_sq_dist_shifted_le`, `avg_expected_sq_dist_inv_sqrt_le`,
  `exists_bigO_bound_avg_expected_sq_dist`.

## Formalization Notes

1. **Missing strong monotonicity hypothesis in Theorem 13 (`ifacconf.tex`, lines 389–398)**:
   Theorem 13 lists only Assumptions 5, 7, and 10, omitting Assumption 11 (`\label{assump:4}`,
   strong monotonicity with
   $\bar{\mu} = \mu - \sqrt{N}\,\mu_\xi > 0$) even though line 439 divides by $\bar{\mu}$.
2. **Necessity of strong monotonicity (`ifacconf.tex`, lines 389–398)**:
   `counterexampleNoStrongMono_const_avg_sq_dist` exhibits a smooth 1-agent game on compact convex
   $X_0 = \Xi_0 = [-1, 1]$ with $f_0(x, \xi) = 0$ satisfying all hypotheses explicitly listed in
   Theorem 13's statement (with $U = 0$, $D = 2$, $\epsilon_0 = 0$) where $x^\star = 1$ is a
   Lagrangian DRNE and starting at $x_0 = -1$ produces $\frac{1}{T}\sum_{t=1}^T
   \mathbb{E}\|x_t - x^\star\|^2 = 4$ for every $T \ge 1$.
   See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_14048

section ConvergenceAnalysis

private lemma avg_eps_bound_le {N n : ℕ} {X : Fin N → Set (DecisionVec n)}
    {L_x ε : Fin N → ℝ} {xStar x' : JointDecision N n} {D : ℝ}
    (hLx : ∀ i, 0 ≤ L_x i) (hε : ∀ i, 0 ≤ ε i) (hx' : x' ∈ jointStrategySet X)
    (hX_bdd : ∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ D) :
    ∑ i : Fin N, L_x i * ε i * ‖x' i - xStar i‖ ≤ D * ∑ i : Fin N, L_x i * ε i := by
  calc ∑ i : Fin N, L_x i * ε i * ‖x' i - xStar i‖
      ≤ ∑ i : Fin N, L_x i * ε i * D := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          ((PiLp.norm_apply_le (x' - xStar) i).trans (hX_bdd x' hx'))
          (mul_nonneg (hLx i) (hε i))
    _ = D * ∑ i : Fin N, L_x i * ε i := by
        rw [← Finset.sum_mul, mul_comm]

/-- **Telescoped ergodic average convergence bound (times `t = 0, ..., T - 1`)**:
for any horizon `T ≥ 1`, positive strong monotonicity modulus `μBar > 0`, and positive constant
step size `η₀ > 0`,
$$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}\bigl[\|x_t - x^\star\|^2\bigr]
  \le \frac{\|x_0 - x^\star\|^2}{2 \eta_0 \bar{\mu} T}
    + \frac{D}{\bar{\mu}} \sum_{i=1}^N L_{x_i} \varepsilon_i
    + \frac{\eta_0 N U^2}{2 \bar{\mu}}.$$ -/
theorem avg_expected_sq_dist_range_le {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} (hX : IsStandingStrategySet X)
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam L_x ε : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m}
    {η₀ μBar D U : ℝ} {x₀ xStar : JointDecision N n}
    (hK : ∀ i, 0 < K i)
    (hx₀ : x₀ ∈ jointStrategySet X)
    (hxStar : IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam xStar)
    (hΞ_ne : ∀ i, (Ξ i).Nonempty)
    (hΞ_closed : ∀ i, IsClosed (Ξ i)) (hΞ_conv : ∀ i, Convex ℝ (Ξ i))
    (hlam : ∀ i, 0 < lam i)
    (hf_conc : ∀ i z', ConcaveOn ℝ (Ξ i) (f i z'))
    (hf_diff : ∀ i z', Differentiable ℝ (f i z'))
    (hf_conv_x : ∀ i z' ξ, ξ ∈ Ξ i →
      ConvexOn ℝ (X i) (fun y ↦ f i (updateDecision z' i y) ξ))
    {gx : Fin N → JointDecision N n → UncertaintyVec m → JointDecision N n}
    (hgrad_xi_cont : ∀ i z' ξ, ContinuousAt (fun w ↦ gradient (f i w) ξ) z')
    (hf_grad_x : ∀ i z' k, ∀ᶠ p in 𝓝 (z', innerMaxMap f Ξ lam i z' (ξSample i k)),
      HasGradientAt (fun w ↦ f i w p.2) (gx i p.1 p.2) p.1)
    (hgx_cont : ∀ i z' k,
      ContinuousAt (fun p : JointDecision N n × UncertaintyVec m ↦ gx i p.1 p.2)
        (z', innerMaxMap f Ξ lam i z' (ξSample i k)))
    (hLipX : IsOwnGradLipschitzInUncertainty X f Ξ L_x)
    (hLx : ∀ i, 0 ≤ L_x i)
    (hε : ∀ i, 0 ≤ ε i)
    (happrox : IsApproxInnerMaximizer X f Ξ lam ε approxMax)
    (hgrad_meas : ∀ i, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)))
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μBar
      (lagrangianPseudoGrad f Ξ ξSample lam))
    (hμBar : 0 < μBar)
    (hX_bdd : ∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ D)
    (hgrad_bdd : ∀ x ∈ jointStrategySet X, ∀ i : Fin N, ∀ ξ ∈ Ξ i,
      ‖gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ) (x i)‖ ≤ U)
    (hη : 0 < η₀) {T : ℕ} (hT : 0 < T) :
    let η : Fin N → ℝ := fun _ ↦ η₀
    let P := trajectoryMeasure ξSample
    let x := algoIterates X hX f η approxMax x₀
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂P ≤
      ‖x₀ - xStar‖ ^ 2 / (2 * η₀ * μBar * (T : ℝ))
        + D * (∑ i : Fin N, L_x i * ε i) / μBar
        + η₀ * ((N : ℝ) * U ^ 2) / (2 * μBar) := by
  intro η P x
  have : IsProbabilityMeasure (stepSampleMeasure ξSample) :=
    isProbabilityMeasure_stepSampleMeasure ξSample hK
  have : IsProbabilityMeasure P := isProbabilityMeasure_trajectoryMeasure ξSample hK
  let e : ℕ → ℝ := fun t ↦ ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂P
  let epsTerm : ℝ := D * ∑ i : Fin N, L_x i * ε i
  have he_nonneg : ∀ t, 0 ≤ e t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have he0 : e 0 = ‖x₀ - xStar‖ ^ 2 := by
    dsimp only [e, x]
    simp_rw [algoIterates_zero]
    rw [integral_const, probReal_univ, one_smul]
  have hstep : ∀ t : ℕ,
      2 * η₀ * μBar * e t ≤ e t - e (t + 1) + 2 * η₀ * epsTerm + η₀ ^ 2 * ((N : ℝ) * U ^ 2) := by
    intro t
    have hcontract := integral_norm_algoIterates_succ_sub_sq_le hX hK hx₀ hxStar hΞ_ne
      hΞ_closed hΞ_conv hlam hf_conc hf_diff hf_conv_x hgrad_xi_cont hf_grad_x hgx_cont
      hLipX hLx happrox hgrad_meas hstrong hX_bdd hgrad_bdd hη.le t
    have hmeas_x : Measurable (fun ω ↦ x ω t) :=
      measurable_algoIterates hX (fun i ↦ (happrox i).1) hgrad_meas x₀ t
    have hsum_meas : Measurable (fun ω : SamplePath N m ↦
        ∑ i : Fin N, L_x i * ε i * ‖x ω t i - xStar i‖) := by
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      have hi : Measurable (fun ω ↦ ‖x ω t i - xStar i‖) :=
        (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ DecisionVec n) i).measurable.comp
          hmeas_x).sub_const _).norm
      exact hi.const_mul (L_x i * ε i)
    have hsum_int : Integrable (fun ω : SamplePath N m ↦
        ∑ i : Fin N, L_x i * ε i * ‖x ω t i - xStar i‖) P :=
      integrable_of_bounded_measurable hsum_meas fun ω ↦ by
        calc ‖∑ i : Fin N, L_x i * ε i * ‖x ω t i - xStar i‖‖
            ≤ ∑ i : Fin N, ‖L_x i * ε i * ‖x ω t i - xStar i‖‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin N, L_x i * ε i * D := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hLx i) (hε i)) (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_left
                ((PiLp.norm_apply_le (x ω t - xStar) i).trans
                  (hX_bdd _ (algoIterates_mem_jointStrategySet hX f η approxMax hx₀ ω t)))
                (mul_nonneg (hLx i) (hε i))
    have heps_int :
        ∫ ω, (∑ i : Fin N, L_x i * ε i * ‖x ω t i - xStar i‖) ∂P ≤ epsTerm := by
      calc ∫ ω, (∑ i : Fin N, L_x i * ε i * ‖x ω t i - xStar i‖) ∂P
          ≤ ∫ _ : SamplePath N m, epsTerm ∂P :=
            integral_mono hsum_int (integrable_const _) fun ω ↦
              avg_eps_bound_le hLx hε (algoIterates_mem_jointStrategySet hX f η approxMax hx₀ ω t)
                hX_bdd
        _ = epsTerm := by simp
    have hmul_eps :
        2 * η₀ * ∫ ω, (∑ i : Fin N, L_x i * ε i * ‖x ω t i - xStar i‖) ∂P ≤ 2 * η₀ * epsTerm :=
      mul_le_mul_of_nonneg_left heps_int (by positivity)
    change e (t + 1) ≤ (1 - 2 * η₀ * μBar) * e t +
        2 * η₀ * ∫ ω, (∑ i : Fin N, L_x i * ε i * ‖x ω t i - xStar i‖) ∂P +
        η₀ ^ 2 * ((N : ℝ) * U ^ 2) at hcontract
    linarith
  have hsum_step : (2 * η₀ * μBar) * ∑ t ∈ Finset.range T, e t ≤
      (e 0 - e T) + (T : ℝ) * (2 * η₀ * epsTerm + η₀ ^ 2 * ((N : ℝ) * U ^ 2)) := by
    have hsum1 : ∑ t ∈ Finset.range T, 2 * η₀ * μBar * e t ≤
        ∑ t ∈ Finset.range T,
          (e t - e (t + 1) + (2 * η₀ * epsTerm + η₀ ^ 2 * ((N : ℝ) * U ^ 2))) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      linarith [hstep t]
    have htel : ∑ t ∈ Finset.range T, (e t - e (t + 1)) = e 0 - e T := by
      simpa using Finset.sum_range_sub' e T
    rw [← Finset.mul_sum] at hsum1
    rw [Finset.sum_add_distrib, htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1
    linarith
  have hsum_le : (2 * η₀ * μBar) * ∑ t ∈ Finset.range T, e t ≤
      ‖x₀ - xStar‖ ^ 2 + (T : ℝ) * (2 * η₀ * epsTerm + η₀ ^ 2 * ((N : ℝ) * U ^ 2)) := by
    linarith [he_nonneg T, he0]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hden_pos : 0 < 2 * η₀ * μBar * (T : ℝ) := by positivity
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, e t
      = ((2 * η₀ * μBar) * ∑ t ∈ Finset.range T, e t) / (2 * η₀ * μBar * (T : ℝ)) := by
        field_simp [hden_pos.ne']
    _ ≤ (‖x₀ - xStar‖ ^ 2 + (T : ℝ) * (2 * η₀ * epsTerm + η₀ ^ 2 * ((N : ℝ) * U ^ 2))) /
          (2 * η₀ * μBar * (T : ℝ)) :=
        div_le_div_of_nonneg_right hsum_le hden_pos.le
    _ = ‖x₀ - xStar‖ ^ 2 / (2 * η₀ * μBar * (T : ℝ)) + epsTerm / μBar +
          η₀ * ((N : ℝ) * U ^ 2) / (2 * μBar) := by
        field_simp [hden_pos.ne', hμBar.ne', hT_pos.ne', hη.ne']
        ring

/-- **Shifted ergodic average bound (`t = 1, ..., T`)**: matching the paper's 1-indexed sum
$\frac{1}{T} \sum_{t=1}^T \mathbb{E}[\|x_t - x^\star\|^2]$, bounded via
`avg_expected_sq_dist_range_le` and `‖x_T - x^\star\|^2 ≤ D^2`. -/
theorem avg_expected_sq_dist_shifted_le {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} (hX : IsStandingStrategySet X)
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam L_x ε : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m}
    {η₀ μBar D U : ℝ} {x₀ xStar : JointDecision N n}
    (hK : ∀ i, 0 < K i)
    (hx₀ : x₀ ∈ jointStrategySet X)
    (hxStar : IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam xStar)
    (hΞ_ne : ∀ i, (Ξ i).Nonempty)
    (hΞ_closed : ∀ i, IsClosed (Ξ i)) (hΞ_conv : ∀ i, Convex ℝ (Ξ i))
    (hlam : ∀ i, 0 < lam i)
    (hf_conc : ∀ i z', ConcaveOn ℝ (Ξ i) (f i z'))
    (hf_diff : ∀ i z', Differentiable ℝ (f i z'))
    (hf_conv_x : ∀ i z' ξ, ξ ∈ Ξ i →
      ConvexOn ℝ (X i) (fun y ↦ f i (updateDecision z' i y) ξ))
    {gx : Fin N → JointDecision N n → UncertaintyVec m → JointDecision N n}
    (hgrad_xi_cont : ∀ i z' ξ, ContinuousAt (fun w ↦ gradient (f i w) ξ) z')
    (hf_grad_x : ∀ i z' k, ∀ᶠ p in 𝓝 (z', innerMaxMap f Ξ lam i z' (ξSample i k)),
      HasGradientAt (fun w ↦ f i w p.2) (gx i p.1 p.2) p.1)
    (hgx_cont : ∀ i z' k,
      ContinuousAt (fun p : JointDecision N n × UncertaintyVec m ↦ gx i p.1 p.2)
        (z', innerMaxMap f Ξ lam i z' (ξSample i k)))
    (hLipX : IsOwnGradLipschitzInUncertainty X f Ξ L_x)
    (hLx : ∀ i, 0 ≤ L_x i)
    (hε : ∀ i, 0 ≤ ε i)
    (happrox : IsApproxInnerMaximizer X f Ξ lam ε approxMax)
    (hgrad_meas : ∀ i, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)))
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μBar
      (lagrangianPseudoGrad f Ξ ξSample lam))
    (hμBar : 0 < μBar)
    (hX_bdd : ∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ D)
    (hgrad_bdd : ∀ x ∈ jointStrategySet X, ∀ i : Fin N, ∀ ξ ∈ Ξ i,
      ‖gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ) (x i)‖ ≤ U)
    (hη : 0 < η₀) {T : ℕ} (hT : 0 < T) :
    let η : Fin N → ℝ := fun _ ↦ η₀
    let P := trajectoryMeasure ξSample
    let x := algoIterates X hX f η approxMax x₀
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖x ω (t + 1) - xStar‖ ^ 2 ∂P ≤
      D ^ 2 / (T : ℝ)
        + D ^ 2 / (2 * η₀ * μBar * (T : ℝ))
        + D * (∑ i : Fin N, L_x i * ε i) / μBar
        + η₀ * ((N : ℝ) * U ^ 2) / (2 * μBar) := by
  intro η P x
  have : IsProbabilityMeasure (stepSampleMeasure ξSample) :=
    isProbabilityMeasure_stepSampleMeasure ξSample hK
  have : IsProbabilityMeasure P := isProbabilityMeasure_trajectoryMeasure ξSample hK
  let e : ℕ → ℝ := fun t ↦ ∫ ω, ‖x ω t - xStar‖ ^ 2 ∂P
  have hshift : ∑ t ∈ Finset.range T, e (t + 1) =
      (∑ t ∈ Finset.range T, e t) - e 0 + e T := by
    have htel := Finset.sum_range_sub' e T
    rw [Finset.sum_sub_distrib] at htel
    linarith
  have he0_nonneg : 0 ≤ e 0 := integral_nonneg fun _ ↦ sq_nonneg _
  have heT_le : e T ≤ D ^ 2 := by
    have hmeasT : Measurable (fun ω ↦ ‖x ω T - xStar‖ ^ 2) :=
      (((measurable_algoIterates hX (fun i ↦ (happrox i).1) hgrad_meas x₀ T).sub_const
        xStar).norm).pow_const 2
    have hintT : Integrable (fun ω ↦ ‖x ω T - xStar‖ ^ 2) P :=
      integrable_of_bounded_measurable hmeasT fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (hX_bdd _ (algoIterates_mem_jointStrategySet hX f η approxMax hx₀ ω T)) 2
    calc e T ≤ ∫ _ : SamplePath N m, D ^ 2 ∂P :=
          integral_mono hintT (integrable_const _) fun ω ↦
            pow_le_pow_left₀ (norm_nonneg _)
              (hX_bdd _ (algoIterates_mem_jointStrategySet hX f η approxMax hx₀ ω T)) 2
      _ = D ^ 2 := by simp
  have hrange := avg_expected_sq_dist_range_le hX hK hx₀ hxStar hΞ_ne hΞ_closed hΞ_conv
    hlam hf_conc hf_diff hf_conv_x hgrad_xi_cont hf_grad_x hgx_cont hLipX hLx hε happrox
    hgrad_meas hstrong hμBar hX_bdd hgrad_bdd hη hT
  have hx0_le : ‖x₀ - xStar‖ ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hX_bdd x₀ hx₀) 2
  have hden_pos : 0 < 2 * η₀ * μBar * (T : ℝ) := by positivity
  have hx0_div : ‖x₀ - xStar‖ ^ 2 / (2 * η₀ * μBar * (T : ℝ)) ≤
      D ^ 2 / (2 * η₀ * μBar * (T : ℝ)) :=
    div_le_div_of_nonneg_right hx0_le hden_pos.le
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, e (t + 1)
      ≤ (T : ℝ)⁻¹ * ((∑ t ∈ Finset.range T, e t) + D ^ 2) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hT_pos.le)
    _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, e t + D ^ 2 / (T : ℝ) := by ring
    _ ≤ _ := by linarith [hrange, hx0_div]

/-- **Theorem 13 (Explicit $\eta_0 = 1/\sqrt{T}$ rate)**: taking uniform step size
$\eta_0 = 1 / \sqrt{T}$ in `avg_expected_sq_dist_shifted_le` yields the explicit finite-time bound
$$\frac{1}{T}\sum_{t=1}^T \mathbb{E}\bigl[\|x_t - x^\star\|^2\bigr]
  \le \frac{D^2}{T}
    + \frac{D^2 + N U^2}{2 \bar{\mu} \sqrt{T}}
    + \frac{D}{\bar{\mu}} \sum_{i=1}^N L_{x_i} \varepsilon_i.$$ -/
theorem avg_expected_sq_dist_inv_sqrt_le {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} (hX : IsStandingStrategySet X)
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam L_x ε : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m}
    {μBar D U : ℝ} {x₀ xStar : JointDecision N n}
    (hK : ∀ i, 0 < K i)
    (hx₀ : x₀ ∈ jointStrategySet X)
    (hxStar : IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam xStar)
    (hΞ_ne : ∀ i, (Ξ i).Nonempty)
    (hΞ_closed : ∀ i, IsClosed (Ξ i)) (hΞ_conv : ∀ i, Convex ℝ (Ξ i))
    (hlam : ∀ i, 0 < lam i)
    (hf_conc : ∀ i z', ConcaveOn ℝ (Ξ i) (f i z'))
    (hf_diff : ∀ i z', Differentiable ℝ (f i z'))
    (hf_conv_x : ∀ i z' ξ, ξ ∈ Ξ i →
      ConvexOn ℝ (X i) (fun y ↦ f i (updateDecision z' i y) ξ))
    {gx : Fin N → JointDecision N n → UncertaintyVec m → JointDecision N n}
    (hgrad_xi_cont : ∀ i z' ξ, ContinuousAt (fun w ↦ gradient (f i w) ξ) z')
    (hf_grad_x : ∀ i z' k, ∀ᶠ p in 𝓝 (z', innerMaxMap f Ξ lam i z' (ξSample i k)),
      HasGradientAt (fun w ↦ f i w p.2) (gx i p.1 p.2) p.1)
    (hgx_cont : ∀ i z' k,
      ContinuousAt (fun p : JointDecision N n × UncertaintyVec m ↦ gx i p.1 p.2)
        (z', innerMaxMap f Ξ lam i z' (ξSample i k)))
    (hLipX : IsOwnGradLipschitzInUncertainty X f Ξ L_x)
    (hLx : ∀ i, 0 ≤ L_x i)
    (hε : ∀ i, 0 ≤ ε i)
    (happrox : IsApproxInnerMaximizer X f Ξ lam ε approxMax)
    (hgrad_meas : ∀ i, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)))
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μBar
      (lagrangianPseudoGrad f Ξ ξSample lam))
    (hμBar : 0 < μBar)
    (hX_bdd : ∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ D)
    (hgrad_bdd : ∀ x ∈ jointStrategySet X, ∀ i : Fin N, ∀ ξ ∈ Ξ i,
      ‖gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ) (x i)‖ ≤ U)
    {T : ℕ} (hT : 0 < T) :
    let η : Fin N → ℝ := fun _ ↦ (Real.sqrt T)⁻¹
    let P := trajectoryMeasure ξSample
    let x := algoIterates X hX f η approxMax x₀
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖x ω (t + 1) - xStar‖ ^ 2 ∂P ≤
      D ^ 2 / (T : ℝ)
        + (D ^ 2 + (N : ℝ) * U ^ 2) / (2 * μBar * Real.sqrt T)
        + D * (∑ i : Fin N, L_x i * ε i) / μBar := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hη : 0 < (Real.sqrt T)⁻¹ := inv_pos.mpr hsqrt_pos
  have hshifted := avg_expected_sq_dist_shifted_le hX hK hx₀ hxStar hΞ_ne hΞ_closed
    hΞ_conv hlam hf_conc hf_diff hf_conv_x hgrad_xi_cont hf_grad_x hgx_cont hLipX hLx hε
    happrox hgrad_meas hstrong hμBar hX_bdd hgrad_bdd hη hT
  have hrew1 : D ^ 2 / (2 * (Real.sqrt T)⁻¹ * μBar * (T : ℝ)) =
      D ^ 2 / (2 * μBar * Real.sqrt T) := by
    have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    calc D ^ 2 / (2 * (Real.sqrt T)⁻¹ * μBar * (T : ℝ))
        = D ^ 2 * Real.sqrt T / (2 * μBar * (T : ℝ)) := by
          field_simp [hsqrt_pos.ne', hμBar.ne', hT_pos.ne']
      _ = D ^ 2 * Real.sqrt T / (2 * μBar * (Real.sqrt T * Real.sqrt T)) := by
          rw [hsq]
      _ = D ^ 2 / (2 * μBar * Real.sqrt T) := by
          field_simp [hsqrt_pos.ne', hμBar.ne']
  have hrew2 : (Real.sqrt T)⁻¹ * ((N : ℝ) * U ^ 2) / (2 * μBar) =
      ((N : ℝ) * U ^ 2) / (2 * μBar * Real.sqrt T) := by
    field_simp [hsqrt_pos.ne', hμBar.ne']
  rw [hrew1, hrew2] at hshifted
  calc _ ≤ _ := hshifted
    _ = _ := by ring

/-- **Theorem 13 (Asymptotic `IsBigO` ergodic rate)**: subtracting the asymptotic inner-accuracy
floor `errFloor := D * (∑ i, L_x i * ε i) / μBar`, the excess ergodic squared error with step size
`η₀ = 1 / √T` satisfies `excess(T) = O(1 / √T)` as `T → atTop`. -/
theorem exists_bigO_bound_avg_expected_sq_dist {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} (hX : IsStandingStrategySet X)
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam L_x ε : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m}
    {μBar D U : ℝ} {x₀ xStar : JointDecision N n}
    (hK : ∀ i, 0 < K i)
    (hx₀ : x₀ ∈ jointStrategySet X)
    (hxStar : IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam xStar)
    (hΞ_ne : ∀ i, (Ξ i).Nonempty)
    (hΞ_closed : ∀ i, IsClosed (Ξ i)) (hΞ_conv : ∀ i, Convex ℝ (Ξ i))
    (hlam : ∀ i, 0 < lam i)
    (hf_conc : ∀ i z', ConcaveOn ℝ (Ξ i) (f i z'))
    (hf_diff : ∀ i z', Differentiable ℝ (f i z'))
    (hf_conv_x : ∀ i z' ξ, ξ ∈ Ξ i →
      ConvexOn ℝ (X i) (fun y ↦ f i (updateDecision z' i y) ξ))
    {gx : Fin N → JointDecision N n → UncertaintyVec m → JointDecision N n}
    (hgrad_xi_cont : ∀ i z' ξ, ContinuousAt (fun w ↦ gradient (f i w) ξ) z')
    (hf_grad_x : ∀ i z' k, ∀ᶠ p in 𝓝 (z', innerMaxMap f Ξ lam i z' (ξSample i k)),
      HasGradientAt (fun w ↦ f i w p.2) (gx i p.1 p.2) p.1)
    (hgx_cont : ∀ i z' k,
      ContinuousAt (fun p : JointDecision N n × UncertaintyVec m ↦ gx i p.1 p.2)
        (z', innerMaxMap f Ξ lam i z' (ξSample i k)))
    (hLipX : IsOwnGradLipschitzInUncertainty X f Ξ L_x)
    (hLx : ∀ i, 0 ≤ L_x i)
    (hε : ∀ i, 0 ≤ ε i)
    (happrox : IsApproxInnerMaximizer X f Ξ lam ε approxMax)
    (hgrad_meas : ∀ i, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)))
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μBar
      (lagrangianPseudoGrad f Ξ ξSample lam))
    (hμBar : 0 < μBar)
    (hX_bdd : ∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ D)
    (hgrad_bdd : ∀ x ∈ jointStrategySet X, ∀ i : Fin N, ∀ ξ ∈ Ξ i,
      ‖gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ) (x i)‖ ≤ U) :
    let P := trajectoryMeasure ξSample
    let errFloor : ℝ := D * (∑ i : Fin N, L_x i * ε i) / μBar
    let avgErr : ℕ → ℝ := fun T ↦
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖algoIterates X hX f (fun _ ↦ (Real.sqrt T)⁻¹) approxMax x₀ ω (t + 1) - xStar‖ ^ 2 ∂P
    (fun T : ℕ ↦ max (avgErr T - errFloor) 0) =O[atTop] (fun T : ℕ ↦ (Real.sqrt T)⁻¹) ∧
    (∀ᶠ T in atTop, avgErr T ≤
      (D ^ 2 + (D ^ 2 + (N : ℝ) * U ^ 2) / (2 * μBar)) * (Real.sqrt T)⁻¹ + errFloor) := by
  intro P errFloor avgErr
  have hbound_eventually : ∀ᶠ T in atTop, avgErr T ≤
      (D ^ 2 + (D ^ 2 + (N : ℝ) * U ^ 2) / (2 * μBar)) * (Real.sqrt T)⁻¹ + errFloor := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : 0 < T := hT
    have hT_real : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_ge : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr hT_real
    have hinv_le : (T : ℝ)⁻¹ ≤ (Real.sqrt T)⁻¹ := by
      have h1 : Real.sqrt T ≤ T := by
        calc Real.sqrt T = 1 * Real.sqrt T := (one_mul _).symm
          _ ≤ Real.sqrt T * Real.sqrt T := mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_pos.le
          _ = (T : ℝ) := Real.mul_self_sqrt (by linarith)
      exact inv_anti₀ hsqrt_pos h1
    have hbound := avg_expected_sq_dist_inv_sqrt_le hX hK hx₀ hxStar hΞ_ne hΞ_closed
      hΞ_conv hlam hf_conc hf_diff hf_conv_x hgrad_xi_cont hf_grad_x hgx_cont hLipX hLx hε
      happrox hgrad_meas hstrong hμBar hX_bdd hgrad_bdd hT_pos
    have h1 : D ^ 2 / (T : ℝ) ≤ D ^ 2 * (Real.sqrt T)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv_le (sq_nonneg D)
    have h2 : (D ^ 2 + (N : ℝ) * U ^ 2) / (2 * μBar * Real.sqrt T) =
        ((D ^ 2 + (N : ℝ) * U ^ 2) / (2 * μBar)) * (Real.sqrt T)⁻¹ := by
      ring
    linarith [hbound, h1, h2]
  refine ⟨?_, hbound_eventually⟩
  refine Asymptotics.isBigO_iff.mpr ⟨D ^ 2 + (D ^ 2 + (N : ℝ) * U ^ 2) / (2 * μBar), ?_⟩
  filter_upwards [hbound_eventually, Filter.eventually_ge_atTop 1] with T hT hT1
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by positivity)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) (mul_nonneg (by positivity) (inv_nonneg.mpr hsqrt_pos.le))

end ConvergenceAnalysis

/-! ### Counterexample: Necessity of Strong Monotonicity in Theorem 13 -/

section CounterexampleNoStrongMono

/-- Smooth 1-player counterexample demonstrating that Theorem 13 requires strong monotonicity
(`IsNominalStrongMonotone` with $\mu - \sqrt{N}\,\mu_\xi > 0$), which is omitted from the theorem
statement in the paper (`ifacconf.tex`, lines 389–398):
with $N = 1, n = 1, m = 1$, compact convex $X_0 = \Xi_0 = [-1, 1]$, zero cost $f_0(x, \xi) = 0$,
$\lambda_0 = 1$, $\varepsilon_0 = 0$, $x^\star = 1$ is a Lagrangian DRNE, every hypothesis
explicitly listed in Theorem 13 holds (`IsStandingStrategySet`, `IsStandingCostConcave`,
`IsCrossGradientLipschitz` with $L_{\xi_0} = 0$, `IsOwnGradLipschitzInUncertainty` with
$L_{x_0} = 0$, compact supports, gradient bound $U = 0$, and $D = 2$), and starting at $x_0 = -1$
gives $x_t = -1$ and $\frac{1}{T}\sum_{t=1}^T \mathbb{E}\|x_t - x^\star\|^2 = 4$ for every
$T \ge 1$. -/
theorem counterexampleNoStrongMono_const_avg_sq_dist :
    let X : Fin 1 → Set (DecisionVec 1) :=
      fun _ ↦ {x : DecisionVec 1 | -1 ≤ x 0 ∧ x 0 ≤ 1}
    let Ξ : Fin 1 → Set (UncertaintyVec 1) :=
      fun _ ↦ {ξ : UncertaintyVec 1 | -1 ≤ ξ 0 ∧ ξ 0 ≤ 1}
    let f : Fin 1 → JointDecision 1 1 → UncertaintyVec 1 → ℝ := fun _ _ _ ↦ 0
    let ξSample : ∀ i : Fin 1, Fin ((fun _ : Fin 1 ↦ 1) i) → UncertaintyVec 1 :=
      fun _ _ ↦ 0
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let ε : Fin 1 → ℝ := fun _ ↦ 0
    let xStar : JointDecision 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let x₀ : JointDecision 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
    ∃ (hX : IsStandingStrategySet X),
      (∀ i, IsCompact (X i)) ∧
      (∀ i, IsCompact (Ξ i)) ∧
      IsStandingCostConcave f Ξ ∧
      IsCrossGradientLipschitz X f Ξ (fun _ ↦ 0) ∧
      IsOwnGradLipschitzInUncertainty X f Ξ (fun _ ↦ 0) ∧
      (∀ x ∈ jointStrategySet X, ∀ i : Fin 1, ∀ ξ ∈ Ξ i,
        ‖gradient (fun y ↦ f i (updateDecision x i y) ξ) (x i)‖ ≤ 0) ∧
      x₀ ∈ jointStrategySet X ∧
      IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam xStar ∧
      IsApproxInnerMaximizer X f Ξ lam ε (innerMaxMap f Ξ lam) ∧
      (∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ 2) ∧
      (∀ T : ℕ, 0 < T →
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖algoIterates X hX f (fun _ ↦ (Real.sqrt T)⁻¹)
            (innerMaxMap f Ξ lam) x₀ ω (t + 1) - xStar‖ ^ 2
            ∂(trajectoryMeasure ξSample) = 4) := by
  intro X Ξ f ξSample lam ε xStar x₀
  have hX_closed : ∀ i : Fin 1, IsClosed (X i) := fun _ ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).inter
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0) continuous_const)
  have hX_conv : ∀ i : Fin 1, Convex ℝ (X i) := fun _ ↦ by
    intro u hu v hv a b ha hb hab
    simp only [X, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    constructor <;> nlinarith
  have hX_ne : ∀ i : Fin 1, (X i).Nonempty := fun _ ↦ ⟨0, by simp [X]⟩
  have hX : IsStandingStrategySet X := fun i ↦ ⟨hX_closed i, hX_conv i, hX_ne i⟩
  have hX_bdd : ∀ i : Fin 1, IsCompact (X i) := fun i ↦ by
    refine Metric.isCompact_of_isClosed_isBounded (hX_closed i) ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun y hy ↦ ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, one_pow]
    nlinarith [hy.1, hy.2, sq_nonneg (y 0)]
  have hΞ_comp : ∀ i : Fin 1, IsCompact (Ξ i) := hX_bdd
  have hf_conc : IsStandingCostConcave f Ξ := fun _ _ ↦
    ⟨concaveOn_const 0 (hX_conv 0), differentiable_const 0⟩
  have hLipXi : IsCrossGradientLipschitz X f Ξ (fun _ ↦ 0) := fun _ _ _ _ _ _ _ ↦ by simp [f]
  have hLipX : IsOwnGradLipschitzInUncertainty X f Ξ (fun _ ↦ 0) := fun _ _ _ _ _ _ _ ↦ by
    simp [f]
  have hgrad_bdd : ∀ x ∈ jointStrategySet X, ∀ i : Fin 1, ∀ ξ ∈ Ξ i,
      ‖gradient (fun y ↦ f i (updateDecision x i y) ξ) (x i)‖ ≤ 0 := fun _ _ _ _ _ ↦ by
    simp [f]
  have hx₀ : x₀ ∈ jointStrategySet X := by
    rw [mem_jointStrategySet_iff]
    intro i
    simp [X, x₀]
  have hxStar : IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam xStar := by
    refine ⟨?_, ?_⟩
    · intro i
      simp [X, xStar]
    · intro i x_i _
      simp only [lagrangianAgentCost_eq_sum, lagrangianEnvelope_apply, lagrangianInnerObj_apply,
        f, zero_sub, lam]
      exact le_rfl
  have happrox : IsApproxInnerMaximizer X f Ξ lam ε (innerMaxMap f Ξ lam) := by
    refine isApproxInnerMaximizer_innerMaxMap hX_ne hX_closed hX_conv (fun _ ↦ one_pos)
      (fun _ ↦ le_rfl) (fun _ _ ↦ concaveOn_const 0 (hX_conv 0)) (fun _ _ ↦ differentiable_const 0)
      (fun _ _ ↦ by
        simp only [f]
        exact continuous_const)
  have hdiam : ∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ 2 := by
    intro x hx
    rw [mem_jointStrategySet_iff] at hx
    have hx0 := hx 0
    have hsq : ‖x - xStar‖ ^ 2 ≤ 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, xStar]
      have h1 : -2 ≤ x 0 0 - 1 ∧ x 0 0 - 1 ≤ 0 := by constructor <;> linarith [hx0.1, hx0.2]
      nlinarith [sq_nonneg (x 0 0 - 1)]
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  refine ⟨hX, hX_bdd, hΞ_comp, hf_conc, hLipXi, hLipX, hgrad_bdd, hx₀, hxStar, happrox, hdiam,
    fun T hT ↦ ?_⟩
  have hstep_fix : ∀ η : Fin 1 → ℝ, ∀ z : Fin 1 → UncertaintyVec 1,
      algoStep X hX f η (innerMaxMap f Ξ lam) x₀ z = x₀ := by
    intro η z
    ext i r
    have hzero_grad : gradient (fun y : DecisionVec 1 ↦
        f i (updateDecision x₀ i y) (innerMaxMap f Ξ lam i x₀ (z i))) (x₀ i) = 0 := by
      simp [f]
    rw [algoStep_apply, hzero_grad, smul_zero, sub_zero]
    rw [GameTheory.hilbertProjection_eq_self (hX i).2.2 (hX i).1.isComplete (hX i).2.1
      (mem_jointStrategySet_iff.mp hx₀ i)]
  have hiter_fix : ∀ η : Fin 1 → ℝ, ∀ ω : SamplePath 1 1, ∀ t : ℕ,
      algoIterates X hX f η (innerMaxMap f Ξ lam) x₀ ω t = x₀ := by
    intro η ω t
    induction t with
    | zero => rfl
    | succ t ih => rw [algoIterates_succ, ih, hstep_fix]
  have : IsProbabilityMeasure (trajectoryMeasure ξSample) :=
    isProbabilityMeasure_trajectoryMeasure ξSample (fun _ ↦ one_pos)
  have hdist_sq : ‖x₀ - xStar‖ ^ 2 = 4 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [x₀, xStar]
    norm_num
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  simp_rw [hiter_fix, hdist_sq]
  simp [hT_pos.ne']

end CounterexampleNoStrongMono

end Papers.arxiv_2511_14048
