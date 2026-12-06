module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anran Li, John P. Swensen, Mehdi
   Hosseinzadeh, "Provably-Stable Neural Network-Based Control of Nonlinear Systems",
   arXiv:2502.00248, https://arxiv.org/abs/2502.00248, DOI:
   https://doi.org/10.1016/j.engappai.2024.109252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00248.OneStepPredictive

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One-Step-Ahead Predictive Control: Closed-Loop Stability and Convergence

Closed-loop Lyapunov difference inequalities, tracking-error boundedness, ultimate convergence
thresholds, arbitrary smallness of the tracking threshold for large $\theta$, and linear Lyapunov
and asymptotic stability when $\delta = 0$. All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00248.oneStepErrorThreshold`: nominal tracking-error drift threshold
  $\sigma = 3 \sqrt{\bar{\lambda}_P} \delta / \theta$.
- `Papers.arxiv_2502_00248.oneStep_deltaV_step`: sharp one-step Lyapunov difference bound
  $$V(x(t + 1), r, P^\ast(t + 1)) - V(x(t), r, P^\ast(t)) \le
    2 \sqrt{\lambda_{\max}(P^\ast(t + 1))} \, \delta +
    \sqrt{\lambda_{\max}(P^\ast(t))} \, \delta - \theta \Vert x(t) - \bar{x}_r \Vert.$$
- `Papers.arxiv_2502_00248.oneStep_stability_and_convergence`,
  `Papers.arxiv_2502_00248.oneStep_stability_and_convergence_const_P`, and
  `Papers.arxiv_2502_00248.oneStep_ultimate_bound_explicit`: strict Lyapunov decrease outside
  the $\sigma$-ball, uniform tracking-error boundedness, existential ultimate boundedness, and
  explicit ultimate tracking-error bound in terms of `oneStepErrorThreshold` under trajectory-wide
  spectral bounds and cross-step feasibility (and unconditionally for constant $P^\ast(t) = P$).
- `Papers.arxiv_2502_00248.oneStepErrorThreshold_tendsto_zero` and
  `Papers.arxiv_2502_00248.tendsto_oneStepErrorThreshold_atTop`: arbitrary smallness of $\sigma$
  as the design parameter $\theta \to \infty$.
- `Papers.arxiv_2502_00248.oneStep_linear_asymptotic_convergence` and
  `Papers.arxiv_2502_00248.oneStep_linear_asymptotic_stability`: uniform Lyapunov stability and
  asymptotic convergence $\Vert x(t) - \bar{x}_r \Vert \to 0$ as $t \to \infty$ when $\delta = 0$.

## Source correspondence

- `main.tex:325-409` (Theorem 2, Eqs. (5)–(15)):
  `oneStepErrorThreshold`, `oneStep_deltaV_step`, `oneStep_stability_and_convergence`,
  `oneStep_stability_and_convergence_const_P`, `oneStep_ultimate_bound_explicit`.
- `main.tex:411-413`: `oneStepErrorThreshold_tendsto_zero`,
  `tendsto_oneStepErrorThreshold_atTop`.
- `main.tex:416-418`: `oneStep_linear_asymptotic_convergence`,
  `oneStep_linear_asymptotic_stability`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2502_00248/CrossStepSharpness.lean` for
the cross-step optimality feasibility and spectral-bound conditions when $P^\ast(t)$ varies with
time.
-/

namespace Papers.arxiv_2502_00248

open Filter Topology
open scoped Matrix

public section

/-! ### Nominal Tracking-Error Threshold and Asymptotic Tuning -/

/-- Nominal tracking-error drift threshold
$$\sigma = \frac{3 \sqrt{\bar{\lambda}_P} \, \delta}{\theta}$$
of the one-step-ahead predictive control scheme. -/
noncomputable def oneStepErrorThreshold (lamMaxBar δ θ : ℝ) : ℝ :=
  3 * Real.sqrt lamMaxBar * δ / θ

/-- Unapplied definitional equation for `oneStepErrorThreshold`. -/
theorem oneStepErrorThreshold_def :
    oneStepErrorThreshold = fun lamMaxBar δ θ ↦ 3 * Real.sqrt lamMaxBar * δ / θ := by
  ext lamMaxBar δ θ
  rw [oneStepErrorThreshold]

/-- Evaluation equation for `oneStepErrorThreshold`. -/
@[simp]
theorem oneStepErrorThreshold_apply (lamMaxBar δ θ : ℝ) :
    oneStepErrorThreshold lamMaxBar δ θ = 3 * Real.sqrt lamMaxBar * δ / θ := by
  rw [oneStepErrorThreshold]

/-- For any tolerance $\varepsilon > 0$ and $\delta \ge 0$, choosing a sufficiently large positive
design parameter $\theta$ makes the tracking-error threshold $\sigma = 3 \sqrt{\bar{\lambda}_P}
\delta / \theta$ non-negative and strictly smaller than $\varepsilon$. -/
theorem oneStepErrorThreshold_tendsto_zero (lamMaxBar : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Θ : ℝ, 0 < Θ ∧ ∀ θ : ℝ, Θ ≤ θ →
      0 ≤ oneStepErrorThreshold lamMaxBar δ θ ∧ oneStepErrorThreshold lamMaxBar δ θ < ε := by
  let num : ℝ := 3 * Real.sqrt lamMaxBar * δ
  have hnum : 0 ≤ num := by positivity
  refine ⟨num / ε + 1, ?_, ?_⟩
  · have hdiv : 0 ≤ num / ε := div_nonneg hnum (le_of_lt hε)
    linarith
  · intro θ hθ
    have hdiv : 0 ≤ num / ε := div_nonneg hnum (le_of_lt hε)
    have hθ_pos : 0 < θ := by linarith
    rw [oneStepErrorThreshold_apply]
    change 0 ≤ num / θ ∧ num / θ < ε
    refine ⟨div_nonneg hnum (le_of_lt hθ_pos), ?_⟩
    rw [div_lt_iff₀ hθ_pos]
    have hlt : num / ε < θ := by linarith
    calc num = (num / ε) * ε := (div_mul_cancel₀ num (ne_of_gt hε)).symm
      _ < θ * ε := mul_lt_mul_of_pos_right hlt hε
      _ = ε * θ := mul_comm _ _

/-- Topological limit $\lim_{\theta \to \infty} \sigma(\theta) = 0$ for `oneStepErrorThreshold`. -/
theorem tendsto_oneStepErrorThreshold_atTop (lamMaxBar δ : ℝ) :
    Tendsto (oneStepErrorThreshold lamMaxBar δ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let num : ℝ := 3 * Real.sqrt lamMaxBar * δ
  refine ⟨|num| / ε + 1, fun θ hθ ↦ ?_⟩
  have hdiv : 0 ≤ |num| / ε := div_nonneg (abs_nonneg num) (le_of_lt hε)
  have hθ_pos : 0 < θ := by linarith
  rw [Real.dist_eq, sub_zero, oneStepErrorThreshold_apply]
  change |num / θ| < ε
  rw [abs_div, abs_of_pos hθ_pos, div_lt_iff₀ hθ_pos]
  have hlt : |num| / ε < θ := by linarith
  calc |num| = (|num| / ε) * ε := (div_mul_cancel₀ |num| (ne_of_gt hε)).symm
    _ < θ * ε := mul_lt_mul_of_pos_right hlt hε
    _ = ε * θ := mul_comm _ _

/-! ### Closed-Loop Stability and Convergence of One-Step Predictive Control -/

/-- Sharp one-step Lyapunov difference bound along the closed-loop trajectory under optimal
one-step predictive control: if $(u^\ast(t + 1), P^\ast(t))$ remains feasible at $x(t + 1)$ so that
optimality of $(u^\ast(t + 1), P^\ast(t + 1))$ yields $V(x(t + 1), r, P^\ast(t + 1)) \le
V(x(t + 1), r, P^\ast(t))$, then
$$V(x(t + 1), r, P^\ast(t + 1)) - V(x(t), r, P^\ast(t)) \le
  2 \sqrt{\lambda_{\max}(P^\ast(t + 1))} \, \delta +
  \sqrt{\lambda_{\max}(P^\ast(t))} \, \delta - \theta \Vert x(t) - \bar{x}_r \Vert.$$ -/
theorem oneStep_deltaV_step {n p m : ℕ} [NeZero n]
    (sys : AffineNonlinearSystem n p m) (𝒳 : Set (Fin n → ℝ))
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    {δ θ : ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ)
    (x₀ : Fin n → ℝ) (uStar : ℕ → Fin p → ℝ) (PStar : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ)
    (hxt : sys.trajectory x₀ uStar t ∈ 𝒳)
    (hopt_t : IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (sys.trajectory x₀ uStar t))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar t))
      θ (sys.trajectory x₀ uStar t) (uStar t) (PStar t))
    (hopt_t1 : IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (sys.trajectory x₀ uStar (t + 1)))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar (t + 1)))
      θ (sys.trajectory x₀ uStar (t + 1)) (uStar (t + 1)) (PStar (t + 1)))
    (hcross : IsOneStepFeasible
      (sys.jacobianAt (sys.trajectory x₀ uStar (t + 1)))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar (t + 1)))
      xr θ (sys.trajectory x₀ uStar (t + 1)) (uStar (t + 1)) (PStar t)) :
    lyapunovFun xr (PStar (t + 1)) (sys.trajectory x₀ uStar (t + 1)) -
        lyapunovFun xr (PStar t) (sys.trajectory x₀ uStar t) ≤
      2 * Real.sqrt (lambdaMax hopt_t1.posDef) * δ +
        Real.sqrt (lambdaMax hopt_t.posDef) * δ -
        θ * euclidNorm (sys.trajectory x₀ uStar t - xr) := by
  let xt : Fin n → ℝ := sys.trajectory x₀ uStar t
  let xt1 : Fin n → ℝ := sys.trajectory x₀ uStar (t + 1)
  let At : Matrix (Fin n) (Fin n) ℝ := sys.jacobianAt xt
  let Bt : Matrix (Fin n) (Fin p) ℝ := sys.inputMatrixAt xt
  let r_lin : Fin n → ℝ := sys.f xt - At *ᵥ xt
  let z_pred : Fin n → ℝ := At *ᵥ xt + Bt *ᵥ uStar t - xr
  let z_next : Fin n → ℝ := xt1 - xr
  have hPt : (PStar t).PosDef := hopt_t.posDef
  have hPt1 : (PStar (t + 1)).PosDef := hopt_t1.posDef
  obtain ⟨_, _, herr_all⟩ := (hasLinearizationErrorBound_iff sys 𝒳 δ).mp hlin
  have herr : euclidNorm r_lin ≤ δ := herr_all xt hxt
  have hdecomp : z_next = r_lin + z_pred := by
    change sys.trajectory x₀ uStar (t + 1) - xr =
      (sys.f xt - At *ᵥ xt) + (At *ᵥ xt + sys.inputMatrixAt xt *ᵥ uStar t - xr)
    rw [AffineNonlinearSystem.trajectory_succ, AffineNonlinearSystem.step_apply,
      AffineNonlinearSystem.inputMatrixAt_apply]
    abel
  have hdesc_t : quadNorm (PStar t) z_pred - lyapunovFun xr (PStar t) xt ≤
      -θ * euclidNorm (xt - xr) := by
    have h := (isOneStepFeasible_iff At Bt xr θ xt (uStar t) (PStar t)).mp
      hopt_t.isOneStepFeasible |>.2
    rwa [lyapunovFun_apply] at h
  have herr_t1 : quadNorm (PStar (t + 1)) r_lin ≤ Real.sqrt (lambdaMax hPt1) * δ :=
    le_trans (quadNorm_le_sqrt_lambdaMax_mul_euclidNorm hPt1 r_lin)
      (mul_le_mul_of_nonneg_left herr (Real.sqrt_nonneg _))
  have herr_t : quadNorm (PStar t) r_lin ≤ Real.sqrt (lambdaMax hPt) * δ :=
    le_trans (quadNorm_le_sqrt_lambdaMax_mul_euclidNorm hPt r_lin)
      (mul_le_mul_of_nonneg_left herr (Real.sqrt_nonneg _))
  have hdv2 : lyapunovFun xr (PStar (t + 1)) xt1 ≤
      Real.sqrt (lambdaMax hPt1) * δ + quadNorm (PStar (t + 1)) z_pred := by
    rw [lyapunovFun_apply]
    change quadNorm (PStar (t + 1)) z_next ≤ _
    rw [hdecomp]
    linarith [quadNorm_add_le_of_posDef hPt1 r_lin z_pred]
  have hcost_cmp :=
    ((isOneStepOptimal_iff Qx Qu xr ur (sys.jacobianAt xt1) (sys.inputMatrixAt xt1) θ xt1
        (uStar (t + 1)) (PStar (t + 1))).mp hopt_t1).2
      (uStar (t + 1)) (PStar t) hcross
  rw [oneStepCost_apply, oneStepCost_apply] at hcost_cmp
  have hdv5_sq : lyapunovFun xr (PStar (t + 1)) xt1 ^ 2 ≤ lyapunovFun xr (PStar t) xt1 ^ 2 := by
    linarith
  have hdv5 : quadNorm (PStar (t + 1)) z_next ≤ quadNorm (PStar t) z_next := by
    rw [lyapunovFun_apply, lyapunovFun_apply] at hdv5_sq
    nlinarith [quadNorm_nonneg (PStar (t + 1)) z_next, quadNorm_nonneg (PStar t) z_next]
  have hdv6 : quadNorm (PStar (t + 1)) z_pred - quadNorm (PStar t) z_pred ≤
      Real.sqrt (lambdaMax hPt1) * δ + Real.sqrt (lambdaMax hPt) * δ := by
    have hz_pred_eq : z_pred = z_next + (-r_lin) := by
      rw [hdecomp]
      abel
    have htri1 : quadNorm (PStar (t + 1)) z_pred ≤
        quadNorm (PStar (t + 1)) z_next + quadNorm (PStar (t + 1)) r_lin := by
      calc quadNorm (PStar (t + 1)) z_pred
          = quadNorm (PStar (t + 1)) (z_next + (-r_lin)) := by rw [hz_pred_eq]
        _ ≤ quadNorm (PStar (t + 1)) z_next + quadNorm (PStar (t + 1)) (-r_lin) :=
            quadNorm_add_le_of_posDef hPt1 z_next (-r_lin)
        _ = quadNorm (PStar (t + 1)) z_next + quadNorm (PStar (t + 1)) r_lin := by
            rw [quadNorm_neg]
    have htri2 : quadNorm (PStar t) z_next ≤
        quadNorm (PStar t) r_lin + quadNorm (PStar t) z_pred := by
      rw [hdecomp]
      exact quadNorm_add_le_of_posDef hPt r_lin z_pred
    linarith
  linarith

private theorem lyapunovFun_le_sqrt_supLambdaMax_mul {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ k : ℕ, (P k).PosDef)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ lambdaMax (hP k)))
    (xr : Fin n → ℝ) (t : ℕ) (xt : Fin n → ℝ) :
    lyapunovFun xr (P t) xt ≤ Real.sqrt (supLambdaMax hP) * euclidNorm (xt - xr) := by
  rw [lyapunovFun_apply]
  exact le_trans (quadNorm_le_sqrt_lambdaMax_mul_euclidNorm (hP t) (xt - xr))
    (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (le_supLambdaMax hP hbdd t)) (euclidNorm_nonneg _))

private theorem sqrt_infLambdaMin_mul_le_lyapunovFun {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ k : ℕ, (P k).PosDef)
    (xr : Fin n → ℝ) (t : ℕ) (xt : Fin n → ℝ) :
    Real.sqrt (infLambdaMin hP) * euclidNorm (xt - xr) ≤ lyapunovFun xr (P t) xt := by
  rw [lyapunovFun_apply]
  exact le_trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (infLambdaMin_le hP t))
      (euclidNorm_nonneg _))
    (sqrt_lambdaMin_mul_euclidNorm_le_quadNorm (hP t) (xt - xr))

/-- Closed-loop stability (strict Lyapunov decrease outside the $\sigma$-ball, uniform tracking
error boundedness, and asymptotic ultimate boundedness) of the one-step-ahead predictive control
scheme under trajectory-wide spectral upper bound $\bar{\lambda}_P < \infty$ and cross-step
feasibility of $(u^\ast(t + 1), P^\ast(t))$ at $x(t + 1)$, without requiring
$\underline{\lambda}_P > 0$. -/
theorem oneStep_stability_and_convergence {n p m : ℕ} [NeZero n]
    (sys : AffineNonlinearSystem n p m) (𝒳 : Set (Fin n → ℝ))
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    {δ θ : ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ)
    (hθ : 0 < θ)
    (x₀ : Fin n → ℝ) (uStar : ℕ → Fin p → ℝ) (PStar : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (htraj : ∀ t : ℕ, sys.trajectory x₀ uStar t ∈ 𝒳)
    (hopt : ∀ t : ℕ, IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (sys.trajectory x₀ uStar t))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar t))
      θ (sys.trajectory x₀ uStar t) (uStar t) (PStar t))
    (hcross : ∀ t : ℕ, IsOneStepFeasible
      (sys.jacobianAt (sys.trajectory x₀ uStar (t + 1)))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar (t + 1)))
      xr θ (sys.trajectory x₀ uStar (t + 1)) (uStar (t + 1)) (PStar t))
    (hbdd_max : BddAbove (Set.range fun k : ℕ ↦ lambdaMax (hopt k).posDef)) :
    (∀ t : ℕ,
      oneStepErrorThreshold (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) δ θ <
          euclidNorm (sys.trajectory x₀ uStar t - xr) →
        lyapunovFun xr (PStar (t + 1)) (sys.trajectory x₀ uStar (t + 1)) -
          lyapunovFun xr (PStar t) (sys.trajectory x₀ uStar t) < 0) ∧
      (∃ M : ℝ, ∀ t : ℕ, euclidNorm (sys.trajectory x₀ uStar t - xr) ≤ M) ∧
      (∃ σ : ℝ, 0 < σ ∧
        ∃ T : ℕ, ∀ t : ℕ, T ≤ t → euclidNorm (sys.trajectory x₀ uStar t - xr) ≤ σ) := by
  let x : ℕ → Fin n → ℝ := sys.trajectory x₀ uStar
  let hP : ∀ k : ℕ, (PStar k).PosDef := fun k ↦ (hopt k).posDef
  let lamMaxBar : ℝ := supLambdaMax hP
  let V : ℕ → ℝ := fun t ↦ lyapunovFun xr (PStar t) (x t)
  have hδ0 : 0 ≤ δ := ((hasLinearizationErrorBound_iff sys 𝒳 δ).mp hlin).1
  have hmax_pos : 0 < lamMaxBar := supLambdaMax_pos hP hbdd_max
  have hsqrt_max_pos : 0 < Real.sqrt lamMaxBar := Real.sqrt_pos.mpr hmax_pos
  let b : ℝ := 3 * Real.sqrt lamMaxBar * δ
  have hb : 0 ≤ b := by positivity
  have hdv_unif : ∀ t : ℕ,
      V (t + 1) - V t ≤ b - θ * euclidNorm (x t - xr) := by
    intro t
    have hdv := oneStep_deltaV_step sys 𝒳 Qx Qu xr ur hlin x₀ uStar PStar t
      (htraj t) (hopt t) (hopt (t + 1)) (hcross t)
    have hle_t : Real.sqrt (lambdaMax (hP t)) * δ ≤ Real.sqrt lamMaxBar * δ :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_supLambdaMax hP hbdd_max t)) hδ0
    have hle_t1 : Real.sqrt (lambdaMax (hP (t + 1))) * δ ≤ Real.sqrt lamMaxBar * δ :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_supLambdaMax hP hbdd_max (t + 1))) hδ0
    dsimp only [b]
    linarith
  refine ⟨fun t hgt ↦ ?_, ?_⟩
  · rw [oneStepErrorThreshold_apply, div_lt_iff₀ hθ] at hgt
    have hmul_comm : b < θ * euclidNorm (x t - xr) := by
      dsimp only [b]
      linarith
    linarith [hdv_unif t]
  · let C : ℝ := max (V 0) (Real.sqrt lamMaxBar * (b / θ) + b)
    have hV_bdd : ∀ t : ℕ, V t ≤ C := by
      intro t
      induction t with
      | zero => exact le_max_left _ _
      | succ k ih =>
        by_cases hle : euclidNorm (x k - xr) ≤ b / θ
        · have hVk : V k ≤ Real.sqrt lamMaxBar * (b / θ) :=
            le_trans (lyapunovFun_le_sqrt_supLambdaMax_mul hP hbdd_max xr k (x k))
              (mul_le_mul_of_nonneg_left hle (le_of_lt hsqrt_max_pos))
          have hnonneg : 0 ≤ θ * euclidNorm (x k - xr) :=
            mul_nonneg (le_of_lt hθ) (euclidNorm_nonneg _)
          have hstep : V (k + 1) ≤ Real.sqrt lamMaxBar * (b / θ) + b := by
            linarith [hdv_unif k]
          exact le_trans hstep (le_max_right _ _)
        · have hgt : b < θ * euclidNorm (x k - xr) := (div_lt_iff₀' hθ).mp (lt_of_not_ge hle)
          have hstep : V (k + 1) ≤ V k := by linarith [hdv_unif k]
          exact le_trans hstep ih
    refine ⟨⟨(C + b) / θ, fun t ↦ ?_⟩, ?_⟩
    · rw [le_div_iff₀' hθ]
      have hV_next : 0 ≤ V (t + 1) := lyapunovFun_nonneg xr (PStar (t + 1)) (x (t + 1))
      linarith [hdv_unif t, hV_bdd t]
    · let σ₀ : ℝ := Real.sqrt lamMaxBar * ((b + 1) / θ) + b
      let σ : ℝ := max 1 ((σ₀ + b) / θ)
      have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hex_T : ∃ T : ℕ, euclidNorm (x T - xr) ≤ (b + 1) / θ := by
        by_contra hnone
        push Not at hnone
        have hdrop : ∀ t : ℕ, V (t + 1) ≤ V t - 1 := by
          intro t
          have hgt : b + 1 < θ * euclidNorm (x t - xr) := (div_lt_iff₀' hθ).mp (hnone t)
          linarith [hdv_unif t]
        have hlin_drop : ∀ t : ℕ, V t ≤ V 0 - (t : ℝ) := by
          intro t
          induction t with
          | zero => simp
          | succ k ih =>
            have hk := hdrop k
            push_cast
            linarith
        obtain ⟨N, hN⟩ := exists_nat_gt (V 0)
        have hVN := hlin_drop N
        have hVN_nonneg : 0 ≤ V N := lyapunovFun_nonneg xr (PStar N) (x N)
        linarith
      obtain ⟨T, hT⟩ := hex_T
      have hV_tail : ∀ k : ℕ, V (T + k) ≤ σ₀ := by
        intro k
        induction k with
        | zero =>
          have hVT : V T ≤ Real.sqrt lamMaxBar * ((b + 1) / θ) :=
            le_trans (lyapunovFun_le_sqrt_supLambdaMax_mul hP hbdd_max xr T (x T))
              (mul_le_mul_of_nonneg_left hT (le_of_lt hsqrt_max_pos))
          change V T ≤ σ₀
          dsimp only [σ₀]
          linarith
        | succ k ih =>
          by_cases hle : euclidNorm (x (T + k) - xr) ≤ b / θ
          · have hle1 : euclidNorm (x (T + k) - xr) ≤ (b + 1) / θ :=
              le_trans hle (div_le_div_of_nonneg_right (by linarith) (le_of_lt hθ))
            have hVk : V (T + k) ≤ Real.sqrt lamMaxBar * ((b + 1) / θ) :=
              le_trans (lyapunovFun_le_sqrt_supLambdaMax_mul hP hbdd_max xr (T + k) (x (T + k)))
                (mul_le_mul_of_nonneg_left hle1 (le_of_lt hsqrt_max_pos))
            have hnonneg : 0 ≤ θ * euclidNorm (x (T + k) - xr) :=
              mul_nonneg (le_of_lt hθ) (euclidNorm_nonneg _)
            change V (T + k + 1) ≤ σ₀
            dsimp only [σ₀]
            linarith [hdv_unif (T + k)]
          · have hgt : b < θ * euclidNorm (x (T + k) - xr) :=
              (div_lt_iff₀' hθ).mp (lt_of_not_ge hle)
            change V (T + k + 1) ≤ σ₀
            linarith [hdv_unif (T + k)]
      refine ⟨σ, hσ_pos, T, fun t ht ↦ ?_⟩
      refine le_trans ?_ (le_max_right 1 ((σ₀ + b) / θ))
      rw [le_div_iff₀' hθ]
      have hVt : V t ≤ σ₀ := by
        simpa [Nat.add_sub_of_le ht] using hV_tail (t - T)
      have hV_next : 0 ≤ V (t + 1) := lyapunovFun_nonneg xr (PStar (t + 1)) (x (t + 1))
      linarith [hdv_unif t]

/-- Unconditional closed-loop stability and ultimate tracking convergence when the Lyapunov matrix
is held constant ($P^\ast(t) = P$), requiring neither external spectral bounds nor a separate
cross-step feasibility assumption. -/
theorem oneStep_stability_and_convergence_const_P {n p m : ℕ} [NeZero n]
    (sys : AffineNonlinearSystem n p m) (𝒳 : Set (Fin n → ℝ))
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    {δ θ : ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ)
    (hθ : 0 < θ)
    (x₀ : Fin n → ℝ) (uStar : ℕ → Fin p → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (htraj : ∀ t : ℕ, sys.trajectory x₀ uStar t ∈ 𝒳)
    (hopt : ∀ t : ℕ, IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (sys.trajectory x₀ uStar t))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar t))
      θ (sys.trajectory x₀ uStar t) (uStar t) P) :
    (∃ M : ℝ, ∀ t : ℕ, euclidNorm (sys.trajectory x₀ uStar t - xr) ≤ M) ∧
      (∃ σ : ℝ, 0 < σ ∧
        ∃ T : ℕ, ∀ t : ℕ, T ≤ t → euclidNorm (sys.trajectory x₀ uStar t - xr) ≤ σ) := by
  have hP0 : P.PosDef := (hopt 0).posDef
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ lambdaMax (hopt k).posDef) :=
    ⟨lambdaMax hP0, Set.forall_mem_range.mpr fun _ ↦ le_rfl⟩
  exact (oneStep_stability_and_convergence sys 𝒳 Qx Qu xr ur hlin hθ x₀ uStar (fun _ ↦ P)
    htraj hopt (fun t ↦ (hopt (t + 1)).isOneStepFeasible) hbdd).2

/-- Asymptotic convergence $\Vert x(t) - \bar{x}_r \Vert \to 0$ as $t \to \infty$ when the
linearization error bound is $\delta = 0$ (in particular for linear systems), requiring only
cross-step feasibility (without uniform spectral bounds). -/
theorem oneStep_linear_asymptotic_convergence {n p m : ℕ} [NeZero n]
    (sys : AffineNonlinearSystem n p m) (𝒳 : Set (Fin n → ℝ))
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    {θ : ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 0)
    (hθ : 0 < θ)
    (x₀ : Fin n → ℝ) (uStar : ℕ → Fin p → ℝ) (PStar : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (htraj : ∀ t : ℕ, sys.trajectory x₀ uStar t ∈ 𝒳)
    (hopt : ∀ t : ℕ, IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (sys.trajectory x₀ uStar t))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar t))
      θ (sys.trajectory x₀ uStar t) (uStar t) (PStar t))
    (hcross : ∀ t : ℕ, IsOneStepFeasible
      (sys.jacobianAt (sys.trajectory x₀ uStar (t + 1)))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar (t + 1)))
      xr θ (sys.trajectory x₀ uStar (t + 1)) (uStar (t + 1)) (PStar t)) :
    Tendsto (fun t : ℕ ↦ euclidNorm (sys.trajectory x₀ uStar t - xr)) atTop (𝓝 0) := by
  let x : ℕ → Fin n → ℝ := sys.trajectory x₀ uStar
  let V : ℕ → ℝ := fun t ↦ lyapunovFun xr (PStar t) (x t)
  have hdv_neg : ∀ t : ℕ, θ * euclidNorm (x t - xr) ≤ V t - V (t + 1) := by
    intro t
    have hdv := oneStep_deltaV_step sys 𝒳 Qx Qu xr ur hlin x₀ uStar PStar t
      (htraj t) (hopt t) (hopt (t + 1)) (hcross t)
    simp only [mul_zero, add_zero, zero_sub] at hdv
    linarith
  have hsum_le : ∀ N : ℕ, ∑ t ∈ Finset.range N, euclidNorm (x t - xr) ≤ V 0 / θ := by
    intro N
    rw [le_div_iff₀' hθ, Finset.mul_sum]
    have hle1 : ∑ t ∈ Finset.range N, θ * euclidNorm (x t - xr) ≤
        ∑ t ∈ Finset.range N, (V t - V (t + 1)) :=
      Finset.sum_le_sum fun t _ ↦ hdv_neg t
    have htele : ∑ t ∈ Finset.range N, (V t - V (t + 1)) = V 0 - V N :=
      Finset.sum_range_sub' V N
    have hVN : 0 ≤ V N := lyapunovFun_nonneg xr (PStar N) (x N)
    linarith
  have hsummable : Summable (fun t : ℕ ↦ euclidNorm (x t - xr)) :=
    summable_of_sum_range_le (fun t ↦ euclidNorm_nonneg (x t - xr)) hsum_le
  exact hsummable.tendsto_atTop_zero

/-- Quantitative ultimate tracking-error bound in terms of `oneStepErrorThreshold`: when
$\theta > 0$, for every $\varepsilon > 0$ the tracking error eventually enters the ball of radius
$$\frac{\sqrt{\bar{\lambda}_P}}{\sqrt{\underline{\lambda}_P}} \,
  \mathrm{oneStepErrorThreshold}(\bar{\lambda}_P, \delta, \theta) + \varepsilon.$$ -/
theorem oneStep_ultimate_bound_explicit {n p m : ℕ} [NeZero n]
    (sys : AffineNonlinearSystem n p m) (𝒳 : Set (Fin n → ℝ))
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    {δ θ : ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 δ)
    (hθ_low : 0 < θ)
    (x₀ : Fin n → ℝ) (uStar : ℕ → Fin p → ℝ) (PStar : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (htraj : ∀ t : ℕ, sys.trajectory x₀ uStar t ∈ 𝒳)
    (hopt : ∀ t : ℕ, IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (sys.trajectory x₀ uStar t))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar t))
      θ (sys.trajectory x₀ uStar t) (uStar t) (PStar t))
    (hcross : ∀ t : ℕ, IsOneStepFeasible
      (sys.jacobianAt (sys.trajectory x₀ uStar (t + 1)))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar (t + 1)))
      xr θ (sys.trajectory x₀ uStar (t + 1)) (uStar (t + 1)) (PStar t))
    (hbdd_max : BddAbove (Set.range fun k : ℕ ↦ lambdaMax (hopt k).posDef))
    (hpos_min : 0 < infLambdaMin (fun k : ℕ ↦ (hopt k).posDef))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      euclidNorm (sys.trajectory x₀ uStar t - xr) ≤
        (Real.sqrt (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) /
            Real.sqrt (infLambdaMin fun k : ℕ ↦ (hopt k).posDef)) *
          oneStepErrorThreshold (supLambdaMax fun k : ℕ ↦ (hopt k).posDef) δ θ + ε := by
  have hδ0 : 0 ≤ δ := ((hasLinearizationErrorBound_iff sys 𝒳 δ).mp hlin).1
  let hP : ∀ k : ℕ, (PStar k).PosDef := fun k ↦ (hopt k).posDef
  let x : ℕ → Fin n → ℝ := sys.trajectory x₀ uStar
  let lamMinBar : ℝ := infLambdaMin hP
  let lamMaxBar : ℝ := supLambdaMax hP
  let V : ℕ → ℝ := fun t ↦ lyapunovFun xr (PStar t) (x t)
  have hsqrt_max_pos : 0 < Real.sqrt lamMaxBar :=
    Real.sqrt_pos.mpr (supLambdaMax_pos hP hbdd_max)
  have hsqrt_min_pos : 0 < Real.sqrt lamMinBar := Real.sqrt_pos.mpr hpos_min
  let b : ℝ := 3 * Real.sqrt lamMaxBar * δ
  have hb : 0 ≤ b := by positivity
  by_cases hzero : ∀ t : ℕ, x t = xr
  · refine ⟨0, fun t _ ↦ ?_⟩
    have hxt : euclidNorm (x t - xr) = 0 := by rw [hzero t, sub_self, euclidNorm_zero]
    have hnonneg : 0 ≤ (Real.sqrt lamMaxBar / Real.sqrt lamMinBar) *
        oneStepErrorThreshold lamMaxBar δ θ := by
      rw [oneStepErrorThreshold_apply]
      positivity
    linarith
  · obtain ⟨t₀, ht₀⟩ := not_forall.mp hzero
    have hnorm_pos : 0 < euclidNorm (x t₀ - xr) :=
      lt_of_le_of_ne (euclidNorm_nonneg _)
        (Ne.symm fun h ↦ ht₀ (sub_eq_zero.mp ((euclidNorm_eq_zero_iff _).mp h)))
    have hfeas_t₀ := ((isOneStepFeasible_iff _ _ _ _ _ _ _).mp (hopt t₀).isOneStepFeasible).2
    have hV_nonneg_next :
        0 ≤ lyapunovFun xr (PStar t₀)
          (sys.jacobianAt (x t₀) *ᵥ x t₀ + sys.inputMatrixAt (x t₀) *ᵥ uStar t₀) :=
      lyapunovFun_nonneg _ _ _
    have hV_upper_t₀ : V t₀ ≤ Real.sqrt lamMaxBar * euclidNorm (x t₀ - xr) :=
      lyapunovFun_le_sqrt_supLambdaMax_mul hP hbdd_max xr t₀ (x t₀)
    have hθ_le : θ ≤ Real.sqrt lamMaxBar := by
      have hmul : θ * euclidNorm (x t₀ - xr) ≤ Real.sqrt lamMaxBar * euclidNorm (x t₀ - xr) := by
        have : θ * euclidNorm (x t₀ - xr) ≤ V t₀ := by
          dsimp only [V]
          linarith
        exact le_trans this hV_upper_t₀
      exact le_of_mul_le_mul_right hmul hnorm_pos
    have hdv_unif : ∀ t : ℕ,
        V (t + 1) - V t ≤ b - θ * euclidNorm (x t - xr) := by
      intro t
      have hdv := oneStep_deltaV_step sys 𝒳 Qx Qu xr ur hlin x₀ uStar PStar t
        (htraj t) (hopt t) (hopt (t + 1)) (hcross t)
      have hle_t : Real.sqrt (lambdaMax (hP t)) * δ ≤ Real.sqrt lamMaxBar * δ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_supLambdaMax hP hbdd_max t)) hδ0
      have hle_t1 : Real.sqrt (lambdaMax (hP (t + 1))) * δ ≤ Real.sqrt lamMaxBar * δ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_supLambdaMax hP hbdd_max (t + 1))) hδ0
      change V (t + 1) - V t ≤ 2 * Real.sqrt (lambdaMax (hP (t + 1))) * δ +
        Real.sqrt (lambdaMax (hP t)) * δ - θ * euclidNorm (x t - xr) at hdv
      dsimp only [b]
      linarith
    rcases lt_or_eq_of_le hθ_le with hθ_high | hθ_eq
    · let α : ℝ := θ / Real.sqrt lamMaxBar
      have hα0 : 0 < α := div_pos hθ_low hsqrt_max_pos
      have hα1 : α < 1 := (div_lt_one hsqrt_max_pos).mpr hθ_high
      have hV_step : ∀ t : ℕ, V (t + 1) - V t ≤ b - α * V t := by
        intro t
        have hV_upper : V t ≤ Real.sqrt lamMaxBar * euclidNorm (x t - xr) :=
          lyapunovFun_le_sqrt_supLambdaMax_mul hP hbdd_max xr t (x t)
        have hαV : α * V t ≤ θ * euclidNorm (x t - xr) := by
          calc α * V t
              ≤ α * (Real.sqrt lamMaxBar * euclidNorm (x t - xr)) :=
                mul_le_mul_of_nonneg_left hV_upper (le_of_lt hα0)
            _ = θ * euclidNorm (x t - xr) := by
                rw [← mul_assoc, div_mul_cancel₀ θ (ne_of_gt hsqrt_max_pos)]
        linarith [hdv_unif t]
      obtain ⟨_, hult⟩ := discrete_lyapunov_ultimate_bound
        (lyapunovFun_nonneg xr (PStar 0) (x 0)) hα0 hα1 hb hV_step
      obtain ⟨T, hT⟩ := hult (Real.sqrt lamMinBar * ε) (mul_pos hsqrt_min_pos hε)
      refine ⟨T, fun t ht ↦ ?_⟩
      have hVt := hT t ht
      have hlow : Real.sqrt lamMinBar * euclidNorm (x t - xr) ≤ V t :=
        sqrt_infLambdaMin_mul_le_lyapunovFun hP xr t (x t)
      have hrew : (b / α + Real.sqrt lamMinBar * ε) / Real.sqrt lamMinBar =
          (Real.sqrt lamMaxBar / Real.sqrt lamMinBar) *
            oneStepErrorThreshold lamMaxBar δ θ + ε := by
        rw [oneStepErrorThreshold_apply]
        change (b / (θ / Real.sqrt lamMaxBar) + Real.sqrt lamMinBar * ε) / Real.sqrt lamMinBar =
          (Real.sqrt lamMaxBar / Real.sqrt lamMinBar) * (b / θ) + ε
        field_simp [ne_of_gt hsqrt_min_pos, ne_of_gt hsqrt_max_pos, ne_of_gt hθ_low]
      rw [← hrew, le_div_iff₀ hsqrt_min_pos, mul_comm]
      exact le_trans hlow hVt
    · refine ⟨1, fun t ht ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, by omega⟩
      have hV_upper : V k ≤ θ * euclidNorm (x k - xr) := by
        rw [hθ_eq]
        exact lyapunovFun_le_sqrt_supLambdaMax_mul hP hbdd_max xr k (x k)
      have hVk1 : V (k + 1) ≤ b := by linarith [hdv_unif k]
      have hlow : Real.sqrt lamMinBar * euclidNorm (x (k + 1) - xr) ≤ V (k + 1) :=
        sqrt_infLambdaMin_mul_le_lyapunovFun hP xr (k + 1) (x (k + 1))
      have hrew : b / Real.sqrt lamMinBar =
          (Real.sqrt lamMaxBar / Real.sqrt lamMinBar) *
            oneStepErrorThreshold lamMaxBar δ θ := by
        rw [oneStepErrorThreshold_apply]
        change b / Real.sqrt lamMinBar = (Real.sqrt lamMaxBar / Real.sqrt lamMinBar) * (b / θ)
        rw [hθ_eq]
        field_simp [ne_of_gt hsqrt_min_pos, ne_of_gt hsqrt_max_pos]
      have hle_b : euclidNorm (x (k + 1) - xr) ≤ b / Real.sqrt lamMinBar := by
        rw [le_div_iff₀ hsqrt_min_pos, mul_comm]
        exact le_trans hlow hVk1
      linarith [hrew]

/-- Asymptotic stability of the equilibrium state $\bar{x}_r$ when $\delta = 0$ (in particular for
linear systems): uniform Lyapunov stability bound
$$\Vert x(t) - \bar{x}_r \Vert \le
  \sqrt{\frac{\bar{\lambda}_P}{\underline{\lambda}_P}} \, \Vert x(0) - \bar{x}_r \Vert$$
for all $t \ge 0$ together with asymptotic attractivity $\Vert x(t) - \bar{x}_r \Vert \to 0$ as
$t \to \infty$. -/
theorem oneStep_linear_asymptotic_stability {n p m : ℕ} [NeZero n]
    (sys : AffineNonlinearSystem n p m) (𝒳 : Set (Fin n → ℝ))
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    {θ : ℝ}
    (hlin : HasLinearizationErrorBound sys 𝒳 0)
    (hθ : 0 < θ)
    (x₀ : Fin n → ℝ) (uStar : ℕ → Fin p → ℝ) (PStar : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (htraj : ∀ t : ℕ, sys.trajectory x₀ uStar t ∈ 𝒳)
    (hopt : ∀ t : ℕ, IsOneStepOptimal Qx Qu xr ur
      (sys.jacobianAt (sys.trajectory x₀ uStar t))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar t))
      θ (sys.trajectory x₀ uStar t) (uStar t) (PStar t))
    (hcross : ∀ t : ℕ, IsOneStepFeasible
      (sys.jacobianAt (sys.trajectory x₀ uStar (t + 1)))
      (sys.inputMatrixAt (sys.trajectory x₀ uStar (t + 1)))
      xr θ (sys.trajectory x₀ uStar (t + 1)) (uStar (t + 1)) (PStar t))
    (hbdd_max : BddAbove (Set.range fun k : ℕ ↦ lambdaMax (hopt k).posDef))
    (hpos_min : 0 < infLambdaMin (fun k : ℕ ↦ (hopt k).posDef)) :
    (∀ t : ℕ,
      euclidNorm (sys.trajectory x₀ uStar t - xr) ≤
        Real.sqrt
          (supLambdaMax (fun k : ℕ ↦ (hopt k).posDef) /
            infLambdaMin (fun k : ℕ ↦ (hopt k).posDef)) *
          euclidNorm (x₀ - xr)) ∧
      Tendsto (fun t : ℕ ↦ euclidNorm (sys.trajectory x₀ uStar t - xr)) atTop (𝓝 0) := by
  let x : ℕ → Fin n → ℝ := sys.trajectory x₀ uStar
  let hP : ∀ k : ℕ, (PStar k).PosDef := fun k ↦ (hopt k).posDef
  have hsqrt_min_pos : 0 < Real.sqrt (infLambdaMin hP) := Real.sqrt_pos.mpr hpos_min
  have hmax_pos : 0 < supLambdaMax hP := supLambdaMax_pos hP hbdd_max
  have hV_mono : ∀ t : ℕ, lyapunovFun xr (PStar t) (x t) ≤ lyapunovFun xr (PStar 0) x₀ := by
    intro t
    induction t with
    | zero =>
      dsimp only [x]
      rw [AffineNonlinearSystem.trajectory_zero]
    | succ k ih =>
      have hdv := oneStep_deltaV_step sys 𝒳 Qx Qu xr ur hlin x₀ uStar PStar k
        (htraj k) (hopt k) (hopt (k + 1)) (hcross k)
      have hneg : -θ * euclidNorm (x k - xr) ≤ 0 := by nlinarith [euclidNorm_nonneg (x k - xr)]
      simp only [mul_zero, add_zero, zero_sub] at hdv
      linarith
  refine ⟨fun t ↦ ?_,
    oneStep_linear_asymptotic_convergence sys 𝒳 Qx Qu xr ur hlin hθ x₀ uStar PStar
      htraj hopt hcross⟩
  have hlow := sqrt_infLambdaMin_mul_le_lyapunovFun hP xr t (x t)
  have hhigh := lyapunovFun_le_sqrt_supLambdaMax_mul hP hbdd_max xr 0 x₀
  have hcomb : Real.sqrt (infLambdaMin hP) * euclidNorm (x t - xr) ≤
      Real.sqrt (supLambdaMax hP) * euclidNorm (x₀ - xr) :=
    le_trans hlow (le_trans (hV_mono t) hhigh)
  rw [Real.sqrt_div (le_of_lt hmax_pos), div_mul_eq_mul_div, le_div_iff₀ hsqrt_min_pos, mul_comm]
  linarith

attribute [nolint defsWithUnderscore] oneStepErrorThreshold

end

end Papers.arxiv_2502_00248
