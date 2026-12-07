module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Travis E. Gibson, Sawal Acharya, "Regret
   Analysis: a control perspective", arXiv:2501.04572 (v3), https://arxiv.org/abs/2501.04572v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04572.Defs

import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Normalized Gradient and Leaky Online Linear Regression and LQR Feedback

Stability, boundedness, convergence, sharpness counterexamples, and discrete-time algebraic Riccati
optimality bridges for Sections 3 and 4 of Gibson and Acharya (`arXiv:2501.04572v3`), formalized
under standard Lean axioms:

1. **Normalized gradient online linear regression**: single-step Lyapunov difference identity
   (`normalizedReg_lyapunov_sub_eq`), uniform boundedness of all signals under the literal step-size
   condition $0 < \alpha_t < 2$ (`normalizedReg_bounded_of_lt_two`), finite-horizon telescoping
   cumulative squared prediction-error bound (`normalizedReg_sum_Icc_error_sq_le`), and uniform
   boundedness, square-summability of prediction errors, and asymptotic convergence
   $\hat{y}_t - y_t \to 0$ under the sharp uniform positive lower bound
   $\alpha_t \in [\alpha_{\min}, 2)$ with $\alpha_{\min} > 0$
   (`normalizedReg_bounded_and_tendsto_zero`).
2. **Disturbed regression with $\sigma$-modification**: uniform boundedness of all parameter,
   output, error, gain, and gradient signals under bounded disturbances $|d_t| \le d$, normalization
   $m > \max\{d, 1\}$, and coupled step-size condition $0 < \alpha_t$ and $\alpha_t + \sigma \le 2$
   (`leakyReg_uniformly_bounded`), together with the closed-ball sign property
   (`sigmaModGain_inner_nonneg_of_closedBall`).
3. **Section 3 statement-discrepancy and sharpness witnesses**: divergence of prediction error when
   $\alpha_t \in (0, 2)$ lacks a uniform positive lower bound
   (`not_theorem2_without_uniform_alpha_lower_bound`), geometric parameter divergence when
   $\alpha_t + \sigma > 2$ (`not_theorem3_without_sigma_upper_bound` and
   `not_theorem3_with_small_sigma_near_two_alpha`), and strict negativity of
   $\sigma_t \langle \hat{\theta}_t, \hat{\theta}_t - \theta_* \rangle$ for general bounded convex
   constraint sets $\Theta$ (`exists_sigmaModGain_inner_neg_of_convex`).
4. **Online adaptive control DARE feedback bridge and 2D witnesses**: equivalence between
   infinite-horizon `lqrStageCost` optimality along noise-free `lqrLinearStep` trajectories and
   stationary Kalman–LQR state feedback (`lqr_dare_optimal_feedback_eq`,
   `lqr_dare_closedLoop_cost_eq`), plus non-degenerate `Fin 2` witnesses inhabiting the noiseless
   and disturbed regression theorems (`normalizedReg_fin_two_witness`, `leakyReg_fin_two_witness`).

## Main declarations

- `Papers.arxiv_2501_04572.normalizedReg_lyapunov_sub_eq`,
  `Papers.arxiv_2501_04572.normalizedReg_bounded_of_lt_two`,
  `Papers.arxiv_2501_04572.normalizedReg_sum_Icc_error_sq_le`,
  `Papers.arxiv_2501_04572.normalizedReg_bounded_and_tendsto_zero`,
  `Papers.arxiv_2501_04572.not_theorem2_without_uniform_alpha_lower_bound`.
- `Papers.arxiv_2501_04572.leakyReg_uniformly_bounded`,
  `Papers.arxiv_2501_04572.sigmaModGain_inner_nonneg_of_closedBall`,
  `Papers.arxiv_2501_04572.not_theorem3_without_sigma_upper_bound`,
  `Papers.arxiv_2501_04572.not_theorem3_with_small_sigma_near_two_alpha`,
  `Papers.arxiv_2501_04572.exists_sigmaModGain_inner_neg_of_convex`.
- `Papers.arxiv_2501_04572.lqr_dare_optimal_feedback_eq`,
  `Papers.arxiv_2501_04572.lqr_dare_closedLoop_cost_eq`,
  `Papers.arxiv_2501_04572.normalizedReg_fin_two_witness`,
  `Papers.arxiv_2501_04572.leakyReg_fin_two_witness`.

## Source correspondence

- Section 3, Theorem 2 (Equations (8)–(9), `main.tex`, lines 246–275):
  `normalizedReg_lyapunov_sub_eq`, `normalizedReg_bounded_of_lt_two`,
  `normalizedReg_sum_Icc_error_sq_le`, `normalizedReg_bounded_and_tendsto_zero`,
  `not_theorem2_without_uniform_alpha_lower_bound`, `normalizedReg_fin_two_witness`.
- Section 3, Theorem 3 and Equation (11) (`main.tex`, lines 283–302):
  `leakyReg_uniformly_bounded`, `sigmaModGain_inner_nonneg_of_closedBall`,
  `not_theorem3_without_sigma_upper_bound`, `not_theorem3_with_small_sigma_near_two_alpha`,
  `exists_sigmaModGain_inner_neg_of_convex`, `leakyReg_fin_two_witness`.
- Section 4 (`main.tex`, lines 313–323):
  `lqr_dare_optimal_feedback_eq`, `lqr_dare_closedLoop_cost_eq`.

## Formalization Notes

- Section 3, Theorem 2 (`arXiv:2501.04572v3`, lines 246–248) states that $\alpha_t \in (0, 2)$
  suffices for uniform signal boundedness, $\sum_{t=1}^\infty (\hat{y}_t - y_t)^2 < \infty$, and
  $\lim_{t\to\infty} \hat{y}_t = y_t$; `normalizedReg_bounded_of_lt_two` proves uniform signal
  boundedness under $\alpha_t \in (0, 2)$, `not_theorem2_without_uniform_alpha_lower_bound` shows
  that for $\alpha_t = 1/(t+1)^2 \in (0, 2)$ the prediction error remains strictly above $1/2$, and
  `normalizedReg_bounded_and_tendsto_zero` proves the full conclusion under the sharp uniform
  lower bound $\exists \alpha_{\min} > 0,\; \forall t \ge 1,\; \alpha_{\min} \le \alpha_t < 2$.
- Section 3, Theorem 3 (`arXiv:2501.04572v3`, lines 293–294) states uniform boundedness for any
  $\sigma > 0$ and $\alpha_t \in (0, 2)$ without coupling $\alpha_t$ and $\sigma$;
  `not_theorem3_without_sigma_upper_bound` ($\alpha_t = 1, \sigma = 3$) and
  `not_theorem3_with_small_sigma_near_two_alpha` ($\alpha_t = 19/10, \sigma = 4/5$) exhibit
  exponentially diverging iterates on a bounded convex set $\Theta$, whereas
  `leakyReg_uniformly_bounded` proves uniform boundedness under $0 < \alpha_t$ and
  $\alpha_t + \sigma \le 2$.
- Section 3, proof of Theorem 3 (`arXiv:2501.04572v3`, line 301) states that $\sigma_t \neq 0$ only
  when $\hat{\theta}_t^\top \tilde{\theta}_t > 0$; `exists_sigmaModGain_inner_neg_of_convex` shows
  this fails for a general compact convex set $\Theta = [1, 3]$ containing $\theta_* = 3$, whereas
  `sigmaModGain_inner_nonneg_of_closedBall` verifies it when $\Theta$ is a closed ball centered at
  the origin.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2501_04572

/-! ### Private algebraic, Hilbert-space, and coordinate helpers -/

section PrivateHelpers

private lemma sum_Icc_one_sub_succ (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (f t - f (t + 1)) = f 1 - f (T + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_Icc_one_succ, ih]
    ring

private lemma norm_leaky_contraction_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w v : E) {σ δ' lam : ℝ}
    (hσ : 0 < σ) (hδ' : 0 < δ') (hδ'_le : δ' ≤ 1)
    (hlam : 0 ≤ lam) (hsum : lam * ⟪v, v⟫_ℝ + σ ≤ 2 - δ') :
    ‖(1 - σ) • w - lam • (⟪w, v⟫_ℝ • v)‖ ≤ (1 - min σ δ') * ‖w‖ := by
  set γ : ℝ := lam * ⟪v, v⟫_ℝ
  set ρ : ℝ := min σ δ'
  have hγ_nn : 0 ≤ γ := mul_nonneg hlam real_inner_self_nonneg
  have hρ_pos : 0 < ρ := lt_min hσ hδ'
  have hρ_le_one : ρ ≤ 1 := le_trans (min_le_right σ δ') hδ'_le
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le_one
  have hρ_le_σ : ρ ≤ σ := min_le_left σ δ'
  have hρ_le_δ' : ρ ≤ δ' := min_le_right σ δ'
  have h1σ_sq : (1 - σ) ^ 2 ≤ (1 - ρ) ^ 2 := by
    have habs : |1 - σ| ≤ |1 - ρ| := by
      rw [abs_of_nonneg h1ρ_nn]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact sq_le_sq.mpr habs
  have h1σγ_sq : (1 - σ - γ) ^ 2 ≤ (1 - ρ) ^ 2 := by
    have habs : |1 - σ - γ| ≤ |1 - ρ| := by
      rw [abs_of_nonneg h1ρ_nn]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact sq_le_sq.mpr habs
  have hnorm_sq : ‖(1 - σ) • w - lam • (⟪w, v⟫_ℝ • v)‖ ^ 2 =
      (1 - σ) ^ 2 * ‖w‖ ^ 2 + lam * (-2 + 2 * σ + γ) * ⟪w, v⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, inner_smul_left, inner_smul_right, inner_smul_right,
      conj_trivial, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs,
      ← real_inner_self_eq_norm_sq v]
    dsimp only [γ]
    ring
  have hsq_le : ‖(1 - σ) • w - lam • (⟪w, v⟫_ℝ • v)‖ ^ 2 ≤ ((1 - ρ) * ‖w‖) ^ 2 := by
    rw [hnorm_sq, mul_pow]
    by_cases hsign : -2 + 2 * σ + γ ≤ 0
    · have hterm : lam * (-2 + 2 * σ + γ) * ⟪w, v⟫_ℝ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlam hsign) (sq_nonneg _)
      calc (1 - σ) ^ 2 * ‖w‖ ^ 2 + lam * (-2 + 2 * σ + γ) * ⟪w, v⟫_ℝ ^ 2
        _ ≤ (1 - σ) ^ 2 * ‖w‖ ^ 2 := add_le_of_nonpos_right hterm
        _ ≤ (1 - ρ) ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right h1σ_sq (sq_nonneg _)
    · push Not at hsign
      have hcs : ⟪w, v⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 * ⟪v, v⟫_ℝ := by
        have h1 : |⟪w, v⟫_ℝ| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
        have h2 : |⟪w, v⟫_ℝ| ^ 2 ≤ (‖w‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [sq_abs, mul_pow, real_inner_self_eq_norm_sq] using h2
      have hterm : lam * (-2 + 2 * σ + γ) * ⟪w, v⟫_ℝ ^ 2 ≤
          γ * (-2 + 2 * σ + γ) * ‖w‖ ^ 2 := by
        calc lam * (-2 + 2 * σ + γ) * ⟪w, v⟫_ℝ ^ 2
          _ ≤ lam * (-2 + 2 * σ + γ) * (‖w‖ ^ 2 * ⟪v, v⟫_ℝ) :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg hlam hsign.le)
          _ = γ * (-2 + 2 * σ + γ) * ‖w‖ ^ 2 := by dsimp only [γ]; ring
      have hid : (1 - σ) ^ 2 * ‖w‖ ^ 2 + γ * (-2 + 2 * σ + γ) * ‖w‖ ^ 2 =
          (1 - σ - γ) ^ 2 * ‖w‖ ^ 2 := by ring
      calc (1 - σ) ^ 2 * ‖w‖ ^ 2 + lam * (-2 + 2 * σ + γ) * ⟪w, v⟫_ℝ ^ 2
        _ ≤ (1 - σ) ^ 2 * ‖w‖ ^ 2 + γ * (-2 + 2 * σ + γ) * ‖w‖ ^ 2 :=
            add_le_add_right hterm _
        _ = (1 - σ - γ) ^ 2 * ‖w‖ ^ 2 := hid
        _ ≤ (1 - ρ) ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right h1σγ_sq (sq_nonneg _)
  have habs_le : |‖(1 - σ) • w - lam • (⟪w, v⟫_ℝ • v)‖| ≤ |(1 - ρ) * ‖w‖| :=
    sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg h1ρ_nn (norm_nonneg w))] at habs_le

private lemma fin_one_ofLp_single (c : ℝ) :
    (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1)).ofLp 0 = c := by
  simp

private lemma fin_one_inner_single (θ : EuclideanSpace ℝ (Fin 1)) (c : ℝ) :
    ⟪θ, EuclideanSpace.single 0 c⟫_ℝ = θ.ofLp 0 * c := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
  simp [mul_comm]

private lemma fin_one_norm_single (c : ℝ) :
    ‖(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [fin_one_ofLp_single, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq_eq_abs c

private lemma fin_two_norm_vec (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma fin_two_norm_le_of_sq {v : EuclideanSpace ℝ (Fin 2)} {B : ℝ}
    (hB : 0 ≤ B) (hsq : ‖v‖ ^ 2 ≤ B ^ 2) : ‖v‖ ≤ B := by
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg v), abs_of_nonneg hB] at habs

end PrivateHelpers

/-! ### Section 3: Normalized Gradient Online Linear Regression -/

section NormalizedRegression

/-- Single-step Lyapunov increment identity for normalized gradient descent on noiseless online
linear regression. -/
theorem normalizedReg_lyapunov_sub_eq {n : ℕ} (θstar θ x : EuclideanSpace ℝ (Fin n))
    (α m : ℝ) (hm : 0 < m) :
    let y := linearModelOutput θstar x
    let η := adaptiveLearningRate α m x
    let θ_next := gdStep (sqHalfLoss x y) η θ
    ‖θ_next - θstar‖ ^ 2 - ‖θ - θstar‖ ^ 2 =
      α * (-2 + α * (⟪x, x⟫_ℝ / (m + ⟪x, x⟫_ℝ))) *
        ((linearModelOutput θ x - y) ^ 2 / (m + ⟪x, x⟫_ℝ)) := by
  dsimp only
  have hden : m + ⟪x, x⟫_ℝ ≠ 0 := (add_pos_of_pos_of_nonneg hm real_inner_self_nonneg).ne'
  rw [gdStep_def, gradient_sqHalfLoss, adaptiveLearningRate_def, linearModelOutput_def,
    linearModelOutput_def]
  have hsub : θ - (α / (m + ⟪x, x⟫_ℝ)) • ((⟪θ, x⟫_ℝ - ⟪θstar, x⟫_ℝ) • x) - θstar =
      (θ - θstar) - ((α / (m + ⟪x, x⟫_ℝ)) * (⟪θ, x⟫_ℝ - ⟪θstar, x⟫_ℝ)) • x := by
    rw [smul_smul, sub_right_comm]
  rw [hsub, norm_sub_sq_real, inner_smul_right, inner_sub_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_self_eq_norm_sq x]
  field_simp [hden]
  ring

/-- Lyapunov monotonicity and uniform boundedness of all parameter, output, prediction-error,
learning-rate, and gradient signals for normalized gradient descent on noiseless online linear
regression under the literal step-size condition `0 < α t < 2`. -/
theorem normalizedReg_bounded_of_lt_two {n : ℕ} (θstar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (θhat : ℕ → EuclideanSpace ℝ (Fin n))
    {m : ℝ}
    (hx : ∃ B ≥ 0, ∀ t ≥ 1, ‖x t‖ ≤ B)
    (hm : 0 < m)
    (hα : ∀ t ≥ 1, 0 < α t ∧ α t < 2)
    (htraj : IsGdTraj (fun t ↦ sqHalfLoss (x t) (linearModelOutput θstar (x t)))
      (fun t ↦ adaptiveLearningRate (α t) m (x t)) θhat) :
    (∀ t ≥ 1, ‖θhat (t + 1) - θstar‖ ^ 2 ≤ ‖θhat t - θstar‖ ^ 2) ∧
    (∃ M_θ ≥ 0, ∀ t ≥ 1, ‖θhat t‖ ≤ M_θ) ∧
    (∃ M_err ≥ 0, ∀ t ≥ 1, ‖θhat t - θstar‖ ≤ M_err) ∧
    (∃ M_y ≥ 0, ∀ t ≥ 1, |linearModelOutput (θhat t) (x t)| ≤ M_y) ∧
    (∃ M_e ≥ 0, ∀ t ≥ 1,
      |linearModelOutput (θhat t) (x t) - linearModelOutput θstar (x t)| ≤ M_e) ∧
    (∃ M_η ≥ 0, ∀ t ≥ 1, |adaptiveLearningRate (α t) m (x t)| ≤ M_η) ∧
    (∃ M_g ≥ 0, ∀ t ≥ 1,
      ‖gradient (sqHalfLoss (x t) (linearModelOutput θstar (x t))) (θhat t)‖ ≤ M_g) := by
  obtain ⟨B, hB, hxB⟩ := hx
  have hmono : ∀ t ≥ 1, ‖θhat (t + 1) - θstar‖ ^ 2 ≤ ‖θhat t - θstar‖ ^ 2 := by
    intro t ht
    have hlyap := normalizedReg_lyapunov_sub_eq θstar (θhat t) (x t) (α t) m hm
    dsimp only at hlyap
    have hden_pos : 0 < m + ⟪x t, x t⟫_ℝ := add_pos_of_pos_of_nonneg hm real_inner_self_nonneg
    have hfrac_le : ⟪x t, x t⟫_ℝ / (m + ⟪x t, x t⟫_ℝ) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_left hm.le) hden_pos.le
    have hα_pos : 0 < α t := (hα t ht).1
    have hα_lt2 : α t < 2 := (hα t ht).2
    have hfac_nonpos : α t * (-2 + α t * (⟪x t, x t⟫_ℝ / (m + ⟪x t, x t⟫_ℝ))) ≤ 0 := by
      have hmid : α t * (⟪x t, x t⟫_ℝ / (m + ⟪x t, x t⟫_ℝ)) ≤ α t := by
        simpa using mul_le_mul_of_nonneg_left hfrac_le hα_pos.le
      exact mul_nonpos_of_nonneg_of_nonpos hα_pos.le (by linarith)
    have herr_nn : 0 ≤ (linearModelOutput (θhat t) (x t) - linearModelOutput θstar (x t)) ^ 2 /
        (m + ⟪x t, x t⟫_ℝ) := div_nonneg (sq_nonneg _) hden_pos.le
    rw [isGdTraj_iff.mp htraj t ht]
    linarith [mul_nonpos_of_nonpos_of_nonneg hfac_nonpos herr_nn]
  have herr_le : ∀ t ≥ 1, ‖θhat t - θstar‖ ≤ ‖θhat 1 - θstar‖ := by
    intro t ht
    have hsq : ‖θhat t - θstar‖ ^ 2 ≤ ‖θhat 1 - θstar‖ ^ 2 := by
      induction t, ht using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact le_trans (hmono k hk) ih
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  have hθ_le : ∀ t ≥ 1, ‖θhat t‖ ≤ ‖θhat 1 - θstar‖ + ‖θstar‖ := by
    intro t ht
    calc ‖θhat t‖ = ‖(θhat t - θstar) + θstar‖ := by abel_nf
      _ ≤ ‖θhat t - θstar‖ + ‖θstar‖ := norm_add_le _ _
      _ ≤ ‖θhat 1 - θstar‖ + ‖θstar‖ := by linarith [herr_le t ht]
  have hy_le : ∀ t ≥ 1, |linearModelOutput (θhat t) (x t)| ≤
      (‖θhat 1 - θstar‖ + ‖θstar‖) * B := by
    intro t ht
    rw [linearModelOutput_def]
    calc |⟪θhat t, x t⟫_ℝ| ≤ ‖θhat t‖ * ‖x t‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖θhat 1 - θstar‖ + ‖θstar‖) * B :=
          mul_le_mul (hθ_le t ht) (hxB t ht) (norm_nonneg _)
            (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have he_le : ∀ t ≥ 1, |linearModelOutput (θhat t) (x t) - linearModelOutput θstar (x t)| ≤
      ‖θhat 1 - θstar‖ * B := by
    intro t ht
    rw [linearModelOutput_def, linearModelOutput_def, ← inner_sub_left]
    calc |⟪θhat t - θstar, x t⟫_ℝ| ≤ ‖θhat t - θstar‖ * ‖x t‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖θhat 1 - θstar‖ * B :=
          mul_le_mul (herr_le t ht) (hxB t ht) (norm_nonneg _) (norm_nonneg _)
  have hη_le : ∀ t ≥ 1, |adaptiveLearningRate (α t) m (x t)| ≤ 2 / m := by
    intro t ht
    have hαt_pos : 0 < α t := (hα t ht).1
    rw [abs_of_nonneg (adaptiveLearningRate_nonneg hαt_pos.le hm (x t))]
    exact le_trans (adaptiveLearningRate_le_div_m hαt_pos.le hm (x t))
      (div_le_div_of_nonneg_right (hα t ht).2.le hm.le)
  have hg_le : ∀ t ≥ 1, ‖gradient (sqHalfLoss (x t) (linearModelOutput θstar (x t))) (θhat t)‖ ≤
      (‖θhat 1 - θstar‖ * B) * B := by
    intro t ht
    rw [gradient_sqHalfLoss, norm_smul, Real.norm_eq_abs, ← linearModelOutput_def]
    exact mul_le_mul (he_le t ht) (hxB t ht) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) hB)
  refine ⟨hmono, ⟨_, add_nonneg (norm_nonneg _) (norm_nonneg _), hθ_le⟩,
    ⟨_, norm_nonneg _, herr_le⟩,
    ⟨_, mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hB, hy_le⟩,
    ⟨_, mul_nonneg (norm_nonneg _) hB, he_le⟩,
    ⟨2 / m, div_nonneg (by norm_num) hm.le, hη_le⟩,
    ⟨_, mul_nonneg (mul_nonneg (norm_nonneg _) hB) hB, hg_le⟩⟩

private lemma normalizedReg_step_bound {n : ℕ} (θstar θ x : EuclideanSpace ℝ (Fin n))
    {α m B α_min : ℝ} (hm : 0 < m) (hx : ‖x‖ ≤ B)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hα_lt : α < 2) :
    let y := linearModelOutput θstar x
    let θ_next := gdStep (sqHalfLoss x y) (adaptiveLearningRate α m x) θ
    ((2 * m * α_min) / (m + B ^ 2) ^ 2) * (linearModelOutput θ x - y) ^ 2 ≤
      ‖θ - θstar‖ ^ 2 - ‖θ_next - θstar‖ ^ 2 := by
  dsimp only
  have hden_pos : 0 < m + ⟪x, x⟫_ℝ := add_pos_of_pos_of_nonneg hm real_inner_self_nonneg
  have hmB_pos : 0 < m + B ^ 2 := add_pos_of_pos_of_nonneg hm (sq_nonneg B)
  have hxx_le : ⟪x, x⟫_ℝ ≤ B ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hden_le : m + ⟪x, x⟫_ℝ ≤ m + B ^ 2 := add_le_add_right hxx_le m
  have hfrac_le : ⟪x, x⟫_ℝ / (m + ⟪x, x⟫_ℝ) ≤ B ^ 2 / (m + B ^ 2) := by
    rw [div_le_div_iff₀ hden_pos hmB_pos]
    nlinarith
  have hα_pos : 0 < α := lt_of_lt_of_le hα_min hα_lo
  have hinner_pos : 0 < 2 * m / (m + B ^ 2) := by positivity
  have hinner : 2 * m / (m + B ^ 2) ≤ 2 - α * (⟪x, x⟫_ℝ / (m + ⟪x, x⟫_ℝ)) := by
    have hmul : α * (⟪x, x⟫_ℝ / (m + ⟪x, x⟫_ℝ)) ≤ 2 * (B ^ 2 / (m + B ^ 2)) :=
      mul_le_mul hα_lt.le hfrac_le (div_nonneg real_inner_self_nonneg hden_pos.le) (by norm_num)
    have hid : 2 - 2 * (B ^ 2 / (m + B ^ 2)) = 2 * m / (m + B ^ 2) := by
      field_simp [hmB_pos.ne']
      ring
    linarith
  have hfac_le : α_min * (2 * m / (m + B ^ 2)) ≤ α * (2 - α * (⟪x, x⟫_ℝ / (m + ⟪x, x⟫_ℝ))) :=
    mul_le_mul hα_lo hinner hinner_pos.le hα_pos.le
  have herr_le : (linearModelOutput θ x - linearModelOutput θstar x) ^ 2 / (m + B ^ 2) ≤
      (linearModelOutput θ x - linearModelOutput θstar x) ^ 2 / (m + ⟪x, x⟫_ℝ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  have hlyap := normalizedReg_lyapunov_sub_eq θstar θ x α m hm
  dsimp only at hlyap
  calc ((2 * m * α_min) / (m + B ^ 2) ^ 2) *
        (linearModelOutput θ x - linearModelOutput θstar x) ^ 2
    _ = (α_min * (2 * m / (m + B ^ 2))) *
        ((linearModelOutput θ x - linearModelOutput θstar x) ^ 2 / (m + B ^ 2)) := by
        field_simp [hmB_pos.ne']
    _ ≤ (α * (2 - α * (⟪x, x⟫_ℝ / (m + ⟪x, x⟫_ℝ)))) *
        ((linearModelOutput θ x - linearModelOutput θstar x) ^ 2 / (m + ⟪x, x⟫_ℝ)) :=
        mul_le_mul hfac_le herr_le (div_nonneg (sq_nonneg _) hmB_pos.le)
          (mul_nonneg hα_pos.le (le_trans hinner_pos.le hinner))
    _ = -(α * (-2 + α * (⟪x, x⟫_ℝ / (m + ⟪x, x⟫_ℝ))) *
        ((linearModelOutput θ x - linearModelOutput θstar x) ^ 2 / (m + ⟪x, x⟫_ℝ))) := by ring
    _ = ‖θ - θstar‖ ^ 2 -
        ‖gdStep (sqHalfLoss x (linearModelOutput θstar x)) (adaptiveLearningRate α m x) θ -
          θstar‖ ^ 2 := by rw [← hlyap]; ring

/-- Telescoping cumulative squared prediction-error bound over `{1, …, T}` for normalized
gradient descent on noiseless online linear regression under a uniform positive lower bound
`α_min ≤ α t` and `α t < 2`. -/
theorem normalizedReg_sum_Icc_error_sq_le {n : ℕ} (θstar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (θhat : ℕ → EuclideanSpace ℝ (Fin n))
    {m B α_min : ℝ} {T : ℕ}
    (hm : 0 < m) (hx : ∀ t ∈ Finset.Icc 1 T, ‖x t‖ ≤ B)
    (hα_min : 0 < α_min)
    (hα : ∀ t ∈ Finset.Icc 1 T, α_min ≤ α t ∧ α t < 2)
    (htraj : IsGdTraj (fun t ↦ sqHalfLoss (x t) (linearModelOutput θstar (x t)))
      (fun t ↦ adaptiveLearningRate (α t) m (x t)) θhat) :
    let y := fun t ↦ linearModelOutput θstar (x t)
    ∑ t ∈ Finset.Icc 1 T, (linearModelOutput (θhat t) (x t) - y t) ^ 2 ≤
      ((m + B ^ 2) ^ 2 / (2 * m * α_min)) * ‖θhat 1 - θstar‖ ^ 2 := by
  dsimp only
  have hmB_pos : 0 < m + B ^ 2 := add_pos_of_pos_of_nonneg hm (sq_nonneg B)
  have hmB_sq_pos : 0 < (m + B ^ 2) ^ 2 := sq_pos_of_pos hmB_pos
  have hden_pos : 0 < 2 * m * α_min := by positivity
  set γ : ℝ := (2 * m * α_min) / (m + B ^ 2) ^ 2
  have hγ_pos : 0 < γ := div_pos hden_pos hmB_sq_pos
  have hsum_le : γ * ∑ t ∈ Finset.Icc 1 T,
      (linearModelOutput (θhat t) (x t) - linearModelOutput θstar (x t)) ^ 2 ≤
      ‖θhat 1 - θstar‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.Icc 1 T,
          γ * (linearModelOutput (θhat t) (x t) - linearModelOutput θstar (x t)) ^ 2
      _ ≤ ∑ t ∈ Finset.Icc 1 T, (‖θhat t - θstar‖ ^ 2 - ‖θhat (t + 1) - θstar‖ ^ 2) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hstep := normalizedReg_step_bound θstar (θhat t) (x t) hm (hx t ht)
            hα_min (hα t ht).1 (hα t ht).2
          dsimp only at hstep
          rw [isGdTraj_iff.mp htraj t (Finset.mem_Icc.mp ht).1]
          exact hstep
      _ = ‖θhat 1 - θstar‖ ^ 2 - ‖θhat (T + 1) - θstar‖ ^ 2 :=
          sum_Icc_one_sub_succ (fun t ↦ ‖θhat t - θstar‖ ^ 2) T
      _ ≤ ‖θhat 1 - θstar‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  calc ∑ t ∈ Finset.Icc 1 T,
        (linearModelOutput (θhat t) (x t) - linearModelOutput θstar (x t)) ^ 2
    _ = γ⁻¹ * (γ * ∑ t ∈ Finset.Icc 1 T,
        (linearModelOutput (θhat t) (x t) - linearModelOutput θstar (x t)) ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hγ_pos.ne', one_mul]
    _ ≤ γ⁻¹ * ‖θhat 1 - θstar‖ ^ 2 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hγ_pos.le)
    _ = ((m + B ^ 2) ^ 2 / (2 * m * α_min)) * ‖θhat 1 - θstar‖ ^ 2 := by
        dsimp only [γ]; rw [inv_div]

/-- Stability, uniform signal boundedness, square-summability of prediction errors, and
asymptotic convergence $\hat{y}_t - y_t \to 0$ for normalized gradient descent on noiseless
online linear regression under the sharp uniform positive lower bound
$\alpha_t \in [\alpha_{\min}, 2)$ with $\alpha_{\min} > 0$. -/
theorem normalizedReg_bounded_and_tendsto_zero {n : ℕ} (θstar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (θhat : ℕ → EuclideanSpace ℝ (Fin n))
    {m : ℝ}
    (hx : ∃ B ≥ 0, ∀ t ≥ 1, ‖x t‖ ≤ B)
    (hm : 0 < m)
    (hα : ∃ α_min > 0, ∀ t ≥ 1, α_min ≤ α t ∧ α t < 2)
    (htraj : IsGdTraj (fun t ↦ sqHalfLoss (x t) (linearModelOutput θstar (x t)))
      (fun t ↦ adaptiveLearningRate (α t) m (x t)) θhat) :
    let y := fun t ↦ linearModelOutput θstar (x t)
    let η := fun t ↦ adaptiveLearningRate (α t) m (x t)
    let ℓ := fun t ↦ sqHalfLoss (x t) (y t)
    (∀ t ≥ 1, ‖θhat (t + 1) - θstar‖ ^ 2 ≤ ‖θhat t - θstar‖ ^ 2) ∧
    (∃ M_θ ≥ 0, ∀ t ≥ 1, ‖θhat t‖ ≤ M_θ) ∧
    (∃ M_err ≥ 0, ∀ t ≥ 1, ‖θhat t - θstar‖ ≤ M_err) ∧
    (∃ M_y ≥ 0, ∀ t ≥ 1, |linearModelOutput (θhat t) (x t)| ≤ M_y) ∧
    (∃ M_e ≥ 0, ∀ t ≥ 1, |linearModelOutput (θhat t) (x t) - y t| ≤ M_e) ∧
    (∃ M_η ≥ 0, ∀ t ≥ 1, |η t| ≤ M_η) ∧
    (∃ M_g ≥ 0, ∀ t ≥ 1, ‖gradient (ℓ t) (θhat t)‖ ≤ M_g) ∧
    (∃ c₁ > 0, ∀ T : ℕ,
      ∑ t ∈ Finset.Icc 1 T, (linearModelOutput (θhat t) (x t) - y t) ^ 2 ≤
        c₁ * ‖θhat 1 - θstar‖ ^ 2) ∧
    Summable (fun t : ℕ ↦ (linearModelOutput (θhat (t + 1)) (x (t + 1)) - y (t + 1)) ^ 2) ∧
    Filter.Tendsto (fun t : ℕ ↦ linearModelOutput (θhat t) (x t) - y t)
      Filter.atTop (nhds 0) := by
  dsimp only
  obtain ⟨B, hB, hxB⟩ := hx
  obtain ⟨α_min, hα_min, hα_bds⟩ := hα
  have hα_lt_two : ∀ t ≥ 1, 0 < α t ∧ α t < 2 :=
    fun t ht ↦ ⟨lt_of_lt_of_le hα_min (hα_bds t ht).1, (hα_bds t ht).2⟩
  have hbdd := normalizedReg_bounded_of_lt_two θstar x α θhat ⟨B, hB, hxB⟩ hm hα_lt_two htraj
  set c₁ : ℝ := (m + B ^ 2) ^ 2 / (2 * m * α_min)
  have hc₁_pos : 0 < c₁ := by positivity
  have hsum_Icc : ∀ T : ℕ,
      ∑ t ∈ Finset.Icc 1 T, (linearModelOutput (θhat t) (x t) - linearModelOutput θstar (x t)) ^ 2 ≤
        c₁ * ‖θhat 1 - θstar‖ ^ 2 := by
    intro T
    exact normalizedReg_sum_Icc_error_sq_le θstar x α θhat hm
      (fun t ht ↦ hxB t (Finset.mem_Icc.mp ht).1) hα_min
      (fun t ht ↦ hα_bds t (Finset.mem_Icc.mp ht).1) htraj
  have hsum_range : ∀ T : ℕ,
      ∑ t ∈ Finset.range T,
        (linearModelOutput (θhat (t + 1)) (x (t + 1)) -
          linearModelOutput θstar (x (t + 1))) ^ 2 ≤ c₁ * ‖θhat 1 - θstar‖ ^ 2 := by
    intro T
    have heq : ∑ t ∈ Finset.range T,
          (linearModelOutput (θhat (t + 1)) (x (t + 1)) -
            linearModelOutput θstar (x (t + 1))) ^ 2 =
        ∑ t ∈ Finset.Icc 1 T,
          (linearModelOutput (θhat t) (x t) - linearModelOutput θstar (x t)) ^ 2 := by
      induction T with
      | zero => simp
      | succ T ih => rw [Finset.sum_range_succ, sum_Icc_one_succ, ih]
    rw [heq]
    exact hsum_Icc T
  have hsummable : Summable (fun t : ℕ ↦
      (linearModelOutput (θhat (t + 1)) (x (t + 1)) -
        linearModelOutput θstar (x (t + 1))) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_range
  have htendsto : Filter.Tendsto
      (fun t : ℕ ↦ linearModelOutput (θhat t) (x t) - linearModelOutput θstar (x t))
      Filter.atTop (nhds 0) := by
    have hsq_lim := hsummable.tendsto_atTop_zero
    have habs_lim : Filter.Tendsto
        (fun t : ℕ ↦ |linearModelOutput (θhat (t + 1)) (x (t + 1)) -
          linearModelOutput θstar (x (t + 1))|)
        Filter.atTop (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun t ↦ ?_
      exact Real.sqrt_sq_eq_abs _
    have hshift : Filter.Tendsto
        (fun t : ℕ ↦ linearModelOutput (θhat (t + 1)) (x (t + 1)) -
          linearModelOutput θstar (x (t + 1)))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs] using habs_lim
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
  exact ⟨hbdd.1, hbdd.2.1, hbdd.2.2.1, hbdd.2.2.2.1, hbdd.2.2.2.2.1, hbdd.2.2.2.2.2.1,
    hbdd.2.2.2.2.2.2, ⟨c₁, hc₁_pos, hsum_Icc⟩, hsummable, htendsto⟩

/-- Counterexample showing that without a uniform positive lower bound on `α t` (even when
`0 < α t < 2` for every `t ≥ 1`), the prediction error of normalized gradient descent can remain
strictly bounded away from zero and fail to be square-summable. -/
theorem not_theorem2_without_uniform_alpha_lower_bound :
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let θstar : EuclideanSpace ℝ (Fin 1) := 0
    let y : ℕ → ℝ := fun t ↦ linearModelOutput θstar (x t)
    let m : ℝ := 1
    let α : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1) ^ 2
    let η : ℕ → ℝ := fun t ↦ adaptiveLearningRate (α t) m (x t)
    let ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ sqHalfLoss (x t) (y t)
    let θhat : ℕ → EuclideanSpace ℝ (Fin 1) :=
      Nat.rec 0 fun n prev ↦
        if n = 0 then EuclideanSpace.single 0 1 else gdStep (ℓ n) (η n) prev
    IsGdTraj ℓ η θhat ∧
    (∀ t : ℕ, t ≥ 1 → ‖x t‖ ≤ 1) ∧
    0 < m ∧
    (∀ t : ℕ, t ≥ 1 → 0 < α t ∧ α t < 2) ∧
    (∀ t : ℕ, t ≥ 1 → 1 / 2 + 1 / (2 * (t : ℝ)) ≤ (θhat t).ofLp 0) ∧
    (∀ t : ℕ, t ≥ 1 → (1 / 2 : ℝ) < linearModelOutput (θhat t) (x t) - y t) ∧
    ¬ Filter.Tendsto (fun t ↦ linearModelOutput (θhat t) (x t) - y t) Filter.atTop (nhds 0) ∧
    ¬ Summable (fun t ↦ (linearModelOutput (θhat (t + 1)) (x (t + 1)) - y (t + 1)) ^ 2) := by
  dsimp only
  set x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  set θstar : EuclideanSpace ℝ (Fin 1) := 0
  set y : ℕ → ℝ := fun t ↦ linearModelOutput θstar (x t)
  set m : ℝ := 1
  set α : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1) ^ 2
  set η : ℕ → ℝ := fun t ↦ adaptiveLearningRate (α t) m (x t)
  set ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ sqHalfLoss (x t) (y t)
  set θhat : ℕ → EuclideanSpace ℝ (Fin 1) :=
    Nat.rec 0 fun n prev ↦
      if n = 0 then EuclideanSpace.single 0 1 else gdStep (ℓ n) (η n) prev
  change IsGdTraj ℓ η θhat ∧
    (∀ t : ℕ, t ≥ 1 → ‖x t‖ ≤ 1) ∧
    0 < m ∧
    (∀ t : ℕ, t ≥ 1 → 0 < α t ∧ α t < 2) ∧
    (∀ t : ℕ, t ≥ 1 → 1 / 2 + 1 / (2 * (t : ℝ)) ≤ (θhat t).ofLp 0) ∧
    (∀ t : ℕ, t ≥ 1 → (1 / 2 : ℝ) < linearModelOutput (θhat t) (x t) - y t) ∧
    ¬ Filter.Tendsto (fun t ↦ linearModelOutput (θhat t) (x t) - y t) Filter.atTop (nhds 0) ∧
    ¬ Summable (fun t ↦ (linearModelOutput (θhat (t + 1)) (x (t + 1)) - y (t + 1)) ^ 2)
  have htraj : IsGdTraj ℓ η θhat := by
    rw [isGdTraj_iff]
    intro t ht
    cases t with
    | zero => omega
    | succ k => rfl
  have hx_norm : ∀ t : ℕ, t ≥ 1 → ‖x t‖ ≤ 1 := by
    intro _ _
    simp only [x, fin_one_norm_single, abs_one, le_refl]
  have hm_pos : 0 < m := zero_lt_one
  have hα_bds : ∀ t : ℕ, t ≥ 1 → 0 < α t ∧ α t < 2 := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hden : (4 : ℝ) ≤ ((t : ℝ) + 1) ^ 2 := by nlinarith
    dsimp only [α]
    refine ⟨div_pos zero_lt_one (by linarith), ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hcoord : ∀ t : ℕ, t ≥ 1 → 1 / 2 + 1 / (2 * (t : ℝ)) ≤ (θhat t).ofLp 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      simp only [θhat, Nat.rec_one, ↓reduceIte, fin_one_ofLp_single]
      norm_num
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      rw [isGdTraj_iff.mp htraj k hk, gdStep_def]
      dsimp only [ℓ, η, y, x, θstar, α, m]
      rw [gradient_sqHalfLoss, adaptiveLearningRate_def, linearModelOutput_def]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        inner_zero_left, sub_zero, fin_one_inner_single, mul_one, fin_one_ofLp_single]
      have hfac_nn : 0 ≤ 1 - 1 / ((k : ℝ) + 1) ^ 2 / (1 + 1) := by
        have hden : (4 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith [sq_nonneg ((k : ℝ) - 1)]
        rw [sub_nonneg, div_le_one (by norm_num), div_le_iff₀ (by linarith)]
        linarith
      have hmul : (1 / 2 + 1 / (2 * (k : ℝ))) * (1 - 1 / ((k : ℝ) + 1) ^ 2 / (1 + 1)) ≤
          (θhat k).ofLp 0 * (1 - 1 / ((k : ℝ) + 1) ^ 2 / (1 + 1)) :=
        mul_le_mul_of_nonneg_right ih hfac_nn
      have hring : (θhat k).ofLp 0 - 1 / ((k : ℝ) + 1) ^ 2 / (1 + 1) * (θhat k).ofLp 0 =
          (θhat k).ofLp 0 * (1 - 1 / ((k : ℝ) + 1) ^ 2 / (1 + 1)) := by ring
      rw [hring]
      refine le_trans ?_ hmul
      push_cast
      have hdiff : (1 / 2 + 1 / (2 * (k : ℝ))) * (1 - 1 / ((k : ℝ) + 1) ^ 2 / (1 + 1)) -
          (1 / 2 + 1 / (2 * ((k : ℝ) + 1))) = 1 / (4 * (k : ℝ) * ((k : ℝ) + 1)) := by
        rw [div_div]
        field_simp [hk_pos.ne', hk1_pos.ne']
        ring
      have hpos : 0 ≤ 1 / (4 * (k : ℝ) * ((k : ℝ) + 1)) := by positivity
      linarith
  have herr_gt : ∀ t : ℕ, t ≥ 1 → (1 / 2 : ℝ) < linearModelOutput (θhat t) (x t) - y t := by
    intro t ht
    dsimp only [y, x, θstar]
    rw [linearModelOutput_def, linearModelOutput_def, inner_zero_left, sub_zero,
      fin_one_inner_single, mul_one]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
    have hinv : 0 < 1 / (2 * (t : ℝ)) := by positivity
    linarith [hcoord t ht]
  have hnot_lim : ¬ Filter.Tendsto (fun t ↦ linearModelOutput (θhat t) (x t) - y t)
      Filter.atTop (nhds 0) := by
    intro hlim
    have hev := (tendsto_order.mp hlim).2 (1 / 2) (by norm_num)
    obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop 1))
    have ht' := ht (max t 1) (le_max_left t 1)
    linarith [herr_gt (max t 1) (le_max_right t 1), ht'.1]
  have hnot_sum : ¬ Summable
      (fun t ↦ (linearModelOutput (θhat (t + 1)) (x (t + 1)) - y (t + 1)) ^ 2) := by
    intro hsum
    have hev := (tendsto_order.mp hsum.tendsto_atTop_zero).2 (1 / 4) (by norm_num)
    obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp hev
    have hgt := herr_gt (t + 1) (Nat.le_add_left 1 t)
    have hsq : (1 / 4 : ℝ) < (linearModelOutput (θhat (t + 1)) (x (t + 1)) - y (t + 1)) ^ 2 := by
      nlinarith
    linarith [ht t le_rfl]
  exact ⟨htraj, hx_norm, hm_pos, hα_bds, hcoord, herr_gt, hnot_lim, hnot_sum⟩

end NormalizedRegression

/-! ### Section 3: Disturbed Regression with $\sigma$-Modification -/

section LeakyRegression

/-- Uniform boundedness of all parameter, output, prediction-error, learning-rate, leakage-gain,
and loss-gradient signals for $\sigma$-modified gradient descent under bounded disturbances
$|d_t| \le d$, normalization $m > \max\{d, 1\}$, and coupled step-size bound
$0 < \alpha_t$ with $\alpha_t + \sigma \le 2$. -/
theorem leakyReg_uniformly_bounded {n : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin n))}
    {θstar : EuclideanSpace ℝ (Fin n)} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {d_seq α : ℕ → ℝ} {θhat : ℕ → EuclideanSpace ℝ (Fin n)} {d m σ : ℝ}
    (hΘ : ∃ R ≥ 0, ∀ θ ∈ Θ, ‖θ‖ ≤ R)
    (hθstar : θstar ∈ Θ)
    (hx : ∃ B ≥ 0, ∀ t ≥ 1, ‖x t‖ ≤ B)
    (hd_nn : 0 ≤ d)
    (hd : ∀ t ≥ 1, |d_seq t| ≤ d)
    (hm : max d 1 < m)
    (hσ : 0 < σ)
    (hα : ∀ t ≥ 1, 0 < α t ∧ α t + σ ≤ 2)
    (htraj : IsLeakyGdTraj Θ
      (fun t ↦ sqHalfLoss (x t) (disturbedLinearModelOutput θstar (x t) (d_seq t)))
      (fun t ↦ adaptiveLearningRate (α t) m (x t)) σ θhat) :
    let y := fun t ↦ disturbedLinearModelOutput θstar (x t) (d_seq t)
    let η := fun t ↦ adaptiveLearningRate (α t) m (x t)
    let ℓ := fun t ↦ sqHalfLoss (x t) (y t)
    (∃ M_θ ≥ 0, ∀ t ≥ 1, ‖θhat t‖ ≤ M_θ) ∧
    (∃ M_err ≥ 0, ∀ t ≥ 1, ‖θhat t - θstar‖ ≤ M_err) ∧
    (∃ M_y ≥ 0, ∀ t ≥ 1, |linearModelOutput (θhat t) (x t)| ≤ M_y) ∧
    (∃ M_e ≥ 0, ∀ t ≥ 1, |linearModelOutput (θhat t) (x t) - y t| ≤ M_e) ∧
    (∃ M_η ≥ 0, ∀ t ≥ 1, |η t| ≤ M_η) ∧
    (∃ M_σ ≥ 0, ∀ t ≥ 1, |sigmaModGain Θ σ (θhat t)| ≤ M_σ) ∧
    (∃ M_g ≥ 0, ∀ t ≥ 1, ‖gradient (ℓ t) (θhat t)‖ ≤ M_g) := by
  dsimp only
  obtain ⟨R, hR, hΘR⟩ := hΘ
  obtain ⟨B, hB, hxB⟩ := hx
  have hm1 : 1 < m := lt_of_le_of_lt (le_max_right d 1) hm
  have hm_pos : 0 < m := lt_trans zero_lt_one hm1
  have hmB_pos : 0 < m + B ^ 2 := add_pos_of_pos_of_nonneg hm_pos (sq_nonneg B)
  have hσ_lt2 : σ < 2 := by
    have h1 := hα 1 le_rfl
    linarith
  set δ : ℝ := (2 - σ) * (m / (m + B ^ 2))
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hσ_lt2) (div_pos hm_pos hmB_pos)
  have hθstar_norm : ‖θstar‖ ≤ R := hΘR θstar hθstar
  set δ' : ℝ := min 1 δ
  have hδ'_pos : 0 < δ' := lt_min zero_lt_one hδ
  have hδ'_le_one : δ' ≤ 1 := min_le_left 1 δ
  have hδ'_le_δ : δ' ≤ δ := min_le_right 1 δ
  set ρ : ℝ := min σ δ'
  have hρ_pos : 0 < ρ := lt_min hσ hδ'_pos
  have hρ_le_one : ρ ≤ 1 := le_trans (min_le_right σ δ') hδ'_le_one
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le_one
  set C_in : ℝ := 2 * R + (4 * R * B ^ 2 + 2 * d * B) / m
  set C_out : ℝ := (2 * d * B) / m + σ * R
  set M_err : ℝ := max ‖θhat 1 - θstar‖ (max C_in (C_out / ρ))
  have hM_err_nn : 0 ≤ M_err := le_trans (norm_nonneg _) (le_max_left _ _)
  have herr_bound : ∀ t ≥ 1, ‖θhat t - θstar‖ ≤ M_err := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ k hk ih =>
      have hk_step := isLeakyGdTraj_iff.mp htraj k hk
      rw [leakyGdStep_def, gradient_sqHalfLoss, disturbedLinearModelOutput_def] at hk_step
      have hαk_pos : 0 < α k := (hα k hk).1
      have hαk_lt2 : α k < 2 := by linarith [(hα k hk).2]
      have hηk_nn : 0 ≤ adaptiveLearningRate (α k) m (x k) :=
        adaptiveLearningRate_nonneg hαk_pos.le hm_pos (x k)
      have hηk_le : adaptiveLearningRate (α k) m (x k) ≤ 2 / m :=
        le_trans (adaptiveLearningRate_le_div_m hαk_pos.le hm_pos (x k))
          (div_le_div_of_nonneg_right hαk_lt2.le hm_pos.le)
      have herr_inner : ⟪θhat k, x k⟫_ℝ - (⟪θstar, x k⟫_ℝ + d_seq k) =
          ⟪θhat k - θstar, x k⟫_ℝ - d_seq k := by
        rw [inner_sub_left]; ring
      by_cases hmem : θhat k ∈ Θ
      · have hθk_norm : ‖θhat k‖ ≤ R := hΘR (θhat k) hmem
        have htilde_k : ‖θhat k - θstar‖ ≤ 2 * R := by
          calc ‖θhat k - θstar‖ ≤ ‖θhat k‖ + ‖θstar‖ := norm_sub_le _ _
            _ ≤ R + R := add_le_add hθk_norm hθstar_norm
            _ = 2 * R := by ring
        have hvec_in : θhat (k + 1) - θstar =
            (θhat k - θstar) -
              adaptiveLearningRate (α k) m (x k) •
                ((⟪θhat k - θstar, x k⟫_ℝ - d_seq k) • x k) := by
          rw [hk_step, sigmaModGain_of_mem σ hmem, zero_smul, sub_zero, herr_inner]
          abel
        have hgrad_le : ‖adaptiveLearningRate (α k) m (x k) •
            ((⟪θhat k - θstar, x k⟫_ℝ - d_seq k) • x k)‖ ≤
            (4 * R * B ^ 2 + 2 * d * B) / m := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hηk_nn]
          have he_abs : |⟪θhat k - θstar, x k⟫_ℝ - d_seq k| ≤ 2 * R * B + d := by
            calc |⟪θhat k - θstar, x k⟫_ℝ - d_seq k|
              _ ≤ |⟪θhat k - θstar, x k⟫_ℝ| + |d_seq k| := abs_sub _ _
              _ ≤ ‖θhat k - θstar‖ * ‖x k‖ + d :=
                  add_le_add (abs_real_inner_le_norm _ _) (hd k hk)
              _ ≤ (2 * R) * B + d := by
                  linarith [mul_le_mul htilde_k (hxB k hk) (norm_nonneg _) (by linarith)]
          calc adaptiveLearningRate (α k) m (x k) *
                (|⟪θhat k - θstar, x k⟫_ℝ - d_seq k| * ‖x k‖)
            _ ≤ (2 / m) * ((2 * R * B + d) * B) :=
                mul_le_mul hηk_le
                  (mul_le_mul he_abs (hxB k hk) (norm_nonneg _) (by positivity))
                  (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)
            _ = (4 * R * B ^ 2 + 2 * d * B) / m := by ring
        have hstep_in : ‖θhat (k + 1) - θstar‖ ≤ C_in := by
          rw [hvec_in]
          calc ‖(θhat k - θstar) -
                adaptiveLearningRate (α k) m (x k) •
                  ((⟪θhat k - θstar, x k⟫_ℝ - d_seq k) • x k)‖
            _ ≤ ‖θhat k - θstar‖ +
                ‖adaptiveLearningRate (α k) m (x k) •
                  ((⟪θhat k - θstar, x k⟫_ℝ - d_seq k) • x k)‖ := norm_sub_le _ _
            _ ≤ 2 * R + (4 * R * B ^ 2 + 2 * d * B) / m := add_le_add htilde_k hgrad_le
        exact le_trans hstep_in (le_trans (le_max_left _ _) (le_max_right _ _))
      · have hσ_split : σ • θhat k = σ • (θhat k - θstar) + σ • θstar := by
          rw [← smul_add, sub_add_cancel]
        have hvec_out : θhat (k + 1) - θstar =
            ((1 - σ) • (θhat k - θstar) -
              adaptiveLearningRate (α k) m (x k) • (⟪θhat k - θstar, x k⟫_ℝ • x k)) +
            ((adaptiveLearningRate (α k) m (x k) * d_seq k) • x k - σ • θstar) := by
          rw [hk_step, sigmaModGain_of_notMem σ hmem, herr_inner, hσ_split, sub_smul, smul_sub,
            ← smul_smul, sub_smul, one_smul]
          abel_nf
        have hden_pos : 0 < m + ⟪x k, x k⟫_ℝ :=
          add_pos_of_pos_of_nonneg hm_pos real_inner_self_nonneg
        have hxx_le : ⟪x k, x k⟫_ℝ ≤ B ^ 2 := by
          rw [real_inner_self_eq_norm_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (hxB k hk) 2
        have hfrac_le : ⟪x k, x k⟫_ℝ / (m + ⟪x k, x k⟫_ℝ) ≤ B ^ 2 / (m + B ^ 2) := by
          rw [div_le_div_iff₀ hden_pos hmB_pos]
          nlinarith
        have hlam_sum : adaptiveLearningRate (α k) m (x k) * ⟪x k, x k⟫_ℝ + σ ≤ 2 - δ' := by
          rw [adaptiveLearningRate_def]
          have hαk_le : α k ≤ 2 - σ := by linarith [(hα k hk).2]
          have h1 : α k / (m + ⟪x k, x k⟫_ℝ) * ⟪x k, x k⟫_ℝ ≤
              (2 - σ) * (B ^ 2 / (m + B ^ 2)) := by
            calc α k / (m + ⟪x k, x k⟫_ℝ) * ⟪x k, x k⟫_ℝ
              _ = α k * (⟪x k, x k⟫_ℝ / (m + ⟪x k, x k⟫_ℝ)) := by ring
              _ ≤ (2 - σ) * (B ^ 2 / (m + B ^ 2)) :=
                  mul_le_mul hαk_le hfrac_le (div_nonneg real_inner_self_nonneg hden_pos.le)
                    (sub_pos.mpr hσ_lt2).le
          have hid : (2 - σ) * (B ^ 2 / (m + B ^ 2)) + σ = 2 - δ := by
            dsimp only [δ]
            field_simp [hmB_pos.ne']
            ring
          linarith
        have hcontr := norm_leaky_contraction_step (θhat k - θstar) (x k) hσ hδ'_pos hδ'_le_one
          hηk_nn hlam_sum
        have hpert : ‖(adaptiveLearningRate (α k) m (x k) * d_seq k) • x k - σ • θstar‖ ≤
            C_out := by
          calc ‖(adaptiveLearningRate (α k) m (x k) * d_seq k) • x k - σ • θstar‖
            _ ≤ ‖(adaptiveLearningRate (α k) m (x k) * d_seq k) • x k‖ + ‖σ • θstar‖ :=
                norm_sub_le _ _
            _ = |adaptiveLearningRate (α k) m (x k) * d_seq k| * ‖x k‖ + |σ| * ‖θstar‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            _ = (adaptiveLearningRate (α k) m (x k) * |d_seq k|) * ‖x k‖ + σ * ‖θstar‖ := by
                rw [abs_mul, abs_of_nonneg hηk_nn, abs_of_pos hσ]
            _ ≤ ((2 / m) * d) * B + σ * R :=
                add_le_add
                  (mul_le_mul (mul_le_mul hηk_le (hd k hk) (abs_nonneg _) (by positivity))
                    (hxB k hk) (norm_nonneg _) (by positivity))
                  (mul_le_mul_of_nonneg_left hθstar_norm hσ.le)
            _ = C_out := by dsimp only [C_out]; ring
        have hCout_le : C_out ≤ ρ * M_err := by
          have hdiv : C_out / ρ ≤ M_err :=
            le_trans (le_max_right C_in (C_out / ρ)) (le_max_right _ _)
          linarith [(div_le_iff₀ hρ_pos).mp hdiv]
        rw [hvec_out]
        calc ‖((1 - σ) • (θhat k - θstar) -
                adaptiveLearningRate (α k) m (x k) • (⟪θhat k - θstar, x k⟫_ℝ • x k)) +
              ((adaptiveLearningRate (α k) m (x k) * d_seq k) • x k - σ • θstar)‖
          _ ≤ ‖(1 - σ) • (θhat k - θstar) -
                adaptiveLearningRate (α k) m (x k) • (⟪θhat k - θstar, x k⟫_ℝ • x k)‖ +
              ‖(adaptiveLearningRate (α k) m (x k) * d_seq k) • x k - σ • θstar‖ :=
              norm_add_le _ _
          _ ≤ (1 - ρ) * ‖θhat k - θstar‖ + C_out := add_le_add hcontr hpert
          _ ≤ (1 - ρ) * M_err + ρ * M_err :=
              add_le_add (mul_le_mul_of_nonneg_left ih h1ρ_nn) hCout_le
          _ = M_err := by ring
  have hθ_le : ∀ t ≥ 1, ‖θhat t‖ ≤ M_err + ‖θstar‖ := by
    intro t ht
    calc ‖θhat t‖ = ‖(θhat t - θstar) + θstar‖ := by abel_nf
      _ ≤ ‖θhat t - θstar‖ + ‖θstar‖ := norm_add_le _ _
      _ ≤ M_err + ‖θstar‖ := by linarith [herr_bound t ht]
  have hy_le : ∀ t ≥ 1, |linearModelOutput (θhat t) (x t)| ≤ (M_err + ‖θstar‖) * B := by
    intro t ht
    rw [linearModelOutput_def]
    calc |⟪θhat t, x t⟫_ℝ| ≤ ‖θhat t‖ * ‖x t‖ := abs_real_inner_le_norm _ _
      _ ≤ (M_err + ‖θstar‖) * B :=
          mul_le_mul (hθ_le t ht) (hxB t ht) (norm_nonneg _)
            (add_nonneg hM_err_nn (norm_nonneg _))
  have he_le : ∀ t ≥ 1,
      |linearModelOutput (θhat t) (x t) -
        disturbedLinearModelOutput θstar (x t) (d_seq t)| ≤ M_err * B + d := by
    intro t ht
    rw [linearModelOutput_def, disturbedLinearModelOutput_def]
    have hdiff : ⟪θhat t, x t⟫_ℝ - (⟪θstar, x t⟫_ℝ + d_seq t) =
        ⟪θhat t - θstar, x t⟫_ℝ - d_seq t := by
      rw [inner_sub_left]; ring
    rw [hdiff]
    calc |⟪θhat t - θstar, x t⟫_ℝ - d_seq t|
      _ ≤ |⟪θhat t - θstar, x t⟫_ℝ| + |d_seq t| := abs_sub _ _
      _ ≤ ‖θhat t - θstar‖ * ‖x t‖ + d :=
          add_le_add (abs_real_inner_le_norm _ _) (hd t ht)
      _ ≤ M_err * B + d := by
          linarith [mul_le_mul (herr_bound t ht) (hxB t ht) (norm_nonneg _) hM_err_nn]
  have hη_le : ∀ t ≥ 1, |adaptiveLearningRate (α t) m (x t)| ≤ 2 / m := by
    intro t ht
    have hαt_pos : 0 < α t := (hα t ht).1
    have hαt_lt2 : α t < 2 := by linarith [(hα t ht).2]
    rw [abs_of_nonneg (adaptiveLearningRate_nonneg hαt_pos.le hm_pos (x t))]
    exact le_trans (adaptiveLearningRate_le_div_m hαt_pos.le hm_pos (x t))
      (div_le_div_of_nonneg_right hαt_lt2.le hm_pos.le)
  have hσ_le : ∀ t ≥ 1, |sigmaModGain Θ σ (θhat t)| ≤ σ := by
    intro t _
    rw [abs_of_nonneg (sigmaModGain_nonneg Θ hσ.le (θhat t))]
    by_cases hmem : θhat t ∈ Θ
    · rw [sigmaModGain_of_mem σ hmem]; exact hσ.le
    · rw [sigmaModGain_of_notMem σ hmem]
  have hg_le : ∀ t ≥ 1,
      ‖gradient (sqHalfLoss (x t) (disturbedLinearModelOutput θstar (x t) (d_seq t))) (θhat t)‖ ≤
        (M_err * B + d) * B := by
    intro t ht
    rw [gradient_sqHalfLoss, norm_smul, Real.norm_eq_abs, ← linearModelOutput_def]
    exact mul_le_mul (he_le t ht) (hxB t ht) (norm_nonneg _)
      (add_nonneg (mul_nonneg hM_err_nn hB) hd_nn)
  refine ⟨⟨_, add_nonneg hM_err_nn (norm_nonneg _), hθ_le⟩,
    ⟨M_err, hM_err_nn, herr_bound⟩,
    ⟨_, mul_nonneg (add_nonneg hM_err_nn (norm_nonneg _)) hB, hy_le⟩,
    ⟨_, add_nonneg (mul_nonneg hM_err_nn hB) hd_nn, he_le⟩,
    ⟨2 / m, by positivity, hη_le⟩,
    ⟨σ, hσ.le, hσ_le⟩,
    ⟨_, mul_nonneg (add_nonneg (mul_nonneg hM_err_nn hB) hd_nn) hB, hg_le⟩⟩

/-- When the $\sigma$-modification switching set `Θ` is a closed ball `Metric.closedBall 0 M₀`
containing `θstar`, the product `sigmaModGain Θ σ θ * ⟪θ, θ - θstar⟫_ℝ` is non-negative for
every `θ`. -/
theorem sigmaModGain_inner_nonneg_of_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {θstar : E} {M₀ σ : ℝ} (hσ : 0 ≤ σ) (hθstar : ‖θstar‖ ≤ M₀) (θ : E) :
    0 ≤ sigmaModGain (Metric.closedBall 0 M₀) σ θ * ⟪θ, θ - θstar⟫_ℝ := by
  by_cases hmem : θ ∈ Metric.closedBall 0 M₀
  · rw [sigmaModGain_of_mem σ hmem, zero_mul]
  · rw [sigmaModGain_of_notMem σ hmem]
    have hM₀_lt : M₀ < ‖θ‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact lt_of_not_ge hmem
    have hinner_nn : 0 ≤ ⟪θ, θ - θstar⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have hcs : ⟪θ, θstar⟫_ℝ ≤ ‖θ‖ * ‖θstar‖ := real_inner_le_norm θ θstar
      have hmul : ‖θ‖ * ‖θstar‖ ≤ ‖θ‖ * ‖θ‖ :=
        mul_le_mul_of_nonneg_left (le_trans hθstar hM₀_lt.le) (norm_nonneg θ)
      nlinarith
    exact mul_nonneg hσ hinner_nn

/-- Counterexample showing that without coupling `σ` to `α t` (specifically when `σ > 2`),
$\sigma$-modified gradient descent diverges geometrically even with zero features and zero
disturbance. -/
theorem not_theorem3_without_sigma_upper_bound :
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let θstar : EuclideanSpace ℝ (Fin 1) := 0
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let d_seq : ℕ → ℝ := fun _ ↦ 0
    let d : ℝ := 0
    let m : ℝ := 2
    let α : ℕ → ℝ := fun _ ↦ 1
    let σ : ℝ := 3
    let y : ℕ → ℝ := fun t ↦ disturbedLinearModelOutput θstar (x t) (d_seq t)
    let η : ℕ → ℝ := fun t ↦ adaptiveLearningRate (α t) m (x t)
    let ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ sqHalfLoss (x t) (y t)
    let θhat : ℕ → EuclideanSpace ℝ (Fin 1) :=
      Nat.rec 0 fun n prev ↦
        if n = 0 then EuclideanSpace.single 0 2
        else leakyGdStep (ℓ n) (η n) (sigmaModGain Θ σ prev) prev
    Convex ℝ Θ ∧ Bornology.IsBounded Θ ∧ θstar ∈ Θ ∧
    (∀ t : ℕ, t ≥ 1 → ‖x t‖ ≤ 0) ∧ 0 ≤ d ∧ (∀ t : ℕ, t ≥ 1 → |d_seq t| ≤ d) ∧
    max d 1 < m ∧ 0 < σ ∧ (∀ t : ℕ, t ≥ 1 → 0 < α t ∧ α t < 2) ∧
    θhat 1 = EuclideanSpace.single 0 2 ∧ IsLeakyGdTraj Θ ℓ η σ θhat ∧
    (∀ t : ℕ, t ≥ 1 → ‖θhat t‖ = 2 ^ t) ∧ (∀ M : ℝ, ∃ t ≥ 1, M < ‖θhat t‖) := by
  dsimp only
  set Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  set θstar : EuclideanSpace ℝ (Fin 1) := 0
  set x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set d_seq : ℕ → ℝ := fun _ ↦ 0
  set d : ℝ := 0
  set m : ℝ := 2
  set α : ℕ → ℝ := fun _ ↦ 1
  set σ : ℝ := 3
  set y : ℕ → ℝ := fun t ↦ disturbedLinearModelOutput θstar (x t) (d_seq t)
  set η : ℕ → ℝ := fun t ↦ adaptiveLearningRate (α t) m (x t)
  set ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ sqHalfLoss (x t) (y t)
  set θhat : ℕ → EuclideanSpace ℝ (Fin 1) :=
    Nat.rec 0 fun n prev ↦
      if n = 0 then EuclideanSpace.single 0 2
      else leakyGdStep (ℓ n) (η n) (sigmaModGain Θ σ prev) prev
  change Convex ℝ Θ ∧ Bornology.IsBounded Θ ∧ θstar ∈ Θ ∧
    (∀ t : ℕ, t ≥ 1 → ‖x t‖ ≤ 0) ∧ 0 ≤ d ∧ (∀ t : ℕ, t ≥ 1 → |d_seq t| ≤ d) ∧
    max d 1 < m ∧ 0 < σ ∧ (∀ t : ℕ, t ≥ 1 → 0 < α t ∧ α t < 2) ∧
    θhat 1 = EuclideanSpace.single 0 2 ∧ IsLeakyGdTraj Θ ℓ η σ θhat ∧
    (∀ t : ℕ, t ≥ 1 → ‖θhat t‖ = 2 ^ t) ∧ (∀ M : ℝ, ∃ t ≥ 1, M < ‖θhat t‖)
  have htraj : IsLeakyGdTraj Θ ℓ η σ θhat := by
    rw [isLeakyGdTraj_iff]
    intro t ht
    cases t with
    | zero => omega
    | succ k => rfl
  have hnorm_pow : ∀ t : ℕ, t ≥ 1 → ‖θhat t‖ = (2 : ℝ) ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      simp only [θhat, Nat.rec_one, ↓reduceIte, fin_one_norm_single]
      norm_num
    | succ k hk ih =>
      have hk_pow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
      have hnotMem : θhat k ∉ Θ := by
        dsimp only [Θ]
        rw [Metric.mem_closedBall, dist_zero_right, ih]
        linarith
      rw [isLeakyGdTraj_iff.mp htraj k hk, leakyGdStep_def]
      dsimp only [ℓ, η, y, x, θstar, d_seq, α, m, σ]
      rw [gradient_sqHalfLoss, disturbedLinearModelOutput_def, sigmaModGain_of_notMem 3 hnotMem]
      simp only [inner_zero_right, zero_add, sub_zero, smul_zero]
      have hvec : θhat k - (3 : ℝ) • θhat k = (-2 : ℝ) • θhat k := by
        rw [show θhat k - (3 : ℝ) • θhat k = (1 - 3 : ℝ) • θhat k by rw [sub_smul, one_smul]]
        norm_num
      rw [hvec, norm_smul, Real.norm_eq_abs, ih]
      norm_num [pow_succ']
  have hunb : ∀ M : ℝ, ∃ t ≥ 1, M < ‖θhat t‖ := by
    intro M
    refine ⟨Nat.floor (max M 0) + 1, Nat.le_add_left 1 _, ?_⟩
    rw [hnorm_pow _ (Nat.le_add_left 1 _)]
    have hM : M ≤ ((Nat.floor (max M 0) + 1 : ℕ) : ℝ) := by
      push_cast
      exact le_trans (le_max_left M 0) (Nat.lt_floor_add_one (max M 0)).le
    have hpow : ((Nat.floor (max M 0) + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.floor (max M 0) + 1) := by
      exact_mod_cast Nat.lt_two_pow_self
    exact lt_of_le_of_lt hM hpow
  refine ⟨convex_closedBall 0 1, Metric.isBounded_closedBall,
    Metric.mem_closedBall_self zero_le_one,
    fun _ _ ↦ by simp [x], le_rfl, fun _ _ ↦ by simp [d_seq, d], by norm_num, by norm_num,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, rfl, htraj, hnorm_pow, hunb⟩

/-- Counterexample showing that even for small `σ = 4 / 5 ≤ 1` and `α = 19 / 10 < 2`,
$\sigma$-modified gradient descent diverges geometrically when `α + σ > 2`. -/
theorem not_theorem3_with_small_sigma_near_two_alpha :
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let θstar : EuclideanSpace ℝ (Fin 1) := 0
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 2
    let d_seq : ℕ → ℝ := fun _ ↦ 0
    let d : ℝ := 0
    let m : ℝ := 2
    let α : ℕ → ℝ := fun _ ↦ 19 / 10
    let σ : ℝ := 4 / 5
    let y : ℕ → ℝ := fun t ↦ disturbedLinearModelOutput θstar (x t) (d_seq t)
    let η : ℕ → ℝ := fun t ↦ adaptiveLearningRate (α t) m (x t)
    let ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ sqHalfLoss (x t) (y t)
    let θhat : ℕ → EuclideanSpace ℝ (Fin 1) :=
      Nat.rec 0 fun n prev ↦
        if n = 0 then EuclideanSpace.single 0 2
        else leakyGdStep (ℓ n) (η n) (sigmaModGain Θ σ prev) prev
    Convex ℝ Θ ∧ Bornology.IsBounded Θ ∧ θstar ∈ Θ ∧
    (∀ t : ℕ, t ≥ 1 → ‖x t‖ ≤ 2) ∧ 0 ≤ d ∧ (∀ t : ℕ, t ≥ 1 → |d_seq t| ≤ d) ∧
    max d 1 < m ∧ 0 < σ ∧ (∀ t : ℕ, t ≥ 1 → 0 < α t ∧ α t < 2) ∧
    θhat 1 = EuclideanSpace.single 0 2 ∧ IsLeakyGdTraj Θ ℓ η σ θhat ∧
    (∀ t : ℕ, t ≥ 1 → ‖θhat t‖ = 2 * (16 / 15 : ℝ) ^ (t - 1)) ∧
    (∀ M : ℝ, ∃ t ≥ 1, M < ‖θhat t‖) := by
  dsimp only
  set Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  set θstar : EuclideanSpace ℝ (Fin 1) := 0
  set x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 2
  set d_seq : ℕ → ℝ := fun _ ↦ 0
  set d : ℝ := 0
  set m : ℝ := 2
  set α : ℕ → ℝ := fun _ ↦ 19 / 10
  set σ : ℝ := 4 / 5
  set y : ℕ → ℝ := fun t ↦ disturbedLinearModelOutput θstar (x t) (d_seq t)
  set η : ℕ → ℝ := fun t ↦ adaptiveLearningRate (α t) m (x t)
  set ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ sqHalfLoss (x t) (y t)
  set θhat : ℕ → EuclideanSpace ℝ (Fin 1) :=
    Nat.rec 0 fun n prev ↦
      if n = 0 then EuclideanSpace.single 0 2
      else leakyGdStep (ℓ n) (η n) (sigmaModGain Θ σ prev) prev
  change Convex ℝ Θ ∧ Bornology.IsBounded Θ ∧ θstar ∈ Θ ∧
    (∀ t : ℕ, t ≥ 1 → ‖x t‖ ≤ 2) ∧ 0 ≤ d ∧ (∀ t : ℕ, t ≥ 1 → |d_seq t| ≤ d) ∧
    max d 1 < m ∧ 0 < σ ∧ (∀ t : ℕ, t ≥ 1 → 0 < α t ∧ α t < 2) ∧
    θhat 1 = EuclideanSpace.single 0 2 ∧ IsLeakyGdTraj Θ ℓ η σ θhat ∧
    (∀ t : ℕ, t ≥ 1 → ‖θhat t‖ = 2 * (16 / 15 : ℝ) ^ (t - 1)) ∧
    (∀ M : ℝ, ∃ t ≥ 1, M < ‖θhat t‖)
  have htraj : IsLeakyGdTraj Θ ℓ η σ θhat := by
    rw [isLeakyGdTraj_iff]
    intro t ht
    cases t with
    | zero => omega
    | succ k => rfl
  have hnorm_pow : ∀ t : ℕ, t ≥ 1 → ‖θhat t‖ = 2 * (16 / 15 : ℝ) ^ (t - 1) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      simp only [θhat, Nat.rec_one, ↓reduceIte, fin_one_norm_single, Nat.sub_self, pow_zero,
        mul_one]
      norm_num
    | succ k hk ih =>
      have hpow_ge : (1 : ℝ) ≤ (16 / 15 : ℝ) ^ (k - 1) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16 / 15)
      have hnotMem : θhat k ∉ Θ := by
        dsimp only [Θ]
        rw [Metric.mem_closedBall, dist_zero_right, ih]
        linarith
      have hvec_step : leakyGdStep (ℓ k) (η k) σ (θhat k) = (-16 / 15 : ℝ) • θhat k := by
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i
        change (leakyGdStep (ℓ k) (η k) σ (θhat k)).ofLp 0 = ((-16 / 15 : ℝ) • θhat k).ofLp 0
        rw [leakyGdStep_def]
        dsimp only [ℓ, η, y, x, θstar, d_seq, α, m, σ]
        rw [gradient_sqHalfLoss, disturbedLinearModelOutput_def, adaptiveLearningRate_def]
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          inner_zero_left, zero_add, fin_one_inner_single, fin_one_ofLp_single]
        ring
      rw [isLeakyGdTraj_iff.mp htraj k hk, sigmaModGain_of_notMem σ hnotMem, hvec_step, norm_smul,
        Real.norm_eq_abs, ih]
      have hsub_idx : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub_idx, pow_succ']
      norm_num
      ring
  have hunb : ∀ M : ℝ, ∃ t ≥ 1, M < ‖θhat t‖ := by
    intro M
    have htend : Filter.Tendsto (fun k : ℕ ↦ 2 * (16 / 15 : ℝ) ^ k) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 16 / 15))
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend (M + 1))
    refine ⟨k + 1, Nat.le_add_left 1 k, ?_⟩
    rw [hnorm_pow (k + 1) (Nat.le_add_left 1 k)]
    simp only [Nat.add_sub_cancel]
    linarith [hk k le_rfl]
  refine ⟨convex_closedBall 0 1, Metric.isBounded_closedBall,
    Metric.mem_closedBall_self zero_le_one,
    fun _ _ ↦ by simp [x], le_rfl, fun _ _ ↦ by simp [d_seq, d],
    by norm_num, by norm_num, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, rfl, htraj, hnorm_pow, hunb⟩

/-- Counterexample showing that for a general compact convex constraint set `Θ` containing
`θstar`, `sigmaModGain Θ σ θ * ⟪θ, θ - θstar⟫_ℝ` can be strictly negative outside `Θ`. -/
theorem exists_sigmaModGain_inner_neg_of_convex :
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) :=
      Set.Icc (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 3)
    let θstar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 3
    let θ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
    let σ : ℝ := 1
    Convex ℝ Θ ∧ IsCompact Θ ∧ θstar ∈ Θ ∧ θ ∉ Θ ∧ 0 < σ ∧
      sigmaModGain Θ σ θ ≠ 0 ∧ sigmaModGain Θ σ θ * ⟪θ, θ - θstar⟫_ℝ = -5 / 4 ∧
      sigmaModGain Θ σ θ * ⟪θ, θ - θstar⟫_ℝ < 0 := by
  dsimp only
  set a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 3
  set θ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
  have hab : a ≤ b := by
    intro i
    fin_cases i
    simp [a, b]
  have hconv : Convex ℝ (Set.Icc a b) := by
    rintro u ⟨hau, hub⟩ v ⟨hav, hvb⟩ c d hc hd hcd
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · change a.ofLp i ≤ c * u.ofLp i + d * v.ofLp i
      calc a.ofLp i = (c + d) * a.ofLp i := by rw [hcd, one_mul]
        _ = c * a.ofLp i + d * a.ofLp i := add_mul _ _ _
        _ ≤ c * u.ofLp i + d * v.ofLp i :=
            add_le_add (mul_le_mul_of_nonneg_left (hau i) hc)
              (mul_le_mul_of_nonneg_left (hav i) hd)
    · change c * u.ofLp i + d * v.ofLp i ≤ b.ofLp i
      calc c * u.ofLp i + d * v.ofLp i
        _ ≤ c * b.ofLp i + d * b.ofLp i :=
            add_le_add (mul_le_mul_of_nonneg_left (hub i) hc)
              (mul_le_mul_of_nonneg_left (hvb i) hd)
        _ = (c + d) * b.ofLp i := (add_mul _ _ _).symm
        _ = b.ofLp i := by rw [hcd, one_mul]
  have hcomp : IsCompact (Set.Icc a b) := by
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hpre : Set.Icc a b =
        (fun u : EuclideanSpace ℝ (Fin 1) ↦ ⟪e0, u⟫_ℝ) ⁻¹'
          Set.Icc (a.ofLp 0) (b.ofLp 0) := by
      ext u
      have hinner_u : ⟪e0, u⟫_ℝ = u.ofLp 0 := by
        rw [real_inner_comm, fin_one_inner_single, mul_one]
      rw [Set.mem_Icc, Set.mem_preimage, Set.mem_Icc, hinner_u]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h2 0⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
      · fin_cases i; exact h1
      · fin_cases i; exact h2
    have hclosed : IsClosed (Set.Icc a b) := by
      rw [hpre]
      exact isClosed_Icc.preimage (innerSL ℝ e0).continuous
    have hbdd : Bornology.IsBounded (Set.Icc a b) := by
      refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 3)).subset
        fun u hu ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hu_eq : u = EuclideanSpace.single 0 (u.ofLp 0) := by
        ext i; fin_cases i; simp
      have h1 : 1 ≤ u.ofLp 0 := by simpa [a, fin_one_ofLp_single] using hu.1 0
      have h2 : u.ofLp 0 ≤ 3 := by simpa [b, fin_one_ofLp_single] using hu.2 0
      rw [hu_eq, fin_one_norm_single, abs_of_nonneg (by linarith)]
      exact h2
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hθ_notMem : θ ∉ Set.Icc a b := by
    intro hmem
    have hle : a.ofLp 0 ≤ θ.ofLp 0 := hmem.1 0
    simp only [a, θ, fin_one_ofLp_single] at hle
    norm_num at hle
  have hgain : sigmaModGain (Set.Icc a b) 1 θ = 1 := sigmaModGain_of_notMem 1 hθ_notMem
  have hinner : ⟪θ, θ - b⟫_ℝ = -5 / 4 := by
    rw [inner_sub_right]
    simp only [θ, b, fin_one_inner_single, fin_one_ofLp_single]
    norm_num
  have hprod : sigmaModGain (Set.Icc a b) 1 θ * ⟪θ, θ - b⟫_ℝ = -5 / 4 := by
    rw [hgain, hinner, one_mul]
  refine ⟨hconv, hcomp, Set.right_mem_Icc.mpr hab, hθ_notMem, zero_lt_one,
    by rw [hgain]; exact one_ne_zero, hprod, by linarith⟩

end LeakyRegression

/-! ### Section 4: LQR / DARE Optimal Feedback Bridge and 2D Intended-Domain Witnesses -/

section OnlineAdaptiveControlAndWitnesses

private lemma ofLp_eq_controlTrajectory {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x_seq : ℕ → EuclideanSpace ℝ (Fin n)} {u_seq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hx0 : x_seq 0 = x₀)
    (hstep : ∀ k : ℕ, x_seq (k + 1) = lqrLinearStep A B (x_seq k) (u_seq k) 0) (k : ℕ) :
    (x_seq k).ofLp = Matrix.controlTrajectory A B x₀.ofLp (fun j ↦ (u_seq j).ofLp) k := by
  induction k with
  | zero => rw [hx0, Matrix.controlTrajectory_zero]
  | succ k ih =>
    rw [hstep k, lqrLinearStep_def, WithLp.ofLp_toLp, WithLp.ofLp_zero, add_zero, ih,
      Matrix.controlTrajectory_succ]

private lemma tendsto_ofLp_zero_iff {n : ℕ} {x_seq : ℕ → EuclideanSpace ℝ (Fin n)} :
    Filter.Tendsto x_seq Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun k ↦ (x_seq k).ofLp) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, tendsto_pi_nhds]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have h0 : Filter.Tendsto (fun k ↦ ‖x_seq k‖) Filter.atTop (nhds 0) := h
    refine squeeze_zero_norm (fun k ↦ ?_) h0
    rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]
    have hsq : |(x_seq k).ofLp i| ^ 2 ≤ ∑ j : Fin n, ‖(x_seq k).ofLp j‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun j : Fin n ↦ ‖(x_seq k).ofLp j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have habs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg _)] at habs
  · have hsum_gen : ∀ s : Finset (Fin n),
        Filter.Tendsto (fun k ↦ ∑ i ∈ s, ‖(x_seq k).ofLp i‖ ^ 2) Filter.atTop (nhds 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [show (0 : ℝ) = ‖(0 : Fin n → ℝ) a‖ ^ 2 + 0 by simp]
        simpa only [Finset.sum_insert ha] using ((h a).norm.pow 2).add ih
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hsum_gen Finset.univ)
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    exact (EuclideanSpace.norm_eq (x_seq k)).symm

/-- Infinite-horizon LQR optimality characterization on `EuclideanSpace` along noise-free
`lqrLinearStep` trajectories: for a stabilizing DARE solution `P` of `(A, B, Q, R)` with `Q ⪰ 0`
and `R ≻ 0`, among state-convergent trajectories with summable `lqrStageCost`, the total cost
attains the Riccati lower bound `x₀.ofLp ⬝ᵥ (P *ᵥ x₀.ofLp)` if and only if the control follows
the stationary DARE feedback `u_seq k = WithLp.toLp 2 (-(Matrix.lqrGain A B R P *ᵥ (x_seq k).ofLp))`
for all `k : ℕ`. -/
theorem lqr_dare_optimal_feedback_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Matrix.IsStabilizingDARE A B Q R P)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x_seq : ℕ → EuclideanSpace ℝ (Fin n)}
    {u_seq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hx0 : x_seq 0 = x₀)
    (hstep : ∀ k : ℕ, x_seq (k + 1) = lqrLinearStep A B (x_seq k) (u_seq k) 0)
    (hx_lim : Filter.Tendsto x_seq Filter.atTop (nhds 0))
    (hsum : Summable (fun k : ℕ ↦ lqrStageCost Q R (x_seq k) (u_seq k))) :
    x₀.ofLp ⬝ᵥ (P *ᵥ x₀.ofLp) ≤ ∑' k : ℕ, lqrStageCost Q R (x_seq k) (u_seq k) ∧
      ((∑' k : ℕ, lqrStageCost Q R (x_seq k) (u_seq k)) = x₀.ofLp ⬝ᵥ (P *ᵥ x₀.ofLp) ↔
        ∀ k : ℕ, u_seq k = WithLp.toLp 2 (-(Matrix.lqrGain A B R P *ᵥ (x_seq k).ofLp))) := by
  let u_raw : ℕ → Fin m → ℝ := fun k ↦ (u_seq k).ofLp
  have htraj : ∀ k : ℕ, (x_seq k).ofLp = Matrix.controlTrajectory A B x₀.ofLp u_raw k :=
    ofLp_eq_controlTrajectory hx0 hstep
  have hcost_eq : (fun k : ℕ ↦ lqrStageCost Q R (x_seq k) (u_seq k)) =
      fun k : ℕ ↦
        Matrix.controlTrajectory A B x₀.ofLp u_raw k ⬝ᵥ
          (Q *ᵥ Matrix.controlTrajectory A B x₀.ofLp u_raw k) +
          u_raw k ⬝ᵥ (R *ᵥ u_raw k) := by
    ext k
    rw [lqrStageCost_def, htraj k]
  have hx_raw_lim : Filter.Tendsto (Matrix.controlTrajectory A B x₀.ofLp u_raw)
      Filter.atTop (nhds 0) := by
    have hlim' := tendsto_ofLp_zero_iff.mp hx_lim
    refine hlim'.congr fun k ↦ htraj k
  have hsum_raw : Summable (fun k : ℕ ↦
      Matrix.controlTrajectory A B x₀.ofLp u_raw k ⬝ᵥ
        (Q *ᵥ Matrix.controlTrajectory A B x₀.ofLp u_raw k) +
        u_raw k ⬝ᵥ (R *ᵥ u_raw k)) := by
    rwa [← hcost_eq]
  have hlow := Matrix.le_tsum_stageCost_of_isStabilizingDARE hR hP hx_raw_lim hsum_raw
  have hiff := Matrix.tsum_stageCost_eq_iff_of_isStabilizingDARE hQ hR hP hx_raw_lim hsum_raw
  rw [← hcost_eq] at hlow hiff
  refine ⟨hlow, hiff.trans ⟨fun hfb k ↦ ?_, fun hfb k ↦ ?_⟩⟩
  · have hu_eq : u_raw = fun j ↦
        -(Matrix.lqrGain A B R P *ᵥ (((A - B * Matrix.lqrGain A B R P) ^ j) *ᵥ x₀.ofLp)) :=
      funext hfb
    have hxk : (x_seq k).ofLp = ((A - B * Matrix.lqrGain A B R P) ^ k) *ᵥ x₀.ofLp := by
      rw [htraj k, hu_eq, Matrix.controlTrajectory_closedLoop_feedback]
    have hk := hfb k
    rw [← hxk] at hk
    exact (WithLp.ofLp_injective 2) (by simpa [u_raw] using hk)
  · have hclosed : ∀ j : ℕ,
        (x_seq j).ofLp = ((A - B * Matrix.lqrGain A B R P) ^ j) *ᵥ x₀.ofLp := by
      intro j
      induction j with
      | zero => rw [hx0, pow_zero, Matrix.one_mulVec]
      | succ j ih =>
        rw [hstep j, lqrLinearStep_def, WithLp.ofLp_toLp, WithLp.ofLp_zero, add_zero, hfb j,
          WithLp.ofLp_toLp, Matrix.mulVec_neg, ← sub_eq_add_neg, Matrix.mulVec_mulVec,
          ← Matrix.sub_mulVec, ih, Matrix.mulVec_mulVec, ← pow_succ']
    have hk := congrArg WithLp.ofLp (hfb k)
    simpa [u_raw, hclosed k] using hk

/-- Realization of the optimal stabilizing DARE closed-loop trajectory and control sequence on
`EuclideanSpace`, attaining the exact Riccati value `x₀.ofLp ⬝ᵥ (P *ᵥ x₀.ofLp)`. -/
theorem lqr_dare_closedLoop_cost_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Matrix.IsStabilizingDARE A B Q R P)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let K := Matrix.lqrGain A B R P
    let Astar := A - B * K
    let x_star : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 ((Astar ^ k) *ᵥ x₀.ofLp)
    let u_star : ℕ → EuclideanSpace ℝ (Fin m) :=
      fun k ↦ WithLp.toLp 2 (-(K *ᵥ ((Astar ^ k) *ᵥ x₀.ofLp)))
    x_star 0 = x₀ ∧
    (∀ k : ℕ, x_star (k + 1) = lqrLinearStep A B (x_star k) (u_star k) 0) ∧
    (∀ k : ℕ, u_star k = WithLp.toLp 2 (-(K *ᵥ (x_star k).ofLp))) ∧
    Filter.Tendsto x_star Filter.atTop (nhds 0) ∧
    Summable (fun k : ℕ ↦ lqrStageCost Q R (x_star k) (u_star k)) ∧
    (∑' k : ℕ, lqrStageCost Q R (x_star k) (u_star k)) = x₀.ofLp ⬝ᵥ (P *ᵥ x₀.ofLp) := by
  dsimp only
  let K := Matrix.lqrGain A B R P
  let Astar := A - B * K
  let x_star : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 ((Astar ^ k) *ᵥ x₀.ofLp)
  let u_star : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ WithLp.toLp 2 (-(K *ᵥ ((Astar ^ k) *ᵥ x₀.ofLp)))
  have hx0 : x_star 0 = x₀ := by
    apply WithLp.ofLp_injective 2
    simp [x_star]
  have hstep : ∀ k : ℕ, x_star (k + 1) = lqrLinearStep A B (x_star k) (u_star k) 0 := by
    intro k
    apply WithLp.ofLp_injective 2
    rw [lqrLinearStep_def]
    simp only [x_star, u_star, WithLp.ofLp_zero, add_zero, Astar]
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, sub_eq_add_neg,
      ← Matrix.mulVec_neg, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg]
  have hfb : ∀ k : ℕ, u_star k = WithLp.toLp 2 (-(K *ᵥ (x_star k).ofLp)) := by
    intro k
    simp [x_star, u_star]
  have hstab : Astar.IsSchurStable := (Matrix.isStabilizingDARE_iff.mp hP).2.2
  have hx_lim : Filter.Tendsto x_star Filter.atTop (nhds 0) := by
    rw [tendsto_ofLp_zero_iff]
    have hmat : Filter.Tendsto (fun k : ℕ ↦ (Astar ^ k) *ᵥ x₀.ofLp) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Matrix.zero_mulVec] using
        ((by fun_prop : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ x₀.ofLp).tendsto
          0).comp (Matrix.isSchurStable_iff.mp hstab)
    simpa [x_star] using hmat
  have hcost_eq : (fun k : ℕ ↦ lqrStageCost Q R (x_star k) (u_star k)) =
      fun k : ℕ ↦
        ((Astar ^ k) *ᵥ x₀.ofLp) ⬝ᵥ (Q *ᵥ ((Astar ^ k) *ᵥ x₀.ofLp)) +
          (-(K *ᵥ ((Astar ^ k) *ᵥ x₀.ofLp))) ⬝ᵥ (R *ᵥ (-(K *ᵥ ((Astar ^ k) *ᵥ x₀.ofLp)))) := by
    ext k
    rw [lqrStageCost_def]
  have hsum : Summable (fun k : ℕ ↦ lqrStageCost Q R (x_star k) (u_star k)) := by
    rw [hcost_eq]
    exact Matrix.summable_stageCost_of_isStabilizingDARE hQ hR hP x₀.ofLp
  have htsum : (∑' k : ℕ, lqrStageCost Q R (x_star k) (u_star k)) = x₀.ofLp ⬝ᵥ (P *ᵥ x₀.ofLp) := by
    rw [hcost_eq]
    exact Matrix.tsum_stageCost_of_isStabilizingDARE hQ hR hP x₀.ofLp
  exact ⟨hx0, hstep, hfb, hx_lim, hsum, htsum⟩

private lemma fin_two_witness_theta_ne :
    (WithLp.toLp 2 ![1, -2] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h0
  have h := congrFun (congrArg WithLp.ofLp h0) 0
  simp at h

private lemma fin_two_witness_x_props :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ if Even t then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
    (∀ t : ℕ, x t ≠ 0) ∧ (∃ B ≥ 0, ∀ t ≥ 1, ‖x t‖ ≤ B) := by
  dsimp only
  refine ⟨fun t h0 ↦ ?_, ⟨1, zero_le_one, fun t _ ↦ ?_⟩⟩
  · by_cases hev : Even t
    · have h := congrFun (congrArg WithLp.ofLp h0) 0
      simp [hev] at h
    · have h := congrFun (congrArg WithLp.ofLp h0) 1
      simp [hev] at h
  · by_cases hev : Even t
    · simp only [hev, ↓reduceIte]
      exact fin_two_norm_le_of_sq zero_le_one (by rw [fin_two_norm_vec]; norm_num)
    · simp only [hev, ↓reduceIte]
      exact fin_two_norm_le_of_sq zero_le_one (by rw [fin_two_norm_vec]; norm_num)

/-- Non-degenerate 2D intended-domain witness inhabiting all hypotheses and conclusions of
`normalizedReg_bounded_and_tendsto_zero` with non-zero parameter `θstar = ![1, -2]` and
time-varying basis regressors `x t ∈ {![1, 0], ![0, 1]}`. -/
theorem normalizedReg_fin_two_witness :
    let θstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ if Even t then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
    let y : ℕ → ℝ := fun t ↦ linearModelOutput θstar (x t)
    let m : ℝ := 1
    let α : ℕ → ℝ := fun _ ↦ 1
    let η : ℕ → ℝ := fun t ↦ adaptiveLearningRate (α t) m (x t)
    let ℓ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦ sqHalfLoss (x t) (y t)
    let θhat : ℕ → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec 0 fun n prev ↦ if n = 0 then 0 else gdStep (ℓ n) (η n) prev
    θstar ≠ 0 ∧ (∀ t : ℕ, x t ≠ 0) ∧
    (∃ B ≥ 0, ∀ t ≥ 1, ‖x t‖ ≤ B) ∧ 0 < m ∧
    (∃ α_min > 0, ∀ t ≥ 1, α_min ≤ α t ∧ α t < 2) ∧
    IsGdTraj ℓ η θhat ∧
    Summable (fun t : ℕ ↦ (linearModelOutput (θhat (t + 1)) (x (t + 1)) - y (t + 1)) ^ 2) ∧
    Filter.Tendsto (fun t : ℕ ↦ linearModelOutput (θhat t) (x t) - y t)
      Filter.atTop (nhds 0) := by
  dsimp only
  set θstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
  set x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ if Even t then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
  have hx_props := fin_two_witness_x_props
  dsimp only at hx_props
  have hα_bdd : ∃ α_min > 0, ∀ t ≥ 1, α_min ≤ (1 : ℝ) ∧ (1 : ℝ) < 2 :=
    ⟨1 / 2, by norm_num, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have htraj : IsGdTraj (fun t ↦ sqHalfLoss (x t) (linearModelOutput θstar (x t)))
      (fun t ↦ adaptiveLearningRate 1 1 (x t))
      (Nat.rec 0 fun n prev ↦
        if n = 0 then 0
        else gdStep (sqHalfLoss (x n) (linearModelOutput θstar (x n)))
          (adaptiveLearningRate 1 1 (x n)) prev) := by
    rw [isGdTraj_iff]
    intro t ht
    cases t with
    | zero => omega
    | succ k => rfl
  have hmain := normalizedReg_bounded_and_tendsto_zero θstar x (fun _ ↦ 1) _
    hx_props.2 zero_lt_one hα_bdd htraj
  dsimp only at hmain
  exact ⟨fin_two_witness_theta_ne, hx_props.1, hx_props.2, zero_lt_one, hα_bdd, htraj,
    hmain.2.2.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.2.2⟩

/-- Non-degenerate 2D intended-domain witness inhabiting all hypotheses and conclusions of
`leakyReg_uniformly_bounded` with non-zero parameter `θstar = ![1, -2]`, time-varying basis
regressors `x t ∈ {![1, 0], ![0, 1]}`, and non-zero disturbance `d_seq t ∈ {1/2, -1/2}`. -/
theorem leakyReg_fin_two_witness :
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 3
    let θstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ if Even t then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
    let d_seq : ℕ → ℝ := fun t ↦ if Even t then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let d : ℝ := 1 / 2
    let m : ℝ := 2
    let σ : ℝ := 1 / 2
    let α : ℕ → ℝ := fun _ ↦ 1
    let y : ℕ → ℝ := fun t ↦ disturbedLinearModelOutput θstar (x t) (d_seq t)
    let η : ℕ → ℝ := fun t ↦ adaptiveLearningRate (α t) m (x t)
    let ℓ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦ sqHalfLoss (x t) (y t)
    let θhat : ℕ → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec 0 fun n prev ↦
        if n = 0 then WithLp.toLp 2 ![4, 0]
        else leakyGdStep (ℓ n) (η n) (sigmaModGain Θ σ prev) prev
    θstar ≠ 0 ∧ (∀ t : ℕ, x t ≠ 0) ∧ (∀ t : ℕ, d_seq t ≠ 0) ∧
    (∃ R ≥ 0, ∀ θ ∈ Θ, ‖θ‖ ≤ R) ∧ θstar ∈ Θ ∧
    (∃ B ≥ 0, ∀ t ≥ 1, ‖x t‖ ≤ B) ∧ 0 ≤ d ∧ (∀ t ≥ 1, |d_seq t| ≤ d) ∧
    max d 1 < m ∧ 0 < σ ∧ (∀ t ≥ 1, 0 < α t ∧ α t + σ ≤ 2) ∧
    IsLeakyGdTraj Θ ℓ η σ θhat ∧
    (∃ M_θ ≥ 0, ∀ t ≥ 1, ‖θhat t‖ ≤ M_θ) ∧
    (∃ M_e ≥ 0, ∀ t ≥ 1, |linearModelOutput (θhat t) (x t) - y t| ≤ M_e) := by
  dsimp only
  set Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 3
  set θstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
  set x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ if Even t then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
  set d_seq : ℕ → ℝ := fun t ↦ if Even t then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  have hx_props := fin_two_witness_x_props
  dsimp only at hx_props
  have hd_ne : ∀ t : ℕ, d_seq t ≠ 0 := by
    intro t
    by_cases hev : Even t <;> simp [d_seq, hev]
  have hΘ_bdd : ∃ R ≥ 0, ∀ θ ∈ Θ, ‖θ‖ ≤ R := by
    refine ⟨3, by norm_num, fun θ hθ ↦ ?_⟩
    simpa [Θ, dist_zero_right] using hθ
  have hθstar_mem : θstar ∈ Θ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact fin_two_norm_le_of_sq (by norm_num) (by rw [fin_two_norm_vec]; norm_num)
  have hd_bdd : ∀ t ≥ 1, |d_seq t| ≤ (1 / 2 : ℝ) := by
    intro t _
    by_cases hev : Even t <;> simp [d_seq, hev]
  have hα_bdd : ∀ t ≥ 1, (0 : ℝ) < 1 ∧ (1 : ℝ) + 1 / 2 ≤ 2 :=
    fun _ _ ↦ ⟨zero_lt_one, by norm_num⟩
  have htraj : IsLeakyGdTraj Θ
      (fun t ↦ sqHalfLoss (x t) (disturbedLinearModelOutput θstar (x t) (d_seq t)))
      (fun t ↦ adaptiveLearningRate 1 2 (x t)) (1 / 2)
      (Nat.rec 0 fun n prev ↦
        if n = 0 then WithLp.toLp 2 ![4, 0]
        else leakyGdStep
          (sqHalfLoss (x n) (disturbedLinearModelOutput θstar (x n) (d_seq n)))
          (adaptiveLearningRate 1 2 (x n)) (sigmaModGain Θ (1 / 2) prev) prev) := by
    rw [isLeakyGdTraj_iff]
    intro t ht
    cases t with
    | zero => omega
    | succ k => rfl
  have hmain := leakyReg_uniformly_bounded hΘ_bdd hθstar_mem hx_props.2 (by norm_num) hd_bdd
    (by norm_num) (by norm_num) hα_bdd htraj
  dsimp only at hmain
  exact ⟨fin_two_witness_theta_ne, hx_props.1, hd_ne, hΘ_bdd, hθstar_mem, hx_props.2,
    by norm_num, hd_bdd, by norm_num, by norm_num, hα_bdd, htraj, hmain.1, hmain.2.2.2.1⟩

end OnlineAdaptiveControlAndWitnesses

end Papers.arxiv_2501_04572
