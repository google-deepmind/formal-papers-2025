module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Sunmook Choi, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Sub-optimality of the Separation Principle for Quadratic Control
   from Bilinear Observations", arXiv:2504.11555v2, https://arxiv.org/abs/2504.11555. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11555.GeneralHorizonDP

/-!
# General-Horizon Closed-Loop Theorem 1 (`T ≥ 2`)

End-to-end general-horizon ($T \ge 2$) closed-loop stochastic optimal control proof of Theorem 1
(`newfile.tex:1337-1339`, Section 4.1 `newfile.tex:1403-1495`) on `CanonicalGaussianShockSpace`:

1. **Uniform positive lower bound on scalar Kalman covariance**: on the scalar benchmark system
   ($A = B = Q = Q_T = R = \Sigma_0 = \Sigma_w = C_1 = 1$, $C_0 = 0$, $\Sigma_z = 1/10$), the
   posterior error covariance satisfies $1 \le \Sigma_{t|t-1}(u) < \infty$ for every control
   sequence $u$ and every stage $t \in \mathbb{N}$.
2. **Smoothness and gradient descent step on `scalarTwoStepObj`**: for every $\alpha, \gamma,
   \kappa > 0$, a single scaled gradient step $u' = u - f'_{T-2}(u) / M(\kappa)$ decreases
   $f_{T-2}$ by at least $(f'_{T-2}(u))^2 / (2 M(\kappa))$ while satisfying a $\kappa$-uniform
   linear growth bound $|u'| \le 2|u| + (|\beta|/\alpha)|\hat{x}|$.
3. **Closed-loop Theorem 1 for all $T \ge 2$**:
   - `expectedFiniteHorizonCost_theorem1_suboptimal`: for every horizon $T \ge 2$ and every
     policy $\mu_{\mathrm{aff}}$ that is affine in $\hat{x}_{T-2|T-3}$ at stage $k = T - 2$,
     there exist an initial mean $\hat{x}_0 \in \mathbb{R}$ and a finite-cost measurable admissible
     policy $\mu_\star$ achieving strictly smaller closed-loop expected cost
     $\mathcal{J}_T(\mu_\star) < \mathcal{J}_T(\mu_{\mathrm{aff}})$.
   - `expectedFiniteHorizonCost_lqg_suboptimal_theorem1`: for every $T \ge 2$, the
     separation-principle LQG controller `lqgAdmissiblePolicy` is not optimal for Eq. `(2.2)`
     (`newfile.tex:1254-1259`).

## Main declarations

- `Papers.arxiv_2504_11555.expectedFiniteHorizonCost_theorem1_suboptimal`,
  `Papers.arxiv_2504_11555.expectedFiniteHorizonCost_lqg_suboptimal_theorem1`.

## Source correspondence

Formalized from `newfile.tex` (`arXiv:2504.11555v2`):
- Theorem 1 (`newfile.tex:1337-1339`), Eq. `(2.2)` (`newfile.tex:1254-1259`), and Section 4.1
  (`newfile.tex:1403-1495`): `expectedFiniteHorizonCost_theorem1_suboptimal`,
  `expectedFiniteHorizonCost_lqg_suboptimal_theorem1`.
-/

public section

open MeasureTheory ProbabilityTheory WithLp Filter
open scoped BigOperators Matrix ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2504_11555

section GeneralTheorem1Helpers

private lemma finOneMat_eq_entry_gh (M : Matrix (Fin 1) (Fin 1) ℝ) : M = finOneMat (M 0 0) := by
  ext i j
  have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi; subst hj
  simp [finOneMat_apply]

private lemma inv_finOneMat_gh {x : ℝ} (hx : x ≠ 0) : (finOneMat x)⁻¹ = finOneMat x⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi; subst hj
  simp [finOneMat_apply, Matrix.mul_apply, inv_mul_cancel₀ hx]

private lemma posDef_finOneMat_of_pos_gh {c : ℝ} (hc : 0 < c) : (finOneMat c).PosDef :=
  posDef_finOneMat hc

private lemma bilinearObsMatrix_finOne_gh (u : Fin 1 → ℝ) :
    bilinearObsMatrix (finOneMat 0) (fun _ : Fin 1 ↦ finOneMat 1) u = finOneMat (u 0) := by
  ext i j
  have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi; subst hj
  rw [bilinearObsMatrix_def]
  simp [finOneMat_apply]

private lemma bilinearKalmanCovStep_finOne_gh (c u : ℝ) :
    bilinearKalmanCovStep (finOneMat 1) (finOneMat 0) (fun _ : Fin 1 ↦ finOneMat 1)
        (finOneMat 1) (finOneMat (1 / 10 : ℝ)) (finOneMat c) (fun _ ↦ u) 0 0 =
      c + 1 - c * u * (u ^ 2 * c + 1 / 10)⁻¹ * (u * c) := by
  rw [bilinearKalmanCovStep_def, ProbabilityTheory.kalmanCovarianceStep_def,
    bilinearObsMatrix_finOne_gh]
  by_cases hden0 : u ^ 2 * c + 1 / 10 = 0
  · have hInn : finOneMat u * finOneMat c * (finOneMat u)ᵀ + finOneMat (1 / 10 : ℝ) = 0 := by
      ext i j
      have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi; subst hj
      simp [finOneMat_apply, Matrix.mul_apply]; linarith
    rw [hInn, Matrix.inv_zero, hden0, inv_zero]
    simp [finOneMat_apply, Matrix.mul_apply]
  · have hInn : finOneMat u * finOneMat c * (finOneMat u)ᵀ + finOneMat (1 / 10 : ℝ) =
        finOneMat (u ^ 2 * c + 1 / 10) := by
      ext i j
      have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi; subst hj
      simp [finOneMat_apply, Matrix.mul_apply]; ring
    rw [hInn, inv_finOneMat_gh hden0]
    simp [finOneMat_apply, Matrix.mul_apply]; ring

private lemma one_le_bilinearKalmanCov_finOne (u : ℕ → Fin 1 → ℝ) (t : ℕ) :
    1 ≤ bilinearKalmanCov (finOneMat 1) (finOneMat 0) (fun _ : Fin 1 ↦ finOneMat 1)
      (finOneMat 1) (finOneMat (1 / 10 : ℝ)) (finOneMat 1) u t 0 0 := by
  induction t with
  | zero =>
    rw [bilinearKalmanCov_zero, finOneMat_apply]
  | succ t ih =>
    rw [bilinearKalmanCov_succ]
    set S := bilinearKalmanCov (finOneMat 1) (finOneMat 0) (fun _ : Fin 1 ↦ finOneMat 1)
      (finOneMat 1) (finOneMat (1 / 10 : ℝ)) (finOneMat 1) u t
    set s := S 0 0
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one ih
    have hS_eq : S = finOneMat s := finOneMat_eq_entry_gh S
    have hu_eq : u t = fun _ ↦ u t 0 := by
      ext i; have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
    rw [hS_eq, hu_eq, bilinearKalmanCovStep_finOne_gh]
    have hden_pos : 0 < (u t 0) ^ 2 * s + 1 / 10 := by positivity
    have halg : s + 1 - s * u t 0 * ((u t 0) ^ 2 * s + 1 / 10)⁻¹ * (u t 0 * s) =
        1 + (s * (1 / 10)) / ((u t 0) ^ 2 * s + 1 / 10) := by
      have hne : (u t 0) ^ 2 * s + 1 / 10 ≠ 0 := ne_of_gt hden_pos
      field_simp [hne]; ring
    rw [halg]
    exact le_add_of_nonneg_right (div_nonneg (by positivity) hden_pos.le)

private lemma scalarTwoStepObj_second_deriv_le {α β γ κ xhat x : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) :
    |deriv (deriv (scalarTwoStepObj α β γ κ 0 1 xhat)) x| ≤ 2 * α + 6 * γ / κ ^ 2 := by
  have hd := (hasDerivAt_deriv_scalarTwoStepObj α β γ hκ 0 1 xhat x).deriv
  rw [hd]
  have hden_pos : 0 < x ^ 2 + κ := by positivity
  have hκ_le : κ ≤ x ^ 2 + κ := le_add_of_nonneg_left (sq_nonneg x)
  have h1 : |3 * x ^ 2 - κ| ≤ 3 * (x ^ 2 + κ) :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (by positivity : 0 ≤ 3 * x ^ 2), abs_of_pos hκ]
      linarith)
  have h2 : |2 * γ * 1 ^ 2 * (3 * (0 + 1 * x) ^ 2 - κ) / ((0 + 1 * x) ^ 2 + κ) ^ 3| ≤
      6 * γ / κ ^ 2 := by
    rw [zero_add, one_mul, abs_div, abs_of_pos (pow_pos hden_pos 3)]
    have hnum : |2 * γ * 1 ^ 2 * (3 * x ^ 2 - κ)| ≤ 2 * γ * (3 * (x ^ 2 + κ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * γ * 1 ^ 2), one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hden : (x ^ 2 + κ) * κ ^ 2 ≤ (x ^ 2 + κ) ^ 3 := by
      have hsq : κ ^ 2 ≤ (x ^ 2 + κ) ^ 2 :=
        sq_le_sq' (by linarith [hκ_le, hκ]) hκ_le
      nlinarith
    calc |2 * γ * 1 ^ 2 * (3 * x ^ 2 - κ)| / (x ^ 2 + κ) ^ 3
        ≤ (2 * γ * (3 * (x ^ 2 + κ))) / (x ^ 2 + κ) ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (2 * γ * (3 * (x ^ 2 + κ))) / ((x ^ 2 + κ) * κ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 6 * γ / κ ^ 2 := by
          have hne : x ^ 2 + κ ≠ 0 := ne_of_gt hden_pos
          have hκne : κ ≠ 0 := ne_of_gt hκ
          field_simp [hne, hκne]; ring
  calc |2 * α + 2 * γ * 1 ^ 2 * (3 * (0 + 1 * x) ^ 2 - κ) / ((0 + 1 * x) ^ 2 + κ) ^ 3|
      ≤ |2 * α| + |2 * γ * 1 ^ 2 * (3 * (0 + 1 * x) ^ 2 - κ) / ((0 + 1 * x) ^ 2 + κ) ^ 3| :=
        abs_add_le _ _
    _ ≤ 2 * α + 6 * γ / κ ^ 2 := by rw [abs_of_pos (by positivity)]; linarith

private lemma scalarTwoStepObj_deriv_lipschitz {α β γ κ xhat : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) (x y : ℝ) :
    |deriv (scalarTwoStepObj α β γ κ 0 1 xhat) y -
        deriv (scalarTwoStepObj α β γ κ 0 1 xhat) x| ≤
      (2 * α + 6 * γ / κ ^ 2) * |y - x| := by
  set M := 2 * α + 6 * γ / κ ^ 2
  have hM : 0 ≤ M := by positivity
  have hdiff : ∀ z : ℝ, DifferentiableAt ℝ (deriv (scalarTwoStepObj α β γ κ 0 1 xhat)) z :=
    fun z ↦ (hasDerivAt_deriv_scalarTwoStepObj α β γ hκ 0 1 xhat z).differentiableAt
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hcont : ContinuousOn (deriv (scalarTwoStepObj α β γ κ 0 1 xhat)) (Set.Icc x y) :=
      fun z _ ↦ (hdiff z).continuousAt.continuousWithinAt
    have hd : ∀ z ∈ Set.Ioo x y, HasDerivAt (deriv (scalarTwoStepObj α β γ κ 0 1 xhat))
        (deriv (deriv (scalarTwoStepObj α β γ κ 0 1 xhat)) z) z :=
      fun z _ ↦ (hdiff z).hasDerivAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope _ _ hxy hcont hd
    have hsub : deriv (scalarTwoStepObj α β γ κ 0 1 xhat) y -
        deriv (scalarTwoStepObj α β γ κ 0 1 xhat) x =
        deriv (deriv (scalarTwoStepObj α β γ κ 0 1 xhat)) c * (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxy)
      field_simp [hne] at hc ⊢; linarith
    rw [hsub, abs_mul]
    exact mul_le_mul_of_nonneg_right (scalarTwoStepObj_second_deriv_le hα hγ hκ) (abs_nonneg _)
  · simp
  · have hcont : ContinuousOn (deriv (scalarTwoStepObj α β γ κ 0 1 xhat)) (Set.Icc y x) :=
      fun z _ ↦ (hdiff z).continuousAt.continuousWithinAt
    have hd : ∀ z ∈ Set.Ioo y x, HasDerivAt (deriv (scalarTwoStepObj α β γ κ 0 1 xhat))
        (deriv (deriv (scalarTwoStepObj α β γ κ 0 1 xhat)) z) z :=
      fun z _ ↦ (hdiff z).hasDerivAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope _ _ hyx hcont hd
    have hsub : deriv (scalarTwoStepObj α β γ κ 0 1 xhat) x -
        deriv (scalarTwoStepObj α β γ κ 0 1 xhat) y =
        deriv (deriv (scalarTwoStepObj α β γ κ 0 1 xhat)) c * (x - y) := by
      have hne : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt hyx)
      field_simp [hne] at hc ⊢; linarith
    rw [abs_sub_comm, hsub, abs_mul, abs_sub_comm x y]
    exact mul_le_mul_of_nonneg_right (scalarTwoStepObj_second_deriv_le hα hγ hκ) (abs_nonneg _)

private lemma scalarTwoStepObj_gradStep_le {α β γ κ xhat u : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) :
    let g := 2 * α * u + 2 * β * xhat - 2 * γ * u / (u ^ 2 + κ) ^ 2
    let M := 2 * α + 6 * γ / κ ^ 2
    scalarTwoStepObj α β γ κ 0 1 xhat (u - g / M) + g ^ 2 / (2 * M) ≤
      scalarTwoStepObj α β γ κ 0 1 xhat u := by
  intro g M
  have hM : 0 < M := by positivity
  have hg_eq : deriv (scalarTwoStepObj α β γ κ 0 1 xhat) u = g := by
    simpa [zero_add, one_mul] using (hasDerivAt_scalarTwoStepObj α β γ hκ 0 1 xhat u).deriv
  let ψ : ℝ → ℝ := fun t ↦
    scalarTwoStepObj α β γ κ 0 1 xhat (u - t * (g / M)) + (t - t ^ 2 / 2) * (g ^ 2 / M)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
      (deriv (scalarTwoStepObj α β γ κ 0 1 xhat) (u - t * (g / M)) * (-(g / M)) +
        (1 - t) * (g ^ 2 / M)) t := by
    intro t
    have ha : HasDerivAt (fun s : ℝ ↦ u - s * (g / M)) (-(g / M)) t :=
      ((hasDerivAt_const t u).sub ((hasDerivAt_id t).mul_const (g / M))).congr_deriv (by ring)
    have hf : HasDerivAt (scalarTwoStepObj α β γ κ 0 1 xhat)
        (deriv (scalarTwoStepObj α β γ κ 0 1 xhat) (u - t * (g / M))) (u - t * (g / M)) :=
      (hasDerivAt_scalarTwoStepObj α β γ hκ 0 1 xhat (u - t * (g / M))).differentiableAt.hasDerivAt
    have hb : HasDerivAt (fun s : ℝ ↦ (s - s ^ 2 / 2) * (g ^ 2 / M)) ((1 - t) * (g ^ 2 / M)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t :=
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
      exact hsq.mul_const (g ^ 2 / M)
    exact (hf.comp t ha).add hb
  have hcont : ContinuousOn ψ (Set.Icc 0 1) :=
    fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt
  have hd : ∀ t ∈ Set.Ioo 0 1, HasDerivAt ψ
      (deriv (scalarTwoStepObj α β γ κ 0 1 xhat) (u - t * (g / M)) * (-(g / M)) +
        (1 - t) * (g ^ 2 / M)) t := fun t _ ↦ hψ_deriv t
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope ψ _ zero_lt_one hcont hd
  have hc0 : 0 < c := hc_mem.1
  have hlip :=
    scalarTwoStepObj_deriv_lipschitz (β := β) (xhat := xhat) hα hγ hκ (u - c * (g / M)) u
  have hstep : |u - (u - c * (g / M))| = c * |g| / M := by
    rw [sub_sub_cancel, abs_mul, abs_div, abs_of_pos hc0, abs_of_pos hM]; ring
  rw [hg_eq, hstep] at hlip
  have hψc_nonpos :
      deriv (scalarTwoStepObj α β γ κ 0 1 xhat) (u - c * (g / M)) * (-(g / M)) +
        (1 - c) * (g ^ 2 / M) ≤ 0 := by
    have heq :
        deriv (scalarTwoStepObj α β γ κ 0 1 xhat) (u - c * (g / M)) * (-(g / M)) +
          (1 - c) * (g ^ 2 / M) =
        (g - deriv (scalarTwoStepObj α β γ κ 0 1 xhat) (u - c * (g / M))) * (g / M) -
          c * (g ^ 2 / M) := by ring
    rw [heq]
    have hprod :
        (g - deriv (scalarTwoStepObj α β γ κ 0 1 xhat) (u - c * (g / M))) * (g / M) ≤
          c * (g ^ 2 / M) := by
      calc (g - deriv (scalarTwoStepObj α β γ κ 0 1 xhat) (u - c * (g / M))) * (g / M)
          ≤ |(g - deriv (scalarTwoStepObj α β γ κ 0 1 xhat) (u - c * (g / M))) * (g / M)| :=
            le_abs_self _
        _ = |g - deriv (scalarTwoStepObj α β γ κ 0 1 xhat) (u - c * (g / M))| * (|g| / M) := by
            rw [abs_mul, abs_div, abs_of_pos hM]
        _ ≤ (M * (c * |g| / M)) * (|g| / M) :=
            mul_le_mul_of_nonneg_right hlip (by positivity)
        _ = c * (g ^ 2 / M) := by
            have hMne : M ≠ 0 := ne_of_gt hM
            field_simp [hMne]; rw [sq_abs]
    linarith
  have hψ_le : ψ 1 ≤ ψ 0 := by
    rw [sub_zero, div_one] at hc
    linarith
  have hψ1 : ψ 1 = scalarTwoStepObj α β γ κ 0 1 xhat (u - g / M) + g ^ 2 / (2 * M) := by
    dsimp only [ψ]
    have hMne : M ≠ 0 := ne_of_gt hM
    rw [one_mul, show (1 - (1 : ℝ) ^ 2 / 2) * (g ^ 2 / M) = g ^ 2 / (2 * M) by
      field_simp [hMne]; ring]
  have hψ0 : ψ 0 = scalarTwoStepObj α β γ κ 0 1 xhat u := by
    dsimp only [ψ]; rw [zero_mul, sub_zero]; ring
  rw [hψ1, hψ0] at hψ_le
  exact hψ_le

private lemma scalarTwoStepObj_gradStep_abs_le {α β γ κ xhat u : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) :
    let g := 2 * α * u + 2 * β * xhat - 2 * γ * u / (u ^ 2 + κ) ^ 2
    let M := 2 * α + 6 * γ / κ ^ 2
    |u - g / M| ≤ 2 * |u| + (|β| / α) * |xhat| := by
  intro g M
  have hM : 0 < M := by positivity
  have h2α_le : 2 * α ≤ M := le_add_of_nonneg_right (by positivity)
  have hden : κ ^ 2 ≤ (u ^ 2 + κ) ^ 2 := by
    have h1 : κ ≤ u ^ 2 + κ := le_add_of_nonneg_left (sq_nonneg u)
    nlinarith [hκ.le]
  have htail : |2 * γ * u / (u ^ 2 + κ) ^ 2| ≤ (2 * γ / κ ^ 2) * |u| := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * γ),
      abs_of_pos (by positivity : 0 < (u ^ 2 + κ) ^ 2)]
    calc 2 * γ * |u| / (u ^ 2 + κ) ^ 2
        ≤ 2 * γ * |u| / κ ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (2 * γ / κ ^ 2) * |u| := by ring
  have hg_le : |g| ≤ M * |u| + 2 * |β| * |xhat| := by
    dsimp only [g]
    have h1 := abs_sub (2 * α * u + 2 * β * xhat) (2 * γ * u / (u ^ 2 + κ) ^ 2)
    have h2 := abs_add_le (2 * α * u) (2 * β * xhat)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * α), abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (2 : ℝ))] at h2
    have h2γ_le : 2 * γ / κ ^ 2 ≤ 6 * γ / κ ^ 2 := by
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc |2 * α * u + 2 * β * xhat - 2 * γ * u / (u ^ 2 + κ) ^ 2|
        ≤ |2 * α * u + 2 * β * xhat| + |2 * γ * u / (u ^ 2 + κ) ^ 2| := h1
      _ ≤ 2 * α * |u| + 2 * |β| * |xhat| + (2 * γ / κ ^ 2) * |u| := by linarith
      _ ≤ (2 * α + 6 * γ / κ ^ 2) * |u| + 2 * |β| * |xhat| := by
          nlinarith [abs_nonneg u]
  have hdiv : |g / M| ≤ |u| + (|β| / α) * |xhat| := by
    rw [abs_div, abs_of_pos hM]
    calc |g| / M
        ≤ (M * |u| + 2 * |β| * |xhat|) / M := div_le_div_of_nonneg_right hg_le hM.le
      _ = |u| + (2 * |β| * |xhat|) / M := by
          have hMne : M ≠ 0 := ne_of_gt hM
          field_simp [hMne]
      _ ≤ |u| + (2 * |β| * |xhat|) / (2 * α) :=
          add_le_add (le_refl _)
            (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * |β| * |xhat|)
              (by positivity : 0 < 2 * α) h2α_le)
      _ = |u| + (|β| / α) * |xhat| := by
          have hαne : α ≠ 0 := ne_of_gt hα
          field_simp [hαne]
  calc |u - g / M| ≤ |u| + |g / M| := abs_sub u (g / M)
    _ ≤ 2 * |u| + (|β| / α) * |xhat| := by linarith

private lemma memLp_two_of_abs_le_linear_gh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : MemLp g 2 P)
    {c₁ c₂ : ℝ} (_hc₁ : 0 ≤ c₁) (_hc₂ : 0 ≤ c₂) (hbd : ∀ ω, |f ω| ≤ c₁ * |g ω| + c₂) :
    MemLp f 2 P := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ?_
  have hg_sq : Integrable (fun ω ↦ (g ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hdom : Integrable (fun ω ↦ 2 * (c₁ ^ 2 * (g ω) ^ 2) + 2 * c₂ ^ 2) P :=
    ((hg_sq.const_mul (c₁ ^ 2)).const_mul 2).add (integrable_const _)
  refine hdom.mono' (hf.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hab : (f ω) ^ 2 ≤ (c₁ * |g ω| + c₂) ^ 2 := by
    rw [← sq_abs (f ω)]
    exact sq_le_sq' (by linarith [abs_nonneg (f ω), hbd ω]) (hbd ω)
  have h2ab : (c₁ * |g ω| + c₂) ^ 2 ≤ 2 * (c₁ ^ 2 * (g ω) ^ 2) + 2 * c₂ ^ 2 := by
    have hnn : 0 ≤ (c₁ * |g ω| - c₂) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (g ω)]
  linarith

private lemma kalman_zero_tail_finOne (xhat₀ : ℝ) (u : ℕ → Fin 1 → ℝ) (y : ℕ → Fin 1 → ℝ)
    (t₀ : ℕ) :
    ∀ d : ℕ, (∀ s, t₀ ≤ s → s < t₀ + d → u s 0 = 0) →
      bilinearKalmanCov (finOneMat 1) (finOneMat 0) (fun _ : Fin 1 ↦ finOneMat 1)
          (finOneMat 1) (finOneMat (1 / 10 : ℝ)) (finOneMat 1) u (t₀ + d) 0 0 =
        bilinearKalmanCov (finOneMat 1) (finOneMat 0) (fun _ : Fin 1 ↦ finOneMat 1)
          (finOneMat 1) (finOneMat (1 / 10 : ℝ)) (finOneMat 1) u t₀ 0 0 + (d : ℝ) ∧
      bilinearKalmanState (finOneMat 1) (finOneMat 1) (finOneMat 0) (fun _ : Fin 1 ↦ finOneMat 1)
          (finOneMat 1) (finOneMat (1 / 10 : ℝ)) (fun _ ↦ xhat₀) (finOneMat 1) u y (t₀ + d) 0 =
        bilinearKalmanState (finOneMat 1) (finOneMat 1) (finOneMat 0) (fun _ : Fin 1 ↦ finOneMat 1)
          (finOneMat 1) (finOneMat (1 / 10 : ℝ)) (fun _ ↦ xhat₀) (finOneMat 1) u y t₀ 0 := by
  intro d hd
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨ihc, ihs⟩ := ih fun s hs1 hs2 ↦ hd s hs1 (by omega)
    have hut : u (t₀ + d) = 0 := by
      ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
      exact hd (t₀ + d) (by omega) (by omega)
    have hH0 : bilinearObsMatrix (finOneMat 0) (fun _ : Fin 1 ↦ finOneMat 1) (u (t₀ + d)) = 0 := by
      rw [hut, bilinearObsMatrix_zero_input]
      ext i j; simp [finOneMat_apply]
    have hL0 : bilinearKalmanGain (finOneMat 1) (finOneMat 0) (fun _ : Fin 1 ↦ finOneMat 1)
        (finOneMat (1 / 10 : ℝ))
        (bilinearKalmanCov (finOneMat 1) (finOneMat 0) (fun _ : Fin 1 ↦ finOneMat 1)
          (finOneMat 1) (finOneMat (1 / 10 : ℝ)) (finOneMat 1) u (t₀ + d))
        (u (t₀ + d)) = 0 := by
      rw [bilinearKalmanGain_def, hH0]; simp
    constructor
    · rw [Nat.add_succ, bilinearKalmanCov_succ, bilinearKalmanCovStep_eq_add_gain, hL0]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_mul,
        add_zero, finOneMat_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        one_mul, mul_one, ihc, Nat.cast_succ]
      ring
    · rw [Nat.add_succ, bilinearKalmanState_succ, bilinearKalmanStateStep_def, hL0, hut]
      simp only [Matrix.zero_mulVec, sub_zero, Matrix.mulVec_zero, add_zero, Matrix.mulVec,
        dotProduct, finOneMat_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        one_mul]
      exact ihs

private lemma gaussian_volume_ac_measNoise (xhat₀ : ℝ) (t₀ : ℕ) :
    let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
      (fun _ ↦ xhat₀) (finOneMat 1) (finOneMat 1) (finOneMat (1 / 10 : ℝ))
    volume ≪ P.map (fun ω ↦ canonicalMeasNoise t₀ ω 0) := by
  intro P
  have hCov : IsWellPosedNoiseCov (finOneMat 1) (finOneMat 1) (finOneMat (1 / 10 : ℝ)) :=
    isWellPosedNoiseCov_iff.mpr
      ⟨(posDef_finOneMat_of_pos_gh zero_lt_one).posSemidef,
       (posDef_finOneMat_of_pos_gh zero_lt_one).posSemidef,
       posDef_finOneMat_of_pos_gh (by norm_num)⟩
  have hReal := isGaussianLDSBORealization_canonical (fun _ ↦ xhat₀) hCov
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1))) (S := finOneMat (1 / 10 : ℝ))
    (posDef_finOneMat_of_pos_gh (by norm_num)).posSemidef (i := (0 : Fin 1))
  have hmap_eq : P.map (fun ω ↦ canonicalMeasNoise t₀ ω 0) =
      ProbabilityTheory.gaussianReal 0 ((1 / 10 : ℝ).toNNReal) := by
    have hcomp : (fun ω ↦ canonicalMeasNoise t₀ ω 0) =
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) ∘
          (WithLp.toLp 2 ∘ (canonicalMeasNoise t₀ (n := Fin 1) (m := Fin 1))) := rfl
    have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
      (measurable_pi_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable
    rw [hcomp, ← Measure.map_map hm0
        ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp (hReal.measurable_z t₀)),
      hReal.map_z t₀, hmp.map_eq]
    simp [finOneMat_apply]
  rw [hmap_eq]
  exact ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (by norm_num)

private lemma riccati_finOne_k_add_two (k : ℕ) :
    let AM := finOneMat 1; let BM := finOneMat 1
    let QM := finOneMat 1; let QTM := finOneMat 1; let RM := finOneMat 1
    lqgRiccatiK AM BM QM QTM RM (k + 2) (k + 2 - 1) 0 0 = 3 / 2 ∧
      lqgRiccatiP AM BM QM QTM RM (k + 2) (k + 2 - 1) 0 0 = 1 / 2 := by
  intro AM BM QM QTM RM
  have hS : Matrix.lqrControlHessian BM RM QTM = finOneMat 2 := by
    ext i j; fin_cases i; fin_cases j
    simp [BM, RM, QTM, finOneMat_apply, Matrix.mul_apply]; norm_num
  have hsub : k + 2 - 1 = k + 1 := by omega
  have hK1 : lqgRiccatiK AM BM QM QTM RM (k + 2) (k + 1) =
      Matrix.riccatiStep AM BM QM RM QTM := by
    rw [lqgRiccatiK_of_lt AM BM QM QTM RM (by omega : k + 1 < k + 2),
      show k + 1 + 1 = k + 2 by rfl, lqgRiccatiK_self]
  constructor
  · rw [hsub, hK1, Matrix.riccatiStep_def, hS, inv_finOneMat_gh (by norm_num)]
    simp [AM, BM, QM, QTM, finOneMat_apply, Matrix.mul_apply]; norm_num
  · rw [hsub, lqgRiccatiP_def, show k + 1 + 1 = k + 2 by rfl, lqgRiccatiK_self, hS,
      inv_finOneMat_gh (by norm_num)]
    simp [AM, BM, QTM, finOneMat_apply, Matrix.mul_apply]

end GeneralTheorem1Helpers

/-! ### Section 1: Closed-loop Theorem 1 for general finite horizons $T \ge 2$ -/

section GeneralTheorem1

/-- **Theorem 1** (`newfile.tex:1337-1339`, general-horizon $T \ge 2$ closed-loop statement): on the
well-posed $1 \times 1$ $\mathrm{LDS\text{-}BO}$ ($A = B = Q = Q_T = R = \Sigma_0 = \Sigma_w =
C_1 = 1$, $C_0 = 0$, $\Sigma_z = 1/10$) realized on `CanonicalGaussianShockSpace (Fin 1) (Fin 1)`,
for every horizon $T \ge 2$ and every admissible policy $\mu_{\mathrm{aff}}$ that is affine in
$\hat{x}_{T-2|T-3}$ at stage $k = T - 2$, i.e. $\mu_{\mathrm{aff}, T-2}(\mathcal{I}_{T-2}) =
L \hat{x}_{T-2|T-3}(\mathcal{I}_{T-2}) + d$, there exist an initial mean $\hat{x}_0 \in
\mathbb{R}$ and a finite-cost measurable admissible policy $\mu_\star$ achieving strictly smaller
closed-loop expected cost $\mathcal{J}_T(\mu_\star) < \mathcal{J}_T(\mu_{\mathrm{aff}})$. -/
theorem expectedFiniteHorizonCost_theorem1_suboptimal
    {T : ℕ} (hT : 2 ≤ T)
    (μ_aff : ℝ → AdmissiblePolicy (Fin 1) (Fin 1)) (L d : ℝ)
    (h_aff : ∀ (xhat₀ : ℝ) (h : InfoHistory (Fin 1) (Fin 1) (T - 2)),
      let AM := finOneMat 1; let BM := finOneMat 1; let C₀M := finOneMat 0
      let C₁M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ finOneMat 1
      let covWM := finOneMat 1; let covZM := finOneMat (1 / 10 : ℝ); let cov₀M := finOneMat 1
      μ_aff xhat₀ (T - 2) h 0 =
        L * bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M
          (extendFinSeqZero h.1) (extendFinSeqZero h.2) (T - 2) 0 + d) :
    let AM := finOneMat 1; let BM := finOneMat 1; let C₀M := finOneMat 0
    let C₁M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ finOneMat 1
    let QM := finOneMat 1; let QTM := finOneMat 1; let RM := finOneMat 1
    let covWM := finOneMat 1; let covZM := finOneMat (1 / 10 : ℝ); let cov₀M := finOneMat 1
    ∃ (xhat₀ : ℝ) (μstar : AdmissiblePolicy (Fin 1) (Fin 1)),
      let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
        (fun _ ↦ xhat₀) cov₀M covWM covZM
      IsFiniteCostPolicy AM BM C₀M C₁M QM QTM RM T P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise μstar ∧
      (IsFiniteCostPolicy AM BM C₀M C₁M QM QTM RM T P
          canonicalInitialState canonicalProcessNoise canonicalMeasNoise (μ_aff xhat₀) →
        expectedFiniteHorizonCost AM BM C₀M C₁M QM QTM RM T P
          canonicalInitialState canonicalProcessNoise canonicalMeasNoise μstar <
        expectedFiniteHorizonCost AM BM C₀M C₁M QM QTM RM T P
          canonicalInitialState canonicalProcessNoise canonicalMeasNoise (μ_aff xhat₀)) := by
  intro AM BM C₀M C₁M QM QTM RM covWM covZM cov₀M
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, T = k + 2 := ⟨T - 2, by omega⟩
  rw [show k + 2 - 2 = k by omega] at h_aff
  have hpos1 : (finOneMat 1).PosDef := posDef_finOneMat_of_pos_gh zero_lt_one
  have hCost : IsWellPosedCostMatrices QM QTM RM :=
    isWellPosedCostMatrices_iff.mpr ⟨hpos1, hpos1, hpos1⟩
  have hCov : IsWellPosedNoiseCov cov₀M covWM covZM :=
    isWellPosedNoiseCov_iff.mpr
      ⟨hpos1.posSemidef, hpos1.posSemidef, posDef_finOneMat_of_pos_gh (by norm_num)⟩
  obtain ⟨hK_val, hP1_val⟩ := riccati_finOne_k_add_two k
  let α : ℝ := 5 / 2
  let β : ℝ := 3 / 2
  let γ : ℝ := 1 / 20
  have hα : 0 < α := by norm_num
  have hβ : β ≠ 0 := by norm_num
  have hγ : 0 < γ := by norm_num
  let gradF (κ xhat : ℝ) : ℝ :=
    let u := L * xhat + d
    2 * α * u + 2 * β * xhat - 2 * γ * u / (u ^ 2 + κ) ^ 2
  let lipM (κ : ℝ) : ℝ := 2 * α + 6 * γ / κ ^ 2
  let uAltFn (xhat₀ : ℝ) : InfoHistory (Fin 1) (Fin 1) k → (Fin 1 → ℝ) := fun h _ ↦
    let xh := bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M
      (extendFinSeqZero h.1) (extendFinSeqZero h.2) k 0
    let ch := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M (extendFinSeqZero h.1) k 0 0
    let κ := (1 / 10 : ℝ) * ch⁻¹
    (L * xh + d) - gradF κ xh / lipM κ
  have huAlt_meas : ∀ xhat₀ : ℝ, Measurable (uAltFn xhat₀) := fun xhat₀ ↦ by
    have h_ext : Measurable (fun h : InfoHistory (Fin 1) (Fin 1) k ↦
        (extendFinSeqZero h.1, extendFinSeqZero h.2)) :=
      ((measurable_extendFinSeqZero k).comp measurable_fst).prodMk
        ((measurable_extendFinSeqZero k).comp measurable_snd)
    have hxh : Measurable (fun h : InfoHistory (Fin 1) (Fin 1) k ↦
        bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M
          (extendFinSeqZero h.1) (extendFinSeqZero h.2) k 0) :=
      (measurable_pi_apply 0).comp
        ((measurable_bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M k).comp
          h_ext)
    have hch : Measurable (fun h : InfoHistory (Fin 1) (Fin 1) k ↦
        bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M (extendFinSeqZero h.1) k 0 0) :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp
        ((measurable_bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M k).comp
          ((measurable_extendFinSeqZero k).comp measurable_fst)))
    have hκ : Measurable (fun h : InfoHistory (Fin 1) (Fin 1) k ↦
        (1 / 10 : ℝ) * (bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M
          (extendFinSeqZero h.1) k 0 0)⁻¹) :=
      measurable_const.mul hch.inv
    have hu : Measurable (fun h : InfoHistory (Fin 1) (Fin 1) k ↦
        L * bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M
          (extendFinSeqZero h.1) (extendFinSeqZero h.2) k 0 + d) :=
      (measurable_const.mul hxh).add measurable_const
    have hgrad : Measurable (fun h : InfoHistory (Fin 1) (Fin 1) k ↦
        gradF ((1 / 10 : ℝ) * (bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M
          (extendFinSeqZero h.1) k 0 0)⁻¹)
          (bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M
            (extendFinSeqZero h.1) (extendFinSeqZero h.2) k 0)) := by
      dsimp only [gradF]
      exact (((measurable_const.mul hu).add (measurable_const.mul hxh)).sub
        ((measurable_const.mul hu).div (((hu.pow_const 2).add hκ).pow_const 2)))
    have hM : Measurable (fun h : InfoHistory (Fin 1) (Fin 1) k ↦
        lipM ((1 / 10 : ℝ) * (bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M
          (extendFinSeqZero h.1) k 0 0)⁻¹)) := by
      dsimp only [lipM]
      exact measurable_const.add (measurable_const.div (hκ.pow_const 2))
    exact measurable_pi_iff.mpr fun _ ↦ hu.sub (hgrad.div hM)
  have hBell_scalar_eq : ∀ (xhat : ℝ) {covX : ℝ} (hcovX : 0 < covX) (u : ℝ),
      bellmanTwoStepObj AM BM C₀M C₁M QM QTM RM covWM covZM (k + 2)
          (fun _ ↦ xhat) (finOneMat covX) (fun _ ↦ u) =
        scalarTwoStepObj α β γ ((1 / 10 : ℝ) * covX⁻¹) 0 1 xhat u +
          bellmanTwoStepConst AM BM QM QTM RM covWM (k + 2) (fun _ ↦ xhat) (finOneMat covX) := by
    intro xhat covX hcovX u
    rw [bellmanTwoStepObj_eq_add AM BM C₀M C₁M hCost covWM
      (posDef_finOneMat_of_pos_gh (by norm_num)) (posDef_finOneMat_of_pos_gh hcovX)
      (k + 2) (fun _ ↦ xhat) (fun _ ↦ u)]
    have hred := bellmanTwoStepObj_finOne_eq_scalarTwoStepObj 1 1 0 1 1 1 1 (1 / 10 : ℝ) covX
      (by norm_num) hcovX (k + 2) xhat u
    dsimp only at hred
    rw [hK_val, hP1_val] at hred
    have hα_eq : (1 : ℝ) ^ 2 * (3 / 2 : ℝ) + 1 = α := by norm_num [α]
    have hβ_eq : (1 : ℝ) * (3 / 2 : ℝ) * 1 = β := by norm_num [β]
    have hγ_eq : (1 / 10 : ℝ) * 1 ^ 2 * (1 / 2 : ℝ) = γ := by norm_num [γ]
    rw [hα_eq, hβ_eq, hγ_eq] at hred
    linarith
  have hImp_from_pos : ∀ (xhat₀ : ℝ)
      (hFin : IsFiniteCostPolicy AM BM C₀M C₁M QM QTM RM (k + 2)
        (canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
          (fun _ ↦ xhat₀) cov₀M covWM covZM)
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise (μ_aff xhat₀)),
      0 < canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
        (fun _ ↦ xhat₀) cov₀M covWM covZM
        {ω |
          let u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
          let y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
          let xhatk := bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M u y k 0
          let covk := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k 0 0
          gradF ((1 / 10 : ℝ) * covk⁻¹) xhatk ≠ 0} →
      let μstar := tailLQGStagePolicy AM BM C₀M C₁M QM QTM RM covWM covZM (fun _ ↦ xhat₀) cov₀M
        k (μ_aff xhat₀) (uAltFn xhat₀)
      let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
        (fun _ ↦ xhat₀) cov₀M covWM covZM
      IsFiniteCostPolicy AM BM C₀M C₁M QM QTM RM (k + 2) P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise μstar ∧
      expectedFiniteHorizonCost AM BM C₀M C₁M QM QTM RM (k + 2) P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise μstar <
      expectedFiniteHorizonCost AM BM C₀M C₁M QM QTM RM (k + 2) P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise (μ_aff xhat₀) := by
    intro xhat₀ hFin hpos μstar P
    have hReal := isGaussianLDSBORealization_canonical (fun _ ↦ xhat₀) hCov
    obtain ⟨hμ_meas, _⟩ := (isFiniteCostPolicy_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hFin
    have hXk_Lp := (memLp_ldsbo_of_finiteCost AM BM C₀M C₁M QM QTM RM hCost hCov
      (fun _ ↦ xhat₀) hReal hFin k (by omega)).1
    have hxhatk_Lp := memLp_bilinearKalmanState_of_memLp_ldsboState AM BM C₀M C₁M hCov
      (fun _ ↦ xhat₀) hReal hμ_meas k hXk_Lp 0
    have hUk_star_Lp : ∀ j : Fin 1, MemLp (fun ω ↦
        uAltFn xhat₀ (ldsboHistory AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
          (μ_aff xhat₀) k) j) 2 P := by
      intro j; fin_cases j
      have h_eq : (fun ω ↦ uAltFn xhat₀ (ldsboHistory AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
          (μ_aff xhat₀) k) 0) = fun ω ↦
          let u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
          let y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
          let xh := bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M u y k 0
          let ch := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k 0 0
          let κ := (1 / 10 : ℝ) * ch⁻¹
          (L * xh + d) - gradF κ xh / lipM κ := by
        funext ω; dsimp only [uAltFn]
        rw [bilinearKalmanState_extendFinSeqZero_ldsboHistory,
          bilinearKalmanCov_extendFinSeqZero_ldsboHistory]
      have hf_meas : Measurable (fun ω ↦ uAltFn xhat₀ (ldsboHistory AM BM C₀M C₁M
          (canonicalInitialState ω) (fun s ↦ canonicalProcessNoise s ω)
          (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) k) 0) :=
        (measurable_pi_apply 0).comp ((huAlt_meas xhat₀).comp
          (measurable_ldsboHistory AM BM C₀M C₁M hReal.measurable_x₀ hReal.measurable_w
            hReal.measurable_z hμ_meas k))
      refine memLp_two_of_abs_le_linear_gh hf_meas hxhatk_Lp
        (by positivity : 0 ≤ 2 * |L| + |β| / α) (by positivity : 0 ≤ 2 * |d|) fun ω ↦ ?_
      rw [congrFun h_eq ω]
      set xh := bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M
        (fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t)
        (fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t) k 0
      set ch := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M
        (fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t)
        k 0 0
      have hch_pos : 0 < ch := lt_of_lt_of_le zero_lt_one (one_le_bilinearKalmanCov_finOne _ k)
      have hκ_pos : 0 < (1 / 10 : ℝ) * ch⁻¹ := by positivity
      have hbd := scalarTwoStepObj_gradStep_abs_le (β := β) (xhat := xh) (u := L * xh + d)
        hα hγ hκ_pos
      have hLu : |L * xh + d| ≤ |L| * |xh| + |d| := by
        simpa only [abs_mul] using abs_add_le (L * xh) d
      dsimp only [gradF, lipM] at hbd ⊢
      linarith
    have hBell_le : ∀ ω,
        let u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
        let y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
        let xhatk := bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M u y k
        let covk := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k
        bellmanTwoStepObj AM BM C₀M C₁M QM QTM RM covWM covZM (k + 2) xhatk covk
            (uAltFn xhat₀ (ldsboHistory AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
              (μ_aff xhat₀) k)) ≤
          bellmanTwoStepObj AM BM C₀M C₁M QM QTM RM covWM covZM (k + 2) xhatk covk (u k) := by
      intro ω u y xhatk covk
      have hxhat_eq : xhatk = fun _ ↦ xhatk 0 := by
        ext i; have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
      have hcov_eq : covk = finOneMat (covk 0 0) := finOneMat_eq_entry_gh covk
      have hcov_pos : 0 < covk 0 0 :=
        lt_of_lt_of_le zero_lt_one (one_le_bilinearKalmanCov_finOne _ k)
      have hκ_pos : 0 < (1 / 10 : ℝ) * (covk 0 0)⁻¹ := by positivity
      have hu_eq : u k = fun _ ↦ L * xhatk 0 + d := by
        ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
        dsimp only [u, xhatk, AM, BM, C₀M, C₁M, covWM, covZM, cov₀M]
        rw [ldsboControl_def, h_aff xhat₀, bilinearKalmanState_extendFinSeqZero_ldsboHistory]
      have huAlt_eq : uAltFn xhat₀ (ldsboHistory AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) k) =
          fun _ ↦ (L * xhatk 0 + d) -
            gradF ((1 / 10 : ℝ) * (covk 0 0)⁻¹) (xhatk 0) /
              lipM ((1 / 10 : ℝ) * (covk 0 0)⁻¹) := by
        ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
        dsimp only [uAltFn]
        rw [bilinearKalmanState_extendFinSeqZero_ldsboHistory,
          bilinearKalmanCov_extendFinSeqZero_ldsboHistory]
      rw [hxhat_eq, hcov_eq, hu_eq, huAlt_eq,
        hBell_scalar_eq (xhatk 0) hcov_pos, hBell_scalar_eq (xhatk 0) hcov_pos]
      have hgrad := scalarTwoStepObj_gradStep_le (β := β) (xhat := xhatk 0) (u := L * xhatk 0 + d)
        hα hγ hκ_pos
      have hM_pos : 0 < lipM ((1 / 10 : ℝ) * (covk 0 0)⁻¹) := by dsimp only [lipM]; positivity
      have hnn : 0 ≤ (gradF ((1 / 10 : ℝ) * (covk 0 0)⁻¹) (xhatk 0)) ^ 2 /
          (2 * lipM ((1 / 10 : ℝ) * (covk 0 0)⁻¹)) := by positivity
      dsimp only [gradF, lipM] at hgrad hnn ⊢
      linarith
    have hBell_lt_pos : 0 < P {ω |
        let u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
        let y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
        let xhatk := bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M u y k
        let covk := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k
        bellmanTwoStepObj AM BM C₀M C₁M QM QTM RM covWM covZM (k + 2) xhatk covk
            (uAltFn xhat₀ (ldsboHistory AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
              (μ_aff xhat₀) k)) <
          bellmanTwoStepObj AM BM C₀M C₁M QM QTM RM covWM covZM (k + 2) xhatk covk (u k)} := by
      refine lt_of_lt_of_le hpos (measure_mono fun ω hne ↦ ?_)
      dsimp only [Set.mem_ofPred_eq] at hne ⊢
      set u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
        (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
      set y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
        (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
      set xhatk := bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M u y k
      set covk := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k
      have hxhat_eq : xhatk = fun _ ↦ xhatk 0 := by
        ext i; have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
      have hcov_eq : covk = finOneMat (covk 0 0) := finOneMat_eq_entry_gh covk
      have hcov_pos : 0 < covk 0 0 :=
        lt_of_lt_of_le zero_lt_one (one_le_bilinearKalmanCov_finOne _ k)
      have hκ_pos : 0 < (1 / 10 : ℝ) * (covk 0 0)⁻¹ := by positivity
      have hu_eq : u k = fun _ ↦ L * xhatk 0 + d := by
        ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
        dsimp only [u, xhatk, AM, BM, C₀M, C₁M, covWM, covZM, cov₀M]
        rw [ldsboControl_def, h_aff xhat₀, bilinearKalmanState_extendFinSeqZero_ldsboHistory]
      have huAlt_eq : uAltFn xhat₀ (ldsboHistory AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) k) =
          fun _ ↦ (L * xhatk 0 + d) -
            gradF ((1 / 10 : ℝ) * (covk 0 0)⁻¹) (xhatk 0) /
              lipM ((1 / 10 : ℝ) * (covk 0 0)⁻¹) := by
        ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
        dsimp only [uAltFn]
        rw [bilinearKalmanState_extendFinSeqZero_ldsboHistory,
          bilinearKalmanCov_extendFinSeqZero_ldsboHistory]
      change bellmanTwoStepObj AM BM C₀M C₁M QM QTM RM covWM covZM (k + 2) xhatk covk
          (uAltFn xhat₀ (ldsboHistory AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
            (μ_aff xhat₀) k)) <
        bellmanTwoStepObj AM BM C₀M C₁M QM QTM RM covWM covZM (k + 2) xhatk covk (u k)
      rw [hxhat_eq, hcov_eq, hu_eq, huAlt_eq,
        hBell_scalar_eq (xhatk 0) hcov_pos, hBell_scalar_eq (xhatk 0) hcov_pos]
      have hgrad := scalarTwoStepObj_gradStep_le (β := β) (xhat := xhatk 0) (u := L * xhatk 0 + d)
        hα hγ hκ_pos
      have hM_pos : 0 < lipM ((1 / 10 : ℝ) * (covk 0 0)⁻¹) := by dsimp only [lipM]; positivity
      have hpos_g : 0 < (gradF ((1 / 10 : ℝ) * (covk 0 0)⁻¹) (xhatk 0)) ^ 2 /
          (2 * lipM ((1 / 10 : ℝ) * (covk 0 0)⁻¹)) :=
        div_pos (sq_pos_iff.mpr hne) (by linarith)
      dsimp only [gradF, lipM] at hgrad hpos_g ⊢
      linarith
    exact expectedFiniteHorizonCost_tailLQGStagePolicy_lt_of_Bellman AM BM C₀M C₁M hCost hCov
      (fun _ ↦ xhat₀) hReal k hFin (huAlt_meas xhat₀) hUk_star_Lp hBell_le hBell_lt_pos
  -- Case split on whether some `μ_aff xhat₀` has a nonzero pre-`k` control with positive prob
  by_cases hCaseA : ∃ (xhat₀ : ℝ),
      ∃ hFin : IsFiniteCostPolicy AM BM C₀M C₁M QM QTM RM (k + 2)
        (canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
          (fun _ ↦ xhat₀) cov₀M covWM covZM)
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise (μ_aff xhat₀),
      ∃ t < k, 0 < canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
        (fun _ ↦ xhat₀) cov₀M covWM covZM
        {ω | ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
          (μ_aff xhat₀) t 0 ≠ 0}
  · obtain ⟨xhat₀, hFin, hex⟩ := hCaseA
    let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
      (fun _ ↦ xhat₀) cov₀M covWM covZM
    have hReal := isGaussianLDSBORealization_canonical (fun _ ↦ xhat₀) hCov
    obtain ⟨hμ_meas, _⟩ := (isFiniteCostPolicy_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hFin
    let S_nz : Finset ℕ := (Finset.range k).filter fun t ↦
      0 < P {ω | ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
        (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t 0 ≠ 0}
    have hS_ne : S_nz.Nonempty := by
      obtain ⟨t, htk, htpos⟩ := hex
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htk, htpos⟩⟩
    let t₀ := S_nz.max' hS_ne
    have ht₀_mem : t₀ ∈ S_nz := Finset.max'_mem S_nz hS_ne
    have ht₀_lt : t₀ < k := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1
    have ht₀_pos : 0 < P {ω | ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
        (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
        (μ_aff xhat₀) t₀ 0 ≠ 0} := (Finset.mem_filter.mp ht₀_mem).2
    have h_later_zero : ∀ s, t₀ < s → s < k →
        P {ω | ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
          (μ_aff xhat₀) s 0 ≠ 0} = 0 := by
      intro s hts hsk
      by_contra hne0
      have hs_pos : 0 < P {ω | ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
          (fun r ↦ canonicalProcessNoise r ω) (fun r ↦ canonicalMeasNoise r ω)
          (μ_aff xhat₀) s 0 ≠ 0} := pos_iff_ne_zero.mpr hne0
      have hs_mem : s ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsk, hs_pos⟩
      exact absurd (Finset.le_max' S_nz s hs_mem) (not_le_of_gt hts)
    let Ω_zero : Set (CanonicalGaussianShockSpace (Fin 1) (Fin 1)) :=
      {ω | ∀ s, t₀ < s → s < k → ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
        (fun r ↦ canonicalProcessNoise r ω) (fun r ↦ canonicalMeasNoise r ω)
        (μ_aff xhat₀) s 0 = 0}
    have hΩ_zero_ae : ∀ᵐ ω ∂P, ω ∈ Ω_zero := by
      have heq : Ω_zero = ⋂ s ∈ Finset.Ioo t₀ k,
          {ω | ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
            (fun r ↦ canonicalProcessNoise r ω) (fun r ↦ canonicalMeasNoise r ω)
            (μ_aff xhat₀) s 0 = 0} := by
        ext ω; simp [Ω_zero]
      rw [ae_iff]
      change P Ω_zeroᶜ = 0
      rw [heq, Set.compl_iInter₂]
      refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun s hs ↦ ?_
      have hs' := Finset.mem_Ioo.mp hs
      exact h_later_zero s hs'.1 hs'.2
    obtain ⟨F₀, hF₀_meas, hF₀_eq⟩ := exists_measurable_ldsboStep_factor AM BM C₀M C₁M hμ_meas t₀
    let HistArg := (Fin 1 → ℝ) × (Fin t₀ → (Fin 1 → ℝ) × (Fin 1 → ℝ))
    let u₀_fn (q : HistArg) : ℝ := μ_aff xhat₀ t₀ (F₀ q).1 0
    let x₀_fn (q : HistArg) : ℝ := (F₀ q).2 0
    let xh₀_fn (q : HistArg) : ℝ := bilinearKalmanState AM BM C₀M C₁M covWM covZM
      (fun _ ↦ xhat₀) cov₀M (extendFinSeqZero (F₀ q).1.1) (extendFinSeqZero (F₀ q).1.2) t₀ 0
    let c₀_fn (q : HistArg) : ℝ := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M
      (extendFinSeqZero (F₀ q).1.1) t₀ 0 0
    let covNext_fn (q : HistArg) : ℝ :=
      bilinearKalmanCovStep AM C₀M C₁M covWM covZM (finOneMat (c₀_fn q)) (fun _ ↦ u₀_fn q) 0 0 +
        ((k - (t₀ + 1) : ℕ) : ℝ)
    let gain_fn (q : HistArg) : ℝ :=
      bilinearKalmanGain AM C₀M C₁M covZM (finOneMat (c₀_fn q)) (fun _ ↦ u₀_fn q) 0 0
    let base_fn (q : HistArg) : ℝ :=
      xh₀_fn q + u₀_fn q - gain_fn q * (u₀_fn q * x₀_fn q - u₀_fn q * xh₀_fn q)
    let slope_fn (q : HistArg) : ℝ := -gain_fn q
    let feat (q : HistArg) : ℝ × ℝ × ℝ :=
      (base_fn q, slope_fn q, (1 / 10 : ℝ) * (covNext_fn q)⁻¹)
    have h_ext_t₀ : Measurable (fun h : InfoHistory (Fin 1) (Fin 1) t₀ ↦
        (extendFinSeqZero h.1, extendFinSeqZero h.2)) :=
      ((measurable_extendFinSeqZero t₀).comp measurable_fst).prodMk
        ((measurable_extendFinSeqZero t₀).comp measurable_snd)
    have hu₀_meas : Measurable u₀_fn :=
      (measurable_pi_apply 0).comp
        (((isMeasurableAdmissiblePolicy_iff _).mp hμ_meas t₀).comp (measurable_fst.comp hF₀_meas))
    have hx₀_meas : Measurable x₀_fn :=
      (measurable_pi_apply 0).comp (measurable_snd.comp hF₀_meas)
    have hxh₀_meas : Measurable xh₀_fn :=
      (measurable_pi_apply 0).comp
        ((measurable_bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M t₀).comp
          (h_ext_t₀.comp (measurable_fst.comp hF₀_meas)))
    have hc₀_meas : Measurable c₀_fn :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp
        ((measurable_bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M t₀).comp
          ((measurable_extendFinSeqZero t₀).comp
            (measurable_fst.comp (measurable_fst.comp hF₀_meas)))))
    have hcovStep_meas : Measurable (fun q : HistArg ↦
        bilinearKalmanCovStep AM C₀M C₁M covWM covZM (finOneMat (c₀_fn q))
          (fun _ ↦ u₀_fn q) 0 0) := by
      have heq : (fun q : HistArg ↦
          bilinearKalmanCovStep AM C₀M C₁M covWM covZM (finOneMat (c₀_fn q))
            (fun _ ↦ u₀_fn q) 0 0) = fun q ↦
          c₀_fn q + 1 - c₀_fn q * u₀_fn q * ((u₀_fn q) ^ 2 * c₀_fn q + 1 / 10)⁻¹ *
            (u₀_fn q * c₀_fn q) := by
        funext q
        exact bilinearKalmanCovStep_finOne_gh (c₀_fn q) (u₀_fn q)
      rw [heq]
      exact (hc₀_meas.add measurable_const).sub
        ((((hc₀_meas.mul hu₀_meas).mul (((hu₀_meas.pow_const 2).mul hc₀_meas).add
          measurable_const).inv)).mul (hu₀_meas.mul hc₀_meas))
    have hgain_eq_fn : ∀ q : HistArg,
        gain_fn q = -(c₀_fn q * u₀_fn q * ((u₀_fn q) ^ 2 * c₀_fn q + 1 / 10)⁻¹) := by
      intro q
      dsimp only [gain_fn]
      rw [bilinearKalmanGain_def, bilinearObsMatrix_finOne_gh]
      by_cases hden0 : (u₀_fn q) ^ 2 * c₀_fn q + 1 / 10 = 0
      · have hInn : finOneMat (u₀_fn q) * finOneMat (c₀_fn q) * (finOneMat (u₀_fn q))ᵀ +
            covZM = 0 := by
          ext i j
          have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi; subst hj
          simp [finOneMat_apply, Matrix.mul_apply, covZM]; linarith
        rw [hInn, Matrix.inv_zero, hden0, inv_zero]
        simp [AM, finOneMat_apply, Matrix.mul_apply]
      · have hInn : finOneMat (u₀_fn q) * finOneMat (c₀_fn q) * (finOneMat (u₀_fn q))ᵀ +
            covZM = finOneMat ((u₀_fn q) ^ 2 * c₀_fn q + 1 / 10) := by
          ext i j
          have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi; subst hj
          simp [finOneMat_apply, Matrix.mul_apply, covZM]; ring
        rw [hInn, inv_finOneMat_gh hden0]
        simp [AM, finOneMat_apply, Matrix.mul_apply]
    have hgain_meas : Measurable gain_fn := by
      have heq_g : gain_fn = fun q ↦
          -(c₀_fn q * u₀_fn q * ((u₀_fn q) ^ 2 * c₀_fn q + 1 / 10)⁻¹) := funext hgain_eq_fn
      rw [heq_g]
      exact ((hc₀_meas.mul hu₀_meas).mul (((hu₀_meas.pow_const 2).mul hc₀_meas).add
        measurable_const).inv).neg
    have hfeat_meas : Measurable feat :=
      ((hxh₀_meas.add hu₀_meas).sub
          (hgain_meas.mul ((hu₀_meas.mul hx₀_meas).sub (hu₀_meas.mul hxh₀_meas)))).prodMk
        (hgain_meas.neg.prodMk
          (measurable_const.mul (hcovStep_meas.add measurable_const).inv))
    let H_lt : CanonicalGaussianShockSpace (Fin 1) (Fin 1) → HistArg := fun ω ↦
      (canonicalInitialState ω, fun r : Fin t₀ ↦
        (canonicalProcessNoise r ω, canonicalMeasNoise r ω))
    have hH_lt_meas : Measurable H_lt :=
      hReal.measurable_x₀.prodMk (measurable_pi_iff.mpr fun r ↦
        (hReal.measurable_w r).prodMk (hReal.measurable_z r))
    have hind_feat : (feat ∘ H_lt) ⟂ᵢ[P] (fun ω ↦ canonicalMeasNoise t₀ ω 0) := by
      have heq : (fun ω ↦ canonicalMeasNoise t₀ ω 0) =
          (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0) ∘
            fun ω ↦ (canonicalProcessNoise t₀ ω, canonicalMeasNoise t₀ ω) := rfl
      rw [heq]
      exact (hReal.indepFun_noise_history t₀).symm.comp hfeat_meas
        ((measurable_pi_apply 0).comp measurable_snd)
    have hfeat_on_zero : ∀ ω ∈ Ω_zero,
        let u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
        let y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
        let xhatk := bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M u y k 0
        let covk := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k 0 0
        xhatk = (feat (H_lt ω)).1 + (feat (H_lt ω)).2.1 * canonicalMeasNoise t₀ ω 0 ∧
          (1 / 10 : ℝ) * covk⁻¹ = (feat (H_lt ω)).2.2 := by
      intro ω hω u y xhatk covk
      have hk_split : k = (t₀ + 1) + (k - (t₀ + 1)) := by omega
      have h_tail := kalman_zero_tail_finOne xhat₀ u y (t₀ + 1) (k - (t₀ + 1))
        fun s hs1 hs2 ↦ hω s (by omega) (by omega)
      rw [← hk_split] at h_tail
      have hH_eq : ldsboHistory AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
          (μ_aff xhat₀) t₀ = (F₀ (H_lt ω)).1 := by
        rw [ldsboHistory_def, hF₀_eq]
      have hX_eq : ldsboState AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
          (μ_aff xhat₀) t₀ 0 = x₀_fn (H_lt ω) := by
        rw [ldsboState_def, hF₀_eq]
      have hU_eq : u t₀ = fun _ ↦ u₀_fn (H_lt ω) := by
        ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
        dsimp only [u, u₀_fn]; rw [ldsboControl_def, hH_eq]
      have hxhat0_eq : bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M
          u y t₀ = fun _ ↦ xh₀_fn (H_lt ω) := by
        ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
        dsimp only [u, y, xh₀_fn]
        rw [← bilinearKalmanState_extendFinSeqZero_ldsboHistory, hH_eq]
      have hcov0_eq : bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u t₀ =
          finOneMat (c₀_fn (H_lt ω)) := by
        ext i j
        have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi; subst hj
        dsimp only [u, c₀_fn]
        rw [← bilinearKalmanCov_extendFinSeqZero_ldsboHistory, hH_eq]
        simp [finOneMat_apply]
      have hy_eq : y t₀ = fun _ ↦ u₀_fn (H_lt ω) * x₀_fn (H_lt ω) +
          canonicalMeasNoise t₀ ω 0 := by
        ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
        dsimp only [y]
        rw [ldsboOutput_def]
        rw [show ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
            (μ_aff xhat₀) t₀ = u t₀ from rfl, hU_eq, bilinearObsMatrix_finOne_gh]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, finOneMat_apply]
        rw [hX_eq]
      constructor
      · dsimp only [xhatk, AM, BM, C₀M, C₁M, covWM, covZM, cov₀M]
        dsimp only [AM, BM, C₀M, C₁M, covWM, covZM, cov₀M] at hxhat0_eq hcov0_eq hU_eq hy_eq
        rw [h_tail.2, bilinearKalmanState_succ, bilinearKalmanStateStep_def, hxhat0_eq,
          hcov0_eq, hU_eq, hy_eq, bilinearObsMatrix_finOne_gh]
        dsimp only [feat, base_fn, slope_fn, gain_fn]
        dsimp only [AM, C₀M, C₁M, covZM]
        simp [Matrix.mulVec, dotProduct, finOneMat_apply]
        ring
      · dsimp only [covk, AM, C₀M, C₁M, covWM, covZM, cov₀M]
        dsimp only [AM, C₀M, C₁M, covWM, covZM, cov₀M] at hcov0_eq hU_eq
        rw [h_tail.1, bilinearKalmanCov_succ, hcov0_eq, hU_eq]
    have hSlope_nz : ∀ ω,
        ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
          (μ_aff xhat₀) t₀ 0 ≠ 0 →
        (feat (H_lt ω)).2.1 ≠ 0 ∧ 0 < (feat (H_lt ω)).2.2 := by
      intro ω hu0
      have hH_eq : ldsboHistory AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
          (μ_aff xhat₀) t₀ = (F₀ (H_lt ω)).1 := by
        rw [ldsboHistory_def, hF₀_eq]
      have hu0' : u₀_fn (H_lt ω) ≠ 0 := by
        rw [ldsboControl_def] at hu0
        dsimp only [u₀_fn]; rw [← hH_eq]; exact hu0
      have hc₀_pos : 0 < c₀_fn (H_lt ω) := by
        have heq : c₀_fn (H_lt ω) = bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M
            (fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
              (μ_aff xhat₀) t) t₀ 0 0 := by
          dsimp only [c₀_fn]
          rw [← hH_eq, bilinearKalmanCov_extendFinSeqZero_ldsboHistory]
        rw [heq]; exact lt_of_lt_of_le zero_lt_one (one_le_bilinearKalmanCov_finOne _ t₀)
      have hcovStep_ge : 1 ≤ bilinearKalmanCovStep AM C₀M C₁M covWM covZM
          (finOneMat (c₀_fn (H_lt ω))) (fun _ ↦ u₀_fn (H_lt ω)) 0 0 := by
        dsimp only [AM, C₀M, C₁M, covWM, covZM]
        rw [bilinearKalmanCovStep_finOne_gh]
        have hden_pos : 0 < (u₀_fn (H_lt ω)) ^ 2 * c₀_fn (H_lt ω) + 1 / 10 := by positivity
        have halg : c₀_fn (H_lt ω) + 1 -
            c₀_fn (H_lt ω) * u₀_fn (H_lt ω) *
              ((u₀_fn (H_lt ω)) ^ 2 * c₀_fn (H_lt ω) + 1 / 10)⁻¹ *
              (u₀_fn (H_lt ω) * c₀_fn (H_lt ω)) =
            1 + (c₀_fn (H_lt ω) * (1 / 10)) /
              ((u₀_fn (H_lt ω)) ^ 2 * c₀_fn (H_lt ω) + 1 / 10) := by
          have hne := ne_of_gt hden_pos
          field_simp [hne]; ring
        rw [halg]
        exact le_add_of_nonneg_right (div_nonneg (by positivity) hden_pos.le)
      constructor
      · dsimp only [feat, slope_fn]
        rw [hgain_eq_fn, neg_neg]
        have hden_pos : 0 < (u₀_fn (H_lt ω)) ^ 2 * c₀_fn (H_lt ω) + 1 / 10 := by positivity
        exact mul_ne_zero (mul_ne_zero (ne_of_gt hc₀_pos) hu0') (inv_ne_zero (ne_of_gt hden_pos))
      · dsimp only [feat, covNext_fn]
        have hpos_cov : 0 < bilinearKalmanCovStep AM C₀M C₁M covWM covZM
            (finOneMat (c₀_fn (H_lt ω))) (fun _ ↦ u₀_fn (H_lt ω)) 0 0 +
            ((k - (t₀ + 1) : ℕ) : ℝ) := by positivity
        exact mul_pos (by norm_num) (inv_pos.mpr hpos_cov)
    let S_g : Set ((ℝ × ℝ × ℝ) × ℝ) :=
      {p | gradF p.1.2.2 (p.1.1 + p.1.2.1 * p.2) ≠ 0}
    have hS_g_meas : MeasurableSet S_g := by
      have hm : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
          gradF p.1.2.2 (p.1.1 + p.1.2.1 * p.2)) := by
        dsimp only [gradF]
        have hx : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.1 + p.1.2.1 * p.2) :=
          (measurable_fst.comp measurable_fst).add
            (((measurable_fst.comp (measurable_snd.comp measurable_fst))).mul measurable_snd)
        have hκ : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.2) :=
          measurable_snd.comp (measurable_snd.comp measurable_fst)
        have hu : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
            L * (p.1.1 + p.1.2.1 * p.2) + d) := (measurable_const.mul hx).add measurable_const
        exact ((measurable_const.mul hu).add (measurable_const.mul hx)).sub
          ((measurable_const.mul hu).div (((hu.pow_const 2).add hκ).pow_const 2))
      exact hm (measurableSet_singleton 0) |>.compl
    have hS_g_pos : 0 < P {ω | (feat (H_lt ω), canonicalMeasNoise t₀ ω 0) ∈ S_g} := by
      have hmap : P.map (fun ω ↦ (feat (H_lt ω), canonicalMeasNoise t₀ ω 0)) =
          (P.map (feat ∘ H_lt)).prod (P.map (fun ω ↦ canonicalMeasNoise t₀ ω 0)) :=
        (indepFun_iff_map_prod_eq_prod_map_map
          (hfeat_meas.comp hH_lt_meas).aemeasurable
          ((measurable_pi_apply 0).comp (hReal.measurable_z t₀)).aemeasurable).mp hind_feat
      have h_lhs : P {ω | (feat (H_lt ω), canonicalMeasNoise t₀ ω 0) ∈ S_g} =
          (P.map (fun ω ↦ (feat (H_lt ω), canonicalMeasNoise t₀ ω 0))) S_g :=
        (Measure.map_apply ((hfeat_meas.comp hH_lt_meas).prodMk
          ((measurable_pi_apply 0).comp (hReal.measurable_z t₀))) hS_g_meas).symm
      rw [h_lhs, hmap, Measure.prod_apply hS_g_meas]
      set ν₁ := P.map (feat ∘ H_lt)
      set ν₂ := P.map (fun ω ↦ canonicalMeasNoise t₀ ω 0)
      have hν₁_pos : 0 < ν₁ {q | q.2.1 ≠ 0 ∧ 0 < q.2.2} := by
        have hsub : {ω | ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
            (μ_aff xhat₀) t₀ 0 ≠ 0} ⊆
            (feat ∘ H_lt) ⁻¹' {q | q.2.1 ≠ 0 ∧ 0 < q.2.2} := fun ω hω ↦ hSlope_nz ω hω
        have hqm : MeasurableSet ({q : ℝ × ℝ × ℝ | q.2.1 ≠ 0 ∧ 0 < q.2.2}) :=
          ((measurable_fst.comp measurable_snd) (measurableSet_singleton 0) |>.compl).inter
            ((measurable_snd.comp measurable_snd) measurableSet_Ioi)
        rw [Measure.map_apply (hfeat_meas.comp hH_lt_meas) hqm]
        exact lt_of_lt_of_le ht₀_pos (measure_mono hsub)
      have hslice_pos : ∀ q ∈ ({q : ℝ × ℝ × ℝ | q.2.1 ≠ 0 ∧ 0 < q.2.2}),
          ν₂ (Prod.mk q ⁻¹' S_g) ≠ 0 := by
        rintro ⟨b, s, κ⟩ ⟨hs, hκ⟩
        dsimp only at hs hκ
        have hnot :=
          affine_policy_stationary_poly_contradiction (C₀ := 0) hα hβ hγ hκ one_ne_zero L d
        push Not at hnot
        obtain ⟨xh_bad, hxh_bad⟩ := hnot
        have hgrad_bad : gradF κ xh_bad ≠ 0 := by
          intro hg0
          dsimp only [gradF] at hg0
          have hiff := (hasDerivAt_scalarTwoStepObj_eq_zero_iff α β γ hκ one_ne_zero 0 xh_bad
            (L * xh_bad + d)).mp
          simp only [zero_add, one_mul, mul_one] at hiff
          exact hxh_bad (hiff hg0)
        let U : Set ℝ := {z : ℝ | gradF κ (b + s * z) ≠ 0}
        have hU_eq : Prod.mk (b, s, κ) ⁻¹' S_g = U := rfl
        have hU_ne : U.Nonempty := ⟨(xh_bad - b) / s, by
          dsimp only [U, Set.mem_ofPred_eq]
          rw [mul_div_cancel₀ _ hs, add_sub_cancel]; exact hgrad_bad⟩
        have hU_open : IsOpen U := by
          have hcont : Continuous (fun z : ℝ ↦ gradF κ (b + s * z)) := by
            dsimp only [gradF]
            have hx : Continuous fun z : ℝ ↦ b + s * z := continuous_const.add
              (continuous_const.mul continuous_id)
            have hu : Continuous fun z : ℝ ↦ L * (b + s * z) + d :=
              (continuous_const.mul hx).add continuous_const
            refine ((continuous_const.mul hu).add (continuous_const.mul hx)).sub
              ((continuous_const.mul hu).div (((hu.pow 2).add continuous_const).pow 2) fun z ↦ ?_)
            exact ne_of_gt (pow_pos (by positivity) 2)
          exact isOpen_ne_fun hcont continuous_const
        rw [hU_eq]
        intro h0
        have hvol0 := (gaussian_volume_ac_measNoise xhat₀ t₀) h0
        exact absurd hvol0 (ne_of_gt (hU_open.measure_pos volume hU_ne))
      rw [pos_iff_ne_zero]
      intro hint0
      have hae0 := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_g_meas)).mp hint0
      have hnull : ν₁ {q | ν₂ (Prod.mk q ⁻¹' S_g) ≠ 0} = 0 := ae_iff.mp hae0
      have hsub : ({q : ℝ × ℝ × ℝ | q.2.1 ≠ 0 ∧ 0 < q.2.2}) ⊆
          {q | ν₂ (Prod.mk q ⁻¹' S_g) ≠ 0} := hslice_pos
      exact absurd (measure_mono_null hsub hnull) (ne_of_gt hν₁_pos)
    have hgrad_pos : 0 < P {ω |
        let u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
        let y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
        let xhatk := bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M u y k 0
        let covk := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k 0 0
        gradF ((1 / 10 : ℝ) * covk⁻¹) xhatk ≠ 0} := by
      have h_ae_sub : {ω | (feat (H_lt ω), canonicalMeasNoise t₀ ω 0) ∈ S_g} ∩ Ω_zero ⊆
          {ω |
            let u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
            let y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
            let xhatk := bilinearKalmanState AM BM C₀M C₁M covWM covZM
              (fun _ ↦ xhat₀) cov₀M u y k 0
            let covk := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k 0 0
            gradF ((1 / 10 : ℝ) * covk⁻¹) xhatk ≠ 0} := by
        rintro ω ⟨hSg, hω⟩
        obtain ⟨h1, h2⟩ := hfeat_on_zero ω hω
        dsimp only [Set.mem_ofPred_eq, S_g] at hSg ⊢
        rw [h1, h2]; exact hSg
      have hinter_pos :
          0 < P ({ω | (feat (H_lt ω), canonicalMeasNoise t₀ ω 0) ∈ S_g} ∩ Ω_zero) := by
        have hnull : P Ω_zeroᶜ = 0 := ae_iff.mp hΩ_zero_ae
        have heq : {ω | (feat (H_lt ω), canonicalMeasNoise t₀ ω 0) ∈ S_g} ∩ Ω_zero =
            {ω | (feat (H_lt ω), canonicalMeasNoise t₀ ω 0) ∈ S_g} \ Ω_zeroᶜ := by
          ext ω; simp
        rw [heq, measure_sdiff_null hnull]
        exact hS_g_pos
      exact lt_of_lt_of_le hinter_pos (measure_mono h_ae_sub)
    obtain ⟨hFin_star, hlt⟩ := hImp_from_pos xhat₀ hFin hgrad_pos
    exact ⟨xhat₀, _, hFin_star, fun _ ↦ hlt⟩
  · push Not at hCaseA
    let κ₀ : ℝ := (1 / 10 : ℝ) * ((1 + (k : ℝ))⁻¹)
    have hκ₀ : 0 < κ₀ := by positivity
    have hnot :=
      affine_policy_stationary_poly_contradiction (C₀ := 0) hα hβ hγ hκ₀ one_ne_zero L d
    push Not at hnot
    obtain ⟨xhat₀, hxh⟩ := hnot
    have hgrad_nz : gradF κ₀ xhat₀ ≠ 0 := by
      intro hg0
      dsimp only [gradF] at hg0
      have hiff := (hasDerivAt_scalarTwoStepObj_eq_zero_iff α β γ hκ₀ one_ne_zero 0 xhat₀
        (L * xhat₀ + d)).mp
      simp only [zero_add, one_mul, mul_one] at hiff
      exact hxh (hiff hg0)
    let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
      (fun _ ↦ xhat₀) cov₀M covWM covZM
    have hReal := isGaussianLDSBORealization_canonical (fun _ ↦ xhat₀) hCov
    by_cases hFin : IsFiniteCostPolicy AM BM C₀M C₁M QM QTM RM (k + 2) P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise (μ_aff xhat₀)
    · have hzero := hCaseA xhat₀ hFin
      let Ω_zero : Set (CanonicalGaussianShockSpace (Fin 1) (Fin 1)) :=
        {ω | ∀ t, 0 ≤ t → t < k → ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
          (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
          (μ_aff xhat₀) t 0 = 0}
      have hΩ_zero_ae : ∀ᵐ ω ∂P, ω ∈ Ω_zero := by
        have heq : Ω_zero = ⋂ t ∈ Finset.range k,
            {ω | ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
              (μ_aff xhat₀) t 0 = 0} := by
          ext ω; simp [Ω_zero]
        rw [ae_iff]
        change P Ω_zeroᶜ = 0
        rw [heq, Set.compl_iInter₂]
        refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun t ht ↦ ?_
        exact le_antisymm (hzero t (Finset.mem_range.mp ht)) zero_le
      have h_ae_grad : ∀ᵐ ω ∂P,
          let u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
          let y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
          let xhatk := bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M u y k 0
          let covk := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k 0 0
          gradF ((1 / 10 : ℝ) * covk⁻¹) xhatk ≠ 0 := by
        refine hΩ_zero_ae.mono fun ω hω ↦ ?_
        have htail := kalman_zero_tail_finOne xhat₀
          (fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t)
          (fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t)
          0 k fun s hs1 hs2 ↦ hω s hs1 (by omega)
        rw [zero_add] at htail
        have hcovk : bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M
            (fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
              (μ_aff xhat₀) t) k 0 0 = 1 + (k : ℝ) := by
          dsimp only [AM, C₀M, C₁M, covWM, covZM, cov₀M]
          rw [htail.1, bilinearKalmanCov_zero, finOneMat_apply]
        have hxhatk : bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M
            (fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
              (μ_aff xhat₀) t)
            (fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
              (μ_aff xhat₀) t) k 0 = xhat₀ := by
          dsimp only [AM, BM, C₀M, C₁M, covWM, covZM, cov₀M]
          rw [htail.2, bilinearKalmanState_zero]
        dsimp only
        rw [hcovk, hxhatk]
        exact hgrad_nz
      have hgrad_pos : 0 < P {ω |
          let u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
          let y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
            (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) (μ_aff xhat₀) t
          let xhatk := bilinearKalmanState AM BM C₀M C₁M covWM covZM (fun _ ↦ xhat₀) cov₀M u y k 0
          let covk := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k 0 0
          gradF ((1 / 10 : ℝ) * covk⁻¹) xhatk ≠ 0} := by
        by_contra hle
        have h0 : P {ω |
            let u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
              (μ_aff xhat₀) t
            let y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
              (μ_aff xhat₀) t
            let xhatk := bilinearKalmanState AM BM C₀M C₁M covWM covZM
              (fun _ ↦ xhat₀) cov₀M u y k 0
            let covk := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k 0 0
            gradF ((1 / 10 : ℝ) * covk⁻¹) xhatk ≠ 0} = 0 :=
          le_antisymm (not_lt.mp hle) zero_le
        have huniv : P Set.univ = 0 := by
          rw [← Set.union_compl_self {ω |
            let u := fun t ↦ ldsboControl AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
              (μ_aff xhat₀) t
            let y := fun t ↦ ldsboOutput AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
              (μ_aff xhat₀) t
            let xhatk := bilinearKalmanState AM BM C₀M C₁M covWM covZM
              (fun _ ↦ xhat₀) cov₀M u y k 0
            let covk := bilinearKalmanCov AM C₀M C₁M covWM covZM cov₀M u k 0 0
            gradF ((1 / 10 : ℝ) * covk⁻¹) xhatk ≠ 0}]
          exact measure_union_null h0 (ae_iff.mp h_ae_grad)
        simp at huniv
      obtain ⟨hFin_star, hlt⟩ := hImp_from_pos xhat₀ hFin hgrad_pos
      exact ⟨xhat₀, _, hFin_star, fun _ ↦ hlt⟩
    · -- Any finite-cost policy works when `μ_aff xhat₀` is not finite-cost; use `0`-policy!
      let μ0 : AdmissiblePolicy (Fin 1) (Fin 1) := fun _ _ ↦ 0
      have hFin_0 : IsFiniteCostPolicy AM BM C₀M C₁M QM QTM RM (k + 2) P
          canonicalInitialState canonicalProcessNoise canonicalMeasNoise μ0 := by
        have hμ0_meas : IsMeasurableAdmissiblePolicy μ0 :=
          (isMeasurableAdmissiblePolicy_iff μ0).mpr fun _ ↦ measurable_const
        have hXk_Lp : ∀ t : ℕ, ∀ i : Fin 1, MemLp (fun ω ↦
            ldsboState AM BM C₀M C₁M (canonicalInitialState ω)
              (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) μ0 t i)
            2 P := by
          intro t
          induction t with
          | zero => intro i; simpa [ldsboState_zero] using hReal.memLp_x₀ i
          | succ t ih =>
            intro i; have hi : i = 0 := Fin.eq_zero i; subst hi
            have heq : (fun ω ↦ ldsboState AM BM C₀M C₁M (canonicalInitialState ω)
                (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω)
                μ0 (t + 1) 0) = fun ω ↦
                ldsboState AM BM C₀M C₁M (canonicalInitialState ω)
                  (fun s ↦ canonicalProcessNoise s ω) (fun s ↦ canonicalMeasNoise s ω) μ0 t 0 +
                  canonicalProcessNoise t ω 0 := by
              funext ω; rw [ldsboState_succ]
              simp [μ0, ldsboControl_def, AM, Matrix.mulVec, dotProduct]
            rw [heq]; exact (ih 0).add (hReal.memLp_w t 0)
        refine (isFiniteCostPolicy_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hμ0_meas, ?_⟩
        simp only [finiteHorizonQuadraticCost_def]
        refine (integrable_quad_of_memLp_gh QTM (hXk_Lp (k + 2))).add
          (integrable_finsetSum (Finset.range (k + 2)) fun t _ ↦ ?_)
        have hU0_Lp : ∀ j : Fin 1, MemLp (fun ω ↦ ldsboControl AM BM C₀M C₁M
            (canonicalInitialState ω) (fun s ↦ canonicalProcessNoise s ω)
            (fun s ↦ canonicalMeasNoise s ω) μ0 t j) 2 P := fun j ↦ by
          simp [μ0, ldsboControl_def]
        exact (integrable_quad_of_memLp_gh QM (hXk_Lp t)).add
          (integrable_quad_of_memLp_gh RM hU0_Lp)
      exact ⟨xhat₀, μ0, hFin_0, fun hFin' ↦ absurd hFin' hFin⟩

/-- **Theorem 1** (`newfile.tex:1337-1339`), specialized to the separation-principle LQG
controller `lqgAdmissiblePolicy`: for every finite horizon $T \ge 2$ on the $1 \times 1$
$\mathrm{LDS\text{-}BO}$ realized on `CanonicalGaussianShockSpace`, `lqgAdmissiblePolicy` is
strictly suboptimal for Eq. `(2.2)` (`newfile.tex:1254-1259`). -/
theorem expectedFiniteHorizonCost_lqg_suboptimal_theorem1 {T : ℕ} (hT : 2 ≤ T) :
    let AM := finOneMat 1; let BM := finOneMat 1; let C₀M := finOneMat 0
    let C₁M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ finOneMat 1
    let QM := finOneMat 1; let QTM := finOneMat 1; let RM := finOneMat 1
    let covWM := finOneMat 1; let covZM := finOneMat (1 / 10 : ℝ); let cov₀M := finOneMat 1
    ∃ xhat₀ : ℝ,
      let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
        (fun _ ↦ xhat₀) cov₀M covWM covZM
      ¬ IsOptimalAdmissiblePolicy AM BM C₀M C₁M QM QTM RM T P
          canonicalInitialState canonicalProcessNoise canonicalMeasNoise
          (lqgAdmissiblePolicy AM BM C₀M C₁M QM QTM RM covWM covZM (fun _ ↦ xhat₀) cov₀M T) := by
  intro AM BM C₀M C₁M QM QTM RM covWM covZM cov₀M
  let L := lqgGain AM BM QM QTM RM T (T - 2) 0 0
  obtain ⟨xhat₀, μstar, hFin_star, hlt⟩ :=
    expectedFiniteHorizonCost_theorem1_suboptimal hT
      (fun xhat₀ ↦ lqgAdmissiblePolicy AM BM C₀M C₁M QM QTM RM covWM covZM (fun _ ↦ xhat₀) cov₀M T)
      L 0 (fun xhat₀ h ↦ by
        dsimp only [AM, BM, C₀M, C₁M, QM, QTM, RM, covWM, covZM, cov₀M, L]
        rw [lqgAdmissiblePolicy_def, lqgPolicyInput_def]
        simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, add_zero])
  refine ⟨xhat₀, fun hOpt ↦ ?_⟩
  obtain ⟨hFin_lqg, hmin_lqg⟩ := (isOptimalAdmissiblePolicy_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hOpt
  exact not_lt_of_ge (hmin_lqg μstar hFin_star) (hlt hFin_lqg)

end GeneralTheorem1

end Papers.arxiv_2504_11555
