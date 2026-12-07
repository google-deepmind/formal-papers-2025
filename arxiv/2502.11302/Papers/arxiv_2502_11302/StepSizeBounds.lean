module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11302.BoundedSteps

/-!
# Step-Size Lower Bounds and Shifted Lyapunov Contradiction (`arXiv:2502.11302v1`)

Formalizes the sufficient Armijo step-size thresholds `\hat{α}_k` and `\bar{α}_k`, the error
conditions for sufficient decrease, the backtracking step-size lower bound `α_k ≥ αThresh / 2`,
and the shifted Lyapunov contradiction argument along non-terminating runs.

## Main declarations

- Step-size thresholds and error conditions: `hatAlphaSeq`, `errCondZero`, `barAlphaSeq`,
  `errCondRhoOne`.
- Sufficient Armijo intervals: `lb_on_alpha_hat_of_lipschitz`,
  `exists_dec_phi_delta_m_and_lb_on_alpha`, `lb_on_alpha_bar_of_bounds`,
  `lb_on_alpha_bar_of_lipschitz`, `lb_on_alpha_bar`.
- Backtracking & Lyapunov contradiction: `alphaSeq_ge_half_of_armijo`,
  `trueMerit_step_le_of_armijo`, `false_of_trueMerit_step_drop`.

## Source correspondence

* `body.tex` (`arXiv:2502.11302v1`), `body.tex:918-982, 1003-1028`:
  `Lemma 4.21` (`(45)`, `(46)`,
  `(47)`, `(48)`, `(49)`) and the
  merit-function telescoping contradiction in the proof of `Theorem 1`.

## Formalization notes

* Trial-segment containment (`body.tex:919`, `README.md#formalization-notes`): requires explicit
  `TrialSegInDomain`
  so that line-search trial segments `x_k + [0, α_k^{max}] d_k^x` remain inside `X`.
* Merit-parameter discrepancy constant (`body.tex:933`, `README.md#formalization-notes`): uses
  `emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup` in `errCondRhoOne` and `lb_on_alpha_bar`.
* Generalizes away unused `AssumptionBounded`/`AssumptionSBounded` in `lb_on_alpha_hat_of_lipschitz`
  and unused `AssumptionNoiseLevel` in `lb_on_alpha_bar`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 1. Norm and Quadratic Step Helpers -/

section Helpers

/-- Square-root upper bound `‖dBar‖ ≤ (√xiD)⁻¹ √dm` from `xiD * ‖dBar‖^2 ≤ dm` for `0 < xiD`. -/
theorem dBar_norm_le_inv_sqrt_mul_sqrt {E : Type*} [NormedAddCommGroup E] {dBar : E}
    {xiD dm : ℝ} (hxiD : 0 < xiD) (h : xiD * ‖dBar‖ ^ 2 ≤ dm) :
    ‖dBar‖ ≤ (Real.sqrt xiD)⁻¹ * Real.sqrt dm := by
  have hdm : 0 ≤ dm := (mul_nonneg hxiD.le (sq_nonneg _)).trans h
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt hxiD.le, Real.sq_sqrt hdm, inv_mul_eq_div]
  exact (le_div_iff₀' hxiD).mpr h

/-- Parallelogram bound `‖d‖^2 ≤ 2 (‖dBar‖^2 + epsD^2)` whenever `‖dBar - d‖ ≤ epsD`. -/
theorem norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (d dBar : E)
    {epsD : ℝ} (hd : ‖dBar - d‖ ≤ epsD) :
    ‖d‖ ^ 2 ≤ 2 * (‖dBar‖ ^ 2 + epsD ^ 2) := by
  have hepsD : 0 ≤ epsD := (norm_nonneg _).trans hd
  have htri : ‖d‖ ≤ ‖dBar‖ + epsD := by
    have h := norm_sub_le dBar (dBar - d)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add le_rfl hd)
  nlinarith [sq_nonneg (‖dBar‖ - epsD), norm_nonneg d, norm_nonneg dBar, hepsD]

end Helpers

/-! ### 2. Step-Size Thresholds and Sufficient Armijo Intervals -/

section StepSizeBounds

variable {n q : ℕ}

/-- Explicit Armijo step-size threshold `\hat{α}_k` in terms of true model reduction and the noisy
search direction norm `‖d̄_k + ε_k^d‖^2`. -/
def hatAlphaSeq (P : NlpProblem n q) (μ Lg LJ : ℝ) (p : AlgoParams)
    (zSeq dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq alphaMaxSeq tauBarSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  min
    ((1 - p.etaPhi) *
        modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) /
      (2 * xiTwo Lg LJ μ p.etaS (tauSeq k) * ‖dBarSeq k + epskd dSeq dBarSeq k‖ ^ 2))
    (alphaMaxSeq k)

theorem hatAlphaSeq_def (P : NlpProblem n q) (μ Lg LJ : ℝ) (p : AlgoParams)
    (zSeq dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq alphaMaxSeq tauBarSeq : ℕ → ℝ) (k : ℕ) :
    hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k =
      min
        ((1 - p.etaPhi) *
            modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
              (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) /
          (2 * xiTwo Lg LJ μ p.etaS (tauSeq k) * ‖dBarSeq k + epskd dSeq dBarSeq k‖ ^ 2))
        (alphaMaxSeq k) := by rfl

/-- Iteration-wise model-reduction error inequality ensuring Armijo acceptance up to
`hatAlphaSeq`. -/
@[expose] def errCondZero (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ) (p : AlgoParams)
    (zSeq dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ)
    (k : ℕ) : Prop :=
  p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
      (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k ≤
    (1 / 2 : ℝ) * (1 - p.etaPhi) *
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)

theorem errCondZero_def (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ) (p : AlgoParams)
    (zSeq dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ)
    (k : ℕ) :
    errCondZero P O μ p zSeq dSeq dBarSeq tauSeq tauBarSeq k ↔
      p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
          (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k ≤
        (1 / 2 : ℝ) * (1 - p.etaPhi) *
          modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
            (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) := by rfl

/-- Explicit Armijo step-size threshold `\bar{α}_k` expressed via uniform step-coercivity and
step-error constants `(xiD, epsD)`. -/
def barAlphaSeq (P : NlpProblem n q) (μ Lg LJ xiD epsD : ℝ) (p : AlgoParams)
    (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq alphaMaxSeq tauBarSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
    (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
  min
    ((1 - p.etaPhi) * xiD * dm /
      (4 * xiTwo Lg LJ μ p.etaS (tauSeq k) * (dm + xiD * epsD ^ 2)))
    (alphaMaxSeq k)

theorem barAlphaSeq_def (P : NlpProblem n q) (μ Lg LJ xiD epsD : ℝ) (p : AlgoParams)
    (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq alphaMaxSeq tauBarSeq : ℕ → ℝ) (k : ℕ) :
    barAlphaSeq P μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k =
      let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
      min
        ((1 - p.etaPhi) * xiD * dm /
          (4 * xiTwo Lg LJ μ p.etaS (tauSeq k) * (dm + xiD * epsD ^ 2)))
        (alphaMaxSeq k) := by rfl

/-- Uniform-bound error condition ensuring Armijo acceptance up to `barAlphaSeq`. -/
@[expose] def errCondRhoOne (P : NlpProblem n q) (ε : NoiseBounds) (μ xiD epsD gSup JSup : ℝ)
    (p : AlgoParams) (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq tauBarSeq : ℕ → ℝ) (k : ℕ) : Prop :=
  let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
    (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
  (p.etaPhi * emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
      (1 - p.etaPhi) * emTwoOneFormula (tauSeq 0) gSup JSup epsD) +
    (Real.sqrt xiD)⁻¹ * (p.etaPhi * emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ +
      (1 - p.etaPhi) * emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup) * Real.sqrt dm ≤
    (1 / 2 : ℝ) * (1 - p.etaPhi) * dm

theorem errCondRhoOne_def (P : NlpProblem n q) (ε : NoiseBounds) (μ xiD epsD gSup JSup : ℝ)
    (p : AlgoParams) (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq tauBarSeq : ℕ → ℝ) (k : ℕ) :
    errCondRhoOne P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k ↔
      let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
      (p.etaPhi * emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
          (1 - p.etaPhi) * emTwoOneFormula (tauSeq 0) gSup JSup epsD) +
        (Real.sqrt xiD)⁻¹ * (p.etaPhi * emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ +
          (1 - p.etaPhi) * emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup) * Real.sqrt dm ≤
        (1 / 2 : ℝ) * (1 - p.etaPhi) * dm := by rfl

section RunStepSize

variable {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams} {μ : ℝ}
  {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)}
  {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ} {Lg LJ : ℝ}

/-- The relaxed Armijo condition holds trivially at `α = 0` along any `IsAlgoRun`. -/
theorem armijo_zero (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) 0 (zSeq k) (dSeq k) := by
  rw [satisfiesArmijo_def]
  simp only [zero_smul, add_zero, mul_zero]
  have hε := hRun.noise_pos
  have hpos := mul_nonneg (by linarith [hRun.params_inRange.zeta_pos] : (0 : ℝ) ≤ 2 + p.zeta)
    (add_nonneg (mul_nonneg (hRun.tauSeq_nonneg k) hε.1.le) hε.2.2.1.le)
  linarith only [hpos]

private lemma true_step_merit_bridge (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq) {k : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioc 0 (alphaMaxSeq k)) :
    O.merit μ (tauSeq k) (zSeq k + α • unscaleDir (primalS (zSeq k)) (dSeq k)) -
        O.merit μ (tauSeq k) (zSeq k) ≤
      P.trueMerit μ (tauSeq k) (zSeq k + α • unscaleDir (primalS (zSeq k)) (dSeq k)) -
        P.trueMerit μ (tauSeq k) (zSeq k) + 2 * epsk ε tauSeq k := by
  have hx_trial : primalX (zSeq k + α • unscaleDir (primalS (zSeq k)) (dSeq k)) ∈ X := by
    rw [primalX_add, primalX_smul, primalX_unscaleDir]
    exact hTrial k α ⟨hα.1.le, hα.2⟩
  have h1 := (abs_le.mp (abs_trueMerit_sub_merit_le hErr μ (hRun.tauSeq_nonneg k) hx_trial)).1
  have h2 := (abs_le.mp (abs_trueMerit_sub_merit_le hErr μ (hRun.tauSeq_nonneg k)
    (hErr.iter_mem k))).2
  rw [epsk_def]; linarith only [h1, h2]

/-- General sufficient condition for relaxed Armijo acceptance at `α ∈ (0, alphaMaxSeq k]` from a
lower bound `target` on true model reduction together with linear error and quadratic curvature
bounds. -/
theorem armijo_of_err_quad_drop (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)
    {k : ℕ} {α target : ℝ} (hα : α ∈ Set.Ioc 0 (alphaMaxSeq k))
    (htarget : target ≤ modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k))
    (herr : p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
        (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k ≤
      (1 / 2 : ℝ) * (1 - p.etaPhi) * target)
    (hquad : xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 * ‖dSeq k‖ ^ 2 ≤
      (1 / 2 : ℝ) * α * (1 - p.etaPhi) * target) :
    SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) α (zSeq k) (dSeq k) := by
  have hp := hRun.params_inRange
  have hdrop : -α * (1 - p.etaPhi) * modelRed (P.trueBarrierGrad μ (zSeq k))
        (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ≤
      -α * (1 - p.etaPhi) * target := by
    have hm := mul_le_mul_of_nonneg_left htarget
      (mul_nonneg hα.1.le (sub_pos.mpr hp.etaPhi_lt_one).le)
    linarith only [hm]
  have hdec := dec_phi_delta_m_of_trialSeg hErr hRun hTrial hLJ hlipG hlipJ hα
  rw [modelRed_true_eq_trueBar_add_ekmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k] at hdec
  have hmerit := (true_step_merit_bridge hErr hRun hTrial hα).trans (add_le_add hdec le_rfl)
  have herr_mul := mul_le_mul_of_nonneg_left herr hα.1.le
  have hmod_noisy := modelRed_noisy_eq_trueBar_add_ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k
  have hekm := ekm_eq_add P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k
  have heps := mul_le_mul_of_nonneg_right hp.zeta_pos.le
    (epsk_pos hRun.noise_pos (hRun.tauSeq_nonneg k)).le
  rw [satisfiesArmijo_def, ← epsk_def ε tauSeq k, hmod_noisy, hekm]
  linarith only [hmerit, hdrop, herr_mul, hquad, heps]

/-- Nonnegativity of the noiseless linearized model reduction `Δm̄_k(d̄_k, τ̄_k)` along an
`IsAlgoRun` under `AssumptionBounded`. -/
theorem dm_true_nonneg (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    0 ≤ modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) := by
  obtain ⟨σW, hσW, hnull⟩ := hBnd.posDef_null
  have hmrc := hRun.modelRedCond_true k; rw [modelRedCond_def] at hmrc
  have hu_null : (P.trueBarrierJac (zSeq k)).toEuclideanLin (uBarSeq k) = 0 := by
    rw [hRun.u_bar_eq k]; exact (hRun.newton_step_true k).J_tangStep_eq_zero
  have hW_nn : 0 ≤ ⟪uBarSeq k, (WSeq k).toEuclideanLin (uBarSeq k)⟫_ℝ :=
    (mul_nonneg hσW.le (sq_nonneg _)).trans (hnull k (uBarSeq k) (Or.inr hu_null))
  have h1 := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
    (hRun.tauBarSeq_nonneg k)) hW_nn
  have h2 := mul_nonneg hRun.params_inRange.sigma_pos.le
    ((hRun.normal_step_true k).progress_nonneg hRun.params_inRange.omega_pos.le)
  linarith only [hmrc, h1, h2]

/-- Every noisy search direction `d_k` is nonzero along a non-terminating `IsAlgoRun` under
`AssumptionBounded`. -/
theorem dSeq_ne_zero_of_well_defined (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) : dSeq k ≠ 0 := by
  intro hd0
  have hpos := (well_defined_run hBnd hRun k).2.2
  rw [hd0, modelRed_def, inner_zero_right, map_zero, add_zero] at hpos; simp at hpos

/-- Strict positivity of `xiTwo Lg LJ μ p.etaS (tauSeq k)` along a non-terminating `IsAlgoRun`
under `AssumptionBounded`. -/
theorem xiTwo_pos_of_run (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (Lg LJ : ℝ) (k : ℕ) :
    0 < xiTwo Lg LJ μ p.etaS (tauSeq k) := by
  rw [xiTwo_def]
  exact lt_max_of_lt_right (div_pos (mul_pos (hRun.tauSeq_pos hBnd k) hRun.mu_pos)
    (sub_pos.mpr hRun.params_inRange.etaS_lt_one))

/-- Explicit-Lipschitz sufficient Armijo interval `[0, hatAlphaSeq k]` whenever `errCondZero`
holds, under `AssumptionErr0`, `IsAlgoRun`, and `TrialSegInDomain`. -/
theorem lb_on_alpha_hat_of_lipschitz
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)
    {k : ℕ} (hcond : errCondZero P O μ p zSeq dSeq dBarSeq tauSeq tauBarSeq k) :
    ∀ α ∈ Set.Icc 0 (hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k),
      SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) α (zSeq k) (dSeq k) := by
  intro α hα
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · exact armijo_zero hRun k
  · have hα_hat : α ≤ hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k :=
      hα.2
    rw [hatAlphaSeq_def, le_min_iff] at hα_hat
    have hα_max : α ∈ Set.Ioc 0 (alphaMaxSeq k) := ⟨hα_pos, hα_hat.2⟩
    let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
    have hxi_nn : 0 ≤ xiTwo Lg LJ μ p.etaS (tauSeq k) := by
      rw [xiTwo_def]
      exact le_max_of_le_right (div_nonneg (mul_nonneg (hRun.tauSeq_nonneg k) hRun.mu_pos.le)
        (sub_pos.mpr hRun.params_inRange.etaS_lt_one).le)
    let denom := 2 * xiTwo Lg LJ μ p.etaS (tauSeq k) * ‖dBarSeq k + epskd dSeq dBarSeq k‖ ^ 2
    have hdenom_nn : 0 ≤ denom := by dsimp only [denom]; positivity
    have hdenom_pos : 0 < denom := by
      rcases eq_or_lt_of_le hdenom_nn with h0 | hpos
      · have hle := hα_hat.1; change α ≤ (1 - p.etaPhi) * dm / denom at hle
        rw [← h0, div_zero] at hle; linarith
      · exact hpos
    have hquad : xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 * ‖dSeq k‖ ^ 2 ≤
        (1 / 2 : ℝ) * α * (1 - p.etaPhi) * dm := by
      have hmul : α * denom ≤ (1 - p.etaPhi) * dm := (le_div_iff₀ hdenom_pos).mp hα_hat.1
      have hhalf := mul_le_mul_of_nonneg_left hmul
        (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hα_pos).le
      rw [show dSeq k = dBarSeq k + epskd dSeq dBarSeq k by rw [epskd_def]; abel]
      dsimp only [denom] at hhalf; linarith only [hhalf]
    rw [errCondZero_def] at hcond
    exact armijo_of_err_quad_drop hErr hRun hTrial hLJ hlipG hlipJ hα_max le_rfl hcond hquad

/-- Joint existence and universal Lipschitz-constant form of true-merit decrease and Armijo
acceptance on `[0, hatAlphaSeq k]` under `AssumptionErr0`, `IsAlgoRun`, and `TrialSegInDomain`. -/
theorem exists_dec_phi_delta_m_and_lb_on_alpha
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq) :
    (∃ Lg LJ : ℝ, 0 < Lg ∧ 0 < LJ ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖) ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)) ∧
    ∀ (Lg LJ : ℝ), 0 ≤ LJ →
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖) →
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖) →
      (∀ k : ℕ, ∀ α ∈ Set.Ioc 0 1,
        (∀ t ∈ Set.Icc 0 α, primalX (zSeq k) + t • primalX (dSeq k) ∈ X) →
        (∀ i, -p.etaS ≤ α * primalS (dSeq k) i) →
        P.trueMerit μ (tauSeq k) (zSeq k + α • unscaleDir (primalS (zSeq k)) (dSeq k)) -
            P.trueMerit μ (tauSeq k) (zSeq k) ≤
          -α * modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
              (P.trueBarrierJac (zSeq k)) (dSeq k) (tauSeq k) +
            xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 * ‖dSeq k‖ ^ 2 ∧
        P.trueMerit μ (tauSeq k) (zSeq k + α • unscaleDir (primalS (zSeq k)) (dSeq k)) -
            P.trueMerit μ (tauSeq k) (zSeq k) ≤
          -α * modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
              (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) -
            α * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k +
            xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 *
              ‖dBarSeq k + epskd dSeq dBarSeq k‖ ^ 2) ∧
      ∀ k : ℕ, errCondZero P O μ p zSeq dSeq dBarSeq tauSeq tauBarSeq k →
        ∀ α ∈ Set.Icc 0 (hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq
            tauBarSeq k),
          SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) α (zSeq k) (dSeq k) := by
  obtain ⟨Lg, hLg, hlipG⟩ := hErr.lipschitz_trueGrad0
  obtain ⟨LJ, hLJ, hlipJ⟩ := hErr.lipschitz_trueJacI
  exact ⟨⟨Lg, LJ, hLg, hLJ, hlipG, hlipJ⟩, fun _ _ hLJ' hlipG' hlipJ' ↦
    ⟨fun k α hα hseg hds ↦ ⟨dec_phi_delta_m hErr hRun hLJ' hlipG' hlipJ' hα hseg hds,
        dec_phi_delta_m_2 hErr hRun hLJ' hlipG' hlipJ' hα hseg hds⟩,
      fun k hcond ↦ lb_on_alpha_hat_of_lipschitz hErr hRun hTrial hLJ' hlipG' hlipJ' hcond⟩⟩

/-- Explicit-constant sufficient Armijo interval `[0, barAlphaSeq k]` whenever `errCondRhoOne`
holds at `k ≥ kJ`. -/
theorem lb_on_alpha_bar_of_bounds (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)
    {kJ k : ℕ} {xiD epsD gSup JSup : ℝ} (hxiD : 0 < xiD) (hk : kJ ≤ k)
    (hd : ∀ j, kJ ≤ j → ‖dBarSeq j - dSeq j‖ ≤ epsD)
    (hg : ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup) (hJ : ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup)
    (hdm : xiD * ‖dBarSeq k‖ ^ 2 ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
      (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k))
    (hcond : errCondRhoOne P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k) :
    ∀ α ∈ Set.Icc 0 (barAlphaSeq P μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k),
      SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) α (zSeq k) (dSeq k) := by
  intro α hα
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · exact armijo_zero hRun k
  · have hα_bar := hα.2
    rw [barAlphaSeq_def] at hα_bar; dsimp only at hα_bar; rw [le_min_iff] at hα_bar
    have hα_max : α ∈ Set.Ioc 0 (alphaMaxSeq k) := ⟨hα_pos, hα_bar.2⟩
    let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
    have hxi_nn : 0 ≤ xiTwo Lg LJ μ p.etaS (tauSeq k) := by
      rw [xiTwo_def]
      exact le_max_of_le_right (div_nonneg (mul_nonneg (hRun.tauSeq_nonneg k) hRun.mu_pos.le)
        (sub_pos.mpr hRun.params_inRange.etaS_lt_one).le)
    let denom := 4 * xiTwo Lg LJ μ p.etaS (tauSeq k) * (dm + xiD * epsD ^ 2)
    have hdenom_nn : 0 ≤ denom := by
      have hdm_nn : 0 ≤ dm := (mul_nonneg hxiD.le (sq_nonneg _)).trans hdm
      dsimp only [denom]; positivity
    have hdenom_pos : 0 < denom := by
      rcases eq_or_lt_of_le hdenom_nn with h0 | hpos
      · have hle := hα_bar.1; change α ≤ (1 - p.etaPhi) * xiD * dm / denom at hle
        rw [← h0, div_zero] at hle; linarith
      · exact hpos
    have hmul_bar : α * denom ≤ (1 - p.etaPhi) * xiD * dm := (le_div_iff₀ hdenom_pos).mp hα_bar.1
    have hd_sq : ‖dSeq k‖ ^ 2 ≤ 2 * (dm / xiD + epsD ^ 2) := by
      have hd1 := norm_add_sq_le_two_mul (dSeq k) (dBarSeq k) (hd k hk)
      have hd2 : ‖dBarSeq k‖ ^ 2 ≤ dm / xiD := (le_div_iff₀' hxiD).mpr hdm
      linarith only [hd1, hd2]
    have hquad : xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 * ‖dSeq k‖ ^ 2 ≤
        (1 / 2 : ℝ) * α * (1 - p.etaPhi) * dm := by
      have h1 : xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 * ‖dSeq k‖ ^ 2 ≤
          xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 * (2 * (dm + xiD * epsD ^ 2) / xiD) := by
        have h2 : 2 * (dm / xiD + epsD ^ 2) = 2 * (dm + xiD * epsD ^ 2) / xiD := by
          field_simp [hxiD.ne']
        rw [← h2]; exact mul_le_mul_of_nonneg_left hd_sq (mul_nonneg hxi_nn (sq_nonneg α))
      have h2 : xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 * (2 * (dm + xiD * epsD ^ 2) / xiD) =
          (α / (2 * xiD)) * (α * denom) := by dsimp only [denom]; field_simp [hxiD.ne']; ring
      have h3 : (α / (2 * xiD)) * (α * denom) ≤ (α / (2 * xiD)) * ((1 - p.etaPhi) * xiD * dm) :=
        mul_le_mul_of_nonneg_left hmul_bar (by positivity)
      have h4 : (α / (2 * xiD)) * ((1 - p.etaPhi) * xiD * dm) =
          (1 / 2 : ℝ) * α * (1 - p.etaPhi) * dm := by field_simp [hxiD.ne']
      linarith only [h1, h2, h3, h4]
    have hcor := cor_m1_m2_bound_of_epsD hErr hRun hk hd hg hJ
    have ha1 := (abs_le.mp ((abs_ekmOne_le_tail hErr hRun kJ epsD
      (fun j hj ↦ by rw [epskd_def, norm_sub_rev]; exact hd j hj) hk).trans hcor.1)).2
    have ha2 := (abs_le.mp ((abs_ekmTwo_le_tail hRun kJ epsD
      (fun j hj ↦ by rw [epskd_def, norm_sub_rev]; exact hd j hj) hk).trans hcor.2)).1
    have hp := hRun.params_inRange
    have hem12_nn : 0 ≤ emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ := by
      rw [emOneTwoFormula_def]
      exact add_nonneg (mul_nonneg (hRun.tauSeq_nonneg 0) hErr.pos_noise.2.1.le)
        hErr.pos_noise.2.2.2.le
    have hem22_nn : 0 ≤ emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup := by
      rw [emTwoTwoFormula_def]
      exact mul_nonneg (le_max_of_le_left (hRun.tauSeq_nonneg 0)) ((norm_nonneg _).trans hg)
    have hcomb_nn : 0 ≤ p.etaPhi * emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ +
        (1 - p.etaPhi) * emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup :=
      add_nonneg (mul_nonneg hp.etaPhi_pos.le hem12_nn)
        (mul_nonneg (sub_pos.mpr hp.etaPhi_lt_one).le hem22_nn)
    have herr_lin : p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
          (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k ≤
        (1 / 2 : ℝ) * (1 - p.etaPhi) * dm := by
      let em11 := emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC
      let em12 := emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ
      let em21 := emTwoOneFormula (tauSeq 0) gSup JSup epsD
      let em22 := emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup
      have hlin := add_le_add (mul_le_mul_of_nonneg_left ha1 hp.etaPhi_pos.le)
        (mul_le_mul_of_nonneg_left (neg_le_neg ha2) (sub_pos.mpr hp.etaPhi_lt_one).le)
      have hd_sqrt : (p.etaPhi * em12 + (1 - p.etaPhi) * em22) * ‖dBarSeq k‖ ≤
          (Real.sqrt xiD)⁻¹ * (p.etaPhi * em12 + (1 - p.etaPhi) * em22) * Real.sqrt dm := by
        calc (p.etaPhi * em12 + (1 - p.etaPhi) * em22) * ‖dBarSeq k‖
            ≤ (p.etaPhi * em12 + (1 - p.etaPhi) * em22) * ((Real.sqrt xiD)⁻¹ * Real.sqrt dm) :=
              mul_le_mul_of_nonneg_left (dBar_norm_le_inv_sqrt_mul_sqrt hxiD hdm) hcomb_nn
          _ = (Real.sqrt xiD)⁻¹ * (p.etaPhi * em12 + (1 - p.etaPhi) * em22) * Real.sqrt dm := by
              ring
      rw [errCondRhoOne_def] at hcond; dsimp only at hcond
      calc p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
            (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k
          ≤ (p.etaPhi * em11 + (1 - p.etaPhi) * em21) +
              (p.etaPhi * em12 + (1 - p.etaPhi) * em22) * ‖dBarSeq k‖ := by linarith only [hlin]
        _ ≤ (p.etaPhi * em11 + (1 - p.etaPhi) * em21) +
              (Real.sqrt xiD)⁻¹ * (p.etaPhi * em12 + (1 - p.etaPhi) * em22) * Real.sqrt dm := by
            linarith only [hd_sqrt]
        _ ≤ (1 / 2 : ℝ) * (1 - p.etaPhi) * dm := hcond
    exact armijo_of_err_quad_drop hErr hRun hTrial hLJ hlipG hlipJ hα_max le_rfl herr_lin hquad

/-- Explicit-Lipschitz step-size threshold guarantee for `barAlphaSeq` under `AssumptionErr0`,
`AssumptionBounded`, `AssumptionSBounded`, `AssumptionSigmaJ`, `TrialSegInDomain`, and
`IsAlgoRun`, proving both existence of uniform constants and the threshold for all valid
constants. -/
theorem lb_on_alpha_bar_of_lipschitz
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq) (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖) :
    (∃ (k0 : ℕ) (xiD epsD gSup JSup tauBar : ℝ), 0 < xiD ∧ 0 < epsD ∧ 0 < gSup ∧ 0 < JSup ∧
      0 < tauBar ∧ (∀ k, k0 ≤ k → tauBarSeq k = tauBar) ∧
      (∀ k, xiD * ‖dBarSeq k‖ ^ 2 ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
        (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) ∧
      (∀ k, k0 ≤ k → ‖dBarSeq k - dSeq k‖ ≤ epsD ∧
        calEkmOne ε epsD dBarSeq tauSeq tauBarSeq k ≤
          emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
            emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ * ‖dBarSeq k‖ ∧
        calEkmTwo P μ epsD zSeq dBarSeq tauSeq tauBarSeq k ≤
          emTwoOneFormula (tauSeq 0) gSup JSup epsD +
            emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup * ‖dBarSeq k‖ ∧
        ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup ∧ ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup)) ∧
    (∀ (k0 : ℕ) (xiD epsD gSup JSup : ℝ), 0 < xiD →
      (∀ k, xiD * ‖dBarSeq k‖ ^ 2 ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
        (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) →
      (∀ j, k0 ≤ j → ‖dBarSeq j - dSeq j‖ ≤ epsD) →
      (∀ k, k0 ≤ k → ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup) →
      (∀ k, k0 ≤ k → ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) →
      ∀ k, k0 ≤ k →
        errCondRhoOne P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k →
        ∀ α ∈ Set.Icc 0 (barAlphaSeq P μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq
            tauBarSeq k),
          SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) α (zSeq k) (dSeq k)) := by
  obtain ⟨kTau, tauBar, htau_pos, htau_eq⟩ := bounded_tauBar hErr hBnd hS hSig hRun
  obtain ⟨xiD, hxiD, hdm⟩ := dBar_sq_le_delta_m hErr hBnd hS hSig hRun
  obtain ⟨kJ, epsD, hepsD, hd⟩ := exists_pos_ub_epskd hErr hBnd hS hSig hRun
  obtain ⟨gSup, JSup, hg_pos, hJ_pos, hgJ⟩ := trueGrad_trueJac_bdd_of_assumptionSBounded hErr hS μ
  let k0 := max kTau kJ
  refine ⟨⟨k0, xiD, epsD, gSup, JSup, tauBar, hxiD, hepsD, hg_pos, hJ_pos, htau_pos,
    fun k hk ↦ htau_eq k ((le_max_left kTau kJ).trans hk), hdm, fun k hk ↦ ?_⟩,
    fun k0' xiD' epsD' gSup' JSup' hxiD' hdm' hd' hg' hJ' k hk hcond ↦
      lb_on_alpha_bar_of_bounds hErr hRun hTrial hLJ hlipG hlipJ hxiD' hk hd' (hg' k hk)
        (hJ' k hk) (hdm' k) hcond⟩
  have hc := cor_m1_m2_bound_of_epsD hErr hRun ((le_max_right kTau kJ).trans hk) hd
    (hgJ k).1 (hgJ k).2
  exact ⟨hd k ((le_max_right kTau kJ).trans hk), hc.1, hc.2, (hgJ k).1, (hgJ k).2⟩

/-- Step-size threshold guarantee for both `hatAlphaSeq` and `barAlphaSeq`, proving both existence
of `(Lg, LJ)` and valid uniform constants and the Armijo interval for all valid Lipschitz and
bound constants. -/
theorem lb_on_alpha_bar (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq) (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    (∃ (Lg LJ : ℝ), 0 < Lg ∧ 0 < LJ ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖) ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)) ∧
    ∀ (Lg LJ : ℝ), 0 ≤ LJ →
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖) →
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖) →
      (∀ k : ℕ, errCondZero P O μ p zSeq dSeq dBarSeq tauSeq tauBarSeq k →
        ∀ α ∈ Set.Icc 0 (hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq
            tauBarSeq k),
          SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) α (zSeq k) (dSeq k)) ∧
      (∃ (k0 : ℕ) (xiD epsD gSup JSup tauBar : ℝ), 0 < xiD ∧ 0 < epsD ∧ 0 < gSup ∧ 0 < JSup ∧
        0 < tauBar ∧ (∀ k, k0 ≤ k → tauBarSeq k = tauBar) ∧
        (∀ k, xiD * ‖dBarSeq k‖ ^ 2 ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
          (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) ∧
        (∀ k, k0 ≤ k → ‖dBarSeq k - dSeq k‖ ≤ epsD ∧
          calEkmOne ε epsD dBarSeq tauSeq tauBarSeq k ≤
            emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
              emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ * ‖dBarSeq k‖ ∧
          calEkmTwo P μ epsD zSeq dBarSeq tauSeq tauBarSeq k ≤
            emTwoOneFormula (tauSeq 0) gSup JSup epsD +
              emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup * ‖dBarSeq k‖ ∧
          ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup ∧ ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup)) ∧
      (∀ (k0 : ℕ) (xiD epsD gSup JSup : ℝ), 0 < xiD →
        (∀ k, xiD * ‖dBarSeq k‖ ^ 2 ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
          (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) →
        (∀ j, k0 ≤ j → ‖dBarSeq j - dSeq j‖ ≤ epsD) →
        (∀ k, k0 ≤ k → ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup) →
        (∀ k, k0 ≤ k → ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) →
        ∀ k, k0 ≤ k →
          errCondRhoOne P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k →
          ∀ α ∈ Set.Icc 0 (barAlphaSeq P μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq
              tauBarSeq k),
            SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) α (zSeq k) (dSeq k)) := by
  obtain ⟨Lg, hLg, hlipG⟩ := hErr.lipschitz_trueGrad0
  obtain ⟨LJ, hLJ, hlipJ⟩ := hErr.lipschitz_trueJacI
  refine ⟨⟨Lg, LJ, hLg, hLJ, hlipG, hlipJ⟩, fun _ _ hLJ' hlipG' hlipJ' ↦ ?_⟩
  have hbar := lb_on_alpha_bar_of_lipschitz hErr hBnd hS hSig hTrial hRun hLJ' hlipG' hlipJ'
  exact ⟨fun k hcond ↦ lb_on_alpha_hat_of_lipschitz hErr hRun hTrial hLJ' hlipG' hlipJ' hcond,
    hbar.1, hbar.2⟩

end RunStepSize

end StepSizeBounds

/-! ### 3. Backtracking Lower Bound and Shifted Lyapunov Contradiction -/

section ContradictionInfrastructure

variable {n q : ℕ} {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams}
  {μ : ℝ} {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}

/-- Backtracking Armijo lower bound: if the relaxed Armijo condition holds throughout
`[0, αThresh]` with `0 < αThresh ≤ alphaMaxSeq k`, then `αThresh / 2 ≤ alphaSeq k`. -/
theorem alphaSeq_ge_half_of_armijo (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) {k : ℕ} {αThresh : ℝ}
    (hpos : 0 < αThresh) (hle : αThresh ≤ alphaMaxSeq k)
    (hArm : ∀ α ∈ Set.Icc 0 αThresh,
      SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) α (zSeq k) (dSeq k)) :
    αThresh / 2 ≤ alphaSeq k := by
  by_contra hlt; push Not at hlt
  obtain ⟨j, hj_eq, _, hj_min⟩ := hRun.alpha_step k
  cases j with
  | zero =>
      simp only [pow_zero, one_mul] at hj_eq
      linarith only [hle, hlt, hj_eq, hpos]
  | succ j' =>
      have hj'_lt : j' < j' + 1 := Nat.lt_succ_self j'
      let α' := (1 / 2 : ℝ) ^ j' * alphaMaxSeq k
      have hα'_eq : α' = 2 * alphaSeq k := by
        rw [hj_eq, pow_succ']; dsimp only [α']; ring
      have hα'_nn : 0 ≤ α' := by
        dsimp only [α']; positivity [(hRun.alphaMaxSeq_pos k).le]
      have hα'_le : α' ≤ αThresh := by linarith only [hα'_eq, hlt]
      exact hj_min j' hj'_lt (hArm α' ⟨hα'_nn, hα'_le⟩)

/-- Single-step true-merit decrease upper bound induced by the noisy Armijo condition together with
monotone merit non-increase under the componentwise slack reset. -/
theorem trueMerit_step_le_of_armijo (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    P.trueMerit μ (tauSeq k) (zSeq (k + 1)) - P.trueMerit μ (tauSeq k) (zSeq k) ≤
      -p.etaPhi * alphaSeq k * modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k))
          (O.barrierJac (zSeq k)) (dSeq k) (tauSeq k) +
        (4 + p.zeta) * epsk ε tauSeq k := by
  let sTrial := primalS (zSeq k) +
    alphaSeq k • (diagMat (primalS (zSeq k))).toEuclideanLin (primalS (dSeq k))
  have hsTrial_pos : ∀ i, 0 < sTrial i := fun i ↦ by
    have hp := hRun.params_inRange
    have hmax := (isFracToBoundary_iff hp.etaS_pos (hRun.s_pos k) (primalS (dSeq k))
      (alphaMaxSeq k)).mp (hRun.alpha_max_spec k)
    have hcomp := neg_etaS_le_mul_of_le_fracToBoundaryBound hp.etaS_pos.le
      (hRun.alphaSeq_pos k).le (hmax ▸ hRun.alphaSeq_le_alphaMaxSeq k) i
    simp only [sTrial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMat_toEuclideanLin_apply]
    linarith [mul_pos (sub_pos.mpr hp.etaS_lt_one) (hRun.s_pos k i),
      mul_le_mul_of_nonneg_right hcomp (hRun.s_pos k i).le]
  have hz_eq : mkPrimal (primalX (zSeq (k + 1))) sTrial =
      zSeq k + alphaSeq k • unscaleDir (primalS (zSeq k)) (dSeq k) := by
    rw [primal_ext_iff]
    refine ⟨by simp [hRun.x_next k], by simp [sTrial]⟩
  have hreset : O.merit μ (tauSeq k) (zSeq (k + 1)) ≤
      O.merit μ (tauSeq k) (zSeq k + alphaSeq k • unscaleDir (primalS (zSeq k)) (dSeq k)) := by
    conv_lhs => rw [← mkPrimal_primalX_primalS (zSeq (k + 1)), hRun.s_next k]
    rw [← hz_eq]
    exact merit_slackReset_le O hRun.mu_pos.le (hRun.tauSeq_nonneg k) (primalX (zSeq (k + 1)))
      hsTrial_pos
  have harm := hRun.alphaSeq_armijo k
  rw [satisfiesArmijo_def] at harm
  have he1 := (abs_le.mp (abs_trueMerit_sub_merit_le hErr μ (hRun.tauSeq_nonneg k)
    (hErr.iter_mem (k + 1)))).2
  have he0 := (abs_le.mp (abs_trueMerit_sub_merit_le hErr μ (hRun.tauSeq_nonneg k)
    (hErr.iter_mem k))).1
  rw [epsk_def] at *; linarith only [hreset, harm, he1, he0]

/-- Shifted Lyapunov contradiction: uniform true-merit step drops
`φ̄(z_{k+1}, τ_k) - φ̄(z_k, τ_k) ≤ -ζ ε_k` for all `k ≥ k0` contradict boundedness below of
`trueBarrierObj` under `AssumptionErr0`, `AssumptionSBounded`, and `IsAlgoRun`. -/
theorem false_of_trueMerit_step_drop (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hS : AssumptionSBounded zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k0 : ℕ)
    (hdrop : ∀ k, k0 ≤ k → P.trueMerit μ (tauSeq k) (zSeq (k + 1)) -
      P.trueMerit μ (tauSeq k) (zSeq k) ≤ -p.zeta * epsk ε tauSeq k) : False := by
  obtain ⟨fBarInf, hfInf⟩ :=
    trueBarrierObj_bddBelow_of_assumptionSBounded hErr hS hRun.mu_pos.le hRun.s_pos
  let L : ℕ → ℝ := fun k ↦ P.trueMerit μ (tauSeq k) (zSeq k) - tauSeq k * fBarInf
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ by
    dsimp only [L]; rw [NlpProblem.trueMerit_def]
    have h1 := mul_nonneg (hRun.tauSeq_nonneg k) (sub_nonneg.mpr (hfInf k))
    linarith [h1, norm_nonneg (P.trueBarrierCon (zSeq k))]
  let δ : ℝ := p.zeta * ε.epsC
  have hδ_pos : 0 < δ := mul_pos hRun.params_inRange.zeta_pos hRun.noise_pos.2.2.1
  have hL_step : ∀ k, k0 ≤ k → L (k + 1) ≤ L k - δ := fun k hk ↦ by
    have htau_anti : tauSeq (k + 1) ≤ tauSeq k := hRun.tauSeq_antitone (Nat.le_succ k)
    have htau_diff : tauSeq (k + 1) * P.trueBarrierObj μ (zSeq (k + 1)) -
        tauSeq (k + 1) * fBarInf ≤ tauSeq k * P.trueBarrierObj μ (zSeq (k + 1)) -
        tauSeq k * fBarInf := by
      have hmul := mul_le_mul_of_nonneg_right htau_anti (sub_nonneg.mpr (hfInf (k + 1)))
      linarith only [hmul]
    have hL_le : L (k + 1) ≤ P.trueMerit μ (tauSeq k) (zSeq (k + 1)) - tauSeq k * fBarInf := by
      dsimp only [L]; rw [NlpProblem.trueMerit_def, NlpProblem.trueMerit_def]
      linarith only [htau_diff]
    have hδ_le : δ ≤ p.zeta * epsk ε tauSeq k :=
      mul_le_mul_of_nonneg_left (epsC_le_epsk hRun.noise_pos (hRun.tauSeq_nonneg k))
        hRun.params_inRange.zeta_pos.le
    have hk_drop := hdrop k hk
    dsimp only [L] at *; linarith only [hL_le, hk_drop, hδ_le]
  have hL_tele : ∀ m : ℕ, L (k0 + m) ≤ L k0 - (m : ℝ) * δ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        have hstep := hL_step (k0 + m) (Nat.le_add_right k0 m)
        rw [← add_assoc, Nat.cast_add, Nat.cast_one]; linarith only [hstep, ih]
  let m := ⌈L k0 / δ⌉₊ + 1
  have hm_lt : L k0 < (m : ℝ) * δ := by
    have hm_gt : L k0 / δ < (m : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil (L k0 / δ)) (by exact_mod_cast Nat.lt_succ_self _)
    exact (div_lt_iff₀ hδ_pos).mp hm_gt
  linarith [hL_nn (k0 + m), hL_tele m, hm_lt]

end ContradictionInfrastructure

end

end Papers.arxiv_2502_11302
