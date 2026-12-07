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

public import Papers.arxiv_2502_11302.StepSizeBounds

/-!
# Main Convergence Theorem (`arXiv:2502.11302v1`)

Formalizes the main finite-threshold stationarity theorem `Theorem 1`
(`(50)` and `(51)`) establishing both the preliminary
iteration-dependent upper bound and the iteration-independent upper bound via `\rho_{k,1}`,
`\rho_{k,2}`, and `\rho_{k,3}` on `Δm̄_k(d̄_k, τ̄_k)`.

## Main declarations

- Threshold formulas: `rhoOneFormula`, `rhoTwoFormula`, `rhoThreeFormula`,
  `rhoThree_div_eq_rhoThreeFormula`.
- Main convergence theorem (`Theorem 1`): `thm_main1_part1_of_lipschitz`,
  `thm_main1_part1`, `thm_main1_part2_of_bounds`, `thm_main1_part2_of_lipschitz`,
  `thm_main1_part2`, `thm_main1_of_lipschitz`, `thm_main1`.

## Source correspondence

* `body.tex` (`arXiv:2502.11302v1`), `body.tex:984-1028`:
  `Theorem 1`, `(50)`, `(51)`, and
  `(52)`.

## Formalization notes

* Trial-segment containment (`body.tex:985`, `README.md#formalization-notes`): requires
  `TrialSegInDomain`.
* Merit-parameter argument in `ρ_{k,3}` (`body.tex:997`, `README.md#formalization-notes`):
  `rhoThreeFormula` evaluates `xiTwo` at `tauSeq k` rather than `tauBar`.
* Merit-parameter discrepancy constant (`body.tex:995-996`, `README.md#formalization-notes`):
  `rhoOneFormula` and `rhoTwoFormula` use `emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup`.
* Generalizes away unused `AssumptionNoiseLevel` in `thm_main1_part2` and `thm_main1`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

section MainConvergenceTheorem

variable {n q : ℕ}

/-- First stationarity threshold `\rho_{k,1}` in the iteration-independent convergence bound. -/
def rhoOneFormula (P : NlpProblem n q) (ε : NoiseBounds) (μ xiD epsD gSup JSup : ℝ)
    (p : AlgoParams) (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq tauBarSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
    (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
  2 * ((p.etaPhi / (1 - p.etaPhi)) * emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
    emTwoOneFormula (tauSeq 0) gSup JSup epsD + (Real.sqrt xiD)⁻¹ *
      ((p.etaPhi / (1 - p.etaPhi)) * emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ +
        emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup) * Real.sqrt dm)

/-- Second stationarity threshold `\rho_{k,2}` in the iteration-independent convergence bound. -/
def rhoTwoFormula (P : NlpProblem n q) (ε : NoiseBounds) (μ xiD epsD gSup JSup : ℝ)
    (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
    (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
  2 * (emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
    emTwoOneFormula (tauSeq 0) gSup JSup epsD + (Real.sqrt xiD)⁻¹ *
      (emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ +
        emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup) * Real.sqrt dm)

/-- Third stationarity threshold `\rho_{k,3}` in the iteration-independent convergence bound,
evaluating `xiTwo` at `tauSeq k`. -/
def rhoThreeFormula (P : NlpProblem n q) (ε : NoiseBounds) (μ Lg LJ xiD epsD : ℝ)
    (p : AlgoParams) (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq alphaMaxSeq tauBarSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
    (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
  4 * (4 + 2 * p.zeta) * epsk ε tauSeq k / p.etaPhi *
    max
      (4 * xiTwo Lg LJ μ p.etaS (tauSeq k) * (dm + xiD * epsD ^ 2) /
        ((1 - p.etaPhi) * xiD * dm))
      ((alphaMaxSeq k)⁻¹)

theorem rhoOneFormula_def (P : NlpProblem n q) (ε : NoiseBounds) (μ xiD epsD gSup JSup : ℝ)
    (p : AlgoParams) (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq tauBarSeq : ℕ → ℝ) (k : ℕ) :
    rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k =
      let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
      2 * ((p.etaPhi / (1 - p.etaPhi)) * emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
        emTwoOneFormula (tauSeq 0) gSup JSup epsD + (Real.sqrt xiD)⁻¹ *
          ((p.etaPhi / (1 - p.etaPhi)) * emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ +
            emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup) * Real.sqrt dm) := by rfl

theorem rhoTwoFormula_def (P : NlpProblem n q) (ε : NoiseBounds) (μ xiD epsD gSup JSup : ℝ)
    (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ)
    (k : ℕ) :
    rhoTwoFormula P ε μ xiD epsD gSup JSup zSeq dBarSeq tauSeq tauBarSeq k =
      let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
      2 * (emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
        emTwoOneFormula (tauSeq 0) gSup JSup epsD + (Real.sqrt xiD)⁻¹ *
          (emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ +
            emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup) * Real.sqrt dm) := by rfl

theorem rhoThreeFormula_def (P : NlpProblem n q) (ε : NoiseBounds) (μ Lg LJ xiD epsD : ℝ)
    (p : AlgoParams) (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq alphaMaxSeq tauBarSeq : ℕ → ℝ) (k : ℕ) :
    rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k =
      let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
      4 * (4 + 2 * p.zeta) * epsk ε tauSeq k / p.etaPhi *
        max
          (4 * xiTwo Lg LJ μ p.etaS (tauSeq k) * (dm + xiD * epsD ^ 2) /
            ((1 - p.etaPhi) * xiD * dm))
          ((alphaMaxSeq k)⁻¹) := by rfl

section MainConvergenceProofs

variable {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams} {μ : ℝ}
  {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)}
  {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ} {Lg LJ : ℝ}

/-- Equality between `4(4 + 2ζ)ε_k / (barAlphaSeq k * η_φ)` and `rhoThreeFormula` whenever
true model reduction is strictly positive. -/
theorem rhoThree_div_eq_rhoThreeFormula {k : ℕ} {xiD epsD : ℝ} (hxiD : 0 < xiD)
    (h1 : 0 < 1 - p.etaPhi) (hxiTwo : 0 < xiTwo Lg LJ μ p.etaS (tauSeq k))
    (haMax : 0 < alphaMaxSeq k)
    (hdm : 0 < modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) :
    4 * (4 + 2 * p.zeta) * epsk ε tauSeq k /
        (barAlphaSeq P μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k *
          p.etaPhi) =
      rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k := by
  rw [barAlphaSeq_def, rhoThreeFormula_def]; dsimp only
  let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
    (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
  let A := (1 - p.etaPhi) * xiD * dm / (4 * xiTwo Lg LJ μ p.etaS (tauSeq k) * (dm + xiD * epsD ^ 2))
  have hdm_den : 0 < dm + xiD * epsD ^ 2 :=
    add_pos_of_pos_of_nonneg hdm (mul_nonneg hxiD.le (sq_nonneg _))
  have hA_pos : 0 < A := div_pos (mul_pos (mul_pos h1 hxiD) hdm)
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hxiTwo) hdm_den)
  have hA_inv : A⁻¹ = 4 * xiTwo Lg LJ μ p.etaS (tauSeq k) * (dm + xiD * epsD ^ 2) /
      ((1 - p.etaPhi) * xiD * dm) := by dsimp only [A]; rw [inv_div]
  rw [← hA_inv]
  rcases le_total A (alphaMaxSeq k) with hle | hle
  · rw [min_eq_left hle, max_eq_left ((inv_anti₀ hA_pos hle)),
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  · rw [min_eq_right hle, max_eq_right ((inv_anti₀ haMax hle)),
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring

/-- Explicit-Lipschitz preliminary stationarity threshold: under `AssumptionErr0`,
`AssumptionBounded`, `AssumptionSBounded`, `TrialSegInDomain`, and `IsAlgoRun`, at least one
iterate `k` satisfies the `hatAlphaSeq` upper bound on `Δm̄_k(d̄_k, τ̄_k)`. -/
theorem thm_main1_part1_of_lipschitz
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖) :
    ∃ k : ℕ,
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ≤
        max
          (2 * (p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
              (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k) /
            (1 - p.etaPhi))
          (max (-2 * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k)
            (4 * (4 + 2 * p.zeta) * epsk ε tauSeq k /
              (hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k *
                p.etaPhi))) := by
  by_contra hno; push Not at hno
  refine false_of_trueMerit_step_drop hErr hS hRun 0 fun k _ ↦ ?_
  have hp := hRun.params_inRange
  have h1 := sub_pos.mpr hp.etaPhi_lt_one
  have hk := hno k
  have hc1 : 2 * (p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
        (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k) / (1 - p.etaPhi) <
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) :=
    (le_max_left _ _).trans_lt hk
  have hc2 : -2 * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k <
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hk
  have hc3 : 4 * (4 + 2 * p.zeta) * epsk ε tauSeq k /
        (hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k * p.etaPhi) <
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hk
  let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
    (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
  let αHat := hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k
  have hhat_eq : αHat = min ((1 - p.etaPhi) * dm / (2 * xiTwo Lg LJ μ p.etaS (tauSeq k) *
      ‖dBarSeq k + epskd dSeq dBarSeq k‖ ^ 2)) (alphaMaxSeq k) := by
    dsimp only [αHat, dm]; rw [hatAlphaSeq_def]
  have hdm_nn : 0 ≤ dm := dm_true_nonneg hBnd hRun k
  have hhat_pos : 0 < αHat := by
    by_contra hhat0
    have hα0 : αHat ≤ 0 := not_lt.mp hhat0
    have hd_ne : dBarSeq k + epskd dSeq dBarSeq k ≠ 0 := by
      rw [show dBarSeq k + epskd dSeq dBarSeq k = dSeq k by rw [epskd_def]; abel]
      exact dSeq_ne_zero_of_well_defined hBnd hRun k
    have hdenom_pos : 0 < 2 * xiTwo Lg LJ μ p.etaS (tauSeq k) *
        ‖dBarSeq k + epskd dSeq dBarSeq k‖ ^ 2 :=
      mul_pos (mul_pos two_pos (xiTwo_pos_of_run hBnd hRun Lg LJ k))
        (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
    have hdm0 : dm ≤ 0 := by
      rw [hhat_eq, min_le_iff] at hα0
      rcases hα0 with hq | hmax
      · exact nonpos_of_mul_nonpos_right ((div_nonpos_iff.mp hq).resolve_left
          (fun h ↦ hdenom_pos.not_ge h.2)).1 h1
      · exact False.elim (hmax.not_gt (hRun.alphaMaxSeq_pos k))
    have hdm_eq0 : dm = 0 := le_antisymm hdm0 hdm_nn
    have hhat_eq0 :
        hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k = 0 := by
      rw [hatAlphaSeq_def]; change min ((1 - p.etaPhi) * dm / _) (alphaMaxSeq k) = 0
      rw [hdm_eq0, mul_zero, zero_div]; exact min_eq_left (hRun.alphaMaxSeq_pos k).le
    rw [hhat_eq0, zero_mul, div_zero] at hc3
    change 0 < dm at hc3; rw [hdm_eq0] at hc3; exact lt_irrefl 0 hc3
  have hcond : errCondZero P O μ p zSeq dSeq dBarSeq tauSeq tauBarSeq k := by
    rw [errCondZero_def]; have hmul := (div_lt_iff₀ h1).mp hc1; linarith only [hmul]
  have hArm := lb_on_alpha_hat_of_lipschitz hErr hRun hTrial hLJ hlipG hlipJ hcond
  have hα_ge := alphaSeq_ge_half_of_armijo hRun hhat_pos (hhat_eq ▸ min_le_right _ _) hArm
  have hstep := trueMerit_step_le_of_armijo hErr hRun k
  have hm_pos := (well_defined_run hBnd hRun k).2.2
  have h1' : -p.etaPhi * alphaSeq k * modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k))
      (O.barrierJac (zSeq k)) (dSeq k) (tauSeq k) ≤
      -(1 / 2 : ℝ) * αHat * p.etaPhi * modelRed (O.barrierGrad μ (zSeq k))
        (O.barrierCon (zSeq k)) (O.barrierJac (zSeq k)) (dSeq k) (tauSeq k) := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα_ge hp.etaPhi_pos.le) hm_pos.le
    linarith only [this]
  have h1_true : -(1 / 2 : ℝ) * αHat * p.etaPhi *
      modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k)) (O.barrierJac (zSeq k))
        (dSeq k) (tauSeq k) =
      -(1 / 2 : ℝ) * αHat * p.etaPhi * dm +
        -(1 / 2 : ℝ) * αHat * p.etaPhi * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k := by
    rw [modelRed_noisy_eq_trueBar_add_ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k]; ring
  have hekm_lt : -(1 / 2 : ℝ) * αHat * p.etaPhi * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k <
      (1 / 4 : ℝ) * αHat * p.etaPhi * dm := by
    have h_pos : 0 < (1 / 4 : ℝ) * αHat * p.etaPhi :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hhat_pos) hp.etaPhi_pos
    have := mul_lt_mul_of_pos_left hc2 h_pos; linarith only [this]
  have heps_lt : -(1 / 4 : ℝ) * αHat * p.etaPhi * dm <
      -(4 + 2 * p.zeta) * epsk ε tauSeq k := by
    have hmul := (div_lt_iff₀ (mul_pos hhat_pos hp.etaPhi_pos)).mp hc3
    linarith only [hmul]
  linarith only [hstep, h1', h1_true, hekm_lt, heps_lt]

/-- Preliminary stationarity threshold under `AssumptionErr0`, `AssumptionBounded`,
`AssumptionSBounded`, `TrialSegInDomain`, and `IsAlgoRun`, proving both existence of positive
Lipschitz constants `(Lg, LJ)` and the `hatAlphaSeq` threshold for all valid `(Lg, LJ)`. -/
theorem thm_main1_part1 (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    (∃ (Lg LJ : ℝ), 0 < Lg ∧ 0 < LJ ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖) ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)) ∧
    ∀ (Lg LJ : ℝ), 0 ≤ LJ →
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖) →
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖) →
      ∃ k : ℕ,
        modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
            (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ≤
          max
            (2 * (p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
                (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k) /
              (1 - p.etaPhi))
            (max (-2 * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k)
              (4 * (4 + 2 * p.zeta) * epsk ε tauSeq k /
                (hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k *
                  p.etaPhi))) := by
  obtain ⟨Lg, hLg, hlipG⟩ := hErr.lipschitz_trueGrad0
  obtain ⟨LJ, hLJ, hlipJ⟩ := hErr.lipschitz_trueJacI
  exact ⟨⟨Lg, LJ, hLg, hLJ, hlipG, hlipJ⟩, fun _ _ hLJ' hlipG' hlipJ' ↦
    thm_main1_part1_of_lipschitz hErr hBnd hS hTrial hRun hLJ' hlipG' hlipJ'⟩

/-- Explicit-constant iteration-independent stationarity threshold: some iterate `k ≥ k0`
satisfies `Δm̄_k(d̄_k, τ̄) ≤ max(ρ_{k,1}, ρ_{k,2}, ρ_{k,3})`. -/
theorem thm_main1_part2_of_bounds (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)
    {k0 : ℕ} {xiD epsD gSup JSup tauBar : ℝ} (hxiD : 0 < xiD)
    (htau_eq : ∀ k, k0 ≤ k → tauBarSeq k = tauBar)
    (hdm : ∀ k, xiD * ‖dBarSeq k‖ ^ 2 ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
      (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k))
    (hd : ∀ j, k0 ≤ j → ‖dBarSeq j - dSeq j‖ ≤ epsD)
    (hg : ∀ k, k0 ≤ k → ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup)
    (hJ : ∀ k, k0 ≤ k → ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) :
    ∃ k : ℕ, k0 ≤ k ∧
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) tauBar ≤
        max (rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k)
          (max (rhoTwoFormula P ε μ xiD epsD gSup JSup zSeq dBarSeq tauSeq tauBarSeq k)
            (rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k)) ∧
      4 * (4 + 2 * p.zeta) * epsk ε tauSeq k /
          (barAlphaSeq P μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k *
            p.etaPhi) ≤
        rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k := by
  by_contra hno; push Not at hno
  have hdrop : ∀ k, k0 ≤ k → P.trueMerit μ (tauSeq k) (zSeq (k + 1)) -
      P.trueMerit μ (tauSeq k) (zSeq k) ≤ -p.zeta * epsk ε tauSeq k := by
    intro k hk
    have hp := hRun.params_inRange
    have h1 := sub_pos.mpr hp.etaPhi_lt_one
    let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
    let αBar := barAlphaSeq P μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k
    have hdm_nn : 0 ≤ dm := (mul_nonneg hxiD.le (sq_nonneg _)).trans (hdm k)
    have hxi_pos : 0 < xiTwo Lg LJ μ p.etaS (tauSeq k) := xiTwo_pos_of_run hBnd hRun Lg LJ k
    have hdiv_le : 4 * (4 + 2 * p.zeta) * epsk ε tauSeq k / (αBar * p.etaPhi) ≤
        rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k := by
      rcases eq_or_lt_of_le hdm_nn with hdm0 | hdm_pos
      · have hα0 : αBar = 0 := by
          dsimp only [αBar]; rw [barAlphaSeq_def]; dsimp only
          rw [show modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
            (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) = dm from rfl,
            ← hdm0, mul_zero, zero_div, min_eq_left (hRun.alphaMaxSeq_pos k).le]
        rw [hα0, zero_mul, div_zero, rhoThreeFormula_def]; dsimp only
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
          (by linarith [hp.zeta_pos])) (epsk_pos hRun.noise_pos (hRun.tauSeq_nonneg k)).le)
          hp.etaPhi_pos.le)
          (le_max_of_le_right (inv_nonneg.mpr (hRun.alphaMaxSeq_pos k).le))
      · exact (rhoThree_div_eq_rhoThreeFormula hxiD h1 hxi_pos (hRun.alphaMaxSeq_pos k) hdm_pos).le
    have hlt : max (rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k)
          (max (rhoTwoFormula P ε μ xiD epsD gSup JSup zSeq dBarSeq tauSeq tauBarSeq k)
            (rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq
              tauBarSeq k)) < dm := by
      by_contra hle; push Not at hle
      dsimp only [dm] at hle
      rw [htau_eq k hk] at hle
      exact hdiv_le.not_gt (hno k hk hle)
    have hc1 : rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k < dm :=
      (le_max_left _ _).trans_lt hlt
    have hc2 : rhoTwoFormula P ε μ xiD epsD gSup JSup zSeq dBarSeq tauSeq tauBarSeq k < dm :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlt
    have hc3 : rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k <
        dm := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlt
    have hdm_pos : 0 < dm := by
      have hrho3_pos : 0 < rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq
          tauBarSeq k := by
        rw [rhoThreeFormula_def]; dsimp only
        exact mul_pos (div_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4)
          (by linarith [hp.zeta_pos])) (epsk_pos hRun.noise_pos (hRun.tauSeq_nonneg k)))
          hp.etaPhi_pos) (lt_max_of_lt_right (inv_pos.mpr (hRun.alphaMaxSeq_pos k)))
      exact hrho3_pos.trans hc3
    have hαBar_pos : 0 < αBar := by
      dsimp only [αBar]; rw [barAlphaSeq_def]; dsimp only
      exact lt_min (div_pos (mul_pos (mul_pos h1 hxiD) hdm_pos)
        (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hxi_pos)
          (add_pos_of_pos_of_nonneg hdm_pos (mul_nonneg hxiD.le (sq_nonneg _)))))
        (hRun.alphaMaxSeq_pos k)
    have hcond : errCondRhoOne P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k := by
      rw [errCondRhoOne_def]; dsimp only
      have h1ne : 1 - p.etaPhi ≠ 0 := h1.ne'
      calc _ = (1 - p.etaPhi) * (rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq
              tauSeq tauBarSeq k / 2) := by
            rw [rhoOneFormula_def]; dsimp only; field_simp [h1ne]
        _ ≤ (1 - p.etaPhi) * (dm / 2) := mul_le_mul_of_nonneg_left (by linarith only [hc1]) h1.le
        _ = (1 / 2 : ℝ) * (1 - p.etaPhi) * dm := by ring
    have hArm := lb_on_alpha_bar_of_bounds hErr hRun hTrial hLJ hlipG hlipJ hxiD hk hd
      (hg k hk) (hJ k hk) (hdm k) hcond
    have hα_ge := alphaSeq_ge_half_of_armijo hRun hαBar_pos
      (by dsimp only [αBar]; rw [barAlphaSeq_def]; exact min_le_right _ _) hArm
    have hstep := trueMerit_step_le_of_armijo hErr hRun k
    have hm_pos := (well_defined_run hBnd hRun k).2.2
    have h1' : -p.etaPhi * alphaSeq k * modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k))
        (O.barrierJac (zSeq k)) (dSeq k) (tauSeq k) ≤
        -(1 / 2 : ℝ) * αBar * p.etaPhi * modelRed (O.barrierGrad μ (zSeq k))
          (O.barrierCon (zSeq k)) (O.barrierJac (zSeq k)) (dSeq k) (tauSeq k) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα_ge hp.etaPhi_pos.le) hm_pos.le
      linarith only [this]
    have h1_true : -(1 / 2 : ℝ) * αBar * p.etaPhi *
        modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k)) (O.barrierJac (zSeq k))
          (dSeq k) (tauSeq k) =
        -(1 / 2 : ℝ) * αBar * p.etaPhi * dm +
          -(1 / 2 : ℝ) * αBar * p.etaPhi * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k := by
      rw [modelRed_noisy_eq_trueBar_add_ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k]; ring
    have hcor := cor_m1_m2_bound_of_epsD hErr hRun hk hd (hg k hk) (hJ k hk)
    have habs_ekm : |Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k| ≤
        emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
          emTwoOneFormula (tauSeq 0) gSup JSup epsD +
          (emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ +
            emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup) * ‖dBarSeq k‖ := by
      have ha := abs_ekm_le_tail hErr hRun k0 epsD
        (fun j hj ↦ by rw [epskd_def, norm_sub_rev]; exact hd j hj) hk
      rw [calEkm_def] at ha; linarith only [ha, hcor.1, hcor.2]
    have hem12_nn : 0 ≤ emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ := by
      rw [emOneTwoFormula_def]
      exact add_nonneg (mul_nonneg (hRun.tauSeq_nonneg 0) hErr.pos_noise.2.1.le)
        hErr.pos_noise.2.2.2.le
    have hem22_nn : 0 ≤ emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup := by
      rw [emTwoTwoFormula_def]
      exact mul_nonneg (le_max_of_le_left (hRun.tauSeq_nonneg 0)) ((norm_nonneg _).trans (hg k hk))
    have hneg_ekm : -Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k < (1 / 2 : ℝ) * dm := by
      let em11 := emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC
      let em12 := emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ
      let em21 := emTwoOneFormula (tauSeq 0) gSup JSup epsD
      let em22 := emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup
      have h1 := (abs_le.mp habs_ekm).1
      have h2 : (em12 + em22) * ‖dBarSeq k‖ ≤
          (Real.sqrt xiD)⁻¹ * (em12 + em22) * Real.sqrt dm := by
        calc (em12 + em22) * ‖dBarSeq k‖
            ≤ (em12 + em22) * ((Real.sqrt xiD)⁻¹ * Real.sqrt dm) :=
              mul_le_mul_of_nonneg_left (dBar_norm_le_inv_sqrt_mul_sqrt hxiD (hdm k))
                (add_nonneg hem12_nn hem22_nn)
          _ = (Real.sqrt xiD)⁻¹ * (em12 + em22) * Real.sqrt dm := by ring
      rw [rhoTwoFormula_def] at hc2; dsimp only at hc2
      calc -Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k
          ≤ em11 + em21 + (em12 + em22) * ‖dBarSeq k‖ := by linarith only [h1]
        _ ≤ em11 + em21 + (Real.sqrt xiD)⁻¹ * (em12 + em22) * Real.sqrt dm := by
            linarith only [h2]
        _ < (1 / 2 : ℝ) * dm := by linarith only [hc2]
    have hekm_lt : -(1 / 2 : ℝ) * αBar * p.etaPhi * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k <
        (1 / 4 : ℝ) * αBar * p.etaPhi * dm := by
      have h_pos : 0 < (1 / 4 : ℝ) * αBar * p.etaPhi :=
        mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hαBar_pos) hp.etaPhi_pos
      have := mul_lt_mul_of_pos_left hneg_ekm h_pos; linarith only [this]
    have hc3_div : 4 * (4 + 2 * p.zeta) * epsk ε tauSeq k / (αBar * p.etaPhi) < dm := by
      rwa [rhoThree_div_eq_rhoThreeFormula hxiD h1 hxi_pos (hRun.alphaMaxSeq_pos k) hdm_pos]
    have heps_lt : -(1 / 4 : ℝ) * αBar * p.etaPhi * dm <
        -(4 + 2 * p.zeta) * epsk ε tauSeq k := by
      have hmul := (div_lt_iff₀ (mul_pos hαBar_pos hp.etaPhi_pos)).mp hc3_div
      linarith only [hmul]
    linarith only [hstep, h1', h1_true, hekm_lt, heps_lt]
  exact false_of_trueMerit_step_drop hErr hS hRun k0 hdrop

/-- Explicit-Lipschitz iteration-independent stationarity guarantee under `AssumptionErr0`,
`AssumptionBounded`, `AssumptionSBounded`, `AssumptionSigmaJ`, `TrialSegInDomain`, and
`IsAlgoRun`, proving both existence of uniform bound constants and the threshold for all valid
constants. -/
theorem thm_main1_part2_of_lipschitz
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
    (∀ (k0 : ℕ) (xiD epsD gSup JSup tauBar : ℝ), 0 < xiD →
      (∀ k, k0 ≤ k → tauBarSeq k = tauBar) →
      (∀ k, xiD * ‖dBarSeq k‖ ^ 2 ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
        (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) →
      (∀ j, k0 ≤ j → ‖dBarSeq j - dSeq j‖ ≤ epsD) →
      (∀ k, k0 ≤ k → ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup) →
      (∀ k, k0 ≤ k → ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) →
      ∃ k : ℕ, k0 ≤ k ∧
        modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
            (P.trueBarrierJac (zSeq k)) (dBarSeq k) tauBar ≤
          max (rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k)
            (max (rhoTwoFormula P ε μ xiD epsD gSup JSup zSeq dBarSeq tauSeq tauBarSeq k)
              (rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq
                tauBarSeq k))) := by
  obtain ⟨kTau, tauBar, htau_pos, htau_eq⟩ := bounded_tauBar hErr hBnd hS hSig hRun
  obtain ⟨xiD, hxiD, hdm⟩ := dBar_sq_le_delta_m hErr hBnd hS hSig hRun
  obtain ⟨kJ, epsD, hepsD, hd⟩ := exists_pos_ub_epskd hErr hBnd hS hSig hRun
  obtain ⟨gSup, JSup, hg_pos, hJ_pos, hgJ⟩ := trueGrad_trueJac_bdd_of_assumptionSBounded hErr hS μ
  let k0 := max kTau kJ
  refine ⟨⟨k0, xiD, epsD, gSup, JSup, tauBar, hxiD, hepsD, hg_pos, hJ_pos, htau_pos,
    fun k hk ↦ htau_eq k ((le_max_left kTau kJ).trans hk), hdm, fun j hj ↦ ?_⟩, ?_⟩
  · have hc := cor_m1_m2_bound_of_epsD hErr hRun ((le_max_right kTau kJ).trans hj) hd
      (hgJ j).1 (hgJ j).2
    exact ⟨hd j ((le_max_right kTau kJ).trans hj), hc.1, hc.2, (hgJ j).1, (hgJ j).2⟩
  · intro k0' xiD' epsD' gSup' JSup' tauBar' hxiD' htau_eq' hdm' hd' hg' hJ'
    obtain ⟨k, hk, hstat, _⟩ := thm_main1_part2_of_bounds hErr hBnd hS hTrial hRun hLJ hlipG hlipJ
      hxiD' htau_eq' hdm' hd' hg' hJ'
    exact ⟨k, hk, hstat⟩

/-- Iteration-independent stationarity guarantee under `AssumptionErr0`, `AssumptionBounded`,
`AssumptionSBounded`, `AssumptionSigmaJ`, `TrialSegInDomain`, and `IsAlgoRun`, proving both
existence of positive Lipschitz and uniform bound constants and the threshold for all valid
constants. -/
theorem thm_main1_part2 (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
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
      (∀ (k0 : ℕ) (xiD epsD gSup JSup tauBar : ℝ), 0 < xiD →
        (∀ k, k0 ≤ k → tauBarSeq k = tauBar) →
        (∀ k, xiD * ‖dBarSeq k‖ ^ 2 ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
          (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) →
        (∀ j, k0 ≤ j → ‖dBarSeq j - dSeq j‖ ≤ epsD) →
        (∀ k, k0 ≤ k → ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup) →
        (∀ k, k0 ≤ k → ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) →
        ∃ k : ℕ, k0 ≤ k ∧
          modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
              (P.trueBarrierJac (zSeq k)) (dBarSeq k) tauBar ≤
            max (rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k)
              (max (rhoTwoFormula P ε μ xiD epsD gSup JSup zSeq dBarSeq tauSeq tauBarSeq k)
                (rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq
                  tauBarSeq k))) := by
  obtain ⟨Lg, hLg, hlipG⟩ := hErr.lipschitz_trueGrad0
  obtain ⟨LJ, hLJ, hlipJ⟩ := hErr.lipschitz_trueJacI
  exact ⟨⟨Lg, LJ, hLg, hLJ, hlipG, hlipJ⟩, fun _ _ hLJ' hlipG' hlipJ' ↦
    thm_main1_part2_of_lipschitz hErr hBnd hS hSig hTrial hRun hLJ' hlipG' hlipJ'⟩

/-- Explicit-Lipschitz combined main convergence theorem uniting both the preliminary and
iteration-independent stationarity bounds (with both existence and universal validity over uniform
bound constants). -/
theorem thm_main1_of_lipschitz (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖) :
    (∃ k : ℕ,
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ≤
        max
          (2 * (p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
              (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k) /
            (1 - p.etaPhi))
          (max (-2 * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k)
            (4 * (4 + 2 * p.zeta) * epsk ε tauSeq k /
              (hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k *
                p.etaPhi)))) ∧
    (AssumptionSigmaJ O ε zSeq →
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
      (∀ (k0 : ℕ) (xiD epsD gSup JSup tauBar : ℝ), 0 < xiD →
        (∀ k, k0 ≤ k → tauBarSeq k = tauBar) →
        (∀ k, xiD * ‖dBarSeq k‖ ^ 2 ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
          (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) →
        (∀ j, k0 ≤ j → ‖dBarSeq j - dSeq j‖ ≤ epsD) →
        (∀ k, k0 ≤ k → ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup) →
        (∀ k, k0 ≤ k → ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) →
        ∃ k : ℕ, k0 ≤ k ∧
          modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
              (P.trueBarrierJac (zSeq k)) (dBarSeq k) tauBar ≤
            max (rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k)
              (max (rhoTwoFormula P ε μ xiD epsD gSup JSup zSeq dBarSeq tauSeq tauBarSeq k)
                (rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq
                  tauBarSeq k)))) :=
  ⟨thm_main1_part1_of_lipschitz hErr hBnd hS hTrial hRun hLJ hlipG hlipJ,
    fun hSig ↦ thm_main1_part2_of_lipschitz hErr hBnd hS hSig hTrial hRun hLJ hlipG hlipJ⟩

/-- Combined main convergence theorem under `AssumptionErr0`, `AssumptionBounded`,
`AssumptionSBounded`, `TrialSegInDomain`, and `IsAlgoRun`, with zero auxiliary Lipschitz constant
binders, proving both existence of positive Lipschitz and uniform bound constants and the
preliminary and iteration-independent thresholds for all valid constants. -/
theorem thm_main1 (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    (∃ (Lg LJ : ℝ), 0 < Lg ∧ 0 < LJ ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖) ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)) ∧
    ∀ (Lg LJ : ℝ), 0 ≤ LJ →
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖) →
      (∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖) →
      (∃ k : ℕ,
        modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
            (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ≤
          max
            (2 * (p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
                (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k) /
              (1 - p.etaPhi))
            (max (-2 * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k)
              (4 * (4 + 2 * p.zeta) * epsk ε tauSeq k /
                (hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k *
                  p.etaPhi)))) ∧
      (AssumptionSigmaJ O ε zSeq →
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
        (∀ (k0 : ℕ) (xiD epsD gSup JSup tauBar : ℝ), 0 < xiD →
          (∀ k, k0 ≤ k → tauBarSeq k = tauBar) →
          (∀ k, xiD * ‖dBarSeq k‖ ^ 2 ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
            (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) →
          (∀ j, k0 ≤ j → ‖dBarSeq j - dSeq j‖ ≤ epsD) →
          (∀ k, k0 ≤ k → ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup) →
          (∀ k, k0 ≤ k → ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) →
          ∃ k : ℕ, k0 ≤ k ∧
            modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
                (P.trueBarrierJac (zSeq k)) (dBarSeq k) tauBar ≤
              max (rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k)
                (max (rhoTwoFormula P ε μ xiD epsD gSup JSup zSeq dBarSeq tauSeq tauBarSeq k)
                  (rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq
                    tauBarSeq k)))) := by
  obtain ⟨Lg, hLg, hlipG⟩ := hErr.lipschitz_trueGrad0
  obtain ⟨LJ, hLJ, hlipJ⟩ := hErr.lipschitz_trueJacI
  exact ⟨⟨Lg, LJ, hLg, hLJ, hlipG, hlipJ⟩, fun _ _ hLJ' hlipG' hlipJ' ↦
    thm_main1_of_lipschitz hErr hBnd hS hTrial hRun hLJ' hlipG' hlipJ'⟩

end MainConvergenceProofs

end MainConvergenceTheorem

end

end Papers.arxiv_2502_11302
