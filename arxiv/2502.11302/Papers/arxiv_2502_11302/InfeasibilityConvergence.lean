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

public import Papers.arxiv_2502_11302.MainConvergence

/-!
# Gradient-Infeasibility Stationarity Theorem (`arXiv:2502.11302v1`)

Formalizes the appendix convergence guarantee `Theorem 2` (`(53)`,
`(54)`, `(55)`) establishing that, without Jacobian
singular-value or noise-level assumptions, at least one iterate drives the gradient-infeasibility
measure `‖J̄_kᵀ c̄_k‖^2` below a noise-dependent threshold.

## Main declarations

- Step-size threshold and error condition: `checkAlphaSeq`, `errCondJc`.
- Sufficient Armijo interval: `lb_on_alpha_check`.
- Gradient-infeasibility convergence theorem: `thm_Jc_of_constants`, `thm_Jc_of_lipschitz`,
  `thm_Jc`.

## Source correspondence

* `appendix.tex` (`arXiv:2502.11302v1`), `appendix.tex:3-63`:
  `Theorem 2`, `(53)`, `(54)`,
  `(55)`.

## Formalization notes

* Trial-segment containment (`appendix.tex:3`, `README.md#formalization-notes`): requires explicit
  `TrialSegInDomain` so that line-search trial segments remain inside `X`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

section AppendixConvergence

variable {n q : ℕ}

/-- Explicit Armijo step-size threshold `\check{α}_k` for the gradient-infeasibility stationarity
bound. -/
def checkAlphaSeq (P : NlpProblem n q) (μ Lg LJ xiThree xiFour : ℝ) (p : AlgoParams)
    (zSeq dSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq alphaMaxSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  let jtNormSq :=
    ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2
  min
    ((1 / (4 * xiTwo Lg LJ μ p.etaS (tauSeq k))) *
      ((1 - p.etaPhi) * xiThree * jtNormSq /
        (xiFour * (‖uBarSeq k‖ ^ 2 + jtNormSq) + ‖epskd dSeq dBarSeq k‖ ^ 2)))
    (alphaMaxSeq k)

theorem checkAlphaSeq_def (P : NlpProblem n q) (μ Lg LJ xiThree xiFour : ℝ) (p : AlgoParams)
    (zSeq dSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq alphaMaxSeq : ℕ → ℝ) (k : ℕ) :
    checkAlphaSeq P μ Lg LJ xiThree xiFour p zSeq dSeq uBarSeq dBarSeq tauSeq alphaMaxSeq k =
      let jtNormSq :=
        ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2
      min
        ((1 / (4 * xiTwo Lg LJ μ p.etaS (tauSeq k))) *
          ((1 - p.etaPhi) * xiThree * jtNormSq /
            (xiFour * (‖uBarSeq k‖ ^ 2 + jtNormSq) + ‖epskd dSeq dBarSeq k‖ ^ 2)))
        (alphaMaxSeq k) := by rfl

/-- Model-reduction error condition ensuring Armijo acceptance up to `checkAlphaSeq`. -/
@[expose] def errCondJc (P : NlpProblem n q) (O : NoisyOracle n q) (μ xiThree : ℝ) (p : AlgoParams)
    (zSeq dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ)
    (k : ℕ) : Prop :=
  p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
      (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k ≤
    (1 / 2 : ℝ) * (1 - p.etaPhi) * xiThree *
      ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2

theorem errCondJc_def (P : NlpProblem n q) (O : NoisyOracle n q) (μ xiThree : ℝ) (p : AlgoParams)
    (zSeq dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ)
    (k : ℕ) :
    errCondJc P O μ xiThree p zSeq dSeq dBarSeq tauSeq tauBarSeq k ↔
      p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
          (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k ≤
        (1 / 2 : ℝ) * (1 - p.etaPhi) * xiThree *
          ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2 :=
  by rfl

section AppendixConvergenceProofs

variable {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams} {μ : ℝ}
  {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)}
  {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ} {Lg LJ : ℝ}

/-- Sufficient Armijo step-size interval `[0, checkAlphaSeq k]` whenever `errCondJc` and the
step-norm equivalence bounds hold at iteration `k`. -/
theorem lb_on_alpha_check (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)
    {k : ℕ} {xiThree xiFour : ℝ} (h3 : 0 < xiThree) (h4 : 0 < xiFour)
    (hdm : xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2 +
      ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) ≤
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k))
    (hd : ‖dBarSeq k‖ ^ 2 ≤ xiFour * (‖uBarSeq k‖ ^ 2 +
      ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2))
    (hcond : errCondJc P O μ xiThree p zSeq dSeq dBarSeq tauSeq tauBarSeq k) :
    ∀ α ∈ Set.Icc 0
      (checkAlphaSeq P μ Lg LJ xiThree xiFour p zSeq dSeq uBarSeq dBarSeq tauSeq alphaMaxSeq k),
      SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) α (zSeq k) (dSeq k) := by
  intro α hα
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · exact armijo_zero hRun k
  · have hα_chk := hα.2
    rw [checkAlphaSeq_def] at hα_chk; dsimp only at hα_chk; rw [le_min_iff] at hα_chk
    have hα_max : α ∈ Set.Ioc 0 (alphaMaxSeq k) := ⟨hα_pos, hα_chk.2⟩
    let jtNormSq :=
      ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2
    let den := xiFour * (‖uBarSeq k‖ ^ 2 + jtNormSq) + ‖epskd dSeq dBarSeq k‖ ^ 2
    let xi2 := xiTwo Lg LJ μ p.etaS (tauSeq k)
    have hxi_nn : 0 ≤ xi2 := by
      dsimp only [xi2]; rw [xiTwo_def]
      exact le_max_of_le_right (div_nonneg (mul_nonneg (hRun.tauSeq_nonneg k) hRun.mu_pos.le)
        (sub_pos.mpr hRun.params_inRange.etaS_lt_one).le)
    have hden_nn : 0 ≤ den := by dsimp only [den, jtNormSq]; positivity
    have hxi_pos : 0 < xi2 := by
      by_contra hle
      have h0 : xi2 = 0 := le_antisymm (not_lt.mp hle) hxi_nn
      have hq := hα_chk.1
      change α ≤ (1 / (4 * xi2)) * ((1 - p.etaPhi) * xiThree * jtNormSq / den) at hq
      rw [h0, mul_zero, div_zero, zero_mul] at hq; linarith
    have hden_pos : 0 < den := by
      by_contra hle
      have h0 : den = 0 := le_antisymm (not_lt.mp hle) hden_nn
      have hq := hα_chk.1
      change α ≤ (1 / (4 * xi2)) * ((1 - p.etaPhi) * xiThree * jtNormSq / den) at hq
      rw [h0, div_zero, mul_zero] at hq; linarith
    have hmul_chk : α * (4 * xi2 * den) ≤ (1 - p.etaPhi) * xiThree * jtNormSq := by
      have h1 : α ≤ (1 - p.etaPhi) * xiThree * jtNormSq / (4 * xi2 * den) := by
        refine hα_chk.1.trans_eq ?_; dsimp only [xi2, jtNormSq, den]
        field_simp [hxi_pos.ne', hden_pos.ne']
      exact (le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hxi_pos) hden_pos)).mp h1
    have hd_sq : ‖dSeq k‖ ^ 2 ≤ 2 * (‖dBarSeq k‖ ^ 2 + ‖epskd dSeq dBarSeq k‖ ^ 2) := by
      refine norm_add_sq_le_two_mul (dSeq k) (dBarSeq k) ?_
      rw [epskd_def, norm_sub_rev]
    have hquad : xi2 * α ^ 2 * ‖dSeq k‖ ^ 2 ≤
        (1 / 2 : ℝ) * α * (1 - p.etaPhi) * (xiThree * jtNormSq) := by
      have h1 : xi2 * α ^ 2 * ‖dSeq k‖ ^ 2 ≤ 2 * xi2 * α ^ 2 * den := by
        have hde : 2 * (‖dBarSeq k‖ ^ 2 + ‖epskd dSeq dBarSeq k‖ ^ 2) ≤ 2 * den := by
          dsimp only [den, jtNormSq]; linarith only [hd]
        calc xi2 * α ^ 2 * ‖dSeq k‖ ^ 2
            ≤ xi2 * α ^ 2 * (2 * (‖dBarSeq k‖ ^ 2 + ‖epskd dSeq dBarSeq k‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hd_sq (mul_nonneg hxi_nn (sq_nonneg α))
          _ ≤ xi2 * α ^ 2 * (2 * den) :=
              mul_le_mul_of_nonneg_left hde (mul_nonneg hxi_nn (sq_nonneg α))
          _ = 2 * xi2 * α ^ 2 * den := by ring
      have h2 : 2 * xi2 * α ^ 2 * den = ((1 / 2 : ℝ) * α) * (α * (4 * xi2 * den)) := by ring
      have h3 : ((1 / 2 : ℝ) * α) * (α * (4 * xi2 * den)) ≤
          ((1 / 2 : ℝ) * α) * ((1 - p.etaPhi) * xiThree * jtNormSq) :=
        mul_le_mul_of_nonneg_left hmul_chk (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hα_pos.le)
      linarith only [h1, h2, h3]
    have hdm_jt : xiThree * jtNormSq ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
        (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) := by
      have hu_nn : 0 ≤ xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2) :=
        mul_nonneg h3.le (mul_nonneg (hRun.tauBarSeq_nonneg k) (sq_nonneg _))
      dsimp only [jtNormSq] at *; linarith only [hdm, hu_nn]
    rw [errCondJc_def, mul_assoc ((1 / 2 : ℝ) * (1 - p.etaPhi))] at hcond
    dsimp only [xi2, jtNormSq] at hquad
    exact armijo_of_err_quad_drop hErr hRun hTrial hLJ hlipG hlipJ hα_max hdm_jt hcond hquad

/-- Explicit-constant form of the gradient-infeasibility stationarity theorem: for given positive
step-equivalence constants `(xiThree, xiFour)` and Lipschitz constants `(Lg, LJ)`, some iterate `k`
satisfies the upper bound on `‖J̄_kᵀ c̄_k‖^2`. -/
theorem thm_Jc_of_constants (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)
    {xiThree xiFour : ℝ} (h3 : 0 < xiThree) (h4 : 0 < xiFour)
    (hdm : ∀ k : ℕ,
      xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2 +
        ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) ≤
        modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k))
    (hd : ∀ k : ℕ, ‖dBarSeq k‖ ^ 2 ≤ xiFour * (‖uBarSeq k‖ ^ 2 +
      ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2)) :
    ∃ k : ℕ,
      ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2 ≤
        max
          (2 * (p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
              (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k) /
            ((1 - p.etaPhi) * xiThree))
          (max (-2 * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k / xiThree)
            (8 * (2 + p.zeta) * epsk ε tauSeq k /
              (checkAlphaSeq P μ Lg LJ xiThree xiFour p zSeq dSeq uBarSeq dBarSeq tauSeq
                alphaMaxSeq k * p.etaPhi * xiThree))) := by
  by_contra hno; push Not at hno
  refine false_of_trueMerit_step_drop hErr hS hRun 0 fun k _ ↦ ?_
  have hp := hRun.params_inRange
  have h1 := sub_pos.mpr hp.etaPhi_lt_one
  have hk := hno k
  let jtNormSq :=
    ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2
  let αChk :=
    checkAlphaSeq P μ Lg LJ xiThree xiFour p zSeq dSeq uBarSeq dBarSeq tauSeq alphaMaxSeq k
  have hc1 : 2 * (p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
        (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k) /
      ((1 - p.etaPhi) * xiThree) < jtNormSq :=
    (le_max_left _ _).trans_lt hk
  have hc2 : -2 * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k / xiThree < jtNormSq :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hk
  have hc3 : 8 * (2 + p.zeta) * epsk ε tauSeq k / (αChk * p.etaPhi * xiThree) < jtNormSq :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hk
  have hjt_nn : 0 ≤ jtNormSq := by dsimp only [jtNormSq]; positivity
  have hchk_pos : 0 < αChk := by
    by_contra hchk0
    have hα0 : αChk ≤ 0 := not_lt.mp hchk0
    have hxi_pos : 0 < xiTwo Lg LJ μ p.etaS (tauSeq k) := xiTwo_pos_of_run hBnd hRun Lg LJ k
    have hden_pos :
        0 < xiFour * (‖uBarSeq k‖ ^ 2 + jtNormSq) + ‖epskd dSeq dBarSeq k‖ ^ 2 := by
      by_contra hle
      have h0 : jtNormSq = 0 := by
        have hle' : xiFour * (‖uBarSeq k‖ ^ 2 + jtNormSq) +
            ‖epskd dSeq dBarSeq k‖ ^ 2 ≤ 0 := not_lt.mp hle
        have hj0 : xiFour * jtNormSq ≤ 0 := by
          nlinarith [sq_nonneg ‖uBarSeq k‖, sq_nonneg ‖epskd dSeq dBarSeq k‖]
        exact le_antisymm (nonpos_of_mul_nonpos_right hj0 h4) hjt_nn
      have hchk_eq0 : αChk = 0 := by
        dsimp only [αChk]; rw [checkAlphaSeq_def]; dsimp only
        change min ((1 / (4 * xiTwo Lg LJ μ p.etaS (tauSeq k))) *
          ((1 - p.etaPhi) * xiThree * jtNormSq / _)) (alphaMaxSeq k) = 0
        rw [h0, mul_zero, zero_div, mul_zero]; exact min_eq_left (hRun.alphaMaxSeq_pos k).le
      rw [hchk_eq0, zero_mul, zero_mul, div_zero] at hc3
      change _ < jtNormSq at hc3; rw [h0] at hc3; exact lt_irrefl 0 hc3
    have hjt0 : jtNormSq ≤ 0 := by
      dsimp only [αChk] at hα0; rw [checkAlphaSeq_def] at hα0; dsimp only at hα0
      rw [min_le_iff] at hα0
      rcases hα0 with hq | hmax
      · have hnum_nonpos : (1 - p.etaPhi) * xiThree * jtNormSq ≤ 0 := by
          have hq' := (mul_nonpos_iff.mp hq).resolve_right (fun h ↦
            (div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hxi_pos)).not_ge h.1)
          exact ((div_nonpos_iff.mp hq'.2).resolve_left (fun h ↦ hden_pos.not_ge h.2)).1
        exact nonpos_of_mul_nonpos_right hnum_nonpos (mul_pos h1 h3)
      · exact False.elim (hmax.not_gt (hRun.alphaMaxSeq_pos k))
    have hjt_eq0 : jtNormSq = 0 := le_antisymm hjt0 hjt_nn
    have hchk_eq0 : αChk = 0 := by
      dsimp only [αChk]; rw [checkAlphaSeq_def]; dsimp only
      change min ((1 / (4 * xiTwo Lg LJ μ p.etaS (tauSeq k))) *
        ((1 - p.etaPhi) * xiThree * jtNormSq / _)) (alphaMaxSeq k) = 0
      rw [hjt_eq0, mul_zero, zero_div, mul_zero]; exact min_eq_left (hRun.alphaMaxSeq_pos k).le
    rw [hchk_eq0, zero_mul, zero_mul, div_zero] at hc3
    change _ < jtNormSq at hc3; rw [hjt_eq0] at hc3; exact lt_irrefl 0 hc3
  have hcond : errCondJc P O μ xiThree p zSeq dSeq dBarSeq tauSeq tauBarSeq k := by
    rw [errCondJc_def]; have hmul := (div_lt_iff₀ (mul_pos h1 h3)).mp hc1
    change _ ≤ (1 / 2 : ℝ) * (1 - p.etaPhi) * xiThree * jtNormSq; linarith only [hmul]
  have hArm := lb_on_alpha_check hErr hRun hTrial hLJ hlipG hlipJ h3 h4 (hdm k) (hd k) hcond
  have hα_ge := alphaSeq_ge_half_of_armijo hRun hchk_pos
    (by dsimp only [αChk]; rw [checkAlphaSeq_def]; exact min_le_right _ _) hArm
  have hstep := trueMerit_step_le_of_armijo hErr hRun k
  have hm_pos := (well_defined_run hBnd hRun k).2.2
  have h1' : -p.etaPhi * alphaSeq k * modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k))
      (O.barrierJac (zSeq k)) (dSeq k) (tauSeq k) ≤
      -(1 / 2 : ℝ) * αChk * p.etaPhi * modelRed (O.barrierGrad μ (zSeq k))
        (O.barrierCon (zSeq k)) (O.barrierJac (zSeq k)) (dSeq k) (tauSeq k) := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα_ge hp.etaPhi_pos.le) hm_pos.le
    linarith only [this]
  have h1_true : -(1 / 2 : ℝ) * αChk * p.etaPhi *
      modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k)) (O.barrierJac (zSeq k))
        (dSeq k) (tauSeq k) =
      -(1 / 2 : ℝ) * αChk * p.etaPhi *
        modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) +
        -(1 / 2 : ℝ) * αChk * p.etaPhi * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k := by
    rw [modelRed_noisy_eq_trueBar_add_ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k]; ring
  have hdm_jt : xiThree * jtNormSq ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
      (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) := by
    have hu_nn : 0 ≤ xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2) :=
      mul_nonneg h3.le (mul_nonneg (hRun.tauBarSeq_nonneg k) (sq_nonneg _))
    dsimp only [jtNormSq] at *; linarith only [hdm k, hu_nn]
  have hdm_term : -(1 / 2 : ℝ) * αChk * p.etaPhi * modelRed (P.trueBarrierGrad μ (zSeq k))
        (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ≤
      -(1 / 2 : ℝ) * αChk * p.etaPhi * (xiThree * jtNormSq) := by
    have hm := mul_le_mul_of_nonneg_left hdm_jt
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hchk_pos.le) hp.etaPhi_pos.le)
    linarith only [hm]
  have hekm_lt : -(1 / 2 : ℝ) * αChk * p.etaPhi * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k <
      (1 / 4 : ℝ) * αChk * p.etaPhi * (xiThree * jtNormSq) := by
    have hmul2 :
        -Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k < (1 / 2 : ℝ) * (xiThree * jtNormSq) := by
      have hm := (div_lt_iff₀ h3).mp hc2; linarith only [hm]
    have hpos : 0 < (1 / 2 : ℝ) * αChk * p.etaPhi :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hchk_pos) hp.etaPhi_pos
    have := mul_lt_mul_of_pos_left hmul2 hpos; linarith only [this]
  have heps_lt : -(1 / 4 : ℝ) * αChk * p.etaPhi * (xiThree * jtNormSq) <
      -(4 + 2 * p.zeta) * epsk ε tauSeq k := by
    have hm := (div_lt_iff₀ (mul_pos (mul_pos hchk_pos hp.etaPhi_pos) h3)).mp hc3
    linarith only [hm]
  linarith only [hstep, h1', h1_true, hdm_term, hekm_lt, heps_lt]

/-- Explicit-Lipschitz gradient-infeasibility convergence theorem under `AssumptionErr0`,
`AssumptionBounded`, `AssumptionSBounded`, `TrialSegInDomain`, and `IsAlgoRun`, proving both
existence of positive step-equivalence constants `(xiThree, xiFour)` and the bound for all valid
`(xiThree, xiFour)`. -/
theorem thm_Jc_of_lipschitz (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖) :
    (∃ xiThree xiFour : ℝ, 0 < xiThree ∧ 0 < xiFour ∧
      ∀ k : ℕ,
        xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2 +
          ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) ≤
          modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
            (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ∧
        ‖dBarSeq k‖ ^ 2 ≤ xiFour * (‖uBarSeq k‖ ^ 2 +
          ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2)) ∧
    (∀ xiThree xiFour : ℝ, 0 < xiThree → 0 < xiFour →
      (∀ k : ℕ,
        xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2 +
          ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) ≤
          modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
            (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) →
      (∀ k : ℕ, ‖dBarSeq k‖ ^ 2 ≤ xiFour * (‖uBarSeq k‖ ^ 2 +
        ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2)) →
      ∃ k : ℕ,
        ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2 ≤
          max
            (2 * (p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
                (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k) /
              ((1 - p.etaPhi) * xiThree))
            (max (-2 * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k / xiThree)
              (8 * (2 + p.zeta) * epsk ε tauSeq k /
                (checkAlphaSeq P μ Lg LJ xiThree xiFour p zSeq dSeq uBarSeq dBarSeq tauSeq
                  alphaMaxSeq k * p.etaPhi * xiThree)))) :=
  ⟨delta_m_1 hErr hBnd hS hRun, fun _ _ h3' h4' hdm' hd' ↦
    thm_Jc_of_constants hErr hBnd hS hTrial hRun hLJ hlipG hlipJ h3' h4' hdm' hd'⟩

/-- Gradient-infeasibility stationarity theorem under `AssumptionErr0`, `AssumptionBounded`,
`AssumptionSBounded`, `TrialSegInDomain`, and `IsAlgoRun`, proving both existence of positive
Lipschitz and step-equivalence constants `(Lg, LJ, xiThree, xiFour)` and the bound for all valid
constants. -/
theorem thm_Jc (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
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
      (∃ xiThree xiFour : ℝ, 0 < xiThree ∧ 0 < xiFour ∧
        ∀ k : ℕ,
          xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2 +
            ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) ≤
            modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
              (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ∧
          ‖dBarSeq k‖ ^ 2 ≤ xiFour * (‖uBarSeq k‖ ^ 2 +
            ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2)) ∧
      (∀ xiThree xiFour : ℝ, 0 < xiThree → 0 < xiFour →
        (∀ k : ℕ,
          xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2 +
            ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) ≤
            modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
              (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) →
        (∀ k : ℕ, ‖dBarSeq k‖ ^ 2 ≤ xiFour * (‖uBarSeq k‖ ^ 2 +
          ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2)) →
        ∃ k : ℕ,
          ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2 ≤
            max
              (2 * (p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
                  (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k) /
                ((1 - p.etaPhi) * xiThree))
              (max (-2 * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k / xiThree)
                (8 * (2 + p.zeta) * epsk ε tauSeq k /
                  (checkAlphaSeq P μ Lg LJ xiThree xiFour p zSeq dSeq uBarSeq dBarSeq tauSeq
                    alphaMaxSeq k * p.etaPhi * xiThree)))) := by
  obtain ⟨Lg, hLg, hlipG⟩ := hErr.lipschitz_trueGrad0
  obtain ⟨LJ, hLJ, hlipJ⟩ := hErr.lipschitz_trueJacI
  exact ⟨⟨Lg, LJ, hLg, hLJ, hlipG, hlipJ⟩, fun _ _ hLJ' hlipG' hlipJ' ↦
    thm_Jc_of_lipschitz hErr hBnd hS hTrial hRun hLJ' hlipG' hlipJ'⟩

end AppendixConvergenceProofs

end AppendixConvergence

end

end Papers.arxiv_2502_11302
