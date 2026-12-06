module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minseok Kim, Yeongjong Kim, Yeoneung Kim,
   "Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models",
   arXiv:2502.19890 (v1), https://arxiv.org/abs/2502.19890, DOI:
   https://doi.org/10.3934/mbe.2025059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19890.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Eradication Time, Boundary Values, and Dynamic Programming Principle

This module formalizes the eradication time $u^r(x, y)$, the minimum eradication time value
function $u(x, y)$, the positive hitting-time characterization, closed-form boundary evaluations,
and the dynamic programming principles from Sections 2.1 and 2.2 of Kim, Kim, and Kim,
*Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models*
(`arXiv:2502.19890v1`), together with the counterexample and sharp repair for the unshifted
display identity `(2.2)`.

## Main declarations

* `Papers.arxiv_2502_19890.eradicationSet`, `eradicationTime`, `minEradicationTime`: canonical
  eradication time $u^r(x, y)$ and minimum eradication time $u(x, y)$.
* `Papers.arxiv_2502_19890.isLeast_eradicationTime`, `eradicationTime_le_div`,
  `eradicationTime_eq_hittingTime_of_gt`: attainment, uniform upper bound
  $u^r(x, y) \le (x + y) / (\gamma \mu)$, and positive hitting-time equivalence on $\{y > \mu\}$.
* `Papers.arxiv_2502_19890.eradicationTime_zero_left`, `minEradicationTime_zero_left`,
  `eradicationTime_eq_zero_of_le`, `minEradicationTime_threshold`: boundary values on
  $\{0\} \times [\mu, \infty)$ and $[0, \gamma / \beta] \times \{\mu\}$.
* `Papers.arxiv_2502_19890.eradicationTime_eq_add_shift`,
  `eradicationTime_immediateControl_dpp`, `eradicationTime_bangBangControl_eq`,
  `minEradicationTime_dpp`: exact time-shifted trajectory dynamic programming identity,
  autonomous $r_0$ dynamic programming identity, bang-bang switching decomposition, and
  value-function dynamic programming principle.
* `Papers.arxiv_2502_19890.not_eradicationTime_unshifted_dpp`,
  `unshifted_dpp_standing_nonvacuous`: counterexample to literal unshifted equation `(2.2)` for
  bang-bang controls and standing-hypothesis non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2502.19890v1`):
  - Section 2.1 (`\label{sec:prelim}`, lines 158–198): `u^r(x, y)` (`eradicationTime`,
    `eradicationTime_eq_hittingTime_of_gt`), `\eqref{eq:babyDPP}` (`eradicationTime_eq_add_shift`,
    `minEradicationTime_dpp`, `not_eradicationTime_unshifted_dpp`), `\eqref{eq:value_function}`
    (`minEradicationTime`), and boundary values (`minEradicationTime_zero_left`,
    `minEradicationTime_threshold`).
  - Section 2.2 (lines 229–232): `\eqref{eq:r0}` (`eradicationTime_immediateControl_dpp`).

## Formalization Notes

Equation `(2.2)` (`\label{eq:babyDPP}`, `main.tex:173`) writes
$u^r(x, y) = t + u^r(S^r(t), I^r(t))$ without shifting the open-loop control $r$ by $t$. For
non-autonomous admissible controls in $\mathcal{U}$ (such as $r_\tau$ with $\tau > 0$), the
remaining trajectory follows $s \mapsto r(s + t)$, so the unshifted identity fails
(`not_eradicationTime_unshifted_dpp`); the sharp time-shifted identity is proved in
`eradicationTime_eq_add_shift`.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2502_19890

/-! ### 5. Eradication Time, Minimum Eradication Time, and Boundary Evaluations -/

/-- Set of candidate eradication times $\{t \ge 0 : \forall s \ge t,\, I^r(s) \le \mu\}$. -/
def eradicationSet (β γ μ : ℝ) (r : ℝ → ℝ) (x y : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∀ s ≥ t, controlledSIRI β γ r x y s ≤ μ}

/-- Eradication time $u^r(x, y) := \inf \{t \ge 0 : \forall s \ge t,\, I^r(s) \le \mu\}$
(`main.tex:100, 160`). -/
noncomputable def eradicationTime (β γ μ : ℝ) (r : ℝ → ℝ) (x y : ℝ) : ℝ :=
  sInf (eradicationSet β γ μ r x y)

/-- Minimum eradication time value function $u(x, y) := \inf_{r \in \mathcal{U}} u^r(x, y)$
(`\eqref{eq:value_function}`). -/
noncomputable def minEradicationTime (β γ μ x y : ℝ) : ℝ :=
  sInf ((fun r ↦ eradicationTime β γ μ r x y) '' admissibleControls)

/-- Definitional expansion of `eradicationSet`. -/
lemma eradicationSet_def (β γ μ : ℝ) (r : ℝ → ℝ) (x y : ℝ) :
    eradicationSet β γ μ r x y =
      {t | 0 ≤ t ∧ ∀ s ≥ t, controlledSIRI β γ r x y s ≤ μ} := by rfl

/-- Definitional expansion of `eradicationTime`. -/
lemma eradicationTime_def (β γ μ : ℝ) (r : ℝ → ℝ) (x y : ℝ) :
    eradicationTime β γ μ r x y = sInf (eradicationSet β γ μ r x y) := by rfl

/-- Definitional expansion of `minEradicationTime`. -/
lemma minEradicationTime_def (β γ μ x y : ℝ) :
    minEradicationTime β γ μ x y =
      sInf ((fun r ↦ eradicationTime β γ μ r x y) '' admissibleControls) := by rfl

/-- Integral dissipation bound $\gamma \int_0^t I^r(s)\,ds \le x + y$ for all $t \ge 0$. -/
theorem gamma_mul_integral_controlledSIRI_le {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {t : ℝ} (ht : 0 ≤ t) :
    γ * ∫ s in (0 : ℝ)..t, controlledSIRI β γ r x y s ≤ x + y := by
  have heqS := controlledSIRS_eq_add_integral hβ hγ hr hx hy ht
  have heqI := controlledSIRI_eq_add_integral hβ hγ hr hx hy ht
  have hintS : IntervalIntegrable
      (fun s ↦ -β * controlledSIRS β γ r x y s * controlledSIRI β γ r x y s -
        r s * controlledSIRS β γ r x y s) volume 0 t :=
    (((continuous_const.mul (continuous_controlledSIRS β γ r x y)).mul
      (continuous_controlledSIRI β γ r x y)).intervalIntegrable 0 t).sub
      ((intervalIntegrable_admissibleControl hr le_rfl ht).mul_continuousOn
        (continuous_controlledSIRS β γ r x y).continuousOn)
  have hintI : IntervalIntegrable
      (fun s ↦ β * controlledSIRS β γ r x y s * controlledSIRI β γ r x y s -
        γ * controlledSIRI β γ r x y s) volume 0 t :=
    (((continuous_const.mul (continuous_controlledSIRS β γ r x y)).mul
      (continuous_controlledSIRI β γ r x y)).sub
      (continuous_const.mul (continuous_controlledSIRI β γ r x y))).intervalIntegrable 0 t
  have hsum := intervalIntegral.integral_add hintS hintI
  have hI_int : IntervalIntegrable (fun s ↦ γ * controlledSIRI β γ r x y s) volume 0 t :=
    (continuous_const.mul (continuous_controlledSIRI β γ r x y)).intervalIntegrable 0 t
  have hle_int : ∫ s in (0 : ℝ)..t, (γ * controlledSIRI β γ r x y s) ≤
      ∫ s in (0 : ℝ)..t,
        (-((-β * controlledSIRS β γ r x y s * controlledSIRI β γ r x y s -
            r s * controlledSIRS β γ r x y s) +
          (β * controlledSIRS β γ r x y s * controlledSIRI β γ r x y s -
            γ * controlledSIRI β γ r x y s))) := by
    refine intervalIntegral.integral_mono_on ht hI_int (hintS.add hintI).neg fun s hs ↦ ?_
    have hr0 := ((mem_admissibleControls_iff.mp hr).2 s hs.1).1
    have hs0 := controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) hs.1
    nlinarith
  rw [intervalIntegral.integral_neg, hsum, intervalIntegral.integral_const_mul] at hle_int
  have hS0 := controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) ht
  have hI0 := controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy ht
  linarith

private lemma eradicationSet_bddBelow (β γ μ : ℝ) (r : ℝ → ℝ) (x y : ℝ) :
    BddBelow (eradicationSet β γ μ r x y) :=
  ⟨0, fun _ ht ↦ ht.1⟩

private lemma eradicationSet_isClosed (β γ μ : ℝ) (r : ℝ → ℝ) (x y : ℝ) :
    IsClosed (eradicationSet β γ μ r x y) := by
  have heq : eradicationSet β γ μ r x y =
      Ici 0 ∩ ⋂ q : {q : ℝ // 0 ≤ q}, {t | controlledSIRI β γ r x y (t + q.1) ≤ μ} := by
    ext t
    simp only [eradicationSet, mem_inter_iff, mem_Ici, mem_iInter, mem_ofPred_eq, Subtype.forall]
    refine ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun q hq ↦ hall (t + q) (by linarith)⟩,
      fun ⟨h0, hall⟩ ↦ ⟨h0, fun s hs ↦ ?_⟩⟩
    simpa only [add_sub_cancel] using hall (s - t) (by linarith)
  rw [heq]
  exact isClosed_Ici.inter (isClosed_iInter fun q ↦
    isClosed_le ((continuous_controlledSIRI β γ r x y).comp (continuous_id.add continuous_const))
      continuous_const)

/-- Nonemptiness of `eradicationSet`: for every initial state $(x, y) \in [0, \infty)^2$ and
threshold $\mu > 0$, $I^r$ eventually drops and stays $\le \mu$. -/
theorem eradicationSet_nonempty {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (eradicationSet β γ μ r x y).Nonempty := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · refine ⟨0, le_rfl, fun s hs ↦ ?_⟩
    rw [controlledSIRI_eq_mul_exp hβ hγ hr hx le_rfl hs, zero_mul]
    exact hμ.le
  · set t₁ := (x + y) / (γ * y) + 1
    have ht₁_pos : 0 < t₁ := by positivity
    have hS_lt : controlledSIRS β γ r x y t₁ < γ / β := by
      by_contra hge
      push Not at hge
      have hI_ge : ∀ s ∈ Icc 0 t₁, y ≤ controlledSIRI β γ r x y s := by
        intro s hs
        rw [controlledSIRI_eq_mul_exp hβ hγ hr hx hy_pos.le hs.1]
        have h_int_nn : 0 ≤ ∫ u in (0 : ℝ)..s, (β * controlledSIRS β γ r x y u - γ) := by
          refine intervalIntegral.integral_nonneg hs.1 fun u hu ↦ ?_
          have hSu : γ / β ≤ controlledSIRS β γ r x y u :=
            hge.trans (antitoneOn_controlledSIRS hβ hr x y hu.1 ht₁_pos.le (hu.2.trans hs.2))
          have hmul : β * (γ / β) ≤ β * controlledSIRS β γ r x y u :=
            mul_le_mul_of_nonneg_left hSu hβ.le
          rw [mul_div_cancel₀ γ hβ.ne'] at hmul
          linarith
        nlinarith [Real.one_le_exp h_int_nn]
      have hint_low : t₁ * y ≤ ∫ s in (0 : ℝ)..t₁, controlledSIRI β γ r x y s := by
        calc t₁ * y = ∫ _ in (0 : ℝ)..t₁, y := by simp [smul_eq_mul]
          _ ≤ ∫ s in (0 : ℝ)..t₁, controlledSIRI β γ r x y s :=
            intervalIntegral.integral_mono_on ht₁_pos.le (intervalIntegrable_const)
              ((continuous_controlledSIRI β γ r x y).intervalIntegrable 0 t₁) hI_ge
      have hdiss := gamma_mul_integral_controlledSIRI_le hβ hγ hr hx hy_pos.le ht₁_pos.le
      have hgy : 0 < γ * y := mul_pos hγ hy_pos
      have hprod : γ * (t₁ * y) = x + y + γ * y := by
        dsimp only [t₁]
        field_simp
      nlinarith
    set κ := γ - β * controlledSIRS β γ r x y t₁
    have hκ : 0 < κ := by
      have hmul : β * controlledSIRS β γ r x y t₁ < β * (γ / β) :=
        mul_lt_mul_of_pos_left hS_lt hβ
      rw [mul_div_cancel₀ γ hβ.ne'] at hmul
      dsimp only [κ]
      linarith
    set T := t₁ + max 0 (Real.log ((x + y + 1) / μ) / κ)
    have hT_ge : t₁ ≤ T := le_add_of_nonneg_right (le_max_left _ _)
    refine ⟨T, ht₁_pos.le.trans hT_ge, fun s hs ↦ ?_⟩
    have hs_pos : 0 ≤ s := (ht₁_pos.le.trans hT_ge).trans hs
    have hst₁ : t₁ ≤ s := hT_ge.trans hs
    have hshift := congrArg (coordCLM 1)
      (controlledSIRTraj_add hβ hγ hr hx hy_pos.le ht₁_pos.le (sub_nonneg.mpr hst₁))
    simp only [coordCLM_apply, ← controlledSIRI_def, add_sub_cancel] at hshift
    rw [hshift, controlledSIRI_eq_mul_exp hβ hγ (shift_mem_admissibleControls hr ht₁_pos.le)
      (controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) ht₁_pos.le)
      (controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy_pos.le ht₁_pos.le)
      (sub_nonneg.mpr hst₁)]
    have hI_t₁ : controlledSIRI β γ r x y t₁ ≤ x + y + 1 :=
      (controlledSIRI_le_init_sum hγ hr hx ht₁_pos.le).trans (by linarith)
    have hint_le : ∫ u in (0 : ℝ)..(s - t₁),
        (β * controlledSIRS β γ (fun v ↦ r (v + t₁))
          (controlledSIRS β γ r x y t₁) (controlledSIRI β γ r x y t₁) u - γ) ≤
        -κ * (s - t₁) := by
      calc ∫ u in (0 : ℝ)..(s - t₁),
            (β * controlledSIRS β γ (fun v ↦ r (v + t₁))
              (controlledSIRS β γ r x y t₁) (controlledSIRI β γ r x y t₁) u - γ)
          ≤ ∫ _ in (0 : ℝ)..(s - t₁), (-κ) := by
            refine intervalIntegral.integral_mono_on (sub_nonneg.mpr hst₁)
              (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
                continuous_const).intervalIntegrable _ _)
              intervalIntegrable_const fun u hu ↦ ?_
            have hSu := controlledSIRS_le_init (γ := γ) hβ
              (shift_mem_admissibleControls hr ht₁_pos.le)
              (controlledSIRS β γ r x y t₁) (controlledSIRI β γ r x y t₁) hu.1
            have hmul_u := mul_le_mul_of_nonneg_left hSu hβ.le
            dsimp only [κ]
            linarith
        _ = -κ * (s - t₁) := by simp [smul_eq_mul, mul_comm]
    have hexp_le : Real.exp (∫ u in (0 : ℝ)..(s - t₁),
        (β * controlledSIRS β γ (fun v ↦ r (v + t₁))
          (controlledSIRS β γ r x y t₁) (controlledSIRI β γ r x y t₁) u - γ)) ≤
        μ / (x + y + 1) := by
      have hst_bound : Real.log ((x + y + 1) / μ) / κ ≤ s - t₁ :=
        (le_max_right 0 _).trans (by linarith)
      have hlog_le : -κ * (s - t₁) ≤ Real.log (μ / (x + y + 1)) := by
        have h1 : Real.log ((x + y + 1) / μ) ≤ (s - t₁) * κ :=
          (div_le_iff₀ hκ).mp hst_bound
        have hxy1 : 0 < x + y + 1 := by positivity
        rw [Real.log_div hμ.ne' hxy1.ne', Real.log_div hxy1.ne' hμ.ne'] at *
        linarith
      exact (Real.exp_le_exp.mpr (hint_le.trans hlog_le)).trans_eq
        (Real.exp_log (div_pos hμ (by positivity)))
    calc controlledSIRI β γ r x y t₁ * Real.exp _
        ≤ (x + y + 1) * (μ / (x + y + 1)) :=
          mul_le_mul hI_t₁ hexp_le (Real.exp_nonneg _) (by positivity)
      _ = μ := mul_div_cancel₀ μ (by positivity)

/-- Attainment of `eradicationTime`: $u^r(x, y)$ is the least element of `eradicationSet`. -/
theorem isLeast_eradicationTime {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IsLeast (eradicationSet β γ μ r x y) (eradicationTime β γ μ r x y) :=
  (eradicationSet_isClosed β γ μ r x y).isLeast_csInf
    (eradicationSet_nonempty hβ hγ hμ hr hx hy) (eradicationSet_bddBelow β γ μ r x y)

/-- Nonnegativity $0 \le u^r(x, y)$. -/
theorem eradicationTime_nonneg {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ eradicationTime β γ μ r x y :=
  (isLeast_eradicationTime hβ hγ hμ hr hx hy).1.1

/-- For all $s \ge u^r(x, y)$, the infectious population satisfies $I^r(s) \le \mu$. -/
theorem controlledSIRI_le_of_eradicationTime_le {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) {s : ℝ} (hs : eradicationTime β γ μ r x y ≤ s) :
    controlledSIRI β γ r x y s ≤ μ :=
  (isLeast_eradicationTime hβ hγ hμ hr hx hy).1.2 s hs

/-- Sub-threshold vanishing: if $0 \le x \le \gamma / \beta$ and $0 \le y \le \mu$, then
$I^r(s) \le \mu$ for all $s \ge 0$ and $u^r(x, y) = 0$. -/
theorem eradicationTime_eq_zero_of_le {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ γ / β)
    (hy0 : 0 ≤ y) (hy : y ≤ μ) :
    eradicationTime β γ μ r x y = 0 := by
  have hmem : (0 : ℝ) ∈ eradicationSet β γ μ r x y := by
    refine ⟨le_rfl, fun s hs ↦ ?_⟩
    rw [controlledSIRI_eq_mul_exp hβ hγ hr hx0 hy0 hs]
    have hint_np : ∫ u in (0 : ℝ)..s, (β * controlledSIRS β γ r x y u - γ) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hs fun u hu ↦ neg_nonneg.mpr ?_
      have hSu := (controlledSIRS_le_init (γ := γ) hβ hr x y hu.1).trans hx
      have hmul : β * controlledSIRS β γ r x y u ≤ β * (γ / β) :=
        mul_le_mul_of_nonneg_left hSu hβ.le
      rw [mul_div_cancel₀ γ hβ.ne'] at hmul
      linarith
    calc y * Real.exp _ ≤ y * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hint_np) hy0
      _ = y := mul_one y
      _ ≤ μ := hy
  exact le_antisymm ((isLeast_eradicationTime hβ hγ hμ hr hx0 hy0).2 hmem)
    (eradicationTime_nonneg hβ hγ hμ hr hx0 hy0)

/-- Whenever $y \ge \mu$ and $u^r(x, y) > 0$, we have $I^r(s) > \mu$ on $(0, u^r(x, y))$,
$I^r(u^r(x, y)) = \mu$, and $S^r(u^r(x, y)) \le \gamma / \beta$ (strictly $< \gamma / \beta$ when
$x > 0$). -/
theorem controlledSIRI_gt_and_eq_at_eradicationTime {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x)
    (hy : μ ≤ y) (hT : 0 < eradicationTime β γ μ r x y) :
    (∀ s ∈ Ioo 0 (eradicationTime β γ μ r x y), μ < controlledSIRI β γ r x y s) ∧
      controlledSIRI β γ r x y (eradicationTime β γ μ r x y) = μ ∧
      controlledSIRS β γ r x y (eradicationTime β γ μ r x y) ≤ γ / β := by
  set T := eradicationTime β γ μ r x y
  have hy0 : 0 ≤ y := hμ.le.trans hy
  have hI_le_T : controlledSIRI β γ r x y T ≤ μ :=
    controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr hx hy0 le_rfl
  -- First show `I^r(s) > μ` on `(0, T)` by testing any `s₀ ∈ (0, T)`.
  have hgt_on : ∀ s ∈ Ioo 0 T, μ < controlledSIRI β γ r x y s := by
    intro s₀ hs₀
    by_contra hle₀
    push Not at hle₀
    -- Case-split on whether `{u ∈ Icc 0 s₀ | μ < I^r(u)}` is nonempty.
    by_cases hne : ({u ∈ Icc 0 s₀ | μ < controlledSIRI β γ r x y u}).Nonempty
    · obtain ⟨u₀, ⟨hu₀_0, hu₀_s⟩, hu₀_gt⟩ := hne
      let F : Set ℝ := {u ∈ Icc u₀ s₀ | controlledSIRI β γ r x y u ≤ μ}
      have hF_ne : F.Nonempty := ⟨s₀, ⟨hu₀_s, le_rfl⟩, hle₀⟩
      have hF_bdd : BddBelow F := ⟨u₀, fun _ hu ↦ hu.1.1⟩
      have hF_closed : IsClosed F :=
        isClosed_Icc.inter (isClosed_le (continuous_controlledSIRI β γ r x y) continuous_const)
      set t₁ := sInf F
      have ht₁_mem : t₁ ∈ F := hF_closed.csInf_mem hF_ne hF_bdd
      have ht₁_gt_u₀ : u₀ < t₁ :=
        lt_of_le_of_ne ht₁_mem.1.1 (fun heq ↦ by linarith [heq ▸ ht₁_mem.2])
      have ht₁_pos : 0 < t₁ := lt_of_le_of_lt hu₀_0 ht₁_gt_u₀
      have hI_t₁ : controlledSIRI β γ r x y t₁ = μ := by
        refine le_antisymm ht₁_mem.2 ?_
        by_contra hlt_μ
        push Not at hlt_μ
        have hev := (continuous_controlledSIRI β γ r x y).continuousAt.eventually
          (Iio_mem_nhds hlt_μ)
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, _, hball⟩ := hev
        set v := max u₀ (t₁ - δ / 2)
        have hv_lt : v < t₁ := max_lt ht₁_gt_u₀ (by linarith)
        have hv_dist : dist v t₁ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]
          linarith [le_max_right u₀ (t₁ - δ / 2)]
        exact hv_lt.not_ge (csInf_le hF_bdd ⟨⟨le_max_left _ _, hv_lt.le.trans ht₁_mem.1.2⟩,
          (hball hv_dist).le⟩)
      have hS_t₁ : controlledSIRS β γ r x y t₁ ≤ γ / β := by
        by_contra hS_gt
        push Not at hS_gt
        have hshift := congrArg (coordCLM 1)
          (controlledSIRTraj_add hβ hγ hr hx hy0 hu₀_0 (sub_pos.mpr ht₁_gt_u₀).le)
        simp only [coordCLM_apply, ← controlledSIRI_def, add_sub_cancel] at hshift
        rw [controlledSIRI_eq_mul_exp hβ hγ (shift_mem_admissibleControls hr hu₀_0)
          (controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) hu₀_0)
          (controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy0 hu₀_0)
          (sub_pos.mpr ht₁_gt_u₀).le] at hshift
        have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(t₁ - u₀),
            (β * controlledSIRS β γ (fun v ↦ r (v + u₀))
              (controlledSIRS β γ r x y u₀) (controlledSIRI β γ r x y u₀) u - γ) := by
          refine intervalIntegral.integral_nonneg (sub_pos.mpr ht₁_gt_u₀).le fun u hu ↦ ?_
          have hseq := congrArg (coordCLM 0)
            (controlledSIRTraj_add hβ hγ hr hx hy0 hu₀_0 hu.1)
          simp only [coordCLM_apply, ← controlledSIRS_def] at hseq
          have hSu : γ / β ≤ controlledSIRS β γ (fun v ↦ r (v + u₀))
              (controlledSIRS β γ r x y u₀) (controlledSIRI β γ r x y u₀) u := by
            rw [← hseq]
            exact hS_gt.le.trans (antitoneOn_controlledSIRS hβ hr x y
              (add_nonneg hu₀_0 hu.1) ht₁_pos.le (by linarith [hu.2]))
          have hm := mul_le_mul_of_nonneg_left hSu hβ.le
          rw [mul_div_cancel₀ γ hβ.ne'] at hm
          linarith
        have hI_ge_u₀ : controlledSIRI β γ r x y u₀ ≤ controlledSIRI β γ r x y t₁ := by
          rw [hshift]
          nlinarith [Real.one_le_exp hint_nn, hu₀_gt, hμ]
        linarith [hI_t₁, hu₀_gt]
      have ht₁_erad : t₁ ∈ eradicationSet β γ μ r x y := by
        refine ⟨ht₁_pos.le, fun s hs ↦ ?_⟩
        have hshift := congrArg (coordCLM 1)
          (controlledSIRTraj_add hβ hγ hr hx hy0 ht₁_pos.le (sub_nonneg.mpr hs))
        simp only [coordCLM_apply, ← controlledSIRI_def, add_sub_cancel] at hshift
        rw [hshift]
        have hzero := eradicationTime_eq_zero_of_le hβ hγ hμ
          (shift_mem_admissibleControls hr ht₁_pos.le)
          (controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) ht₁_pos.le) hS_t₁
          (controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy0 ht₁_pos.le) hI_t₁.le
        exact controlledSIRI_le_of_eradicationTime_le hβ hγ hμ
          (shift_mem_admissibleControls hr ht₁_pos.le)
          (controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) ht₁_pos.le)
          (controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy0 ht₁_pos.le)
          (hzero ▸ sub_nonneg.mpr hs)
      exact (lt_of_le_of_lt ht₁_mem.1.2 hs₀.2).not_ge
        ((isLeast_eradicationTime hβ hγ hμ hr hx hy0).2 ht₁_erad)
    · -- Here `I^r ≤ μ` on `[0, s₀]`, forcing `y = μ` and `x ≤ γ / β`.
      have hle_on : ∀ u ∈ Icc 0 s₀, controlledSIRI β γ r x y u ≤ μ := by
        intro u hu
        by_contra hgt_u
        push Not at hgt_u
        exact hne ⟨u, hu, hgt_u⟩
      have hy_eq : y = μ := le_antisymm (by simpa using hle_on 0 ⟨le_rfl, hs₀.1.le⟩) hy
      have hx_le : x ≤ γ / β := by
        by_contra hx_gt
        push Not at hx_gt
        have hS0 : γ / β < controlledSIRS β γ r x y 0 := by simpa using hx_gt
        have hev := (continuous_controlledSIRS β γ r x y).continuousAt.eventually
          (Ioi_mem_nhds hS0)
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        set v := min (s₀ / 2) (δ / 2)
        have hv_pos : 0 < v := lt_min (half_pos hs₀.1) (half_pos hδ)
        have hv_le_s₀ : v ≤ s₀ := (min_le_left _ _).trans (half_le_self hs₀.1.le)
        have hint_pos : 0 < ∫ u in (0 : ℝ)..v, (β * controlledSIRS β γ r x y u - γ) := by
          refine intervalIntegral.integral_pos hv_pos
            (((continuous_const.mul (continuous_controlledSIRS β γ r x y)).sub
              continuous_const).continuousOn)
            (fun u hu ↦ ?_) ⟨0, ⟨le_rfl, hv_pos.le⟩, ?_⟩
          · have hdist : dist u 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
              exact lt_of_le_of_lt (hu.2.trans (min_le_right _ _)) (half_lt_self hδ)
            have hm := mul_lt_mul_of_pos_left (hball hdist) hβ
            rw [mul_div_cancel₀ γ hβ.ne'] at hm
            linarith
          · rw [controlledSIRS_zero]
            have hm := mul_lt_mul_of_pos_left hx_gt hβ
            rw [mul_div_cancel₀ γ hβ.ne'] at hm
            linarith
        have hv_gt_μ : μ < controlledSIRI β γ r x y v := by
          rw [controlledSIRI_eq_mul_exp hβ hγ hr hx hy0 hv_pos.le]
          have hexp_gt : 1 < Real.exp (∫ u in (0 : ℝ)..v, (β * controlledSIRS β γ r x y u - γ)) :=
            Real.one_lt_exp_iff.mpr hint_pos
          have hm := mul_lt_mul_of_pos_left hexp_gt hμ
          nlinarith [hy_eq]
        exact hv_gt_μ.not_ge (hle_on v ⟨hv_pos.le, hv_le_s₀⟩)
      have hT0 := eradicationTime_eq_zero_of_le hβ hγ hμ hr hx hx_le hy0 hy_eq.le
      exact hT.ne' hT0
  -- Second, `I^r(T) = μ` by continuity from `(0, T)`!
  have hI_eq_T : controlledSIRI β γ r x y T = μ := by
    refine le_antisymm hI_le_T ?_
    by_contra hlt_T
    push Not at hlt_T
    have hev := (continuous_controlledSIRI β γ r x y).continuousAt.eventually (Iio_mem_nhds hlt_T)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, _, hball⟩ := hev
    set v := max (T / 2) (T - δ / 2)
    have hv_pos : 0 < v := lt_of_lt_of_le (half_pos hT) (le_max_left _ _)
    have hv_lt : v < T := max_lt (half_lt_self hT) (by linarith)
    have hv_dist : dist v T < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith [le_max_right (T / 2) (T - δ / 2)]
    exact (not_le_of_gt (hgt_on v ⟨hv_pos, hv_lt⟩)) (hball hv_dist).le
  -- Third, `S^r(T) ≤ γ / β` since `S^r` is antitone and `I^r(T) = μ ≤ y`.
  have hS_le_T : controlledSIRS β γ r x y T ≤ γ / β := by
    by_contra hS_gt
    push Not at hS_gt
    have hint_pos : 0 < ∫ u in (0 : ℝ)..T, (β * controlledSIRS β γ r x y u - γ) := by
      refine intervalIntegral.integral_pos hT
        (((continuous_const.mul (continuous_controlledSIRS β γ r x y)).sub
          continuous_const).continuousOn)
        (fun u hu ↦ ?_) ⟨T, ⟨hT.le, le_rfl⟩, ?_⟩
      · have hSu := hS_gt.le.trans (antitoneOn_controlledSIRS hβ hr x y hu.1.le hT.le hu.2)
        have hm := mul_le_mul_of_nonneg_left hSu hβ.le
        rw [mul_div_cancel₀ γ hβ.ne'] at hm
        linarith
      · have hm := mul_lt_mul_of_pos_left hS_gt hβ
        rw [mul_div_cancel₀ γ hβ.ne'] at hm
        linarith
    have hIT_gt : y < controlledSIRI β γ r x y T := by
      rw [controlledSIRI_eq_mul_exp hβ hγ hr hx hy0 hT.le]
      nlinarith [Real.one_lt_exp_iff.mpr hint_pos, hμ.trans_le hy]
    linarith [hI_eq_T]
  exact ⟨hgt_on, hI_eq_T, hS_le_T⟩

/-- When $y > \mu$, $u^r(x, y) > 0$ strictly. -/
theorem eradicationTime_pos_of_gt {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : μ < y) :
    0 < eradicationTime β γ μ r x y := by
  refine lt_of_le_of_ne (eradicationTime_nonneg hβ hγ hμ hr hx (hμ.le.trans hy.le)) fun h0 ↦ ?_
  have hle := controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr hx (hμ.le.trans hy.le)
    h0.symm.le
  simp only [controlledSIRI_zero] at hle
  linarith

/-- Strict transversality at eradication: whenever $y > \mu$ (or $y = \mu, x > \gamma / \beta$),
at $T = u^r(x, y)$ we have $S^r(T) < \gamma / \beta$ strictly, and $I^r(s) < \mu$ strictly for all
$s > T$. -/
theorem controlledSIRS_lt_and_I_lt_after_eradicationTime {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x)
    (hy : μ ≤ y) (hT : 0 < eradicationTime β γ μ r x y) :
    controlledSIRS β γ r x y (eradicationTime β γ μ r x y) < γ / β ∧
      ∀ s > eradicationTime β γ μ r x y, controlledSIRI β γ r x y s < μ := by
  set T := eradicationTime β γ μ r x y
  have hy0 : 0 ≤ y := hμ.le.trans hy
  obtain ⟨hgt_on, hI_T, hS_le⟩ :=
    controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr hx hy hT
  have hS_lt : controlledSIRS β γ r x y T < γ / β := by
    refine lt_of_le_of_ne hS_le fun hS_eq ↦ ?_
    have hS_ge_on : ∀ s ∈ Icc 0 T, γ / β ≤ controlledSIRS β γ r x y s := fun s hs ↦
      hS_eq ▸ antitoneOn_controlledSIRS hβ hr x y hs.1 hT.le hs.2
    -- If `x = 0`, `S^r(T) = 0 < γ / β`, contradiction. So `x > 0`, hence `S^r` is strictly
    -- decreasing on `[0, T]`, so `S^r(0) > γ / β` and `∫_0^T (β S^r - γ) > 0`, giving
    -- `I^r(T) > y ≥ μ`!
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [controlledSIRS_zero_init hβ hγ hr hy0 hT.le] at hS_eq
      linarith [div_pos hγ hβ]
    · have hS0_gt : γ / β < x := by
        rw [← hS_eq, controlledSIRS_eq_mul_exp hβ hγ hr hx hy0 hT.le]
        have hint_pos : 0 < ∫ s in (0 : ℝ)..T, (β * controlledSIRI β γ r x y s + r s) := by
          calc (0 : ℝ) < T * (β * y) := by positivity [hμ.trans_le hy]
            _ = ∫ _ in (0 : ℝ)..T, (β * y) := by simp [smul_eq_mul]; ring
            _ ≤ ∫ s in (0 : ℝ)..T, (β * controlledSIRI β γ r x y s + r s) := by
              refine intervalIntegral.integral_mono_on hT.le intervalIntegrable_const ?_
                fun s hs ↦ ?_
              · exact ((continuous_const.mul (continuous_controlledSIRI β γ r x y))
                  |>.intervalIntegrable 0 T).add
                  (intervalIntegrable_admissibleControl hr le_rfl hT.le)
              · have hIs : y ≤ controlledSIRI β γ r x y s := by
                  rw [controlledSIRI_eq_mul_exp hβ hγ hr hx hy0 hs.1]
                  have hint_nn :
                      0 ≤ ∫ u in (0 : ℝ)..s, (β * controlledSIRS β γ r x y u - γ) := by
                    refine intervalIntegral.integral_nonneg hs.1 fun u hu ↦ ?_
                    have hSu := hS_ge_on u ⟨hu.1, hu.2.trans hs.2⟩
                    have hm : β * (γ / β) ≤ β * controlledSIRS β γ r x y u :=
                      mul_le_mul_of_nonneg_left hSu hβ.le
                    rw [mul_div_cancel₀ γ hβ.ne'] at hm
                    linarith
                  nlinarith [Real.one_le_exp hint_nn]
                have hrs := ((mem_admissibleControls_iff.mp hr).2 s hs.1).1
                nlinarith
        have hexp_lt :
            Real.exp (-(∫ s in (0 : ℝ)..T, (β * controlledSIRI β γ r x y s + r s))) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith)
        nlinarith [Real.exp_pos (-(∫ s in (0 : ℝ)..T, (β * controlledSIRI β γ r x y s + r s)))]
      have hint_strict : 0 < ∫ s in (0 : ℝ)..T, (β * controlledSIRS β γ r x y s - γ) := by
        have hcont : Continuous fun s ↦ β * controlledSIRS β γ r x y s - γ :=
          (continuous_const.mul (continuous_controlledSIRS β γ r x y)).sub continuous_const
        have h0_pos : 0 < β * controlledSIRS β γ r x y 0 - γ := by
          rw [controlledSIRS_zero]
          have hm : β * (γ / β) < β * x := mul_lt_mul_of_pos_left hS0_gt hβ
          rw [mul_div_cancel₀ γ hβ.ne'] at hm
          linarith
        exact intervalIntegral.integral_pos hT hcont.continuousOn
          (fun s hs ↦ by
            have hSu := hS_ge_on s ⟨hs.1.le, hs.2⟩
            have hm : β * (γ / β) ≤ β * controlledSIRS β γ r x y s :=
              mul_le_mul_of_nonneg_left hSu hβ.le
            rw [mul_div_cancel₀ γ hβ.ne'] at hm
            linarith)
          ⟨0, ⟨le_rfl, hT.le⟩, h0_pos⟩
      have hIT_gt : y < controlledSIRI β γ r x y T := by
        rw [controlledSIRI_eq_mul_exp hβ hγ hr hx hy0 hT.le]
        have hy_pos : 0 < y := hμ.trans_le hy
        nlinarith [Real.one_lt_exp_iff.mpr hint_strict]
      linarith
  refine ⟨hS_lt, fun s hs ↦ ?_⟩
  have hshift := congrArg (coordCLM 1)
    (controlledSIRTraj_add hβ hγ hr hx hy0 hT.le (sub_pos.mpr hs).le)
  simp only [coordCLM_apply, ← controlledSIRI_def, add_sub_cancel] at hshift
  rw [hshift, controlledSIRI_eq_mul_exp hβ hγ (shift_mem_admissibleControls hr hT.le)
    (controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) hT.le)
    (controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy0 hT.le) (sub_pos.mpr hs).le,
    hI_T]
  have hint_neg : ∫ u in (0 : ℝ)..(s - T),
      (β * controlledSIRS β γ (fun v ↦ r (v + T))
        (controlledSIRS β γ r x y T) (controlledSIRI β γ r x y T) u - γ) < 0 := by
    calc ∫ u in (0 : ℝ)..(s - T),
          (β * controlledSIRS β γ (fun v ↦ r (v + T))
            (controlledSIRS β γ r x y T) (controlledSIRI β γ r x y T) u - γ)
        ≤ ∫ _ in (0 : ℝ)..(s - T), (β * controlledSIRS β γ r x y T - γ) := by
          refine intervalIntegral.integral_mono_on (sub_pos.mpr hs).le
            (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
              continuous_const).intervalIntegrable _ _)
            intervalIntegrable_const fun u hu ↦ ?_
          have hSu := controlledSIRS_le_init (γ := γ) hβ (shift_mem_admissibleControls hr hT.le)
            (controlledSIRS β γ r x y T) (controlledSIRI β γ r x y T) hu.1
          linarith [mul_le_mul_of_nonneg_left hSu hβ.le]
      _ = (s - T) * (β * controlledSIRS β γ r x y T - γ) := by simp [smul_eq_mul]; ring
      _ < 0 := by
        have hm : β * controlledSIRS β γ r x y T < β * (γ / β) :=
          mul_lt_mul_of_pos_left hS_lt hβ
        rw [mul_div_cancel₀ γ hβ.ne'] at hm
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hs) (by linarith)
  have hexp_lt1 := Real.exp_lt_one_iff.mpr hint_neg
  rw [hI_T] at hexp_lt1
  have hmul_lt := mul_lt_mul_of_pos_left hexp_lt1 hμ
  rwa [mul_one] at hmul_lt

/-- Exact equivalence with the positive hitting-time formula $\min \{t > 0 : I^r(t) = \mu\}$
(`main.tex:160`) whenever $y > \mu$ (or $y = \mu$ and $x > \gamma / \beta$, i.e., whenever
$u^r(x, y) > 0$): $u^r(x, y)$ is the **unique** $t > 0$ satisfying $I^r(t) = \mu$. -/
theorem eradicationTime_eq_hittingTime_of_pos {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x)
    (hy : μ ≤ y) (hT : 0 < eradicationTime β γ μ r x y) :
    IsLeast {t : ℝ | 0 < t ∧ controlledSIRI β γ r x y t = μ}
      (eradicationTime β γ μ r x y) ∧
      ∀ t > 0, controlledSIRI β γ r x y t = μ → t = eradicationTime β γ μ r x y := by
  obtain ⟨hgt_on, hI_T, _⟩ :=
    controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr hx hy hT
  obtain ⟨_, hlt_after⟩ :=
    controlledSIRS_lt_and_I_lt_after_eradicationTime hβ hγ hμ hr hx hy hT
  have huniq : ∀ t > 0, controlledSIRI β γ r x y t = μ → t = eradicationTime β γ μ r x y := by
    intro t ht hIt
    rcases lt_trichotomy t (eradicationTime β γ μ r x y) with hlt | rfl | hgt
    · exact absurd hIt (hgt_on t ⟨ht, hlt⟩).ne'
    · rfl
    · exact absurd hIt (hlt_after t hgt).ne
  exact ⟨⟨⟨hT, hI_T⟩, fun t ht ↦ (huniq t ht.1 ht.2).ge⟩, huniq⟩

/-- Specialization of `eradicationTime_eq_hittingTime_of_pos` for $y > \mu$. -/
theorem eradicationTime_eq_hittingTime_of_gt {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x)
    (hy : μ < y) :
    IsLeast {t : ℝ | 0 < t ∧ controlledSIRI β γ r x y t = μ}
      (eradicationTime β γ μ r x y) :=
  (eradicationTime_eq_hittingTime_of_pos hβ hγ hμ hr hx hy.le
    (eradicationTime_pos_of_gt hβ hγ hμ hr hx hy)).1

/-- Uniform upper bound $u^r(x, y) \le (x + y) / (\gamma \mu)$ for all $r \in \mathcal{U}$,
$x \ge 0$, and $y \ge \mu$. -/
theorem eradicationTime_le_div {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ} (hx : 0 ≤ x) (hy : μ ≤ y) :
    eradicationTime β γ μ r x y ≤ (x + y) / (γ * μ) := by
  set T := eradicationTime β γ μ r x y
  have hT_nn : 0 ≤ T := eradicationTime_nonneg hβ hγ hμ hr hx (hμ.le.trans hy)
  rcases eq_or_lt_of_le hT_nn with h0 | hT
  · rw [← h0]; exact div_nonneg (by linarith) (mul_pos hγ hμ).le
  · obtain ⟨hgt_on, hI_T, _⟩ :=
      controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr hx hy hT
    have hI_ge : ∀ s ∈ Icc 0 T, μ ≤ controlledSIRI β γ r x y s := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using hy
      · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
        · exact hI_T.ge
        · exact (hgt_on s ⟨hs_pos, hs_lt⟩).le
    have hint : T * μ ≤ ∫ s in (0 : ℝ)..T, controlledSIRI β γ r x y s := by
      calc T * μ = ∫ _ in (0 : ℝ)..T, μ := by simp [smul_eq_mul]
        _ ≤ ∫ s in (0 : ℝ)..T, controlledSIRI β γ r x y s :=
          intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
            ((continuous_controlledSIRI β γ r x y).intervalIntegrable 0 T) hI_ge
    have hdiss := gamma_mul_integral_controlledSIRI_le hβ hγ hr hx (hμ.le.trans hy) hT.le
    rw [le_div_iff₀ (mul_pos hγ hμ)]
    nlinarith

/-- Nonnegativity and uniform bound $0 \le u(x, y) \le u^r(x, y) \le (x + y) / (\gamma \mu)$ for
the minimum eradication time value function $u(x, y)$. -/
theorem minEradicationTime_le_eradicationTime {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    minEradicationTime β γ μ x y ≤ eradicationTime β γ μ r x y :=
  csInf_le ⟨0, by rintro _ ⟨r', hr', rfl⟩; exact eradicationTime_nonneg hβ hγ hμ hr' hx hy⟩
    ⟨r, hr, rfl⟩

/-- Nonnegativity $0 \le u(x, y)$ of the minimum eradication time. -/
theorem minEradicationTime_nonneg {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ minEradicationTime β γ μ x y :=
  le_csInf ⟨_, mem_image_of_mem _ zeroControl_mem_admissibleControls⟩
    (by rintro _ ⟨r, hr, rfl⟩; exact eradicationTime_nonneg hβ hγ hμ hr hx hy)

/-- Closed-form left boundary value $u^r(0, y) = \frac{1}{\gamma} \ln(y / \mu)$ for $y \ge \mu$ and
every $r \in \mathcal{U}$ (`\eqref{g}`, `main.tex:192, 313`). -/
theorem eradicationTime_zero_left {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {y : ℝ} (hy : μ ≤ y) :
    eradicationTime β γ μ r 0 y = Real.log (y / μ) / γ := by
  have hy_pos : 0 < y := hμ.trans_le hy
  rcases eq_or_lt_of_le hy with rfl | hy_gt
  · rw [div_self hμ.ne', Real.log_one, zero_div]
    exact eradicationTime_eq_zero_of_le hβ hγ hμ hr le_rfl (div_pos hγ hβ).le hμ.le le_rfl
  · set t₀ := Real.log (y / μ) / γ
    have ht₀_pos : 0 < t₀ := div_pos (Real.log_pos ((one_lt_div hμ).mpr hy_gt)) hγ
    have hIt₀ : controlledSIRI β γ r 0 y t₀ = μ := by
      rw [controlledSIRI_zero_init hβ hγ hr hy_pos.le ht₀_pos.le]
      have hexp : -γ * t₀ = Real.log (μ / y) := by
        dsimp only [t₀]
        rw [Real.log_div hy_pos.ne' hμ.ne', Real.log_div hμ.ne' hy_pos.ne']
        field_simp
        ring
      rw [hexp, Real.exp_log (div_pos hμ hy_pos), mul_div_cancel₀ μ hy_pos.ne']
    exact ((eradicationTime_eq_hittingTime_of_pos hβ hγ hμ hr le_rfl hy
      (eradicationTime_pos_of_gt hβ hγ hμ hr le_rfl hy_gt)).2 t₀ ht₀_pos hIt₀).symm

/-- Closed-form left boundary value $u(0, y) = \frac{1}{\gamma} \ln(y / \mu)$ for $y \ge \mu$
(`main.tex:192`). -/
theorem minEradicationTime_zero_left {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {y : ℝ} (hy : μ ≤ y) :
    minEradicationTime β γ μ 0 y = Real.log (y / μ) / γ := by
  refine le_antisymm ?_ ?_
  · exact (minEradicationTime_le_eradicationTime hβ hγ hμ zeroControl_mem_admissibleControls
      le_rfl (hμ.le.trans hy)).trans_eq (eradicationTime_zero_left hβ hγ hμ
        zeroControl_mem_admissibleControls hy)
  · refine le_csInf ⟨_, mem_image_of_mem _ zeroControl_mem_admissibleControls⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact (eradicationTime_zero_left hβ hγ hμ hr hy).ge

/-- Bottom boundary condition $u(x, \mu) = 0$ for $0 \le x \le \gamma / \beta$ (`main.tex:196`). -/
theorem minEradicationTime_threshold {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ γ / β) :
    minEradicationTime β γ μ x μ = 0 := by
  refine le_antisymm ?_ (minEradicationTime_nonneg hβ hγ hμ hx0 hμ.le)
  exact (minEradicationTime_le_eradicationTime hβ hγ hμ zeroControl_mem_admissibleControls
    hx0 hμ.le).trans_eq (eradicationTime_eq_zero_of_le hβ hγ hμ
      zeroControl_mem_admissibleControls hx0 hx hμ.le le_rfl)

/-! ### 6. Dynamic Programming Principles and Erratum 1 Counterexample -/

/-- **Exact Time-Shifted Trajectory Dynamic Programming Principle** (sharp repair of
`\eqref{eq:babyDPP}`, `main.tex:173`): for every admissible control $r \in \mathcal{U}$ and every
$t \in [0, u^r(x, y)]$,
$$u^r(x, y) = t + u^{r(\cdot + t)}(S^r(t), I^r(t)).$$ -/
theorem eradicationTime_eq_add_shift {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {r : ℝ → ℝ} (hr : r ∈ admissibleControls) {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht0 : 0 ≤ t) (ht : t ≤ eradicationTime β γ μ r x y) :
    eradicationTime β γ μ r x y =
      t + eradicationTime β γ μ (fun s ↦ r (s + t))
        (controlledSIRS β γ r x y t) (controlledSIRI β γ r x y t) := by
  set T := eradicationTime β γ μ r x y
  set r_t : ℝ → ℝ := fun s ↦ r (s + t)
  have hr_t : r_t ∈ admissibleControls := shift_mem_admissibleControls hr ht0
  have hx_t : 0 ≤ controlledSIRS β γ r x y t :=
    controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) ht0
  have hy_t : 0 ≤ controlledSIRI β γ r x y t :=
    controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy ht0
  refine le_antisymm ?_ ?_
  · set τ := eradicationTime β γ μ r_t (controlledSIRS β γ r x y t) (controlledSIRI β γ r x y t)
    have hτ_nn : 0 ≤ τ := eradicationTime_nonneg hβ hγ hμ hr_t hx_t hy_t
    have hmem : t + τ ∈ eradicationSet β γ μ r x y := by
      refine ⟨by linarith, fun s hs ↦ ?_⟩
      have hst : 0 ≤ s - t := by linarith
      have heq := congrArg (coordCLM 1) (controlledSIRTraj_add hβ hγ hr hx hy ht0 hst)
      simp only [coordCLM_apply, ← controlledSIRI_def] at heq
      rw [show t + (s - t) = s by ring] at heq
      rw [heq]
      exact controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr_t hx_t hy_t (by linarith)
    exact (isLeast_eradicationTime hβ hγ hμ hr hx hy).2 hmem
  · have hmem : T - t ∈ eradicationSet β γ μ r_t
        (controlledSIRS β γ r x y t) (controlledSIRI β γ r x y t) := by
      refine ⟨sub_nonneg.mpr ht, fun s hs ↦ ?_⟩
      have hs0 : 0 ≤ s := le_trans (sub_nonneg.mpr ht) hs
      have heq := congrArg (coordCLM 1) (controlledSIRTraj_add hβ hγ hr hx hy ht0 hs0)
      simp only [coordCLM_apply, ← controlledSIRI_def] at heq
      rw [← heq]
      exact controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr hx hy (by linarith)
    have hle := (isLeast_eradicationTime hβ hγ hμ hr_t hx_t hy_t).2 hmem
    linarith

/-- **Autonomous Immediate-Control Dynamic Programming Identity** (`\eqref{eq:r0}`,
`main.tex:231`): for $r_0 \equiv 1$ on $[0, \infty)$ and $t \in [0, u^{r_0}(x, y)]$,
$$u^{r_0}(x, y) = t + u^{r_0}(S^{r_0}(t), I^{r_0}(t)).$$ -/
theorem eradicationTime_immediateControl_dpp {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t)
    (ht : t ≤ eradicationTime β γ μ immediateControl x y) :
    eradicationTime β γ μ immediateControl x y =
      t + eradicationTime β γ μ immediateControl
        (controlledSIRS β γ immediateControl x y t)
        (controlledSIRI β γ immediateControl x y t) := by
  rw [eradicationTime_eq_add_shift hβ hγ hμ immediateControl_mem_admissibleControls hx hy ht0 ht]
  congr 1
  set x₁ := controlledSIRS β γ immediateControl x y t
  set y₁ := controlledSIRI β γ immediateControl x y t
  have hshift_adm : (fun s ↦ immediateControl (s + t)) ∈ admissibleControls :=
    shift_mem_admissibleControls immediateControl_mem_admissibleControls ht0
  have heq_I : ∀ s ≥ 0,
      controlledSIRI β γ (fun u ↦ immediateControl (u + t)) x₁ y₁ s =
        controlledSIRI β γ immediateControl x₁ y₁ s := fun s hs ↦
    controlledSIRI_congr_control β γ hshift_adm immediateControl_mem_admissibleControls x₁ y₁ hs
      (fun u hu ↦ by simp [bangBangControl_of_le hu.1,
        bangBangControl_of_le (by linarith [hu.1] : 0 ≤ u + t)]) ⟨hs, le_rfl⟩
  have hset : eradicationSet β γ μ (fun u ↦ immediateControl (u + t)) x₁ y₁ =
      eradicationSet β γ μ immediateControl x₁ y₁ := by
    ext τ
    simp only [eradicationSet, mem_ofPred_eq]
    refine ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun s hs ↦ ?_⟩, fun ⟨h0, hall⟩ ↦ ⟨h0, fun s hs ↦ ?_⟩⟩
    · rw [← heq_I s (h0.trans hs)]; exact hall s hs
    · rw [heq_I s (h0.trans hs)]; exact hall s hs
  simp [eradicationTime, hset]

/-- Switching-time decomposition for bang-bang controls $r_\tau$: for every
$0 \le \tau \le u^{0}(x, y)$ (where $u^0$ is the uncontrolled eradication time),
$$u^{r_\tau}(x, y) = \tau + u^{r_0}(S(\tau), I(\tau)).$$ -/
theorem eradicationTime_bangBangControl_eq {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) {x y τ : ℝ} (hx : 0 ≤ x) (hy : μ ≤ y) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ eradicationTime β γ μ zeroControl x y) :
    eradicationTime β γ μ (bangBangControl τ) x y =
      τ + eradicationTime β γ μ immediateControl
        (controlledSIRS β γ zeroControl x y τ)
        (controlledSIRI β γ zeroControl x y τ) := by
  have hy0 : 0 ≤ y := hμ.le.trans hy
  have hS_τ : controlledSIRS β γ (bangBangControl τ) x y τ =
      controlledSIRS β γ zeroControl x y τ :=
    controlledSIRS_congr_control β γ (bangBangControl_mem_admissibleControls τ)
      zeroControl_mem_admissibleControls x y hτ0
      (fun s hs ↦ by simp [bangBangControl_of_lt hs.2]) ⟨hτ0, le_rfl⟩
  have hI_τ : controlledSIRI β γ (bangBangControl τ) x y τ =
      controlledSIRI β γ zeroControl x y τ :=
    controlledSIRI_congr_control β γ (bangBangControl_mem_admissibleControls τ)
      zeroControl_mem_admissibleControls x y hτ0
      (fun s hs ↦ by simp [bangBangControl_of_lt hs.2]) ⟨hτ0, le_rfl⟩
  have hτ_le_bb : τ ≤ eradicationTime β γ μ (bangBangControl τ) x y := by
    by_contra hlt_bb
    push Not at hlt_bb
    set T_bb := eradicationTime β γ μ (bangBangControl τ) x y
    have hT_bb_nn : 0 ≤ T_bb :=
      eradicationTime_nonneg hβ hγ hμ (bangBangControl_mem_admissibleControls τ) hx hy0
    have hI0_T : controlledSIRI β γ zeroControl x y T_bb ≤ μ := by
      rw [← controlledSIRI_congr_control β γ (bangBangControl_mem_admissibleControls τ)
        zeroControl_mem_admissibleControls x y hτ0
        (fun s hs ↦ by simp [bangBangControl_of_lt hs.2]) ⟨hT_bb_nn, hlt_bb.le⟩]
      exact controlledSIRI_le_of_eradicationTime_le hβ hγ hμ
        (bangBangControl_mem_admissibleControls τ) hx hy0 le_rfl
    have hS0_T : controlledSIRS β γ zeroControl x y T_bb ≤ γ / β := by
      rcases eq_or_lt_of_le hT_bb_nn with h0 | hpos
      · rw [← h0, controlledSIRS_zero]
        by_contra hx_gt
        push Not at hx_gt
        have hS0 : γ / β < controlledSIRS β γ (bangBangControl τ) x y 0 := by simpa using hx_gt
        have hev := (continuous_controlledSIRS β γ (bangBangControl τ) x y).continuousAt.eventually
          (Ioi_mem_nhds hS0)
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        have hτ_pos : 0 < τ := lt_of_le_of_lt hT_bb_nn hlt_bb
        set v := min (τ / 2) (δ / 2)
        have hv_pos : 0 < v := lt_min (half_pos hτ_pos) (half_pos hδ)
        have hint_pos :
            0 < ∫ u in (0 : ℝ)..v, (β * controlledSIRS β γ (bangBangControl τ) x y u - γ) := by
          refine intervalIntegral.integral_pos hv_pos
            (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
              continuous_const).continuousOn)
            (fun u hu ↦ ?_) ⟨0, ⟨le_rfl, hv_pos.le⟩, ?_⟩
          · have hdist : dist u 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
              exact lt_of_le_of_lt (hu.2.trans (min_le_right _ _)) (half_lt_self hδ)
            have hm := mul_lt_mul_of_pos_left (hball hdist) hβ
            rw [mul_div_cancel₀ γ hβ.ne'] at hm
            linarith
          · rw [controlledSIRS_zero]
            have hm := mul_lt_mul_of_pos_left hx_gt hβ
            rw [mul_div_cancel₀ γ hβ.ne'] at hm
            linarith
        have hv_gt_y : y < controlledSIRI β γ (bangBangControl τ) x y v := by
          rw [controlledSIRI_eq_mul_exp hβ hγ (bangBangControl_mem_admissibleControls τ)
            hx hy0 hv_pos.le]
          nlinarith [Real.one_lt_exp_iff.mpr hint_pos, hμ.trans_le hy]
        have hv_le_μ : controlledSIRI β γ (bangBangControl τ) x y v ≤ μ :=
          controlledSIRI_le_of_eradicationTime_le hβ hγ hμ
            (bangBangControl_mem_admissibleControls τ) hx hy0 (by linarith [h0, hv_pos.le])
        linarith
      · rw [← controlledSIRS_congr_control β γ (bangBangControl_mem_admissibleControls τ)
          zeroControl_mem_admissibleControls x y hτ0
          (fun s hs ↦ by simp [bangBangControl_of_lt hs.2]) ⟨hpos.le, hlt_bb.le⟩]
        exact (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ
          (bangBangControl_mem_admissibleControls τ) hx hy hpos).2.2
    have hT_in_0 : T_bb ∈ eradicationSet β γ μ zeroControl x y := by
      refine ⟨hT_bb_nn, fun s hs ↦ ?_⟩
      have hshift := congrArg (coordCLM 1)
        (controlledSIRTraj_add hβ hγ zeroControl_mem_admissibleControls hx hy0 hT_bb_nn
          (sub_nonneg.mpr hs))
      simp only [coordCLM_apply, ← controlledSIRI_def, add_sub_cancel] at hshift
      rw [hshift]
      have hzero := eradicationTime_eq_zero_of_le hβ hγ hμ
        (shift_mem_admissibleControls zeroControl_mem_admissibleControls hT_bb_nn)
        (controlledSIRS_nonneg (β := β) (γ := γ) zeroControl_mem_admissibleControls hx (y := y)
          hT_bb_nn)
        hS0_T
        (controlledSIRI_nonneg (β := β) (γ := γ) zeroControl_mem_admissibleControls (x := x) hy0
          hT_bb_nn)
        hI0_T
      exact controlledSIRI_le_of_eradicationTime_le hβ hγ hμ
        (shift_mem_admissibleControls zeroControl_mem_admissibleControls hT_bb_nn)
        (controlledSIRS_nonneg (β := β) (γ := γ) zeroControl_mem_admissibleControls hx (y := y)
          hT_bb_nn)
        (controlledSIRI_nonneg (β := β) (γ := γ) zeroControl_mem_admissibleControls (x := x) hy0
          hT_bb_nn)
        (hzero ▸ sub_nonneg.mpr hs)
    have hu0_le := (isLeast_eradicationTime hβ hγ hμ zeroControl_mem_admissibleControls hx hy0).2
      hT_in_0
    linarith
  rw [eradicationTime_eq_add_shift hβ hγ hμ (bangBangControl_mem_admissibleControls τ)
    hx hy0 hτ0 hτ_le_bb, hS_τ, hI_τ]
  congr 1
  set x₁ := controlledSIRS β γ zeroControl x y τ
  set y₁ := controlledSIRI β γ zeroControl x y τ
  have hshift_adm := shift_mem_admissibleControls (bangBangControl_mem_admissibleControls τ) hτ0
  have heq_I : ∀ s ≥ 0,
      controlledSIRI β γ (fun u ↦ bangBangControl τ (u + τ)) x₁ y₁ s =
        controlledSIRI β γ immediateControl x₁ y₁ s := fun s hs ↦
    controlledSIRI_congr_control β γ hshift_adm immediateControl_mem_admissibleControls x₁ y₁ hs
      (fun u hu ↦ by
        simp [bangBangControl_of_le hu.1,
          bangBangControl_of_le (by linarith [hu.1] : τ ≤ u + τ)]) ⟨hs, le_rfl⟩
  have hset : eradicationSet β γ μ (fun u ↦ bangBangControl τ (u + τ)) x₁ y₁ =
      eradicationSet β γ μ immediateControl x₁ y₁ := by
    ext s
    simp only [eradicationSet, mem_ofPred_eq]
    refine ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun v hv ↦ ?_⟩, fun ⟨h0, hall⟩ ↦ ⟨h0, fun v hv ↦ ?_⟩⟩
    · rw [← heq_I v (h0.trans hv)]; exact hall v hv
    · rw [heq_I v (h0.trans hv)]; exact hall v hv
  simp [eradicationTime, hset]

/-- **Value-Function Dynamic Programming Principle** (`\eqref{eq:babyDPP}` +
`\eqref{eq:value_function}`): for all $0 \le t \le u(x, y)$,
$$u(x, y) = \inf_{r \in \mathcal{U}} \big(t + u(S^r(t), I^r(t))\big).$$ -/
theorem minEradicationTime_dpp {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t)
    (ht : t ≤ minEradicationTime β γ μ x y) :
    minEradicationTime β γ μ x y =
      sInf ((fun r ↦ t + minEradicationTime β γ μ
        (controlledSIRS β γ r x y t) (controlledSIRI β γ r x y t)) '' admissibleControls) := by
  have hbdd_rhs : BddBelow ((fun r ↦ t + minEradicationTime β γ μ
      (controlledSIRS β γ r x y t) (controlledSIRI β γ r x y t)) '' admissibleControls) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hu_nn := minEradicationTime_nonneg hβ hγ hμ
      (controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) ht0)
      (controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy ht0)
    linarith
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, mem_image_of_mem _ zeroControl_mem_admissibleControls⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set x₁ := controlledSIRS β γ r x y t
    set y₁ := controlledSIRI β γ r x y t
    have hx₁ : 0 ≤ x₁ := controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) ht0
    have hy₁ : 0 ≤ y₁ := controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy ht0
    have hlt_inf : minEradicationTime β γ μ x₁ y₁ < minEradicationTime β γ μ x₁ y₁ + ε :=
      lt_add_of_pos_right _ hε
    obtain ⟨_, ⟨r₂, hr₂, rfl⟩, hr₂_lt⟩ :=
      (csInf_lt_iff
        ⟨0, by rintro _ ⟨r', hr', rfl⟩; exact eradicationTime_nonneg hβ hγ hμ hr' hx₁ hy₁⟩
        ⟨_, mem_image_of_mem _ zeroControl_mem_admissibleControls⟩).mp hlt_inf
    let r_sp := spliceControlAt t r r₂
    have hr_sp : r_sp ∈ admissibleControls := spliceControlAt_mem_admissibleControls t hr hr₂
    have ht_le_sp : t ≤ eradicationTime β γ μ r_sp x y :=
      ht.trans (minEradicationTime_le_eradicationTime hβ hγ hμ hr_sp hx hy)
    have hS_sp : controlledSIRS β γ r_sp x y t = x₁ :=
      controlledSIRS_congr_control β γ hr_sp hr x y ht0
        (fun s hs ↦ spliceControlAt_of_lt r r₂ hs.2) ⟨ht0, le_rfl⟩
    have hI_sp : controlledSIRI β γ r_sp x y t = y₁ :=
      controlledSIRI_congr_control β γ hr_sp hr x y ht0
        (fun s hs ↦ spliceControlAt_of_lt r r₂ hs.2) ⟨ht0, le_rfl⟩
    have hdpp_sp := eradicationTime_eq_add_shift hβ hγ hμ hr_sp hx hy ht0 ht_le_sp
    rw [hS_sp, hI_sp] at hdpp_sp
    have hshift_eq : eradicationTime β γ μ (fun s ↦ r_sp (s + t)) x₁ y₁ =
        eradicationTime β γ μ r₂ x₁ y₁ := by
      have hsh_adm := shift_mem_admissibleControls hr_sp ht0
      have heq_I : ∀ s ≥ 0,
          controlledSIRI β γ (fun u ↦ r_sp (u + t)) x₁ y₁ s =
            controlledSIRI β γ r₂ x₁ y₁ s := fun s hs ↦
        controlledSIRI_congr_control β γ hsh_adm hr₂ x₁ y₁ hs
          (fun u hu ↦ by
            have hle_t : t ≤ u + t := by linarith [hu.1]
            simp [r_sp, spliceControlAt_of_le r r₂ hle_t]) ⟨hs, le_rfl⟩
      have hset : eradicationSet β γ μ (fun u ↦ r_sp (u + t)) x₁ y₁ =
          eradicationSet β γ μ r₂ x₁ y₁ := by
        ext τ; simp only [eradicationSet, mem_ofPred_eq]
        exact ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun v hv ↦ heq_I v (h0.trans hv) ▸ hall v hv⟩,
          fun ⟨h0, hall⟩ ↦ ⟨h0, fun v hv ↦ (heq_I v (h0.trans hv)).symm ▸ hall v hv⟩⟩
      simp [eradicationTime, hset]
    rw [hshift_eq] at hdpp_sp
    calc minEradicationTime β γ μ x y
        ≤ eradicationTime β γ μ r_sp x y :=
          minEradicationTime_le_eradicationTime hβ hγ hμ hr_sp hx hy
      _ = t + eradicationTime β γ μ r₂ x₁ y₁ := hdpp_sp
      _ < t + minEradicationTime β γ μ x₁ y₁ + ε := by linarith
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨r, hr, rfl⟩, hr_lt⟩ :=
      (csInf_lt_iff
        ⟨0, by rintro _ ⟨r', hr', rfl⟩; exact eradicationTime_nonneg hβ hγ hμ hr' hx hy⟩
        ⟨_, mem_image_of_mem _ zeroControl_mem_admissibleControls⟩).mp
        (lt_add_of_pos_right (minEradicationTime β γ μ x y) hε)
    have ht_le_r : t ≤ eradicationTime β γ μ r x y :=
      ht.trans (minEradicationTime_le_eradicationTime hβ hγ hμ hr hx hy)
    have hdpp_r := eradicationTime_eq_add_shift hβ hγ hμ hr hx hy ht0 ht_le_r
    have hle_rhs : sInf ((fun r' ↦ t + minEradicationTime β γ μ
        (controlledSIRS β γ r' x y t) (controlledSIRI β γ r' x y t)) '' admissibleControls) ≤
        t + minEradicationTime β γ μ
          (controlledSIRS β γ r x y t) (controlledSIRI β γ r x y t) :=
      csInf_le hbdd_rhs ⟨r, hr, rfl⟩
    have hsh_le : minEradicationTime β γ μ
        (controlledSIRS β γ r x y t) (controlledSIRI β γ r x y t) ≤
        eradicationTime β γ μ (fun s ↦ r (s + t))
          (controlledSIRS β γ r x y t) (controlledSIRI β γ r x y t) :=
      minEradicationTime_le_eradicationTime hβ hγ hμ (shift_mem_admissibleControls hr ht0)
        (controlledSIRS_nonneg (β := β) (γ := γ) hr hx (y := y) ht0)
        (controlledSIRI_nonneg (β := β) (γ := γ) hr (x := x) hy ht0)
    linarith

/-- **Erratum 1 Counterexample (`main.tex:173`, `\eqref{eq:babyDPP}`):**
Under all standing epidemiological hypotheses ($\beta > 0, \gamma > 0, \mu > 0, x \ge 0, y \ge \mu,
r \in \mathcal{U}, t \in [0, u^r(x, y)]$), the unshifted display identity
$u^r(x, y) = t + u^r(S^r(t), I^r(t))$ fails for $r_1 = \mathbf{1}_{[1, \infty)}$. -/
theorem not_eradicationTime_unshifted_dpp :
    ∃ (β γ μ x y t : ℝ) (r : ℝ → ℝ),
      0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ x ∧ μ ≤ y ∧ r ∈ admissibleControls ∧
        0 ≤ t ∧ t ≤ eradicationTime β γ μ r x y ∧
        eradicationTime β γ μ r x y ≠
          t + eradicationTime β γ μ r
            (controlledSIRS β γ r x y t) (controlledSIRI β γ r x y t) := by
  refine ⟨1 / 100, 1, 1, 1, Real.exp 2, 1, bangBangControl 1,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    bangBangControl_mem_admissibleControls 1, zero_le_one, ?_, ?_⟩
  · exact Real.one_le_exp (by norm_num)
  · -- Show `1 ≤ eradicationTime (1/100) 1 1 (bangBangControl 1) 1 (exp 2)`:
    -- Since `S^r ≥ 0`, `I^r(s) ≥ exp(2) * exp(-s)`, so at `s = 1`, `I^r(1) ≥ exp(1) > 1`!
    have hβ : (0 : ℝ) < 1 / 100 := by norm_num
    have hγ : (0 : ℝ) < 1 := by norm_num
    have hμ : (0 : ℝ) < 1 := by norm_num
    have hx : (0 : ℝ) ≤ 1 := by norm_num
    have hy : (0 : ℝ) ≤ Real.exp 2 := (Real.exp_pos 2).le
    have hr := bangBangControl_mem_admissibleControls 1
    by_contra hlt1
    push Not at hlt1
    have hI1_le : controlledSIRI (1 / 100) 1 (bangBangControl 1) 1 (Real.exp 2) 1 ≤ 1 :=
      controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr hx hy hlt1.le
    rw [controlledSIRI_eq_mul_exp hβ hγ hr hx hy zero_le_one] at hI1_le
    have hint_ge : -1 ≤ ∫ s in (0 : ℝ)..1,
        ((1 / 100 : ℝ) * controlledSIRS (1 / 100) 1 (bangBangControl 1) 1 (Real.exp 2) s - 1) := by
      calc (-1 : ℝ) = ∫ _ in (0 : ℝ)..1, (-1 : ℝ) := by simp
        _ ≤ ∫ s in (0 : ℝ)..1,
            ((1 / 100 : ℝ) *
              controlledSIRS (1 / 100) 1 (bangBangControl 1) 1 (Real.exp 2) s - 1) := by
          refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
            (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
              continuous_const).intervalIntegrable _ _) fun s hs ↦ ?_
          have hSs := controlledSIRS_nonneg (β := 1 / 100) (γ := 1) hr hx (y := Real.exp 2) hs.1
          linarith
    have hexp_ge : Real.exp 1 ≤
        Real.exp 2 * Real.exp (∫ s in (0 : ℝ)..1,
          ((1 / 100 : ℝ) *
            controlledSIRS (1 / 100) 1 (bangBangControl 1) 1 (Real.exp 2) s - 1)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp1_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  · -- Show `u^{r₁}(1, e²) ≠ 1 + u^{r₁}(S^{r₁}(1), I^{r₁}(1))`:
    set β : ℝ := 1 / 100
    set r₁ := bangBangControl 1
    have hβ : 0 < β := by norm_num [β]
    have hγ : (0 : ℝ) < 1 := by norm_num
    have hμ : (0 : ℝ) < 1 := by norm_num
    have hx : (0 : ℝ) ≤ 1 := by norm_num
    have hy : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hy0 : (0 : ℝ) ≤ Real.exp 2 := (Real.exp_pos 2).le
    have hr₁ := bangBangControl_mem_admissibleControls 1
    have hr₀ := immediateControl_mem_admissibleControls
    -- First show `1 ≤ u^{r₁}(1, e²)`:
    have hI1_ge : Real.exp 1 ≤ controlledSIRI β 1 r₁ 1 (Real.exp 2) 1 := by
      rw [controlledSIRI_eq_mul_exp hβ hγ hr₁ hx hy0 zero_le_one, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hint_ge : -1 ≤ ∫ s in (0 : ℝ)..1,
          (β * controlledSIRS β 1 r₁ 1 (Real.exp 2) s - 1) := by
        calc (-1 : ℝ) = ∫ _ in (0 : ℝ)..1, (-1 : ℝ) := by simp
          _ ≤ ∫ s in (0 : ℝ)..1, (β * controlledSIRS β 1 r₁ 1 (Real.exp 2) s - 1) :=
            intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
              (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
                continuous_const).intervalIntegrable _ _)
              fun s hs ↦ by
                have hSs := controlledSIRS_nonneg (β := β) (γ := 1) hr₁ hx (y := Real.exp 2) hs.1
                dsimp only [β] at *; linarith
      linarith
    have ht_le : 1 ≤ eradicationTime β 1 1 r₁ 1 (Real.exp 2) := by
      by_contra hlt
      push Not at hlt
      have hle := controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr₁ hx hy0 hlt.le
      linarith [Real.one_lt_exp_iff.mpr (zero_lt_one : (0 : ℝ) < 1)]
    -- Apply `eradicationTime_eq_add_shift` at `t = 1`:
    set x₁ := controlledSIRS β 1 r₁ 1 (Real.exp 2) 1
    set y₁ := controlledSIRI β 1 r₁ 1 (Real.exp 2) 1
    have hx₁_pos : 0 < x₁ := controlledSIRS_pos hβ hγ hr₁ zero_lt_one hy0 zero_le_one
    have hx₁_le1 : x₁ ≤ 1 := controlledSIRS_le_init (γ := 1) hβ hr₁ 1 (Real.exp 2) zero_le_one
    have hy₁_gt1 : 1 < y₁ := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hI1_ge
    -- Also `y₁ ≤ e² < 8` because `β * S ≤ 1/100 < 1` so `I` is decreasing!
    have hexp2_lt8 : Real.exp 2 < 8 := by
      have h19 : (19 / 20 : ℝ) ≤ Real.exp (-1 / 20) := by
        calc (19 / 20 : ℝ) = -1 / 20 + 1 := by norm_num
          _ ≤ Real.exp (-1 / 20) := Real.add_one_le_exp (-1 / 20)
      have hpow : (19 / 20 : ℝ) ^ 40 ≤ Real.exp (-2) := by
        calc (19 / 20 : ℝ) ^ 40 ≤ Real.exp (-1 / 20) ^ 40 :=
              pow_le_pow_left₀ (by norm_num) h19 40
          _ = Real.exp (40 * (-1 / 20)) := (Real.exp_nat_mul (-1 / 20) 40).symm
          _ = Real.exp (-2) := by norm_num
      have hgt : (1 / 8 : ℝ) < Real.exp (-2) := lt_of_lt_of_le (by norm_num) hpow
      have hmul := mul_lt_mul_of_pos_right hgt (Real.exp_pos 2)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have hy₁_le_e2 : y₁ ≤ Real.exp 2 := by
      dsimp only [y₁]
      rw [controlledSIRI_eq_mul_exp hβ hγ hr₁ hx hy0 zero_le_one]
      have hint_np :
          ∫ s in (0 : ℝ)..1, (β * controlledSIRS β 1 r₁ 1 (Real.exp 2) s - 1) ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ neg_nonneg.mpr ?_
        have hSs := controlledSIRS_le_init (γ := 1) hβ hr₁ 1 (Real.exp 2) hs.1
        dsimp only [β] at *; linarith
      calc Real.exp 2 * Real.exp _ ≤ Real.exp 2 * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hint_np) hy0
        _ = Real.exp 2 := mul_one _
    -- Shifted control equals `immediateControl` on `[0, ∞)`:
    have hdpp := eradicationTime_eq_add_shift hβ hγ hμ hr₁ hx hy0 zero_le_one ht_le
    have hsh_eq : eradicationTime β 1 1 (fun s ↦ r₁ (s + 1)) x₁ y₁ =
        eradicationTime β 1 1 immediateControl x₁ y₁ := by
      have hsh_adm := shift_mem_admissibleControls hr₁ zero_le_one
      have heq_I : ∀ s ≥ 0,
          controlledSIRI β 1 (fun u ↦ r₁ (u + 1)) x₁ y₁ s =
            controlledSIRI β 1 immediateControl x₁ y₁ s := fun s hs ↦
        controlledSIRI_congr_control β 1 hsh_adm hr₀ x₁ y₁ hs (fun u hu ↦ by
            simp [bangBangControl_of_le hu.1,
              bangBangControl_of_le (by linarith [hu.1] : 1 ≤ u + 1)]) ⟨hs, le_rfl⟩
      have hset : eradicationSet β 1 1 (fun u ↦ r₁ (u + 1)) x₁ y₁ =
          eradicationSet β 1 1 immediateControl x₁ y₁ := by
        ext τ; simp only [eradicationSet, mem_ofPred_eq]
        exact ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun v hv ↦ heq_I v (h0.trans hv) ▸ hall v hv⟩,
          fun ⟨h0, hall⟩ ↦ ⟨h0, fun v hv ↦ (heq_I v (h0.trans hv)).symm ▸ hall v hv⟩⟩
      simp [eradicationTime, hset]
    rw [hsh_eq] at hdpp
    -- Now show `T_A := u^{r₀}(x₁, y₁) < T_B := u^{r₁}(x₁, y₁)`!
    set T_A := eradicationTime β 1 1 immediateControl x₁ y₁
    set T_B := eradicationTime β 1 1 r₁ x₁ y₁
    have hTB_pos : 0 < T_B := eradicationTime_pos_of_gt hβ hγ hμ hr₁ hx₁_pos.le hy₁_gt1
    have hTB_le3 : T_B ≤ 3 := by
      have hmem3 : (3 : ℝ) ∈ eradicationSet β 1 1 r₁ x₁ y₁ := by
        refine ⟨by norm_num, fun s hs ↦ ?_⟩
        rw [controlledSIRI_eq_mul_exp hβ hγ hr₁ hx₁_pos.le (by linarith) (by linarith)]
        have hint_le : ∫ u in (0 : ℝ)..s, (β * controlledSIRS β 1 r₁ x₁ y₁ u - 1) ≤
            (-99 / 100 : ℝ) * s := by
          calc ∫ u in (0 : ℝ)..s, (β * controlledSIRS β 1 r₁ x₁ y₁ u - 1)
              ≤ ∫ _ in (0 : ℝ)..s, (-99 / 100 : ℝ) := by
                refine intervalIntegral.integral_mono_on (by linarith)
                  (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
                    continuous_const).intervalIntegrable _ _)
                  intervalIntegrable_const fun u hu ↦ ?_
                have hSu := (controlledSIRS_le_init (γ := 1) hβ hr₁ x₁ y₁ hu.1).trans hx₁_le1
                dsimp only [β] at *; linarith
            _ = (-99 / 100 : ℝ) * s := by simp [smul_eq_mul]; ring
        calc y₁ * Real.exp _
            ≤ Real.exp 2 * Real.exp ((-99 / 100 : ℝ) * 3) := by
              refine mul_le_mul hy₁_le_e2 (Real.exp_le_exp.mpr (hint_le.trans (by linarith)))
                (Real.exp_nonneg _) hy0
          _ = Real.exp (2 + (-99 / 100 : ℝ) * 3) := (Real.exp_add _ _).symm
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      exact (isLeast_eradicationTime hβ hγ hμ hr₁ hx₁_pos.le (by linarith)).2 hmem3
    -- Compare `S_A(s) < S_B(s)` on `(0, T_B]`:
    have hSA_lt_SB : ∀ s ∈ Ioc 0 T_B,
        controlledSIRS β 1 immediateControl x₁ y₁ s < controlledSIRS β 1 r₁ x₁ y₁ s := by
      intro s hs
      rw [controlledSIRS_eq_mul_exp hβ hγ hr₀ hx₁_pos.le (by linarith) hs.1.le,
        controlledSIRS_eq_mul_exp hβ hγ hr₁ hx₁_pos.le (by linarith) hs.1.le]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg_iff.mpr ?_)) hx₁_pos
      have hIA_ge : s ≤ ∫ u in (0 : ℝ)..s,
          (β * controlledSIRI β 1 immediateControl x₁ y₁ u + immediateControl u) := by
        calc s = ∫ _ in (0 : ℝ)..s, (1 : ℝ) := by simp
          _ ≤ ∫ u in (0 : ℝ)..s,
              (β * controlledSIRI β 1 immediateControl x₁ y₁ u + immediateControl u) := by
            refine intervalIntegral.integral_mono_on hs.1.le intervalIntegrable_const ?_
              fun u hu ↦ ?_
            · exact ((continuous_const.mul (continuous_controlledSIRI _ _ _ _ _))
                |>.intervalIntegrable 0 s).add
                (intervalIntegrable_admissibleControl hr₀ le_rfl hs.1.le)
            · have hIu := controlledSIRI_nonneg (β := β) (γ := 1) hr₀ (x := x₁)
                (by linarith : 0 ≤ y₁) hu.1
              have hru : immediateControl u = 1 := bangBangControl_of_le hu.1
              rw [hru]; dsimp only [β] at *; linarith
      have hIB_bound : ∀ u ≥ 0, β * controlledSIRI β 1 r₁ x₁ y₁ u ≤ 8 / 100 := by
        intro u hu
        have hIu : controlledSIRI β 1 r₁ x₁ y₁ u ≤ y₁ := by
          rw [controlledSIRI_eq_mul_exp hβ hγ hr₁ hx₁_pos.le (by linarith) hu]
          have hint_np :
              ∫ v in (0 : ℝ)..u, (β * controlledSIRS β 1 r₁ x₁ y₁ v - 1) ≤ 0 := by
            rw [← neg_nonneg, ← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_nonneg hu fun v hv ↦ neg_nonneg.mpr ?_
            have hSv := (controlledSIRS_le_init (γ := 1) hβ hr₁ x₁ y₁ hv.1).trans hx₁_le1
            dsimp only [β] at *; linarith
          calc y₁ * Real.exp _ ≤ y₁ * 1 :=
                mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hint_np) (by linarith)
            _ = y₁ := mul_one _
        dsimp only [β] at *; linarith
      have hint_B_ii : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
          IntervalIntegrable
            (fun u ↦ β * controlledSIRI β 1 r₁ x₁ y₁ u + r₁ u) volume a b := fun a b ha hab ↦
        ((continuous_const.mul (continuous_controlledSIRI β 1 r₁ x₁ y₁))
          |>.intervalIntegrable a b).add (intervalIntegrable_admissibleControl hr₁ ha hab)
      rcases le_or_gt s 1 with hs1 | hs1
      · have hle_B : ∫ u in (0 : ℝ)..s, (β * controlledSIRI β 1 r₁ x₁ y₁ u + r₁ u) ≤
            (8 / 100 : ℝ) * s := by
          have hcongr : ∫ u in (0 : ℝ)..s, (β * controlledSIRI β 1 r₁ x₁ y₁ u + r₁ u) =
              ∫ u in (0 : ℝ)..s, (β * controlledSIRI β 1 r₁ x₁ y₁ u) := by
            refine intervalIntegral.integral_congr_ae ?_
            have hne_s : ∀ᵐ u : ℝ, u ≠ s := by simp [ae_iff, measure_singleton]
            filter_upwards [hne_s] with u hu_ne hu_mem
            rw [uIoc_of_le hs.1.le] at hu_mem
            have hu_lt1 : u < 1 := lt_of_lt_of_le (lt_of_le_of_ne hu_mem.2 hu_ne) hs1
            simp [r₁, bangBangControl_of_lt hu_lt1]
          rw [hcongr]
          calc ∫ u in (0 : ℝ)..s, (β * controlledSIRI β 1 r₁ x₁ y₁ u)
              ≤ ∫ _ in (0 : ℝ)..s, (8 / 100 : ℝ) :=
                intervalIntegral.integral_mono_on hs.1.le
                  ((continuous_const.mul (continuous_controlledSIRI _ _ _ _ _)).intervalIntegrable
                    0 s)
                  intervalIntegrable_const fun u hu ↦ hIB_bound u hu.1
            _ = (8 / 100 : ℝ) * s := by simp [smul_eq_mul]; ring
        linarith [hs.1]
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hint_B_ii 0 1 le_rfl zero_le_one) (hint_B_ii 1 s zero_le_one hs1.le)
        have hpart1 :
            ∫ u in (0 : ℝ)..1, (β * controlledSIRI β 1 r₁ x₁ y₁ u + r₁ u) ≤ 8 / 100 := by
          have hcongr : ∫ u in (0 : ℝ)..1, (β * controlledSIRI β 1 r₁ x₁ y₁ u + r₁ u) =
              ∫ u in (0 : ℝ)..1, (β * controlledSIRI β 1 r₁ x₁ y₁ u) := by
            refine intervalIntegral.integral_congr_ae ?_
            have hne_1 : ∀ᵐ u : ℝ, u ≠ 1 := by simp [ae_iff, measure_singleton]
            filter_upwards [hne_1] with u hu_ne hu_mem
            rw [uIoc_of_le zero_le_one] at hu_mem
            simp [r₁, bangBangControl_of_lt (lt_of_le_of_ne hu_mem.2 hu_ne)]
          rw [hcongr]
          calc ∫ u in (0 : ℝ)..1, (β * controlledSIRI β 1 r₁ x₁ y₁ u)
              ≤ ∫ _ in (0 : ℝ)..1, (8 / 100 : ℝ) :=
                intervalIntegral.integral_mono_on zero_le_one
                  ((continuous_const.mul (continuous_controlledSIRI _ _ _ _ _)).intervalIntegrable
                    0 1)
                  intervalIntegrable_const fun u hu ↦ hIB_bound u hu.1
            _ = 8 / 100 := by simp
        have hpart2 : ∫ u in (1 : ℝ)..s, (β * controlledSIRI β 1 r₁ x₁ y₁ u + r₁ u) ≤
            (108 / 100 : ℝ) * (s - 1) := by
          calc ∫ u in (1 : ℝ)..s, (β * controlledSIRI β 1 r₁ x₁ y₁ u + r₁ u)
              ≤ ∫ _ in (1 : ℝ)..s, (108 / 100 : ℝ) := by
                refine intervalIntegral.integral_mono_on hs1.le (hint_B_ii 1 s zero_le_one hs1.le)
                  intervalIntegrable_const fun u hu ↦ ?_
                have hbu := hIB_bound u (zero_le_one.trans hu.1)
                have hru := ((mem_admissibleControls_iff.mp hr₁).2 u (zero_le_one.trans hu.1)).2
                linarith
            _ = (108 / 100 : ℝ) * (s - 1) := by simp [smul_eq_mul]; ring
        have hs_le3 : s ≤ 3 := hs.2.trans hTB_le3
        linarith
    have hIB_TB : controlledSIRI β 1 r₁ x₁ y₁ T_B = 1 :=
      (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr₁
        hx₁_pos.le hy₁_gt1.le hTB_pos).2.1
    have hIA_lt : controlledSIRI β 1 immediateControl x₁ y₁ T_B < 1 := by
      calc controlledSIRI β 1 immediateControl x₁ y₁ T_B
          = y₁ * Real.exp (∫ u in (0 : ℝ)..T_B,
              (β * controlledSIRS β 1 immediateControl x₁ y₁ u - 1)) :=
            controlledSIRI_eq_mul_exp hβ hγ hr₀ hx₁_pos.le (by linarith) hTB_pos.le
        _ < y₁ * Real.exp (∫ u in (0 : ℝ)..T_B,
              (β * controlledSIRS β 1 r₁ x₁ y₁ u - 1)) := by
            refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by linarith)
            have hdiff_pos : 0 < ∫ u in (0 : ℝ)..T_B,
                ((β * controlledSIRS β 1 r₁ x₁ y₁ u - 1) -
                  (β * controlledSIRS β 1 immediateControl x₁ y₁ u - 1)) := by
              refine intervalIntegral.integral_pos hTB_pos
                ((((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
                    continuous_const).sub
                  ((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
                    continuous_const)).continuousOn)
                (fun u hu ↦ by
                  have hle_S := le_of_lt (hSA_lt_SB u hu)
                  nlinarith)
                ⟨T_B, ⟨hTB_pos.le, le_rfl⟩, by
                  have hlt_S := hSA_lt_SB T_B ⟨hTB_pos, le_rfl⟩
                  nlinarith⟩
            rw [intervalIntegral.integral_sub
              (f := fun u ↦ β * controlledSIRS β 1 r₁ x₁ y₁ u - 1)
              (g := fun u ↦ β * controlledSIRS β 1 immediateControl x₁ y₁ u - 1)
              (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
                continuous_const).intervalIntegrable 0 T_B)
              (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
                continuous_const).intervalIntegrable 0 T_B)] at hdiff_pos
            linarith
        _ = controlledSIRI β 1 r₁ x₁ y₁ T_B :=
            (controlledSIRI_eq_mul_exp hβ hγ hr₁ hx₁_pos.le (by linarith) hTB_pos.le).symm
        _ = 1 := hIB_TB
    have hTA_pos : 0 < T_A := eradicationTime_pos_of_gt hβ hγ hμ hr₀ hx₁_pos.le hy₁_gt1
    have hIA_TA : controlledSIRI β 1 immediateControl x₁ y₁ T_A = 1 :=
      (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr₀
        hx₁_pos.le hy₁_gt1.le hTA_pos).2.1
    have hTA_ne_TB : T_A ≠ T_B := fun heq ↦ by linarith [heq ▸ hIA_TA]
    have hTA_lt_TB : T_A < T_B := by
      by_contra hge
      push Not at hge
      have hgt : T_B < T_A := lt_of_le_of_ne hge hTA_ne_TB.symm
      have hgt_μ := (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr₀ hx₁_pos.le
        hy₁_gt1.le hTA_pos).1 T_B ⟨hTB_pos, hgt⟩
      linarith
    linarith [hdpp]

/-- Joint non-vacuity witness for the standing hypotheses of the Section 2.1 eradication-time
framework on the experimental SIR parameter regime $(\beta = 2, \gamma = 10, \mu = 1 / 100)$. -/
theorem unshifted_dpp_standing_nonvacuous :
    ∃ (β γ μ x y t : ℝ) (r : ℝ → ℝ),
      0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 < x ∧ μ < y ∧ r ∈ admissibleControls ∧
        0 < t ∧ t < eradicationTime β γ μ r x y := by
  refine ⟨2, 10, 1 / 100, 5, 1, 1 / 20, immediateControl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    immediateControl_mem_admissibleControls, by norm_num, ?_⟩
  have hβ : (0 : ℝ) < 2 := by norm_num
  have hγ : (0 : ℝ) < 10 := by norm_num
  have hμ : (0 : ℝ) < 1 / 100 := by norm_num
  have hx : (0 : ℝ) ≤ 5 := by norm_num
  have hy : (0 : ℝ) ≤ 1 := by norm_num
  have hr := immediateControl_mem_admissibleControls
  by_contra hle
  push Not at hle
  have hI_le := controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr hx hy hle
  rw [controlledSIRI_eq_mul_exp hβ hγ hr hx hy (by norm_num)] at hI_le
  have hint_ge : (-1 / 2 : ℝ) ≤ ∫ s in (0 : ℝ)..(1 / 20),
      (2 * controlledSIRS 2 10 immediateControl 5 1 s - 10) := by
    calc (-1 / 2 : ℝ) = ∫ _ in (0 : ℝ)..(1 / 20), (-10 : ℝ) := by simp; norm_num
      _ ≤ ∫ s in (0 : ℝ)..(1 / 20),
          (2 * controlledSIRS 2 10 immediateControl 5 1 s - 10) :=
        intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
            continuous_const).intervalIntegrable _ _)
          fun s hs ↦ by
            have hSs := controlledSIRS_nonneg (β := 2) (γ := 10) hr hx (y := 1) hs.1
            linarith
  have hexp_ge : Real.exp (-1 / 2) ≤ 1 * Real.exp (∫ s in (0 : ℝ)..(1 / 20),
      (2 * controlledSIRS 2 10 immediateControl 5 1 s - 10)) := by
    rw [one_mul]; exact Real.exp_le_exp.mpr hint_ge
  have hexp_gt : (1 / 100 : ℝ) < Real.exp (-1 / 2) := by
    calc (1 / 100 : ℝ) < 1 / 2 := by norm_num
      _ = -1 / 2 + 1 := by norm_num
      _ ≤ Real.exp (-1 / 2) := Real.add_one_le_exp (-1 / 2)
  linarith

end Papers.arxiv_2502_19890

