module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Paweł Stępniak,
   "Pricing American Options Time-Capped by a Drawdown Event", arXiv:2509.00999 (v1),
   https://arxiv.org/abs/2509.00999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00999.SmoothPasteMoll

import Papers.arxiv_2509_00999.HJBVerificationStep
import Papers.arxiv_2509_00999.HJBVerification

/-!
# Stopped Itô–Reflection Bounds for `smoothPasteGlobal` (`arXiv:2509.00999v1`)

Telescopes `step_ineq_smoothPasteMoll` over uniform time grids, passes to the mesh limit
$N \to \infty$, the mollification limit $\varepsilon \to 0^+$, and the finite-horizon limit
$T \to \infty$ to obtain the two-sided stopped Itô–reflection expectation bounds for
`smoothPasteGlobal` used in Lemma 1
(`mainrevisionarxiv.tex`, lines 340–380).

## Main declarations

* `integral_stopped_exp_neg_mul_smoothPasteGlobal_bounds`: two-sided stopped Itô–reflection
  expectation bounds for `smoothPasteGlobal` on $\rho \le \tau_D \wedge \tau^+_{\log K + c}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Real Topology

section HJBVerificationMain

/-- Two-sided stopped Itô–reflection bounds for `smoothPasteGlobal`: for any stopping time
$\rho \le \tau_D \wedge \tau^+_{\log K + c}$,
$\mathbb{E}[e^{-r\rho}\mathrm{smoothPasteGlobal}(X_\rho, \overline{X}_\rho)] \le
\mathrm{smoothPasteGlobal}(x, \overline{x})$, with the reverse inequality (hence equality)
whenever $X_t \ge a^*$ for all $t \le \rho$. -/
theorem integral_stopped_exp_neg_mul_smoothPasteGlobal_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar) (hxc : xbar - c ≤ x) (hxk : xbar ≤ Real.log K + c)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ)
    (hρ_le : ∀ ω, ρ ω ≤ min (drawdownTime x xbar r σ c B ω)
      (upperHitTime (driftWiener r σ B) x (Real.log K + c) ω)) :
    (∫ ω, stoppedValueReal
      (fun t ω' ↦ Real.exp (-r * (t : ℝ)) *
        smoothPasteGlobal r σ K c (logPrice x r σ B t ω') (runningMaxLogPrice x xbar r σ B t ω'))
      ρ ω ∂P ≤ smoothPasteGlobal r σ K c x xbar) ∧
    ((∀ {ω}, B 0 ω = 0 → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω →
        optimalBarrier r σ K c ≤ logPrice x r σ B t ω) →
      smoothPasteGlobal r σ K c x xbar ≤ ∫ ω, stoppedValueReal
        (fun t ω' ↦ Real.exp (-r * (t : ℝ)) *
          smoothPasteGlobal r σ K c (logPrice x r σ B t ω')
            (runningMaxLogPrice x xbar r σ B t ω'))
        ρ ω ∂P) ∧
    Integrable (stoppedValueReal
      (fun t ω' ↦ Real.exp (-r * (t : ℝ)) *
        smoothPasteGlobal r σ K c (logPrice x r σ B t ω') (runningMaxLogPrice x xbar r σ B t ω'))
      ρ) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X : ℝ≥0 → Ω → ℝ := logPrice x r σ B
  let M : ℝ≥0 → Ω → ℝ := runningMaxLogPrice x xbar r σ B
  let a : ℝ := optimalBarrier r σ K c
  let a₀ : ℝ := min a (xbar - c) - 1
  let b₀ : ℝ := Real.log K + c + 1
  have hab : a₀ ≤ b₀ := by
    dsimp only [a₀, b₀]
    linarith [min_le_right a (xbar - c), hxc.trans (hxx.trans hxk)]
  have hX_cont : ∀ ω, Continuous (X · ω) := fun ω ↦ continuous_logPrice x r σ (hcont ω)
  have hM_cont : ∀ ω, Continuous (M · ω) := fun ω ↦
    continuous_runningMaxLogPrice x xbar r σ (hcont ω)
  have hX_ad : Adapted ℱ X := adapted_logPrice x r σ hB.adapted
  have hM_ad : Adapted ℱ M := adapted_runningMaxLogPrice x xbar r σ hB.adapted hcont
  let τU : Ω → WithTop ℝ≥0 := upperHitTime (driftWiener r σ B) x (Real.log K + c)
  have hρ_fin : ∀ᵐ ω ∂P, ρ ω < ⊤ :=
    (ae_min_drawdownTime_upperHitTime_lt_top (c := c) (r := r) hB hcont hσ hxx hxk).mono
      fun ω hω ↦ (hρ_le ω).trans_lt hω
  have hbox_le : ∀ {ω : Ω}, B 0 ω = 0 → ∀ {t : ℝ≥0}, (t : WithTop ℝ≥0) ≤ ρ ω →
      X t ω ∈ Icc a₀ b₀ ∧ M t ω ∈ Icc a₀ b₀ := by
    intro ω hB0 t ht
    have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
    have ht_dd : (t : WithTop ℝ≥0) ≤ drawdownTime x xbar r σ c B ω :=
      (ht.trans (hρ_le ω)).trans (min_le_left _ _)
    have ht_U : (t : WithTop ℝ≥0) ≤ τU ω :=
      (ht.trans (hρ_le ω)).trans (min_le_right _ _)
    have hM_ge_xbar : xbar ≤ M t ω := by
      dsimp only [M]; rw [runningMaxLogPrice_apply]; exact le_max_left _ _
    have hX_ge_Mc : M t ω - c ≤ X t ω :=
      le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hxc ht_dd
    have hX_le_b : X t ω ≤ Real.log K + c := by
      dsimp only [X]; rw [logPrice_eq_add_driftWiener]
      exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0
        (hxx.trans hxk) ht_U
    have hM_le_b : M t ω ≤ Real.log K + c := by
      dsimp only [M]; rw [runningMaxLogPrice_apply, max_le_iff]
      refine ⟨hxk, ?_⟩
      obtain ⟨v, hv, hv_eq⟩ := exists_mem_Icc_eq_processRunningMax (hX_cont ω) t
      rw [← hv_eq]; dsimp only [X]; rw [logPrice_eq_add_driftWiener]
      exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0
        (hxx.trans hxk) ((WithTop.coe_le_coe.mpr hv.2).trans ht_U)
    refine ⟨⟨?_, by dsimp only [b₀]; linarith⟩, ⟨?_, by dsimp only [b₀]; linarith⟩⟩
    · dsimp only [a₀]; linarith [min_le_right a (xbar - c)]
    · dsimp only [a₀]; linarith [min_le_right a (xbar - c)]
  obtain ⟨L₁, M₂, Cgen, _, _, hL₁_nn, hM₂_nn, hCgen_nn, _, _, hprops⟩ :=
    smoothPasteMoll_properties (a₀ := a₀) (b₀ := b₀) hr hσ hK hc
  let ℱc : Filtration ℝ≥0 mΩ := ⟨fun _ ↦ mΩ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hM_prog : IsStronglyProgressive ℱc M :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ ((hM_ad t).mono (ℱ.le t) le_rfl).stronglyMeasurable) hM_cont
  have hX_prog : IsStronglyProgressive ℱc X :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ ((hX_ad t).mono (ℱ.le t) le_rfl).stronglyMeasurable) hX_cont
  have hρ_stc : IsStoppingTime ℱc ρ := fun t ↦ ℱ.le t _ (hρ t)
  let Xstop : ℝ≥0 → Ω → ℝ := MeasureTheory.stoppedProcess X ρ
  have hXstop_cont : ∀ ω, Continuous (Xstop · ω) := fun ω ↦ by
    cases hρw : ρ ω with
    | top =>
      have heq : (fun t ↦ Xstop t ω) = fun t ↦ X t ω := by
        ext t; dsimp only [Xstop]; rw [stoppedProcess_eq_of_le (hρw ▸ le_top)]
      rw [heq]; exact hX_cont ω
    | coe u =>
      have heq : (fun t ↦ Xstop t ω) = fun t ↦ X (min t u) ω := by
        ext t; dsimp only [Xstop]
        rcases le_total t u with htu | hut
        · rw [stoppedProcess_eq_of_le (hρw ▸ WithTop.coe_le_coe.mpr htu), min_eq_left htu]
        · rw [stoppedProcess_eq_of_ge (hρw ▸ WithTop.coe_le_coe.mpr hut),
            show (ρ ω).untopA = u by rw [hρw]; rfl, min_eq_right hut]
      rw [heq]; exact (hX_cont ω).comp (continuous_id.min continuous_const)
  have hXstop_meas : ∀ t : ℝ≥0, Measurable (Xstop t) := fun t ↦ by
    have hst : IsStoppingTime ℱc (fun ω ↦ min (ρ ω) (t : WithTop ℝ≥0)) :=
      hρ_stc.min (isStoppingTime_const ℱc t)
    have hm := (measurable_stoppedValue hX_prog hst).mono hst.measurableSpace_le le_rfl
    have heq : Xstop t = stoppedValue X (fun ω ↦ min (ρ ω) (t : WithTop ℝ≥0)) := by
      ext ω
      by_cases hle : (t : WithTop ℝ≥0) ≤ ρ ω
      · have hmin : min (ρ ω) (t : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := min_eq_right hle
        change stoppedProcess X ρ t ω = X (min (ρ ω) (t : WithTop ℝ≥0)).untopA ω
        rw [hmin, stoppedProcess_eq_of_le hle]; rfl
      · have hlt := lt_of_not_ge hle
        have hmin : min (ρ ω) (t : WithTop ℝ≥0) = ρ ω := min_eq_left hlt.le
        change stoppedProcess X ρ t ω = X (min (ρ ω) (t : WithTop ℝ≥0)).untopA ω
        rw [hmin, stoppedProcess_eq_of_ge hlt.le]
    rwa [heq]
  have hXstop_ab : ∀ {ω : Ω}, B 0 ω = 0 → ∀ t : ℝ≥0, Xstop t ω ∈ Icc a₀ b₀ := by
    intro ω hB0 t; dsimp only [Xstop]
    by_cases hle : (t : WithTop ℝ≥0) ≤ ρ ω
    · rw [stoppedProcess_eq_of_le hle]; exact (hbox_le hB0 hle).1
    · cases hρw : ρ ω with
      | top => exact absurd (hρw ▸ le_top) hle
      | coe u =>
        rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le, show (ρ ω).untopA = u by rw [hρw]; rfl]
        exact (hbox_le hB0 (hρw ▸ le_rfl)).1
  have hmod_le_ba : ∀ {ω : Ω}, B 0 ω = 0 → ∀ (T : ℝ≥0) {δ : ℝ}, 0 ≤ δ →
      pathModulus (Xstop · ω) T δ ≤ b₀ - a₀ := by
    intro ω hB0 T δ hδ
    rw [pathModulus_def]
    refine csSup_le ⟨0, ⟨0, 0, zero_le, zero_le, by simp [hδ], by simp⟩⟩ ?_
    rintro d ⟨s, t, _, _, _, rfl⟩
    have hs := hXstop_ab hB0 s; have ht := hXstop_ab hB0 t
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hT_eps_bounds : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let Fε : ℝ≥0 → Ω → ℝ := fun t ω ↦
        Real.exp (-r * (t : ℝ)) * smoothPasteMoll r σ K c ε (X t ω) (M t ω)
      (∫ ω, stoppedValueReal Fε (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P ≤
        smoothPasteMoll r σ K c ε x xbar + Cgen * (4 * ε * √(T : ℝ) / (√(2 * π) * σ))) ∧
      ((∀ {ω}, B 0 ω = 0 → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω → a ≤ X t ω) →
        smoothPasteMoll r σ K c ε x xbar - Cgen * (4 * ε * √(T : ℝ) / (√(2 * π) * σ)) ≤
          ∫ ω, stoppedValueReal Fε (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P) := by
    intro T ε hε_pos hε_le Fε
    obtain ⟨hΨ_cd, hm_lip, _, _, hgen_bdd, hgen_up, hgen_lo, _⟩ := hprops ε hε_pos hε_le
    have hstep_ineq := fun (n k : ℕ) (hk : k < n + 1) ↦
      step_ineq_smoothPasteMoll hB hcont hr hσ hK hc hxx hxc hxk hρ hρ_le
        hL₁_nn hCgen_nn hΨ_cd hm_lip hgen_bdd hgen_up hgen_lo T n k hk
    have htele_n : ∀ n : ℕ,
        let N := n + 1
        (∫ ω, stoppedValueReal Fε (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P ≤
          smoothPasteMoll r σ K c ε x xbar + Cgen * (4 * ε * √(T : ℝ) / (√(2 * π) * σ)) +
          2 * L₁ * (b₀ - a₀) *
            ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P) ∧
        ((∀ {ω}, B 0 ω = 0 → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω → a ≤ X t ω) →
          smoothPasteMoll r σ K c ε x xbar - Cgen * (4 * ε * √(T : ℝ) / (√(2 * π) * σ)) -
          2 * L₁ * (b₀ - a₀) *
            ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P ≤
          ∫ ω, stoppedValueReal Fε (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P) := by
      intro n N
      have hN_pos : 0 < N := Nat.succ_pos n
      let g_ind : ℕ → Ω → ℝ := fun k ω ↦ ∫ s in Ioc (gridTime T N k) (gridTime T N (k + 1)),
        (if (s : WithTop ℝ≥0) ≤ ρ ω then
          Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω)
        else 0) ∂nnvolume
      let g_mod : ℕ → Ω → ℝ := fun k ω ↦
        pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
          (M (min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0)).untopA ω -
           M (min (ρ ω) (gridTime T N k : WithTop ℝ≥0)).untopA ω)
      have hg_ind_int : ∀ k < N, Integrable (g_ind k) P := by
        intro k hk
        have htk_le : gridTime T N k ≤ gridTime T N (k + 1) := gridTime_mono T N (Nat.le_succ k)
        have htk1_le_T : gridTime T N (k + 1) ≤ T :=
          (gridTime_mono T N hk).trans_eq (gridTime_self T hN_pos)
        let e₁ : ℝ≥0 → Iic T := fun t ↦ ⟨min t T, min_le_right _ _⟩
        have he₁ : Measurable e₁ :=
          ((continuous_id.min continuous_const).subtype_mk _).measurable
        let eT : ℝ≥0 × Ω → Iic T × Ω := fun p ↦ (e₁ p.1, p.2)
        have heT : Measurable eT := (he₁.comp measurable_fst).prodMk measurable_snd
        have hXT_meas : Measurable (fun p : ℝ≥0 × Ω ↦ X (min p.1 T) p.2) :=
          (hX_prog T).measurable.comp heT
        have hset_p : MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ ρ p.2} :=
          measurableSet_le (WithTop.measurable_coe.comp measurable_fst)
            (hρ_stc.measurable'.comp measurable_snd)
        have hm_unc : Measurable (fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ ρ p.2 then
            Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X (min p.1 T) p.2)
          else 0) :=
          Measurable.ite hset_p
            (measurable_const.mul ((measurable_const.indicator measurableSet_Ioo).comp hXT_meas))
            measurable_const
        have hae_gind : (fun ω ↦ ∫ s in Ioc (gridTime T N k) (gridTime T N (k + 1)),
            (if (s : WithTop ℝ≥0) ≤ ρ ω then
              Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X (min s T) ω)
            else 0) ∂nnvolume) =ᵐ[P] g_ind k :=
          Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            rw [min_eq_left (hs.2.trans htk1_le_T)]
        refine ((integrable_const
            (Cgen * ((gridTime T N (k + 1) : ℝ) - (gridTime T N k : ℝ)))).mono'
          hm_unc.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)).congr hae_gind
        rw [Real.norm_eq_abs]
        have hion : IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then
            Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X (min s T) ω) else 0)
            (Ioc (gridTime T N k) (gridTime T N (k + 1))) nnvolume := by
          refine (integrableOn_const (C := Cgen) (hs := measure_Ioc_lt_top.ne)).mono'
            ((hm_unc.comp
              (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable)
            ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
          rw [Real.norm_eq_abs]; split_ifs
          · rw [abs_mul, abs_of_nonneg hCgen_nn]
            by_cases hx : X (min s T) ω ∈ Ioo (a - ε) (a + ε)
            · rw [indicator_of_mem hx]; norm_num
            · rw [indicator_of_notMem hx]; norm_num [hCgen_nn]
          · rw [abs_zero]; exact hCgen_nn
        calc |∫ s in Ioc (gridTime T N k) (gridTime T N (k + 1)), _ ∂nnvolume|
            ≤ ∫ s in Ioc (gridTime T N k) (gridTime T N (k + 1)), |_| ∂nnvolume :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in Ioc (gridTime T N k) (gridTime T N (k + 1)), Cgen ∂nnvolume := by
              refine setIntegral_mono_on hion.abs
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s _ ↦ ?_
              split_ifs
              · rw [abs_mul, abs_of_nonneg hCgen_nn]
                by_cases hx : X (min s T) ω ∈ Ioo (a - ε) (a + ε)
                · rw [indicator_of_mem hx]; norm_num
                · rw [indicator_of_notMem hx]; norm_num [hCgen_nn]
              · rw [abs_zero]; exact hCgen_nn
          _ = Cgen * ((gridTime T N (k + 1) : ℝ) - (gridTime T N k : ℝ)) := by
              rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, smul_eq_mul, mul_comm,
                ENNReal.coe_toReal, NNReal.coe_sub htk_le]
      have hg_mod_int : ∀ k < N, Integrable (g_mod k) P := by
        intro k _
        have hm_mod : Measurable (fun ω ↦ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ))) :=
          measurable_pathModulus_of_measurable hXstop_meas hXstop_cont T (by positivity)
        have hst1 : IsStoppingTime ℱc (fun ω ↦ min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0)) :=
          hρ_stc.min (isStoppingTime_const ℱc _)
        have hst0 : IsStoppingTime ℱc (fun ω ↦ min (ρ ω) (gridTime T N k : WithTop ℝ≥0)) :=
          hρ_stc.min (isStoppingTime_const ℱc _)
        have hm1 : Measurable
            (stoppedValue M (fun ω ↦ min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0))) :=
          (measurable_stoppedValue hM_prog hst1).mono hst1.measurableSpace_le le_rfl
        have hm0 : Measurable (stoppedValue M (fun ω ↦ min (ρ ω) (gridTime T N k : WithTop ℝ≥0))) :=
          (measurable_stoppedValue hM_prog hst0).mono hst0.measurableSpace_le le_rfl
        refine (integrable_const ((b₀ - a₀) * (b₀ - a₀))).mono'
          (hm_mod.mul (hm1.sub hm0)).aestronglyMeasurable ?_
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        obtain ⟨_, hMu1⟩ := hbox_le hB0
          (t := (min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0)).untopA) (by
            cases hval : min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0) with
            | top => exact absurd hval ((min_le_right _ _).trans_lt (WithTop.coe_lt_top _)).ne
            | coe u =>
              have h1 : (u : WithTop ℝ≥0) = min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0) :=
                hval.symm
              change (u : WithTop ℝ≥0) ≤ ρ ω; rw [h1]; exact min_le_left _ _)
        obtain ⟨_, hMu0⟩ := hbox_le hB0
          (t := (min (ρ ω) (gridTime T N k : WithTop ℝ≥0)).untopA) (by
            cases hval : min (ρ ω) (gridTime T N k : WithTop ℝ≥0) with
            | top => exact absurd hval ((min_le_right _ _).trans_lt (WithTop.coe_lt_top _)).ne
            | coe u =>
              have h1 : (u : WithTop ℝ≥0) = min (ρ ω) (gridTime T N k : WithTop ℝ≥0) := hval.symm
              change (u : WithTop ℝ≥0) ≤ ρ ω; rw [h1]; exact min_le_left _ _)
        have hmod_nn : 0 ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) :=
          pathModulus_nonneg _ (hXstop_cont ω) T (by positivity)
        have hmod_le := hmod_le_ba hB0 T (by positivity : 0 ≤ (T : ℝ) / (N : ℝ))
        have hM_diff_le : |M (min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0)).untopA ω -
            M (min (ρ ω) (gridTime T N k : WithTop ℝ≥0)).untopA ω| ≤ b₀ - a₀ := by
          rw [abs_le]; constructor <;> linarith [hMu1.1, hMu1.2, hMu0.1, hMu0.2]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hmod_nn]
        exact mul_le_mul hmod_le hM_diff_le (abs_nonneg _) (by linarith)
      have hsum_lhs : (∑ k ∈ Finset.range N,
          (∫ ω, stoppedValueReal Fε
              (fun ω' ↦ min (ρ ω') (gridTime T N (k + 1) : WithTop ℝ≥0)) ω ∂P -
            ∫ ω, stoppedValueReal Fε
              (fun ω' ↦ min (ρ ω') (gridTime T N k : WithTop ℝ≥0)) ω ∂P)) =
          ∫ ω, stoppedValueReal Fε (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P -
          smoothPasteMoll r σ K c ε x xbar := by
        rw [Finset.sum_range_sub (fun k ↦
          ∫ ω, stoppedValueReal Fε (fun ω' ↦ min (ρ ω') (gridTime T N k : WithTop ℝ≥0)) ω ∂P) N]
        simp only [gridTime_self T hN_pos, gridTime_zero T N]
        have h0_ae : stoppedValueReal Fε (fun ω' ↦ min (ρ ω') ((0 : ℝ≥0) : WithTop ℝ≥0)) =ᵐ[P]
            fun _ ↦ smoothPasteMoll r σ K c ε x xbar := by
          filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
          have hmin : min (ρ ω) ((0 : ℝ≥0) : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) :=
            min_eq_right bot_le
          rw [stoppedValueReal_coe Fε (fun ω' ↦ min (ρ ω') ((0 : ℝ≥0) : WithTop ℝ≥0)) hmin]
          simp [Fε, X, M, logPrice_apply, runningMaxLogPrice_apply, hB0, hxx]
        rw [integral_congr_ae h0_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hsum_int : ∀ (f : ℕ → Ω → ℝ) (s : Finset ℕ),
          (∀ k ∈ s, Integrable (f k) P) → Integrable (fun ω ↦ ∑ k ∈ s, f k ω) P :=
        fun f s ↦ Finset.induction_on s (fun _ ↦ integrable_zero _ _ _)
          (fun a s ha ih hs ↦ by
            simp only [Finset.sum_insert ha]
            exact (hs a (Finset.mem_insert_self a s)).add
              (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)))
      have hsum_ind : (∑ k ∈ Finset.range N, ∫ ω, g_ind k ω ∂P) ≤
          Cgen * (4 * ε * √(T : ℝ) / (√(2 * π) * σ)) := by
        rw [integral_finset_range_eq_sum g_ind N hg_ind_int]
        have hfull_int : Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T,
            Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) ∂nnvolume) P := by
          let e₁ : ℝ≥0 → Iic T := fun t ↦ ⟨min t T, min_le_right _ _⟩
          have he₁ : Measurable e₁ :=
            ((continuous_id.min continuous_const).subtype_mk _).measurable
          let eT : ℝ≥0 × Ω → Iic T × Ω := fun p ↦ (e₁ p.1, p.2)
          have heT : Measurable eT := (he₁.comp measurable_fst).prodMk measurable_snd
          have hXT_meas : Measurable (fun p : ℝ≥0 × Ω ↦ X (min p.1 T) p.2) :=
            (hX_prog T).measurable.comp heT
          have hm : Measurable (fun p : ℝ≥0 × Ω ↦
              Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ))
                (X (min p.1 T) p.2)) :=
            measurable_const.mul ((measurable_const.indicator measurableSet_Ioo).comp hXT_meas)
          have hae_full : (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T,
              Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ))
                (X (min s T) ω) ∂nnvolume) =ᵐ[P]
              fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T,
                Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) ∂nnvolume :=
            Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
              rw [min_eq_left hs.2]
          refine ((integrable_const (Cgen * (T : ℝ))).mono'
            hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
            (.of_forall fun ω ↦ ?_)).congr hae_full
          rw [Real.norm_eq_abs]
          have hion : IntegrableOn (fun s : ℝ≥0 ↦
              Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X (min s T) ω))
              (Ioc 0 T) nnvolume := by
            refine (integrableOn_const (C := Cgen) (hs := measure_Ioc_lt_top.ne)).mono'
              ((hm.comp
                (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable)
              ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCgen_nn]
            by_cases hx : X (min s T) ω ∈ Ioo (a - ε) (a + ε)
            · rw [indicator_of_mem hx]; norm_num
            · rw [indicator_of_notMem hx]; norm_num [hCgen_nn]
          calc |∫ s in Ioc (0 : ℝ≥0) T,
                Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ))
                  (X (min s T) ω) ∂nnvolume|
              ≤ ∫ s in Ioc (0 : ℝ≥0) T,
                |Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ))
                  (X (min s T) ω)| ∂nnvolume := abs_integral_le_integral_abs
            _ ≤ ∫ _ in Ioc (0 : ℝ≥0) T, Cgen ∂nnvolume := by
                refine setIntegral_mono_on hion.abs
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                  fun s _ ↦ ?_
                rw [abs_mul, abs_of_nonneg hCgen_nn]
                by_cases hx : X (min s T) ω ∈ Ioo (a - ε) (a + ε)
                · rw [indicator_of_mem hx]; norm_num
                · rw [indicator_of_notMem hx]; norm_num [hCgen_nn]
            _ = Cgen * (T : ℝ) := by
                rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, smul_eq_mul, mul_comm,
                  tsub_zero, ENNReal.coe_toReal]
        have hpt_le : ∀ ω : Ω, (∑ k ∈ Finset.range N, g_ind k ω) ≤
            ∫ s in Ioc (0 : ℝ≥0) T,
              Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) ∂nnvolume := by
          intro ω
          have hion_Ioc : ∀ b : ℝ≥0, IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then
              Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) else 0)
              (Ioc 0 b) nnvolume := fun b ↦ by
            have hset : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ ω} :=
              measurableSet_le (show Measurable (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) from
                WithTop.measurable_coe) measurable_const
            have hmeas : Measurable (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then
                Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) else 0) :=
              Measurable.ite hset (measurable_const.mul
                ((measurable_const.indicator measurableSet_Ioo).comp (hX_cont ω).measurable))
                measurable_const
            refine (integrableOn_const (C := Cgen) (hs := measure_Ioc_lt_top.ne)).mono'
              hmeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
            rw [Real.norm_eq_abs]; split_ifs
            · rw [abs_mul, abs_of_nonneg hCgen_nn]
              by_cases hx : X s ω ∈ Ioo (a - ε) (a + ε)
              · rw [indicator_of_mem hx]; norm_num
              · rw [indicator_of_notMem hx]; norm_num [hCgen_nn]
            · rw [abs_zero]; exact hCgen_nn
          have hpiece : ∀ m : ℕ, m ≤ N →
              (∑ k ∈ Finset.range m, g_ind k ω) =
              ∫ s in Ioc (0 : ℝ≥0) (gridTime T N m),
                (if (s : WithTop ℝ≥0) ≤ ρ ω then
                  Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω)
                else 0) ∂nnvolume := by
            intro m hm
            induction m with
            | zero => simp [gridTime_zero]
            | succ j ih =>
              rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
              have h0_le : (0 : ℝ≥0) ≤ gridTime T N j := bot_le
              have hj_le : gridTime T N j ≤ gridTime T N (j + 1) :=
                gridTime_mono T N (Nat.le_succ j)
              have hion_j1 := hion_Ioc (gridTime T N (j + 1))
              rw [← Ioc_union_Ioc_eq_Ioc h0_le hj_le, setIntegral_union
                (disjoint_left.mpr fun s (h1 : s ∈ Ioc 0 (gridTime T N j))
                  (h2 : s ∈ Ioc (gridTime T N j) (gridTime T N (j + 1))) ↦
                    not_lt_of_ge h1.2 h2.1)
                measurableSet_Ioc (hion_j1.mono_set (Ioc_subset_Ioc_right hj_le))
                (hion_j1.mono_set (Ioc_subset_Ioc_left h0_le))]
          rw [hpiece N le_rfl, gridTime_self T hN_pos]
          have hion_T2 : IntegrableOn (fun s : ℝ≥0 ↦
              Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω))
              (Ioc 0 T) nnvolume := by
            refine (integrableOn_const (C := Cgen) (hs := measure_Ioc_lt_top.ne)).mono'
              ((measurable_const.mul ((measurable_const.indicator measurableSet_Ioo).comp
                (hX_cont ω).measurable)).aestronglyMeasurable)
              ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCgen_nn]
            by_cases hx : X s ω ∈ Ioo (a - ε) (a + ε)
            · rw [indicator_of_mem hx]; norm_num
            · rw [indicator_of_notMem hx]; norm_num [hCgen_nn]
          refine setIntegral_mono_on (hion_Ioc T) hion_T2 measurableSet_Ioc fun s _ ↦ ?_
          split_ifs
          · exact le_rfl
          · by_cases hx : X s ω ∈ Ioo (a - ε) (a + ε)
            · simp [indicator_of_mem hx, hCgen_nn]
            · simp [indicator_of_notMem hx]
        calc ∫ ω, (∑ k ∈ Finset.range N, g_ind k ω) ∂P
            ≤ ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T,
                Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω)
                  ∂nnvolume) ∂P :=
              integral_mono
                (hsum_int g_ind _ fun k hk ↦ hg_ind_int k (Finset.mem_range.mp hk))
                hfull_int hpt_le
          _ = Cgen * ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T,
                (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) ∂nnvolume) ∂P := by
              have hpull : (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T,
                  Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω)
                    ∂nnvolume) =
                  fun ω ↦ Cgen * ∫ s in Ioc (0 : ℝ≥0) T,
                    (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) ∂nnvolume := by
                ext ω; exact integral_const_mul _ _
              rw [hpull, integral_const_mul]
          _ ≤ Cgen * (4 * ε * √(T : ℝ) / (√(2 * π) * σ)) :=
              mul_le_mul_of_nonneg_left (integral_Ioc_indicator_logPrice_le hB hcont hσ hε_pos T)
                hCgen_nn
      have hsum_mod : (∑ k ∈ Finset.range N, ∫ ω, g_mod k ω ∂P) ≤
          (b₀ - a₀) * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P := by
        rw [integral_finset_range_eq_sum g_mod N hg_mod_int]
        have hm_mod : Measurable (fun ω ↦ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ))) :=
          measurable_pathModulus_of_measurable hXstop_meas hXstop_cont T (by positivity)
        have hmod_int : Integrable (fun ω ↦ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ))) P := by
          refine (integrable_const (b₀ - a₀)).mono' hm_mod.aestronglyMeasurable ?_
          filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
          rw [Real.norm_eq_abs,
            abs_of_nonneg (pathModulus_nonneg _ (hXstop_cont ω) T (by positivity))]
          exact hmod_le_ba hB0 T (by positivity : 0 ≤ (T : ℝ) / (N : ℝ))
        rw [← integral_const_mul]
        refine integral_mono_ae
          (hsum_int g_mod _ fun k hk ↦ hg_mod_int k (Finset.mem_range.mp hk))
          (hmod_int.const_mul (b₀ - a₀)) ?_
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        have htele_w : (∑ k ∈ Finset.range N, g_mod k ω) =
            pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
              (M (min (ρ ω) (T : WithTop ℝ≥0)).untopA ω -
               M (min (ρ ω) ((0 : ℝ≥0) : WithTop ℝ≥0)).untopA ω) := by
          dsimp only [g_mod]; rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_range_sub
            (fun k ↦ M (min (ρ ω) (gridTime T N k : WithTop ℝ≥0)).untopA ω) N]
          simp only [gridTime_self T hN_pos, gridTime_zero T N]
        rw [htele_w]
        have hMT_le_ρ : ((min (ρ ω) (T : WithTop ℝ≥0)).untopA : WithTop ℝ≥0) ≤ ρ ω := by
          cases hval : min (ρ ω) (T : WithTop ℝ≥0) with
          | top => exact absurd hval ((min_le_right _ _).trans_lt (WithTop.coe_lt_top _)).ne
          | coe u => exact hval ▸ min_le_left _ _
        obtain ⟨_, hMT⟩ := hbox_le hB0 hMT_le_ρ
        have hmin0 : min (ρ ω) ((0 : ℝ≥0) : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) :=
          min_eq_right bot_le
        have hM0_eq : M (min (ρ ω) ((0 : ℝ≥0) : WithTop ℝ≥0)).untopA ω = xbar := by
          rw [hmin0]; simp [M, runningMaxLogPrice_apply, logPrice_apply, hB0, hxx]
        have hmod_nn : 0 ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) :=
          pathModulus_nonneg _ (hXstop_cont ω) T (by positivity)
        have ha₀_le_xbar : a₀ ≤ xbar := by
          dsimp only [a₀]; linarith [min_le_right a (xbar - c)]
        have hdiff_le : M (min (ρ ω) (T : WithTop ℝ≥0)).untopA ω -
            M (min (ρ ω) ((0 : ℝ≥0) : WithTop ℝ≥0)).untopA ω ≤ b₀ - a₀ := by
          rw [hM0_eq]; linarith [hMT.2, ha₀_le_xbar]
        calc pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
              (M (min (ρ ω) (T : WithTop ℝ≥0)).untopA ω -
               M (min (ρ ω) ((0 : ℝ≥0) : WithTop ℝ≥0)).untopA ω)
            ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) * (b₀ - a₀) :=
              mul_le_mul_of_nonneg_left hdiff_le hmod_nn
          _ = (b₀ - a₀) * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) := mul_comm _ _
      have hsum_up := Finset.sum_le_sum (s := Finset.range N)
        fun k hk ↦ (hstep_ineq n k (Finset.mem_range.mp hk)).1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_lhs] at hsum_up
      refine ⟨?_, fun hX_ge_a ↦ ?_⟩
      · have h2L : 0 ≤ 2 * L₁ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsum_mod h2L]
      · have hsum_lo := Finset.sum_le_sum (s := Finset.range N)
          fun k hk ↦ (hstep_ineq n k (Finset.mem_range.mp hk)).2 hX_ge_a
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum_lhs]
          at hsum_lo
        have h2L : 0 ≤ 2 * L₁ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsum_mod h2L]
    have hmod_tendsto : Tendsto (fun n : ℕ ↦
        2 * L₁ * (b₀ - a₀) * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / ((n + 1 : ℕ) : ℝ)) ∂P)
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ ↦
          ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / ((n + 1 : ℕ) : ℝ)) ∂P)
          atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ b₀ - a₀)
          (fun n ↦ (measurable_pathModulus_of_measurable hXstop_meas hXstop_cont T
            (by positivity)).aestronglyMeasurable)
          (integrable_const _) (fun n ↦ ?_) ?_
        · filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
          rw [Real.norm_eq_abs,
            abs_of_nonneg (pathModulus_nonneg _ (hXstop_cont ω) T (by positivity))]
          exact hmod_le_ba hB0 T (by positivity)
        · filter_upwards [] with ω
          simpa only [Nat.cast_add, Nat.cast_one] using tendsto_pathModulus_zero (hXstop_cont ω) T
      rw [integral_zero] at hdom
      simpa using hdom.const_mul (2 * L₁ * (b₀ - a₀))
    refine ⟨?_, fun hX_ge_a ↦ ?_⟩
    · refine le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa [add_zero] using
        ((tendsto_const_nhds (x :=
          smoothPasteMoll r σ K c ε x xbar + Cgen * (4 * ε * √(T : ℝ) / (√(2 * π) * σ)))).add
          hmod_tendsto)) fun n ↦ (htele_n n).1
    · refine le_of_tendsto_of_tendsto' (by simpa [sub_zero] using
        ((tendsto_const_nhds (x :=
          smoothPasteMoll r σ K c ε x xbar - Cgen * (4 * ε * √(T : ℝ) / (√(2 * π) * σ)))).sub
          hmod_tendsto)) tendsto_const_nhds fun n ↦ (htele_n n).2 hX_ge_a
  -- Step 2: Send ε = 1 / (m + 1) → 0⁺ for fixed T
  let F0 : ℝ≥0 → Ω → ℝ := fun t ω ↦
    Real.exp (-r * (t : ℝ)) * smoothPasteGlobal r σ K c (X t ω) (M t ω)
  let Fε_fn : ℝ → ℝ≥0 → Ω → ℝ := fun ε t ω ↦
    Real.exp (-r * (t : ℝ)) * smoothPasteMoll r σ K c ε (X t ω) (M t ω)
  obtain ⟨Cmoll, hCmoll⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuous_smoothPasteMoll (ε := 1) hr hσ hK hc).continuousOn (s := Icc a₀ b₀ ×ˢ Icc a₀ b₀)
  let C_glob : ℝ := max Cmoll 0 + M₂
  have hC_glob_nn : 0 ≤ C_glob := by dsimp only [C_glob]; positivity
  have hFε_aesm : ∀ (ε : ℝ) (S : Ω → WithTop ℝ≥0), IsStoppingTime ℱc S → (∀ ω, S ω < ⊤) →
      AEStronglyMeasurable (stoppedValueReal (Fε_fn ε) S) P := by
    intro ε S hS hS_fin
    have hprog : IsStronglyProgressive ℱc (Fε_fn ε) :=
      StronglyAdapted.isStronglyProgressive_of_continuous
        (fun t ↦ (measurable_const.mul
          ((continuous_smoothPasteMoll (ε := ε) hr hσ hK hc).measurable.comp
            (((hX_ad t).mono (ℱ.le t) le_rfl).prodMk
              ((hM_ad t).mono (ℱ.le t) le_rfl)))).stronglyMeasurable)
        (fun ω ↦ (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          ((continuous_smoothPasteMoll (ε := ε) hr hσ hK hc).comp
            ((hX_cont ω).prodMk (hM_cont ω))))
    have heq : stoppedValueReal (Fε_fn ε) S = stoppedValue (Fε_fn ε) S := by
      ext ω; exact stoppedValueReal_eq_stoppedValue_of_ne_top _ _ (hS_fin ω).ne
    rw [heq]
    exact ((measurable_stoppedValue hprog hS).mono
      hS.measurableSpace_le le_rfl).aestronglyMeasurable
  have hu_eq_fn : ∀ (T : ℝ≥0) (ω : Ω), min (ρ ω) (T : WithTop ℝ≥0) =
      (((min (ρ ω) (T : WithTop ℝ≥0)).untopA : ℝ≥0) : WithTop ℝ≥0) := fun T ω ↦ by
    cases h : min (ρ ω) (T : WithTop ℝ≥0) with
    | top => exact absurd h ((min_le_right _ _).trans_lt (WithTop.coe_lt_top _)).ne
    | coe v => rfl
  have hF0_close : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (T : ℝ≥0) {ω : Ω}, B 0 ω = 0 →
      |stoppedValueReal (Fε_fn ε) (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω -
       stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω| ≤ M₂ * ε ^ 2 := by
    intro ε hε_p hε_l T ω hB0
    let u : ℝ≥0 := (min (ρ ω) (T : WithTop ℝ≥0)).untopA; have hu_eq := hu_eq_fn T ω
    have hu_le : (u : WithTop ℝ≥0) ≤ ρ ω := hu_eq ▸ min_le_left _ _
    have hXM_mc : M u ω - c ≤ X u ω :=
      le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hxc
        (hu_le.trans ((hρ_le ω).trans (min_le_left _ _)))
    rw [stoppedValueReal_coe (Fε_fn ε) _ hu_eq, stoppedValueReal_coe F0 _ hu_eq]
    dsimp only [Fε_fn, F0]
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-r * (u : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) u.coe_nonneg)
    have hunif := (hprops ε hε_p hε_l).2.2.2.2.2.2.2 (X u ω) (M u ω) hXM_mc
    have hind : (Ioo (a - ε) (a + ε)).indicator (fun _ ↦ M₂ * ε ^ 2) (X u ω) ≤ M₂ * ε ^ 2 :=
      indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ by positivity)
    calc Real.exp (-r * (u : ℝ)) * |smoothPasteMoll r σ K c ε (X u ω) (M u ω) -
            smoothPasteGlobal r σ K c (X u ω) (M u ω)|
        ≤ 1 * (M₂ * ε ^ 2) := mul_le_mul hexp (hunif.trans hind) (abs_nonneg _) zero_le_one
      _ = M₂ * ε ^ 2 := one_mul _
  have hF0_T_bdd : ∀ (T : ℝ≥0) {ω : Ω}, B 0 ω = 0 →
      |stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω| ≤ C_glob := by
    intro T ω hB0
    let u : ℝ≥0 := (min (ρ ω) (T : WithTop ℝ≥0)).untopA; have hu_eq := hu_eq_fn T ω
    have hu_le : (u : WithTop ℝ≥0) ≤ ρ ω := hu_eq ▸ min_le_left _ _
    obtain ⟨hXu, hMu⟩ := hbox_le hB0 hu_le
    have h1_bdd : |stoppedValueReal (Fε_fn 1) (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω| ≤
        max Cmoll 0 := by
      rw [stoppedValueReal_coe (Fε_fn 1) _ hu_eq]
      dsimp only [Fε_fn]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-r * (u : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) u.coe_nonneg)
      have hm1 : |smoothPasteMoll r σ K c 1 (X u ω) (M u ω)| ≤ max Cmoll 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hCmoll (X u ω, M u ω) ⟨hXu, hMu⟩)
          (le_max_left _ _)
      calc Real.exp (-r * (u : ℝ)) * |smoothPasteMoll r σ K c 1 (X u ω) (M u ω)|
          ≤ 1 * max Cmoll 0 := mul_le_mul hexp hm1 (abs_nonneg _) zero_le_one
        _ = max Cmoll 0 := one_mul _
    have hcl := hF0_close zero_lt_one le_rfl T hB0
    have htri := abs_sub_abs_le_abs_sub
      (stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω)
      (stoppedValueReal (Fε_fn 1) (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω)
    rw [abs_sub_comm] at hcl; dsimp only [C_glob]; linarith
  have hT_step : ∀ T : ℝ≥0,
      AEStronglyMeasurable (stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0))) P ∧
      (∫ ω, stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P ≤
        smoothPasteGlobal r σ K c x xbar) ∧
      ((∀ {ω}, B 0 ω = 0 → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω → a ≤ X t ω) →
        smoothPasteGlobal r σ K c x xbar ≤
          ∫ ω, stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P) := by
    intro T
    let εm : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
    have hεm_pos : ∀ m : ℕ, 0 < εm m := fun m ↦ by dsimp only [εm]; positivity
    have hεm_le : ∀ m : ℕ, εm m ≤ 1 := fun m ↦ by
      dsimp only [εm]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_add_left 1 m
    have hεm_lim : Tendsto εm atTop (𝓝 0) := by
      simpa only [εm, Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
    have hM2_lim : Tendsto (fun m : ℕ ↦ M₂ * εm m ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M₂)).mul (hεm_lim.pow 2)
    have hST_st : IsStoppingTime ℱc (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) :=
      hρ_stc.min (isStoppingTime_const ℱc T)
    have hST_fin : ∀ ω, min (ρ ω) (T : WithTop ℝ≥0) < ⊤ := fun ω ↦
      (min_le_right _ _).trans_lt (WithTop.coe_lt_top T)
    have hae_conv : ∀ᵐ ω ∂P, Tendsto
        (fun m : ℕ ↦ stoppedValueReal (Fε_fn (εm m)) (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω)
        atTop (𝓝 (stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω)) := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ by simpa [Real.norm_eq_abs] using hF0_close (hεm_pos m) (hεm_le m) T hB0) hM2_lim
    have hF0_aesm : AEStronglyMeasurable
        (stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0))) P :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ hFε_aesm (εm m) _ hST_st hST_fin) hae_conv
    have hint_lim : Tendsto (fun m : ℕ ↦
        ∫ ω, stoppedValueReal (Fε_fn (εm m)) (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P)
        atTop (𝓝 (∫ ω, stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_glob + M₂)
        (fun m ↦ hFε_aesm (εm m) _ hST_st hST_fin) (integrable_const _) (fun m ↦ ?_) hae_conv
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
      rw [Real.norm_eq_abs]
      have h1 := hF0_close (hεm_pos m) (hεm_le m) T hB0; have h2 := hF0_T_bdd T hB0
      have htri := abs_sub_abs_le_abs_sub
        (stoppedValueReal (Fε_fn (εm m)) (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω)
        (stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω)
      have hsq1 : εm m ^ 2 ≤ 1 := by nlinarith [hεm_pos m, hεm_le m]
      nlinarith
    have hΨ0_lim : Tendsto (fun m : ℕ ↦ smoothPasteMoll r σ K c (εm m) x xbar) atTop
        (𝓝 (smoothPasteGlobal r σ K c x xbar)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hM2_lim
      rw [Real.norm_eq_abs]
      exact ((hprops (εm m) (hεm_pos m) (hεm_le m)).2.2.2.2.2.2.2 x xbar hxc).trans
        (indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ by positivity))
    have herr_lim :
        Tendsto (fun m : ℕ ↦ Cgen * (4 * εm m * √(T : ℝ) / (√(2 * π) * σ))) atTop (𝓝 0) := by
      have heq : (fun m : ℕ ↦ Cgen * (4 * εm m * √(T : ℝ) / (√(2 * π) * σ))) =
          fun m ↦ (Cgen * 4 * √(T : ℝ) / (√(2 * π) * σ)) * εm m := by ext m; ring
      rw [heq]; simpa using tendsto_const_nhds.mul hεm_lim
    exact ⟨hF0_aesm,
      le_of_tendsto_of_tendsto' hint_lim (by simpa [add_zero] using hΨ0_lim.add herr_lim)
        fun m ↦ (hT_eps_bounds T (εm m) (hεm_pos m) (hεm_le m)).1,
      fun hX_ge_a ↦ le_of_tendsto_of_tendsto' (by simpa [sub_zero] using hΨ0_lim.sub herr_lim)
        hint_lim fun m ↦ (hT_eps_bounds T (εm m) (hεm_pos m) (hεm_le m)).2 hX_ge_a⟩
  have hae_N_conv : ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ stoppedValueReal F0 (fun ω' ↦ min (ρ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω)
      atTop (𝓝 (stoppedValueReal F0 ρ ω)) := by
    filter_upwards [hρ_fin] with ω hρ_lt
    cases hρw : ρ ω with
    | top => exact absurd (hρw ▸ hρ_lt) (lt_irrefl _)
    | coe u =>
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
      have huN : (u : WithTop ℝ≥0) ≤ ((N : ℝ≥0) : WithTop ℝ≥0) :=
        WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)))
      rw [stoppedValueReal_coe F0 _ (by rw [hρw, min_eq_left huN]), stoppedValueReal_coe F0 ρ hρw]
  have hint_N_lim : Tendsto (fun N : ℕ ↦
      ∫ ω, stoppedValueReal F0 (fun ω' ↦ min (ρ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω ∂P)
      atTop (𝓝 (∫ ω, stoppedValueReal F0 ρ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_glob)
      (fun N ↦ (hT_step (N : ℝ≥0)).1) (integrable_const _) (fun N ↦ ?_) hae_N_conv
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
    rw [Real.norm_eq_abs]; exact hF0_T_bdd (N : ℝ≥0) hB0
  have hint_F0 : Integrable (stoppedValueReal F0 ρ) P := by
    refine (integrable_const C_glob).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun N : ℕ ↦ (hT_step (N : ℝ≥0)).1) hae_N_conv) ?_
    filter_upwards [hB.eval_zero_ae_eq_zero, hae_N_conv] with ω hB0 hconv
    rw [Real.norm_eq_abs]; exact le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hconv)
      fun N : ℕ ↦ hF0_T_bdd (N : ℝ≥0) hB0
  exact ⟨le_of_tendsto hint_N_lim (Eventually.of_forall fun N ↦ (hT_step (N : ℝ≥0)).2.1),
    fun hX_ge_a ↦ ge_of_tendsto hint_N_lim
      (Eventually.of_forall fun N ↦ (hT_step (N : ℝ≥0)).2.2 hX_ge_a), hint_F0⟩

end HJBVerificationMain

end Papers.arxiv_2509_00999
