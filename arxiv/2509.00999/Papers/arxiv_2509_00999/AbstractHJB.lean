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

public import Papers.arxiv_2509_00999.Defs

import Papers.arxiv_2509_00999.ScaleHJB
import Papers.arxiv_2509_00999.AbstractHJBMoll
import Papers.arxiv_2509_00999.HJBVerification
import Papers.arxiv_2509_00999.ParametricStoppedIto
import TauCeti.Probability.Process.HittingTime

/-!
# Abstract Piecewise-$C^2$ HJB Verification Bound (`arXiv:2509.00999v1`)

Proves the abstract HJB verification inequality (Lemma 1 of `mainrevisionarxiv.tex`,
lines 340–357) for an arbitrary candidate function $\hat{V} : \mathbb{R}^2 \to \mathbb{R}$ and
arbitrary stopping boundary $b : \mathbb{R} \to \mathbb{R}$ under sharp piecewise-$C^2$
regularity across $x = b(\overline{x})$, normal reflection
$\partial_{\overline{x}} \hat{V}(\overline{x}, \overline{x}) = 0$, and the HJB variational
inequality $(\mathcal{L}\hat{V} - r\hat{V}) \le 0$.

Because the literal global $C^2_0(\mathbb{R})$ hypotheses in Lemma 1 are unsatisfiable
(see `Papers/arxiv_2509_00999/Errata.lean`), the proof smooths $\hat{V}(\cdot, \overline{x})$ via
the right-sided $C^2$ mollifier `vhatMoll` from `Papers/arxiv_2509_00999/AbstractHJBMoll.lean`
and passes to the mesh, mollification, and horizon limits.

## Main declarations

* `abstract_hjb_verification_bound`: abstract HJB upper bound
  $V(x, \overline{x}) \le \hat{V}(x, \overline{x})$ for arbitrary $(\hat{V}, b)$ on the active
  continuation box $\overline{x} - c \le x \le \overline{x} \le \log K + c$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Real Topology Interval

section AbstractHJBVerification

/-- Abstract HJB verification upper bound (Lemma 1 of `mainrevisionarxiv.tex`,
lines 340–357) on the active continuation box $\overline{x} - c \le x \le \overline{x} \le
\log K + c$, for an arbitrary candidate function $\hat{V} : \mathbb{R}^2 \to \mathbb{R}$ and
arbitrary stopping boundary $b : \mathbb{R} \to \mathbb{R}$ satisfying piecewise-$C^2$ regularity
across $x = b(\overline{x})$, normal reflection $\partial_{\overline{x}}\hat{V}(\overline{x},
\overline{x}) = 0$, the HJB variational inequality $(\mathcal{L}\hat{V} - r\hat{V}) \le 0$, and
payoff dominance $(K - e^x)^+ \le \hat{V}(x, \overline{x})$. -/
theorem abstract_hjb_verification_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar) (hxc : xbar - c ≤ x) (hxk : xbar ≤ Real.log K + c)
    (Vhat : ℝ → ℝ → ℝ) (b : ℝ → ℝ)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Vhat p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc xbar (Real.log K + c) ∧
        p.1 ∈ Icc (p.2 - c) (Real.log K + c + 1)})
    (hV_d1 : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      DifferentiableAt ℝ (fun u ↦ Vhat u m) z)
    (hV_c1 : ∀ m ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ deriv (fun u ↦ Vhat u m) z) (Ioo (m - c) (Real.log K + c + 1)))
    (hV_d2 : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      z ≠ b m → DifferentiableAt ℝ (deriv (fun u ↦ Vhat u m)) z)
    (hV_c2 : ∀ m ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ deriv (deriv (fun u ↦ Vhat u m)) z)
        (Ioo (m - c) (Real.log K + c + 1) \ {b m}))
    (hV_b2 : ∀ m ∈ Icc xbar (Real.log K + c),
      ∃ M₂ : ℝ, ∀ z ∈ Ioo (m - c) (Real.log K + c + 1), z ≠ b m →
        |deriv (deriv (fun u ↦ Vhat u m)) z| ≤ M₂)
    (hV_dm : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      DifferentiableAt ℝ (fun m' ↦ Vhat z m') m)
    (hV_lipm : ∃ L₁ : ℝ, 0 ≤ L₁ ∧ ∀ m ∈ Icc xbar (Real.log K + c),
      ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      |deriv (fun m' ↦ Vhat z m') m| ≤ L₁ * |z - m|)
    (hV_hjb : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      z ≠ b m → bsGenerator r σ (fun u ↦ Vhat u m) z - r * Vhat z m ≤ 0)
    (hV_payoff : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Icc (m - c) m,
      max (K - Real.exp z) 0 ≤ Vhat z m) :
    valueFunction ℱ B P r σ K c x xbar ≤ Vhat x xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ∈ Icc xbar (Real.log K + c) ∧ p.1 ∈ Icc (p.2 - c) (Real.log K + c + 1)}
  have hS_closed : IsClosed S :=
    (isClosed_Icc.preimage continuous_snd).inter
      (IsClosed.and (isClosed_le (continuous_snd.sub continuous_const) continuous_fst)
        (isClosed_le continuous_fst continuous_const))
  have hS_sub : S ⊆ Icc (xbar - c) (Real.log K + c + 1) ×ˢ Icc xbar (Real.log K + c) :=
    fun p hp ↦ ⟨⟨by linarith [hp.1.1, hp.2.1], hp.2.2⟩, hp.1⟩
  have hS_compact : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  obtain ⟨C₀, hC₀⟩ := hS_compact.exists_bound_of_continuousOn hV_cont
  let M₀ : ℝ := max C₀ 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right C₀ 0
  have hcont_m : ∀ m ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ Vhat z m) (Icc (m - c) (Real.log K + c + 1)) := fun m hm ↦
    hV_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun z hz ↦ ⟨hm, hz⟩)
  have hbdd_m : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Icc (m - c) (Real.log K + c + 1),
      |Vhat z m| ≤ M₀ := fun m hm z hz ↦
    le_trans (by simpa [Real.norm_eq_abs] using hC₀ (z, m) ⟨hm, hz⟩) (le_max_left _ _)
  obtain ⟨L₁, hL₁_nn, hV_lipm'⟩ := hV_lipm
  let W : ℝ := Real.log K + 2 * c - xbar
  have hW_nn : 0 ≤ W := by dsimp only [W]; linarith [hxc, hxx, hxk]
  refine valueFunction_le_of_forall ℱ B P hr hK σ c x xbar (Vhat x xbar) ?_
  intro τ hτ
  let τD : Ω → WithTop ℝ≥0 := drawdownTime x xbar r σ c B
  let τU : Ω → WithTop ℝ≥0 := upperHitTime (driftWiener r σ B) x (Real.log K + c)
  let ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (min (τ ω) (τD ω)) (τU ω)
  have hτD : IsStoppingTime ℱ τD := isStoppingTime_drawdownTime x xbar r σ c hB.adapted hcont
  have hτU : IsStoppingTime ℱ τU :=
    isStoppingTime_upperHitTime (adapted_driftWiener r σ hB.adapted)
      (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x (Real.log K + c)
  have hρ : IsStoppingTime ℱ ρ := (hτ.min hτD).min hτU
  have hρ_le : ∀ ω, ρ ω ≤ min (τD ω) (τU ω) := fun ω ↦ min_le_min_right _ (min_le_right _ _)
  let X : ℝ≥0 → Ω → ℝ := logPrice x r σ B
  let M : ℝ≥0 → Ω → ℝ := runningMaxLogPrice x xbar r σ B
  have hX_cont : ∀ ω, Continuous (X · ω) := fun ω ↦ continuous_logPrice x r σ (hcont ω)
  have hM_cont : ∀ ω, Continuous (M · ω) := fun ω ↦
    continuous_runningMaxLogPrice x xbar r σ (hcont ω)
  have hX_ad : Adapted ℱ X := adapted_logPrice x r σ hB.adapted
  have hM_ad : Adapted ℱ M := adapted_runningMaxLogPrice x xbar r σ hB.adapted hcont
  have hρ_fin : ∀ᵐ ω ∂P, ρ ω < ⊤ :=
    (ae_min_drawdownTime_upperHitTime_lt_top (c := c) (r := r) hB hcont hσ hxx hxk).mono
      fun ω hω ↦ (hρ_le ω).trans_lt hω
  have hbox_le : ∀ {ω : Ω}, B 0 ω = 0 → ∀ {t : ℝ≥0}, (t : WithTop ℝ≥0) ≤ ρ ω →
      M t ω ∈ Icc xbar (Real.log K + c) ∧ X t ω ∈ Icc (M t ω - c) (Real.log K + c) ∧
      X t ω ≤ M t ω := by
    intro ω hB0 t ht
    have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
    have ht_dd : (t : WithTop ℝ≥0) ≤ τD ω := (ht.trans (hρ_le ω)).trans (min_le_left _ _)
    have ht_U : (t : WithTop ℝ≥0) ≤ τU ω := (ht.trans (hρ_le ω)).trans (min_le_right _ _)
    have hM_ge : xbar ≤ M t ω := by
      dsimp only [M]; rw [runningMaxLogPrice_apply]; exact le_max_left _ _
    have hX_ge : M t ω - c ≤ X t ω :=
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
    have hX_le_M : X t ω ≤ M t ω := by
      dsimp only [M]; rw [runningMaxLogPrice_apply]
      exact le_max_of_le_right (le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨zero_le, le_rfl⟩)
    exact ⟨⟨hM_ge, hM_le_b⟩, ⟨hX_ge, hX_le_b⟩, hX_le_M⟩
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
  have hXstop_ab : ∀ {ω : Ω}, B 0 ω = 0 → ∀ t : ℝ≥0,
      Xstop t ω ∈ Icc (xbar - c) (Real.log K + c) := by
    intro ω hB0 t; dsimp only [Xstop]
    by_cases hle : (t : WithTop ℝ≥0) ≤ ρ ω
    · rw [stoppedProcess_eq_of_le hle]
      obtain ⟨hM, hX, _⟩ := hbox_le hB0 hle
      exact ⟨by linarith [hM.1, hX.1], hX.2⟩
    · cases hρw : ρ ω with
      | top => exact absurd (hρw ▸ le_top) hle
      | coe u =>
        rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le, show (ρ ω).untopA = u by rw [hρw]; rfl]
        obtain ⟨hM, hX, _⟩ := hbox_le hB0 (show (u : WithTop ℝ≥0) ≤ ρ ω from hρw ▸ le_rfl)
        exact ⟨by linarith [hM.1, hX.1], hX.2⟩
  have hmod_le_W : ∀ {ω : Ω}, B 0 ω = 0 → ∀ (T : ℝ≥0) {δ : ℝ}, 0 ≤ δ →
      pathModulus (Xstop · ω) T δ ≤ W := by
    intro ω hB0 T δ hδ
    rw [pathModulus_def]
    refine csSup_le ⟨0, ⟨0, 0, zero_le, zero_le, by simp [hδ], by simp⟩⟩ ?_
    rintro d ⟨s, t, _, _, _, rfl⟩
    have hs := hXstop_ab hB0 s; have ht := hXstop_ab hB0 t
    dsimp only [W]; rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hT_eps_bound : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let Fε : ℝ≥0 → Ω → ℝ := fun t ω ↦
        Real.exp (-r * (t : ℝ)) * vhatMoll Vhat xbar K c ε (X t ω) (M t ω)
      ∫ ω, stoppedValueReal Fε (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P ≤
        vhatMoll Vhat xbar K c ε x xbar + L₁ * W * ε := by
    intro T ε hε_pos hε_le Fε
    have hderiv := fun m ↦ vhatMoll_derivs_and_contDiff hc hxk hε_pos hM₀_nn hcont_m hbdd_m m
    obtain ⟨hc0, hc1, hc2⟩ := vhatMoll_joint_continuous hc hxk hε_pos hV_cont hbdd_m
    obtain ⟨M0ε, M1ε, M2'ε, M2ε, L2ε, hM0ε, hM1ε, hM2'ε, hM2ε, hL2ε,
      hb0, hb1, hb2, hbgen, hblip⟩ :=
      vhatMoll_uniform_bounds (r := r) (σ := σ) hc hxk hε_pos hM₀_nn hcont_m hbdd_m
    have hFε_cont : ∀ ω, Continuous (Fε · ω) := fun ω ↦
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        (hc0.comp ((hX_cont ω).prodMk (hM_cont ω)))
    have hFε_meas : ∀ t : ℝ≥0, Measurable (Fε t) := fun t ↦
      measurable_const.mul (hc0.measurable.comp
        (((hX_ad t).mono (ℱ.le t) le_rfl).prodMk ((hM_ad t).mono (ℱ.le t) le_rfl)))
    have hFε_prog : IsStronglyProgressive ℱc Fε :=
      StronglyAdapted.isStronglyProgressive_of_continuous
        (fun t ↦ (hFε_meas t).stronglyMeasurable) hFε_cont
    have hstop_int : ∀ τ' : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ' →
        (∀ ω, τ' ω ≤ min (ρ ω) (T : WithTop ℝ≥0)) →
        Integrable (stoppedValueReal Fε τ') P := by
      intro τ' hτ' hle'
      have hτ'_st : IsStoppingTime ℱc τ' := fun t ↦ ℱ.le t _ (hτ' t)
      have hm1 : Measurable (stoppedValue Fε τ') :=
        (measurable_stoppedValue hFε_prog hτ'_st).mono hτ'_st.measurableSpace_le le_rfl
      have hfin_all : ∀ ω, τ' ω < ⊤ := fun ω ↦
        (hle' ω).trans_lt ((min_le_right _ _).trans_lt (WithTop.coe_lt_top T))
      have heq : stoppedValueReal Fε τ' = stoppedValue Fε τ' := by
        ext ω; exact stoppedValueReal_eq_stoppedValue_of_ne_top Fε τ' (hfin_all ω).ne
      rw [heq]
      refine (integrable_const M0ε).mono' hm1.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [stoppedValue, Fε]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-r * ((τ' ω).untopA : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
          (τ' ω).untopA.coe_nonneg)
      exact (mul_le_mul hexp (hb0 _ _) (abs_nonneg _) zero_le_one).trans (one_mul M0ε).le
    have hstep_n : ∀ (n k : ℕ) (hk : k < n + 1),
        let N := n + 1
        let tk := gridTime T N k
        let tk1 := gridTime T N (k + 1)
        let ρk : Ω → WithTop ℝ≥0 := fun ω ↦ min (ρ ω) (tk : WithTop ℝ≥0)
        let ρk1 : Ω → WithTop ℝ≥0 := fun ω ↦ min (ρ ω) (tk1 : WithTop ℝ≥0)
        ∫ ω, stoppedValueReal Fε ρk1 ω ∂P - ∫ ω, stoppedValueReal Fε ρk ω ∂P ≤
          L₁ * ∫ ω, (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε) *
            (M (ρk1 ω).untopA ω - M (ρk ω).untopA ω) ∂P := by
      intro n k hk N tk tk1 ρk ρk1
      have hN_pos : 0 < N := Nat.succ_pos n
      have htk_le_tk1 : tk ≤ tk1 := gridTime_mono T N (Nat.le_succ k)
      have htk1_le_T : tk1 ≤ T :=
        (gridTime_mono T N (Nat.succ_le_of_lt hk)).trans_eq (gridTime_self T hN_pos)
      have htk_le_T : tk ≤ T := htk_le_tk1.trans htk1_le_T
      have hρk_st : IsStoppingTime ℱ ρk := hρ.min (isStoppingTime_const ℱ tk)
      have hρk1_st : IsStoppingTime ℱ ρk1 := hρ.min (isStoppingTime_const ℱ tk1)
      have hρk_le_minT : ∀ ω, ρk ω ≤ min (ρ ω) (T : WithTop ℝ≥0) := fun ω ↦
        min_le_min_left _ (WithTop.coe_le_coe.mpr htk_le_T)
      have hρk1_le_minT : ∀ ω, ρk1 ω ≤ min (ρ ω) (T : WithTop ℝ≥0) := fun ω ↦
        min_le_min_left _ (WithTop.coe_le_coe.mpr htk1_le_T)
      have hρk_fin : ∀ ω, ρk ω < ⊤ := fun ω ↦
        (min_le_right _ _).trans_lt (WithTop.coe_lt_top tk)
      have hρk1_fin : ∀ ω, ρk1 ω < ⊤ := fun ω ↦
        (min_le_right _ _).trans_lt (WithTop.coe_lt_top tk1)
      have hM_ρk_meas : Measurable[ℱ tk] (fun ω ↦ M (ρk ω).untopA ω) := by
        have hM_prog_F : IsStronglyProgressive ℱ M :=
          StronglyAdapted.isStronglyProgressive_of_continuous
            (fun t ↦ (hM_ad t).stronglyMeasurable) hM_cont
        have hm_sub : Measurable[hρk_st.measurableSpace] (stoppedValue M ρk) :=
          measurable_stoppedValue hM_prog_F hρk_st
        intro A hA
        have h1 := (hm_sub hA).2 tk
        have hset : (stoppedValue M ρk ⁻¹' A) ∩ {ω | ρk ω ≤ (tk : WithTop ℝ≥0)} =
            stoppedValue M ρk ⁻¹' A :=
          Set.inter_eq_left.mpr fun ω _ ↦ min_le_right (ρ ω) (tk : WithTop ℝ≥0)
        rwa [hset] at h1
      let mk : Ω → ℝ := fun ω ↦ M (ρk ω).untopA ω
      have hmk_m : StronglyMeasurable[ℱ tk] mk := hM_ρk_meas.stronglyMeasurable
      let G : Ω → ℝ := fun ω ↦
        Real.exp (-r * ((ρk1 ω).untopA : ℝ)) *
          vhatMoll Vhat xbar K c ε (X (ρk1 ω).untopA ω) (mk ω)
      have hG_int : Integrable G P := by
        have hρk1_stc : IsStoppingTime ℱc ρk1 := fun t ↦ ℱ.le t _ (hρk1_st t)
        have hρk_stc : IsStoppingTime ℱc ρk := fun t ↦ ℱ.le t _ (hρk_st t)
        have hX_st_m : Measurable (stoppedValue X ρk1) :=
          (measurable_stoppedValue hX_prog hρk1_stc).mono hρk1_stc.measurableSpace_le le_rfl
        have hM_st_m : Measurable (stoppedValue M ρk) :=
          (measurable_stoppedValue hM_prog hρk_stc).mono hρk_stc.measurableSpace_le le_rfl
        have hρk1_m : Measurable (fun ω ↦ ((ρk1 ω).untopA : ℝ)) :=
          (continuous_subtype_val : Continuous (fun s : ℝ≥0 ↦ (s : ℝ))).measurable.comp
            hρk1_stc.measurable'.untopA
        have hm_G : Measurable G :=
          (Real.measurable_exp.comp (measurable_const.mul hρk1_m)).mul
            (hc0.measurable.comp (hX_st_m.prodMk hM_st_m))
        refine (integrable_const M0ε).mono' hm_G.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]; dsimp only [G]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-r * ((ρk1 ω).untopA : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
            (ρk1 ω).untopA.coe_nonneg)
        exact (mul_le_mul hexp (hb0 _ _) (abs_nonneg _) zero_le_one).trans (one_mul M0ε).le
      have hFε_ρk_eq : ∀ ω, stoppedValueReal Fε ρk ω =
          Real.exp (-r * ((ρk ω).untopA : ℝ)) *
            vhatMoll Vhat xbar K c ε (X (ρk ω).untopA ω) (mk ω) := fun ω ↦ by
        cases hval : ρk ω with
        | top => exact absurd hval (hρk_fin ω).ne
        | coe u =>
          have huntop : (ρk ω).untopA = u := by rw [hval]; rfl
          have hu : (u : WithTop ℝ≥0).untopA = u := rfl
          rw [stoppedValueReal_coe Fε ρk hval, hu]; dsimp only [Fε, mk]; rw [huntop]
      have hbgen' : ∀ y m,
          |(r - σ ^ 2 / 2) * vhatMollDeriv Vhat xbar K c ε y m +
            (σ ^ 2 / 2) * vhatMollSecondDeriv Vhat xbar K c ε y m -
            r * vhatMoll Vhat xbar K c ε y m| ≤ M2ε := fun y m ↦ by
        have hb_s := hbgen y m
        have hd1 : deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) y =
            vhatMollDeriv Vhat xbar K c ε y m := ((hderiv m).1 y).deriv
        have hd2 : deriv (deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m)) y =
            vhatMollSecondDeriv Vhat xbar K c ε y m := by
          rw [show deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) =
              fun u ↦ vhatMollDeriv Vhat xbar K c ε u m from
            funext fun u ↦ ((hderiv m).1 u).deriv]
          exact ((hderiv m).2.1 y).deriv
        rwa [bsGenerator_def, hd1, hd2] at hb_s
      have hito := integral_stopped_exp_neg_mul_comp_sub_param hB hcont (x := x) (σ := σ) hr
        (fun y m ↦ (hderiv m).1 y) (fun y m ↦ (hderiv m).2.1 y) hc0 hc1 hc2
        hM0ε hM1ε hM2ε hL2ε hb0 hb1 hb2 hbgen' hblip hρk1_st htk_le_tk1 hmk_m
      have hu1_eq : ∀ ω, (min (ρk1 ω) (tk1 : WithTop ℝ≥0)).untopA = (ρk1 ω).untopA := fun ω ↦ by
        dsimp only [ρk1]; rw [min_assoc, min_self]
      have hu0_eq : ∀ ω, (min (ρk1 ω) (tk : WithTop ℝ≥0)).untopA = (ρk ω).untopA := fun ω ↦ by
        dsimp only [ρk1, ρk]; rw [min_assoc, min_eq_right (WithTop.coe_le_coe.mpr htk_le_tk1)]
      have hito_lhs : (fun ω ↦ Real.exp (-r * (((min (ρk1 ω) (tk1 : WithTop ℝ≥0)).untopA) : ℝ)) *
            vhatMoll Vhat xbar K c ε (X (min (ρk1 ω) (tk1 : WithTop ℝ≥0)).untopA ω) (mk ω) -
          Real.exp (-r * (((min (ρk1 ω) (tk : WithTop ℝ≥0)).untopA) : ℝ)) *
            vhatMoll Vhat xbar K c ε (X (min (ρk1 ω) (tk : WithTop ℝ≥0)).untopA ω) (mk ω)) =
          fun ω ↦ G ω - stoppedValueReal Fε ρk ω := by
        ext ω; rw [hu1_eq ω, hu0_eq ω, hFε_ρk_eq ω]
      rw [hito_lhs, integral_sub hG_int (hstop_int ρk hρk_st hρk_le_minT)] at hito
      have hgen_le : ∫ ω, G ω ∂P - ∫ ω, stoppedValueReal Fε ρk ω ∂P ≤ 0 := by
        rw [hito]
        refine integral_nonpos_of_ae ?_
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        change _ ≤ (0 : ℝ)
        refine setIntegral_nonpos measurableSet_Ioc ?_
        intro s hs
        split_ifs with hsp
        · have hs_le_ρ : (s : WithTop ℝ≥0) ≤ ρ ω := hsp.trans (min_le_left _ _)
          have htk_lt_ρ : (tk : WithTop ℝ≥0) < ρ ω :=
            (WithTop.coe_lt_coe.mpr hs.1).trans_le hs_le_ρ
          have hu0_eq_tk : (ρk ω).untopA = tk := by
            have hmin : ρk ω = (tk : WithTop ℝ≥0) := min_eq_right htk_lt_ρ.le
            dsimp only [ρk] at hmin ⊢; rw [hmin]; rfl
          have hu0_le_ρ : ((ρk ω).untopA : WithTop ℝ≥0) ≤ ρ ω := by
            rw [hu0_eq_tk]; exact htk_lt_ρ.le
          obtain ⟨hM_u0, _, _⟩ := hbox_le hB0 hu0_le_ρ
          obtain ⟨hM_s, hX_s, _⟩ := hbox_le hB0 hs_le_ρ
          have hM_mono : mk ω ≤ M s ω := by
            dsimp only [mk]; rw [hu0_eq_tk]
            simp only [M, runningMaxLogPrice_apply, max_le_iff]
            refine ⟨le_max_left _ _, ?_⟩
            obtain ⟨w, hw, hw_eq⟩ := exists_mem_Icc_eq_processRunningMax (hX_cont ω) tk
            rw [← hw_eq]
            exact (le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨hw.1, hw.2.trans hs.1.le⟩).trans
              (le_max_right _ _)
          have hXs_mem : X s ω ∈ Icc (mk ω - c) (Real.log K + c) :=
            ⟨by linarith [hX_s.1, hM_mono], hX_s.2⟩
          have hsub_le := vhatMoll_bsGenerator_sub_nonpos hc hxk hε_pos hε_le hM₀_nn
            hcont_m hbdd_m hM_u0 hXs_mem (hV_d1 _ hM_u0) (hV_c1 _ hM_u0)
            (hV_d2 _ hM_u0) (hV_c2 _ hM_u0) (hV_b2 _ hM_u0) (hV_hjb _ hM_u0)
          have hd1_eq : deriv (fun u ↦ vhatMoll Vhat xbar K c ε u (mk ω)) (X s ω) =
              vhatMollDeriv Vhat xbar K c ε (X s ω) (mk ω) := ((hderiv (mk ω)).1 (X s ω)).deriv
          have hd2_eq : deriv (deriv (fun u ↦ vhatMoll Vhat xbar K c ε u (mk ω))) (X s ω) =
              vhatMollSecondDeriv Vhat xbar K c ε (X s ω) (mk ω) := by
            rw [show deriv (fun u ↦ vhatMoll Vhat xbar K c ε u (mk ω)) =
                fun u ↦ vhatMollDeriv Vhat xbar K c ε u (mk ω) from
              funext fun u ↦ ((hderiv (mk ω)).1 u).deriv]
            exact ((hderiv (mk ω)).2.1 (X s ω)).deriv
          rw [bsGenerator_def, hd1_eq, hd2_eq] at hsub_le
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsub_le
        · exact le_rfl
      -- Now bound `∫ stoppedValueReal Fε ρk1 - ∫ G` via `vhatMoll_xbar_step_bound`.
      let ΔM : Ω → ℝ := fun ω ↦ (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε) *
        (M (ρk1 ω).untopA ω - M (ρk ω).untopA ω)
      have hΔM_int : Integrable ΔM P := by
        have hm_mod : Measurable (fun ω ↦ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ))) :=
          measurable_pathModulus_of_measurable hXstop_meas hXstop_cont T (by positivity)
        have hst1 : IsStoppingTime ℱc ρk1 := fun t ↦ ℱ.le t _ (hρk1_st t)
        have hst0 : IsStoppingTime ℱc ρk := fun t ↦ ℱ.le t _ (hρk_st t)
        have hm1 : Measurable (stoppedValue M ρk1) :=
          (measurable_stoppedValue hM_prog hst1).mono hst1.measurableSpace_le le_rfl
        have hm0 : Measurable (stoppedValue M ρk) :=
          (measurable_stoppedValue hM_prog hst0).mono hst0.measurableSpace_le le_rfl
        refine (integrable_const ((2 * W + 1) * W)).mono'
          (((measurable_const.mul hm_mod).add measurable_const).mul
            (hm1.sub hm0)).aestronglyMeasurable ?_
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        have hu1_le_ρ : ((ρk1 ω).untopA : WithTop ℝ≥0) ≤ ρ ω := by
          cases hval : ρk1 ω with
          | top => exact absurd hval (hρk1_fin ω).ne
          | coe u =>
            have h1 : (u : WithTop ℝ≥0) = ρk1 ω := hval.symm
            change (u : WithTop ℝ≥0) ≤ ρ ω; rw [h1]; exact min_le_left _ _
        have hu0_le_ρ : ((ρk ω).untopA : WithTop ℝ≥0) ≤ ρ ω := by
          cases hval : ρk ω with
          | top => exact absurd hval (hρk_fin ω).ne
          | coe u =>
            have h1 : (u : WithTop ℝ≥0) = ρk ω := hval.symm
            change (u : WithTop ℝ≥0) ≤ ρ ω; rw [h1]; exact min_le_left _ _
        obtain ⟨hMu1, _, _⟩ := hbox_le hB0 hu1_le_ρ
        obtain ⟨hMu0, _, _⟩ := hbox_le hB0 hu0_le_ρ
        have hmod_nn : 0 ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) :=
          pathModulus_nonneg _ (hXstop_cont ω) T (by positivity)
        have hmod_le := hmod_le_W hB0 T (by positivity : 0 ≤ (T : ℝ) / (N : ℝ))
        have hM_diff_le : |M (ρk1 ω).untopA ω - M (ρk ω).untopA ω| ≤ W := by
          dsimp only [W]; rw [abs_le]; constructor <;> linarith [hMu1.1, hMu1.2, hMu0.1, hMu0.2]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (by linarith) hM_diff_le (abs_nonneg _) (by positivity)
      have hM_step_ae : ∀ᵐ ω ∂P, stoppedValueReal Fε ρk1 ω - G ω ≤ L₁ * ΔM ω := by
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        have hρk1_coe : ρk1 ω = ((ρk1 ω).untopA : WithTop ℝ≥0) := by
          cases hval : ρk1 ω with
          | top => exact absurd hval (hρk1_fin ω).ne
          | coe u => rfl
        have hρk_coe : ρk ω = ((ρk ω).untopA : WithTop ℝ≥0) := by
          cases hval : ρk ω with
          | top => exact absurd hval (hρk_fin ω).ne
          | coe u => rfl
        let u1 : ℝ≥0 := (ρk1 ω).untopA
        let u0 : ℝ≥0 := (ρk ω).untopA
        have hu1_le_ρ : (u1 : WithTop ℝ≥0) ≤ ρ ω := hρk1_coe ▸ min_le_left _ _
        have hu0_le_ρ : (u0 : WithTop ℝ≥0) ≤ ρ ω := hρk_coe ▸ min_le_left _ _
        have hu1_le_tk1 : u1 ≤ tk1 :=
          WithTop.coe_le_coe.mp (hρk1_coe ▸ min_le_right (ρ ω) (tk1 : WithTop ℝ≥0))
        have hu0_le_u1 : u0 ≤ u1 := WithTop.coe_le_coe.mp (by
          rw [← hρk_coe, ← hρk1_coe]
          exact min_le_min_left _ (WithTop.coe_le_coe.mpr htk_le_tk1))
        obtain ⟨hMu1, hXu1, _⟩ := hbox_le hB0 hu1_le_ρ
        obtain ⟨hMu0, _, _⟩ := hbox_le hB0 hu0_le_ρ
        have hMu0_le_Mu1 : M u0 ω ≤ M u1 ω := by
          simp only [M, runningMaxLogPrice_apply, max_le_iff]
          refine ⟨le_max_left _ _, ?_⟩
          obtain ⟨w, hw, hw_eq⟩ := exists_mem_Icc_eq_processRunningMax (hX_cont ω) u0
          rw [← hw_eq]
          exact (le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨hw.1, hw.2.trans hu0_le_u1⟩).trans
            (le_max_right _ _)
        have hdiff_eq : stoppedValueReal Fε ρk1 ω - G ω =
            Real.exp (-r * (u1 : ℝ)) *
              (vhatMoll Vhat xbar K c ε (X u1 ω) (M u1 ω) -
               vhatMoll Vhat xbar K c ε (X u1 ω) (M u0 ω)) := by
          rw [stoppedValueReal_coe Fε ρk1 hρk1_coe]
          dsimp only [Fε, G, u1, u0, mk]; rw [← mul_sub]
        rw [hdiff_eq]
        by_cases hMeq : M u1 ω = M u0 ω
        · simp [hMeq, ΔM, u1, u0]
        · have hMlt : M u0 ω < M u1 ω := lt_of_le_of_ne hMu0_le_Mu1 (Ne.symm hMeq)
          have htk_lt_ρ : (tk : WithTop ℝ≥0) < ρ ω := by
            by_contra hle; push Not at hle
            have h1 : ρk1 ω = ρ ω := min_eq_left (hle.trans (WithTop.coe_le_coe.mpr htk_le_tk1))
            have h0 : ρk ω = ρ ω := min_eq_left hle
            have hu_eq : u1 = u0 := WithTop.coe_inj.mp (by rw [← hρk1_coe, ← hρk_coe, h1, h0])
            exact hMeq (by rw [hu_eq])
          have hu0_eq_tk : u0 = tk :=
            WithTop.coe_inj.mp (by rw [← hρk_coe]; exact min_eq_right htk_lt_ρ.le)
          have hxbar_lt : xbar < M u1 ω := by
            dsimp only [M]; rw [runningMaxLogPrice_apply]
            exact lt_of_le_of_lt (le_max_left xbar _) (by
              simpa only [M, runningMaxLogPrice_apply] using hMlt)
          have hM_eq_rmax : M u1 ω = processRunningMax X u1 ω := by
            simp only [M, runningMaxLogPrice_apply] at hxbar_lt ⊢
            exact max_eq_right_of_lt ((lt_max_iff.mp hxbar_lt).resolve_left (lt_irrefl xbar))
          obtain ⟨v, hv, hv_eq⟩ := exists_mem_Icc_eq_processRunningMax (hX_cont ω) u1
          have hXv_eq : X v ω = M u1 ω := hv_eq.trans hM_eq_rmax.symm
          have hu0_lt_v : u0 < v := by
            by_contra hle
            have hle' := not_lt.mp hle
            have hv_le_M0 : X v ω ≤ M u0 ω := by
              dsimp only [M]; rw [runningMaxLogPrice_apply]
              exact (le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨hv.1, hle'⟩).trans
                (le_max_right _ _)
            linarith
          have hv_le_ρ : (v : WithTop ℝ≥0) ≤ ρ ω := (WithTop.coe_le_coe.mpr hv.2).trans hu1_le_ρ
          have hXstop_u1 : Xstop u1 ω = X u1 ω := stoppedProcess_eq_of_le hu1_le_ρ
          have hXstop_v : Xstop v ω = X v ω := stoppedProcess_eq_of_le hv_le_ρ
          have hXstop_u0 : Xstop u0 ω = X u0 ω := stoppedProcess_eq_of_le hu0_le_ρ
          have hu_span : (u1 : ℝ) - (u0 : ℝ) ≤ (T : ℝ) / (N : ℝ) := by
            rw [hu0_eq_tk, ← gridTime_sub_coe T hN_pos k]
            have : (u1 : ℝ) ≤ (tk1 : ℝ) := NNReal.coe_le_coe.mpr hu1_le_tk1
            linarith
          have hmod1 : |X u1 ω - M u1 ω| ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) := by
            rw [← hXstop_u1, ← hXv_eq, ← hXstop_v]
            refine abs_sub_le_pathModulus (hXstop_cont ω)
              (hu1_le_tk1.trans htk1_le_T) (hv.2.trans (hu1_le_tk1.trans htk1_le_T)) ?_
            rw [abs_le]
            constructor <;> linarith [NNReal.coe_le_coe.mpr hv.2, NNReal.coe_le_coe.mpr hu0_lt_v.le]
          have hXu0_le_Mu0 : X u0 ω ≤ M u0 ω := by
            dsimp only [M]; rw [runningMaxLogPrice_apply]
            exact (le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨bot_le, le_rfl⟩).trans
              (le_max_right _ _)
          have hmod2 : M u1 ω - M u0 ω ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) := by
            have hle_diff : M u1 ω - M u0 ω ≤ |Xstop v ω - Xstop u0 ω| := by
              rw [hXstop_v, hXstop_u0, hXv_eq, abs_of_nonneg (by linarith)]
              linarith
            refine hle_diff.trans (abs_sub_le_pathModulus (hXstop_cont ω)
              (hv.2.trans (hu1_le_tk1.trans htk1_le_T))
              (hu0_le_u1.trans (hu1_le_tk1.trans htk1_le_T)) ?_)
            rw [abs_le]
            constructor <;> linarith [NNReal.coe_le_coe.mpr hv.2, NNReal.coe_le_coe.mpr hu0_lt_v.le]
          have hstep_bd := vhatMoll_xbar_step_bound hε_pos hε_le hL₁_nn hcont_m hV_dm hV_lipm'
            hMu0 hMu1 hMu0_le_Mu1 hXu1
          have hstep_le : |vhatMoll Vhat xbar K c ε (X u1 ω) (M u1 ω) -
                vhatMoll Vhat xbar K c ε (X u1 ω) (M u0 ω)| ≤ L₁ * ΔM ω := by
            refine hstep_bd.trans ?_
            dsimp only [ΔM, u1, u0]
            have h1 : |X u1 ω - M u1 ω| + (M u1 ω - M u0 ω) + ε ≤
                2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε := by linarith
            have h2 : 0 ≤ L₁ * (M u1 ω - M u0 ω) := mul_nonneg hL₁_nn (sub_nonneg.mpr hMu0_le_Mu1)
            calc L₁ * (|X u1 ω - M u1 ω| + (M u1 ω - M u0 ω) + ε) * (M u1 ω - M u0 ω)
                = (L₁ * (M u1 ω - M u0 ω)) * (|X u1 ω - M u1 ω| + (M u1 ω - M u0 ω) + ε) := by
                  ring
              _ ≤ (L₁ * (M u1 ω - M u0 ω)) *
                    (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε) :=
                  mul_le_mul_of_nonneg_left h1 h2
              _ = L₁ * ((2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε) *
                    (M u1 ω - M u0 ω)) := by ring
          have hexp_le : Real.exp (-r * (u1 : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) u1.coe_nonneg)
          calc Real.exp (-r * (u1 : ℝ)) * (vhatMoll Vhat xbar K c ε (X u1 ω) (M u1 ω) -
                vhatMoll Vhat xbar K c ε (X u1 ω) (M u0 ω))
              ≤ Real.exp (-r * (u1 : ℝ)) * |vhatMoll Vhat xbar K c ε (X u1 ω) (M u1 ω) -
                  vhatMoll Vhat xbar K c ε (X u1 ω) (M u0 ω)| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
            _ ≤ 1 * (L₁ * ΔM ω) := mul_le_mul hexp_le hstep_le (abs_nonneg _) zero_le_one
            _ = L₁ * ΔM ω := one_mul _
      have hM_step_int : ∫ ω, stoppedValueReal Fε ρk1 ω ∂P - ∫ ω, G ω ∂P ≤
          L₁ * ∫ ω, ΔM ω ∂P := by
        rw [← integral_sub (hstop_int ρk1 hρk1_st hρk1_le_minT) hG_int, ← integral_const_mul]
        exact integral_mono_ae ((hstop_int ρk1 hρk1_st hρk1_le_minT).sub hG_int)
          (hΔM_int.const_mul _) hM_step_ae
      linarith
    have htele_n : ∀ n : ℕ,
        let N := n + 1
        ∫ ω, stoppedValueReal Fε (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P ≤
          vhatMoll Vhat xbar K c ε x xbar +
          L₁ * W * (2 * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P + ε) := by
      intro n N
      have hN_pos : 0 < N := Nat.succ_pos n
      let g_mod : ℕ → Ω → ℝ := fun k ω ↦
        (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε) *
          (M (min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0)).untopA ω -
           M (min (ρ ω) (gridTime T N k : WithTop ℝ≥0)).untopA ω)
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
        refine (integrable_const ((2 * W + 1) * W)).mono'
          (((measurable_const.mul hm_mod).add measurable_const).mul
            (hm1.sub hm0)).aestronglyMeasurable ?_
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        obtain ⟨hMu1, _, _⟩ := hbox_le hB0
          (t := (min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0)).untopA) (by
            cases hval : min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0) with
            | top => exact absurd hval ((min_le_right _ _).trans_lt (WithTop.coe_lt_top _)).ne
            | coe u =>
              have h1 : (u : WithTop ℝ≥0) = min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0) :=
                hval.symm
              change (u : WithTop ℝ≥0) ≤ ρ ω; rw [h1]; exact min_le_left _ _)
        obtain ⟨hMu0, _, _⟩ := hbox_le hB0
          (t := (min (ρ ω) (gridTime T N k : WithTop ℝ≥0)).untopA) (by
            cases hval : min (ρ ω) (gridTime T N k : WithTop ℝ≥0) with
            | top => exact absurd hval ((min_le_right _ _).trans_lt (WithTop.coe_lt_top _)).ne
            | coe u =>
              have h1 : (u : WithTop ℝ≥0) = min (ρ ω) (gridTime T N k : WithTop ℝ≥0) := hval.symm
              change (u : WithTop ℝ≥0) ≤ ρ ω; rw [h1]; exact min_le_left _ _)
        have hmod_nn : 0 ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) :=
          pathModulus_nonneg _ (hXstop_cont ω) T (by positivity)
        have hmod_le := hmod_le_W hB0 T (by positivity : 0 ≤ (T : ℝ) / (N : ℝ))
        have hM_diff_le : |M (min (ρ ω) (gridTime T N (k + 1) : WithTop ℝ≥0)).untopA ω -
            M (min (ρ ω) (gridTime T N k : WithTop ℝ≥0)).untopA ω| ≤ W := by
          dsimp only [W]; rw [abs_le]; constructor <;> linarith [hMu1.1, hMu1.2, hMu0.1, hMu0.2]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (by linarith) hM_diff_le (abs_nonneg _) (by positivity)
      have hsum_lhs : (∑ k ∈ Finset.range N,
          (∫ ω, stoppedValueReal Fε
              (fun ω' ↦ min (ρ ω') (gridTime T N (k + 1) : WithTop ℝ≥0)) ω ∂P -
            ∫ ω, stoppedValueReal Fε
              (fun ω' ↦ min (ρ ω') (gridTime T N k : WithTop ℝ≥0)) ω ∂P)) =
          ∫ ω, stoppedValueReal Fε (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P -
          vhatMoll Vhat xbar K c ε x xbar := by
        rw [Finset.sum_range_sub (fun k ↦
          ∫ ω, stoppedValueReal Fε (fun ω' ↦ min (ρ ω') (gridTime T N k : WithTop ℝ≥0)) ω ∂P) N]
        simp only [gridTime_self T hN_pos, gridTime_zero T N]
        have h0_ae : stoppedValueReal Fε (fun ω' ↦ min (ρ ω') ((0 : ℝ≥0) : WithTop ℝ≥0)) =ᵐ[P]
            fun _ ↦ vhatMoll Vhat xbar K c ε x xbar := by
          filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
          have hmin : min (ρ ω) ((0 : ℝ≥0) : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) :=
            min_eq_right bot_le
          rw [stoppedValueReal_coe Fε (fun ω' ↦ min (ρ ω') ((0 : ℝ≥0) : WithTop ℝ≥0)) hmin]
          simp [Fε, X, M, logPrice_apply, runningMaxLogPrice_apply, hB0, hxx]
        rw [integral_congr_ae h0_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hsum_mod : (∑ k ∈ Finset.range N, ∫ ω, g_mod k ω ∂P) ≤
          W * (2 * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P + ε) := by
        have hsum_pair : ∀ s : Finset ℕ, (∀ k ∈ s, Integrable (g_mod k) P) →
            Integrable (fun ω ↦ ∑ k ∈ s, g_mod k ω) P ∧
            (∑ k ∈ s, ∫ ω, g_mod k ω ∂P) = ∫ ω, (∑ k ∈ s, g_mod k ω) ∂P := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hs
            obtain ⟨hs_int, hs_eq⟩ := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
            have ha_int := hs a (Finset.mem_insert_self a s)
            refine ⟨?_, ?_⟩
            · have h1 : Integrable (fun ω ↦ g_mod a ω + ∑ k ∈ s, g_mod k ω) P :=
                show Integrable (g_mod a + fun ω ↦ ∑ k ∈ s, g_mod k ω) P from ha_int.add hs_int
              simpa only [Finset.sum_insert ha] using h1
            · simp_rw [Finset.sum_insert ha]
              rw [hs_eq, integral_add ha_int hs_int]
        obtain ⟨hsum_int_g, hsum_eq⟩ := hsum_pair (Finset.range N)
          fun k hk ↦ hg_mod_int k (Finset.mem_range.mp hk)
        rw [hsum_eq]
        have hm_mod : Measurable (fun ω ↦ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ))) :=
            measurable_pathModulus_of_measurable hXstop_meas hXstop_cont T (by positivity)
        have hmod_int : Integrable (fun ω ↦ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ))) P := by
          refine (integrable_const W).mono' hm_mod.aestronglyMeasurable ?_
          filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
          rw [Real.norm_eq_abs,
            abs_of_nonneg (pathModulus_nonneg _ (hXstop_cont ω) T (by positivity))]
          exact hmod_le_W hB0 T (by positivity : 0 ≤ (T : ℝ) / (N : ℝ))
        have hrhs_int : Integrable (fun ω ↦
            W * (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε)) P :=
          ((hmod_int.const_mul 2).add (integrable_const ε)).const_mul W
        have hle_int : ∫ ω, (∑ k ∈ Finset.range N, g_mod k ω) ∂P ≤
            ∫ ω, W * (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε) ∂P := by
          refine integral_mono_ae hsum_int_g hrhs_int ?_
          filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
          have htele_w : (∑ k ∈ Finset.range N, g_mod k ω) =
              (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε) *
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
          obtain ⟨hMT, _, _⟩ := hbox_le hB0 hMT_le_ρ
          have hmin0 : min (ρ ω) ((0 : ℝ≥0) : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) :=
            min_eq_right bot_le
          have hM0_eq : M (min (ρ ω) ((0 : ℝ≥0) : WithTop ℝ≥0)).untopA ω = xbar := by
            rw [hmin0]; simp [M, runningMaxLogPrice_apply, logPrice_apply, hB0, hxx]
          have hmod_nn : 0 ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) :=
            pathModulus_nonneg _ (hXstop_cont ω) T (by positivity)
          have hdiff_le : M (min (ρ ω) (T : WithTop ℝ≥0)).untopA ω -
              M (min (ρ ω) ((0 : ℝ≥0) : WithTop ℝ≥0)).untopA ω ≤ W := by
            rw [hM0_eq]; dsimp only [W]; linarith [hMT.2, hxc]
          calc (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε) *
                (M (min (ρ ω) (T : WithTop ℝ≥0)).untopA ω -
                 M (min (ρ ω) ((0 : ℝ≥0) : WithTop ℝ≥0)).untopA ω)
              ≤ (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε) * W :=
                mul_le_mul_of_nonneg_left hdiff_le (by positivity)
            _ = W * (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) + ε) := mul_comm _ _
        refine hle_int.trans_eq ?_
        rw [integral_const_mul, integral_add (hmod_int.const_mul 2) (integrable_const ε),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hsum_up := Finset.sum_le_sum (s := Finset.range N)
        fun k hk ↦ hstep_n n k (Finset.mem_range.mp hk)
      rw [← Finset.mul_sum, hsum_lhs] at hsum_up
      nlinarith [mul_le_mul_of_nonneg_left hsum_mod hL₁_nn]
    have hmod_tendsto : Tendsto (fun n : ℕ ↦
        L₁ * W * (2 * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / ((n + 1 : ℕ) : ℝ)) ∂P + ε))
        atTop (𝓝 (L₁ * W * ε)) := by
      have hdom : Tendsto (fun n : ℕ ↦
          ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / ((n + 1 : ℕ) : ℝ)) ∂P)
          atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ W)
          (fun n ↦ (measurable_pathModulus_of_measurable hXstop_meas hXstop_cont T
            (by positivity)).aestronglyMeasurable)
          (integrable_const _) (fun n ↦ ?_) ?_
        · filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
          rw [Real.norm_eq_abs,
            abs_of_nonneg (pathModulus_nonneg _ (hXstop_cont ω) T (by positivity))]
          exact hmod_le_W hB0 T (by positivity)
        · filter_upwards [] with ω
          simpa only [Nat.cast_add, Nat.cast_one] using tendsto_pathModulus_zero (hXstop_cont ω) T
      rw [integral_zero] at hdom
      simpa using ((hdom.const_mul 2).add tendsto_const_nhds).const_mul (L₁ * W)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa [add_assoc] using (tendsto_const_nhds.add hmod_tendsto))
      fun n ↦ htele_n n
  -- Pass ε → 0⁺ to obtain the bound for `F0 (t, ω) = exp(-r t) * Vhat (X t ω) (M t ω)`.
  let F0 : ℝ≥0 → Ω → ℝ := fun t ω ↦
    Real.exp (-r * (t : ℝ)) * Vhat (X t ω) (M t ω)
  let Fε_fn : ℝ → ℝ≥0 → Ω → ℝ := fun ε t ω ↦
    Real.exp (-r * (t : ℝ)) * vhatMoll Vhat xbar K c ε (X t ω) (M t ω)
  have hFε_aesm : ∀ (ε : ℝ) (hε : 0 < ε) (S : Ω → WithTop ℝ≥0),
      IsStoppingTime ℱc S → (∀ ω, S ω < ⊤) →
      AEStronglyMeasurable (stoppedValueReal (Fε_fn ε) S) P := by
    intro ε hε S hS hS_fin
    obtain ⟨hc0, _, _⟩ := vhatMoll_joint_continuous hc hxk hε hV_cont hbdd_m
    have hprog : IsStronglyProgressive ℱc (Fε_fn ε) :=
      StronglyAdapted.isStronglyProgressive_of_continuous
        (fun t ↦ (measurable_const.mul (hc0.measurable.comp
          (((hX_ad t).mono (ℱ.le t) le_rfl).prodMk
            ((hM_ad t).mono (ℱ.le t) le_rfl)))).stronglyMeasurable)
        (fun ω ↦ (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          (hc0.comp ((hX_cont ω).prodMk (hM_cont ω))))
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
  have hF0_T_bdd : ∀ (T : ℝ≥0) {ω : Ω}, B 0 ω = 0 →
      |stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω| ≤ M₀ := by
    intro T ω hB0
    let u : ℝ≥0 := (min (ρ ω) (T : WithTop ℝ≥0)).untopA; have hu_eq := hu_eq_fn T ω
    have hu_le : (u : WithTop ℝ≥0) ≤ ρ ω := hu_eq ▸ min_le_left _ _
    obtain ⟨hMu, hXu, _⟩ := hbox_le hB0 hu_le
    rw [stoppedValueReal_coe F0 _ hu_eq]
    dsimp only [F0]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-r * (u : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) u.coe_nonneg)
    exact (mul_le_mul hexp (hbdd_m _ hMu _ ⟨hXu.1, by linarith [hXu.2]⟩)
      (abs_nonneg _) zero_le_one).trans (one_mul M₀).le
  have hF0_step : ∀ T : ℝ≥0,
      AEStronglyMeasurable (stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0))) P ∧
      ∫ ω, stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P ≤ Vhat x xbar := by
    intro T
    have hST_st : IsStoppingTime ℱc (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) :=
      hρ_stc.min (isStoppingTime_const ℱc T)
    have hST_fin : ∀ ω, min (ρ ω) (T : WithTop ℝ≥0) < ⊤ := fun ω ↦
      (min_le_right _ _).trans_lt (WithTop.coe_lt_top T)
    let εm : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
    have hεm_pos : ∀ m : ℕ, 0 < εm m := fun m ↦ by dsimp only [εm]; positivity
    have hεm_le : ∀ m : ℕ, εm m ≤ 1 := fun m ↦ by
      dsimp only [εm]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_add_left 1 m
    have hεm_lim : Tendsto εm atTop (𝓝 0) := by
      simpa only [εm, Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
    have hae_conv : ∀ᵐ ω ∂P, Tendsto
        (fun m : ℕ ↦ stoppedValueReal (Fε_fn (εm m)) (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω)
        atTop (𝓝 (stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω)) := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
      let u : ℝ≥0 := (min (ρ ω) (T : WithTop ℝ≥0)).untopA; have hu_eq := hu_eq_fn T ω
      have hu_le : (u : WithTop ℝ≥0) ≤ ρ ω := hu_eq ▸ min_le_left _ _
      obtain ⟨hMu, hXu, _⟩ := hbox_le hB0 hu_le
      rw [Metric.tendsto_nhds]; intro η hη
      obtain ⟨δ, hδ_pos, hδ⟩ := vhatMoll_close_to_Vhat hV_cont (η / 2) (half_pos hη)
      filter_upwards [hεm_lim.eventually (Iio_mem_nhds hδ_pos)] with m hm
      rw [Real.dist_eq, stoppedValueReal_coe (Fε_fn (εm m)) _ hu_eq,
        stoppedValueReal_coe F0 _ hu_eq]
      dsimp only [Fε_fn, F0]
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-r * (u : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) u.coe_nonneg)
      calc Real.exp (-r * (u : ℝ)) * |vhatMoll Vhat xbar K c (εm m) (X u ω) (M u ω) -
              Vhat (X u ω) (M u ω)|
          ≤ 1 * (η / 2) := mul_le_mul hexp (hδ (εm m) (hεm_pos m) (hεm_le m) hm _ hMu _ hXu)
              (abs_nonneg _) zero_le_one
        _ = η / 2 := one_mul _
        _ < η := half_lt_self hη
    have hF0_aesm : AEStronglyMeasurable
        (stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0))) P :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun m ↦ hFε_aesm (εm m) (hεm_pos m) _ hST_st hST_fin) hae_conv
    have hF0_int : Integrable (stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0))) P := by
      refine (integrable_const M₀).mono' hF0_aesm ?_
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
      rw [Real.norm_eq_abs]; exact hF0_T_bdd T hB0
    refine ⟨hF0_aesm, le_of_forall_pos_le_add fun η hη ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := vhatMoll_close_to_Vhat hV_cont (η / 3) (by positivity)
    let ε : ℝ := min (min (δ / 2) 1) (η / (3 * (L₁ * W + 1)))
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hε_lt_δ : ε < δ :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
    have hε_L : L₁ * W * ε ≤ η / 3 := by
      have h1 : ε ≤ η / (3 * (L₁ * W + 1)) := min_le_right _ _
      have h2 : L₁ * W * ε ≤ (L₁ * W) * (η / (3 * (L₁ * W + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (L₁ * W) * (η / (3 * (L₁ * W + 1))) ≤ η / 3 := by
        have hpos : 0 < 3 * (L₁ * W + 1) := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ hpos three_pos]
        nlinarith
      exact h2.trans h3
    obtain ⟨M0ε, _, _, _, _, _, _, _, _, _, hb0, _, _, _, _⟩ :=
      vhatMoll_uniform_bounds (r := r) (σ := σ) hc hxk hε_pos hM₀_nn hcont_m hbdd_m
    have hFε_int : Integrable
        (stoppedValueReal (Fε_fn ε) (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0))) P := by
      refine (integrable_const M0ε).mono' (hFε_aesm ε hε_pos _ hST_st hST_fin)
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, stoppedValueReal_coe (Fε_fn ε) _ (hu_eq_fn T ω)]
      dsimp only [Fε_fn]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-r * ((min (ρ ω) (T : WithTop ℝ≥0)).untopA : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
          (min (ρ ω) (T : WithTop ℝ≥0)).untopA.coe_nonneg)
      exact (mul_le_mul hexp (hb0 _ _) (abs_nonneg _) zero_le_one).trans (one_mul M0ε).le
    have hdiff_int : |∫ ω, stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P -
        ∫ ω, stoppedValueReal (Fε_fn ε) (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P| ≤
        η / 3 := by
      rw [← integral_sub hF0_int hFε_int]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ ω, |stoppedValueReal F0 (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω -
              stoppedValueReal (Fε_fn ε) (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω| ∂P
          ≤ ∫ _ : Ω, (η / 3) ∂P := by
            refine integral_mono_ae (hF0_int.sub hFε_int).abs (integrable_const _) ?_
            filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
            let u : ℝ≥0 := (min (ρ ω) (T : WithTop ℝ≥0)).untopA; have hu_eq := hu_eq_fn T ω
            have hu_le : (u : WithTop ℝ≥0) ≤ ρ ω := hu_eq ▸ min_le_left _ _
            obtain ⟨hMu, hXu, _⟩ := hbox_le hB0 hu_le
            rw [stoppedValueReal_coe F0 _ hu_eq, stoppedValueReal_coe (Fε_fn ε) _ hu_eq]
            dsimp only [F0, Fε_fn]
            rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
            have hexp : Real.exp (-r * (u : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) u.coe_nonneg)
            exact (mul_le_mul hexp (hδ ε hε_pos hε_le hε_lt_δ _ hMu _ hXu)
              (abs_nonneg _) zero_le_one).trans (one_mul _).le
        _ = η / 3 := by simp
    have hpt_x : |vhatMoll Vhat xbar K c ε x xbar - Vhat x xbar| ≤ η / 3 :=
      hδ ε hε_pos hε_le hε_lt_δ xbar ⟨le_rfl, hxk⟩ x ⟨hxc, hxx.trans hxk⟩
    have hT_bd := hT_eps_bound T ε hε_pos hε_le
    dsimp only at hT_bd
    linarith [(abs_le.mp hdiff_int).2, (abs_le.mp hpt_x).2]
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
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M₀)
      (fun N ↦ (hF0_step (N : ℝ≥0)).1) (integrable_const _) (fun N ↦ ?_) hae_N_conv
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
    rw [Real.norm_eq_abs]; exact hF0_T_bdd (N : ℝ≥0) hB0
  have hint_F0 : Integrable (stoppedValueReal F0 ρ) P := by
    refine (integrable_const M₀).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun N : ℕ ↦ (hF0_step (N : ℝ≥0)).1) hae_N_conv) ?_
    filter_upwards [hB.eval_zero_ae_eq_zero, hae_N_conv] with ω hB0 hconv
    rw [Real.norm_eq_abs]; exact le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hconv)
      fun N : ℕ ↦ hF0_T_bdd (N : ℝ≥0) hB0
  have hbound : ∫ ω, stoppedValueReal F0 ρ ω ∂P ≤ Vhat x xbar :=
    le_of_tendsto hint_N_lim (Eventually.of_forall fun N ↦ (hF0_step (N : ℝ≥0)).2)
  have hae_le : stoppedPutPayoff x xbar r σ K c B τ ≤ᵐ[P] stoppedValueReal F0 ρ := by
    filter_upwards [hB.eval_zero_ae_eq_zero, hρ_fin] with ω hB0 hfin
    have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
    let σ₁ : WithTop ℝ≥0 := min (τ ω) (τD ω)
    rcases le_or_gt σ₁ (τU ω) with hle | hgt
    · have hρ_eq : ρ ω = σ₁ := min_eq_left hle
      have hσ₁_fin : σ₁ < ⊤ := hρ_eq ▸ hfin
      cases hσ₁ : σ₁ with
      | top => exact absurd (hσ₁ ▸ hσ₁_fin) (lt_irrefl _)
      | coe u =>
        have hρ_u : ρ ω = (u : WithTop ℝ≥0) := hρ_eq.trans hσ₁
        rw [stoppedPutPayoff_def,
          stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (τD ω')) hσ₁,
          stoppedValueReal_coe F0 _ hρ_u]
        dsimp only [F0]
        rw [discountedPutPayoff_apply, assetPrice_apply]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hu_le_ρ : (u : WithTop ℝ≥0) ≤ ρ ω := hρ_u ▸ le_rfl
        obtain ⟨hMu, hXu, hXu_M⟩ := hbox_le hB0 hu_le_ρ
        exact hV_payoff _ hMu _ ⟨hXu.1, hXu_M⟩
    · have hρ_eq : ρ ω = τU ω := min_eq_right hgt.le
      have hU_fin : τU ω < ⊤ := hgt.trans_le le_top
      cases hU : τU ω with
      | top => exact absurd (hU ▸ hU_fin) (lt_irrefl _)
      | coe u =>
        have hρ_u : ρ ω = (u : WithTop ℝ≥0) := hρ_eq.trans hU
        have hspec := (upperHitTime_spec_of_lt_top (continuous_driftWiener r σ (hcont ω))
          hW0 (hxx.trans hxk) hU_fin).1
        have huntop : (τU ω).untopD 0 = u := by rw [hU]; rfl
        rw [huntop] at hspec
        have hXu : X u ω = Real.log K + c := by
          dsimp only [X]; rw [logPrice_eq_add_driftWiener, hspec]
        have hMu : M u ω = Real.log K + c := by
          apply le_antisymm
          · dsimp only [M]; rw [runningMaxLogPrice_apply, max_le_iff]
            refine ⟨hxk, ?_⟩
            obtain ⟨v, hv, hv_eq⟩ := exists_mem_Icc_eq_processRunningMax (hX_cont ω) u
            have hv_le_U : (v : WithTop ℝ≥0) ≤ τU ω := by
              rw [hU]; exact WithTop.coe_le_coe.mpr hv.2
            rw [← hv_eq]; dsimp only [X]; rw [logPrice_eq_add_driftWiener]
            exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0
              (hxx.trans hxk) hv_le_U
          · dsimp only [M]; rw [runningMaxLogPrice_apply]
            exact le_max_of_le_right (hXu ▸ le_processRunningMax_of_mem_Icc
              (hX_cont ω) ⟨zero_le, le_rfl⟩)
        have hV_nn : 0 ≤ Vhat (Real.log K + c) (Real.log K + c) :=
          (le_max_right _ _).trans (hV_payoff _ ⟨hxk, le_rfl⟩ _ ⟨by linarith, le_rfl⟩)
        have hF0_nn : 0 ≤ stoppedValueReal F0 ρ ω := by
          rw [stoppedValueReal_coe F0 _ hρ_u]
          dsimp only [F0]; rw [hXu, hMu]
          exact mul_nonneg (Real.exp_pos _).le hV_nn
        have hpay_zero : stoppedPutPayoff x xbar r σ K c B τ ω = 0 := by
          rw [stoppedPutPayoff_def]
          cases hσ₁ : σ₁ with
          | top => exact stoppedValueReal_top _ (fun ω' ↦ min (τ ω') (τD ω')) hσ₁
          | coe s =>
            rw [stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (τD ω')) hσ₁,
              discountedPutPayoff_apply, assetPrice_apply]
            have hus : u ≤ s := WithTop.coe_le_coe.mp ((hU ▸ hgt.trans_eq hσ₁).le)
            have hs_dd : (s : WithTop ℝ≥0) ≤ τD ω := hσ₁ ▸ min_le_right _ _
            have h1 := le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hxc hs_dd
            have hM_mono : M u ω ≤ M s ω := by
              dsimp only [M]; rw [runningMaxLogPrice_apply, runningMaxLogPrice_apply]
              refine max_le_max_left xbar ?_
              obtain ⟨v, hv, hv_eq⟩ := exists_mem_Icc_eq_processRunningMax (hX_cont ω) u
              rw [← hv_eq]
              exact le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨hv.1, hv.2.trans hus⟩
            have hK_le : K ≤ Real.exp (logPrice x r σ B s ω) := by
              rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
            rw [max_eq_right (sub_nonpos.mpr hK_le), mul_zero]
        rw [hpay_zero]; exact hF0_nn
  have hint_pay : Integrable (stoppedPutPayoff x xbar r σ K c B τ) P :=
    integrable_stoppedPutPayoff x xbar hr hK σ c (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl)
      hcont hτ.measurable'
  exact (integral_mono_ae hint_pay hint_F0 hae_le).trans hbound

end AbstractHJBVerification

end Papers.arxiv_2509_00999
