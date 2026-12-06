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

public import Papers.arxiv_2509_00999.HJBVerification

import Papers.arxiv_2509_00999.ScaleHJB
import TauCeti.Probability.Process.HittingTime

/-!
# Single-Step Discretized Itô–Reflection Inequality (`arXiv:2509.00999v1`)

Discrete time-step Itô–reflection inequality for the mollified candidate value function
`smoothPasteMoll r σ K c ε` on `[gridTime T (n + 1) k, gridTime T (n + 1) (k + 1)]`, used in the
proof of Lemma 1 (`mainrevisionarxiv.tex`, lines 340–380).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Real Topology

section HJBVerificationStep

/-- Single-step discretized Itô–reflection inequality for `smoothPasteMoll r σ K c ε` on
`[gridTime T (n + 1) k, gridTime T (n + 1) (k + 1)]`. -/
theorem step_ineq_smoothPasteMoll {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar) (hxc : xbar - c ≤ x) (hxk : xbar ≤ Real.log K + c)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ)
    (hρ_le : ∀ ω, ρ ω ≤ min (drawdownTime x xbar r σ c B ω)
      (upperHitTime (driftWiener r σ B) x (Real.log K + c) ω))
    {L₁ Cgen : ℝ} (hL₁_nn : 0 ≤ L₁) (hCgen_nn : 0 ≤ Cgen) {ε : ℝ}
    (hΨ_cd : ∀ m : ℝ, ContDiff ℝ 2 (fun y ↦ smoothPasteMoll r σ K c ε y m))
    (hm_lip : ∀ y ∈ Icc (min (optimalBarrier r σ K c) (xbar - c) - 1) (Real.log K + c + 1),
      ∀ m ∈ Icc (min (optimalBarrier r σ K c) (xbar - c) - 1) (Real.log K + c + 1),
      |deriv (fun m' ↦ smoothPasteMoll r σ K c ε y m') m| ≤ L₁ * |y - m|)
    (hgen_bdd : ∀ y ∈ Icc (min (optimalBarrier r σ K c) (xbar - c) - 1) (Real.log K + c + 1),
      ∀ m ∈ Icc (min (optimalBarrier r σ K c) (xbar - c) - 1) (Real.log K + c + 1),
      |bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
        r * smoothPasteMoll r σ K c ε y m| ≤ Cgen)
    (hgen_up : ∀ y m : ℝ,
      bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
        r * smoothPasteMoll r σ K c ε y m ≤
      (Ioo (optimalBarrier r σ K c - ε) (optimalBarrier r σ K c + ε)).indicator (fun _ ↦ Cgen) y)
    (hgen_lo : ∀ y : ℝ, optimalBarrier r σ K c ≤ y → ∀ m : ℝ,
      -(Ioo (optimalBarrier r σ K c - ε) (optimalBarrier r σ K c + ε)).indicator (fun _ ↦ Cgen) y ≤
      bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
        r * smoothPasteMoll r σ K c ε y m)
    (T : ℝ≥0) (n k : ℕ) (hk : k < n + 1) :
    let N := n + 1
    let tk := gridTime T N k
    let tk1 := gridTime T N (k + 1)
    let ρk : Ω → WithTop ℝ≥0 := fun ω ↦ min (ρ ω) (tk : WithTop ℝ≥0)
    let ρk1 : Ω → WithTop ℝ≥0 := fun ω ↦ min (ρ ω) (tk1 : WithTop ℝ≥0)
    (∫ ω, stoppedValueReal (fun t ω' ↦ Real.exp (-r * (t : ℝ)) *
        smoothPasteMoll r σ K c ε (logPrice x r σ B t ω') (runningMaxLogPrice x xbar r σ B t ω'))
        ρk1 ω ∂P -
      ∫ ω, stoppedValueReal (fun t ω' ↦ Real.exp (-r * (t : ℝ)) *
        smoothPasteMoll r σ K c ε (logPrice x r σ B t ω') (runningMaxLogPrice x xbar r σ B t ω'))
        ρk ω ∂P ≤
      ∫ ω, (∫ s in Ioc tk tk1,
        (if (s : WithTop ℝ≥0) ≤ ρ ω then
          Cgen * (Ioo (optimalBarrier r σ K c - ε) (optimalBarrier r σ K c + ε)).indicator
            (fun _ : ℝ ↦ (1 : ℝ)) (logPrice x r σ B s ω)
        else 0) ∂nnvolume) ∂P +
      2 * L₁ * ∫ ω, pathModulus (MeasureTheory.stoppedProcess (logPrice x r σ B) ρ · ω)
        T ((T : ℝ) / (N : ℝ)) *
        (runningMaxLogPrice x xbar r σ B (ρk1 ω).untopA ω -
         runningMaxLogPrice x xbar r σ B (ρk ω).untopA ω) ∂P) ∧
    ((∀ {ω}, B 0 ω = 0 → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω →
        optimalBarrier r σ K c ≤ logPrice x r σ B t ω) →
      -∫ ω, (∫ s in Ioc tk tk1,
        (if (s : WithTop ℝ≥0) ≤ ρ ω then
          Cgen * (Ioo (optimalBarrier r σ K c - ε) (optimalBarrier r σ K c + ε)).indicator
            (fun _ : ℝ ↦ (1 : ℝ)) (logPrice x r σ B s ω)
        else 0) ∂nnvolume) ∂P -
      2 * L₁ * ∫ ω, pathModulus (MeasureTheory.stoppedProcess (logPrice x r σ B) ρ · ω)
        T ((T : ℝ) / (N : ℝ)) *
        (runningMaxLogPrice x xbar r σ B (ρk1 ω).untopA ω -
         runningMaxLogPrice x xbar r σ B (ρk ω).untopA ω) ∂P ≤
      ∫ ω, stoppedValueReal (fun t ω' ↦ Real.exp (-r * (t : ℝ)) *
        smoothPasteMoll r σ K c ε (logPrice x r σ B t ω') (runningMaxLogPrice x xbar r σ B t ω'))
        ρk1 ω ∂P -
      ∫ ω, stoppedValueReal (fun t ω' ↦ Real.exp (-r * (t : ℝ)) *
        smoothPasteMoll r σ K c ε (logPrice x r σ B t ω') (runningMaxLogPrice x xbar r σ B t ω'))
        ρk ω ∂P) := by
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
  let clamp : ℝ → ℝ := fun m ↦ max a₀ (min b₀ m)
  have hclamp_mem : ∀ m : ℝ, clamp m ∈ Icc a₀ b₀ := fun m ↦
    ⟨le_max_left a₀ _, max_le hab (min_le_left b₀ m)⟩
  have hclamp_eq : ∀ {m : ℝ}, m ∈ Icc a₀ b₀ → clamp m = m := fun hm ↦ by
    dsimp only [clamp]; rw [min_eq_right hm.2, max_eq_right hm.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hden_ne : ∀ m : ℝ,
      Real.exp (m - c + scaleGamma r σ * m) -
        Real.exp (m + scaleGamma r σ * (m - c)) ≠ 0 :=
    fun m ↦ sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by
      have h1 : (1 - scaleGamma r σ) * c > 0 := mul_pos (by linarith [scaleGamma_neg hr hσ]) hc
      linarith)).ne
  have hv8_cont : Continuous (valueComp8 r σ K c) := by
    rw [funext (valueComp8_def r σ K c)]; fun_prop
  have hα3_cont : Continuous (v2ExpCoeff r σ K c) := by
    rw [funext (v2ExpCoeff_def r σ K c)]; fun_prop (disch := exact hden_ne)
  have hα4_cont : Continuous (v2GammaCoeff r σ K c) := by
    rw [funext (v2GammaCoeff_def r σ K c)]; fun_prop (disch := exact hden_ne)
  obtain ⟨CA3, hCA3⟩ := isCompact_Icc.exists_bound_of_continuousOn hα3_cont.continuousOn
    (s := Icc a₀ b₀)
  obtain ⟨CA4, hCA4⟩ := isCompact_Icc.exists_bound_of_continuousOn hα4_cont.continuousOn
    (s := Icc a₀ b₀)
  let C3 : ℝ := max CA3 0
  let C4 : ℝ := max CA4 0
  have hα3_bdd : ∀ m : ℝ, |v2ExpCoeff r σ K c (clamp m)| ≤ C3 := fun m ↦
    le_trans (by simpa [Real.norm_eq_abs] using hCA3 (clamp m) (hclamp_mem m)) (le_max_left _ _)
  have hα4_bdd : ∀ m : ℝ, |v2GammaCoeff r σ K c (clamp m)| ≤ C4 := fun m ↦
    le_trans (by simpa [Real.norm_eq_abs] using hCA4 (clamp m) (hclamp_mem m)) (le_max_left _ _)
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
  let Fε : ℝ≥0 → Ω → ℝ := fun t ω ↦
    Real.exp (-r * (t : ℝ)) * smoothPasteMoll r σ K c ε (X t ω) (M t ω)
  let φ1 : ℝ → ℝ := fun y ↦ smoothPasteMoll r σ K c ε y (a - 1)
  let φ2 : ℝ → ℝ := smoothPasteRight r σ K c
  let φ3 : ℝ → ℝ := Real.exp
  let φ4 : ℝ → ℝ := fun y ↦ Real.exp (scaleGamma r σ * y)
  have hφ1_cd : ContDiff ℝ 2 φ1 := hΨ_cd (a - 1)
  have hφ2_cd : ContDiff ℝ 2 φ2 := by
    have hs : ContDiff ℝ 2 (fun u : ℝ ↦ u - a) := contDiff_id.sub contDiff_const
    simp_rw [φ2, funext (smoothPasteRight_def r σ K c)]
    have hZ : ContDiff ℝ 2 (fun u : ℝ ↦ scaleZ r σ (u - a)) := by
      simp_rw [scaleZ_def]
      exact ((contDiff_const.mul hs).exp.sub (contDiff_const.mul hs.exp)).div_const _
    have hW : ContDiff ℝ 2 (fun u : ℝ ↦ scaleW r σ (u - a)) := by
      simp_rw [scaleW_def]
      exact contDiff_const.mul (hs.exp.sub (contDiff_const.mul hs).exp)
    exact (contDiff_const.mul hZ).sub (contDiff_const.mul hW)
  have hφ3_cd : ContDiff ℝ 2 φ3 := Real.contDiff_exp
  have hφ4_cd : ContDiff ℝ 2 φ4 := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  obtain ⟨hψ1_cd, ⟨M10, M11, M12, hM10, hM11, hM12, hψ10, hψ11, hψ12⟩, hψ1_eq, hψ1_supp⟩ :=
    exists_bdd_cutoff_mul r σ a₀ b₀ hφ1_cd
  obtain ⟨hψ2_cd, ⟨M20, M21, M22, hM20, hM21, hM22, hψ20, hψ21, hψ22⟩, hψ2_eq, hψ2_supp⟩ :=
    exists_bdd_cutoff_mul r σ a₀ b₀ hφ2_cd
  obtain ⟨hψ3_cd, ⟨M30, M31, M32, hM30, hM31, hM32, hψ30, hψ31, hψ32⟩, hψ3_eq, hψ3_supp⟩ :=
    exists_bdd_cutoff_mul r σ a₀ b₀ hφ3_cd
  obtain ⟨hψ4_cd, ⟨M40, M41, M42, hM40, hM41, hM42, hψ40, hψ41, hψ42⟩, hψ4_eq, hψ4_supp⟩ :=
    exists_bdd_cutoff_mul r σ a₀ b₀ hφ4_cd
  have hdecomp : ∀ y ∈ Icc a₀ b₀, ∀ m : ℝ,
      smoothPasteMoll r σ K c ε y m =
        (1 : ℝ) * (smoothCutoff a₀ b₀ y * φ1 y) +
        (if m ≤ a + c then (0 : ℝ) else (-1 : ℝ)) * (smoothCutoff a₀ b₀ y * φ2 y) +
        (if m ≤ a + c then (0 : ℝ) else v2ExpCoeff r σ K c m) *
          (smoothCutoff a₀ b₀ y * φ3 y) +
        (if m ≤ a + c then (0 : ℝ) else v2GammaCoeff r σ K c m) *
          (smoothCutoff a₀ b₀ y * φ4 y) := by
    intro y hy m
    have hc1 : smoothCutoff a₀ b₀ y * φ1 y = φ1 y := (hψ1_eq y hy).1
    have hc2 : smoothCutoff a₀ b₀ y * φ2 y = φ2 y := (hψ2_eq y hy).1
    have hc3 : smoothCutoff a₀ b₀ y * φ3 y = φ3 y := (hψ3_eq y hy).1
    have hc4 : smoothCutoff a₀ b₀ y * φ4 y = φ4 y := (hψ4_eq y hy).1
    rw [hc1, hc2, hc3, hc4]
    have hφ1_eq : φ1 y = smoothPasteLeft K y +
        blendStep ((y - a) / ε) * (smoothPasteRight r σ K c y - smoothPasteLeft K y) := by
      dsimp only [φ1]; rw [smoothPasteMoll_def]; dsimp only; rw [ite_eq_left (by linarith)]
    rw [smoothPasteMoll_def]; dsimp only; rw [← hφ1_eq]
    split_ifs with hm
    · ring
    · dsimp only [φ2, φ3, φ4]; rw [valueCase2_eq_v2Coeffs hr hσ hc y m]; ring
  have hgen_decomp : ∀ y ∈ Icc a₀ b₀, ∀ m : ℝ,
      bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
        r * smoothPasteMoll r σ K c ε y m =
        (1 : ℝ) * (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ1 u) y -
          r * (smoothCutoff a₀ b₀ y * φ1 y)) +
        (if m ≤ a + c then (0 : ℝ) else (-1 : ℝ)) *
          (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ2 u) y -
            r * (smoothCutoff a₀ b₀ y * φ2 y)) +
        (if m ≤ a + c then (0 : ℝ) else v2ExpCoeff r σ K c m) *
          (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ3 u) y -
            r * (smoothCutoff a₀ b₀ y * φ3 y)) +
        (if m ≤ a + c then (0 : ℝ) else v2GammaCoeff r σ K c m) *
          (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ4 u) y -
            r * (smoothCutoff a₀ b₀ y * φ4 y)) := by
    intro y hy m
    rw [(hψ1_eq y hy).2, (hψ2_eq y hy).2, (hψ3_eq y hy).2, (hψ4_eq y hy).2]
    have hφ1_eq : φ1 = fun u ↦ smoothPasteLeft K u +
        blendStep ((u - a) / ε) * (smoothPasteRight r σ K c u - smoothPasteLeft K u) := by
      ext u; dsimp only [φ1]; rw [smoothPasteMoll_def]; dsimp only; rw [ite_eq_left (by linarith)]
    have hfn_eq : (fun u ↦ smoothPasteMoll r σ K c ε u m) =
        if m ≤ a + c then φ1
        else fun u ↦ φ1 u - φ2 u + v2ExpCoeff r σ K c m * φ3 u +
          v2GammaCoeff r σ K c m * φ4 u := by
      ext u; rw [smoothPasteMoll_def]; dsimp only; rw [← congrFun hφ1_eq u]; split_ifs
      · rfl
      · dsimp only [φ2, φ3, φ4]; rw [valueCase2_eq_v2Coeffs hr hσ hc u m]; ring
    rw [hfn_eq, congrFun hfn_eq y]; split_ifs
    · ring
    · have hd_fn : deriv (fun u ↦ φ1 u - φ2 u + v2ExpCoeff r σ K c m * φ3 u +
          v2GammaCoeff r σ K c m * φ4 u) =
          fun u ↦ deriv φ1 u - deriv φ2 u + v2ExpCoeff r σ K c m * deriv φ3 u +
            v2GammaCoeff r σ K c m * deriv φ4 u := by
        ext u
        have hd1 := ((hφ1_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt
        have hd2 := ((hφ2_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt
        have hd3 :=
          (((hφ3_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt).const_mul
            (v2ExpCoeff r σ K c m)
        have hd4 :=
          (((hφ4_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt).const_mul
            (v2GammaCoeff r σ K c m)
        exact (((hd1.sub hd2).add hd3).add hd4).deriv
      have hdd : deriv (deriv (fun u ↦ φ1 u - φ2 u + v2ExpCoeff r σ K c m * φ3 u +
          v2GammaCoeff r σ K c m * φ4 u)) y =
          deriv (deriv φ1) y - deriv (deriv φ2) y +
            v2ExpCoeff r σ K c m * deriv (deriv φ3) y +
            v2GammaCoeff r σ K c m * deriv (deriv φ4) y := by
        rw [hd_fn]
        have hdd1 := ((hφ1_cd.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt
        have hdd2 := ((hφ2_cd.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt
        have hdd3 :=
          (((hφ3_cd.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt).const_mul
            (v2ExpCoeff r σ K c m)
        have hdd4 :=
          (((hφ4_cd.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt).const_mul
            (v2GammaCoeff r σ K c m)
        exact (((hdd1.sub hdd2).add hdd3).add hdd4).deriv
      rw [bsGenerator_def, bsGenerator_def, bsGenerator_def, bsGenerator_def, bsGenerator_def,
        congrFun hd_fn y, hdd]
      ring
  have hΨ_cont : Continuous (fun p : ℝ × ℝ ↦ smoothPasteMoll r σ K c ε p.1 p.2) :=
    continuous_smoothPasteMoll hr hσ hK hc
  obtain ⟨CΨ, hCΨ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hΨ_cont.continuousOn (s := Icc a₀ b₀ ×ˢ Icc a₀ b₀)
  let C0 : ℝ := max CΨ 0
  have hFε_cont : ∀ ω, Continuous (Fε · ω) := fun ω ↦
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (hΨ_cont.comp ((hX_cont ω).prodMk (hM_cont ω)))
  have hFε_meas : ∀ t : ℝ≥0, Measurable (Fε t) := fun t ↦
    measurable_const.mul (hΨ_cont.measurable.comp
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
    refine (integrable_const C0).mono' hm1.aestronglyMeasurable ?_
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
    cases hval : τ' ω with
    | top => exact absurd hval (hfin_all ω).ne
    | coe u =>
      have hu_le : (u : WithTop ℝ≥0) ≤ ρ ω := (hval ▸ hle' ω).trans (min_le_left _ _)
      obtain ⟨hXu, hMu⟩ := hbox_le hB0 hu_le
      have huntop : (τ' ω).untopA = u := by rw [hval]; rfl
      rw [Real.norm_eq_abs]; dsimp only [stoppedValue, Fε]; rw [huntop]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-r * (u : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) u.coe_nonneg)
      calc Real.exp (-r * (u : ℝ)) * |smoothPasteMoll r σ K c ε (X u ω) (M u ω)|
          ≤ 1 * C0 := mul_le_mul hexp_le
            (le_trans (by simpa [Real.norm_eq_abs] using hCΨ (X u ω, M u ω) ⟨hXu, hMu⟩)
              (le_max_left _ _))
            (abs_nonneg _) zero_le_one
        _ = C0 := one_mul C0
  intro N tk tk1 ρk ρk1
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
    intro S hS
    have h1 := (hm_sub hS).2 tk
    have hset : (stoppedValue M ρk ⁻¹' S) ∩ {ω | ρk ω ≤ (tk : WithTop ℝ≥0)} =
        stoppedValue M ρk ⁻¹' S :=
      Set.inter_eq_left.mpr fun ω _ ↦ min_le_right (ρ ω) (tk : WithTop ℝ≥0)
    rwa [hset] at h1
  let mk : Ω → ℝ := fun ω ↦ clamp (M (ρk ω).untopA ω)
  have hmk_m : StronglyMeasurable[ℱ tk] mk :=
    (hclamp_cont.comp_stronglyMeasurable hM_ρk_meas.stronglyMeasurable)
  let G : Ω → ℝ := fun ω ↦
    Real.exp (-r * ((ρk1 ω).untopA : ℝ)) *
      smoothPasteMoll r σ K c ε (X (ρk1 ω).untopA ω) (mk ω)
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
        (hΨ_cont.measurable.comp (hX_st_m.prodMk (hclamp_cont.measurable.comp hM_st_m)))
    refine (integrable_const C0).mono' hm_G.aestronglyMeasurable ?_
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
    cases hval : ρk1 ω with
    | top => exact absurd hval (hρk1_fin ω).ne
    | coe u =>
      have hu_le : (u : WithTop ℝ≥0) ≤ ρ ω := (hval ▸ min_le_left (ρ ω) (tk1 : WithTop ℝ≥0))
      obtain ⟨hXu, _⟩ := hbox_le hB0 hu_le
      have huntop : (ρk1 ω).untopA = u := by rw [hval]; rfl
      rw [Real.norm_eq_abs]; dsimp only [G]; rw [huntop]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-r * (u : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) u.coe_nonneg)
      calc Real.exp (-r * (u : ℝ)) * |smoothPasteMoll r σ K c ε (X u ω) (mk ω)|
          ≤ 1 * C0 := mul_le_mul hexp_le
            (le_trans (by simpa [Real.norm_eq_abs] using hCΨ (X u ω, mk ω) ⟨hXu, hclamp_mem _⟩)
              (le_max_left _ _))
            (abs_nonneg _) zero_le_one
        _ = C0 := one_mul C0
  let ξ1 : Ω → ℝ := fun _ ↦ 1
  let ξ2 : Ω → ℝ := fun ω ↦ if mk ω ≤ a + c then 0 else -1
  let ξ3 : Ω → ℝ := fun ω ↦ if mk ω ≤ a + c then 0 else v2ExpCoeff r σ K c (mk ω)
  let ξ4 : Ω → ℝ := fun ω ↦ if mk ω ≤ a + c then 0 else v2GammaCoeff r σ K c (mk ω)
  have hξ1_m : StronglyMeasurable[ℱ tk] ξ1 := stronglyMeasurable_const
  have hξ2_m : StronglyMeasurable[ℱ tk] ξ2 :=
    StronglyMeasurable.ite (measurableSet_Iic.preimage hmk_m.measurable)
      stronglyMeasurable_const stronglyMeasurable_const
  have hξ3_m : StronglyMeasurable[ℱ tk] ξ3 :=
    StronglyMeasurable.ite (measurableSet_Iic.preimage hmk_m.measurable)
      stronglyMeasurable_const (hα3_cont.comp_stronglyMeasurable hmk_m)
  have hξ4_m : StronglyMeasurable[ℱ tk] ξ4 :=
    StronglyMeasurable.ite (measurableSet_Iic.preimage hmk_m.measurable)
      stronglyMeasurable_const (hα4_cont.comp_stronglyMeasurable hmk_m)
  have hξ1_bdd : ∀ ω, |ξ1 ω| ≤ 1 := fun _ ↦ by norm_num [ξ1]
  have hξ2_bdd : ∀ ω, |ξ2 ω| ≤ 1 := fun ω ↦ by dsimp only [ξ2]; split_ifs <;> norm_num
  have hξ3_bdd : ∀ ω, |ξ3 ω| ≤ C3 := fun ω ↦ by
    dsimp only [ξ3]; split_ifs
    · rw [abs_zero]; exact le_max_right _ _
    · exact hα3_bdd _
  have hξ4_bdd : ∀ ω, |ξ4 ω| ≤ C4 := fun ω ↦ by
    dsimp only [ξ4]; split_ifs
    · rw [abs_zero]; exact le_max_right _ _
    · exact hα4_bdd _
  have hito1 := integral_mul_stopped_exp_neg_mul_comp_sub hB hcont (x := x) hr hψ1_cd hM10 hM11
    hM12 hψ10 hψ11 hψ12 hψ1_supp hρk1_st htk_le_tk1 hξ1_m hξ1_bdd
  have hito2 := integral_mul_stopped_exp_neg_mul_comp_sub hB hcont (x := x) hr hψ2_cd hM20 hM21
    hM22 hψ20 hψ21 hψ22 hψ2_supp hρk1_st htk_le_tk1 hξ2_m hξ2_bdd
  have hito3 := integral_mul_stopped_exp_neg_mul_comp_sub hB hcont (x := x) hr hψ3_cd hM30 hM31
    hM32 hψ30 hψ31 hψ32 hψ3_supp hρk1_st htk_le_tk1 hξ3_m hξ3_bdd
  have hito4 := integral_mul_stopped_exp_neg_mul_comp_sub hB hcont (x := x) hr hψ4_cd hM40 hM41
    hM42 hψ40 hψ41 hψ42 hψ4_supp hρk1_st htk_le_tk1 hξ4_m hξ4_bdd
  let f_gen : Ω → ℝ := fun ω ↦ ∫ s in Ioc tk tk1,
    (if (s : WithTop ℝ≥0) ≤ ρ ω then
      Real.exp (-r * (s : ℝ)) *
        (bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω)) (X s ω) -
          r * smoothPasteMoll r σ K c ε (X s ω) (mk ω))
    else 0) ∂nnvolume
  have hx_step : (∫ ω, G ω ∂P - ∫ ω, stoppedValueReal Fε ρk ω ∂P = ∫ ω, f_gen ω ∂P) ∧
      Integrable f_gen P := by
    let Y1 := stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
      (smoothCutoff a₀ b₀ (X t ω) * φ1 (X t ω))) ρk1
    let Y2 := stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
      (smoothCutoff a₀ b₀ (X t ω) * φ2 (X t ω))) ρk1
    let Y3 := stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
      (smoothCutoff a₀ b₀ (X t ω) * φ3 (X t ω))) ρk1
    let Y4 := stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
      (smoothCutoff a₀ b₀ (X t ω) * φ4 (X t ω))) ρk1
    have hY_int : ∀ (M0 : ℝ) (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ 2 φ)
        (hM0 : 0 ≤ M0) (hφ0 : ∀ y, |smoothCutoff a₀ b₀ y * φ y| ≤ M0) (t0 : ℝ≥0),
        Integrable (stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
          (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) ρk1 t0) P := by
      intro M0 φ hφ_cd hM0 hφ0 t0
      have hρk1_stc : IsStoppingTime ℱc ρk1 := fun t ↦ ℱ.le t _ (hρk1_st t)
      have hst0 : IsStoppingTime ℱc (fun ω ↦ min (ρk1 ω) (t0 : WithTop ℝ≥0)) :=
        hρk1_stc.min (isStoppingTime_const ℱc t0)
      have hψ_cont : Continuous (fun y ↦ smoothCutoff a₀ b₀ y * φ y) :=
        ((smoothCutoff_properties a₀ b₀).1.mul hφ_cd).continuous
      have hZ_prog : IsStronglyProgressive ℱc (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
          (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) :=
        StronglyAdapted.isStronglyProgressive_of_continuous
          (fun t ↦ (measurable_const.mul (hψ_cont.measurable.comp
            ((hX_ad t).mono (ℱ.le t) le_rfl))).stronglyMeasurable)
          (fun ω ↦ (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
            (hψ_cont.comp (hX_cont ω)))
      have hm := (measurable_stoppedValue hZ_prog hst0).mono hst0.measurableSpace_le le_rfl
      have heq : stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
          (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) ρk1 t0 =
          stoppedValue (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
            (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω)))
            (fun ω ↦ min (ρk1 ω) (t0 : WithTop ℝ≥0)) := by
        ext ω
        by_cases hle : (t0 : WithTop ℝ≥0) ≤ ρk1 ω
        · have hmin : min (ρk1 ω) (t0 : WithTop ℝ≥0) = (t0 : WithTop ℝ≥0) := min_eq_right hle
          change stoppedProcess _ ρk1 t0 ω = _
          dsimp only [stoppedValue]
          rw [stoppedProcess_eq_of_le hle, hmin]; rfl
        · have hlt := lt_of_not_ge hle
          have hmin : min (ρk1 ω) (t0 : WithTop ℝ≥0) = ρk1 ω := min_eq_left hlt.le
          change stoppedProcess _ ρk1 t0 ω = _
          dsimp only [stoppedValue]
          rw [stoppedProcess_eq_of_ge hlt.le, hmin]
      rw [heq]
      refine (integrable_const M0).mono' hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [stoppedValue]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-r * ((min (ρk1 ω) (t0 : WithTop ℝ≥0)).untopA : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
          (min (ρk1 ω) (t0 : WithTop ℝ≥0)).untopA.coe_nonneg)
      exact (mul_le_mul hexp_le (hφ0 _) (abs_nonneg _) zero_le_one).trans (one_mul M0).le
    have hξY_int : ∀ (ξ : Ω → ℝ) (Cξ : ℝ) (M0 : ℝ) (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ 2 φ)
        (hM0 : 0 ≤ M0) (hφ0 : ∀ y, |smoothCutoff a₀ b₀ y * φ y| ≤ M0)
        (hξm : StronglyMeasurable[ℱ tk] ξ) (hξb : ∀ ω, |ξ ω| ≤ Cξ) (t0 : ℝ≥0),
        Integrable (fun ω ↦ ξ ω * stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
          (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) ρk1 t0 ω) P := by
      intro ξ Cξ M0 φ hφ_cd hM0 hφ0 hξm hξb t0
      have hCξ : 0 ≤ Cξ := by
        have := nonempty_of_isProbabilityMeasure P
        exact (abs_nonneg (ξ (Classical.arbitrary Ω))).trans (hξb _)
      refine (integrable_const (Cξ * M0)).mono'
        ((hξm.mono (ℱ.le tk)).aestronglyMeasurable.mul
          (hY_int M0 φ hφ_cd hM0 hφ0 t0).aestronglyMeasurable)
        (.of_forall fun ω ↦ ?_)
      dsimp only [stoppedProcess]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      let u0 : ℝ≥0 := (min (t0 : WithTop ℝ≥0) (ρk1 ω)).untopA
      have hexp_le : Real.exp (-r * (u0 : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) u0.coe_nonneg)
      have h2 : |smoothCutoff a₀ b₀ (X u0 ω) * φ (X u0 ω)| ≤ M0 := hφ0 _
      have h3 : Real.exp (-r * (u0 : ℝ)) * |smoothCutoff a₀ b₀ (X u0 ω) * φ (X u0 ω)| ≤ M0 :=
        (mul_le_mul hexp_le h2 (abs_nonneg _) zero_le_one).trans (one_mul M0).le
      exact mul_le_mul (hξb ω) h3 (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hCξ
    have hY_diff_int : ∀ (ξ : Ω → ℝ) (Cξ : ℝ) (M0 : ℝ) (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ 2 φ)
        (hM0 : 0 ≤ M0) (hφ0 : ∀ y, |smoothCutoff a₀ b₀ y * φ y| ≤ M0)
        (hξm : StronglyMeasurable[ℱ tk] ξ) (hξb : ∀ ω, |ξ ω| ≤ Cξ),
        Integrable (fun ω ↦ ξ ω * (stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
          (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) ρk1 tk1 ω -
          stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
            (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) ρk1 tk ω)) P := by
      intro ξ Cξ M0 φ hφ_cd hM0 hφ0 hξm hξb
      have heq : (fun ω ↦ ξ ω * (stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
          (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) ρk1 tk1 ω -
          stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
            (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) ρk1 tk ω)) =
          fun ω ↦ ξ ω * stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
            (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) ρk1 tk1 ω -
          ξ ω * stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
            (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) ρk1 tk ω := by ext ω; ring
      rw [heq]
      exact (hξY_int ξ Cξ M0 φ hφ_cd hM0 hφ0 hξm hξb tk1).sub
        (hξY_int ξ Cξ M0 φ hφ_cd hM0 hφ0 hξm hξb tk)
    have hlin_lhs : ∫ ω, G ω ∂P - ∫ ω, stoppedValueReal Fε ρk ω ∂P =
        (∫ ω, ξ1 ω * (Y1 tk1 ω - Y1 tk ω) ∂P) + (∫ ω, ξ2 ω * (Y2 tk1 ω - Y2 tk ω) ∂P) +
        (∫ ω, ξ3 ω * (Y3 tk1 ω - Y3 tk ω) ∂P) + (∫ ω, ξ4 ω * (Y4 tk1 ω - Y4 tk ω) ∂P) := by
      have hi1 := hY_diff_int ξ1 1 M10 φ1 hφ1_cd hM10 hψ10 hξ1_m hξ1_bdd
      have hi2 := hY_diff_int ξ2 1 M20 φ2 hφ2_cd hM20 hψ20 hξ2_m hξ2_bdd
      have hi3 := hY_diff_int ξ3 C3 M30 φ3 hφ3_cd hM30 hψ30 hξ3_m hξ3_bdd
      have hi4 := hY_diff_int ξ4 C4 M40 φ4 hφ4_cd hM40 hψ40 hξ4_m hξ4_bdd
      rw [← integral_sub hG_int (hstop_int ρk hρk_st hρk_le_minT)]
      have h_eq_lhs : (fun ω ↦ G ω - stoppedValueReal Fε ρk ω) =ᵐ[P]
          fun ω ↦ ((ξ1 ω * (Y1 tk1 ω - Y1 tk ω) + ξ2 ω * (Y2 tk1 ω - Y2 tk ω)) +
            ξ3 ω * (Y3 tk1 ω - Y3 tk ω)) + ξ4 ω * (Y4 tk1 ω - Y4 tk ω) := by
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        have hρk1_coe : ρk1 ω = ((ρk1 ω).untopA : WithTop ℝ≥0) := by
          cases hval : ρk1 ω with
          | top => exact absurd hval (hρk1_fin ω).ne
          | coe u => rfl
        have hρk_coe : ρk ω = ((ρk ω).untopA : WithTop ℝ≥0) := by
          cases hval : ρk ω with
          | top => exact absurd hval (hρk_fin ω).ne
          | coe u => rfl
        have hu1_le_ρ : ((ρk1 ω).untopA : WithTop ℝ≥0) ≤ ρ ω := hρk1_coe ▸ min_le_left _ _
        have hu0_le_ρ : ((ρk ω).untopA : WithTop ℝ≥0) ≤ ρ ω := hρk_coe ▸ min_le_left _ _
        have hρk1_le_tk1 : ρk1 ω ≤ (tk1 : WithTop ℝ≥0) := min_le_right _ _
        have hρk_le_tk : ρk ω ≤ (tk : WithTop ℝ≥0) := min_le_right _ _
        have hmin1 : min (ρk1 ω) (tk1 : WithTop ℝ≥0) = ((ρk1 ω).untopA : WithTop ℝ≥0) := by
          rw [← hρk1_coe]; exact min_eq_left hρk1_le_tk1
        have hmin0 : min (ρk1 ω) (tk : WithTop ℝ≥0) = ((ρk ω).untopA : WithTop ℝ≥0) := by
          rw [← hρk_coe]; dsimp only [ρk1, ρk]
          rw [min_assoc, min_eq_right (WithTop.coe_le_coe.mpr htk_le_tk1)]
        have hY_tk1 : ∀ (φ : ℝ → ℝ),
            stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
              (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) ρk1 tk1 ω =
            Real.exp (-r * ((ρk1 ω).untopA : ℝ)) *
              (smoothCutoff a₀ b₀ (X (ρk1 ω).untopA ω) * φ (X (ρk1 ω).untopA ω)) := by
          intro φ
          by_cases hle : (tk1 : WithTop ℝ≥0) ≤ ρk1 ω
          · have heq_t : tk1 = (ρk1 ω).untopA := WithTop.coe_inj.mp (by
              rw [← hρk1_coe]; exact le_antisymm hle hρk1_le_tk1)
            rw [stoppedProcess_eq_of_le hle, ← heq_t]
          · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
        have hY_tk : ∀ (φ : ℝ → ℝ),
            stoppedProcess (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) *
              (smoothCutoff a₀ b₀ (X t ω) * φ (X t ω))) ρk1 tk ω =
            Real.exp (-r * ((ρk ω).untopA : ℝ)) *
              (smoothCutoff a₀ b₀ (X (ρk ω).untopA ω) * φ (X (ρk ω).untopA ω)) := by
          intro φ
          by_cases hle : (tk : WithTop ℝ≥0) ≤ ρk1 ω
          · have heq_t : (ρk ω).untopA = tk := WithTop.coe_inj.mp (by
              rw [← hρk_coe]; exact le_antisymm hρk_le_tk
                (le_min (hle.trans (min_le_left _ _)) le_rfl))
            rw [stoppedProcess_eq_of_le hle, heq_t]
          · have hlt := lt_of_not_ge hle
            have heq_u : (ρk1 ω).untopA = (ρk ω).untopA := WithTop.coe_inj.mp (by
              rw [← hρk1_coe, ← hρk_coe]; dsimp only [ρk1, ρk]
              have hρ_lt : ρ ω < (tk : WithTop ℝ≥0) := by
                by_contra hge
                exact absurd (le_min (not_lt.mp hge) (WithTop.coe_le_coe.mpr htk_le_tk1))
                  (not_le.mpr hlt)
              rw [min_eq_left (hρ_lt.le.trans (WithTop.coe_le_coe.mpr htk_le_tk1)),
                min_eq_left hρ_lt.le])
            rw [stoppedProcess_eq_of_ge hlt.le, heq_u]
        rw [stoppedValueReal_coe Fε ρk hρk_coe]
        dsimp only [G, Fε, Y1, Y2, Y3, Y4, ξ1, ξ2, ξ3, ξ4]
        rw [hY_tk1 φ1, hY_tk1 φ2, hY_tk1 φ3, hY_tk1 φ4,
          hY_tk φ1, hY_tk φ2, hY_tk φ3, hY_tk φ4]
        have hG_dec := hdecomp (X (ρk1 ω).untopA ω) (hbox_le hB0 hu1_le_ρ).1 (mk ω)
        have hF_dec := hdecomp (X (ρk ω).untopA ω) (hbox_le hB0 hu0_le_ρ).1 (mk ω)
        have hM0_in := (hbox_le hB0 hu0_le_ρ).2
        have hmk_eq : mk ω = M (ρk ω).untopA ω := hclamp_eq hM0_in
        rw [hG_dec, ← hmk_eq, hF_dec]
        ring
      have hi12 : Integrable (fun ω ↦
          ξ1 ω * (Y1 tk1 ω - Y1 tk ω) + ξ2 ω * (Y2 tk1 ω - Y2 tk ω)) P := hi1.add hi2
      have hi123 : Integrable (fun ω ↦
          (ξ1 ω * (Y1 tk1 ω - Y1 tk ω) + ξ2 ω * (Y2 tk1 ω - Y2 tk ω)) +
            ξ3 ω * (Y3 tk1 ω - Y3 tk ω)) P := hi12.add hi3
      rw [integral_congr_ae h_eq_lhs, integral_add hi123 hi4, integral_add hi12 hi3,
        integral_add hi1 hi2]
    have hlin_rhs :
        ((∫ ω, ξ1 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
          Real.exp (-r * (s : ℝ)) *
            (bsGenerator r σ (fun y ↦ smoothCutoff a₀ b₀ y * φ1 y) (X s ω) -
              r * (smoothCutoff a₀ b₀ (X s ω) * φ1 (X s ω))) else 0) ∂nnvolume ∂P) +
        (∫ ω, ξ2 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
          Real.exp (-r * (s : ℝ)) *
            (bsGenerator r σ (fun y ↦ smoothCutoff a₀ b₀ y * φ2 y) (X s ω) -
              r * (smoothCutoff a₀ b₀ (X s ω) * φ2 (X s ω))) else 0) ∂nnvolume ∂P) +
        (∫ ω, ξ3 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
          Real.exp (-r * (s : ℝ)) *
            (bsGenerator r σ (fun y ↦ smoothCutoff a₀ b₀ y * φ3 y) (X s ω) -
              r * (smoothCutoff a₀ b₀ (X s ω) * φ3 (X s ω))) else 0) ∂nnvolume ∂P) +
        (∫ ω, ξ4 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
          Real.exp (-r * (s : ℝ)) *
            (bsGenerator r σ (fun y ↦ smoothCutoff a₀ b₀ y * φ4 y) (X s ω) -
              r * (smoothCutoff a₀ b₀ (X s ω) * φ4 (X s ω))) else 0) ∂nnvolume ∂P) =
        ∫ ω, f_gen ω ∂P) ∧ Integrable f_gen P := by
      have hterm_int : ∀ (ξ : Ω → ℝ) (Cξ : ℝ) (M2 : ℝ) (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ 2 φ)
          (hM2 : 0 ≤ M2)
          (hφ2 : ∀ y, |bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) y -
            r * (smoothCutoff a₀ b₀ y * φ y)| ≤ M2)
          (hξm : StronglyMeasurable[ℱ tk] ξ) (hξb : ∀ ω, |ξ ω| ≤ Cξ),
          Integrable (fun ω ↦ ξ ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ (X s ω))) else 0) ∂nnvolume) P := by
        intro ξ Cξ M2 φ hφ_cd hM2 hφ2 hξm hξb
        have hCξ : 0 ≤ Cξ := by
          have := nonempty_of_isProbabilityMeasure P
          exact (abs_nonneg (ξ (Classical.arbitrary Ω))).trans (hξb _)
        have hρk1_stc : IsStoppingTime ℱc ρk1 := fun t ↦ ℱ.le t _ (hρk1_st t)
        let e₁ : ℝ≥0 → Iic T := fun t ↦ ⟨min t T, min_le_right _ _⟩
        have he₁ : Measurable e₁ :=
          ((continuous_id.min continuous_const).subtype_mk _).measurable
        let eT : ℝ≥0 × Ω → Iic T × Ω := fun p ↦ (e₁ p.1, p.2)
        have heT : Measurable eT := (he₁.comp measurable_fst).prodMk measurable_snd
        have hXT_meas : Measurable (fun p : ℝ≥0 × Ω ↦ X (min p.1 T) p.2) :=
          (hX_prog T).measurable.comp heT
        have hset_p : MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ ρk1 p.2} :=
          measurableSet_le (WithTop.measurable_coe.comp measurable_fst)
            (hρk1_stc.measurable'.comp measurable_snd)
        have hgen_cont : Continuous (fun y ↦
            bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) y -
              r * (smoothCutoff a₀ b₀ y * φ y)) := by
          have hcd : ContDiff ℝ 2 (fun u ↦ smoothCutoff a₀ b₀ u * φ u) :=
            (smoothCutoff_properties a₀ b₀).1.mul hφ_cd
          have hd1 : Continuous (deriv (fun u ↦ smoothCutoff a₀ b₀ u * φ u)) :=
            (hcd.of_le one_le_two).continuous_deriv le_rfl
          have hd2 : Continuous (deriv (deriv (fun u ↦ smoothCutoff a₀ b₀ u * φ u))) :=
            (hcd.deriv' (n := 1)).continuous_deriv le_rfl
          have heq : (fun y ↦ bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) y -
              r * (smoothCutoff a₀ b₀ y * φ y)) =
              fun y ↦ (r - σ ^ 2 / 2) * deriv (fun u ↦ smoothCutoff a₀ b₀ u * φ u) y +
                (σ ^ 2 / 2) * deriv (deriv (fun u ↦ smoothCutoff a₀ b₀ u * φ u)) y -
                r * (smoothCutoff a₀ b₀ y * φ y) := by
            ext y; rw [bsGenerator_def]
          rw [heq]
          exact ((continuous_const.mul hd1).add (continuous_const.mul hd2)).sub
            (continuous_const.mul hcd.continuous)
        have hm_unc : Measurable (fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ ρk1 p.2 then
            Real.exp (-r * (p.1 : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X (min p.1 T) p.2) -
                r * (smoothCutoff a₀ b₀ (X (min p.1 T) p.2) * φ (X (min p.1 T) p.2))) else 0) :=
          Measurable.ite hset_p
            ((Real.measurable_exp.comp (measurable_const.mul
              ((continuous_subtype_val : Continuous (fun s : ℝ≥0 ↦ (s : ℝ))).measurable.comp
                measurable_fst))).mul
              (hgen_cont.measurable.comp hXT_meas))
            measurable_const
        have hae_int : (fun ω ↦ ∫ s in Ioc tk tk1,
            (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
              Real.exp (-r * (s : ℝ)) *
                (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X (min s T) ω) -
                  r * (smoothCutoff a₀ b₀ (X (min s T) ω) * φ (X (min s T) ω))) else 0)
            ∂nnvolume) =ᵐ[P]
            fun ω ↦ ∫ s in Ioc tk tk1,
              (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X s ω) -
                    r * (smoothCutoff a₀ b₀ (X s ω) * φ (X s ω))) else 0) ∂nnvolume :=
          Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            rw [min_eq_left (hs.2.trans htk1_le_T)]
        have hint_in : Integrable (fun ω ↦ ∫ s in Ioc tk tk1,
            (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
              Real.exp (-r * (s : ℝ)) *
                (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X s ω) -
                  r * (smoothCutoff a₀ b₀ (X s ω) * φ (X s ω))) else 0) ∂nnvolume) P := by
          refine ((integrable_const (M2 * ((tk1 : ℝ) - (tk : ℝ)))).mono'
            hm_unc.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
            (.of_forall fun ω ↦ ?_)).congr hae_int
          rw [Real.norm_eq_abs]
          have hion : IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρk1 ω then
              Real.exp (-r * (s : ℝ)) *
                (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X (min s T) ω) -
                  r * (smoothCutoff a₀ b₀ (X (min s T) ω) * φ (X (min s T) ω))) else 0)
              (Ioc tk tk1) nnvolume := by
            refine (integrableOn_const (C := M2) (hs := measure_Ioc_lt_top.ne)).mono'
              ((hm_unc.comp
                (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable)
              ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
            rw [Real.norm_eq_abs]; split_ifs
            · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              have hexp_le : Real.exp (-r * (s : ℝ)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
                  s.coe_nonneg)
              exact (mul_le_mul hexp_le (hφ2 _) (abs_nonneg _) zero_le_one).trans (one_mul M2).le
            · rw [abs_zero]; exact hM2
          calc |∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X (min s T) ω) -
                    r * (smoothCutoff a₀ b₀ (X (min s T) ω) * φ (X (min s T) ω))) else 0)
                ∂nnvolume|
              ≤ ∫ s in Ioc tk tk1, |if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X (min s T) ω) -
                    r * (smoothCutoff a₀ b₀ (X (min s T) ω) * φ (X (min s T) ω))) else 0|
                ∂nnvolume :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _ in Ioc tk tk1, M2 ∂nnvolume := by
                refine setIntegral_mono_on hion.abs
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                  fun s _ ↦ ?_
                split_ifs
                · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  have hexp_le : Real.exp (-r * (s : ℝ)) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
                      s.coe_nonneg)
                  exact (mul_le_mul hexp_le (hφ2 _) (abs_nonneg _) zero_le_one).trans
                    (one_mul M2).le
                · rw [abs_zero]; exact hM2
            _ = M2 * ((tk1 : ℝ) - (tk : ℝ)) := by
                rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, smul_eq_mul, mul_comm,
                  ENNReal.coe_toReal, NNReal.coe_sub htk_le_tk1]
        refine (integrable_const (Cξ * (M2 * ((tk1 : ℝ) - (tk : ℝ))))).mono'
          ((hξm.mono (ℱ.le tk)).aestronglyMeasurable.mul hint_in.aestronglyMeasurable)
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hion : IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X (min s T) ω) -
                r * (smoothCutoff a₀ b₀ (X (min s T) ω) * φ (X (min s T) ω))) else 0)
            (Ioc tk tk1) nnvolume := by
          refine (integrableOn_const (C := M2) (hs := measure_Ioc_lt_top.ne)).mono'
            ((hm_unc.comp
              (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable)
            ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
          rw [Real.norm_eq_abs]; split_ifs
          · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp_le : Real.exp (-r * (s : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
                s.coe_nonneg)
            exact (mul_le_mul hexp_le (hφ2 _) (abs_nonneg _) zero_le_one).trans (one_mul M2).le
          · rw [abs_zero]; exact hM2
        have hb2 : |∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
              Real.exp (-r * (s : ℝ)) *
                (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X s ω) -
                  r * (smoothCutoff a₀ b₀ (X s ω) * φ (X s ω))) else 0) ∂nnvolume| ≤
            M2 * ((tk1 : ℝ) - (tk : ℝ)) := by
          have heq_min : ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X (min s T) ω) -
                    r * (smoothCutoff a₀ b₀ (X (min s T) ω) * φ (X (min s T) ω))) else 0)
                ∂nnvolume =
              ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X s ω) -
                    r * (smoothCutoff a₀ b₀ (X s ω) * φ (X s ω))) else 0) ∂nnvolume :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
              rw [min_eq_left (hs.2.trans htk1_le_T)]
          rw [← heq_min]
          calc |∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X (min s T) ω) -
                    r * (smoothCutoff a₀ b₀ (X (min s T) ω) * φ (X (min s T) ω))) else 0)
                ∂nnvolume|
              ≤ ∫ s in Ioc tk tk1, |if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X (min s T) ω) -
                    r * (smoothCutoff a₀ b₀ (X (min s T) ω) * φ (X (min s T) ω))) else 0|
                ∂nnvolume :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _ in Ioc tk tk1, M2 ∂nnvolume := by
                refine setIntegral_mono_on hion.abs
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                  fun s _ ↦ ?_
                split_ifs
                · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  have hexp_le : Real.exp (-r * (s : ℝ)) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
                      s.coe_nonneg)
                  exact (mul_le_mul hexp_le (hφ2 _) (abs_nonneg _) zero_le_one).trans
                    (one_mul M2).le
                · rw [abs_zero]; exact hM2
            _ = M2 * ((tk1 : ℝ) - (tk : ℝ)) := by
                rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, smul_eq_mul, mul_comm,
                  ENNReal.coe_toReal, NNReal.coe_sub htk_le_tk1]
        exact mul_le_mul (hξb ω) hb2 (abs_nonneg _) hCξ
      have hi1 := hterm_int ξ1 1 M12 φ1 hφ1_cd hM12 hψ12 hξ1_m hξ1_bdd
      have hi2 := hterm_int ξ2 1 M22 φ2 hφ2_cd hM22 hψ22 hξ2_m hξ2_bdd
      have hi3 := hterm_int ξ3 C3 M32 φ3 hφ3_cd hM32 hψ32 hξ3_m hξ3_bdd
      have hi4 := hterm_int ξ4 C4 M42 φ4 hφ4_cd hM42 hψ42 hξ4_m hξ4_bdd
      have hi12 : Integrable (fun ω ↦
          (ξ1 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ1 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ1 (X s ω))) else 0) ∂nnvolume) +
          (ξ2 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ2 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ2 (X s ω))) else 0) ∂nnvolume)) P :=
        hi1.add hi2
      have hi123 : Integrable (fun ω ↦
          ((ξ1 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ1 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ1 (X s ω))) else 0) ∂nnvolume) +
          (ξ2 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ2 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ2 (X s ω))) else 0) ∂nnvolume)) +
          (ξ3 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ3 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ3 (X s ω))) else 0) ∂nnvolume)) P :=
        hi12.add hi3
      have hi1234 : Integrable (fun ω ↦
          (((ξ1 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ1 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ1 (X s ω))) else 0) ∂nnvolume) +
          (ξ2 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ2 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ2 (X s ω))) else 0) ∂nnvolume)) +
          (ξ3 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ3 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ3 (X s ω))) else 0) ∂nnvolume)) +
          (ξ4 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ4 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ4 (X s ω))) else 0) ∂nnvolume)) P :=
        hi123.add hi4
      have hae_sum : (fun ω ↦
          (((ξ1 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ1 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ1 (X s ω))) else 0) ∂nnvolume) +
          (ξ2 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ2 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ2 (X s ω))) else 0) ∂nnvolume)) +
          (ξ3 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ3 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ3 (X s ω))) else 0) ∂nnvolume)) +
          (ξ4 ω * ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρk1 ω then
            Real.exp (-r * (s : ℝ)) *
              (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ4 u) (X s ω) -
                r * (smoothCutoff a₀ b₀ (X s ω) * φ4 (X s ω))) else 0) ∂nnvolume)) =ᵐ[P]
          f_gen := by
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        have hion_i : ∀ (M2 : ℝ) (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ 2 φ) (hM2 : 0 ≤ M2)
            (hφ2 : ∀ y, |bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) y -
              r * (smoothCutoff a₀ b₀ y * φ y)| ≤ M2),
            IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρk1 ω then
              Real.exp (-r * (s : ℝ)) *
                (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X s ω) -
                  r * (smoothCutoff a₀ b₀ (X s ω) * φ (X s ω))) else 0)
              (Ioc tk tk1) nnvolume := by
          intro M2 φ hφ_cd hM2 hφ2
          have hset : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρk1 ω} :=
            measurableSet_le WithTop.measurable_coe measurable_const
          have hgen_cont : Continuous (fun y ↦
              bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) y -
                r * (smoothCutoff a₀ b₀ y * φ y)) := by
            have hcd : ContDiff ℝ 2 (fun u ↦ smoothCutoff a₀ b₀ u * φ u) :=
              (smoothCutoff_properties a₀ b₀).1.mul hφ_cd
            have hd1 : Continuous (deriv (fun u ↦ smoothCutoff a₀ b₀ u * φ u)) :=
              (hcd.of_le one_le_two).continuous_deriv le_rfl
            have hd2 : Continuous (deriv (deriv (fun u ↦ smoothCutoff a₀ b₀ u * φ u))) :=
              (hcd.deriv' (n := 1)).continuous_deriv le_rfl
            have heq : (fun y ↦ bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) y -
                r * (smoothCutoff a₀ b₀ y * φ y)) =
                fun y ↦ (r - σ ^ 2 / 2) * deriv (fun u ↦ smoothCutoff a₀ b₀ u * φ u) y +
                  (σ ^ 2 / 2) * deriv (deriv (fun u ↦ smoothCutoff a₀ b₀ u * φ u)) y -
                  r * (smoothCutoff a₀ b₀ y * φ y) := by
              ext y; rw [bsGenerator_def]
            rw [heq]
            exact ((continuous_const.mul hd1).add (continuous_const.mul hd2)).sub
              (continuous_const.mul hcd.continuous)
          have hm : Measurable (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρk1 ω then
              Real.exp (-r * (s : ℝ)) *
                (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ u) (X s ω) -
                  r * (smoothCutoff a₀ b₀ (X s ω) * φ (X s ω))) else 0) :=
            Measurable.ite hset
              ((Real.measurable_exp.comp
                (measurable_const.mul
                  (continuous_subtype_val : Continuous (fun s : ℝ≥0 ↦ (s : ℝ))).measurable)).mul
                (hgen_cont.measurable.comp (hX_cont ω).measurable))
              measurable_const
          refine (integrableOn_const (C := M2) (hs := measure_Ioc_lt_top.ne)).mono'
            hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
          rw [Real.norm_eq_abs]; split_ifs
          · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp_le : Real.exp (-r * (s : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
                s.coe_nonneg)
            exact (mul_le_mul hexp_le (hφ2 _) (abs_nonneg _) zero_le_one).trans (one_mul M2).le
          · rw [abs_zero]; exact hM2
        have hio1 := hion_i M12 φ1 hφ1_cd hM12 hψ12
        have hio2 := hion_i M22 φ2 hφ2_cd hM22 hψ22
        have hio3 := hion_i M32 φ3 hφ3_cd hM32 hψ32
        have hio4 := hion_i M42 φ4 hφ4_cd hM42 hψ42
        have h_eq_gen : ∫ s in Ioc tk tk1,
            (((ξ1 ω * if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ1 u) (X s ω) -
                    r * (smoothCutoff a₀ b₀ (X s ω) * φ1 (X s ω))) else 0) +
              (ξ2 ω * if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ2 u) (X s ω) -
                    r * (smoothCutoff a₀ b₀ (X s ω) * φ2 (X s ω))) else 0)) +
              (ξ3 ω * if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ3 u) (X s ω) -
                    r * (smoothCutoff a₀ b₀ (X s ω) * φ3 (X s ω))) else 0)) +
              (ξ4 ω * if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ4 u) (X s ω) -
                    r * (smoothCutoff a₀ b₀ (X s ω) * φ4 (X s ω))) else 0) ∂nnvolume =
            f_gen ω := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hs_le_tk1 : (s : WithTop ℝ≥0) ≤ (tk1 : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hs.2
          have hiff : (s : WithTop ℝ≥0) ≤ ρk1 ω ↔ (s : WithTop ℝ≥0) ≤ ρ ω := by
            dsimp only [ρk1]; exact ⟨fun h ↦ h.trans (min_le_left _ _), fun h ↦ le_min h hs_le_tk1⟩
          by_cases hs_ρ : (s : WithTop ℝ≥0) ≤ ρ ω
          · have hs_ρ1 : (s : WithTop ℝ≥0) ≤ ρk1 ω := hiff.mpr hs_ρ
            simp only [hs_ρ1, hs_ρ, ite_true]
            have hgd := hgen_decomp (X s ω) (hbox_le hB0 hs_ρ).1 (mk ω)
            dsimp only [ξ1, ξ2, ξ3, ξ4]
            rw [hgd]
            ring
          · have hs_nρ1 : ¬(s : WithTop ℝ≥0) ≤ ρk1 ω := fun h ↦ hs_ρ (hiff.mp h)
            simp only [hs_nρ1, hs_ρ, ite_false, mul_zero, add_zero]
        have hi_1 := hio1.const_mul (ξ1 ω)
        have hi_2 := hio2.const_mul (ξ2 ω)
        have hi_3 := hio3.const_mul (ξ3 ω)
        have hi_4 := hio4.const_mul (ξ4 ω)
        have hi_12 : IntegrableOn (fun s : ℝ≥0 ↦
            (ξ1 ω * if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ1 u) (X s ω) -
                    r * (smoothCutoff a₀ b₀ (X s ω) * φ1 (X s ω))) else 0) +
              (ξ2 ω * if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ2 u) (X s ω) -
                    r * (smoothCutoff a₀ b₀ (X s ω) * φ2 (X s ω))) else 0))
            (Ioc tk tk1) nnvolume := hi_1.add hi_2
        have hi_123 : IntegrableOn (fun s : ℝ≥0 ↦
            ((ξ1 ω * if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ1 u) (X s ω) -
                    r * (smoothCutoff a₀ b₀ (X s ω) * φ1 (X s ω))) else 0) +
              (ξ2 ω * if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ2 u) (X s ω) -
                    r * (smoothCutoff a₀ b₀ (X s ω) * φ2 (X s ω))) else 0)) +
              (ξ3 ω * if (s : WithTop ℝ≥0) ≤ ρk1 ω then
                Real.exp (-r * (s : ℝ)) *
                  (bsGenerator r σ (fun u ↦ smoothCutoff a₀ b₀ u * φ3 u) (X s ω) -
                    r * (smoothCutoff a₀ b₀ (X s ω) * φ3 (X s ω))) else 0))
            (Ioc tk tk1) nnvolume := hi_12.add hi_3
        rw [← h_eq_gen, integral_add hi_123 hi_4, integral_add hi_12 hi_3, integral_add hi_1 hi_2]
        simp only [integral_const_mul]
      refine ⟨?_, hi1234.congr hae_sum⟩
      rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_add hi123 hi4]
      exact integral_congr_ae hae_sum
    refine ⟨?_, hlin_rhs.2⟩
    rw [hlin_lhs, hito1, hito2, hito3, hito4, hlin_rhs.1]
  have hx_step_eq : ∫ ω, G ω ∂P - ∫ ω, stoppedValueReal Fε ρk ω ∂P = ∫ ω, f_gen ω ∂P := hx_step.1
  have hf_gen_int : Integrable f_gen P := hx_step.2
  let f_ind : Ω → ℝ := fun ω ↦ ∫ s in Ioc tk tk1,
    (if (s : WithTop ℝ≥0) ≤ ρ ω then
      Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω)
    else 0) ∂nnvolume
  have hf_ind_int : Integrable f_ind P := by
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
        Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X (min p.1 T) p.2) else 0) :=
      Measurable.ite hset_p
        (measurable_const.mul ((measurable_const.indicator measurableSet_Ioo).comp hXT_meas))
        measurable_const
    have hae_find : (fun ω ↦ ∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρ ω then
        Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X (min s T) ω)
        else 0) ∂nnvolume) =ᵐ[P] f_ind :=
      Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [min_eq_left (hs.2.trans htk1_le_T)]
    refine ((integrable_const (Cgen * ((tk1 : ℝ) - (tk : ℝ)))).mono'
      hm_unc.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)).congr hae_find
    rw [Real.norm_eq_abs]
    have hion : IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then
        Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X (min s T) ω) else 0)
        (Ioc tk tk1) nnvolume := by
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
    calc |∫ s in Ioc tk tk1, _ ∂nnvolume|
        ≤ ∫ s in Ioc tk tk1, |_| ∂nnvolume := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc tk tk1, Cgen ∂nnvolume := by
          refine setIntegral_mono_on hion.abs
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s _ ↦ ?_
          split_ifs
          · rw [abs_mul, abs_of_nonneg hCgen_nn]
            by_cases hx : X (min s T) ω ∈ Ioo (a - ε) (a + ε)
            · rw [indicator_of_mem hx]; norm_num
            · rw [indicator_of_notMem hx]; norm_num [hCgen_nn]
          · rw [abs_zero]; exact hCgen_nn
      _ = Cgen * ((tk1 : ℝ) - (tk : ℝ)) := by
          rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, smul_eq_mul, mul_comm,
            ENNReal.coe_toReal, NNReal.coe_sub htk_le_tk1]
  have hion1_of_B0 : ∀ {ω : Ω}, B 0 ω = 0 →
      IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then
        Real.exp (-r * (s : ℝ)) *
          (bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω)) (X s ω) -
            r * smoothPasteMoll r σ K c ε (X s ω) (mk ω)) else 0)
        (Ioc tk tk1) nnvolume := by
    intro ω hB0
    have hset : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ ω} :=
      measurableSet_le WithTop.measurable_coe measurable_const
    have hgen_cont : Continuous (fun y ↦
        bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω)) y -
          r * smoothPasteMoll r σ K c ε y (mk ω)) := by
      have hcd := hΨ_cd (mk ω)
      have hd1 : Continuous (deriv (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω))) :=
        (hcd.of_le one_le_two).continuous_deriv le_rfl
      have hd2 : Continuous (deriv (deriv (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω)))) :=
        (hcd.deriv' (n := 1)).continuous_deriv le_rfl
      have heq : (fun y ↦ bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω)) y -
          r * smoothPasteMoll r σ K c ε y (mk ω)) =
          fun y ↦ (r - σ ^ 2 / 2) * deriv (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω)) y +
            (σ ^ 2 / 2) * deriv (deriv (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω))) y -
            r * smoothPasteMoll r σ K c ε y (mk ω) := by
        ext y; rw [bsGenerator_def]
      rw [heq]; fun_prop
    have hm : Measurable (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then
        Real.exp (-r * (s : ℝ)) *
          (bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω)) (X s ω) -
            r * smoothPasteMoll r σ K c ε (X s ω) (mk ω)) else 0) :=
      Measurable.ite hset
        ((Real.measurable_exp.comp (measurable_const.mul continuous_subtype_val.measurable)).mul
          (hgen_cont.measurable.comp (hX_cont ω).measurable))
        measurable_const
    refine (integrableOn_const (C := Cgen) (hs := measure_Ioc_lt_top.ne)).mono'
      hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
    rw [Real.norm_eq_abs]; split_ifs with hsp
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-r * (s : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) s.coe_nonneg)
      have hb_abs := hgen_bdd (X s ω) (hbox_le hB0 hsp).1 (mk ω) (hclamp_mem _)
      exact (mul_le_mul hexp_le hb_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul Cgen)
    · rw [abs_zero]; exact hCgen_nn
  have hion2 : ∀ ω, IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then
      Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) else 0)
      (Ioc tk tk1) nnvolume := by
    intro ω
    have hset : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ ω} :=
      measurableSet_le WithTop.measurable_coe measurable_const
    have hm : Measurable (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then
        Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) else 0) :=
      Measurable.ite hset
        (measurable_const.mul ((measurable_const.indicator measurableSet_Ioo).comp
          (hX_cont ω).measurable))
        measurable_const
    refine (integrableOn_const (C := Cgen) (hs := measure_Ioc_lt_top.ne)).mono'
      hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
    rw [Real.norm_eq_abs]; split_ifs
    · rw [abs_mul, abs_of_nonneg hCgen_nn]
      by_cases hx : X s ω ∈ Ioo (a - ε) (a + ε)
      · rw [indicator_of_mem hx]; norm_num
      · rw [indicator_of_notMem hx]; norm_num [hCgen_nn]
    · rw [abs_zero]; exact hCgen_nn
  have hf_gen_le : ∫ ω, f_gen ω ∂P ≤ ∫ ω, f_ind ω ∂P := by
    refine integral_mono_ae hf_gen_int hf_ind_int ?_
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
    refine setIntegral_mono_on (hion1_of_B0 hB0) (hion2 ω) measurableSet_Ioc fun s _ ↦ ?_
    split_ifs with hsp
    · have hexp_pos : 0 < Real.exp (-r * (s : ℝ)) := Real.exp_pos _
      have hexp_le : Real.exp (-r * (s : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) s.coe_nonneg)
      have hup : bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω)) (X s ω) -
          r * smoothPasteMoll r σ K c ε (X s ω) (mk ω) ≤
          Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) := by
        have h1 := hgen_up (X s ω) (mk ω); dsimp only [a] at h1 ⊢
        by_cases hx : X s ω ∈ Ioo (optimalBarrier r σ K c - ε) (optimalBarrier r σ K c + ε)
        · simp only [indicator_of_mem hx, mul_one] at h1 ⊢; exact h1
        · simp only [indicator_of_notMem hx, mul_zero] at h1 ⊢; exact h1
      have hrhs_nn : 0 ≤
          Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) := by
        by_cases hx : X s ω ∈ Ioo (a - ε) (a + ε)
        · simp [indicator_of_mem hx, hCgen_nn]
        · simp [indicator_of_notMem hx]
      calc Real.exp (-r * (s : ℝ)) *
            (bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω)) (X s ω) -
              r * smoothPasteMoll r σ K c ε (X s ω) (mk ω))
          ≤ Real.exp (-r * (s : ℝ)) *
            (Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω)) :=
            mul_le_mul_of_nonneg_left hup hexp_pos.le
        _ ≤ 1 * (Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω)) :=
            mul_le_mul_of_nonneg_right hexp_le hrhs_nn
        _ = Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) := one_mul _
    · exact le_rfl
  have hf_gen_ge : (∀ {ω}, B 0 ω = 0 → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω → a ≤ X t ω) →
      -∫ ω, f_ind ω ∂P ≤ ∫ ω, f_gen ω ∂P := by
    intro hX_ge_a
    rw [← integral_neg]
    refine integral_mono_ae hf_ind_int.neg hf_gen_int ?_
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
    rw [← integral_neg]
    refine setIntegral_mono_on (hion2 ω).neg (hion1_of_B0 hB0) measurableSet_Ioc fun s _ ↦ ?_
    split_ifs with hsp
    · have hexp_pos : 0 < Real.exp (-r * (s : ℝ)) := Real.exp_pos _
      have hexp_le : Real.exp (-r * (s : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) s.coe_nonneg)
      have hlo : -(Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω)) ≤
          bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω)) (X s ω) -
            r * smoothPasteMoll r σ K c ε (X s ω) (mk ω) := by
        have h1 := hgen_lo (X s ω) (hX_ge_a hB0 s hsp) (mk ω); dsimp only [a] at h1 ⊢
        by_cases hx : X s ω ∈ Ioo (optimalBarrier r σ K c - ε) (optimalBarrier r σ K c + ε)
        · simp only [indicator_of_mem hx, mul_one] at h1 ⊢; exact h1
        · simp only [indicator_of_notMem hx, mul_zero, neg_zero] at h1 ⊢; exact h1
      have hrhs_nn : 0 ≤
          Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω) := by
        by_cases hx : X s ω ∈ Ioo (a - ε) (a + ε)
        · simp [indicator_of_mem hx, hCgen_nn]
        · simp [indicator_of_notMem hx]
      calc -(Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω))
          = 1 * (-(Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω))) :=
            by ring
        _ ≤ Real.exp (-r * (s : ℝ)) *
            (-(Cgen * (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (X s ω))) := by
            nlinarith
        _ ≤ Real.exp (-r * (s : ℝ)) *
            (bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u (mk ω)) (X s ω) -
              r * smoothPasteMoll r σ K c ε (X s ω) (mk ω)) :=
            mul_le_mul_of_nonneg_left hlo hexp_pos.le
    · simp
  -- Running-maximum reflection step: bound `∫ stoppedValueReal Fε ρk1 - ∫ G`
  let ΔM : Ω → ℝ := fun ω ↦ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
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
    refine (integrable_const ((b₀ - a₀) * (b₀ - a₀))).mono'
      (hm_mod.mul (hm1.sub hm0)).aestronglyMeasurable ?_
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
    obtain ⟨_, hMu1⟩ := hbox_le hB0 hu1_le_ρ
    obtain ⟨_, hMu0⟩ := hbox_le hB0 hu0_le_ρ
    have hmod_nn : 0 ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) :=
      pathModulus_nonneg _ (hXstop_cont ω) T (by positivity)
    have hmod_le := hmod_le_ba hB0 T (by positivity : 0 ≤ (T : ℝ) / (N : ℝ))
    have hM_diff_le : |M (ρk1 ω).untopA ω - M (ρk ω).untopA ω| ≤ b₀ - a₀ := by
      rw [abs_le]; constructor <;> linarith [hMu1.1, hMu1.2, hMu0.1, hMu0.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hmod_nn]
    exact mul_le_mul hmod_le hM_diff_le (abs_nonneg _) (by linarith)
  have hM_step_ae : ∀ᵐ ω ∂P, |stoppedValueReal Fε ρk1 ω - G ω| ≤ 2 * L₁ * ΔM ω := by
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
    obtain ⟨hXu1, hMu1⟩ := hbox_le hB0 hu1_le_ρ
    obtain ⟨_, hMu0⟩ := hbox_le hB0 hu0_le_ρ
    have hMu0_le_Mu1 : M u0 ω ≤ M u1 ω := by
      simp only [M, runningMaxLogPrice_apply, max_le_iff]
      refine ⟨le_max_left _ _, ?_⟩
      obtain ⟨w, hw, hw_eq⟩ := exists_mem_Icc_eq_processRunningMax (hX_cont ω) u0
      rw [← hw_eq]
      exact (le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨hw.1, hw.2.trans hu0_le_u1⟩).trans
        (le_max_right _ _)
    have hmod_nn : 0 ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) :=
      pathModulus_nonneg _ (hXstop_cont ω) T (by positivity)
    have hdiff_eq : stoppedValueReal Fε ρk1 ω - G ω =
        Real.exp (-r * (u1 : ℝ)) *
          (smoothPasteMoll r σ K c ε (X u1 ω) (M u1 ω) -
           smoothPasteMoll r σ K c ε (X u1 ω) (M u0 ω)) := by
      rw [stoppedValueReal_coe Fε ρk1 hρk1_coe]
      dsimp only [Fε, G, u1, u0, mk]
      rw [hclamp_eq hMu0, ← mul_sub]
    rw [hdiff_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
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
        have hxbar_le : xbar ≤ M u0 ω := by
          dsimp only [M]; rw [runningMaxLogPrice_apply]; exact le_max_left _ _
        exact lt_of_le_of_lt hxbar_le hMlt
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
          exact (le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨hv.1, hle'⟩).trans (le_max_right _ _)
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
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun m' ↦ smoothPasteMoll r σ K c ε (X u1 ω) m')
        (f' := fun m' ↦ deriv (fun m'' ↦ smoothPasteMoll r σ K c ε (X u1 ω) m'') m')
        (s := Icc (M u0 ω) (M u1 ω))
        (C := L₁ * (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ))))
        (fun m' _ ↦
          (differentiable_smoothPasteMoll_xbar hr hσ hK hc ε
            (X u1 ω) m').hasDerivAt.hasDerivWithinAt)
        (fun m' hm' ↦ by
          rw [Real.norm_eq_abs]
          have hm'_ab : m' ∈ Icc a₀ b₀ := ⟨hMu0.1.trans hm'.1, hm'.2.trans hMu1.2⟩
          have hdist : |X u1 ω - m'| ≤ 2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) := by
            rw [abs_le]; constructor
            · linarith [hm'.2, (abs_le.mp hmod1).1]
            · linarith [hm'.1, (abs_le.mp hmod1).2]
          exact (hm_lip (X u1 ω) hXu1 m' hm'_ab).trans
            (mul_le_mul_of_nonneg_left hdist hL₁_nn))
        (convex_Icc _ _) ⟨le_rfl, hMu0_le_Mu1⟩ ⟨hMu0_le_Mu1, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hMu0_le_Mu1)] at hmvt
      have hexp_le : Real.exp (-r * (u1 : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) u1.coe_nonneg)
      calc Real.exp (-r * (u1 : ℝ)) *
            |smoothPasteMoll r σ K c ε (X u1 ω) (M u1 ω) -
              smoothPasteMoll r σ K c ε (X u1 ω) (M u0 ω)|
          ≤ 1 * (L₁ * (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ))) *
              (M u1 ω - M u0 ω)) :=
            mul_le_mul hexp_le hmvt (abs_nonneg _) zero_le_one
        _ = 2 * L₁ * ΔM ω := by dsimp only [ΔM, u1, u0]; ring
  have hM_step_int : |∫ ω, stoppedValueReal Fε ρk1 ω ∂P - ∫ ω, G ω ∂P| ≤
      2 * L₁ * ∫ ω, ΔM ω ∂P := by
    rw [← integral_sub (hstop_int ρk1 hρk1_st hρk1_le_minT) hG_int]
    calc |∫ ω, (stoppedValueReal Fε ρk1 ω - G ω) ∂P|
        ≤ ∫ ω, |stoppedValueReal Fε ρk1 ω - G ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, 2 * L₁ * ΔM ω ∂P :=
          integral_mono_ae ((hstop_int ρk1 hρk1_st hρk1_le_minT).sub hG_int).abs
            (hΔM_int.const_mul _) hM_step_ae
      _ = 2 * L₁ * ∫ ω, ΔM ω ∂P := integral_const_mul _ _
  have hM_abs := abs_le.mp hM_step_int
  refine ⟨?_, fun hX_ge_a ↦ ?_⟩
  · calc ∫ ω, stoppedValueReal Fε ρk1 ω ∂P - ∫ ω, stoppedValueReal Fε ρk ω ∂P
        = (∫ ω, stoppedValueReal Fε ρk1 ω ∂P - ∫ ω, G ω ∂P) +
          (∫ ω, G ω ∂P - ∫ ω, stoppedValueReal Fε ρk ω ∂P) := by ring
      _ ≤ ∫ ω, f_ind ω ∂P + 2 * L₁ * ∫ ω, ΔM ω ∂P := by
          rw [hx_step_eq, add_comm]; exact add_le_add hf_gen_le hM_abs.2
  · calc -∫ ω, f_ind ω ∂P - 2 * L₁ * ∫ ω, ΔM ω ∂P
        = -(2 * L₁ * ∫ ω, ΔM ω ∂P) + -∫ ω, f_ind ω ∂P := by ring
      _ ≤ (∫ ω, stoppedValueReal Fε ρk1 ω ∂P - ∫ ω, G ω ∂P) +
          (∫ ω, G ω ∂P - ∫ ω, stoppedValueReal Fε ρk ω ∂P) := by
          rw [hx_step_eq]; exact add_le_add hM_abs.1 (hf_gen_ge hX_ge_a)
      _ = ∫ ω, stoppedValueReal Fε ρk1 ω ∂P - ∫ ω, stoppedValueReal Fε ρk ω ∂P := by ring

end HJBVerificationStep

end Papers.arxiv_2509_00999
