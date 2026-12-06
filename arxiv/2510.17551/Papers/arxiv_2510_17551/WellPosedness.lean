module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.GasPruning

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Existence and Exact Pure Gas Recovery

Section 3.4 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `noHoldTrajectory`, `noHoldProfile`: explicit no-hold maximum-rate ascent baseline profile.
* `exists_relaxedScalarOptimal`, `exists_pureScalarOptimal`: existence of relaxed and minimum-inert
  finite-switch pure optimal profiles for `(P_λ)` (`0 ≤ λ`) (`lem:existence`).
* `exists_relaxedCappedOptimal`, `exists_pureCappedOptimal`, `exists_pureCappedOptimal_of_relaxed`:
  existence of relaxed and minimum-inert finite-switch pure optimal profiles for feasible `(P_cap)`
  with exact risk cap preservation (`lem:existence`).

## Source correspondence

* `main.tex`: Section 3.4 (`lem:existence`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

section
variable {G : Type*} (m : DecompressionModel G)

private lemma ambientPressure_val (z : ℝ) : m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma inspiredInert_val (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl
private lemma isFeasibleGas_iff (z : ℝ) (g : G) : m.IsFeasibleGas z g ↔
    m.pMin ≤ m.ppO2 g z ∧ m.ppO2 g z ≤ m.pMax ∧ m.endDepth g z ≤ m.endMax := Iff.rfl
private lemma tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) : tissueCoord k p0 q t =
    Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

private lemma inspiredInert_lip (g : G) (z₁ z₂ : ℝ) :
    |m.inspiredInert g z₁ - m.inspiredInert g z₂| ≤ m.gamma * |z₁ - z₂| := by
  rw [inspiredInert_val m, inspiredInert_val m, ← mul_sub, abs_mul,
    abs_of_nonneg (m.inertFrac_nonneg g), ambientPressure_val m, ambientPressure_val m,
    show m.pSurf + m.gamma * z₁ - m.w - (m.pSurf + m.gamma * z₂ - m.w) =
      m.gamma * (z₁ - z₂) by ring, abs_mul, abs_of_pos m.hgamma]
  exact mul_le_of_le_one_left (mul_nonneg m.hgamma.le (abs_nonneg _)) (m.inertFrac_le_one g)

/-! ## No-Hold Ascent Baseline -/

/-- Explicit no-hold maximum-rate ascent depth trajectory `z(t) = z_start - ż_max * t`. -/
@[expose] noncomputable def noHoldTrajectory : DepthTrajectory m 0 :=
  have hd_lin : ∀ t, HasDerivAt (fun s => m.zStart - m.zDotMax * s) (-m.zDotMax) t := fun t => by
    convert (hasDerivAt_const t m.zStart).sub ((hasDerivAt_id' t).const_mul m.zDotMax) using 1
    ring
  { horizon := m.zStart / m.zDotMax, hhorizon := div_nonneg m.hzStart.1 m.hzDotMax.le,
    z := fun t => m.zStart - m.zDotMax * t,
    hz_ac := (LipschitzWith.of_dist_le_mul (K := m.zDotMax.toNNReal) fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le]
      simpa only [show m.zStart - m.zDotMax * x - (m.zStart - m.zDotMax * y) =
        -m.zDotMax * (x - y) by ring, abs_mul, abs_neg, abs_of_pos m.hzDotMax] using le_rfl
      ).lipschitzOnWith.absolutelyContinuousOnInterval,
    hz_range := fun t ht => ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2
      m.hzDotMax.le).trans_eq (mul_div_cancel₀ _ m.hzDotMax.ne')),
      (sub_le_self _ (mul_nonneg m.hzDotMax.le ht.1)).trans m.hzStart.2⟩,
    hz_start := by ring, hz_end := by rw [mul_div_cancel₀ _ m.hzDotMax.ne', sub_self],
    hz_first_hit := fun t ht => sub_pos.mpr
      ((mul_lt_mul_of_pos_left ht.2 m.hzDotMax).trans_eq (mul_div_cancel₀ _ m.hzDotMax.ne')),
    hz_rate := Eventually.of_forall fun t => ⟨(hd_lin t).deriv.symm ▸ hd_lin t,
      by rw [(hd_lin t).deriv]; exact ⟨le_rfl, neg_nonpos.mpr m.hzDotMax.le⟩⟩,
    hz_exit := Eventually.of_forall fun t _ _ => (hd_lin t).deriv }

/-- Horizon of the no-hold ascent trajectory equals `z_start / ż_max`. -/
theorem noHoldTrajectory_horizon : (noHoldTrajectory m).horizon = m.zStart / m.zDotMax := rfl

/-- Explicit feasible pure-gas no-hold ascent baseline profile (`lem:existence`). -/
@[expose] noncomputable def noHoldProfile [Finite G] [MeasurableSpace G] : PureProfile m :=
  let hsel := exists_measurable_gas_selection m (T := (noHoldTrajectory m).horizon)
    (clampedPath_measurable (noHoldTrajectory m)) (fun t _ => clampedPath_range _ t)
  { toDepthTrajectory := noHoldTrajectory m, g := hsel.choose, hg_meas := hsel.choose_spec.1,
    hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      have h := hsel.choose_spec.2 t ht; rwa [clampedPath_eq_on (noHoldTrajectory m) ht] at h }

/-- Horizon of the no-hold pure ascent profile equals `z_start / ż_max`. -/
theorem noHoldProfile_horizon [Finite G] [MeasurableSpace G] :
    (noHoldProfile m).horizon = m.zStart / m.zDotMax := rfl

end

/-! ## Terminal Rule Closedness and Trajectory Compactness -/

section
variable {G : Type*} {m : DecompressionModel G}

private lemma clampedPath_val {u : ℝ} (q : DepthTrajectory m u) (t : ℝ) :
    clampedPath q t = q.z (max 0 (min t q.horizon)) := rfl

private lemma depthTrajectory_integral_deriv_eq (q : DepthTrajectory m 0) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc 0 q.horizon) (ht₂ : t₂ ∈ Set.Icc 0 q.horizon) (ht : t₁ ≤ t₂) :
    ∫ s in t₁..t₂, deriv q.z s = q.z t₂ - q.z t₁ :=
  (q.hz_ac.mono (Set.uIcc_of_le ht ▸ Set.uIcc_of_le q.hhorizon ▸
    Set.Icc_subset_Icc ht₁.1 ht₂.2)).integral_eq_sub_of_ae_hasDerivAt
    (by filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp q.hz_rate] with s hs hm
        exact (hs (Set.Icc_subset_Icc ht₁.1 ht₂.2 (Set.uIcc_of_le ht ▸ Set.uIoc_subset_uIcc hm))).1)

private lemma depthTrajectory_exit_affine (q : DepthTrajectory m 0) {t : ℝ}
    (ht : t ∈ Set.Icc 0 q.horizon) (hz : q.z t < m.zExit) :
    (∀ s ∈ Set.Icc t q.horizon, q.z s = q.z t - m.zDotMax * (s - t)) ∧
      q.horizon = t + q.z t / m.zDotMax := by
  have hne : ∀ᵐ u : ℝ, u ≠ q.horizon := by simp [ae_iff, measure_singleton]
  have hdrv : ∀ᵐ u ∂volume.restrict (Set.Icc t q.horizon), deriv q.z u = -m.zDotMax := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp q.hz_exit, hne] with u hu hne_u hum
    have hu_Icc : u ∈ Set.Icc 0 q.horizon := ⟨ht.1.trans hum.1, hum.2⟩
    exact hu hu_Icc (q.hz_first_hit u ⟨hu_Icc.1, lt_of_le_of_ne hum.2 hne_u⟩)
      ((q.z_antitoneOn ht hu_Icc hum.1).trans_lt hz)
  have haff : ∀ s ∈ Set.Icc t q.horizon, q.z s = q.z t - m.zDotMax * (s - t) := fun s hs => by
    have hcon : ∫ u in t..s, deriv q.z u = ∫ _ in t..s, (-m.zDotMax) :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdrv] with u hu hu_uoc
        exact hu ((Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2))
          (Set.uIoc_of_le hs.1 ▸ hu_uoc)))
    rw [depthTrajectory_integral_deriv_eq q ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1,
      intervalIntegral.integral_const, smul_eq_mul] at hcon; linarith
  have h0 := haff q.horizon ⟨ht.2, le_rfl⟩; rw [q.hz_end] at h0
  have hdiv : q.horizon - t = q.z t / m.zDotMax := (eq_div_iff m.hzDotMax.ne').mpr (by linarith)
  exact ⟨haff, by linarith⟩

private lemma exists_subseq_depthTrajectory_limit (hzS : 0 < m.zStart)
    (p : ℕ → DepthTrajectory m 0) {T_bar : ℝ} (hp_le : ∀ k, (p k).horizon ≤ T_bar) :
    ∃ (ψ : ℕ → ℕ) (zStar : DepthTrajectory m 0),
      StrictMono ψ ∧ zStar.horizon ≤ T_bar ∧ ContinuousOn zStar.z (Set.Icc 0 T_bar) ∧
      (∀ t ∈ Set.Icc 0 T_bar, zStar.z t ∈ Set.Icc 0 m.zMax) ∧
      Tendsto (fun r => (p (ψ r)).horizon) atTop (𝓝 zStar.horizon) ∧
      TendstoUniformlyOn (fun r => clampedPath (p (ψ r))) zStar.z atTop (Set.Icc 0 T_bar) := by
  have hT_lo : 0 < m.zStart / m.zDotMax := div_pos hzS m.hzDotMax
  have hT_mem : ∀ k, (p k).horizon ∈ Set.Icc (m.zStart / m.zDotMax) T_bar := fun k =>
    ⟨(p k).horizon_ge_transit m.hzDotMax.le, hp_le k⟩
  have hTbar_pos : 0 < T_bar := hT_lo.trans_le ((hT_mem 0).1.trans (hT_mem 0).2)
  obtain ⟨TStar, hTStar_mem, ψ₁, hψ₁_mono, hψ₁_tend⟩ := isCompact_Icc.isSeqCompact hT_mem
  let u : ℕ → ℝ → (Fin 1 → ℝ) := fun j t _ =>
    if t ≤ (p (ψ₁ j)).horizon then max (-m.zDotMax) (min 0 (deriv (p (ψ₁ j)).z t)) else 0
  have hu_meas : ∀ j, AEStronglyMeasurable (u j) (volume.restrict (Set.Icc 0 T_bar)) := fun j =>
    (measurable_pi_iff.mpr fun _ => Measurable.ite measurableSet_Iic
      (measurable_const.max (measurable_const.min (measurable_deriv _)))
      measurable_const).aestronglyMeasurable
  have hu_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T_bar),
      u j t ∈ Set.pi Set.univ fun _ => Set.Icc (-m.zDotMax) 0 := fun j =>
    Eventually.of_forall fun t _ _ => by
      dsimp only [u]; split_ifs
      · exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr m.hzDotMax.le) (min_le_left _ _)⟩
      · exact ⟨neg_nonpos.mpr m.hzDotMax.le, le_rfl⟩
  have hy_eq : ∀ j, ∀ t ∈ Set.Icc 0 T_bar, clampedPath (p (ψ₁ j)) t =
      clampedPath (p (ψ₁ j)) 0 +
        ∫ s in (0 : ℝ)..t, ((0 : ℝ) + ∑ k : Fin 1, u j s k • (1 : ℝ)) := fun j t ht => by
    let q := p (ψ₁ j)
    have hy0 : clampedPath q 0 = q.z 0 := clampedPath_eq_on q (Set.left_mem_Icc.mpr q.hhorizon)
    have hint : IntervalIntegrable (fun s => u j s 0) volume 0 t :=
      intervalIntegrable_iff.mpr <| Set.uIoc_of_le ht.1 ▸ MeasureTheory.Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := m.zDotMax))
        ((continuous_apply (0 : Fin 1)).comp_aestronglyMeasurable (hu_meas j) |>.mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
            le_rfl)) (Eventually.of_forall fun s => by
          dsimp only [u]; split_ifs
          · rw [Real.norm_eq_abs, abs_le]
            exact ⟨le_max_left _ _, (max_le (neg_nonpos.mpr m.hzDotMax.le)
              (min_le_left _ _)).trans m.hzDotMax.le⟩
          · simp [m.hzDotMax.le])
    have hu_congr : ∀ a b, 0 ≤ a → a ≤ b → b ≤ q.horizon →
        ∫ s in a..b, u j s 0 = q.z b - q.z a := fun a b ha hab hb => by
      rw [← depthTrajectory_integral_deriv_eq q ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp q.hz_rate] with s hs hsu
      have hsm := Set.Icc_subset_Icc ha hb (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hab ▸ hsu))
      have hrate := (hs hsm).2; dsimp only [u]; split_ifs with h
      · rw [min_eq_right hrate.2, max_eq_right hrate.1]
      · exact absurd hsm.2 h
    simp only [zero_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
      mul_one]
    rcases le_or_gt t q.horizon with hle | hgt
    · rw [hy0, hu_congr 0 t le_rfl ht.1 hle, clampedPath_eq_on q ⟨ht.1, hle⟩]; ring
    · have h1 := hint.mono_set (Set.uIcc_of_le ht.1 ▸ Set.uIcc_of_le q.hhorizon ▸
        Set.Icc_subset_Icc_right hgt.le)
      have h2 := hint.mono_set (Set.uIcc_of_le ht.1 ▸ Set.uIcc_of_le hgt.le ▸
        Set.Icc_subset_Icc_left q.hhorizon)
      have hzero : ∫ s in q.horizon..t, u j s 0 = 0 :=
        (intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => by
          rw [Set.uIoc_of_le hgt.le] at hs; dsimp only [u]
          split_ifs with h
          · exact absurd h (not_le.mpr hs.1)
          · rfl)).trans
          intervalIntegral.integral_zero
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        hu_congr 0 q.horizon le_rfl q.hhorizon le_rfl, hzero, add_zero, hy0, q.hz_end,
        show clampedPath q t = q.z q.horizon by
          rw [clampedPath_val, min_eq_right hgt.le, max_eq_right q.hhorizon], q.hz_end]; ring
  obtain ⟨ψ₂, z_lim, u_lim, hψ₂_mono, hu_lim_m, hu_U, hz_ac_bar, hz_unif, hz_sol⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hTbar_pos
      (isCompact_univ_pi fun _ => isCompact_Icc) (convex_pi fun _ _ => convex_Icc (-m.zDotMax) 0)
      continuous_const (fun _ => continuous_const) hu_meas hu_mem
      ⟨m.zMax, fun j t _ => by
        have hr := clampedPath_range (p (ψ₁ j)) t; rw [Real.norm_of_nonneg hr.1]; exact hr.2⟩
      hy_eq
  let ψ := ψ₁ ∘ ψ₂
  have hT_tend : Tendsto (fun r => (p (ψ r)).horizon) atTop (𝓝 TStar) :=
    hψ₁_tend.comp hψ₂_mono.tendsto_atTop
  have hTStar_pos : 0 < TStar := hT_lo.trans_le hTStar_mem.1
  have hz_cont_bar : ContinuousOn z_lim (Set.Icc 0 T_bar) :=
    Set.uIcc_of_le hTbar_pos.le ▸ hz_ac_bar.continuousOn
  have hz_range_bar : ∀ t ∈ Set.Icc 0 T_bar, z_lim t ∈ Set.Icc 0 m.zMax := fun t ht =>
    ⟨ge_of_tendsto (hz_unif.tendsto_at ht)
      (Eventually.of_forall fun r => (clampedPath_range (p (ψ r)) t).1),
     le_of_tendsto (hz_unif.tendsto_at ht)
      (Eventually.of_forall fun r => (clampedPath_range (p (ψ r)) t).2)⟩
  have hz_start : z_lim 0 = m.zStart := by
    refine tendsto_nhds_unique (hz_unif.tendsto_at (Set.left_mem_Icc.mpr hTbar_pos.le)) ?_
    exact tendsto_const_nhds.congr fun r =>
      ((clampedPath_eq_on _ (Set.left_mem_Icc.mpr (p (ψ r)).hhorizon)).trans
        (p (ψ r)).hz_start).symm
  have hz_end : z_lim TStar = 0 := by
    have hzero : ∀ r, clampedPath (p (ψ r)) (p (ψ r)).horizon = 0 := fun r => by
      rw [clampedPath_eq_on _ (Set.right_mem_Icc.mpr (p (ψ r)).hhorizon), (p (ψ r)).hz_end]
    have hcomp : Tendsto (fun r => z_lim (p (ψ r)).horizon) atTop (𝓝 (z_lim TStar)) :=
      (hz_cont_bar TStar ⟨hTStar_pos.le, hTStar_mem.2⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hT_tend
          (Eventually.of_forall fun r => ⟨(p (ψ r)).hhorizon, hp_le (ψ r)⟩))
    have hdiff : Tendsto (fun r => clampedPath (p (ψ r)) (p (ψ r)).horizon -
        z_lim (p (ψ r)).horizon) atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hz_unif ε hε)
      exact ⟨N, fun r hr => by
        rw [Real.dist_eq, sub_zero, abs_sub_comm]
        exact hN r hr (p (ψ r)).horizon ⟨(p (ψ r)).hhorizon, hp_le (ψ r)⟩⟩
    have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (z_lim TStar)) := by
      have h1 : Tendsto (fun r => clampedPath (p (ψ r)) (p (ψ r)).horizon) atTop
          (𝓝 (0 + z_lim TStar)) :=
        (hdiff.add hcomp).congr fun r => by ring
      have h2 : (fun r => clampedPath (p (ψ r)) (p (ψ r)).horizon) = fun _ => (0 : ℝ) :=
        funext hzero
      rwa [h2, zero_add] at h1
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hsub_TStar : Set.Icc 0 TStar ⊆ Set.Icc 0 T_bar := Set.Icc_subset_Icc_right hTStar_mem.2
  have htail_eq : ∀ {t : ℝ}, t ∈ Set.Ico 0 TStar → z_lim t < m.zExit →
      (∀ s ∈ Set.Icc t TStar, z_lim s = z_lim t - m.zDotMax * (s - t)) ∧
        TStar = t + z_lim t / m.zDotMax := fun {t} ht htz => by
    have ht_bar := hsub_TStar ⟨ht.1, ht.2.le⟩
    have hev_r : ∀ᶠ r in atTop, t ∈ Set.Icc 0 (p (ψ r)).horizon ∧ (p (ψ r)).z t < m.zExit := by
      filter_upwards [(tendsto_order.1 hT_tend).1 t ht.2,
        (tendsto_order.1 (hz_unif.tendsto_at ht_bar)).2 m.zExit htz] with r hrT hrz
      have hm : t ∈ Set.Icc 0 (p (ψ r)).horizon := ⟨ht.1, hrT.le⟩
      exact ⟨hm, (clampedPath_eq_on _ hm) ▸ hrz⟩
    have hTStar_eq : TStar = t + z_lim t / m.zDotMax := tendsto_nhds_unique hT_tend
      ((tendsto_const_nhds.add ((hz_unif.tendsto_at ht_bar).div_const m.zDotMax)).congr'
        (hev_r.mono fun r ⟨hm, hrz⟩ => by
          have h1 : clampedPath (p (ψ r)) t = (p (ψ r)).z t := clampedPath_eq_on (p (ψ r)) hm
          change t + clampedPath (p (ψ r)) t / m.zDotMax = (p (ψ r)).horizon
          rw [h1]; exact (depthTrajectory_exit_affine (p (ψ r)) hm hrz).2.symm))
    refine ⟨fun s hs => ?_, hTStar_eq⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · rw [hz_end, hTStar_eq]; field_simp [m.hzDotMax.ne']; ring
    have hs_bar := hsub_TStar ⟨ht.1.trans hs.1, hs_lt.le⟩
    have hs_form : ∀ᶠ r in atTop,
        clampedPath (p (ψ r)) s = clampedPath (p (ψ r)) t - m.zDotMax * (s - t) := by
      filter_upwards [hev_r, (tendsto_order.1 hT_tend).1 s hs_lt] with r ⟨hm, hrz⟩ hrs
      have h1 : clampedPath (p (ψ r)) t = (p (ψ r)).z t := clampedPath_eq_on (p (ψ r)) hm
      have h2 : clampedPath (p (ψ r)) s = (p (ψ r)).z s :=
        clampedPath_eq_on (p (ψ r)) ⟨ht.1.trans hs.1, hrs.le⟩
      rw [h1, h2]
      exact (depthTrajectory_exit_affine (p (ψ r)) hm hrz).1 s ⟨hs.1, hrs.le⟩
    exact tendsto_nhds_unique (hz_unif.tendsto_at hs_bar)
      (((hz_unif.tendsto_at ht_bar).sub tendsto_const_nhds).congr' (hs_form.mono fun _ h => h.symm))
  have hz_first_hit : ∀ t ∈ Set.Ico 0 TStar, 0 < z_lim t := fun t ht => by
    by_contra hle
    have h0 : z_lim t = 0 :=
      le_antisymm (not_lt.mp hle) (hz_range_bar t (hsub_TStar ⟨ht.1, ht.2.le⟩)).1
    have hT := (htail_eq ht (h0 ▸ m.hzExit_pos)).2
    rw [h0, zero_div, add_zero] at hT; exact ht.2.ne hT.symm
  have hIoo_ae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 TStar), t ∈ Set.Ioo 0 TStar := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hT : ∀ᵐ t : ℝ, t ≠ TStar := by simp [ae_iff, measure_singleton]
    filter_upwards [h0, hT] with t ht0 htT hm
    exact ⟨lt_of_le_of_ne hm.1 ht0.symm, lt_of_le_of_ne hm.2 htT⟩
  have hz_rate : ∀ᵐ t ∂volume.restrict (Set.Icc 0 TStar),
      HasDerivAt z_lim (deriv z_lim t) t ∧ deriv z_lim t ∈ Set.Icc (-m.zDotMax) 0 := by
    have hu_int : IntervalIntegrable (fun s => u_lim s 0) volume 0 T_bar :=
      intervalIntegrable_iff.mpr <| Set.uIoc_of_le hTbar_pos.le ▸ MeasureTheory.Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := m.zDotMax))
        (((continuous_apply (0 : Fin 1)).comp_aestronglyMeasurable hu_lim_m).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
        ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hu_U).mono fun s hs => by
          have hm := hs 0 (Set.mem_univ _); rw [Real.norm_eq_abs, abs_le]
          exact ⟨hm.1, hm.2.trans m.hzDotMax.le⟩)
    rw [ae_restrict_iff' measurableSet_Icc] at hIoo_ae ⊢
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hu_int,
      (ae_restrict_iff' measurableSet_Icc).mp hu_U, hIoo_ae] with t hdt hu_t hIoo hm
    have htm := hIoo hm
    have hev : ∀ᶠ s in 𝓝 t, z_lim s = z_lim 0 + ∫ τ in (0 : ℝ)..s, u_lim τ 0 := by
      filter_upwards [Ioo_mem_nhds htm.1 (htm.2.trans_le hTStar_mem.2)] with s hs
      simpa only [zero_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        smul_eq_mul, mul_one] using hz_sol s ⟨hs.1.le, hs.2.le⟩
    have hd : HasDerivAt z_lim (u_lim t 0) t :=
      ((hdt (Set.uIcc_of_le hTbar_pos.le ▸ hsub_TStar hm) 0 left_mem_uIcc).const_add
        (z_lim 0)).congr_of_eventuallyEq hev
    exact ⟨hd.deriv.symm ▸ hd, by rw [hd.deriv]; exact hu_t (hsub_TStar hm) 0 (Set.mem_univ _)⟩
  have hz_exit : ∀ᵐ t ∂volume.restrict (Set.Icc 0 TStar),
      0 < z_lim t → z_lim t < m.zExit → deriv z_lim t = -m.zDotMax := by
    rw [ae_restrict_iff' measurableSet_Icc] at hIoo_ae ⊢
    filter_upwards [hIoo_ae] with t hIoo hm _ htz
    have ht_Ioo := hIoo hm
    have hev : ∀ᶠ u in 𝓝 t, z_lim u = z_lim t - m.zDotMax * (u - t) := by
      have hcont : ContinuousAt z_lim t :=
        (hz_cont_bar.continuousWithinAt (hsub_TStar hm)).continuousAt
          (Icc_mem_nhds ht_Ioo.1 (ht_Ioo.2.trans_le hTStar_mem.2))
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2,
        (tendsto_order.1 hcont.tendsto).2 m.zExit htz] with u hu huz
      rcases le_total t u with htu | hut
      · exact (htail_eq ⟨ht_Ioo.1.le, ht_Ioo.2⟩ htz).1 u ⟨htu, hu.2.le⟩
      · linarith [(htail_eq ⟨hu.1.le, hu.2⟩ huz).1 t ⟨hut, ht_Ioo.2.le⟩]
    have hd : HasDerivAt (fun u => z_lim t - m.zDotMax * (u - t)) (-m.zDotMax) t := by
      convert (hasDerivAt_const t (z_lim t)).sub
        (((hasDerivAt_id' t).sub_const t).const_mul m.zDotMax) using 1; ring
    exact (hd.congr_of_eventuallyEq hev).deriv
  refine ⟨ψ, ⟨TStar, hTStar_pos.le, z_lim, hz_ac_bar.mono (Set.uIcc_of_le hTbar_pos.le ▸
      Set.uIcc_of_le hTStar_pos.le ▸ hsub_TStar), fun t ht => hz_range_bar t (hsub_TStar ht),
    hz_start, hz_end, hz_first_hit, hz_rate, hz_exit⟩, hψ₁_mono.comp hψ₂_mono, hTStar_mem.2,
    hz_cont_bar, hz_range_bar, hT_tend, hz_unif⟩

/-! ## Weak-* Control Compactness and Risk Convergence -/

private lemma compact_simplex (N : ℕ) :
    IsCompact {w : Fin N → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} := by
  have hcl : IsClosed ((⋂ j : Fin N, {w : Fin N → ℝ | 0 ≤ w j}) ∩
      {w : Fin N → ℝ | ∑ j, w j = 1}) :=
    (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun j _ => continuous_apply j)
        continuous_const)
  rw [show (⋂ j : Fin N, {w : Fin N → ℝ | 0 ≤ w j}) ∩ {w : Fin N → ℝ | ∑ j, w j = 1} =
    {w : Fin N → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} from by ext; simp] at hcl
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl fun w hw j _ =>
    ⟨hw.1 j, (Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)).trans_eq hw.2⟩

private lemma convex_simplex (N : ℕ) :
    Convex ℝ {w : Fin N → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} := fun _ hx _ hy _ _ ha hb hab =>
  ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2, mul_one]; exact hab⟩

private lemma feasGap_spec (m : DecompressionModel G) (g : G) (z : ℝ) :
    let F : ℝ → ℝ := fun z => max (m.pMin - m.ppO2 g z)
      (max (m.ppO2 g z - m.pMax) (m.endDepth g z - m.endMax))
    Continuous F ∧ (m.IsFeasibleGas z g ↔ F z ≤ 0) := by
  intro F
  have hpp : Continuous (m.ppO2 g) := continuous_const.mul
    ((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const)
  have hend : Continuous (m.endDepth g) := (((continuous_const.mul ((continuous_const.add
    (continuous_const.mul continuous_id)).sub continuous_const)).add continuous_const).sub
    continuous_const).div_const _
  refine ⟨(continuous_const.sub hpp).max ((hpp.sub continuous_const).max
    (hend.sub continuous_const)), ?_⟩
  simp only [F, isFeasibleGas_iff, max_le_iff, sub_nonpos]

private lemma simplex_mul_cont_intervalIntegrable {T_bar t C : ℝ} (ht : t ∈ Set.Icc 0 T_bar)
    {w : ℝ → ℝ} (hw_m : Measurable w)
    (hw_b : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T_bar), 0 ≤ w s ∧ w s ≤ 1)
    {ψ : ℝ → ℝ} (hψ_c : ContinuousOn ψ (Set.Icc 0 T_bar))
    (hψ_b : ∀ s ∈ Set.Icc 0 T_bar, |ψ s| ≤ C) :
    IntervalIntegrable (fun s => w s * ψ s) volume 0 t := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T_bar := Set.Icc_subset_Icc_right ht.2
  refine intervalIntegrable_iff.mpr <| Set.uIoc_of_le ht.1 ▸ MeasureTheory.Integrable.mono'
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C))
    (hw_m.aestronglyMeasurable.mul
      (((hψ_c.mono hsub).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Icc_self.trans hsub) hw_b,
    ae_restrict_mem measurableSet_Ioc] with s hsm hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsm.1]
  exact (mul_le_mul hsm.2 (hψ_b s (hsub (Set.Ioc_subset_Icc_self hs))) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul _)

private lemma simplex_q_bdd_int [Fintype G] {T_bar : ℝ} (hT : 0 ≤ T_bar)
    {α : ℝ → G → ℝ} {z : ℝ → ℝ}
    (hq_m : AEStronglyMeasurable (fun s => ∑ g : G, α s g * m.inspiredInert g (z s))
      (volume.restrict (Set.Icc 0 T_bar)))
    (hα_mem : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T_bar), (∀ g, 0 ≤ α s g) ∧ ∑ g, α s g = 1)
    (hz_range : ∀ s ∈ Set.Icc 0 T_bar, z s ∈ Set.Icc 0 m.zMax) :
    let q := fun s => ∑ g : G, α s g * m.inspiredInert g (z s)
    (∀ᵐ s ∂volume.restrict (Set.Icc 0 T_bar),
      0 ≤ q s ∧ q s ≤ m.ambientPressure m.zMax - m.w) ∧ IntervalIntegrable q volume 0 T_bar := by
  intro q
  have hbdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T_bar),
      0 ≤ q s ∧ q s ≤ m.ambientPressure m.zMax - m.w := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hα_mem] with s hs_mem hs
    have hsm := hs_mem hs; have hz_s := hz_range s hs
    exact ⟨Finset.sum_nonneg fun g _ => mul_nonneg (hsm.1 g) (m.inspiredInert_nonneg g hz_s.1),
      (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
        (m.inspiredInert_le hz_s.1 hz_s.2) (hsm.1 g)).trans_eq
        (by rw [← Finset.sum_mul, hsm.2, one_mul])⟩
  refine ⟨hbdd, intervalIntegrable_iff.mpr <| Set.uIoc_of_le hT ▸ MeasureTheory.Integrable.mono'
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := m.ambientPressure m.zMax - m.w))
    (hq_m.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
    ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hbdd).mono
      fun _ hs => by rw [Real.norm_of_nonneg hs.1]; exact hs.2)⟩

private lemma alpha_support_closed_ae [Fintype G] {T_bar : ℝ}
    {p : ℕ → RelaxedProfile m} (zStar : DepthTrajectory m 0) (hzStar_le : zStar.horizon ≤ T_bar)
    (hT_tend : Tendsto (fun r => (p r).horizon) atTop (𝓝 zStar.horizon))
    (hz_unif : TendstoUniformlyOn (fun r => clampedPath (p r).toDepthTrajectory)
      zStar.z atTop (Set.Icc 0 T_bar))
    {alphaExt : ℕ → ℝ → G → ℝ} {alphaStar : ℝ → G → ℝ}
    (halpha_eq : ∀ r, ∀ t ≤ (p r).horizon, ∀ g, alphaExt r t g = (p r).alpha t g)
    (halpha_meas : ∀ g, Measurable (fun t => alphaStar t g))
    (halpha_s_mem : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T_bar),
      (∀ g, 0 ≤ alphaStar t g) ∧ ∑ g, alphaStar t g = 1)
    (hsub : ∀ g (c d : ℝ), c ∈ Set.Icc 0 T_bar → d ∈ Set.Icc 0 T_bar → c ≤ d →
      Tendsto (fun r => ∫ t in c..d, alphaExt r t g) atTop (𝓝 (∫ t in c..d, alphaStar t g))) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 zStar.horizon),
      ∀ g, ¬m.IsFeasibleGas (zStar.z t) g → alphaStar t g = 0 := by
  have hsub_TStar : Set.Icc 0 zStar.horizon ⊆ Set.Icc 0 T_bar := Set.Icc_subset_Icc_right hzStar_le
  refine ae_all_iff.mpr fun g => ?_
  let F : ℝ → ℝ := fun z => max (m.pMin - m.ppO2 g z)
    (max (m.ppO2 g z - m.pMax) (m.endDepth g z - m.endMax))
  have hF_cont : Continuous F := (feasGap_spec m g 0).1
  have hF_iff : ∀ z, m.IsFeasibleGas z g ↔ F z ≤ 0 := fun z => (feasGap_spec m g z).2
  let Og : Set ℝ := {t ∈ Set.Ioo 0 zStar.horizon | ¬m.IsFeasibleGas (zStar.z t) g}
  have hOg_open : IsOpen Og := by
    have h1 := (hF_cont.comp_continuousOn
      (zStar.z_continuousOn.mono Set.Ioo_subset_Icc_self)).isOpen_inter_preimage
      isOpen_Ioo (isOpen_Ioi (a := (0 : ℝ)))
    convert h1 using 1; ext t
    simp only [Og, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hF_iff, not_le,
      Set.mem_Ioi, Function.comp_apply]
  have hrat_zero : ∀ q : ℚ × ℚ, (q.1 : ℝ) < q.2 → Set.Icc (q.1 : ℝ) q.2 ⊆ Og →
      ∀ᵐ t ∂volume.restrict (Set.Icc (q.1 : ℝ) q.2), alphaStar t g = 0 := fun q hq12 hqsub => by
    obtain ⟨s₀, hs₀, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨(q.1 : ℝ), le_rfl, hq12.le⟩
      (hF_cont.comp_continuousOn (zStar.z_continuousOn.mono
        (hqsub.trans fun _ h => Set.Ioo_subset_Icc_self h.1)))
    have hδ : 0 < F (zStar.z s₀) := not_le.mp ((hF_iff _).not.mp (hqsub hs₀).2)
    obtain ⟨ε, hε_pos, hε_spec⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hF_cont.continuousOn :
        UniformContinuousOn F (Set.Icc 0 m.zMax)) (F (zStar.z s₀) / 2) (half_pos hδ)
    obtain ⟨R₁, hR₁⟩ :=
      Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hz_unif ε hε_pos)
    obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.1 hT_tend).1 (q.2 : ℝ) (hqsub ⟨hq12.le, le_rfl⟩).1.2)
    have hq1_pos : (0 : ℝ) ≤ q.1 := (hqsub ⟨le_rfl, hq12.le⟩).1.1.le
    have hsub_bar : Set.Icc (q.1 : ℝ) q.2 ⊆ Set.Icc 0 T_bar :=
      (hqsub.trans fun _ h => Set.Ioo_subset_Icc_self h.1).trans hsub_TStar
    have hev_zero : ∀ᶠ r in atTop, ∫ t in (q.1 : ℝ)..q.2, alphaExt r t g = 0 := by
      refine Filter.eventually_atTop.mpr ⟨max R₁ R₂, fun r hr => ?_⟩
      have hsub_q : Set.Icc (q.1 : ℝ) q.2 ⊆ Set.Icc 0 (p r).horizon := fun s hs =>
        ⟨hq1_pos.trans hs.1, hs.2.trans (hR₂ r ((le_max_right R₁ R₂).trans hr)).le⟩
      have hae_q : ∀ᵐ t ∂volume.restrict (Set.Icc (q.1 : ℝ) q.2), alphaExt r t g = 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_q (p r).halpha_supp,
          ae_restrict_mem measurableSet_Icc] with s hsupp hs
        have hsm := hsub_q hs; rw [halpha_eq r s hsm.2 g]
        refine hsupp g ?_; rw [hF_iff, not_le]
        have hd := hR₁ r ((le_max_left R₁ R₂).trans hr) s
          (hsub_TStar (Set.Ioo_subset_Icc_self (hqsub hs).1))
        rw [clampedPath_eq_on _ hsm] at hd
        have hFd := hε_spec (zStar.z s) (zStar.hz_range s (Set.Ioo_subset_Icc_self (hqsub hs).1))
          ((p r).z s) ((p r).hz_range s hsm) hd
        have hle : F (zStar.z s₀) ≤ F (zStar.z s) := hs₀_min hs
        rw [Real.dist_eq, abs_lt] at hFd; linarith
      rw [intervalIntegral.integral_of_le hq12.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact setIntegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' measurableSet_Icc).mp hae_q)
    have hlim0 : ∫ t in (q.1 : ℝ)..q.2, alphaStar t g = 0 := tendsto_nhds_unique
      (hsub g q.1 q.2 (hsub_bar ⟨le_rfl, hq12.le⟩) (hsub_bar ⟨hq12.le, le_rfl⟩) hq12.le)
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ h => h.symm))
    rw [intervalIntegral.integral_of_le hq12.le, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hlim0
    have hmem_q := ae_restrict_of_ae_restrict_of_subset hsub_bar halpha_s_mem
    have hint_q : IntegrableOn (fun t => alphaStar t g) (Set.Icc (q.1 : ℝ) q.2) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 1)).mono'
        (halpha_meas g).aestronglyMeasurable
        (hmem_q.mono fun _ ht => by
          rw [Real.norm_of_nonneg (ht.1 g)]
          exact (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ g)).trans_eq ht.2)
    exact (integral_eq_zero_iff_of_nonneg_ae (hmem_q.mono fun _ ht => ht.1 g) hint_q).mp hlim0
  let Q : Set (ℚ × ℚ) := {q | (q.1 : ℝ) < q.2 ∧ Set.Icc (q.1 : ℝ) q.2 ⊆ Og}
  have hN_null : volume {t ∈ Og | alphaStar t g ≠ 0} = 0 := by
    refine measure_mono_null (fun t ht => ?_)
      ((measure_biUnion_null_iff (s := fun q : ℚ × ℚ =>
        {t ∈ Set.Icc (q.1 : ℝ) q.2 | alphaStar t g ≠ 0}) (Set.to_countable Q)).2
        fun q hq => ?_)
    · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hOg_open t ht.1
      obtain ⟨q₁, _, hq1b⟩ := exists_rat_btwn (sub_lt_self t (half_pos hδ_pos))
      obtain ⟨q₂, hq2a, _⟩ := exists_rat_btwn (lt_add_of_pos_right t (half_pos hδ_pos))
      refine Set.mem_iUnion₂.mpr ⟨(q₁, q₂), ⟨hq1b.trans hq2a, fun s hs => hδ_sub ?_⟩,
        ⟨hq1b.le, hq2a.le⟩, ht.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    · have h1 := ae_iff.mp (hrat_zero q hq.1 hq.2)
      rw [Measure.restrict_apply' measurableSet_Icc] at h1
      convert h1 using 2; ext t; simp [and_comm]
  rw [ae_restrict_iff' measurableSet_Icc]
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hT : ∀ᵐ t : ℝ, t ≠ zStar.horizon := by simp [ae_iff, measure_singleton]
  filter_upwards [h0, hT, compl_mem_ae_iff.mpr hN_null] with t ht0 htT htN hm hnf
  by_contra hne; exact htN ⟨⟨⟨lt_of_le_of_ne hm.1 ht0.symm, lt_of_le_of_ne hm.2 htT⟩, hnf⟩, hne⟩

private lemma tissuePath_norm_le {T_bar : ℝ} (hT : 0 ≤ T_bar) {q : ℝ → ℝ}
    (hq_int : IntervalIntegrable q volume 0 T_bar)
    (hq_b : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T_bar),
      0 ≤ q s ∧ q s ≤ m.ambientPressure m.zMax - m.w) {t : ℝ} (ht : t ∈ Set.Icc 0 T_bar) :
    ‖m.tissuePath q t‖ ≤ Real.sqrt (∑ i : Fin m.n,
      (m.pInit i + m.rateConst i * T_bar * (m.ambientPressure m.zMax - m.w)) ^ 2) + 1 := by
  set Qmax := m.ambientPressure m.zMax - m.w
  have hQmax_nn : 0 ≤ Qmax := (m.ambientPressure_sub_w_pos m.hzMax).le
  have hcoord_b : ∀ i : Fin m.n, 0 ≤ m.tissuePath q t i ∧
      m.tissuePath q t i ≤ m.pInit i + m.rateConst i * T_bar * Qmax := fun i => by
    have hk := m.rateConst_pos i
    refine ⟨m.tissuePath_mem_nonnegOrthant ht.1 ((ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc_right ht.2) hq_b).mono fun _ h => h.1) i, ?_⟩
    rw [m.tissuePath_apply, tissueCoord_val]
    have h1 : Real.exp (-m.rateConst i * t) * m.pInit i ≤ m.pInit i := mul_le_of_le_one_left
      (m.hpInit_nonneg i) (Real.exp_le_one_iff.mpr (by nlinarith [hk, ht.1]))
    have h2 : ∫ s in (0 : ℝ)..t, Real.exp (-m.rateConst i * (t - s)) * q s ≤
        ∫ _ in (0 : ℝ)..t, Qmax := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1 ?_ intervalIntegrable_const ?_
      · exact (hq_int.mono_set (Set.uIcc_of_le hT ▸ Set.uIcc_of_le ht.1 ▸
          Set.Icc_subset_Icc_right ht.2)).continuousOn_mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hq_b,
          ae_restrict_mem measurableSet_Icc] with s hs_b hs
        exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hk, hs.2])) hs_b.2
          hs_b.1 zero_le_one).trans_eq (one_mul _)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 hQmax_nn) hk.le]
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  exact (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => by
    simpa only [m.tissuePath_apply] using sq_le_sq'
      (by linarith [(hcoord_b i).1, (hcoord_b i).2]) (hcoord_b i).2)).trans
    (le_add_of_nonneg_right zero_le_one)

private lemma runningPenalty_integral_tendsto {T_bar : ℝ} (hT_pos : 0 < T_bar)
    (z : ℕ → DepthTrajectory m 0) (zStar : DepthTrajectory m 0) (hz_le : ∀ r, (z r).horizon ≤ T_bar)
    (hzS_le : zStar.horizon ≤ T_bar)
    (hz_range_bar : ∀ t ∈ Set.Icc 0 T_bar, zStar.z t ∈ Set.Icc 0 m.zMax)
    (hT_tend : Tendsto (fun r => (z r).horizon) atTop (𝓝 zStar.horizon))
    (hz_unif : TendstoUniformlyOn (fun r => clampedPath (z r)) zStar.z atTop (Set.Icc 0 T_bar))
    {qExt : ℕ → ℝ → ℝ} {qStar : ℝ → ℝ}
    (hqExt_bi : ∀ r, (∀ᵐ s ∂volume.restrict (Set.Icc 0 T_bar),
      0 ≤ qExt r s ∧ qExt r s ≤ m.ambientPressure m.zMax - m.w) ∧
      IntervalIntegrable (qExt r) volume 0 T_bar)
    (hP_pt : ∀ t ∈ Set.Icc 0 T_bar,
      Tendsto (fun r => m.tissuePath (qExt r) t) atTop (𝓝 (m.tissuePath qStar t))) :
    Tendsto (fun r => ∫ t in (0 : ℝ)..(z r).horizon,
        m.runningPenalty ((z r).z t) (m.tissuePath (qExt r) t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..zStar.horizon,
        m.runningPenalty (zStar.z t) (m.tissuePath qStar t))) := by
  set Qmax := m.ambientPressure m.zMax - m.w
  set R_P : ℝ := Real.sqrt (∑ i : Fin m.n, (m.pInit i + m.rateConst i * T_bar * Qmax) ^ 2) + 1
  have hP_ball : ∀ r, ∀ t ∈ Set.Icc 0 T_bar,
      m.tissuePath (qExt r) t ∈ Metric.closedBall 0 R_P := fun r t ht =>
    Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact tissuePath_norm_le hT_pos.le (hqExt_bi r).2 (hqExt_bi r).1 ht)
  obtain ⟨M_run, hM_run⟩ := ((isCompact_Icc : IsCompact (Set.Icc 0 m.zMax)).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m.n)) R_P)).exists_bound_of_continuousOn
    (m.runningPenalty_continuousOn.mono fun (p : ℝ × EuclideanSpace ℝ (Fin m.n)) hp =>
      ⟨hp.1.1, Set.mem_univ _⟩)
  have hM_nn : 0 ≤ M_run := (norm_nonneg _).trans (hM_run
    ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m.n)))
    ⟨⟨le_rfl, m.hzMax⟩, Metric.mem_closedBall.mpr
      (by rw [dist_zero_right, norm_zero]; positivity)⟩)
  let f : ℕ → ℝ → ℝ := fun r t => (Set.Iic (z r).horizon).indicator (fun s =>
    m.runningPenalty (clampedPath (z r) s) (m.tissuePath (qExt r) s)) t
  let fStar : ℝ → ℝ := (Set.Iic zStar.horizon).indicator
    (fun s => m.runningPenalty (zStar.z s) (m.tissuePath qStar s))
  have hfr_eq : ∀ r, (∫ t in (0 : ℝ)..(z r).horizon,
      m.runningPenalty ((z r).z t) (m.tissuePath (qExt r) t)) =
      ∫ t in Set.Ioc 0 T_bar, f r t := fun r => by
    rw [intervalIntegral.integral_of_le (z r).hhorizon,
      show Set.Ioc 0 (z r).horizon = Set.Ioc 0 T_bar ∩ Set.Iic (z r).horizon from by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun h => ⟨⟨h.1, h.2.trans (hz_le r)⟩, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h2⟩⟩,
      ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    dsimp only [f]
    by_cases hle : t ≤ (z r).horizon
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hle),
        Set.indicator_of_mem (Set.mem_Iic.mpr hle),
        clampedPath_eq_on (z r) ⟨(Set.Ioc_subset_Icc_self ht).1, hle⟩]
    · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hle),
        Set.indicator_of_notMem (Set.mem_Iic.not.mpr hle)]
  have hfs_eq : (∫ t in (0 : ℝ)..zStar.horizon,
      m.runningPenalty (zStar.z t) (m.tissuePath qStar t)) = ∫ t in Set.Ioc 0 T_bar, fStar t := by
    rw [intervalIntegral.integral_of_le zStar.hhorizon,
      show Set.Ioc 0 zStar.horizon = Set.Ioc 0 T_bar ∩ Set.Iic zStar.horizon from by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun h => ⟨⟨h.1, h.2.trans hzS_le⟩, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h2⟩⟩,
      ← setIntegral_indicator measurableSet_Iic]
  simp_rw [hfr_eq, hfs_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => M_run) ?_
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
  · intro r
    have hcomp := m.runningPenalty_continuousOn.comp
      ((((z r).z_continuousOn.comp_continuous (continuous_const.max
        (continuous_id.min continuous_const)) fun _ =>
        ⟨le_max_left _ _, max_le (z r).hhorizon (min_le_right _ _)⟩).continuousOn).prodMk
        (Set.uIcc_of_le hT_pos.le ▸ m.tissuePath_continuousOn (hqExt_bi r).2))
      fun t _ => ⟨(clampedPath_range _ t).1, Set.mem_univ _⟩
    exact ((hcomp.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).indicator measurableSet_Iic
  · intro r; filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases hle : t ≤ (z r).horizon
    · dsimp only [f]; rw [Set.indicator_of_mem (Set.mem_Iic.mpr hle)]
      have hpt := hM_run (clampedPath (z r) t, m.tissuePath (qExt r) t)
        ⟨clampedPath_range _ t, hP_ball r t (Set.Ioc_subset_Icc_self ht)⟩
      exact hpt
    · dsimp only [f]; rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hle), norm_zero]
      exact hM_nn
  · have hne : ∀ᵐ t : ℝ, t ≠ zStar.horizon := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards [hne] with t hne_t ht
    have hm := Set.Ioc_subset_Icc_self ht
    have hcont : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin m.n) => m.runningPenalty p.1 p.2)
        (𝓝[Set.Ici 0 ×ˢ Set.univ] (zStar.z t, m.tissuePath qStar t))
        (𝓝 (m.runningPenalty (zStar.z t) (m.tissuePath qStar t))) :=
      (m.runningPenalty_continuousOn (zStar.z t, m.tissuePath qStar t)
        ⟨(hz_range_bar t hm).1, Set.mem_univ _⟩).tendsto
    have hpair : Tendsto (fun r => (clampedPath (z r) t, m.tissuePath (qExt r) t)) atTop
        (𝓝[Set.Ici 0 ×ˢ Set.univ] (zStar.z t, m.tissuePath qStar t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hz_unif.tendsto_at hm).prodMk_nhds (hP_pt t hm))
        (Eventually.of_forall fun r => ⟨(clampedPath_range _ t).1, Set.mem_univ _⟩)
    have hrun_pt := hcont.comp hpair
    rcases lt_or_gt_of_ne hne_t with hlt | hgt
    · have h1 : Tendsto (fun r => f r t) atTop
          (𝓝 (m.runningPenalty (zStar.z t) (m.tissuePath qStar t))) :=
        hrun_pt.congr' (((tendsto_order.1 hT_tend).1 t hlt).mono fun r hr => by
          dsimp only [f]; rw [Set.indicator_of_mem (Set.mem_Iic.mpr hr.le)]; rfl)
      simpa only [fStar, Set.indicator_of_mem (Set.mem_Iic.mpr hlt.le)] using h1
    · have h1 : Tendsto (fun r => f r t) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (((tendsto_order.1 hT_tend).2 t hgt).mono fun r hr => by
          dsimp only [f]; rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hr))])
      simpa only [fStar, Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hgt))] using h1

/-- Sequential compactness of horizon-bounded relaxed profiles: every sequence with `horizon ≤ T̄`
(when `0 < z_start`) has a subsequence converging in horizon and total risk to a relaxed
profile (`lem:existence`, `prop:frontier`). -/
theorem exists_subseq_limit_relaxedProfile [Fintype G]
    (hzS : 0 < m.zStart) (p : ℕ → RelaxedProfile m) {T_bar : ℝ}
    (hp_le : ∀ k, (p k).horizon ≤ T_bar) :
    ∃ (φ : ℕ → ℕ) (pStar : RelaxedProfile m),
      StrictMono φ ∧ Tendsto (fun r => (p (φ r)).horizon) atTop (𝓝 pStar.horizon) ∧
      Tendsto (fun r => (p (φ r)).totalRisk) atTop (𝓝 pStar.totalRisk) := by
  classical
  obtain ⟨ψ, zStar, hψ_mono, hzStar_le, hz_cont_bar, hz_range_bar, hT_tend, hz_unif⟩ :=
    exists_subseq_depthTrajectory_limit hzS (fun k => (p k).toDepthTrajectory) hp_le
  have hTbar_pos : 0 < T_bar := (div_pos hzS m.hzDotMax).trans_le
    (((p 0).toDepthTrajectory.horizon_ge_transit m.hzDotMax.le).trans (hp_le 0))
  obtain ⟨gSurf, _⟩ := m.exists_feasibleGas ⟨le_rfl, m.hzMax⟩
  let N := Fintype.card G; let e : G ≃ Fin N := Fintype.equivFin G
  let alphaExt : ℕ → ℝ → G → ℝ := fun r t g =>
    if t ≤ (p (ψ r)).horizon then (p (ψ r)).alpha t g else if g = gSurf then 1 else 0
  let u : ℕ → ℝ → (Fin N → ℝ) := fun r t j => alphaExt r t (e.symm j)
  have hu_meas : ∀ r, AEStronglyMeasurable (u r) (volume.restrict (Set.Icc 0 T_bar)) := fun r =>
    (measurable_pi_iff.mpr fun j => Measurable.ite measurableSet_Iic
      ((p (ψ r)).halpha_meas (e.symm j)) measurable_const).aestronglyMeasurable
  have hu_mem : ∀ r, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T_bar),
      u r t ∈ {w : Fin N → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} := fun r => by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (p (ψ r)).halpha_nonneg,
      (ae_restrict_iff' measurableSet_Icc).mp (p (ψ r)).halpha_sum] with t hnn hs ht
    by_cases hle : t ≤ (p (ψ r)).horizon
    · refine ⟨fun j => by simp only [u, alphaExt, hle, ↓reduceIte]; exact hnn ⟨ht.1, hle⟩ _, ?_⟩
      simp only [u, alphaExt, hle, ↓reduceIte]
      exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans (hs ⟨ht.1, hle⟩)
    · refine ⟨fun j => by simp only [u, alphaExt, hle, ↓reduceIte]; split_ifs <;> norm_num, ?_⟩
      simp only [u, alphaExt, hle, ↓reduceIte]
      exact (Fintype.sum_equiv e.symm _ (fun g => if g = gSurf then (1 : ℝ) else 0)
        fun _ => rfl).trans (by simp)
  obtain ⟨η, u_lim, hη_mono, hu_lim_meas, hu_lim_mem, hweak⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hTbar_pos.le (compact_simplex N)
      (convex_simplex N) hu_meas hu_mem
  let uMeas : ℝ → (Fin N → ℝ) := hu_lim_meas.mk u_lim
  have hu_ae : uMeas =ᵐ[volume.restrict (Set.Icc 0 T_bar)] u_lim := hu_lim_meas.ae_eq_mk.symm
  let alphaStar : ℝ → G → ℝ := fun t g => uMeas t (e g)
  have halpha_meas : ∀ g, Measurable (fun t => alphaStar t g) := fun g =>
    (continuous_apply (e g)).measurable.comp hu_lim_meas.stronglyMeasurable_mk.measurable
  have hsub_TStar : Set.Icc 0 zStar.horizon ⊆ Set.Icc 0 T_bar :=
    Set.Icc_subset_Icc_right hzStar_le
  have halpha_s_mem : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T_bar),
      (∀ g, 0 ≤ alphaStar t g) ∧ ∑ g, alphaStar t g = 1 :=
    (hu_ae.and hu_lim_mem).mono fun t ⟨h1, h2⟩ =>
      ⟨fun g => (h1 ▸ h2).1 (e g), (Fintype.sum_equiv e _ _ fun g => by
        dsimp only [alphaStar]; rw [h1]).trans h2.2⟩
  have halpha_r_mem : ∀ r, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T_bar),
      (∀ g, 0 ≤ alphaExt (η r) t g) ∧ ∑ g, alphaExt (η r) t g = 1 := fun r =>
    (hu_mem (η r)).mono fun t ht =>
      ⟨fun g => by simpa only [u, e.symm_apply_apply] using ht.1 (e g),
       (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm.trans ht.2⟩
  have hweak_g : ∀ (g : G) (ψ_t : ℝ → ℝ), IntegrableOn ψ_t (Set.Icc 0 T_bar) →
      Tendsto (fun r => ∫ t in (0 : ℝ)..T_bar, alphaExt (η r) t g * ψ_t t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T_bar, alphaStar t g * ψ_t t)) := fun g ψ_t hψt => by
    have hcr : ∀ r, (∫ t in (0 : ℝ)..T_bar, u (η r) t (e g) * ψ_t t) =
        ∫ t in (0 : ℝ)..T_bar, alphaExt (η r) t g * ψ_t t := fun r => by
      simp only [u, e.symm_apply_apply]
    have hcl : (∫ t in (0 : ℝ)..T_bar, u_lim t (e g) * ψ_t t) =
        ∫ t in (0 : ℝ)..T_bar, alphaStar t g * ψ_t t := by
      rw [intervalIntegral.integral_of_le hTbar_pos.le,
        intervalIntegral.integral_of_le hTbar_pos.le]
      refine integral_congr_ae ?_; rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [hu_ae] with t ht; simp only [alphaStar, ht]
    simpa only [hcr, hcl] using hweak (e g) ψ_t hψt
  have hweak_sub : ∀ (g : G) (c d : ℝ), c ∈ Set.Icc 0 T_bar → d ∈ Set.Icc 0 T_bar → c ≤ d →
      ∀ (ψ_t : ℝ → ℝ), IntegrableOn ψ_t (Set.Icc 0 T_bar) →
      Tendsto (fun r => ∫ t in c..d, alphaExt (η r) t g * ψ_t t) atTop
        (𝓝 (∫ t in c..d, alphaStar t g * ψ_t t)) := fun g c d hc hd hcd ψ_t hψt => by
    simpa only [smul_eq_mul] using Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul (R := 1)
      hTbar_pos.le hc hd hcd
      (fun r => (Measurable.ite measurableSet_Iic ((p (ψ (η r))).halpha_meas g)
        measurable_const).aestronglyMeasurable)
      (fun r => (halpha_r_mem r).mono fun t ht => by
        rw [abs_of_nonneg (ht.1 g)]
        exact (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ g)).trans_eq ht.2)
      (halpha_meas g).aestronglyMeasurable
      (halpha_s_mem.mono fun t ht => by
        rw [abs_of_nonneg (ht.1 g)]
        exact (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ g)).trans_eq ht.2)
      (hweak_g g) hψt
  let φ := ψ ∘ η
  have hT_tend_φ : Tendsto (fun r => (p (φ r)).horizon) atTop (𝓝 zStar.horizon) :=
    hT_tend.comp hη_mono.tendsto_atTop
  have hz_unif_φ : TendstoUniformlyOn (fun r => clampedPath (p (φ r)).toDepthTrajectory)
      zStar.z atTop (Set.Icc 0 T_bar) := Metric.tendstoUniformlyOn_iff.mpr fun ε hε => by
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hz_unif ε hε)
    exact Filter.eventually_atTop.mpr
      ⟨N₀, fun r hr t ht => hN₀ (η r) (hr.trans (hη_mono.id_le r)) t ht⟩
  let pStar : RelaxedProfile m :=
    { toDepthTrajectory := zStar, alpha := alphaStar, halpha_meas := halpha_meas,
      halpha_nonneg := (ae_restrict_of_ae_restrict_of_subset hsub_TStar halpha_s_mem).mono
        fun _ ht => ht.1,
      halpha_sum := (ae_restrict_of_ae_restrict_of_subset hsub_TStar halpha_s_mem).mono
        fun _ ht => ht.2,
      halpha_supp := alpha_support_closed_ae (p := fun r => p (φ r))
        (alphaExt := fun r => alphaExt (η r)) zStar hzStar_le hT_tend_φ hz_unif_φ
        (fun r t ht g => by
          dsimp only [alphaExt]
          split_ifs with h1 h2
          · rfl
          · exact absurd ht h1
          · exact absurd ht h1)
        halpha_meas halpha_s_mem (fun g c d hc hd hcd => by
          simpa only [mul_one] using hweak_sub g c d hc hd hcd (fun _ => 1)
            (integrableOn_const (hs := measure_Icc_lt_top.ne))) }
  let qExt : ℕ → ℝ → ℝ := fun r s =>
    ∑ g : G, alphaExt (η r) s g * m.inspiredInert g (clampedPath (p (φ r)).toDepthTrajectory s)
  let qStar : ℝ → ℝ := fun s => ∑ g : G, alphaStar s g * m.inspiredInert g (pStar.z s)
  set Qmax : ℝ := m.ambientPressure m.zMax - m.w
  have hqExt_meas : ∀ r, Measurable (qExt r) := fun r =>
    Finset.measurable_sum Finset.univ fun g _ =>
      (Measurable.ite measurableSet_Iic ((p (φ r)).halpha_meas g) measurable_const).mul
        (measurable_const.mul (((measurable_const.add (measurable_const.mul
          (clampedPath_measurable (p (φ r)).toDepthTrajectory))).sub measurable_const)))
  have hqExt_bi : ∀ r, (∀ᵐ s ∂volume.restrict (Set.Icc 0 T_bar), 0 ≤ qExt r s ∧ qExt r s ≤ Qmax) ∧
      IntervalIntegrable (qExt r) volume 0 T_bar := fun r => simplex_q_bdd_int hTbar_pos.le
    (hqExt_meas r).aestronglyMeasurable (halpha_r_mem r)
    (fun s _ => clampedPath_range (p (φ r)).toDepthTrajectory s)
  have hint_pt : ∀ (i : Fin m.n) (t : ℝ), t ∈ Set.Icc 0 T_bar →
      Tendsto (fun r => ∫ s in (0 : ℝ)..t, Real.exp (m.rateConst i * s) * qExt r s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, Real.exp (m.rateConst i * s) * qStar s)) := fun i t ht => by
    set k := m.rateConst i; have hk_pos : 0 < k := m.rateConst_pos i
    set C_i := Real.exp (k * T_bar) * Qmax
    have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T_bar := Set.Icc_subset_Icc_right ht.2
    let ψg : G → ℝ → ℝ := fun g s => Real.exp (k * s) * m.inspiredInert g (pStar.z s)
    have hcont_g : ∀ g : G, ContinuousOn (ψg g) (Set.Icc 0 T_bar) := fun g =>
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul
          hz_cont_bar)).sub continuousOn_const))
    have hψ_b : ∀ g : G, ∀ s ∈ Set.Icc 0 T_bar, |ψg g s| ≤ C_i := fun g s hs => by
      have hz_s := hz_range_bar s hs
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (m.inspiredInert_nonneg g hz_s.1)]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hk_pos.le))
        (m.inspiredInert_le hz_s.1 hz_s.2) (m.inspiredInert_nonneg g hz_s.1) (Real.exp_pos _).le
    let qMid : ℕ → ℝ → ℝ := fun r s => ∑ g : G, alphaExt (η r) s g * m.inspiredInert g (pStar.z s)
    have hqMid_int : ∀ r (g : G), IntervalIntegrable (fun s =>
        alphaExt (η r) s g * ψg g s) volume 0 t := fun r g =>
      simplex_mul_cont_intervalIntegrable ht
        (Measurable.ite measurableSet_Iic ((p (φ r)).halpha_meas g) measurable_const)
        ((halpha_r_mem r).mono fun _ hm => ⟨hm.1 g, (Finset.single_le_sum (fun g' _ => hm.1 g')
          (Finset.mem_univ g)).trans_eq hm.2⟩) (hcont_g g) (hψ_b g)
    have hqS_g : ∀ g : G, IntervalIntegrable (fun s => alphaStar s g * ψg g s) volume 0 t :=
      fun g => simplex_mul_cont_intervalIntegrable ht (halpha_meas g)
        (halpha_s_mem.mono fun _ hm => ⟨hm.1 g, (Finset.single_le_sum (fun g' _ => hm.1 g')
          (Finset.mem_univ g)).trans_eq hm.2⟩) (hcont_g g) (hψ_b g)
    have hsum_eq : ∀ (w : ℝ → G → ℝ) (qw : ℝ → ℝ),
        (∀ s, qw s = ∑ g : G, w s g * m.inspiredInert g (pStar.z s)) →
        (∀ g, IntervalIntegrable (fun s => w s g * ψg g s) volume 0 t) →
        (∫ s in (0 : ℝ)..t, Real.exp (k * s) * qw s) =
          ∑ g : G, ∫ s in (0 : ℝ)..t, w s g * ψg g s := fun w qw hqw hwi => by
      rw [show (fun s => Real.exp (k * s) * qw s) = fun s => ∑ g : G, w s g * ψg g s from by
        ext s; rw [hqw, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by dsimp only [ψg]; ring]
      exact intervalIntegral.integral_finsetSum fun g _ => hwi g
    have hweak_mid : Tendsto (fun r => ∫ s in (0 : ℝ)..t, Real.exp (k * s) * qMid r s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, Real.exp (k * s) * qStar s)) := by
      have h1 : ∀ r, (∫ s in (0 : ℝ)..t, Real.exp (k * s) * qMid r s) =
          ∑ g : G, ∫ s in (0 : ℝ)..t, alphaExt (η r) s g * ψg g s :=
        fun r => hsum_eq _ _ (fun _ => rfl) (hqMid_int r)
      have h2 : (∫ s in (0 : ℝ)..t, Real.exp (k * s) * qStar s) =
          ∑ g : G, ∫ s in (0 : ℝ)..t, alphaStar s g * ψg g s :=
        hsum_eq _ _ (fun _ => rfl) hqS_g
      simp_rw [h1, h2]
      exact tendsto_finsetSum Finset.univ fun g _ => hweak_sub g 0 t
        (Set.left_mem_Icc.mpr hTbar_pos.le) ht ht.1 _ (hcont_g g).integrableOn_Icc
    have hdiff_zero : Tendsto (fun r => (∫ s in (0 : ℝ)..t, Real.exp (k * s) * qExt r s) -
        ∫ s in (0 : ℝ)..t, Real.exp (k * s) * qMid r s) atTop (𝓝 0) := by
      have hqM_sum : ∀ r, IntervalIntegrable (fun s => Real.exp (k * s) * qMid r s) volume 0 t :=
        fun r => by
          rw [show (fun s => Real.exp (k * s) * qMid r s) = fun s => ∑ g : G,
            alphaExt (η r) s g * ψg g s from by
              ext s; simp only [qMid, ψg, Finset.mul_sum]
              exact Finset.sum_congr rfl fun g _ => by ring]
          have hsum : IntervalIntegrable (∑ g : G, fun s => alphaExt (η r) s g * ψg g s)
              volume 0 t := IntervalIntegrable.sum Finset.univ fun g _ => hqMid_int r g
          convert hsum using 1; ext s; simp
      have hqE_sub : ∀ r, IntervalIntegrable (fun s => Real.exp (k * s) * qExt r s) volume 0 t :=
        fun r => ((hqExt_bi r).2.continuousOn_mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousOn).mono_set
          (Set.uIcc_of_le hTbar_pos.le ▸ Set.uIcc_of_le ht.1 ▸ hsub_t)
      refine squeeze_zero_norm (fun r => by
        rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub (hqE_sub r) (hqM_sum r)]) ?_
      rw [Metric.tendsto_atTop]; intro ε hε
      have hgam := m.hgamma
      have ht0 := ht.1
      have hdpos : 0 < Real.exp (k * T_bar) * m.gamma * (t + 1) + 1 := by positivity
      set η_z := ε / (Real.exp (k * T_bar) * m.gamma * (t + 1) + 1)
      have hηz_pos : 0 < η_z := div_pos hε hdpos
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hz_unif_φ η_z hηz_pos)
      refine ⟨R, fun r hr => ?_⟩; rw [Real.dist_eq, sub_zero, abs_abs]
      have hle_int : |∫ s in (0 : ℝ)..t, (Real.exp (k * s) * qExt r s -
          Real.exp (k * s) * qMid r s)| ≤ t * (Real.exp (k * T_bar) * m.gamma * η_z) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
          intervalIntegrable_const).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul,
            sub_zero])
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (halpha_r_mem r)] with s hsm_all hs
        have hs_bar := hsub_t (Set.Ioc_subset_Icc_self hs)
        have hsm := hsm_all hs_bar
        have hz_d := hR r hr s hs_bar; rw [dist_comm, Real.dist_eq] at hz_d
        have hq_d : |qExt r s - qMid r s| ≤ m.gamma * η_z := by
          dsimp only [qExt, qMid]; rw [← Finset.sum_sub_distrib]
          calc
            |∑ g : G, (alphaExt (η r) s g * m.inspiredInert g
                (clampedPath (p (φ r)).toDepthTrajectory s) -
              alphaExt (η r) s g * m.inspiredInert g (pStar.z s))|
            _ ≤ ∑ g : G, |alphaExt (η r) s g * m.inspiredInert g
                  (clampedPath (p (φ r)).toDepthTrajectory s) -
                alphaExt (η r) s g * m.inspiredInert g (pStar.z s)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ g : G, alphaExt (η r) s g * (m.gamma * η_z) := by
              refine Finset.sum_le_sum fun g _ => ?_
              have hdiff_i : |m.inspiredInert g (clampedPath (p (φ r)).toDepthTrajectory s) -
                  m.inspiredInert g (pStar.z s)| ≤ m.gamma * η_z :=
                (inspiredInert_lip m g _ _).trans (mul_le_mul_of_nonneg_left hz_d.le m.hgamma.le)
              rw [← mul_sub, abs_mul, abs_of_nonneg (hsm.1 g)]
              exact mul_le_mul_of_nonneg_left hdiff_i (hsm.1 g)
            _ = m.gamma * η_z := by rw [← Finset.sum_mul, hsm.2, one_mul]
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_bar.2 hk_pos.le))
          hq_d (abs_nonneg _) (Real.exp_pos _).le
      have hpos_prod : 0 ≤ Real.exp (k * T_bar) * m.gamma * η_z :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le m.hgamma.le) hηz_pos.le
      have h1 : t * (Real.exp (k * T_bar) * m.gamma * η_z) ≤
          (t + 1) * (Real.exp (k * T_bar) * m.gamma * η_z) := by nlinarith
      have h2 : (Real.exp (k * T_bar) * m.gamma * (t + 1)) * η_z < ε := by
        dsimp only [η_z]; rw [mul_div_assoc', div_lt_iff₀ hdpos]; nlinarith
      linarith
    simpa only [sub_add_cancel, zero_add] using hdiff_zero.add hweak_mid
  have hP_toLp : ∀ q t, m.tissuePath q t =
      WithLp.toLp 2 (fun i => tissueCoord (m.rateConst i) (m.pInit i) q t) := fun q t => by
    ext i; exact m.tissuePath_apply q t i
  have hP_pt : ∀ t ∈ Set.Icc 0 T_bar,
      Tendsto (fun r => m.tissuePath (qExt r) t) atTop (𝓝 (m.tissuePath qStar t)) := fun t ht => by
    simp_rw [hP_toLp]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin m.n => ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i => ?_)
    simp_rw [tissueCoord_eq_exp_mul]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add ((hint_pt i t ht).const_mul _))
  have hP_eq_r : ∀ r, ∀ t ∈ Set.Icc 0 (p (φ r)).horizon,
      (p (φ r)).tissueState t = m.tissuePath (qExt r) t := fun r t ht => by
    ext i; rw [relaxed_tissueState_eq, m.tissuePath_apply, m.tissuePath_apply,
      tissueCoord_eq_exp_mul, tissueCoord_eq_exp_mul]
    congr 3; refine intervalIntegral.integral_congr fun s hs => ?_
    have hs_Icc : s ∈ Set.Icc 0 (p (φ r)).horizon :=
      Set.uIcc_of_le ht.1 ▸ hs |> fun h => ⟨h.1, h.2.trans ht.2⟩
    congr 1; dsimp only [qExt]; rw [relaxed_drivingInput_eq]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp only [alphaExt]
    split_ifs with h1 h2
    · rw [clampedPath_eq_on _ hs_Icc]; rfl
    · exact absurd hs_Icc.2 h1
    · exact absurd hs_Icc.2 h1
  have hterm_tend : Tendsto (fun r => m.psi ((p (φ r)).tissueState (p (φ r)).horizon)) atTop
      (𝓝 (m.psi (pStar.tissueState pStar.horizon))) := by
    have hP_lim : Tendsto (fun r => (p (φ r)).tissueState (p (φ r)).horizon) atTop
        (𝓝 (pStar.tissueState pStar.horizon)) := by
      have h_eq : ∀ r, (p (φ r)).tissueState (p (φ r)).horizon =
          m.tissuePath (qExt r) (p (φ r)).horizon := fun r =>
        hP_eq_r r _ (Set.right_mem_Icc.mpr (p (φ r)).hhorizon)
      simp_rw [h_eq, hP_toLp]
      refine ((PiLp.continuous_toLp 2 (fun _ : Fin m.n => ℝ)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun i => ?_)).trans (by simp only [relaxed_tissueState_eq]; rfl)
      set k := m.rateConst i; have hk_pos : 0 < k := m.rateConst_pos i
      set C_i := Real.exp (k * T_bar) * Qmax
      have hint_r : ∀ r, IntervalIntegrable (fun s => Real.exp (k * s) * qExt r s) volume 0 T_bar :=
        fun r => (hqExt_bi r).2.continuousOn_mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have htail_I : Tendsto (fun r => (∫ s in (0 : ℝ)..(p (φ r)).horizon,
          Real.exp (k * s) * qExt r s) -
          ∫ s in (0 : ℝ)..zStar.horizon, Real.exp (k * s) * qExt r s) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun r => ?_) (by simpa only [sub_self, norm_zero, mul_zero] using
          ((hT_tend_φ.sub (tendsto_const_nhds (x := zStar.horizon))).norm).const_mul C_i)
        rw [intervalIntegral.integral_interval_sub_left
          ((hint_r r).mono_set (Set.uIcc_of_le hTbar_pos.le ▸
            Set.uIcc_of_le (p (φ r)).hhorizon ▸ Set.Icc_subset_Icc_right (hp_le (φ r))))
          ((hint_r r).mono_set (Set.uIcc_of_le hTbar_pos.le ▸
            Set.uIcc_of_le pStar.hhorizon ▸ hsub_TStar))]
        refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
        have hsub_u : Set.uIoc zStar.horizon (p (φ r)).horizon ⊆ Set.Icc 0 T_bar :=
          Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ⟨zStar.hhorizon, hzStar_le⟩
            ⟨(p (φ r)).hhorizon, hp_le (φ r)⟩)
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hqExt_bi r).1] with s hs hsu
        have hm := hsub_u hsu
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hs hm).1]
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm.2 hk_pos.le))
          (hs hm).2 (hs hm).1 (Real.exp_pos _).le
      have hI_lim : Tendsto (fun r => ∫ s in (0 : ℝ)..(p (φ r)).horizon,
          Real.exp (k * s) * qExt r s) atTop
          (𝓝 (∫ s in (0 : ℝ)..zStar.horizon, Real.exp (k * s) * qStar s)) := by
        have hpt := hint_pt i zStar.horizon ⟨zStar.hhorizon, hzStar_le⟩
        change Tendsto (fun r => ∫ s in (0 : ℝ)..zStar.horizon, Real.exp (k * s) * qExt r s)
          atTop (𝓝 (∫ s in (0 : ℝ)..zStar.horizon, Real.exp (k * s) * qStar s)) at hpt
        simpa only [sub_add_cancel, zero_add] using htail_I.add hpt
      simp_rw [tissueCoord_eq_exp_mul]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto _ |>.comp
        hT_tend_φ).mul (tendsto_const_nhds.add (hI_lim.const_mul k))
    exact (m.hpsi_cont _ (pStar.tissueState_mem_nonnegOrthant
      (Set.right_mem_Icc.mpr pStar.hhorizon))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hP_lim
        (Eventually.of_forall fun r => (p (φ r)).tissueState_mem_nonnegOrthant
          (Set.right_mem_Icc.mpr (p (φ r)).hhorizon)))
  have hrun_tend := runningPenalty_integral_tendsto hTbar_pos
    (fun r => (p (φ r)).toDepthTrajectory) zStar (fun r => hp_le (φ r)) hzStar_le
    hz_range_bar hT_tend_φ hz_unif_φ hqExt_bi hP_pt
  have hrun_eq_r : ∀ r, (∫ t in (0 : ℝ)..(p (φ r)).horizon,
      m.runningPenalty ((p (φ r)).z t) ((p (φ r)).tissueState t)) =
      ∫ t in (0 : ℝ)..(p (φ r)).horizon,
        m.runningPenalty ((p (φ r)).z t) (m.tissuePath (qExt r) t) := fun r =>
    intervalIntegral.integral_congr fun t ht => by
      rw [hP_eq_r r t (Set.uIcc_of_le (p (φ r)).hhorizon ▸ ht)]
  refine ⟨φ, pStar, hψ_mono.comp hη_mono, hT_tend_φ, ?_⟩
  simp_rw [relaxed_totalRisk_eq, hrun_eq_r]; exact hrun_tend.add hterm_tend

/-! ## Existence and Exact Pure Gas Recovery (`lem:existence`) -/

/-- Pointwise minimum-inert purification of a relaxed profile preserving trajectory, weakly
improving total risk and scalarized cost, and realizing finitely many constant-gas switch
intervals (`thm:gas-envelope`, `lem:existence`, `prop:frontier`). -/
theorem toEnvelope_of_relaxed [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (p : RelaxedProfile m) :
    ∃ pPure : PureProfile m, pPure.toDepthTrajectory = p.toDepthTrajectory ∧
      (∀ t ∈ Set.Icc 0 pPure.horizon, pPure.g t = m.envelopeSelector (pPure.z t)) ∧
      (∀ t ∈ Set.Icc 0 pPure.horizon, m.IsMinInertGas (pPure.z t) (pPure.g t)) ∧
      pPure.totalRisk ≤ p.totalRisk ∧
      (∀ {lam : ℝ}, 0 ≤ lam → pPure.scalarCost lam ≤ p.scalarCost lam) ∧
      ∃ (M : ℕ) (t : Fin (M + 1) → ℝ), Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = pPure.horizon ∧
        ∀ k : Fin M, ∃ g : G, ∀ s ∈ Set.Ioo (t k.castSucc) (t k.succ), pPure.g s = g := by
  let pPure : PureProfile m :=
    { toDepthTrajectory := p.toDepthTrajectory
      g := fun t => m.envelopeSelector (clampedPath p.toDepthTrajectory t)
      hg_meas := m.envelopeSelector_measurable.comp (clampedPath_measurable p.toDepthTrajectory)
      hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
        rw [clampedPath_eq_on p.toDepthTrajectory ht]
        exact (m.envelopeSelector_isMinInertGas (p.hz_range t ht)).1 }
  have hsel : ∀ t ∈ Set.Icc 0 pPure.horizon, pPure.g t = m.envelopeSelector (pPure.z t) :=
    fun t ht => congrArg m.envelopeSelector (clampedPath_eq_on p.toDepthTrajectory ht)
  have hmin : ∀ t ∈ Set.Icc 0 pPure.horizon, m.IsMinInertGas (pPure.z t) (pPure.g t) :=
    fun t ht => hsel t ht ▸ m.envelopeSelector_isMinInertGas (p.hz_range t ht)
  have hdom := gasEnvelope_dominance_of_selector p pPure rfl
    ((ae_restrict_mem measurableSet_Icc).mono hmin)
  obtain ⟨M, t, ht_mono, ht0, htM, hconst⟩ :=
    m.envelopeSelector_finite_switches pPure.toDepthTrajectory
  refine ⟨pPure, rfl, hsel, hmin, hdom.2.2.1, hdom.2.2.2, M, t, ht_mono, ht0, htM, fun k => ?_⟩
  obtain ⟨g, hg⟩ := hconst k; refine ⟨g, fun s hs => ?_⟩
  rw [hsel s ⟨(ht0 ▸ ht_mono (Fin.zero_le k.castSucc)).trans hs.1.le,
    hs.2.le.trans (htM ▸ ht_mono (Fin.le_last k.succ))⟩]; exact hg s hs

private lemma tendsto_sInf_seq {S : Set ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hS : BddBelow S)
    {v : ℕ → ℝ} (hv_mem : ∀ k, v k ∈ S) (hv_lt : ∀ k, v k < sInf S + 1 / ((k : ℝ) + 1)) :
    Tendsto (fun r => v (φ r)) atTop (𝓝 (sInf S)) := by
  have hdiv : Tendsto (fun r => (1 : ℝ) / ((φ r : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hhi : Tendsto (fun r => sInf S + 1 / ((φ r : ℝ) + 1)) atTop (𝓝 (sInf S)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Eventually.of_forall fun r => csInf_le hS (hv_mem (φ r)))
    (Eventually.of_forall fun r => (hv_lt (φ r)).le)

/-- Existence of a relaxed optimal profile for `(P_λ)` for every `0 ≤ λ` (`lem:existence`). -/
theorem exists_relaxedScalarOptimal (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {lam : ℝ} (hlam : 0 ≤ lam) : ∃ p : RelaxedProfile m, IsRelaxedScalarOptimal lam p := by
  classical
  rcases m.hzStart.1.eq_or_lt with hz0 | hzS
  · refine ⟨(noHoldProfile m).toRelaxed, fun q => ?_⟩
    have hT0 : (noHoldProfile m).toRelaxed.horizon = 0 :=
      (noHoldProfile m).toDepthTrajectory.horizon_eq_zero_iff.mpr hz0.symm
    have hqT0 : q.horizon = 0 := q.toDepthTrajectory.horizon_eq_zero_iff.mpr hz0.symm
    have hR0 : (noHoldProfile m).toRelaxed.totalRisk = m.psi m.pInit := by
      rw [relaxed_totalRisk_eq, hT0]; simp [relaxed_tissueState_eq]
    have hqR0 : q.totalRisk = m.psi m.pInit := by
      rw [relaxed_totalRisk_eq, hqT0]; simp [relaxed_tissueState_eq]
    simp only [relaxed_scalarCost_eq, hT0, hqT0, hR0, hqR0, le_rfl]
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · refine ⟨(noHoldProfile m).toRelaxed, fun q => ?_⟩
    simp only [relaxed_scalarCost_eq, zero_mul, add_zero, PureProfile.toRelaxed_horizon,
      noHoldProfile_horizon]
    exact q.toDepthTrajectory.horizon_ge_transit m.hzDotMax.le
  let S : Set ℝ := {v : ℝ | ∃ q : RelaxedProfile m, q.scalarCost lam = v}
  have hS_bdd : BddBelow S :=
    ⟨0, fun _ ⟨q, hq⟩ => hq ▸ q.hhorizon.trans (q.horizon_le_scalarCost hlam)⟩
  have hex : ∀ k : ℕ, ∃ q : RelaxedProfile m, q.scalarCost lam < sInf S + 1 / ((k : ℝ) + 1) :=
    fun k => by
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := (csInf_lt_iff hS_bdd ⟨_, (noHoldProfile m).toRelaxed, rfl⟩).mp
        (lt_add_of_pos_right (sInf S) (by positivity : 0 < 1 / ((k : ℝ) + 1)))
      exact ⟨q, hq⟩
  choose p hp using hex
  have hp_le : ∀ k, (p k).horizon ≤ sInf S + 1 := fun k => by
    have hle1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hcost := (p k).horizon_le_scalarCost hlam
    have hpk := (hp k).le
    linarith
  obtain ⟨φ, pStar, hφ_mono, hT_tend, hR_tend⟩ := exists_subseq_limit_relaxedProfile hzS p hp_le
  have hJ_tend : Tendsto (fun r => (p (φ r)).scalarCost lam) atTop (𝓝 (pStar.scalarCost lam)) := by
    simp_rw [relaxed_scalarCost_eq]; exact hT_tend.add (hR_tend.const_mul lam)
  exact ⟨pStar, fun q => (tendsto_nhds_unique hJ_tend (tendsto_sInf_seq hφ_mono hS_bdd
    (fun k => ⟨p k, rfl⟩) hp)).symm ▸ csInf_le hS_bdd ⟨q, rfl⟩⟩

/-- Existence of a pure minimum-inert optimal profile for `(P_λ)` with finitely many switch
intervals for every `0 ≤ λ` (`lem:existence`). -/
theorem exists_pureScalarOptimal (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ p : PureProfile m, IsScalarOptimal lam p ∧
      (∀ t ∈ Set.Icc 0 p.horizon, p.g t = m.envelopeSelector (p.z t)) ∧
      (∀ t ∈ Set.Icc 0 p.horizon, m.IsMinInertGas (p.z t) (p.g t)) ∧
      ∃ (M : ℕ) (t : Fin (M + 1) → ℝ), Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
        ∀ k : Fin M, ∃ g : G, ∀ s ∈ Set.Ioo (t k.castSucc) (t k.succ), p.g s = g := by
  classical
  obtain ⟨pRel, hpRel⟩ := exists_relaxedScalarOptimal m hlam
  obtain ⟨pPure, _, hsel, hmin, _, hcost, M, t, ht_mono, ht0, htM, hconst⟩ :=
    toEnvelope_of_relaxed pRel
  refine ⟨pPure, fun q => (hcost hlam).trans ?_, hsel, hmin, M, t, ht_mono, ht0, htM, hconst⟩
  simpa only [PureProfile.toRelaxed_scalarCost] using hpRel q.toRelaxed

/-- Existence of a relaxed optimal profile for any feasible capped problem `(P_cap)`
(`lem:existence`). -/
theorem exists_relaxedCappedOptimal (m : DecompressionModel G) [Fintype G]
    {rho : ℝ} (hfeas : ∃ q : RelaxedProfile m, q.totalRisk ≤ rho) :
    ∃ p : RelaxedProfile m, IsRelaxedCappedOptimal rho p := by
  classical
  obtain ⟨q₀, hq₀⟩ := hfeas
  rcases m.hzStart.1.eq_or_lt with hz0 | hzS
  · refine ⟨q₀, hq₀, fun q _ => ?_⟩
    rw [q₀.toDepthTrajectory.horizon_eq_zero_iff.mpr hz0.symm]; exact q.hhorizon
  let S : Set ℝ := {T : ℝ | ∃ q : RelaxedProfile m, q.totalRisk ≤ rho ∧ q.horizon = T}
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨q, _, hq⟩ => hq ▸ q.hhorizon⟩
  have hex : ∀ k : ℕ, ∃ q : RelaxedProfile m,
      q.totalRisk ≤ rho ∧ q.horizon < sInf S + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨_, ⟨q, hqr, rfl⟩, hq⟩ := (csInf_lt_iff hS_bdd ⟨q₀.horizon, q₀, hq₀, rfl⟩).mp
      (lt_add_of_pos_right (sInf S) (by positivity : 0 < 1 / ((k : ℝ) + 1)))
    exact ⟨q, hqr, hq⟩
  choose p hp_risk hp_hor using hex
  have hp_le : ∀ k, (p k).horizon ≤ sInf S + 1 := fun k => by
    have hle1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hpk := (hp_hor k).le
    linarith
  obtain ⟨φ, pStar, hφ_mono, hT_tend, hR_tend⟩ := exists_subseq_limit_relaxedProfile hzS p hp_le
  exact ⟨pStar, le_of_tendsto hR_tend (Eventually.of_forall fun r => hp_risk (φ r)),
    fun q hq => (tendsto_nhds_unique hT_tend (tendsto_sInf_seq hφ_mono hS_bdd
      (fun k => ⟨p k, hp_risk k, rfl⟩) hp_hor)).symm ▸ csInf_le hS_bdd ⟨q, hq, rfl⟩⟩

/-- Existence of a pure minimum-inert optimal profile for `(P_cap)` from relaxed feasibility,
preserving `R ≤ ρ` and having finitely many switch intervals (`lem:existence`). -/
theorem exists_pureCappedOptimal_of_relaxed (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {rho : ℝ} (hfeas : ∃ q : RelaxedProfile m, q.totalRisk ≤ rho) :
    ∃ p : PureProfile m, IsCappedOptimal rho p ∧
      (∀ t ∈ Set.Icc 0 p.horizon, p.g t = m.envelopeSelector (p.z t)) ∧
      (∀ t ∈ Set.Icc 0 p.horizon, m.IsMinInertGas (p.z t) (p.g t)) ∧
      ∃ (M : ℕ) (t : Fin (M + 1) → ℝ), Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
        ∀ k : Fin M, ∃ g : G, ∀ s ∈ Set.Ioo (t k.castSucc) (t k.succ), p.g s = g := by
  classical
  obtain ⟨pRel, hpRel⟩ := exists_relaxedCappedOptimal m hfeas
  obtain ⟨pPure, hpath, hsel, hmin, hrisk, _, M, t, ht_mono, ht0, htM, hconst⟩ :=
    toEnvelope_of_relaxed pRel
  have hhor : pPure.horizon = pRel.horizon := congrArg DepthTrajectory.horizon hpath
  refine ⟨pPure, ⟨hrisk.trans hpRel.1, fun q hq => hhor ▸ hpRel.2 q.toRelaxed ?_⟩,
    hsel, hmin, M, t, ht_mono, ht0, htM, hconst⟩
  simpa only [PureProfile.toRelaxed_totalRisk] using hq

/-- Existence of a pure minimum-inert optimal profile for any feasible capped problem `(P_cap)`,
preserving `R ≤ ρ` and having finitely many switch intervals (`lem:existence`). -/
theorem exists_pureCappedOptimal (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {rho : ℝ} (hfeas : ∃ q : PureProfile m, q.totalRisk ≤ rho) :
    ∃ p : PureProfile m, IsCappedOptimal rho p ∧
      (∀ t ∈ Set.Icc 0 p.horizon, p.g t = m.envelopeSelector (p.z t)) ∧
      (∀ t ∈ Set.Icc 0 p.horizon, m.IsMinInertGas (p.z t) (p.g t)) ∧
      ∃ (M : ℕ) (t : Fin (M + 1) → ℝ), Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
        ∀ k : Fin M, ∃ g : G, ∀ s ∈ Set.Ioo (t k.castSucc) (t k.succ), p.g s = g := by
  classical
  obtain ⟨q, hq⟩ := hfeas
  exact exists_pureCappedOptimal_of_relaxed m
    ⟨q.toRelaxed, by simpa only [PureProfile.toRelaxed_totalRisk] using hq⟩

end
end Papers.arxiv_2510_17551
end
