module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Lederer, Anne Sabourin, Mahsa
   Taheri, "Adaptive tail index estimation: minimal assumptions and non-asymptotic guarantees",
   arXiv:2505.22371 (v2), https://arxiv.org/abs/2505.22371. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2505_22371.TailQuantile

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Counterexample Distribution with Support Holes Refuting Standardized Karamata Representation

Constructs the heavy-tailed support-hole Pareto distribution via
`X = ⌊Z ^ s⌋₊ ^ (1 / s) + (Z - ⌊Z ^ s⌋₊ ^ (1 / s)) / 2` for `Z ~ Pareto(1 / γ)` (`γ > 0`,
`s ∈ (0, 1]`) under standard Lean axioms. Proves discrepancy oscillation limits, zero mass on gap
intervals, continuous CDF, piecewise survival and density formulas, non-convergent von Mises hazard
ratio, regular variation of survival, and `tailQuantile` jump discontinuities refuting
`IsStandardKaramataTailQuantile` and `IsVonMisesTailQuantile` while satisfying
`IsLogKaramataTailQuantile`.

## Main declarations

* `holeBase`, `holeDiscrepancy`, `holeTransform`, `holeActiveInterval`, `holeGapInterval`,
  `holeParetoMeasure`, `holeParetoDensity`
* `liminf_holeDiscrepancy_ratio_eq_zero`, `limsup_holeDiscrepancy_ratio_eq_one`,
  `holeParetoMeasure_biUnion_holeGapInterval_eq_zero`, `continuous_cdf_holeParetoMeasure`,
  `survivalFun_holeParetoMeasure_active`, `survivalFun_holeParetoMeasure_gap_closure`
* `not_exists_tendsto_vonMisesRatio_holePareto`, `isRegularlyVarying_survivalFun_holeParetoMeasure`,
  `not_continuousAt_tailQuantile_holeParetoMeasure`,
  `not_isStandardKaramataTailQuantile_holePareto`, `not_isVonMisesTailQuantile_holePareto`,
  `exists_isLogKaramataTailQuantile_holePareto`, `counterexample_holePareto_piecewise_displays`

## Source correspondence & errata

Corresponds to `arXiv:2505.22371v2`, `Appendix.tex` `\label{sec:counterExample}`. See
`counterexample_holePareto_piecewise_displays` and `README.md#formalization-notes` regarding
the gap-interval piecewise generative and CDF displays in `Appendix.tex` lines 98–112.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2505_22371

/-! ### 1. Generative Construction and Discrepancy Oscillation -/

/-- Grid floor base `⌊z ^ s⌋₊ ^ (1 / s)` on `[1, ∞)` (totalized to `0` for `z < 1`). -/
noncomputable def holeBase (s z : ℝ) : ℝ := if z < 1 then 0 else ((⌊z ^ s⌋₊ : ℝ)) ^ (1 / s)
lemma holeBase_def (s z : ℝ) :
    holeBase s z = if z < 1 then 0 else ((⌊z ^ s⌋₊ : ℝ)) ^ (1 / s) := by rfl
/-- Discrepancy function `r(z) = z - holeBase s z` measuring distance to the grid point below. -/
noncomputable def holeDiscrepancy (s z : ℝ) : ℝ := z - holeBase s z
lemma holeDiscrepancy_def (s z : ℝ) : holeDiscrepancy s z = z - holeBase s z := by rfl
/-- Generative contraction `X = holeBase s Z + holeDiscrepancy s Z / 2` creating support holes. -/
noncomputable def holeTransform (s z : ℝ) : ℝ := holeBase s z + holeDiscrepancy s z / 2
lemma holeTransform_def (s z : ℝ) :
    holeTransform s z = holeBase s z + holeDiscrepancy s z / 2 := by rfl
/-- Active support interval `I_n = [n ^ (1 / s), (n ^ (1 / s) + (n + 1) ^ (1 / s)) / 2]`. -/
noncomputable def holeActiveInterval (s : ℝ) (n : ℕ) : Set ℝ :=
  Icc ((n : ℝ) ^ (1 / s)) (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2)
lemma holeActiveInterval_def (s : ℝ) (n : ℕ) : holeActiveInterval s n =
    Icc ((n : ℝ) ^ (1 / s)) (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2) := by rfl
/-- Open support-hole interval `J_n` between `(n^(1/s) + (n+1)^(1/s)) / 2` and `(n+1)^(1/s)`. -/
noncomputable def holeGapInterval (s : ℝ) (n : ℕ) : Set ℝ :=
  Ioo (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2) (((n + 1 : ℕ) : ℝ) ^ (1 / s))
lemma holeGapInterval_def (s : ℝ) (n : ℕ) : holeGapInterval s n =
    Ioo (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2)
      (((n + 1 : ℕ) : ℝ) ^ (1 / s)) := by rfl
/-- Law of `X = holeTransform s Z` for `Z ~ paretoMeasure 1 (1 / γ)`. -/
noncomputable def holeParetoMeasure (γ s : ℝ) : Measure ℝ :=
  (paretoMeasure 1 (1 / γ)).map (holeTransform s)
lemma holeParetoMeasure_def (γ s : ℝ) :
    holeParetoMeasure γ s = (paretoMeasure 1 (1 / γ)).map (holeTransform s) := by rfl
/-- Piecewise density of `holeParetoMeasure γ s` on active interiors, zero elsewhere. -/
noncomputable def holeParetoDensity (γ s x : ℝ) : ℝ :=
  if 1 ≤ x ∧ ((⌊x ^ s⌋₊ : ℝ)) ^ (1 / s) < x ∧
      x < (((⌊x ^ s⌋₊ : ℝ)) ^ (1 / s) + (((⌊x ^ s⌋₊ + 1 : ℕ) : ℝ)) ^ (1 / s)) / 2 then
    (2 / γ) * (2 * x - ((⌊x ^ s⌋₊ : ℝ)) ^ (1 / s)) ^ (-(1 / γ) - 1) else 0
lemma holeParetoDensity_def (γ s x : ℝ) : holeParetoDensity γ s x =
    if 1 ≤ x ∧ ((⌊x ^ s⌋₊ : ℝ)) ^ (1 / s) < x ∧
        x < (((⌊x ^ s⌋₊ : ℝ)) ^ (1 / s) + (((⌊x ^ s⌋₊ + 1 : ℕ) : ℝ)) ^ (1 / s)) / 2 then
      (2 / γ) * (2 * x - ((⌊x ^ s⌋₊ : ℝ)) ^ (1 / s)) ^ (-(1 / γ) - 1) else 0 := by rfl

private lemma rpow_inv_s_cancel {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) : (x ^ s) ^ (1 / s) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hs.ne', Real.rpow_one]
private lemma rpow_s_inv_s_cancel {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) : (x ^ (1 / s)) ^ s = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hs.ne', Real.rpow_one]
private lemma nat_rpow_inv_ge_one {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (n : ℝ) ^ (1 / s) := Real.one_le_rpow (by exact_mod_cast hn) (one_div_pos.mpr hs).le
private lemma nat_rpow_inv_strictMono {s : ℝ} (hs : 0 < s) :
    StrictMono (fun n : ℕ ↦ (n : ℝ) ^ (1 / s)) := fun m _ hmn ↦
  Real.rpow_lt_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmn) (one_div_pos.mpr hs)
private lemma floor_rpow_eq_of_mem_Ico {s : ℝ} (hs : 0 < s) {n : ℕ} {z : ℝ}
    (hz : z ∈ Ico ((n : ℝ) ^ (1 / s)) (((n + 1 : ℕ) : ℝ) ^ (1 / s))) : ⌊z ^ s⌋₊ = n := by
  have hz_nn : 0 ≤ z := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hz.1
  rw [Nat.floor_eq_iff (Real.rpow_nonneg hz_nn s)]
  refine ⟨(rpow_s_inv_s_cancel hs (Nat.cast_nonneg n)).symm.trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hz.1 hs.le), ?_⟩
  calc z ^ s < (((n + 1 : ℕ) : ℝ) ^ (1 / s)) ^ s := Real.rpow_lt_rpow hz_nn hz.2 hs
    _ = (n : ℝ) + 1 := by rw [rpow_s_inv_s_cancel hs (Nat.cast_nonneg _)]; push_cast; ring
private lemma mem_Ico_floor_of_one_le {s : ℝ} (hs : 0 < s) {z : ℝ} (hz : 1 ≤ z) :
    1 ≤ ⌊z ^ s⌋₊ ∧ z ∈ Ico ((⌊z ^ s⌋₊ : ℝ) ^ (1 / s)) (((⌊z ^ s⌋₊ + 1 : ℕ) : ℝ) ^ (1 / s)) := by
  have hzs1 : 1 ≤ z ^ s := Real.one_le_rpow hz hs.le
  have hhi : z ^ s < ((⌊z ^ s⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (z ^ s)
  exact ⟨Nat.le_floor (by exact_mod_cast hzs1),
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans hzs1))
      (one_div_pos.mpr hs).le).trans_eq (rpow_inv_s_cancel hs (zero_le_one.trans hz)),
    (rpow_inv_s_cancel hs (zero_le_one.trans hz)).symm.trans_lt
      (Real.rpow_lt_rpow (zero_le_one.trans hzs1) hhi (one_div_pos.mpr hs))⟩

/-- Borel measurability of `holeTransform s`. -/
theorem measurable_holeTransform (s : ℝ) : Measurable (holeTransform s) := by
  have hb : Measurable (holeBase s) := Measurable.ite measurableSet_Iio measurable_const
    ((measurable_from_nat.comp (Nat.measurable_floor.comp
      (measurable_id.pow_const s))).pow_const (1 / s))
  exact hb.add ((measurable_id.sub hb).div_const 2)
/-- Discrepancy identity `z - holeTransform s z = holeDiscrepancy s z / 2`. -/
theorem sub_holeTransform_eq_half_holeDiscrepancy (s z : ℝ) :
    z - holeTransform s z = holeDiscrepancy s z / 2 := by
  rw [holeTransform_def, holeDiscrepancy_def]; ring
/-- On `[n ^ (1 / s), (n + 1) ^ (1 / s))` (`n ≥ 1`), `holeBase s z = n ^ (1 / s)`. -/
theorem holeBase_eq_of_mem_Ico {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz : z ∈ Ico ((n : ℝ) ^ (1 / s)) (((n + 1 : ℕ) : ℝ) ^ (1 / s))) :
    holeBase s z = (n : ℝ) ^ (1 / s) := by
  rw [holeBase_def, ite_eq_right (not_lt.mpr ((nat_rpow_inv_ge_one hs.1 hn).trans hz.1)),
    floor_rpow_eq_of_mem_Ico hs.1 hz]
/-- Nonnegativity of `holeDiscrepancy s z` for `z ≥ 1` and `s ∈ (0, 1]`. -/
theorem holeDiscrepancy_nonneg {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ holeDiscrepancy s z := by
  rw [holeDiscrepancy_def, holeBase_def, ite_eq_right (not_lt.mpr hz)]
  exact sub_nonneg.mpr (mem_Ico_floor_of_one_le hs.1 hz).2.1
/-- Grid-spacing upper bound on `holeDiscrepancy s z` over `[n ^ (1 / s), (n + 1) ^ (1 / s))`. -/
theorem holeDiscrepancy_le_of_mem_Ico {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz : z ∈ Ico ((n : ℝ) ^ (1 / s)) (((n + 1 : ℕ) : ℝ) ^ (1 / s))) :
    holeDiscrepancy s z ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / s) - (n : ℝ) ^ (1 / s) := by
  rw [holeDiscrepancy_def, holeBase_eq_of_mem_Ico hs hn hz]; exact sub_le_sub_right hz.2.le _
private lemma holeDiscrepancy_mvt_bounds {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    {z : ℝ} (hz : z ∈ Ico ((n : ℝ) ^ (1 / s)) (((n + 1 : ℕ) : ℝ) ^ (1 / s))) :
    (z ^ s - (n : ℝ)) * (s⁻¹ * (n : ℝ) ^ (1 / s - 1)) ≤ holeDiscrepancy s z ∧
      holeDiscrepancy s z ≤ (z ^ s - (n : ℝ)) * (s⁻¹ * z ^ (1 - s)) := by
  have hz_nn : 0 ≤ z := zero_le_one.trans ((nat_rpow_inv_ge_one hs.1 hn).trans hz.1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp1 : 1 ≤ 1 / s := one_le_one_div hs.1 hs.2; have hp_nn : 0 ≤ 1 / s - 1 := sub_nonneg.mpr hp1
  rw [holeDiscrepancy_def, holeBase_eq_of_mem_Ico hs hn hz]
  have hw_ge : (n : ℝ) ≤ z ^ s :=
    (floor_rpow_eq_of_mem_Ico hs.1 hz) ▸ Nat.floor_le (Real.rpow_nonneg hz_nn s)
  have hw_rpow : (z ^ s) ^ (1 / s - 1) = z ^ (1 - s) := by
    rw [← Real.rpow_mul hz_nn, show s * (1 / s - 1) = 1 - s by field_simp [hs.1.ne']]
  rcases eq_or_lt_of_le hw_ge with heq | hlt
  · have hzeq : z = (n : ℝ) ^ (1 / s) := by rw [← rpow_inv_s_cancel hs.1 hz_nn, ← heq]
    rw [← heq, sub_self, zero_mul, zero_mul, hzeq, sub_self]; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 / s))
      (fun t : ℝ ↦ (1 / s) * t ^ (1 / s - 1)) hlt
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hp1))
      (fun _ _ ↦ Real.hasDerivAt_rpow_const (Or.inr hp1))
    have hsub_pos : 0 < z ^ s - (n : ℝ) := sub_pos.mpr hlt
    have h1 := (eq_div_iff hsub_pos.ne').mp hc_eq; rw [rpow_inv_s_cancel hs.1 hz_nn] at h1
    rw [show z - (n : ℝ) ^ (1 / s) = (z ^ s - (n : ℝ)) * (s⁻¹ * c ^ (1 / s - 1)) by
      rw [← h1, one_div]; ring]
    exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn_pos.le hc.1.le hp_nn) (inv_nonneg.mpr hs.1.le)) hsub_pos.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (hn_pos.trans hc.1).le hc.2.le hp_nn).trans_eq hw_rpow)
        (inv_nonneg.mpr hs.1.le)) hsub_pos.le⟩
/-- Sharp global upper bound `holeDiscrepancy s z ≤ s⁻¹ * z ^ (1 - s)` for `z ≥ 1`, `s ∈ (0, 1]`. -/
theorem holeDiscrepancy_le_inv_mul_rpow {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {z : ℝ} (hz : 1 ≤ z) :
    holeDiscrepancy s z ≤ s⁻¹ * z ^ (1 - s) := by
  rcases mem_Ico_floor_of_one_le hs.1 hz with ⟨hn1, hz_mem⟩
  have hdiff : z ^ s - (⌊z ^ s⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (z ^ s)]
  exact (holeDiscrepancy_mvt_bounds hs hn1 hz_mem).2.trans ((mul_le_mul_of_nonneg_right hdiff
    (mul_nonneg (inv_nonneg.mpr hs.1.le) (Real.rpow_nonneg (zero_le_one.trans hz) _))).trans_eq
      (one_mul _))
/-- At every grid point `z = n ^ (1 / s)` (`n ≥ 1`), `holeDiscrepancy s z = 0`. -/
theorem holeDiscrepancy_grid_eq_zero {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    holeDiscrepancy s ((n : ℝ) ^ (1 / s)) = 0 := by
  rw [holeDiscrepancy_def, holeBase_eq_of_mem_Ico hs hn
    ⟨le_rfl, nat_rpow_inv_strictMono hs.1 (Nat.lt_succ_self n)⟩, sub_self]
/-- Left-grid sequence along which `holeDiscrepancy s z / (s⁻¹ * z ^ (1 - s))` tends to `1`. -/
theorem tendsto_holeDiscrepancy_ratio_left_seq {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
      let z := (((n + 1 : ℕ) : ℝ) - 1 / ((n : ℝ) + 2)) ^ (1 / s)
      holeDiscrepancy s z / (s⁻¹ * z ^ (1 - s))) atTop (𝓝 1) := by
  let w (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) - 1 / ((n : ℝ) + 2); let z (n : ℕ) : ℝ := (w n) ^ (1 / s)
  have hdiff1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    rwa [sub_zero] at h
  have hquot1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / w n) atTop (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add
      (hdiff1.div_atTop tendsto_natCast_atTop_atTop); rw [add_zero] at h0
    have hwn_div : Tendsto (fun n : ℕ ↦ w n / (n : ℝ)) atTop (𝓝 1) := h0.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      dsimp [w]; push_cast; field_simp [hn0]; ring)
    have hinv := hwn_div.inv₀ one_ne_zero; rw [inv_one] at hinv
    exact hinv.congr fun n ↦ inv_div (w n) (n : ℝ)
  have hlo_lim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) *
      ((n : ℝ) / w n) ^ (1 / s - 1)) atTop (𝓝 1) := by
    have hr := (Real.continuousAt_rpow_const 1 (1 / s - 1) (Or.inl one_ne_zero)).tendsto.comp hquot1
    rw [Real.one_rpow] at hr; have hmul := hdiff1.mul hr; rwa [mul_one] at hmul
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 - 1 / ((n : ℝ) + 2)) * ((n : ℝ) / w n) ^ (1 / s - 1) ≤
        holeDiscrepancy s (z n) / (s⁻¹ * (z n) ^ (1 - s)) ∧
      holeDiscrepancy s (z n) / (s⁻¹ * (z n) ^ (1 - s)) ≤ 1 - 1 / ((n : ℝ) + 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfrac : 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hwn_lo : (n : ℝ) < w n := by dsimp [w]; push_cast; linarith [hfrac.2]
    have hzn_mem : z n ∈ Ico ((n : ℝ) ^ (1 / s)) (((n + 1 : ℕ) : ℝ) ^ (1 / s)) :=
      ⟨Real.rpow_le_rpow (by positivity) hwn_lo.le (one_div_pos.mpr hs.1).le,
       Real.rpow_lt_rpow (by linarith) (by dsimp [w]; linarith [hfrac.1]) (one_div_pos.mpr hs.1)⟩
    have hz_s : (z n) ^ s = w n := rpow_s_inv_s_cancel hs.1 (by linarith)
    have hden_pos : 0 < s⁻¹ * (z n) ^ (1 - s) :=
      mul_pos (inv_pos.mpr hs.1) (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by linarith) _) _)
    have hmvt := holeDiscrepancy_mvt_bounds hs hn hzn_mem
    have hsub : w n - (n : ℝ) = 1 - 1 / ((n : ℝ) + 2) := by dsimp [w]; push_cast; ring
    have hpow_eq : (z n) ^ (1 - s) = (w n) ^ (1 / s - 1) := by
      dsimp [z]; rw [← Real.rpow_mul (by linarith),
        show (1 / s) * (1 - s) = 1 / s - 1 by field_simp [hs.1.ne']]
    refine ⟨(le_div_iff₀ hden_pos).mpr ?_, (div_le_iff₀ hden_pos).mpr (by
      rw [← hsub, ← hz_s]; exact hmvt.2)⟩
    calc (1 - 1 / ((n : ℝ) + 2)) * ((n : ℝ) / w n) ^ (1 / s - 1) * (s⁻¹ * (z n) ^ (1 - s))
        = (w n - (n : ℝ)) * (s⁻¹ * (((n : ℝ) / w n) ^ (1 / s - 1) * (w n) ^ (1 / s - 1))) := by
            rw [hsub, hpow_eq]; ring
      _ = (z n ^ s - (n : ℝ)) * (s⁻¹ * (n : ℝ) ^ (1 / s - 1)) := by
            rw [hz_s, ← Real.mul_rpow (div_nonneg (by positivity) (by linarith)) (by linarith),
              div_mul_cancel₀ _ (by linarith)]
      _ ≤ holeDiscrepancy s (z n) := hmvt.1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hdiff1
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
/-- Limit inferior `liminf_{z → ∞} r(z) / (s⁻¹ * z ^ (1 - s)) = 0` for `s ∈ (0, 1]`. -/
theorem liminf_holeDiscrepancy_ratio_eq_zero {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    liminf (fun z : ℝ ↦ holeDiscrepancy s z / (s⁻¹ * z ^ (1 - s))) atTop = 0 := by
  let u (z : ℝ) : ℝ := holeDiscrepancy s z / (s⁻¹ * z ^ (1 - s))
  have hset : {a : ℝ | ∀ᶠ z in atTop, a ≤ u z} = Iic 0 := by
    ext a; simp only [mem_ofPred_eq, mem_Iic]; refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · obtain ⟨Z, hZ⟩ := eventually_atTop.mp ha
      have hlim := (tendsto_rpow_atTop (one_div_pos.mpr hs.1)).comp tendsto_natCast_atTop_atTop
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop Z))
      have h1 := hZ (((max N 1 : ℕ) : ℝ) ^ (1 / s)) (hN (max N 1) (le_max_left N 1))
      dsimp [u] at h1; rwa [holeDiscrepancy_grid_eq_zero hs (le_max_right N 1), zero_div] at h1
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      exact ha.trans (div_nonneg (holeDiscrepancy_nonneg hs hz)
        (mul_nonneg (inv_nonneg.mpr hs.1.le) (Real.rpow_nonneg (zero_le_one.trans hz) _)))
  rw [Filter.liminf_eq, hset, csSup_Iic]
/-- Limit superior `limsup_{z → ∞} r(z) / (s⁻¹ * z ^ (1 - s)) = 1` for `s ∈ (0, 1]`. -/
theorem limsup_holeDiscrepancy_ratio_eq_one {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    limsup (fun z : ℝ ↦ holeDiscrepancy s z / (s⁻¹ * z ^ (1 - s))) atTop = 1 := by
  let u (z : ℝ) : ℝ := holeDiscrepancy s z / (s⁻¹ * z ^ (1 - s))
  have hzseq : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) - 1 / ((n : ℝ) + 2)) ^ (1 / s))
      atTop atTop := (tendsto_rpow_atTop (one_div_pos.mpr hs.1)).comp
    (tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ)) (fun n ↦ by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; push_cast
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by positivity)])
      tendsto_natCast_atTop_atTop)
  have hset : {a : ℝ | ∀ᶠ z in atTop, u z ≤ a} = Ici 1 := by
    ext a; simp only [mem_ofPred_eq, mem_Ici]
    refine ⟨fun ha ↦ le_of_tendsto (tendsto_holeDiscrepancy_ratio_left_seq hs)
      (hzseq.eventually ha), fun ha ↦ ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    exact ((div_le_one (mul_pos (inv_pos.mpr hs.1)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hz) _))).mpr
      (holeDiscrepancy_le_inv_mul_rpow hs hz)).trans ha
  rw [Filter.limsup_eq, hset, csInf_Ici]

/-! ### 2. Support Holes, Continuous CDF, Density, and Non-Convergent Hazard Ratio -/

private lemma holeTransform_eq_avg_of_mem_Ico {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    {z : ℝ} (hz : z ∈ Ico ((n : ℝ) ^ (1 / s)) (((n + 1 : ℕ) : ℝ) ^ (1 / s))) :
    holeTransform s z = ((n : ℝ) ^ (1 / s) + z) / 2 := by
  rw [holeTransform_def, holeDiscrepancy_def, holeBase_eq_of_mem_Ico hs hn hz]; ring
private lemma holeTransform_mem_Ico_of_mem_Ico {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) {z : ℝ} (hz : z ∈ Ico ((n : ℝ) ^ (1 / s)) (((n + 1 : ℕ) : ℝ) ^ (1 / s))) :
    holeTransform s z ∈
      Ico ((n : ℝ) ^ (1 / s)) (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2) := by
  rw [holeTransform_eq_avg_of_mem_Ico hs hn hz]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
/-- Strict monotonicity of `holeTransform s` on `[1, ∞)` for `s ∈ (0, 1]`. -/
theorem strictMonoOn_holeTransform {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    StrictMonoOn (holeTransform s) (Ici 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rcases mem_Ico_floor_of_one_le hs.1 hz₁ with ⟨hn₁, hm₁⟩
  rcases mem_Ico_floor_of_one_le hs.1 hz₂ with ⟨hn₂, hm₂⟩
  rcases eq_or_lt_of_le
    (Nat.floor_mono (Real.rpow_le_rpow (zero_le_one.trans hz₁) hlt.le hs.1.le)) with heq | hnlt
  · rw [holeTransform_eq_avg_of_mem_Ico hs hn₁ hm₁,
      holeTransform_eq_avg_of_mem_Ico hs hn₁ (heq ▸ hm₂)]; linarith
  · have hlt_grid : (⌊z₁ ^ s⌋₊ : ℝ) ^ (1 / s) < ((⌊z₁ ^ s⌋₊ + 1 : ℕ) : ℝ) ^ (1 / s) :=
      nat_rpow_inv_strictMono hs.1 (Nat.lt_succ_self ⌊z₁ ^ s⌋₊)
    have hle_grid : ((⌊z₁ ^ s⌋₊ + 1 : ℕ) : ℝ) ^ (1 / s) ≤ (⌊z₂ ^ s⌋₊ : ℝ) ^ (1 / s) :=
      (nat_rpow_inv_strictMono hs.1).monotone (Nat.succ_le_of_lt hnlt)
    linarith [(holeTransform_mem_Ico_of_mem_Ico hs hn₁ hm₁).2,
      (holeTransform_mem_Ico_of_mem_Ico hs hn₂ hm₂).1]
private lemma paretoMeasure_Iio_one (γ : ℝ) : (paretoMeasure 1 (1 / γ)) (Iio 1) = 0 := by
  simpa [Set.Iio_def] using ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 (1 / γ))
private lemma paretoMeasure_singleton (γ z : ℝ) : (paretoMeasure 1 (1 / γ)) {z} = 0 := by
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
    withDensity_apply _ (measurableSet_singleton z),
    Measure.restrict_eq_zero.mpr (measure_singleton z), lintegral_zero_measure]
/-- `holeParetoMeasure γ s` is a Borel probability measure whenever `0 < γ`. -/
theorem isProbabilityMeasure_holeParetoMeasure {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    IsProbabilityMeasure (holeParetoMeasure γ s) := by
  let _ := isProbabilityMeasure_paretoMeasure zero_lt_one (one_div_pos.mpr hγ)
  rw [holeParetoMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_holeTransform s).aemeasurable).mpr
    inferInstance
/-- `holeParetoMeasure γ s` assigns zero mass to `(-∞, 1)` for `s ∈ (0, 1]`. -/
theorem holeParetoMeasure_Iio_one_eq_zero (γ : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    holeParetoMeasure γ s (Iio 1) = 0 := by
  rw [holeParetoMeasure_def, Measure.map_apply (measurable_holeTransform s) measurableSet_Iio]
  refine measure_mono_null (fun z hz ↦ ?_) (paretoMeasure_Iio_one γ)
  by_contra hge; rcases mem_Ico_floor_of_one_le hs.1 (not_lt.mp hge) with ⟨hn1, hm⟩
  exact not_lt_of_ge ((nat_rpow_inv_ge_one hs.1 hn1).trans
    (holeTransform_mem_Ico_of_mem_Ico hs hn1 hm).1) hz
/-- Every gap interval `holeGapInterval s n` carries zero `holeParetoMeasure γ s` mass. -/
theorem holeParetoMeasure_holeGapInterval_eq_zero (γ : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (n : ℕ) : holeParetoMeasure γ s (holeGapInterval s n) = 0 := by
  rw [holeParetoMeasure_def, holeGapInterval_def,
    Measure.map_apply (measurable_holeTransform s) measurableSet_Ioo]
  refine measure_mono_null (fun z hz ↦ ?_) (paretoMeasure_Iio_one γ)
  by_contra hge; rcases mem_Ico_floor_of_one_le hs.1 (not_lt.mp hge) with ⟨hk1, hm⟩
  have htr := holeTransform_mem_Ico_of_mem_Ico hs hk1 hm
  have hmono := (nat_rpow_inv_strictMono hs.1).monotone
  rcases le_or_gt ⌊z ^ s⌋₊ n with hkn | hnk
  · linarith [htr.2, hz.1, hmono hkn, hmono (Nat.add_le_add_right hkn 1)]
  · linarith [htr.1, hz.2, hmono (Nat.succ_le_of_lt hnk)]
/-- The union `⋃ n ≥ 1, holeGapInterval s n` of all support holes has measure zero. -/
theorem holeParetoMeasure_biUnion_holeGapInterval_eq_zero (γ : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    holeParetoMeasure γ s (⋃ n ≥ 1, holeGapInterval s n) = 0 :=
  measure_iUnion_null fun n ↦
    measure_iUnion_null fun _ ↦ holeParetoMeasure_holeGapInterval_eq_zero γ hs n
private lemma holeParetoMeasure_singleton_eq_zero (γ : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (x : ℝ) : holeParetoMeasure γ s {x} = 0 := by
  rw [holeParetoMeasure_def,
    Measure.map_apply (measurable_holeTransform s) (measurableSet_singleton x)]
  by_cases hne : (holeTransform s ⁻¹' {x} ∩ Ici 1).Nonempty
  · rcases hne with ⟨z₀, hz₀_eq, hz₀_ge⟩
    refine measure_mono_null (fun z hz ↦ (lt_or_ge z 1).imp id fun hge ↦
      (strictMonoOn_holeTransform hs).injOn hge hz₀_ge (hz.trans hz₀_eq.symm))
      (measure_union_null (paretoMeasure_Iio_one γ) (paretoMeasure_singleton γ z₀))
  · exact measure_mono_null (fun z hz ↦ lt_of_not_ge fun hge ↦ hne ⟨z, hz, hge⟩)
      (paretoMeasure_Iio_one γ)
/-- Continuity of `cdf (holeParetoMeasure γ s)` on `ℝ` (atomlessness / zero ties). -/
theorem continuous_cdf_holeParetoMeasure {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1) :
    Continuous (cdf (holeParetoMeasure γ s)) := by
  let _ := isProbabilityMeasure_holeParetoMeasure hγ s
  let _ : NullSingletonClass (holeParetoMeasure γ s) := ⟨holeParetoMeasure_singleton_eq_zero γ hs⟩
  exact Measure.continuous_cdf_of_noAtoms (holeParetoMeasure γ s)
private lemma survivalFun_holePareto_active_Ico {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ico ((n : ℝ) ^ (1 / s)) (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2)) :
    survivalFun (holeParetoMeasure γ s) x = (2 * x - (n : ℝ) ^ (1 / s)) ^ (-(1 / γ)) := by
  let μp : Measure ℝ := paretoMeasure 1 (1 / γ)
  let _ := isProbabilityMeasure_paretoMeasure zero_lt_one (one_div_pos.mpr hγ)
  set zₓ : ℝ := 2 * x - (n : ℝ) ^ (1 / s)
  have hzₓ_mem : zₓ ∈ Ico ((n : ℝ) ^ (1 / s)) (((n + 1 : ℕ) : ℝ) ^ (1 / s)) :=
    ⟨by dsimp [zₓ]; linarith [hx.1], by dsimp [zₓ]; linarith [hx.2]⟩
  have hzₓ1 : 1 ≤ zₓ := (nat_rpow_inv_ge_one hs.1 hn).trans hzₓ_mem.1
  have htr_zₓ : holeTransform s zₓ = x := by
    rw [holeTransform_eq_avg_of_mem_Ico hs hn hzₓ_mem]; dsimp [zₓ]; ring
  have hae : (holeTransform s ⁻¹' Iic x : Set ℝ) =ᵐ[μp] Iic zₓ := by
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 (1 / γ)] with z hz
    simp only [mem_preimage, mem_Iic, ← htr_zₓ]
    exact (strictMonoOn_holeTransform hs).le_iff_le hz hzₓ1
  rw [survivalFun_def, holeParetoMeasure_def,
    Measure.cdf_map μp _ (measurable_holeTransform s).aemeasurable x,
    measureReal_def, measure_congr hae, ← measureReal_def, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (one_div_pos.mpr hγ) zₓ,
    ite_eq_right (not_lt.mpr hzₓ1), one_div zₓ, Real.inv_rpow (zero_le_one.trans hzₓ1),
    ← Real.rpow_neg (zero_le_one.trans hzₓ1), sub_sub_cancel]
/-- At grid points `x = n ^ (1 / s)` (`n ≥ 1`), `survivalFun` equals `n ^ (-(1 / (γ * s)))`. -/
theorem survivalFun_holeParetoMeasure_grid {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) :
    survivalFun (holeParetoMeasure γ s) ((n : ℝ) ^ (1 / s)) = (n : ℝ) ^ (-(1 / (γ * s))) := by
  have hlt : (n : ℝ) ^ (1 / s) < ((n + 1 : ℕ) : ℝ) ^ (1 / s) :=
    nat_rpow_inv_strictMono hs.1 (Nat.lt_succ_self n)
  rw [survivalFun_holePareto_active_Ico hγ hs hn ⟨le_rfl, by linarith⟩,
    show 2 * (n : ℝ) ^ (1 / s) - (n : ℝ) ^ (1 / s) = (n : ℝ) ^ (1 / s) by ring,
    ← Real.rpow_mul (Nat.cast_nonneg n), show (1 / s) * -(1 / γ) = -(1 / (γ * s)) by ring]
/-- Constant survival formula on the closure of each gap interval. -/
theorem survivalFun_holeParetoMeasure_gap_closure {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} {x : ℝ} (hx : x ∈ Icc (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2)
      (((n + 1 : ℕ) : ℝ) ^ (1 / s))) :
    survivalFun (holeParetoMeasure γ s) x = ((n + 1 : ℕ) : ℝ) ^ (-(1 / (γ * s))) := by
  let μ : Measure ℝ := holeParetoMeasure γ s; let _ := isProbabilityMeasure_holeParetoMeasure hγ s
  set c : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / s)
  have hnull : μ (Ioc x c) = 0 := measure_mono_null
    (fun y hy ↦ (lt_or_eq_of_le hy.2).imp (fun hlt ↦ ⟨hx.1.trans_lt hy.1, hlt⟩) id)
    (measure_union_null (holeParetoMeasure_holeGapInterval_eq_zero γ hs n)
      (holeParetoMeasure_singleton_eq_zero γ hs c))
  have hcdf := Measure.measureReal_Ioc_eq_cdf_sub μ hx.2
  rw [measureReal_def, hnull, ENNReal.toReal_zero] at hcdf
  rw [survivalFun_def, show cdf μ x = cdf μ c by linarith, ← survivalFun_def]
  exact survivalFun_holeParetoMeasure_grid hγ hs (Nat.le_add_left 1 n)
/-- Constant CDF plateau `1 - (n + 1) ^ (-(1 / (γ * s)))` on the closure of each gap interval. -/
theorem cdf_holeParetoMeasure_gap_closure {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ}
    {x : ℝ} (hx : x ∈ Icc (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2)
      (((n + 1 : ℕ) : ℝ) ^ (1 / s))) :
    cdf (holeParetoMeasure γ s) x = 1 - ((n + 1 : ℕ) : ℝ) ^ (-(1 / (γ * s))) := by
  have h := survivalFun_holeParetoMeasure_gap_closure hγ hs hx; rw [survivalFun_def] at h; linarith
/-- Exact survival formula on each active interval `holeActiveInterval s n` (`n ≥ 1`). -/
theorem survivalFun_holeParetoMeasure_active {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ holeActiveInterval s n) :
    survivalFun (holeParetoMeasure γ s) x = (2 * x - (n : ℝ) ^ (1 / s)) ^ (-(1 / γ)) := by
  rw [holeActiveInterval_def] at hx; rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hlt_grid : (n : ℝ) ^ (1 / s) < ((n + 1 : ℕ) : ℝ) ^ (1 / s) :=
      nat_rpow_inv_strictMono hs.1 (Nat.lt_succ_self n)
    rw [survivalFun_holeParetoMeasure_gap_closure hγ hs ⟨le_rfl, by linarith⟩,
      show 2 * (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2) - (n : ℝ) ^ (1 / s) =
        ((n + 1 : ℕ) : ℝ) ^ (1 / s) by ring,
      ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / s) * -(1 / γ) = -(1 / (γ * s)) by ring]
  · exact survivalFun_holePareto_active_Ico hγ hs hn ⟨hx.1, hlt⟩
private lemma holeParetoDensity_eq_of_mem_active_Ioo (γ : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo ((n : ℝ) ^ (1 / s)) (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2)) :
    holeParetoDensity γ s x = (2 / γ) * (2 * x - (n : ℝ) ^ (1 / s)) ^ (-(1 / γ) - 1) := by
  have hgrid : (n : ℝ) ^ (1 / s) < ((n + 1 : ℕ) : ℝ) ^ (1 / s) :=
    nat_rpow_inv_strictMono hs.1 (Nat.lt_succ_self n)
  have hIco : x ∈ Ico ((n : ℝ) ^ (1 / s)) (((n + 1 : ℕ) : ℝ) ^ (1 / s)) :=
    ⟨hx.1.le, by linarith [hx.2]⟩
  rw [holeParetoDensity_def, floor_rpow_eq_of_mem_Ico hs.1 hIco,
    ite_eq_left ⟨(nat_rpow_inv_ge_one hs.1 hn).trans hIco.1, hx.1, hx.2⟩]
private lemma holeParetoDensity_eq_zero_of_mem_gap (γ : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} {x : ℝ} (hx : x ∈ holeGapInterval s n) : holeParetoDensity γ s x = 0 := by
  rw [holeGapInterval_def] at hx
  rw [holeParetoDensity_def, floor_rpow_eq_of_mem_Ico hs.1 ⟨by linarith [hx.1, hx.2], hx.2⟩,
    ite_eq_right fun h ↦ not_lt_of_ge hx.1.le h.2.2]
/-- Derivative `holeParetoDensity γ s x` of `cdf` on the interior of each active interval `I_n`. -/
theorem hasDerivAt_cdf_holeParetoMeasure_active_interior {γ s : ℝ} (hγ : 0 < γ)
    (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo ((n : ℝ) ^ (1 / s)) (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2)) :
    HasDerivAt (cdf (holeParetoMeasure γ s)) (holeParetoDensity γ s x) x := by
  have heq : cdf (holeParetoMeasure γ s) =ᶠ[𝓝 x]
      fun y ↦ 1 - (2 * y - (n : ℝ) ^ (1 / s)) ^ (-(1 / γ)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hsurv := survivalFun_holeParetoMeasure_active hγ hs hn ⟨hy.1.le, hy.2.le⟩
    rw [survivalFun_def] at hsurv; linarith
  have hu_pos : 0 < 2 * x - (n : ℝ) ^ (1 / s) := by linarith [hx.1, nat_rpow_inv_ge_one hs.1 hn]
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y - (n : ℝ) ^ (1 / s)) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const ((n : ℝ) ^ (1 / s))
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - (2 * y - (n : ℝ) ^ (1 / s)) ^ (-(1 / γ)))
      ((2 / γ) * (2 * x - (n : ℝ) ^ (1 / s)) ^ (-(1 / γ) - 1)) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hlin.rpow_const (Or.inl hu_pos.ne')) using 1; ring
  rw [holeParetoDensity_eq_of_mem_active_Ioo γ hs hn hx]; exact hsub.congr_of_eventuallyEq heq
/-- Zero derivative `holeParetoDensity γ s x = 0` of `cdf` on each open gap interval `J_n`. -/
theorem hasDerivAt_cdf_holeParetoMeasure_gap {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ}
    {x : ℝ} (hx : x ∈ holeGapInterval s n) :
    HasDerivAt (cdf (holeParetoMeasure γ s)) (holeParetoDensity γ s x) x := by
  rw [holeParetoDensity_eq_zero_of_mem_gap γ hs hx]; rw [holeGapInterval_def] at hx
  have heq : cdf (holeParetoMeasure γ s) =ᶠ[𝓝 x]
      fun _ ↦ 1 - ((n + 1 : ℕ) : ℝ) ^ (-(1 / (γ * s))) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact cdf_holeParetoMeasure_gap_closure hγ hs ⟨hy.1.le, hy.2.le⟩
  exact (hasDerivAt_const x (1 - ((n + 1 : ℕ) : ℝ) ^ (-(1 / (γ * s))))).congr_of_eventuallyEq heq
/-- Vanishing of the von Mises hazard ratio on every gap interval `holeGapInterval s n`. -/
theorem vonMisesRatio_holePareto_eq_zero_of_mem_gap (γ : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ}
    {x : ℝ} (hx : x ∈ holeGapInterval s n) :
    x * holeParetoDensity γ s x / survivalFun (holeParetoMeasure γ s) x = 0 := by
  rw [holeParetoDensity_eq_zero_of_mem_gap γ hs hx, mul_zero, zero_div]
/-- Convergence of the von Mises ratio to `2 / γ` along the midpoints of active intervals `I_n`. -/
theorem tendsto_vonMisesRatio_holePareto_active_midpoint {γ s : ℝ} (hγ : 0 < γ)
    (hs : s ∈ Ioc (0 : ℝ) 1) : Tendsto (fun n : ℕ ↦
      let x := (3 * (n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 4
      x * holeParetoDensity γ s x / survivalFun (holeParetoMeasure γ s) x) atTop (𝓝 (2 / γ)) := by
  let a (n : ℕ) : ℝ := (n : ℝ) ^ (1 / s); let c (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / s)
  let x (n : ℕ) : ℝ := (3 * a n + c n) / 4
  have hq1 : Tendsto (fun n : ℕ ↦ c n / a n) atTop (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    have hr := (Real.continuousAt_rpow_const 1 (1 / s) (Or.inl one_ne_zero)).tendsto.comp h0
    rw [Real.one_rpow] at hr; refine hr.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp [a, c]; rw [← Real.div_rpow (Nat.cast_nonneg _) hn_pos.le]; congr 1; push_cast; field_simp
  have hrat1 : Tendsto (fun n : ℕ ↦ (2 / γ) * ((3 + c n / a n) / (2 * (1 + c n / a n))))
      atTop (𝓝 (2 / γ)) := by
    have h := (((tendsto_const_nhds (x := (3 : ℝ))).add hq1).div
      (((tendsto_const_nhds (x := (1 : ℝ))).add hq1).const_mul (2 : ℝ))
      (by norm_num)).const_mul (2 / γ)
    rwa [show (2 / γ) * ((3 + 1) / (2 * (1 + 1))) = 2 / γ by ring] at h
  refine hrat1.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  have hlt : a n < c n := nat_rpow_inv_strictMono hs.1 (Nat.lt_succ_self n)
  have ha_pos : 0 < a n := zero_lt_one.trans_le (nat_rpow_inv_ge_one hs.1 hn)
  have hx_mem : x n ∈ Ioo (a n) ((a n + c n) / 2) :=
    ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hu_pos : 0 < 2 * x n - a n := by linarith [hx_mem.1]
  change (2 / γ) * ((3 + c n / a n) / (2 * (1 + c n / a n))) =
    x n * holeParetoDensity γ s (x n) / survivalFun (holeParetoMeasure γ s) (x n)
  rw [holeParetoDensity_eq_of_mem_active_Ioo γ hs hn hx_mem,
    survivalFun_holeParetoMeasure_active hγ hs hn ⟨hx_mem.1.le, hx_mem.2.le⟩]
  have hrpow_div : (2 * x n - a n) ^ (-(1 / γ) - 1) / (2 * x n - a n) ^ (-(1 / γ)) =
      (2 * x n - a n)⁻¹ := by
    rw [← Real.rpow_sub hu_pos, show -(1 / γ) - 1 - -(1 / γ) = -1 by ring, Real.rpow_neg_one]
  have h2x : 2 * x n - a n = (a n + c n) / 2 := by dsimp [x]; ring
  calc (2 / γ) * ((3 + c n / a n) / (2 * (1 + c n / a n)))
      = (2 / γ) * (x n * (2 * x n - a n)⁻¹) := by
          rw [h2x]; congr 1; dsimp [x]; field_simp [ha_pos.ne', (by positivity : a n + c n ≠ 0)]
          ring
    _ = x n * ((2 / γ) * (2 * x n - a n) ^ (-(1 / γ) - 1)) / (2 * x n - a n) ^ (-(1 / γ)) := by
          rw [← hrpow_div]; ring
/-- Non-convergence of the von Mises hazard ratio as `x → ∞` for `holeParetoMeasure γ s`. -/
theorem not_exists_tendsto_vonMisesRatio_holePareto {γ s : ℝ} (hγ : 0 < γ)
    (hs : s ∈ Ioc (0 : ℝ) 1) : ¬ ∃ ℓ : ℝ, Tendsto (fun x : ℝ ↦
      x * holeParetoDensity γ s x / survivalFun (holeParetoMeasure γ s) x) atTop (𝓝 ℓ) := by
  rintro ⟨ℓ, hℓ⟩
  let x₁ (n : ℕ) : ℝ := (3 * (n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 4
  let x₂ (n : ℕ) : ℝ := ((n : ℝ) ^ (1 / s) + 3 * ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 4
  have ha_top := (tendsto_rpow_atTop (one_div_pos.mpr hs.1)).comp tendsto_natCast_atTop_atTop
  have hstep (n : ℕ) : (n : ℝ) ^ (1 / s) < ((n + 1 : ℕ) : ℝ) ^ (1 / s) :=
    nat_rpow_inv_strictMono hs.1 (Nat.lt_succ_self n)
  have hx₁_top : Tendsto x₁ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp [x₁]; linarith [hstep n]) ha_top
  have hx₂_top : Tendsto x₂ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp [x₂]; linarith [hstep n]) ha_top
  have hℓ₁ : ℓ = 2 / γ := tendsto_nhds_unique (hℓ.comp hx₁_top)
    (tendsto_vonMisesRatio_holePareto_active_midpoint hγ hs)
  have hx₂_zero : Tendsto (fun n : ℕ ↦
      x₂ n * holeParetoDensity γ s (x₂ n) / survivalFun (holeParetoMeasure γ s) (x₂ n))
      atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 1] with n _
    exact (vonMisesRatio_holePareto_eq_zero_of_mem_gap γ hs (n := n)
      ⟨by dsimp [x₂]; linarith [hstep n], by dsimp [x₂]; linarith [hstep n]⟩).symm)
  linarith [tendsto_nhds_unique (hℓ.comp hx₂_top) hx₂_zero, div_pos zero_lt_two hγ]

/-! ### 3. Regular Variation of Survival and Refutation of Standardized Karamata Form -/

private lemma survivalFun_holePareto_floor_bounds {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1)
    {x : ℝ} (hx : 1 ≤ x) :
    ((⌊x ^ s⌋₊ : ℝ) + 1) ^ (-(1 / (γ * s))) ≤ survivalFun (holeParetoMeasure γ s) x ∧
      survivalFun (holeParetoMeasure γ s) x ≤ (⌊x ^ s⌋₊ : ℝ) ^ (-(1 / (γ * s))) := by
  rcases mem_Ico_floor_of_one_le hs.1 hx with ⟨hn1, hlo, hhi⟩
  have hanti := antitone_survivalFun (holeParetoMeasure γ s)
  refine ⟨?_, (hanti hlo).trans_eq (survivalFun_holeParetoMeasure_grid hγ hs hn1)⟩
  calc ((⌊x ^ s⌋₊ : ℝ) + 1) ^ (-(1 / (γ * s)))
      = (((⌊x ^ s⌋₊ + 1 : ℕ) : ℝ)) ^ (-(1 / (γ * s))) := by push_cast; rfl
    _ ≤ survivalFun (holeParetoMeasure γ s) x := by
        rw [← survivalFun_holeParetoMeasure_grid hγ hs (Nat.le_add_left 1 _)]; exact hanti hhi.le
/-- Two-sided floor sandwich for `survivalFun (c * t) / survivalFun t` of `holeParetoMeasure`. -/
theorem survivalFun_holeParetoMeasure_floor_sandwich {γ s : ℝ} (hγ : 0 < γ)
    (hs : s ∈ Ioc (0 : ℝ) 1) {c t : ℝ} (ht : 1 ≤ t) (hct : 1 ≤ c * t) :
    (((⌊(c * t) ^ s⌋₊ : ℝ) + 1) ^ (-(1 / (γ * s))) / (⌊t ^ s⌋₊ : ℝ) ^ (-(1 / (γ * s))) ≤
      survivalFun (holeParetoMeasure γ s) (c * t) / survivalFun (holeParetoMeasure γ s) t) ∧
    (survivalFun (holeParetoMeasure γ s) (c * t) / survivalFun (holeParetoMeasure γ s) t ≤
      (⌊(c * t) ^ s⌋₊ : ℝ) ^ (-(1 / (γ * s))) / ((⌊t ^ s⌋₊ : ℝ) + 1) ^ (-(1 / (γ * s)))) := by
  rcases survivalFun_holePareto_floor_bounds hγ hs ht with ⟨ht_lo, ht_hi⟩
  rcases survivalFun_holePareto_floor_bounds hγ hs hct with ⟨hct_lo, hct_hi⟩
  have hlo_pos : 0 < ((⌊t ^ s⌋₊ : ℝ) + 1) ^ (-(1 / (γ * s))) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact ⟨div_le_div₀ (survivalFun_nonneg _ _) hct_lo (hlo_pos.trans_le ht_lo) ht_hi,
    div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hct_hi hlo_pos ht_lo⟩
/-- Regular variation of `survivalFun (holeParetoMeasure γ s)` at `+∞` with index `-(1 / γ)`. -/
theorem isRegularlyVarying_survivalFun_holeParetoMeasure {γ s : ℝ} (hγ : 0 < γ)
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    Asymptotics.IsRegularlyVarying (survivalFun (holeParetoMeasure γ s)) (-(1 / γ)) := by
  refine (Asymptotics.isRegularlyVarying_rpow (-(1 / γ))).of_isEquivalent ?_
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ (Real.rpow_pos_of_pos hx _).ne')]
  set β : ℝ := -(1 / (γ * s)); have hts := tendsto_rpow_atTop hs.1
  have hfl1 : Tendsto (fun w : ℝ ↦ ((⌊w⌋₊ : ℝ) + 1) / w) atTop (𝓝 1) := by
    have h0 := (tendsto_nat_floor_div_atTop (R := ℝ)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    rw [add_zero] at h0; exact h0.congr fun w ↦ by dsimp; ring
  have hlo : Tendsto (fun x : ℝ ↦ (((⌊x ^ s⌋₊ : ℝ) + 1) / x ^ s) ^ β) atTop (𝓝 1) := by
    have h := (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto.comp (hfl1.comp hts)
    rwa [Real.one_rpow] at h
  have hhi : Tendsto (fun x : ℝ ↦ ((⌊x ^ s⌋₊ : ℝ) / x ^ s) ^ β) atTop (𝓝 1) := by
    have h := (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto.comp
      ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hts)
    rwa [Real.one_rpow] at h
  have hpow {x : ℝ} (hx0 : 0 < x) : (x ^ s) ^ β = x ^ (-(1 / γ)) := by
    rw [← Real.rpow_mul hx0.le]; congr 1; dsimp [β]; field_simp [hs.1.ne', hγ.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  · have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [Pi.div_apply, Real.div_rpow (by positivity) (Real.rpow_pos_of_pos hx0 s).le, hpow hx0]
    exact div_le_div_of_nonneg_right (survivalFun_holePareto_floor_bounds hγ hs hx).1
      (Real.rpow_nonneg hx0.le _)
  · have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [Pi.div_apply, Real.div_rpow (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hx0 s).le, hpow hx0]
    exact div_le_div_of_nonneg_right (survivalFun_holePareto_floor_bounds hγ hs hx).2
      (Real.rpow_nonneg hx0.le _)
private lemma one_lt_jump_point {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) : 1 < ((n + 1 : ℕ) : ℝ) ^ (1 / (γ * s)) :=
  Real.one_lt_rpow (by exact_mod_cast Nat.succ_lt_succ hn) (one_div_pos.mpr (mul_pos hγ hs.1))
private lemma cdf_gap_eq_one_sub_inv_jump {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ}
    {x : ℝ} (hx : x ∈ Icc (((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2)
      (((n + 1 : ℕ) : ℝ) ^ (1 / s))) :
    cdf (holeParetoMeasure γ s) x = 1 - 1 / (((n + 1 : ℕ) : ℝ) ^ (1 / (γ * s))) := by
  rw [cdf_holeParetoMeasure_gap_closure hγ hs hx, one_div ((_ : ℝ) ^ _),
    ← Real.rpow_neg (Nat.cast_nonneg _)]
/-- Value `(n^(1/s) + (n+1)^(1/s)) / 2` of `tailQuantile` at `t_n = (n + 1) ^ (1 / (γ * s))`. -/
theorem tailQuantile_holeParetoMeasure_jump_point {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    tailQuantile (holeParetoMeasure γ s) (((n + 1 : ℕ) : ℝ) ^ (1 / (γ * s))) =
      ((n : ℝ) ^ (1 / s) + ((n + 1 : ℕ) : ℝ) ^ (1 / s)) / 2 := by
  let μ : Measure ℝ := holeParetoMeasure γ s; let _ := isProbabilityMeasure_holeParetoMeasure hγ s
  set tₙ : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / (γ * s))
  set aₙ : ℝ := (n : ℝ) ^ (1 / s); set cₙ : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / s)
  set bₙ : ℝ := (aₙ + cₙ) / 2; have htₙ_gt1 : 1 < tₙ := one_lt_jump_point hγ hs hn
  have htₙ_pos : 0 < tₙ := zero_lt_one.trans htₙ_gt1
  have hu0 : 0 < 1 - 1 / tₙ := sub_pos.mpr ((div_lt_one htₙ_pos).mpr htₙ_gt1)
  have hu1 : 1 - 1 / tₙ < 1 := sub_lt_self 1 (by positivity)
  have hac_lt : aₙ < cₙ := nat_rpow_inv_strictMono hs.1 (Nat.lt_succ_self n)
  have hcdf_bₙ : cdf μ bₙ = 1 - 1 / tₙ :=
    cdf_gap_eq_one_sub_inv_jump hγ hs ⟨le_rfl, by dsimp [bₙ]; linarith⟩
  rw [tailQuantile_def]; refine le_antisymm ((Measure.quantile_le_iff μ hu0 hu1).mpr hcdf_bₙ.ge) ?_
  by_contra hlt; push Not at hlt; set q' : ℝ := max (μ.quantile (1 - 1 / tₙ)) aₙ
  have hq'_lt : q' < bₙ := max_lt hlt (by dsimp [bₙ]; linarith)
  have hle_cdf : 1 - 1 / tₙ ≤ cdf μ q' :=
    (Measure.le_cdf_quantile μ hu1).trans (monotone_cdf μ (le_max_left _ _))
  have hsurv_q' := survivalFun_holeParetoMeasure_active hγ hs hn ⟨le_max_right _ _, hq'_lt.le⟩
  have h2q_lt : 2 * q' - aₙ < cₙ := by dsimp [bₙ] at hq'_lt; linarith
  have h2q_pos : 0 < 2 * q' - aₙ := by
    linarith [nat_rpow_inv_ge_one hs.1 hn, le_max_right (μ.quantile (1 - 1 / tₙ)) aₙ]
  have hpow_gt : cₙ ^ (-(1 / γ)) < (2 * q' - aₙ) ^ (-(1 / γ)) := by
    rw [Real.rpow_neg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Real.rpow_neg h2q_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos h2q_pos _)
      (Real.rpow_lt_rpow h2q_pos.le h2q_lt (one_div_pos.mpr hγ))
  have hcₙ_pow : cₙ ^ (-(1 / γ)) = 1 / tₙ := by
    dsimp [cₙ, tₙ]; rw [one_div ((_ : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_neg (Nat.cast_nonneg _)]; congr 1; ring
  rw [survivalFun_def] at hsurv_q'; linarith [hcₙ_pow]
/-- For `t > (n + 1) ^ (1 / (γ * s))`, `tailQuantile` jumps to at least `(n + 1) ^ (1 / s)`. -/
theorem tailQuantile_holeParetoMeasure_ge_of_gt_jump_point {γ s : ℝ} (hγ : 0 < γ)
    (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : ((n + 1 : ℕ) : ℝ) ^ (1 / (γ * s)) < t) :
    ((n + 1 : ℕ) : ℝ) ^ (1 / s) ≤ tailQuantile (holeParetoMeasure γ s) t := by
  let μ : Measure ℝ := holeParetoMeasure γ s; let _ := isProbabilityMeasure_holeParetoMeasure hγ s
  set tₙ : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / (γ * s)); set cₙ : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / s)
  have htₙ_pos : 0 < tₙ := zero_lt_one.trans (one_lt_jump_point hγ hs hn)
  have hu_lt : 1 - 1 / tₙ < 1 - 1 / t := sub_lt_sub_left (one_div_lt_one_div_of_lt htₙ_pos ht) 1
  have hac_lt : (n : ℝ) ^ (1 / s) < cₙ := nat_rpow_inv_strictMono hs.1 (Nat.lt_succ_self n)
  have hcdf_cₙ : cdf μ cₙ = 1 - 1 / tₙ := cdf_gap_eq_one_sub_inv_jump hγ hs ⟨by linarith, le_rfl⟩
  rw [tailQuantile_def]; by_contra hlt; push Not at hlt
  have hle_cdf := Measure.le_cdf_quantile μ (sub_lt_self 1 (one_div_pos.mpr (htₙ_pos.trans ht)))
  linarith [monotone_cdf μ hlt.le]
/-- Jump discontinuity of `tailQuantile` at every `t_n = (n + 1) ^ (1 / (γ * s))` (`n ≥ 1`). -/
theorem not_continuousAt_tailQuantile_holeParetoMeasure {γ s : ℝ} (hγ : 0 < γ)
    (hs : s ∈ Ioc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ¬ ContinuousAt (tailQuantile (holeParetoMeasure γ s)) (((n + 1 : ℕ) : ℝ) ^ (1 / (γ * s))) := by
  intro hcont; set tₙ : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / (γ * s))
  set aₙ : ℝ := (n : ℝ) ^ (1 / s); set cₙ : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / s)
  have hac_lt : aₙ < cₙ := nat_rpow_inv_strictMono hs.1 (Nat.lt_succ_self n)
  have hlt_mid : tailQuantile (holeParetoMeasure γ s) tₙ < (aₙ + 3 * cₙ) / 4 := by
    rw [tailQuantile_holeParetoMeasure_jump_point hγ hs hn]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hlt_mid))
  have hmem : dist (tₙ + δ / 2) tₙ < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
  linarith [hball hmem, tailQuantile_holeParetoMeasure_ge_of_gt_jump_point hγ hs hn
    (lt_add_of_pos_right tₙ (half_pos hδ))]
/-- Refutation of `IsStandardKaramataTailQuantile` for `holeParetoMeasure γ s` on any `[t₀, ∞)`. -/
theorem not_isStandardKaramataTailQuantile_holePareto {γ s : ℝ} (hγ : 0 < γ)
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ¬ ∃ b A t₀, IsStandardKaramataTailQuantile (holeParetoMeasure γ s) γ b A t₀ := by
  rintro ⟨b, A, t₀, hstd⟩
  rcases isStandardKaramataTailQuantile_iff.mp hstd with ⟨_, _, ht₀, hb_meas, hb_bdd, _, hrep⟩
  have ht_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / (γ * s))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr (mul_pos hγ hs.1))).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_top.eventually (eventually_gt_atTop t₀))
  set tₙ : ℝ := (((max N 1 + 1 : ℕ) : ℝ)) ^ (1 / (γ * s))
  have htₙ_gt : t₀ < tₙ := hN (max N 1) (le_max_left N 1)
  have hprim_contOn : ContinuousOn (fun x ↦ ∫ u in t₀..x, b u / u) (Set.uIcc t₀ (tₙ + 1)) :=
    intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_div_of_bddAbove ht₀ hb_meas hb_bdd le_rfl (by linarith))
      (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
  rw [uIcc_of_le (by linarith)] at hprim_contOn
  have hrhs_contAt : ContinuousAt (fun x : ℝ ↦ A * x ^ γ * Real.exp (∫ u in t₀..x, b u / u)) tₙ :=
    (continuousAt_const.mul
      (Real.continuousAt_rpow_const tₙ γ (Or.inl (ht₀.trans htₙ_gt).ne'))).mul
      (Real.continuous_exp.continuousAt.comp
        (hprim_contOn.continuousAt (Icc_mem_nhds htₙ_gt (by linarith))))
  have heq : tailQuantile (holeParetoMeasure γ s) =ᶠ[𝓝 tₙ]
      fun x : ℝ ↦ A * x ^ γ * Real.exp (∫ u in t₀..x, b u / u) := by
    filter_upwards [Ici_mem_nhds htₙ_gt] with x hx using hrep x hx
  exact not_continuousAt_tailQuantile_holeParetoMeasure hγ hs (le_max_right N 1)
    (hrhs_contAt.congr heq.symm)
/-- `holeParetoMeasure γ s` fails `IsVonMisesTailQuantile` for every choice of `b, A, C, ρ`. -/
theorem not_isVonMisesTailQuantile_holePareto {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1) :
    ¬ ∃ b A C ρ, IsVonMisesTailQuantile (holeParetoMeasure γ s) γ b A C ρ :=
  fun ⟨b, _, _, _, hvm⟩ ↦ not_isStandardKaramataTailQuantile_holePareto hγ hs
    ⟨b, _, 2, hvm.isStandardKaramataTailQuantile one_lt_two⟩
/-- Validity of `IsLogKaramataTailQuantile` for `holeParetoMeasure γ s` (`γ > 0`, `s ∈ (0, 1]`). -/
theorem exists_isLogKaramataTailQuantile_holePareto {γ s : ℝ} (hγ : 0 < γ)
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ a b A, IsLogKaramataTailQuantile (holeParetoMeasure γ s) γ a b A := by
  let _ := isProbabilityMeasure_holeParetoMeasure hγ s
  exact exists_isLogKaramataTailQuantile hγ ⟨1, zero_lt_one, holeParetoMeasure_Iio_one_eq_zero γ hs⟩
    (isRegularlyVarying_survivalFun_holeParetoMeasure hγ hs)

/-- Disproof of the gap-interval piecewise generative and CDF formulas (`γ = 1`, `s = 1 / 2`,
`n = 1`, `I₁ = [1, 5 / 2]`, `J₁ = (5 / 2, 4)`): (1) any measurable map `g` collapsing `J₁` to the
constant `(1 + 4) / 2 = 5 / 2` disagrees with `holeTransform (1 / 2)` on `J₁` and creates an atom
of `paretoMeasure 1 1` pushforward mass `≥ 4 / 35 > 0` at `5 / 2`, and (2) the displayed second CDF
branch `1 - ((⌊x^s⌋₊^(1/s) + (⌊x^s⌋₊ + 1)^(1/s)) / 2) ^ (-1 / γ)` drops from `3 / 4` at `x = 5 / 2`
to `3 / 5` at `x = 3 ∈ J₁`, violating monotonicity and `cdf` agreement. -/
theorem counterexample_holePareto_piecewise_displays :
    (3 : ℝ) ∈ holeGapInterval (1 / 2) 1 ∧
      holeTransform (1 / 2) 3 = 2 ∧
      (∀ g : ℝ → ℝ, Measurable g → (∀ z ∈ holeGapInterval (1 / 2) 1, g z = 5 / 2) →
        ENNReal.ofReal (4 / 35) ≤ (paretoMeasure 1 1).map g {5 / 2}) ∧
      let H_disp : ℝ → ℝ := fun x ↦
        let b := ((⌊x ^ (1 / 2 : ℝ)⌋₊ : ℝ)) ^ (2 : ℝ)
        let c := (((⌊x ^ (1 / 2 : ℝ)⌋₊ + 1 : ℕ) : ℝ)) ^ (2 : ℝ)
        if x - b ≤ (c - b) / 2 then 1 - (b + 2 * (x - b))⁻¹ else 1 - ((b + c) / 2)⁻¹
      H_disp (5 / 2) = 3 / 4 ∧ H_disp 3 = 3 / 5 ∧
        H_disp 3 ≠ cdf (holeParetoMeasure 1 (1 / 2)) 3 ∧ ¬ MonotoneOn H_disp (Ici 1) := by
  have hs : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hgap_eq : holeGapInterval (1 / 2) 1 = Ioo (5 / 2) 4 := by
    rw [holeGapInterval_def]; norm_num
  have h3_gap : (3 : ℝ) ∈ holeGapInterval (1 / 2) 1 := by rw [hgap_eq]; norm_num
  have htr3 : holeTransform (1 / 2) 3 = 2 := by
    rw [holeTransform_eq_avg_of_mem_Ico hs (n := 1) le_rfl (by norm_num)]; norm_num
  have hatom : ∀ g : ℝ → ℝ, Measurable g → (∀ z ∈ holeGapInterval (1 / 2) 1, g z = 5 / 2) →
      ENNReal.ofReal (4 / 35) ≤ (paretoMeasure 1 1).map g {5 / 2} := fun g hg hgz ↦ by
    let _ := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
    rw [Measure.map_apply hg (measurableSet_singleton _)]
    have hsub : Ioc (5 / 2 : ℝ) (7 / 2) ⊆ g ⁻¹' {5 / 2} := fun z hz ↦ by
      rw [mem_preimage, mem_singleton_iff]
      exact hgz z (by rw [hgap_eq]; exact ⟨hz.1, by linarith [hz.2]⟩)
    refine le_trans ?_ (measure_mono hsub)
    have hcdf := Measure.measureReal_Ioc_eq_cdf_sub (paretoMeasure 1 1)
      (by norm_num : (5 / 2 : ℝ) ≤ 7 / 2)
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one (7 / 2),
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one (5 / 2),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), Real.rpow_one, Real.rpow_one,
      measureReal_def] at hcdf
    norm_num at hcdf
    have hne : paretoMeasure 1 1 (Ioc (5 / 2) (7 / 2)) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal hcdf.symm.le
  refine ⟨h3_gap, htr3, hatom, ?_⟩
  intro H_disp
  have hfl52 : ⌊(5 / 2 : ℝ) ^ (1 / 2 : ℝ)⌋₊ = 1 :=
    floor_rpow_eq_of_mem_Ico (s := 1 / 2) (by norm_num) (n := 1) (by norm_num)
  have hfl3 : ⌊(3 : ℝ) ^ (1 / 2 : ℝ)⌋₊ = 1 :=
    floor_rpow_eq_of_mem_Ico (s := 1 / 2) (by norm_num) (n := 1) (by norm_num)
  have hH52 : H_disp (5 / 2) = 3 / 4 := by dsimp [H_disp]; rw [hfl52]; norm_num
  have hH3 : H_disp 3 = 3 / 5 := by dsimp [H_disp]; rw [hfl3]; norm_num
  have hcdf3 : cdf (holeParetoMeasure 1 (1 / 2)) 3 = 3 / 4 := by
    have hc := cdf_holeParetoMeasure_gap_closure zero_lt_one hs (n := 1) (x := 3) (by norm_num)
    norm_num at hc; exact hc
  exact ⟨hH52, hH3, by rw [hH3, hcdf3]; norm_num, fun hmono ↦ by
    have hle := hmono (by norm_num : (1 : ℝ) ≤ 5 / 2) (by norm_num : (1 : ℝ) ≤ 3) (by norm_num)
    linarith⟩

end Papers.arxiv_2505_22371
