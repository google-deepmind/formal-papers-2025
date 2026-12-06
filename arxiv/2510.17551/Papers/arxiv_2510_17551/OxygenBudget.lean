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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oxygen Exposure Extension, Budget Dichotomy, and Zero-Inert Hold Consolidation

Section 3.3 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `OxygenDoseExt`, `OxygenDoseExt.doseRate`, `PureProfile.doseAccum`,
  `RelaxedProfile.doseAccum`, `PureProfile.toRelaxed_doseAccum`: cumulative oxygen exposure
  extension `(χ, C̄)` and dose accumulation (`eq:oxygen-budget`).
* `oxygenBudget_envelope_optimal`, `oxygenBudget_departure_pos_measure`: optimality of the
  minimum-inert envelope under a slack oxygen budget and positive-measure departure dichotomy
  under a binding budget (`eq:oxygen-budget`).
* `stagedAscentTime`, `StagedZeroInertSubprofile`, `StagedZeroInertSubprofile.consolidated`,
  `suffixRiskFrom`, `StagedZeroInertSubprofile.zeroInert_hold_consolidation`,
  `StagedZeroInertSubprofile.zeroInert_hold_consolidation_with_suffix`: consolidation of
  zero-inert holds to the deepest point of a feasibility interval (`thm:zero-inert`).
* `oxygenDwellShift_tissue_indep`, `oxygenDwellShift_dose_eq`, `oxygenDwellShift_dose_pos`,
  `oxygenSplitDwell_dose_diff`: depth-sensitive oxygen exposure diagnostic
  (`rem:oxygen-diagnostic`).

## Source correspondence

* `main.tex`: Section 3.3 (`eq:oxygen-budget`, `thm:zero-inert`,
  `rem:oxygen-diagnostic`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

namespace DecompressionModel
variable {G : Type*} (m : DecompressionModel G)

private lemma ambientPressure_val (z : ℝ) : m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma inspiredInert_val (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl
private lemma ppO2_val (g : G) (z : ℝ) :
    m.ppO2 g z = m.fO2 g * (m.ambientPressure z - m.w) := rfl

end DecompressionModel

private lemma tissueCoord_vec_continuousOn {G : Type*} {m : DecompressionModel G}
    (P : EuclideanSpace ℝ (Fin m.n)) {q : ℝ → ℝ} {T : ℝ}
    (hq : IntervalIntegrable q volume 0 T) :
    ContinuousOn (fun s => WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (P i) q s)
      (Set.uIcc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr <| (PiLp.continuous_toLp 2 _).comp (continuous_pi
    fun _ => continuousOn_iff_continuous_domRestrict.mp (continuousOn_tissueCoord hq))

/-! ## Oxygen Exposure Extension -/

/-- Cumulative oxygen exposure extension `(χ, C̄)` (`eq:oxygen-budget`). -/
structure OxygenDoseExt (G : Type*) (m : DecompressionModel G) where
  /-- Nondecreasing oxygen dose rate `χ : ℝ_+ → ℝ_+` as a function of `ppO_2`. -/
  chi : ℝ → ℝ
  /-- Nonnegativity of `χ` on `ℝ_+`. -/
  hchi_nonneg : ∀ p ∈ Set.Ici (0 : ℝ), 0 ≤ chi p
  /-- Monotonicity of `χ` on `ℝ_+`. -/
  hchi_mono : MonotoneOn chi (Set.Ici (0 : ℝ))
  /-- Cumulative oxygen exposure cap `C̄ ≥ 0`. -/
  cBar : ℝ
  /-- Nonnegativity of the cumulative oxygen exposure cap `C̄`. -/
  hcBar : 0 ≤ cBar

namespace OxygenDoseExt
variable {G : Type*} {m : DecompressionModel G} (ext : OxygenDoseExt G m)

/-- Instantaneous oxygen dose rate `d_g(z) = χ(ppO_2(g, z))`. -/
@[expose] def doseRate (g : G) (z : ℝ) : ℝ := ext.chi (m.ppO2 g z)

/-- Nonnegativity of `doseRate g z` for `0 ≤ z`. -/
theorem doseRate_nonneg (g : G) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ ext.doseRate g z :=
  ext.hchi_nonneg _ (mul_nonneg (m.hfO2_nonneg g) (m.ambientPressure_sub_w_pos hz).le)

/-- Monotonicity of `doseRate g z` in depth `z` for `0 ≤ z₁ ≤ z₂`. -/
theorem doseRate_mono_depth (g : G) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) :
    ext.doseRate g z₁ ≤ ext.doseRate g z₂ :=
  ext.hchi_mono (mul_nonneg (m.hfO2_nonneg g) (m.ambientPressure_sub_w_pos hz₁).le)
    (mul_nonneg (m.hfO2_nonneg g) (m.ambientPressure_sub_w_pos (hz₁.trans hz)).le)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (m.ambientPressure_mono hz) m.w) (m.hfO2_nonneg g))

/-- Upper bound on `doseRate g z` for `z ∈ [0, Z_max]`. -/
theorem doseRate_le (g : G) {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) :
    ext.doseRate g z ≤ ext.chi (m.ambientPressure m.zMax - m.w) := by
  have hfO2_le : m.fO2 g ≤ 1 := by linarith [m.hfrac_sum g, m.hfN2_nonneg g, m.hfHe_nonneg g]
  have hpp_le : m.ppO2 g z ≤ m.ambientPressure m.zMax - m.w := by
    rw [DecompressionModel.ppO2_val]
    simpa only [one_mul] using mul_le_mul hfO2_le (sub_le_sub_right (m.ambientPressure_mono hz.2)
      m.w) (m.ambientPressure_sub_w_pos hz.1).le zero_le_one
  exact ext.hchi_mono (mul_nonneg (m.hfO2_nonneg g) (m.ambientPressure_sub_w_pos hz.1).le)
    (m.ambientPressure_sub_w_pos m.hzMax).le hpp_le

private lemma chi_max_measurable : Measurable (fun p => ext.chi (max 0 p)) :=
  Monotone.measurable fun _ _ h => ext.hchi_mono (le_max_left 0 _) (le_max_left 0 _)
    (max_le_max le_rfl h)

/-- `AEStronglyMeasurable` of `t ↦ ext.doseRate g (p.z t)` along any depth trajectory `p`. -/
theorem doseRate_aestronglyMeasurable {u : ℝ} (p : DepthTrajectory m u) (g : G) :
    AEStronglyMeasurable (fun t => ext.doseRate g (p.z t))
      (volume.restrict (Set.Ioc 0 p.horizon)) := by
  have hpp_cont : ContinuousOn (fun t => m.ppO2 g (p.z t)) (Set.Ioc 0 p.horizon) :=
    (continuousOn_const.mul ((continuousOn_const.add
      (continuousOn_const.mul p.z_continuousOn)).sub continuousOn_const)).mono
      Set.Ioc_subset_Icc_self
  refine ((ext.chi_max_measurable.comp_aemeasurable
    (hpp_cont.aemeasurable measurableSet_Ioc)).aestronglyMeasurable).congr
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
  have hp_nn : 0 ≤ m.ppO2 g (p.z t) := mul_nonneg (m.hfO2_nonneg g)
    (m.ambientPressure_sub_w_pos (p.hz_range t (Set.Ioc_subset_Icc_self ht)).1).le
  dsimp only [Function.comp_apply, doseRate]
  rw [max_eq_right hp_nn]

/-- `IntervalIntegrable` of `t ↦ ext.doseRate g (p.z t)` along any depth trajectory `p`. -/
theorem doseRate_intervalIntegrable {u : ℝ} (p : DepthTrajectory m u) (g : G) :
    IntervalIntegrable (fun t => ext.doseRate g (p.z t)) volume 0 p.horizon := by
  refine intervalIntegrable_iff.mpr <| Set.uIoc_of_le p.hhorizon ▸ MeasureTheory.Integrable.mono'
    (integrableOn_const (C := ext.chi (m.ambientPressure m.zMax - m.w)) (by simp))
    (ext.doseRate_aestronglyMeasurable p g)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
  have hm := Set.Ioc_subset_Icc_self ht
  simpa only [Real.norm_of_nonneg (ext.doseRate_nonneg g (p.hz_range t hm).1)] using
    ext.doseRate_le g (p.hz_range t hm)

end OxygenDoseExt

section
variable {G : Type*} {m : DecompressionModel G}

/-- Cumulative oxygen exposure `C(T) = ∫_0^T d_{g(t)}(z(t)) dt` along a pure profile. -/
@[expose] noncomputable def PureProfile.doseAccum [MeasurableSpace G] (p : PureProfile m)
    (ext : OxygenDoseExt G m) : ℝ :=
  ∫ t in (0 : ℝ)..p.horizon, ext.doseRate (p.g t) (p.z t)

/-- Cumulative oxygen exposure `C(T) = ∫_0^T ∑_g α_g(t) d_g(z(t)) dt` along a relaxed profile. -/
@[expose] noncomputable def RelaxedProfile.doseAccum [Fintype G] (p : RelaxedProfile m)
    (ext : OxygenDoseExt G m) : ℝ :=
  ∫ t in (0 : ℝ)..p.horizon, ∑ g : G, p.alpha t g * ext.doseRate g (p.z t)

/-- Compatibility of `doseAccum` under `PureProfile.toRelaxed`. -/
@[simp] theorem PureProfile.toRelaxed_doseAccum [MeasurableSpace G] [Fintype G] [DecidableEq G]
    [MeasurableSingletonClass G] (p : PureProfile m) (ext : OxygenDoseExt G m) :
    p.toRelaxed.doseAccum ext = p.doseAccum ext := by
  rw [RelaxedProfile.doseAccum, PureProfile.doseAccum, PureProfile.toRelaxed_toDepthTrajectory]
  congr 1; ext t
  rw [Finset.sum_eq_single (p.g t) (fun g _ hg => by simp [PureProfile.toRelaxed_alpha, Ne.symm hg])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [PureProfile.toRelaxed_alpha]

/-- Nonnegativity of `PureProfile.doseAccum`. -/
theorem PureProfile.doseAccum_nonneg [MeasurableSpace G] (p : PureProfile m)
    (ext : OxygenDoseExt G m) : 0 ≤ p.doseAccum ext :=
  intervalIntegral.integral_nonneg p.hhorizon fun t ht =>
    ext.doseRate_nonneg (p.g t) (p.hz_range t ht).1

/-- Interval integrability of the oxygen dose rate along a pure profile. -/
theorem PureProfile.doseRate_intervalIntegrable [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (p : PureProfile m) (ext : OxygenDoseExt G m) :
    IntervalIntegrable (fun t => ext.doseRate (p.g t) (p.z t)) volume 0 p.horizon := by
  classical
  have := Fintype.ofFinite G
  have hsum : (fun t => ext.doseRate (p.g t) (p.z t)) =
      ∑ g : G, fun t => Set.indicator {x | p.g x = g} (fun x => ext.doseRate g (p.z x)) t := by
    ext t; simp [Set.indicator]
  rw [hsum]
  refine IntervalIntegrable.sum Finset.univ fun g _ => intervalIntegrable_iff.mpr <|
    Set.uIoc_of_le p.hhorizon ▸ MeasureTheory.Integrable.mono' (integrableOn_const
      (C := ext.chi (m.ambientPressure m.zMax - m.w)) (by simp))
      ((ext.doseRate_aestronglyMeasurable p.toDepthTrajectory g).indicator
        (p.hg_meas (measurableSet_singleton g)))
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
  have hm := Set.Ioc_subset_Icc_self ht; refine (norm_indicator_le_norm_self _ _).trans ?_
  simpa only [Real.norm_of_nonneg (ext.doseRate_nonneg g (p.hz_range t hm).1)] using
    ext.doseRate_le g (p.hz_range t hm)

/-- Interval integrability of the relaxed oxygen dose rate along a relaxed profile. -/
theorem RelaxedProfile.doseRate_intervalIntegrable [Fintype G] (p : RelaxedProfile m)
    (ext : OxygenDoseExt G m) :
    IntervalIntegrable (fun t => ∑ g : G, p.alpha t g * ext.doseRate g (p.z t))
      volume 0 p.horizon := by
  have hInt : IntervalIntegrable (∑ g : G, fun t => p.alpha t g * ext.doseRate g (p.z t))
      volume 0 p.horizon := by
    refine IntervalIntegrable.sum Finset.univ fun g _ => intervalIntegrable_iff.mpr <|
      Set.uIoc_of_le p.hhorizon ▸ MeasureTheory.Integrable.mono' (integrableOn_const
        (C := ext.chi (m.ambientPressure m.zMax - m.w)) (by simp))
        ((p.halpha_meas g).aestronglyMeasurable.mul
          (ext.doseRate_aestronglyMeasurable p.toDepthTrajectory g))
        ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.halpha_nonneg,
      (ae_restrict_iff' measurableSet_Icc).mp p.halpha_sum] with t hnn hs ht
    have hm := Set.Ioc_subset_Icc_self ht
    have ha_le : p.alpha t g ≤ 1 := by
      have h1 := Finset.single_le_sum (f := fun g' => p.alpha t g')
        (fun g' _ => hnn hm g') (Finset.mem_univ g); linarith [hs hm]
    rw [norm_mul, Real.norm_of_nonneg (hnn hm g),
      Real.norm_of_nonneg (ext.doseRate_nonneg g (p.hz_range t hm).1)]
    simpa only [one_mul] using mul_le_mul ha_le (ext.doseRate_le g (p.hz_range t hm))
      (ext.doseRate_nonneg g (p.hz_range t hm).1) zero_le_one
  convert hInt using 1; ext t; simp

/-- Nonnegativity of `RelaxedProfile.doseAccum`. -/
theorem RelaxedProfile.doseAccum_nonneg [Fintype G] (p : RelaxedProfile m)
    (ext : OxygenDoseExt G m) : 0 ≤ p.doseAccum ext := by
  refine intervalIntegral.integral_nonneg_of_ae_restrict p.hhorizon
    ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.halpha_nonneg] with t hnn ht
  exact Finset.sum_nonneg fun g _ =>
    mul_nonneg (hnn ht g) (ext.doseRate_nonneg g (p.hz_range t ht).1)

/-- If the minimum-inert envelope selector satisfies the cumulative oxygen budget `ext.cBar`, it
dominates any feasible relaxed profile (`eq:oxygen-budget`). -/
theorem oxygenBudget_envelope_optimal [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (ext : OxygenDoseExt G m) (p : RelaxedProfile m) (pMin : PureProfile m)
    (hpath : pMin.toDepthTrajectory = p.toDepthTrajectory)
    (hmin : ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon), m.IsMinInertGas (p.z t) (pMin.g t))
    (hbud : pMin.doseAccum ext ≤ ext.cBar) :
    pMin.doseAccum ext ≤ ext.cBar ∧
    pMin.totalRisk ≤ p.totalRisk ∧
    (∀ {lam : ℝ}, 0 ≤ lam → pMin.scalarCost lam ≤ p.scalarCost lam) :=
  let hdom := gasEnvelope_dominance_of_selector p pMin hpath hmin
  ⟨hbud, hdom.2.2.1, hdom.2.2.2⟩

/-- Departure dichotomy under a binding oxygen budget: if the minimum-inert envelope violates
`ext.cBar` while another relaxed profile `p` on the same depth path satisfies `ext.cBar`, then
`p` must depart from `m.minInertFrac (p.z t)` on a set of strictly positive Lebesgue measure and
incurs weakly larger inspired inert input (`eq:oxygen-budget`). -/
theorem oxygenBudget_departure_pos_measure [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (ext : OxygenDoseExt G m) (pMin : PureProfile m)
    (hmin : ∀ᵐ t ∂volume.restrict (Set.Icc 0 pMin.horizon), m.IsMinInertGas (pMin.z t) (pMin.g t))
    (p : RelaxedProfile m) (hpath : p.toDepthTrajectory = pMin.toDepthTrajectory)
    (hviol : ext.cBar < pMin.doseAccum ext) (hbud : p.doseAccum ext ≤ ext.cBar) :
    0 < volume {t ∈ Set.Icc 0 p.horizon |
      m.minInertFrac (p.z t) < ∑ g : G, p.alpha t g * m.inertFrac g} ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon), pMin.drivingInput t ≤ p.drivingInput t) ∧
    0 < volume {t ∈ Set.Icc 0 p.horizon | pMin.drivingInput t < p.drivingInput t} := by
  have hhor : p.horizon = pMin.horizon := congrArg DepthTrajectory.horizon hpath
  have hz : p.z = pMin.z := congrArg DepthTrajectory.z hpath
  have hmin_p : ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon),
      m.IsMinInertGas (p.z t) (pMin.g t) := by simpa only [hz, hhor] using hmin
  have hdom := gasEnvelope_dominance_of_selector p pMin hpath.symm hmin_p
  have hpos1 : 0 < volume {t ∈ Set.Icc 0 p.horizon |
      m.minInertFrac (p.z t) < ∑ g : G, p.alpha t g * m.inertFrac g} := by
    rw [pos_iff_ne_zero]; intro hzero
    have hae_not_lt : ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon),
        ¬(m.minInertFrac (p.z t) < ∑ g : G, p.alpha t g * m.inertFrac g) := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      convert hzero using 2; ext t; simp [and_comm]
    have hae_dose : ∀ᵐ t, t ∈ Set.Ioc 0 p.horizon →
        (∑ g : G, p.alpha t g * ext.doseRate g (p.z t)) = ext.doseRate (pMin.g t) (pMin.z t) := by
      refine (ae_restrict_iff' measurableSet_Ioc).mp
        (ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hmin_p, p.halpha_nonneg, p.halpha_sum,
        p.halpha_supp, hae_not_lt] with t _ hg hnn hsum hsupp hle
      have hge : m.minInertFrac (p.z t) ≤ ∑ g : G, p.alpha t g * m.inertFrac g := calc
        m.minInertFrac (p.z t) = ∑ g : G, p.alpha t g * m.minInertFrac (p.z t) := by
          rw [← Finset.sum_mul, hsum, one_mul]
        _ ≤ ∑ g : G, p.alpha t g * m.inertFrac g := Finset.sum_le_sum fun g _ => by
          by_cases hfg : m.IsFeasibleGas (p.z t) g
          · exact mul_le_mul_of_nonneg_left (m.minInertFrac_le_inertFrac hfg) (hnn g)
          · simp [hsupp g hfg]
      have hsum_zero :
          (∑ g : G, p.alpha t g * (m.inertFrac g - m.minInertFrac (p.z t))) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
          le_antisymm (not_lt.mp hle) hge, sub_self]
      have hzero_term := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => by
        by_cases hfg : m.IsFeasibleGas (p.z t) g
        · exact mul_nonneg (hnn g) (sub_nonneg.mpr (m.minInertFrac_le_inertFrac hfg))
        · simp [hsupp g hfg]).mp hsum_zero
      calc ∑ g : G, p.alpha t g * ext.doseRate g (p.z t)
          = ∑ g : G, p.alpha t g * ext.doseRate (pMin.g t) (pMin.z t) :=
            Finset.sum_congr rfl fun g _ => by
              by_cases ha0 : p.alpha t g = 0
              · simp [ha0]
              · have heq := sub_eq_zero.mp
                  ((mul_eq_zero.mp (hzero_term g (Finset.mem_univ g))).resolve_left ha0)
                have hfO2_eq : m.fO2 g = m.fO2 (pMin.g t) := by
                  linarith [m.inertFrac_eq_one_sub g, m.inertFrac_eq_one_sub (pMin.g t),
                    hg.eq_minInertFrac]
                simp [OxygenDoseExt.doseRate, DecompressionModel.ppO2_val, hfO2_eq, hz]
        _ = ext.doseRate (pMin.g t) (pMin.z t) := by rw [← Finset.sum_mul, hsum, one_mul]
    have heq_dose : p.doseAccum ext = pMin.doseAccum ext := by
      change (∫ t in (0 : ℝ)..p.horizon, ∑ g : G, p.alpha t g * ext.doseRate g (p.z t)) =
        ∫ t in (0 : ℝ)..pMin.horizon, ext.doseRate (pMin.g t) (pMin.z t)
      rw [← hhor]; exact intervalIntegral.integral_congr_ae (Set.uIoc_of_le p.hhorizon ▸ hae_dose)
    linarith
  have hpos2 : 0 < volume {t ∈ Set.Icc 0 p.horizon | pMin.drivingInput t < p.drivingInput t} := by
    rw [pos_iff_ne_zero]; intro hzero
    have hae_not : ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon),
        ¬(pMin.drivingInput t < p.drivingInput t) := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      convert hzero using 2; ext t; simp [and_comm]
    have hae_in : ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon),
        ¬(m.minInertFrac (p.z t) < ∑ g : G, p.alpha t g * m.inertFrac g) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hmin_p, hae_not] with t ht hg hnot hlt
      rw [pure_drivingInput_eq, relaxed_drivingInput_eq, ← hz] at hnot; apply hnot
      have hsum_eq : ∑ g : G, p.alpha t g * m.inspiredInert g (p.z t) =
          (∑ g : G, p.alpha t g * m.inertFrac g) * (m.ambientPressure (p.z t) - m.w) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun g _ => by rw [m.inspiredInert_val]; ring
      rw [hsum_eq, m.inspiredInert_val, hg.eq_minInertFrac]
      exact mul_lt_mul_of_pos_right hlt (m.ambientPressure_sub_w_pos (p.hz_range t ht).1)
    have hzero1 : volume {t ∈ Set.Icc 0 p.horizon |
        m.minInertFrac (p.z t) < ∑ g : G, p.alpha t g * m.inertFrac g} = 0 := by
      have h1 := ae_iff.mp hae_in; rw [Measure.restrict_apply' measurableSet_Icc] at h1
      convert h1 using 2; ext t; simp [and_comm]
    exact hpos1.ne' hzero1
  exact ⟨hpos1, hdom.1, hpos2⟩

end

/-! ## Zero-Inert Hold Consolidation and Depth-Sensitive Oxygen Diagnostic -/

section
variable {G : Type*} {m : DecompressionModel G}

/-- Cumulative ascent time elapsed up to time `t` along a finite list of `(holdDur, ascentDur)`
stages (`thm:zero-inert`). -/
@[expose] def stagedAscentTime : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (h, a) :: rest, t => min a (max 0 (t - h)) + stagedAscentTime rest (t - (h + a))

private lemma stagedAscentTime_nonneg :
    ∀ (stages : List (ℝ × ℝ)), (∀ s ∈ stages, 0 ≤ s.1 ∧ 0 ≤ s.2) →
      ∀ t, 0 ≤ stagedAscentTime stages t
  | [], _, _ => le_rfl
  | (_h, _a) :: rest, hs, _t =>
      let h1 := List.forall_mem_cons.mp hs
      add_nonneg (le_min h1.1.2 (le_max_left _ _)) (stagedAscentTime_nonneg rest h1.2 _)

private lemma stagedAscentTime_le_sum :
    ∀ (stages : List (ℝ × ℝ)), (∀ s ∈ stages, 0 ≤ s.1 ∧ 0 ≤ s.2) →
      ∀ t, stagedAscentTime stages t ≤ (stages.map Prod.snd).sum
  | [], _, _ => le_rfl
  | (_h, _a) :: rest, hs, _t =>
      add_le_add (min_le_left _ _) (stagedAscentTime_le_sum rest (List.forall_mem_cons.mp hs).2 _)

private lemma stagedAscentTime_eq_zero_of_nonpos :
    ∀ (stages : List (ℝ × ℝ)), (∀ s ∈ stages, 0 ≤ s.1 ∧ 0 ≤ s.2) →
      ∀ {t : ℝ}, t ≤ 0 → stagedAscentTime stages t = 0
  | [], _, _, _ => rfl
  | (h, a) :: rest, hs, t, ht => by
      obtain ⟨⟨hh, ha⟩, hrest⟩ := List.forall_mem_cons.mp hs
      have hmin : min a (max 0 (t - h)) = 0 := by rw [max_eq_left (by linarith), min_eq_right ha]
      simp [stagedAscentTime, hmin,
        stagedAscentTime_eq_zero_of_nonpos rest hrest (by linarith : t - (h + a) ≤ 0)]

private lemma stagedAscentTime_eq_sum_of_ge :
    ∀ (stages : List (ℝ × ℝ)), (∀ s ∈ stages, 0 ≤ s.1 ∧ 0 ≤ s.2) →
      ∀ {t : ℝ}, (stages.map Prod.fst).sum + (stages.map Prod.snd).sum ≤ t →
        stagedAscentTime stages t = (stages.map Prod.snd).sum
  | [], _, _, _ => rfl
  | (h, a) :: rest, hs, t, ht => by
      obtain ⟨⟨hh, ha⟩, hrest⟩ := List.forall_mem_cons.mp hs
      have hfst : 0 ≤ (rest.map Prod.fst).sum := List.sum_nonneg fun x hx =>
        let ⟨s, hm, hs⟩ := List.mem_map.mp hx; hs ▸ (hrest s hm).1
      have hsnd : 0 ≤ (rest.map Prod.snd).sum := List.sum_nonneg fun x hx =>
        let ⟨s, hm, hs⟩ := List.mem_map.mp hx; hs ▸ (hrest s hm).2
      simp only [List.map_cons, List.sum_cons] at ht; have hle : a ≤ t - h := by linarith
      have hmin : min a (max 0 (t - h)) = a := by
        rw [max_eq_right (ha.trans hle), min_eq_left hle]
      simp [stagedAscentTime, hmin,
        stagedAscentTime_eq_sum_of_ge rest hrest (by linarith : _ ≤ t - (h + a))]

private lemma stagedAscentTime_sub_hold_le :
    ∀ (stages : List (ℝ × ℝ)), (∀ s ∈ stages, 0 ≤ s.1 ∧ 0 ≤ s.2) →
      ∀ {t : ℝ}, t ≤ (stages.map Prod.fst).sum + (stages.map Prod.snd).sum →
        t - (stages.map Prod.fst).sum ≤ stagedAscentTime stages t
  | [], _, t, ht => by simpa [stagedAscentTime] using ht
  | (h, a) :: rest, hs, t, ht => by
      obtain ⟨⟨hh, ha⟩, hrest⟩ := List.forall_mem_cons.mp hs
      have hfst : 0 ≤ (rest.map Prod.fst).sum := List.sum_nonneg fun x hx =>
        let ⟨s, hm, hs⟩ := List.mem_map.mp hx; hs ▸ (hrest s hm).1
      have hrec_nn := stagedAscentTime_nonneg rest hrest (t - (h + a))
      simp only [stagedAscentTime, List.map_cons, List.sum_cons]
      by_cases h1 : t ≤ h
      · have h0 : 0 ≤ min a (max 0 (t - h)) := le_min ha (le_max_left _ _); linarith
      · by_cases h2 : t ≤ h + a
        · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; linarith
        · simp only [List.map_cons, List.sum_cons] at ht
          have hrec := stagedAscentTime_sub_hold_le rest hrest (by linarith : t - (h + a) ≤ _)
          rw [max_eq_right (by linarith), min_eq_left (by linarith)]; linarith

private lemma stagedAscentTime_continuous :
    ∀ (stages : List (ℝ × ℝ)), Continuous (stagedAscentTime stages)
  | [] => continuous_const
  | (_h, _a) :: rest =>
      (continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))).add
        ((stagedAscentTime_continuous rest).comp (continuous_id.sub continuous_const))

/-- Staged subprofile on a connected feasibility interval `[zLow, zHigh]` using a zero-inert
gas `g0`, alternating holds and max-rate ascents (`thm:zero-inert`). -/
structure StagedZeroInertSubprofile (G : Type*) (m : DecompressionModel G) where
  /-- Zero-inert breathing gas `g0` with `F_I(g0) = 0`. -/
  g0 : G
  /-- Zero inert fraction hypothesis `F_I(g0) = 0`. -/
  hg0_inert : m.inertFrac g0 = 0
  /-- Lower (exit) depth `z_l ≥ 0`. -/
  zLow : ℝ
  /-- Higher (entry) depth `z_h > z_l`. -/
  zHigh : ℝ
  /-- Nonnegativity of `zLow`. -/
  hzLow_nonneg : 0 ≤ zLow
  /-- Strict ordering `zLow < zHigh`. -/
  hz_lt : zLow < zHigh
  /-- Upper bound `zHigh ≤ m.zMax`. -/
  hzHigh_le : zHigh ≤ m.zMax
  /-- Feasibility of `g0` throughout `[zLow, zHigh]`. -/
  hg0_feas : ∀ z ∈ Set.Icc zLow zHigh, m.IsFeasibleGas z g0
  /-- Finite sequence of `(holdDuration, ascentDuration)` stages. -/
  stages : List (ℝ × ℝ)
  /-- Nonnegativity of every stage's hold and ascent durations. -/
  hstages_nonneg : ∀ s ∈ stages, 0 ≤ s.1 ∧ 0 ≤ s.2
  /-- Total max-rate ascent matches the depth drop `zHigh - zLow`. -/
  htotal_drop : (stages.map Prod.snd).sum * m.zDotMax = zHigh - zLow
  /-- Entry tissue inert gas tension vector `P_in ∈ ℝ_+^n`. -/
  pIn : EuclideanSpace ℝ (Fin m.n)
  /-- Nonnegativity of entry tissue tensions. -/
  hpIn_nonneg : ∀ i, 0 ≤ pIn i

/-- Combined suffix running plus terminal risk evaluated from an entry tissue vector `pEntry`. -/
@[expose] noncomputable def suffixRiskFrom (m : DecompressionModel G) (T_suf : ℝ)
    (zSuf qSuf : ℝ → ℝ) (pEntry : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  (∫ t in (0 : ℝ)..T_suf, m.runningPenalty (zSuf t)
    (WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (pEntry i) qSuf t)) +
  m.psi (WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (pEntry i) qSuf T_suf)

namespace StagedZeroInertSubprofile
variable (sub : StagedZeroInertSubprofile G m)

/-- Total hold duration `H = ∑_j τ_j` of the staged subprofile. -/
@[expose] def totalHoldTime : ℝ := (sub.stages.map Prod.fst).sum
/-- Total ascent duration `A = ∑_j δ_j` of the staged subprofile. -/
@[expose] def totalAscentTime : ℝ := (sub.stages.map Prod.snd).sum
/-- Total elapsed duration `T_sub = H + A` of the staged subprofile. -/
@[expose] def duration : ℝ := sub.totalHoldTime + sub.totalAscentTime
/-- Nonnegativity of `totalHoldTime`. -/
theorem totalHoldTime_nonneg : 0 ≤ sub.totalHoldTime := List.sum_nonneg fun _ hx =>
  let ⟨s, hm, hs⟩ := List.mem_map.mp hx; hs ▸ (sub.hstages_nonneg s hm).1
/-- Exact ascent duration `(zHigh - zLow) / ż_max`. -/
theorem totalAscentTime_eq : sub.totalAscentTime = (sub.zHigh - sub.zLow) / m.zDotMax :=
  eq_div_of_mul_eq m.hzDotMax.ne' sub.htotal_drop
/-- Nonnegativity of `totalAscentTime`. -/
theorem totalAscentTime_nonneg : 0 ≤ sub.totalAscentTime := List.sum_nonneg fun _ hx =>
  let ⟨s, hm, hs⟩ := List.mem_map.mp hx; hs ▸ (sub.hstages_nonneg s hm).2
/-- Exact duration identity `duration = H + (zHigh - zLow) / ż_max`. -/
theorem duration_eq : sub.duration = sub.totalHoldTime + (sub.zHigh - sub.zLow) / m.zDotMax := by
  rw [duration, sub.totalAscentTime_eq]
/-- Nonnegativity of `duration`. -/
theorem duration_nonneg : 0 ≤ sub.duration :=
  add_nonneg sub.totalHoldTime_nonneg sub.totalAscentTime_nonneg
/-- Staged depth trajectory `z(t)` on `[0, duration]`. -/
@[expose] noncomputable def depth (t : ℝ) : ℝ :=
  sub.zHigh - m.zDotMax * stagedAscentTime sub.stages t
/-- Entry depth `z(0) = zHigh`. -/
theorem depth_zero : sub.depth 0 = sub.zHigh := by
  rw [depth, stagedAscentTime_eq_zero_of_nonpos sub.stages sub.hstages_nonneg le_rfl, mul_zero,
    sub_zero]
/-- Exit depth `z(duration) = zLow`. -/
theorem depth_end : sub.depth sub.duration = sub.zLow := by
  rw [depth, duration, totalHoldTime, totalAscentTime,
    stagedAscentTime_eq_sum_of_ge sub.stages sub.hstages_nonneg le_rfl]
  linarith [sub.htotal_drop]
/-- Depth containment `z(t) ∈ [zLow, zHigh]` for every `t`. -/
theorem depth_mem_Icc (t : ℝ) : sub.depth t ∈ Set.Icc sub.zLow sub.zHigh := by
  have h1 := stagedAscentTime_nonneg sub.stages sub.hstages_nonneg t
  have h2 := stagedAscentTime_le_sum sub.stages sub.hstages_nonneg t
  have hmul : m.zDotMax * stagedAscentTime sub.stages t ≤ sub.zHigh - sub.zLow :=
    (mul_le_mul_of_nonneg_left h2 m.hzDotMax.le).trans_eq (by linarith [sub.htotal_drop])
  rw [depth]; exact ⟨by linarith, by linarith [mul_nonneg m.hzDotMax.le h1]⟩
/-- Continuity of `sub.depth`. -/
theorem depth_continuous : Continuous sub.depth :=
  continuous_const.sub (continuous_const.mul (stagedAscentTime_continuous sub.stages))
/-- Feasibility of `g0` at every time along `sub.depth`. -/
theorem g0_feasible (t : ℝ) : m.IsFeasibleGas (sub.depth t) sub.g0 :=
  sub.hg0_feas _ (sub.depth_mem_Icc t)
/-- Tissue inert gas tension trajectory `P(t)` along the zero-inert subprofile. -/
@[expose] noncomputable def tissueState (t : ℝ) : EuclideanSpace ℝ (Fin m.n) :=
  WithLp.toLp 2 fun i => tissueCoord (m.rateConst i) (sub.pIn i)
    (fun s => m.inspiredInert sub.g0 (sub.depth s)) t
/-- Exact exponential decay formula `P_i(t) = exp(-k_i t) * P_in i` under `F_I(g0) = 0`. -/
theorem tissueState_apply (t : ℝ) (i : Fin m.n) :
    sub.tissueState t i = Real.exp (-m.rateConst i * t) * sub.pIn i := by
  have hq0 : (fun s => m.inspiredInert sub.g0 (sub.depth s)) = fun _ => (0 : ℝ) := by
    ext s; rw [m.inspiredInert_val, sub.hg0_inert, zero_mul]
  change tissueCoord (m.rateConst i) (sub.pIn i) _ t = _; rw [hq0, tissueCoord_const]; ring
/-- Accumulated running oversaturation risk along `sub`. -/
@[expose] noncomputable def accumRisk : ℝ :=
  ∫ t in (0 : ℝ)..sub.duration, m.runningPenalty (sub.depth t) (sub.tissueState t)
/-- Consolidated subprofile holding for duration `H` at `zHigh` followed by one max-rate ascent
to `zLow` (`thm:zero-inert`). -/
@[expose] def consolidated : StagedZeroInertSubprofile G m where
  g0 := sub.g0; hg0_inert := sub.hg0_inert; zLow := sub.zLow; zHigh := sub.zHigh
  hzLow_nonneg := sub.hzLow_nonneg; hz_lt := sub.hz_lt; hzHigh_le := sub.hzHigh_le
  hg0_feas := sub.hg0_feas; stages := [(sub.totalHoldTime, sub.totalAscentTime)]
  hstages_nonneg := fun s hs => (List.mem_singleton.mp hs) ▸
    ⟨sub.totalHoldTime_nonneg, sub.totalAscentTime_nonneg⟩
  htotal_drop := by simpa [totalAscentTime] using sub.htotal_drop
  pIn := sub.pIn; hpIn_nonneg := sub.hpIn_nonneg
/-- Exact duration equality between `sub.consolidated` and `sub`. -/
theorem consolidated_duration : sub.consolidated.duration = sub.duration := by
  simp [consolidated, duration, totalHoldTime, totalAscentTime]
/-- During `[0, H]`, `sub.consolidated` holds constantly at `zHigh`. -/
theorem consolidated_depth_hold {t : ℝ} (ht : t ∈ Set.Icc 0 sub.totalHoldTime) :
    sub.consolidated.depth t = sub.zHigh := by
  have h0 : min sub.totalAscentTime (max 0 (t - sub.totalHoldTime)) = 0 := by
    rw [max_eq_left (sub_nonpos.mpr ht.2), min_eq_right sub.totalAscentTime_nonneg]
  simp [depth, consolidated, stagedAscentTime, h0]
/-- During `[H, duration]`, `sub.consolidated` ascends at constant rate `-ż_max` to `zLow`. -/
theorem consolidated_depth_ascent {t : ℝ} (ht : t ∈ Set.Icc sub.totalHoldTime sub.duration) :
    sub.consolidated.depth t = sub.zHigh - m.zDotMax * (t - sub.totalHoldTime) := by
  have h1 : 0 ≤ t - sub.totalHoldTime := sub_nonneg.mpr ht.1
  have h2 : t - sub.totalHoldTime ≤ sub.totalAscentTime := by
    have := ht.2; rw [duration] at this; linarith
  simp [depth, consolidated, stagedAscentTime, max_eq_right h1, min_eq_right h2]
/-- Exact tissue trajectory coincidence between `sub.consolidated` and `sub`. -/
theorem consolidated_tissueState (t : ℝ) : sub.consolidated.tissueState t = sub.tissueState t := by
  ext i; rw [sub.consolidated.tissueState_apply, sub.tissueState_apply]; rfl
/-- Pointwise depth dominance `z_sub(t) ≤ z_cons(t)` on `[0, duration]`. -/
theorem depth_le_consolidated {t : ℝ} (ht : t ∈ Set.Icc 0 sub.duration) :
    sub.depth t ≤ sub.consolidated.depth t := by
  have hmax : max 0 (t - sub.totalHoldTime) ≤ stagedAscentTime sub.stages t :=
    max_le (stagedAscentTime_nonneg sub.stages sub.hstages_nonneg t)
      (stagedAscentTime_sub_hold_le sub.stages sub.hstages_nonneg ht.2)
  have hcons : stagedAscentTime sub.consolidated.stages t = max 0 (t - sub.totalHoldTime) := by
    have hle : max 0 (t - sub.totalHoldTime) ≤ sub.totalAscentTime := by
      have := ht.2; rw [duration] at this; exact max_le sub.totalAscentTime_nonneg (by linarith)
    simp [consolidated, stagedAscentTime, min_eq_right hle]
  rw [depth, depth, hcons]; exact sub_le_sub_left (mul_le_mul_of_nonneg_left hmax m.hzDotMax.le) _

private lemma runningPenalty_intervalIntegrable :
    IntervalIntegrable (fun t => m.runningPenalty (sub.depth t) (sub.tissueState t))
      volume 0 sub.duration := by
  have hq : (fun s => m.inspiredInert sub.g0 (sub.depth s)) = fun _ => 0 := by
    ext s; rw [m.inspiredInert_val, sub.hg0_inert, zero_mul]
  have hp : ContinuousOn (fun t => (sub.depth t, sub.tissueState t)) (Set.Icc 0 sub.duration) :=
    sub.depth_continuous.continuousOn.prodMk (Set.uIcc_of_le sub.duration_nonneg ▸
      tissueCoord_vec_continuousOn sub.pIn (hq ▸ intervalIntegrable_const))
  exact (Set.uIcc_of_le sub.duration_nonneg ▸ (m.runningPenalty_continuousOn.comp hp fun t _ =>
    ⟨sub.hzLow_nonneg.trans (sub.depth_mem_Icc t).1, Set.mem_univ _⟩)).intervalIntegrable

/-- Zero-inert hold consolidation (`thm:zero-inert`): replacing `sub` by a single hold of length `H`
at `zHigh` followed by one max-rate ascent to `zLow` preserves duration and exit tissue state,
maintains weakly greater depth at every elapsed time, and yields no greater accumulated risk. -/
theorem zeroInert_hold_consolidation :
    sub.consolidated.duration = sub.duration ∧
    sub.consolidated.depth 0 = sub.zHigh ∧
    sub.consolidated.depth sub.consolidated.duration = sub.zLow ∧
    (∀ t, sub.consolidated.tissueState t = sub.tissueState t) ∧
    sub.consolidated.tissueState sub.consolidated.duration = sub.tissueState sub.duration ∧
    (∀ t ∈ Set.Icc 0 sub.duration, sub.depth t ≤ sub.consolidated.depth t) ∧
    sub.consolidated.accumRisk ≤ sub.accumRisk := by
  refine ⟨sub.consolidated_duration, sub.consolidated.depth_zero, sub.consolidated.depth_end,
    sub.consolidated_tissueState, by rw [sub.consolidated_duration, sub.consolidated_tissueState],
    fun _ ht => sub.depth_le_consolidated ht, ?_⟩
  change (∫ t in (0 : ℝ)..sub.consolidated.duration,
      m.runningPenalty (sub.consolidated.depth t) (sub.consolidated.tissueState t)) ≤
    ∫ t in (0 : ℝ)..sub.duration, m.runningPenalty (sub.depth t) (sub.tissueState t)
  rw [sub.consolidated_duration]
  refine intervalIntegral.integral_mono_on sub.duration_nonneg
    (sub.consolidated_duration ▸ sub.consolidated.runningPenalty_intervalIntegrable)
    sub.runningPenalty_intervalIntegrable fun t ht => ?_
  rw [sub.consolidated_tissueState t]
  exact m.runningPenalty_antitone_depth (sub.hzLow_nonneg.trans (sub.depth_mem_Icc t).1)
    (sub.depth_le_consolidated ht) (sub.tissueState t)

/-- Suffix invariance and combined-risk dominance for `thm:zero-inert`: any shared suffix after
`(zLow, P_exit)` incurs identical suffix running and terminal risk under consolidation. -/
theorem zeroInert_hold_consolidation_with_suffix (T_suf : ℝ) (zSuf qSuf : ℝ → ℝ) :
    suffixRiskFrom m T_suf zSuf qSuf
        (sub.consolidated.tissueState sub.consolidated.duration) =
      suffixRiskFrom m T_suf zSuf qSuf (sub.tissueState sub.duration) ∧
    sub.consolidated.accumRisk +
        suffixRiskFrom m T_suf zSuf qSuf
          (sub.consolidated.tissueState sub.consolidated.duration) ≤
      sub.accumRisk + suffixRiskFrom m T_suf zSuf qSuf (sub.tissueState sub.duration) := by
  obtain ⟨_, _, _, _, hexit, _, hrisk⟩ := sub.zeroInert_hold_consolidation
  rw [hexit]; exact ⟨rfl, add_le_add hrisk le_rfl⟩

end StagedZeroInertSubprofile

/-- Under `F_I(g0) = 0`, single-compartment tissue evolution over a dwell of length `tau` is
independent of depth (`rem:oxygen-diagnostic`). -/
theorem oxygenDwellShift_tissue_indep {g0 : G} (hg0 : m.inertFrac g0 = 0)
    (i : Fin m.n) (p0 zLow zHigh tau : ℝ) :
    tissueCoord (m.rateConst i) p0 (fun _ => m.inspiredInert g0 zHigh) tau =
      tissueCoord (m.rateConst i) p0 (fun _ => m.inspiredInert g0 zLow) tau := by
  rw [m.inspiredInert_val, m.inspiredInert_val, hg0, zero_mul, zero_mul]

/-- Exact oxygen-dose change identity when shifting a pure dwell of duration `tau` with gas `g0`
from depth `zLow` to `zHigh` (`rem:oxygen-diagnostic`). -/
theorem oxygenDwellShift_dose_eq (ext : OxygenDoseExt G m) (g0 : G) (zLow zHigh tau : ℝ) :
    (∫ _ in (0 : ℝ)..tau, ext.doseRate g0 zHigh) - (∫ _ in (0 : ℝ)..tau, ext.doseRate g0 zLow) =
      tau * (ext.chi (m.ppO2 g0 zHigh) - ext.chi (m.ppO2 g0 zLow)) := by
  have h1 : ext.doseRate g0 zHigh = ext.chi (m.ppO2 g0 zHigh) := rfl
  have h2 : ext.doseRate g0 zLow = ext.chi (m.ppO2 g0 zLow) := rfl
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, h1, h2]; ring

/-- Strictly positive oxygen-dose increase when shifting a positive-`F_{O_2}` dwell of duration
`tau > 0` deeper from `zLow ≥ 0` to `zHigh > zLow` under strictly increasing `χ`
(`rem:oxygen-diagnostic`). -/
theorem oxygenDwellShift_dose_pos (ext : OxygenDoseExt G m) {g0 : G} (hfO2 : 0 < m.fO2 g0)
    {zLow zHigh : ℝ} (hzLow : 0 ≤ zLow) (hz_lt : zLow < zHigh) {tau : ℝ} (htau : 0 < tau)
    (hchi_strict : StrictMonoOn ext.chi (Set.Ici (0 : ℝ))) :
    0 < (∫ _ in (0 : ℝ)..tau, ext.doseRate g0 zHigh) -
      (∫ _ in (0 : ℝ)..tau, ext.doseRate g0 zLow) := by
  rw [oxygenDwellShift_dose_eq]
  have hpp_nn : 0 ≤ m.ppO2 g0 zLow := mul_nonneg hfO2.le (m.ambientPressure_sub_w_pos hzLow).le
  have hpp_lt : m.ppO2 g0 zLow < m.ppO2 g0 zHigh := by
    rw [m.ppO2_val, m.ppO2_val, m.ambientPressure_val, m.ambientPressure_val]
    exact mul_lt_mul_of_pos_left (by nlinarith [m.hgamma, hz_lt]) hfO2
  exact mul_pos htau (sub_pos.mpr (hchi_strict hpp_nn (hpp_nn.trans hpp_lt.le) hpp_lt))

/-- Split-dwell oxygen-dose diagnostic (`rem:oxygen-diagnostic`): consolidating two pure-gas dwells
`tauLow` at `zLow` and `tauHigh` at `zHigh` into a single dwell `tauLow + tauHigh` at `zHigh`
changes cumulative oxygen dose by `tauLow * (χ(ppO_2(g0, zHigh)) - χ(ppO_2(g0, zLow)))`. -/
theorem oxygenSplitDwell_dose_diff (ext : OxygenDoseExt G m) (g0 : G)
    (zLow zHigh tauLow tauHigh : ℝ) :
    (∫ _ in (0 : ℝ)..(tauLow + tauHigh), ext.doseRate g0 zHigh) -
        ((∫ _ in (0 : ℝ)..tauLow, ext.doseRate g0 zLow) +
          (∫ _ in (0 : ℝ)..tauHigh, ext.doseRate g0 zHigh)) =
      tauLow * (ext.chi (m.ppO2 g0 zHigh) - ext.chi (m.ppO2 g0 zLow)) := by
  have h1 : ext.doseRate g0 zHigh = ext.chi (m.ppO2 g0 zHigh) := rfl
  have h2 : ext.doseRate g0 zLow = ext.chi (m.ppO2 g0 zLow) := rfl
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, h1, h2]; ring

end
end Papers.arxiv_2510_17551
end
