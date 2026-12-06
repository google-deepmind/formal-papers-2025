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
public import Papers.arxiv_2510_17551.MonotoneAscent
public import Papers.arxiv_2510_17551.GasPruning
public import PaperLib.MeasureTheory.Function.PseudoRearrangement
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Endpoint Monotonicity via Decreasing Rearrangement

Section 4.1 (part 2) of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `rearrangeDepth`, `rearrangeDepth_antitoneOn`, `rearrangeDepth_equimeasurable`,
  `map_rearrangeDepth_eq`, `rearrangeDepth_lipschitzOnWith`, `rearrangeDepth_exit_affine`,
  `rearrangeDepth_first_hit`, `rearrangeTrajectory`: equimeasurable nonincreasing depth
  rearrangement of a depth-capped bidirectional profile (`thm:endpoint-monotone`).
* `hardyLittlewood_monotone_decreasingRearrangementReal`: layer-cake Hardy–Littlewood inequality
  pairing a monotone nonnegative weight with the decreasing rearrangement.
* `bidirWithSelector`, `rearrangePureProfile`, `endpoint_monotone`,
  `endpoint_monotone_of_ae_selector`, `endpoint_monotone_surfaceTail`: terminal compartment
  tension ordering, exact occupation-integral preservation, scalarized cost domination, and
  risk-cap preservation (`thm:endpoint-monotone`).
* `pureTerminalCost`, `bidirectionalTerminalCost`, `aggregate_endpoint_monotone_dom`,
  `aggregate_endpoint_monotone_inf_scalar`, `aggregate_endpoint_monotone_inf_capped`,
  `aggregate_endpoint_monotone_minimizer_scalar`, `aggregate_endpoint_monotone_minimizer_capped`,
  `aggregate_endpoint_monotone_envelope_dom`, `aggregate_endpoint_monotone_envelope_inf_scalar`,
  `aggregate_endpoint_monotone_envelope_minimizer_scalar`: derived monotonicity for the unbudgeted
  aggregate terminal model (`cor:aggregate-endpoint-monotone`).

## Source correspondence

* `main.tex`: Section 4.1, lines 693–739
  (`thm:endpoint-monotone`, `cor:aggregate-endpoint-monotone`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2510_17551

section UnfoldHelpers
variable {G : Type*} (m : DecompressionModel G)

private lemma tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) : tissueCoord k p0 q t =
    Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

private lemma inspiredInert_val (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl

private lemma bidirectionalProfileInput_val [MeasurableSpace G] (p : BidirectionalProfile m)
    (t : ℝ) : bidirectionalProfileInput p t = m.inspiredInert (p.g t) (p.z t) := rfl

private lemma bidirectionalProfileState_val [MeasurableSpace G] (p : BidirectionalProfile m)
    (t : ℝ) : bidirectionalProfileState p t = m.tissuePath (bidirectionalProfileInput p) t := rfl

end UnfoldHelpers

/-! ## Layer-Cake Hardy–Littlewood Rearrangement Inequality -/

section HardyLittlewood

private def clampMonotone (w : ℝ → ℝ) (T s : ℝ) : ℝ := w (max 0 (min s T))

private lemma clampMonotone_props {w : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw_mono : MonotoneOn w (Set.Icc 0 T)) (hw_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ w s) :
    Monotone (clampMonotone w T) ∧ (∀ s, 0 ≤ clampMonotone w T s) ∧
    (∀ s, clampMonotone w T s ≤ w T) ∧ (∀ s ∈ Set.Icc 0 T, clampMonotone w T s = w s) :=
  let hm : ∀ s : ℝ, max 0 (min s T) ∈ Set.Icc 0 T := fun _ =>
    ⟨le_max_left 0 _, max_le hT (min_le_right _ _)⟩
  ⟨fun s₁ s₂ h => hw_mono (hm s₁) (hm s₂) (max_le_max_left 0 (min_le_min_right T h)),
   fun s => hw_nn _ (hm s), fun s => hw_mono (hm s) ⟨hT, le_rfl⟩ (max_le hT (min_le_right _ _)),
   fun _ hs => by simp only [clampMonotone, min_eq_left hs.2, max_eq_right hs.1]⟩

private lemma lintegral_ofReal_mul_eq_layercake {μ₀ : Measure ℝ}
    {wC g : ℝ → ℝ} (hwC_mono : Monotone wC) (hwC_nn : ∀ s, 0 ≤ wC s)
    (hg_meas : Measurable g) (hg_nn : ∀ᵐ s ∂μ₀, 0 ≤ g s) :
    ∫⁻ s, ENNReal.ofReal (wC s * g s) ∂μ₀ =
      ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ c in Set.Ioi (0 : ℝ),
        μ₀ ({s | a < wC s} ∩ {s | c < g s}) := by
  have hrew : (fun s => ENNReal.ofReal (wC s * g s)) =ᵐ[μ₀]
      fun s => ENNReal.ofReal (g s) * ENNReal.ofReal (wC s) :=
    hg_nn.mono fun s hs => by dsimp only; rw [ENNReal.ofReal_mul' hs, mul_comm]
  have hwd : ∫⁻ s, ENNReal.ofReal (g s) * ENNReal.ofReal (wC s) ∂μ₀ =
      ∫⁻ s, ENNReal.ofReal (wC s) ∂(μ₀.withDensity fun s => ENNReal.ofReal (g s)) :=
    (lintegral_withDensity_eq_lintegral_mul μ₀ (ENNReal.measurable_ofReal.comp hg_meas)
      (ENNReal.measurable_ofReal.comp hwC_mono.measurable)).symm
  rw [lintegral_congr_ae hrew, hwd,
    lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hwC_nn)
      hwC_mono.measurable.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  have hwA : MeasurableSet {s | a < wC s} := measurableSet_lt measurable_const hwC_mono.measurable
  rw [withDensity_apply _ hwA,
    lintegral_eq_lintegral_meas_lt _ (ae_restrict_of_ae hg_nn) hg_meas.aemeasurable.restrict]
  exact setLIntegral_congr_fun measurableSet_Ioi fun c _ => by
    rw [Measure.restrict_apply' hwA, Set.inter_comm]

/-- **Hardy–Littlewood rearrangement inequality** for a nonnegative monotone weight `w` and
nonnegative bounded measurable `f` on `[0, T]`:
`∫ s in 0..T, w s * decreasingRearrangementReal (volume.restrict (Icc 0 T)) f s ≤`
`∫ s in 0..T, w s * f s`. -/
theorem hardyLittlewood_monotone_decreasingRearrangementReal {T C : ℝ} (hT : 0 ≤ T)
    {f w : ℝ → ℝ} (hf_meas : AEMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_nn : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), 0 ≤ f t)
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), f t ≤ C)
    (hw_mono : MonotoneOn w (Set.Icc 0 T)) (hw_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ w s) :
    ∫ s in (0 : ℝ)..T, w s * decreasingRearrangementReal (volume.restrict (Set.Icc 0 T)) f s ≤
      ∫ s in (0 : ℝ)..T, w s * f s := by
  rcases hT.eq_or_lt with rfl | _; · simp
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  set μ₀ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hμ₀_eq : μ₀ = μ := Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hμ₀_fin : IsFiniteMeasure μ₀ := hμ₀_eq ▸ hμ_fin
  set f' : ℝ → ℝ := hf_meas.mk f
  have hf'_meas : Measurable f' := hf_meas.measurable_mk
  have hf_ae : f =ᵐ[μ] f' := hf_meas.ae_eq_mk
  have hf'_nn : ∀ᵐ t ∂μ, 0 ≤ f' t := hf_nn.mp (hf_ae.mono fun _ he h0 => he ▸ h0)
  set C₀ : ℝ := max C 0
  have hf'_bdd : ∀ᵐ t ∂μ, f' t ≤ C₀ :=
    hf_bdd.mp (hf_ae.mono fun _ he hle => he ▸ hle.trans (le_max_left C 0))
  have hdist_C₀ : distributionFun μ f' C₀ = 0 := by
    have hnull : μ {t | C₀ < |f' t|} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hf'_nn, hf'_bdd] with t h0 hle
      simpa only [not_lt, abs_of_nonneg h0] using hle
    simp [distributionFun_def, Measure.real, hnull]
  set fStar : ℝ → ℝ := decreasingRearrangementReal μ f
  have hfStar_eq : fStar = decreasingRearrangementReal μ f' :=
    decreasingRearrangementReal_congr_ae μ hf_ae
  have hfStar_meas : Measurable fStar := measurable_decreasingRearrangementReal μ f
  have hfStar_nn : ∀ s, 0 ≤ fStar s := decreasingRearrangementReal_nonneg μ f
  have hfStar_le : ∀ s ∈ Set.Ioo 0 T, fStar s ≤ C₀ := fun s hs => by
    rw [hfStar_eq, decreasingRearrangementReal_le_iff μ hf'_meas.aemeasurable hs.1
      (le_max_right C 0), hdist_C₀]
    exact hs.1.le
  obtain ⟨hwC_mono, hwC_nn, hwC_le, hwC_eq⟩ := clampMonotone_props hT hw_mono hw_nn
  set wC : ℝ → ℝ := clampMonotone w T
  have hLHS_eq : (∫ s in (0 : ℝ)..T, w s * fStar s) = ∫ s, wC s * fStar s ∂μ₀ := by
    rw [intervalIntegral.integral_of_le hT, hμ₀_eq, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs => by rw [hwC_eq s hs]
  have hRHS_eq : (∫ s in (0 : ℝ)..T, w s * f s) = ∫ s, wC s * f' s ∂μ₀ := by
    rw [intervalIntegral.integral_of_le hT, hμ₀_eq, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae] with s hs hfe
    rw [hwC_eq s hs, hfe]
  have hfStar_int : Integrable (fun s => wC s * fStar s) μ₀ := by
    refine (integrable_const (w T * C₀)).mono'
      (hwC_mono.measurable.mul hfStar_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (hwC_nn s) (hfStar_nn s))]
    exact mul_le_mul (hwC_le s) (hfStar_le s hs) (hfStar_nn s) (hw_nn T ⟨hT, le_rfl⟩)
  have hf'_int : Integrable (fun s => wC s * f' s) μ₀ := by
    refine (integrable_const (w T * C₀)).mono'
      (hwC_mono.measurable.mul hf'_meas).aestronglyMeasurable ?_
    filter_upwards [hμ₀_eq ▸ hf'_nn, hμ₀_eq ▸ hf'_bdd] with s h0 hle
    rw [Real.norm_of_nonneg (mul_nonneg (hwC_nn s) h0)]
    exact mul_le_mul (hwC_le s) hle h0 (hw_nn T ⟨hT, le_rfl⟩)
  have hRHS_nn : 0 ≤ ∫ s, wC s * f' s ∂μ₀ :=
    integral_nonneg_of_ae ((hμ₀_eq ▸ hf'_nn).mono fun s h0 => mul_nonneg (hwC_nn s) h0)
  rw [hLHS_eq, hRHS_eq, ← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
    ofReal_integral_eq_lintegral_ofReal hfStar_int
      (Eventually.of_forall fun s => mul_nonneg (hwC_nn s) (hfStar_nn s)),
    ofReal_integral_eq_lintegral_ofReal hf'_int
      ((hμ₀_eq ▸ hf'_nn).mono fun s h0 => mul_nonneg (hwC_nn s) h0),
    lintegral_ofReal_mul_eq_layercake hwC_mono hwC_nn hfStar_meas
      (Eventually.of_forall hfStar_nn),
    lintegral_ofReal_mul_eq_layercake hwC_mono hwC_nn hf'_meas (hμ₀_eq ▸ hf'_nn)]
  refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun a _ =>
    setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun c hc => ?_))
  set A : Set ℝ := {s | a < wC s} ∩ Set.Ioo 0 T
  set BStar : Set ℝ := {s | c < fStar s} ∩ Set.Ioo 0 T
  set B : Set ℝ := {s | c < f' s} ∩ Set.Ioo 0 T
  have hμA : ∀ S : Set ℝ, μ₀ ({s | a < wC s} ∩ S) = volume (A ∩ (S ∩ Set.Ioo 0 T)) := fun S => by
    rw [Measure.restrict_apply' measurableSet_Ioo]
    congr 1; ext s; simp [A, and_assoc, and_left_comm, and_comm]
  rw [hμA {s | c < fStar s}, hμA {s | c < f' s}]
  change volume (A ∩ BStar) ≤ volume (A ∩ B)
  have hvol_eq : volume BStar = volume B := by
    have hBStar_Ioo : BStar = Set.Ioo 0 (distributionFun μ f' c) := by
      ext s; simp only [BStar, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
      refine ⟨fun ⟨hs1, hs0, _⟩ => ⟨hs0, (lt_decreasingRearrangementReal_iff μ
          hf'_meas.aemeasurable hs0 hc.le).1 (hfStar_eq ▸ hs1)⟩, fun ⟨hs0, hsdist⟩ => ?_⟩
      have hle_univ : distributionFun μ f' c ≤ T := by
        simpa [μ, Measure.real, Real.volume_Icc, hT] using
          distributionFun_le_measureReal_univ μ f' c
      exact ⟨hfStar_eq ▸ (lt_decreasingRearrangementReal_iff μ hf'_meas.aemeasurable hs0 hc.le).2
        hsdist, hs0, hsdist.trans_le hle_univ⟩
    have hB_eq_dist : volume B = ENNReal.ofReal (distributionFun μ f' c) := by
      have hset : ({t | c < |f' t|} : Set ℝ) =ᵐ[μ] {t | c < f' t} :=
        hf'_nn.mono fun t h0 => by simp [abs_of_nonneg h0]
      rw [distributionFun_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _),
        measure_congr hset, ← hμ₀_eq, Measure.restrict_apply' measurableSet_Ioo]
    rw [hBStar_Ioo, hB_eq_dist, Real.volume_Ioo, sub_zero]
  by_cases hne : (A ∩ BStar).Nonempty
  · obtain ⟨s₀, hs₀A, hs₀B⟩ := hne
    have hcov : A ∪ BStar = Set.Ioo 0 T :=
      Set.Subset.antisymm (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
        fun s hs => by
          rcases le_or_gt s s₀ with hle | hlt
          · refine Or.inr ⟨?_, hs⟩
            have hle' := antitoneOn_decreasingRearrangementReal μ hf'_meas.aemeasurable
              hs.1 hs₀B.2.1 hle
            have hs0_lt : c < fStar s₀ := hs₀B.1
            rw [hfStar_eq] at hs0_lt ⊢; exact hs0_lt.trans_le hle'
          · exact Or.inl ⟨hs₀A.1.trans_le (hwC_mono hlt.le), hs⟩
    have hfin : volume (A ∪ BStar) ≠ ∞ := by
      rw [hcov, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hsub_cov : A ∪ B ⊆ A ∪ BStar :=
      hcov.symm ▸ Set.union_subset Set.inter_subset_right Set.inter_subset_right
    refine (ENNReal.add_le_add_iff_left hfin).1 ?_
    calc volume (A ∪ BStar) + volume (A ∩ BStar)
        = volume A + volume BStar := measure_union_add_inter A
            ((measurableSet_lt measurable_const hfStar_meas).inter measurableSet_Ioo)
      _ = volume A + volume B := by rw [hvol_eq]
      _ = volume (A ∪ B) + volume (A ∩ B) := (measure_union_add_inter A
            ((measurableSet_lt measurable_const hf'_meas).inter measurableSet_Ioo)).symm
      _ ≤ volume (A ∪ BStar) + volume (A ∩ B) := add_le_add (measure_mono hsub_cov) le_rfl
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact bot_le

end HardyLittlewood

/-! ## Decreasing Rearrangement of Depth Trajectories -/

section RearrangementDepth
variable {G : Type*} [MeasurableSpace G] {m : DecompressionModel G}

/-- Nonincreasing rearrangement `z^↓(s)` of a bidirectional depth path `p.z` on `[0, p.horizon]`
(`thm:endpoint-monotone`), clamped to `m.zStart` for `s ≤ 0` and `0` for `s ≥ p.horizon`. -/
noncomputable def rearrangeDepth (p : BidirectionalProfile m) (s : ℝ) : ℝ :=
  if s ≤ 0 then m.zStart
  else if p.horizon ≤ s then 0
  else decreasingRearrangementReal (volume.restrict (Set.Icc 0 p.horizon)) p.z s

/-- Defining formula for `rearrangeDepth`. -/
theorem rearrangeDepth_def (p : BidirectionalProfile m) (s : ℝ) :
    rearrangeDepth p s =
      if s ≤ 0 then m.zStart
      else if p.horizon ≤ s then 0
      else decreasingRearrangementReal (volume.restrict (Set.Icc 0 p.horizon)) p.z s := by rfl

@[simp] theorem rearrangeDepth_zero (p : BidirectionalProfile m) :
    rearrangeDepth p 0 = m.zStart := by simp [rearrangeDepth_def]

@[simp] theorem rearrangeDepth_horizon (p : BidirectionalProfile m) :
    rearrangeDepth p p.horizon = 0 := by
  rcases p.hhorizon.eq_or_lt with h0 | hpos
  · have hz0 : m.zStart = 0 := p.toDepthTrajectory.horizon_eq_zero_iff.mp h0.symm
    simp [rearrangeDepth_def, ← h0, hz0]
  · simp [rearrangeDepth_def, hpos.not_ge]

theorem rearrangeDepth_of_nonpos (p : BidirectionalProfile m) {s : ℝ} (hs : s ≤ 0) :
    rearrangeDepth p s = m.zStart := by simp [rearrangeDepth_def, hs]

theorem rearrangeDepth_of_horizon_le (p : BidirectionalProfile m) {s : ℝ}
    (hs : p.horizon ≤ s) : rearrangeDepth p s = 0 := by
  rcases le_or_gt s 0 with hs0 | hs0
  · have hz0 : m.zStart = 0 :=
      p.toDepthTrajectory.horizon_eq_zero_iff.mp (le_antisymm (hs.trans hs0) p.hhorizon)
    simp [rearrangeDepth_def, hs0, hz0]
  · simp [rearrangeDepth_def, hs0.not_ge, hs]

theorem rearrangeDepth_nonneg (p : BidirectionalProfile m) (s : ℝ) : 0 ≤ rearrangeDepth p s := by
  rw [rearrangeDepth_def]
  split_ifs <;> [exact m.hzStart.1; exact le_rfl; exact decreasingRearrangementReal_nonneg _ _ _]

theorem rearrangeDepth_eq_decreasingRearrangementReal (p : BidirectionalProfile m) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 p.horizon) :
    rearrangeDepth p s =
      decreasingRearrangementReal (volume.restrict (Set.Icc 0 p.horizon)) p.z s := by
  simp [rearrangeDepth_def, hs.1.not_ge, hs.2.not_ge]

@[fun_prop] theorem rearrangeDepth_measurable (p : BidirectionalProfile m) :
    Measurable (rearrangeDepth p) := by
  rw [show rearrangeDepth p = fun s => if s ≤ 0 then m.zStart else if p.horizon ≤ s then 0
    else decreasingRearrangementReal (volume.restrict (Set.Icc 0 p.horizon)) p.z s from
      funext (rearrangeDepth_def p)]
  exact Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Ici
    measurable_const (measurable_decreasingRearrangementReal _ _))

private lemma distributionFun_profile_eq (p : BidirectionalProfile m) (a : ℝ) :
    distributionFun (volume.restrict (Set.Icc 0 p.horizon)) p.z a =
      volume.real {t ∈ Set.Icc 0 p.horizon | a < p.z t} := by
  rw [distributionFun_def, Measure.real, Measure.real, Measure.restrict_apply' measurableSet_Icc]
  congr 2; ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, by rwa [abs_of_nonneg (p.hz_range t h2).1] at h1⟩,
    fun ⟨h1, h2⟩ => ⟨by rwa [abs_of_nonneg (p.hz_range t h1).1], h1⟩⟩

private lemma distributionFun_profile_le_zStart (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) :
    distributionFun (volume.restrict (Set.Icc 0 p.horizon)) p.z m.zStart = 0 := by
  have hemp : {t ∈ Set.Icc 0 p.horizon | m.zStart < p.z t} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨ht, hlt⟩ => hlt.not_ge (hcap _ ht)
  rw [distributionFun_profile_eq, hemp, measureReal_empty]

private lemma profile_z_aemeasurable (p : BidirectionalProfile m) :
    AEMeasurable p.z (volume.restrict (Set.Icc 0 p.horizon)) :=
  (p.toDepthTrajectory.z_continuousOn.aestronglyMeasurable measurableSet_Icc).aemeasurable

private lemma profile_restrict_finite (p : BidirectionalProfile m) :
    IsFiniteMeasure (volume.restrict (Set.Icc 0 p.horizon)) := ⟨by simp [Real.volume_Icc]⟩

private lemma profile_level_measurableSet (p : BidirectionalProfile m) (a : ℝ) :
    MeasurableSet {t ∈ Set.Icc 0 p.horizon | a < p.z t} := by
  have hset : {t ∈ Set.Icc 0 p.horizon | a < p.z t} =
      Set.Icc 0 p.horizon ∩ {t | a < clampedPath p.toDepthTrajectory t} := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ht, h⟩ => ⟨ht, by rwa [clampedPath_eq_on _ ht]⟩,
      fun ⟨ht, h⟩ => ⟨ht, by rwa [clampedPath_eq_on _ ht] at h⟩⟩
  exact hset ▸ measurableSet_Icc.inter
    (measurableSet_lt measurable_const (clampedPath_measurable p.toDepthTrajectory))

private lemma volume_sep_Icc_ne_top (T : ℝ) (P : ℝ → Prop) :
    volume {t ∈ Set.Icc 0 T | P t} ≠ ∞ :=
  ((measure_mono (Set.sep_subset (Set.Icc 0 T) P)).trans_lt
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne

theorem rearrangeDepth_le_zStart (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (s : ℝ) :
    rearrangeDepth p s ≤ m.zStart := by
  have hfin := profile_restrict_finite p
  rw [rearrangeDepth_def]
  split_ifs with h1 _
  · exact le_rfl
  · exact m.hzStart.1
  · exact (decreasingRearrangementReal_le_iff _ (profile_z_aemeasurable p)
      (lt_of_not_ge h1) m.hzStart.1).mpr
      ((distributionFun_profile_le_zStart p hcap).symm ▸ (lt_of_not_ge h1).le)

theorem rearrangeDepth_antitone (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) : Antitone (rearrangeDepth p) := by
  have hfin := profile_restrict_finite p
  intro s₁ s₂ hs
  rcases le_or_gt s₁ 0 with h1 | h1
  · rw [rearrangeDepth_of_nonpos p h1]; exact rearrangeDepth_le_zStart p hcap s₂
  · rcases le_or_gt p.horizon s₂ with h2 | h2
    · rw [rearrangeDepth_of_horizon_le p h2]; exact rearrangeDepth_nonneg p s₁
    · have hs₁ : s₁ ∈ Set.Ioo 0 p.horizon := ⟨h1, hs.trans_lt h2⟩
      have hs₂ : s₂ ∈ Set.Ioo 0 p.horizon := ⟨h1.trans_le hs, h2⟩
      rw [rearrangeDepth_eq_decreasingRearrangementReal p hs₁,
        rearrangeDepth_eq_decreasingRearrangementReal p hs₂]
      exact antitoneOn_decreasingRearrangementReal _ (profile_z_aemeasurable p) hs₁.1 hs₂.1 hs

theorem rearrangeDepth_antitoneOn (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) :
    AntitoneOn (rearrangeDepth p) (Set.Icc 0 p.horizon) :=
  (rearrangeDepth_antitone p hcap).antitoneOn _

theorem rearrangeDepth_range (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (s : ℝ) :
    rearrangeDepth p s ∈ Set.Icc 0 m.zStart :=
  ⟨rearrangeDepth_nonneg p s, rearrangeDepth_le_zStart p hcap s⟩

theorem rearrangeDepth_eq_clamped (p : BidirectionalProfile m) (s : ℝ) :
    rearrangeDepth p s = rearrangeDepth p (max 0 (min s p.horizon)) := by
  rcases le_or_gt s 0 with h1 | h1
  · rw [min_eq_left (h1.trans p.hhorizon), max_eq_left h1, rearrangeDepth_of_nonpos p h1,
      rearrangeDepth_zero]
  · rcases le_or_gt p.horizon s with h2 | h2
    · rw [min_eq_right h2, max_eq_right p.hhorizon, rearrangeDepth_of_horizon_le p h2,
        rearrangeDepth_horizon]
    · rw [min_eq_left h2.le, max_eq_right h1.le]

/-- Superlevel equimeasurability of `rearrangeDepth p` and `p.z` on `[0, p.horizon]`
(`thm:endpoint-monotone`). -/
theorem rearrangeDepth_equimeasurable (p : BidirectionalProfile m) (a : ℝ) :
    volume.real {s ∈ Set.Icc 0 p.horizon | a < rearrangeDepth p s} =
      volume.real {t ∈ Set.Icc 0 p.horizon | a < p.z t} := by
  have hfin := profile_restrict_finite p
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 p.horizon)
  rcases lt_or_ge a 0 with ha | ha
  · have hL : {s ∈ Set.Icc 0 p.horizon | a < rearrangeDepth p s} = Set.Icc 0 p.horizon :=
      Set.ext fun s => ⟨fun h => h.1, fun hs => ⟨hs, ha.trans_le (rearrangeDepth_nonneg p s)⟩⟩
    have hR : {t ∈ Set.Icc 0 p.horizon | a < p.z t} = Set.Icc 0 p.horizon :=
      Set.ext fun t => ⟨fun h => h.1, fun ht => ⟨ht, ha.trans_le (p.hz_range t ht).1⟩⟩
    rw [hL, hR]
  · have hae : ({s ∈ Set.Icc 0 p.horizon | a < rearrangeDepth p s} : Set ℝ) =ᵐ[volume]
        {s ∈ Set.Ioo 0 p.horizon | a < decreasingRearrangementReal μ p.z s} := by
      refine ae_eq_set.2 ⟨measure_mono_null (t := ({0, p.horizon} : Set ℝ))
          (fun s ⟨⟨hsIcc, hlt⟩, hnot⟩ => by
            by_contra hne; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
            have hsIoo : s ∈ Set.Ioo 0 p.horizon :=
              ⟨lt_of_le_of_ne hsIcc.1 (Ne.symm hne.1), lt_of_le_of_ne hsIcc.2 hne.2⟩
            exact hnot ⟨hsIoo, by rwa [← rearrangeDepth_eq_decreasingRearrangementReal p hsIoo]⟩)
          (measure_union_null Real.volume_singleton Real.volume_singleton), ?_⟩
      have hsub1 : {s ∈ Set.Ioo 0 p.horizon | a < decreasingRearrangementReal μ p.z s} ⊆
          {s ∈ Set.Icc 0 p.horizon | a < rearrangeDepth p s} := fun s ⟨hs, h⟩ =>
        ⟨⟨hs.1.le, hs.2.le⟩, by rwa [rearrangeDepth_eq_decreasingRearrangementReal p hs]⟩
      rw [Set.sdiff_eq_empty.2 hsub1, measure_empty]
    have hIoo : {s ∈ Set.Ioo 0 p.horizon | a < decreasingRearrangementReal μ p.z s} =
        Set.Ioo 0 (distributionFun μ p.z a) := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      refine ⟨fun ⟨⟨hs0, _⟩, hlt⟩ => ⟨hs0, (lt_decreasingRearrangementReal_iff μ
          (profile_z_aemeasurable p) hs0 ha).1 hlt⟩, fun ⟨hs0, hlt⟩ => ?_⟩
      have hleT : distributionFun μ p.z a ≤ p.horizon := by
        simpa [μ, Measure.real, Real.volume_Icc, p.hhorizon] using
          distributionFun_le_measureReal_univ μ p.z a
      exact ⟨⟨hs0, hlt.trans_le hleT⟩,
        (lt_decreasingRearrangementReal_iff μ (profile_z_aemeasurable p) hs0 ha).2 hlt⟩
    rw [measureReal_congr hae, hIoo, Real.volume_real_Ioo, sub_zero,
      max_eq_left (distributionFun_nonneg μ p.z a), distributionFun_profile_eq]

/-- Exact equality of depth occupation measures between `rearrangeDepth p` and `p.z` on
`[0, p.horizon]` (`thm:endpoint-monotone`). -/
theorem map_rearrangeDepth_eq (p : BidirectionalProfile m) :
    Measure.map (rearrangeDepth p) (volume.restrict (Set.Icc 0 p.horizon)) =
      Measure.map p.z (volume.restrict (Set.Icc 0 p.horizon)) := by
  have hfin := profile_restrict_finite p
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 p.horizon)
  have hfin1 : IsFiniteMeasure (Measure.map (rearrangeDepth p) μ) :=
    Measure.isFiniteMeasure_map μ (rearrangeDepth p)
  have hfin2 : IsFiniteMeasure (Measure.map p.z μ) := Measure.isFiniteMeasure_map μ p.z
  have hIoi : ∀ a : ℝ, Measure.map (rearrangeDepth p) μ (Set.Ioi a) =
      Measure.map p.z μ (Set.Ioi a) := fun a => by
    have hmap : ∀ (f : ℝ → ℝ), AEMeasurable f μ → Measure.map f μ (Set.Ioi a) =
        ENNReal.ofReal (volume.real {t ∈ Set.Icc 0 p.horizon | a < f t}) := fun f hf => by
      have hset : f ⁻¹' Set.Ioi a ∩ Set.Icc 0 p.horizon =
          {t ∈ Set.Icc 0 p.horizon | a < f t} := by ext t; simp [and_comm]
      rw [Measure.map_apply_of_aemeasurable hf measurableSet_Ioi,
        Measure.restrict_apply' measurableSet_Icc, hset, Measure.real,
        ENNReal.ofReal_toReal (volume_sep_Icc_ne_top _ _)]
    rw [hmap _ (rearrangeDepth_measurable p).aemeasurable, hmap _ (profile_z_aemeasurable p),
      rearrangeDepth_equimeasurable]
  refine Measure.ext_of_Iic _ _ fun a => ?_
  have hcompl : ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν (Set.Iic a) = ν Set.univ - ν (Set.Ioi a) :=
    fun ν _ => by rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top ν _)]
  rw [hcompl _ hfin1, hcompl _ hfin2, hIoi a,
    Measure.map_apply (rearrangeDepth_measurable p) MeasurableSet.univ,
    Measure.map_apply_of_aemeasurable (profile_z_aemeasurable p) MeasurableSet.univ]; rfl

/-- `rearrangeDepth p` is `m.zDotMax`-Lipschitz on `[0, p.horizon]` (`thm:endpoint-monotone`). -/
theorem rearrangeDepth_lipschitzOnWith (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) :
    LipschitzOnWith m.zDotMax.toNNReal (rearrangeDepth p) (Set.Icc 0 p.horizon) := by
  have hfin := profile_restrict_finite p
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 p.horizon)
  rw [lipschitzOnWith_iff_dist_le_mul]; intro s₁ hs₁ s₂ hs₂
  wlog hs : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [dist_comm, dist_comm s₁ s₂]; exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hs)
  have hanti := rearrangeDepth_antitoneOn p hcap hs₁ hs₂ hs
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hanti), Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hs), Real.coe_toNNReal _ m.hzDotMax.le]
  set b := rearrangeDepth p s₁; set a := rearrangeDepth p s₂
  by_contra hlt; push Not at hlt
  have hnn : 0 ≤ m.zDotMax * (s₂ - s₁) := mul_nonneg m.hzDotMax.le (sub_nonneg.mpr hs)
  have hba : a < b := by linarith
  have hs_lt : s₁ < s₂ := lt_of_le_of_ne hs fun h => by subst h; exact hba.ne rfl
  have ha_nn : 0 ≤ a := rearrangeDepth_nonneg p s₂
  set u := b - (b - a - m.zDotMax * (s₂ - s₁)) / 2
  have hua : a < u := by dsimp only [u]; linarith
  have hub : u < b := by dsimp only [u]; linarith
  have hcont := p.toDepthTrajectory.z_continuousOn
  set Sa : Set ℝ := {t ∈ Set.Icc 0 p.horizon | p.z t ≤ a}
  set tHi := sInf Sa
  have htHi_mem : tHi ∈ Sa :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
      ⟨p.horizon, Set.right_mem_Icc.mpr p.hhorizon, by simp [p.hz_end, ha_nn]⟩
      ⟨0, fun _ ht => ht.1.1⟩
  have ha_lt_before : ∀ t ∈ Set.Ico 0 tHi, a < p.z t := fun t ht => by
    by_contra hle; push Not at hle
    exact ht.2.not_ge (csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨⟨ht.1, ht.2.le.trans htHi_mem.1.2⟩, hle⟩)
  set Su : Set ℝ := {t ∈ Set.Icc 0 tHi | u ≤ p.z t}
  set tLo := sSup Su
  have htLo_mem : tLo ∈ Su :=
    ((hcont.mono (Set.Icc_subset_Icc_right htHi_mem.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csSup_mem
      ⟨0, ⟨le_rfl, htHi_mem.1.1⟩, by
        have hb_le : b ≤ m.zStart := rearrangeDepth_le_zStart p hcap s₁
        change u ≤ p.z 0; rw [p.hz_start]; linarith⟩ ⟨tHi, fun _ ht => ht.1.2⟩
  have ht_lt : tLo < tHi := lt_of_le_of_ne htLo_mem.1.2 fun h => by
    have h1 := htLo_mem.2; have h2 := htHi_mem.2; rw [h] at h1; linarith
  have hpz_lt_after : ∀ t ∈ Set.Ioc tLo tHi, p.z t < u := fun t ht => by
    by_contra hle; push Not at hle
    exact ht.1.not_ge (le_csSup ⟨tHi, fun _ h => h.1.2⟩
      ⟨⟨htLo_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩)
  have hIoo_sub : Set.Ioo tLo tHi ⊆
      {t ∈ Set.Icc 0 p.horizon | a < p.z t} \ {t ∈ Set.Icc 0 p.horizon | u < p.z t} :=
    fun t ht => ⟨⟨⟨htLo_mem.1.1.trans ht.1.le, ht.2.le.trans htHi_mem.1.2⟩,
      ha_lt_before t ⟨htLo_mem.1.1.trans ht.1.le, ht.2⟩⟩,
      fun h => (hpz_lt_after t ⟨ht.1, ht.2.le⟩).not_gt h.2⟩
  have hsub_meas : {t ∈ Set.Icc 0 p.horizon | u < p.z t} ⊆
      {t ∈ Set.Icc 0 p.horizon | a < p.z t} := fun _ ht => ⟨ht.1, hua.trans ht.2⟩
  have hvol_Ioo : tHi - tLo ≤
      volume.real {t ∈ Set.Icc 0 p.horizon | a < p.z t} -
      volume.real {t ∈ Set.Icc 0 p.horizon | u < p.z t} := by
    rw [← measureReal_sdiff hsub_meas (profile_level_measurableSet p u)
      (volume_sep_Icc_ne_top _ _)]
    simpa only [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr ht_lt.le)] using
      measureReal_mono hIoo_sub (ne_top_of_le_ne_top (volume_sep_Icc_ne_top _ _)
        (measure_mono Set.sdiff_subset))
  have hLip : u - a ≤ m.zDotMax * (tHi - tLo) := by
    have hdl := (p.toDepthTrajectory.z_lipschitzOnWith le_rfl).dist_le_mul tLo
      ⟨htLo_mem.1.1, htLo_mem.1.2.trans htHi_mem.1.2⟩ tHi htHi_mem.1
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le,
      abs_sub_comm tLo tHi, abs_of_nonneg (sub_nonneg.mpr ht_lt.le)] at hdl
    exact ((sub_le_sub htLo_mem.2 htHi_mem.2).trans (le_abs_self _)).trans hdl
  have hs₂_ub : volume.real {t ∈ Set.Icc 0 p.horizon | a < p.z t} ≤ s₂ := by
    rw [← distributionFun_profile_eq]
    rcases eq_or_lt_of_le hs₂.2 with rfl | hs₂T
    · simpa [μ, Measure.real, Real.volume_Icc, p.hhorizon] using
        distributionFun_le_measureReal_univ μ p.z a
    · have hs₂_pos : 0 < s₂ := hs₁.1.trans_lt hs_lt
      dsimp only [a]; rw [rearrangeDepth_eq_decreasingRearrangementReal p ⟨hs₂_pos, hs₂T⟩]
      exact distributionFun_decreasingRearrangementReal_le μ (profile_z_aemeasurable p) hs₂_pos
  have hs₁_lb : s₁ ≤ volume.real {t ∈ Set.Icc 0 p.horizon | u < p.z t} := by
    rw [← distributionFun_profile_eq]
    rcases eq_or_lt_of_le hs₁.1 with hs₁0 | hs₁_pos
    · rw [← hs₁0]; exact distributionFun_nonneg μ p.z u
    · have hub' : u < decreasingRearrangementReal μ p.z s₁ := by
        rw [← rearrangeDepth_eq_decreasingRearrangementReal p ⟨hs₁_pos, hs_lt.trans_le hs₂.2⟩]
        exact hub
      exact ((lt_decreasingRearrangementReal_iff μ (profile_z_aemeasurable p) hs₁_pos
        (ha_nn.trans hua.le)).1 hub').le
  have h3 : u - a ≤ m.zDotMax * (s₂ - s₁) := (div_le_iff₀' m.hzDotMax).mp
    (((div_le_iff₀' m.hzDotMax).mpr hLip).trans (hvol_Ioo.trans (sub_le_sub hs₂_ub hs₁_lb)))
  dsimp only [u] at h3; linarith

/-- `rearrangeDepth p` is globally `m.zDotMax`-Lipschitz on `ℝ` (`thm:endpoint-monotone`). -/
theorem rearrangeDepth_lipschitzWith (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) :
    LipschitzWith m.zDotMax.toNNReal (rearrangeDepth p) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro s₁ s₂
  rw [rearrangeDepth_eq_clamped p s₁, rearrangeDepth_eq_clamped p s₂]
  have hmem : ∀ s : ℝ, max 0 (min s p.horizon) ∈ Set.Icc 0 p.horizon := fun _ =>
    ⟨le_max_left 0 _, max_le p.hhorizon (min_le_right _ _)⟩
  refine ((rearrangeDepth_lipschitzOnWith p hcap).dist_le_mul _ (hmem s₁) _ (hmem s₂)).trans
    (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
  simpa using ((LipschitzWith.const 0).max
    (LipschitzWith.id.min (LipschitzWith.const p.horizon))).dist_le_mul s₁ s₂

/-- `rearrangeDepth p` stays strictly positive before `p.horizon` (`thm:endpoint-monotone`). -/
theorem rearrangeDepth_first_hit (p : BidirectionalProfile m) :
    ∀ s ∈ Set.Ico 0 p.horizon, 0 < rearrangeDepth p s := by
  have hfin := profile_restrict_finite p
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 p.horizon)
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [rearrangeDepth_zero]
    refine lt_of_le_of_ne m.hzStart.1 fun h => ?_
    linarith [p.toDepthTrajectory.horizon_eq_zero_iff.mpr h.symm, hs.2]
  · rw [rearrangeDepth_eq_decreasingRearrangementReal p ⟨hs0, hs.2⟩,
      lt_decreasingRearrangementReal_iff μ (profile_z_aemeasurable p) hs0 le_rfl,
      distributionFun_profile_eq]
    have hsub : Set.Ico 0 p.horizon ⊆ {t ∈ Set.Icc 0 p.horizon | 0 < p.z t} :=
      fun t ht => ⟨⟨ht.1, ht.2.le⟩, p.hz_first_hit t ht⟩
    have hge : p.horizon ≤ volume.real {t ∈ Set.Icc 0 p.horizon | 0 < p.z t} := by
      simpa [Real.volume_real_Ico, p.hhorizon] using
        measureReal_mono hsub (volume_sep_Icc_ne_top _ _)
    exact hs.2.trans_le hge

private lemma bidirectional_sub_eq_neg_zDotMax_of_ae_deriv (p : BidirectionalProfile m)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 p.horizon) (ht₁ : t₁ ∈ Set.Icc 0 p.horizon) (ht : t₀ ≤ t₁)
    (hdrv : ∀ᵐ u ∂volume.restrict (Set.Icc t₀ t₁), deriv p.z u = -m.zDotMax) :
    p.z t₁ - p.z t₀ = -m.zDotMax * (t₁ - t₀) := by
  have hint : ∫ u in t₀..t₁, deriv p.z u = p.z t₁ - p.z t₀ :=
    (p.hz_ac.mono (by rw [Set.uIcc_of_le ht, Set.uIcc_of_le p.hhorizon]
                      exact Set.Icc_subset_Icc ht₀.1 ht₁.2)).integral_eq_sub_of_ae_hasDerivAt
      (by filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.hz_rate] with u hu hm
          exact (hu (Set.Icc_subset_Icc ht₀.1 ht₁.2
            (Set.uIcc_of_le ht ▸ Set.uIoc_subset_uIcc hm))).1)
  have hcon : ∫ u in t₀..t₁, deriv p.z u = ∫ _ in t₀..t₁, (-m.zDotMax) :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdrv] with u hu hm
      exact hu (Set.Ioc_subset_Icc_self (Set.uIoc_of_le ht ▸ hm)))
  rw [hcon, intervalIntegral.integral_const, smul_eq_mul] at hint; linarith

private lemma bidirectional_exit_stays_below (p : BidirectionalProfile m) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ico 0 p.horizon) (hlt : p.z t₀ < m.zExit) :
    ∀ t ∈ Set.Icc t₀ p.horizon, p.z t < m.zExit := by
  intro t ht
  by_contra hge; push Not at hge
  set S : Set ℝ := {u ∈ Set.Icc t₀ p.horizon | m.zExit ≤ p.z u}
  set t₁ := sInf S
  have ht₁_mem : t₁ ∈ S :=
    ((p.toDepthTrajectory.z_continuousOn.mono
      (Set.Icc_subset_Icc_left ht₀.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csInf_mem ⟨t, ht, hge⟩ ⟨t₀, fun _ hu => hu.1.1⟩
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h => by
    have := ht₁_mem.2; rw [← h] at this; linarith
  have hdrv : ∀ᵐ u ∂volume.restrict (Set.Icc t₀ t₁), deriv p.z u = -m.zDotMax := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ u : ℝ, u ≠ t₁ := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.hz_exit, hne] with u hu hneu hum
    have hu_full : u ∈ Set.Icc 0 p.horizon := ⟨ht₀.1.trans hum.1, hum.2.trans ht₁_mem.1.2⟩
    have hu_lt_t₁ : u < t₁ := lt_of_le_of_ne hum.2 hneu
    have hlt_exit : p.z u < m.zExit := by
      by_contra hge'; push Not at hge'
      exact hu_lt_t₁.not_ge (csInf_le ⟨t₀, fun _ hv => hv.1.1⟩
        ⟨⟨hum.1, hum.2.trans ht₁_mem.1.2⟩, hge'⟩)
    exact hu hu_full (p.hz_first_hit u ⟨hu_full.1, hu_lt_t₁.trans_le ht₁_mem.1.2⟩) hlt_exit
  nlinarith [m.hzDotMax, ht₁_mem.2, bidirectional_sub_eq_neg_zDotMax_of_ae_deriv p
    ⟨ht₀.1, ht₀.2.le⟩ ⟨ht₀.1.trans ht₁_mem.1.1, ht₁_mem.1.2⟩ ht₀_lt.le hdrv]

private lemma bidirectional_exit_structure (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (hT : 0 < p.horizon) :
    ∃ t_c ∈ Set.Icc 0 p.horizon,
      (∀ t ∈ Set.Icc 0 t_c, min m.zStart m.zExit ≤ p.z t) ∧
      (∀ t ∈ Set.Icc t_c p.horizon, p.z t = m.zDotMax * (p.horizon - t)) ∧
      t_c = max 0 (p.horizon - m.zExit / m.zDotMax) ∧
      (m.zStart < m.zExit → p.horizon = m.zStart / m.zDotMax) := by
  by_cases hse : m.zExit ≤ m.zStart
  · set S : Set ℝ := {t ∈ Set.Icc 0 p.horizon | m.zExit ≤ p.z t}
    set t_c := sSup S
    have htc_mem : t_c ∈ S :=
      (p.toDepthTrajectory.z_continuousOn.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici).csSup_mem
        ⟨0, Set.left_mem_Icc.mpr hT.le, by simp [p.hz_start, hse]⟩ ⟨p.horizon, fun _ ht => ht.1.2⟩
    have htc_lt : t_c < p.horizon := lt_of_le_of_ne htc_mem.1.2 fun h => by
      have := htc_mem.2; rw [h, p.hz_end] at this; linarith [m.hzExit_pos]
    have hbelow_after : ∀ t ∈ Set.Ioc t_c p.horizon, p.z t < m.zExit := fun t ht => by
      by_contra hge; push Not at hge
      exact ht.1.not_ge (le_csSup ⟨p.horizon, fun _ h => h.1.2⟩
        ⟨⟨htc_mem.1.1.trans ht.1.le, ht.2⟩, hge⟩)
    have hdrv : ∀ᵐ u ∂volume.restrict (Set.Icc t_c p.horizon), deriv p.z u = -m.zDotMax := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne0 : ∀ᵐ u : ℝ, u ≠ t_c := by simp [ae_iff, measure_singleton]
      have hne1 : ∀ᵐ u : ℝ, u ≠ p.horizon := by simp [ae_iff, measure_singleton]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.hz_exit, hne0, hne1]
        with u hu h0 h1 hum
      exact hu ⟨htc_mem.1.1.trans hum.1, hum.2⟩
        (p.hz_first_hit u ⟨htc_mem.1.1.trans hum.1, lt_of_le_of_ne hum.2 h1⟩)
        (hbelow_after u ⟨lt_of_le_of_ne hum.1 h0.symm, hum.2⟩)
    have haff : ∀ t ∈ Set.Icc t_c p.horizon, p.z t = m.zDotMax * (p.horizon - t) := fun t ht => by
      have hsub := bidirectional_sub_eq_neg_zDotMax_of_ae_deriv p ⟨htc_mem.1.1.trans ht.1, ht.2⟩
        (Set.right_mem_Icc.mpr hT.le) ht.2
        (hdrv.filter_mono (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_left ht.1) le_rfl)))
      rw [p.hz_end] at hsub; linarith
    have htc_val : p.z t_c = m.zExit := by
      refine le_antisymm ?_ htc_mem.2
      have hcont_tc : Tendsto p.z (𝓝[>] t_c) (𝓝 (p.z t_c)) :=
        ((p.toDepthTrajectory.z_continuousOn t_c htc_mem.1).mono_left
          (nhdsWithin_mono t_c fun u (hu : u ∈ Set.Ioo t_c p.horizon) =>
            ⟨htc_mem.1.1.trans hu.1.le, hu.2.le⟩)).mono_left
          (nhdsWithin_Ioo_eq_nhdsGT htc_lt).ge
      exact le_of_tendsto hcont_tc (Filter.Eventually.mono (Ioo_mem_nhdsGT htc_lt)
        fun u hu => (hbelow_after u ⟨hu.1, hu.2.le⟩).le)
    have htc_eq_sub : t_c = p.horizon - m.zExit / m.zDotMax := by
      have htc_aff := haff t_c ⟨le_rfl, htc_lt.le⟩
      rw [htc_val] at htc_aff; field_simp [m.hzDotMax.ne'] at htc_aff ⊢; linarith
    have hge_before : ∀ t ∈ Set.Icc 0 t_c, min m.zStart m.zExit ≤ p.z t := fun t ht => by
      refine (min_le_right _ _).trans ?_
      by_contra hlt; push Not at hlt
      linarith [htc_val, bidirectional_exit_stays_below p ⟨ht.1, ht.2.trans_lt htc_lt⟩ hlt t_c
        ⟨ht.2, htc_lt.le⟩]
    exact ⟨t_c, htc_mem.1, hge_before, haff,
      htc_eq_sub.trans (max_eq_right (htc_eq_sub ▸ htc_mem.1.1)).symm,
      fun hlt => absurd hse hlt.not_ge⟩
  · push Not at hse
    have hdrv : ∀ᵐ u ∂volume.restrict (Set.Icc 0 p.horizon), deriv p.z u = -m.zDotMax := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne1 : ∀ᵐ u : ℝ, u ≠ p.horizon := by simp [ae_iff, measure_singleton]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.hz_exit, hne1] with u hu h1 hum
      exact hu hum (p.hz_first_hit u ⟨hum.1, lt_of_le_of_ne hum.2 h1⟩) ((hcap u hum).trans_lt hse)
    have haff : ∀ t ∈ Set.Icc 0 p.horizon, p.z t = m.zDotMax * (p.horizon - t) := fun t ht => by
      have hsub := bidirectional_sub_eq_neg_zDotMax_of_ae_deriv p ht (Set.right_mem_Icc.mpr hT.le)
        ht.2 (hdrv.filter_mono (ae_mono
          (Measure.restrict_mono (Set.Icc_subset_Icc_left ht.1) le_rfl)))
      rw [p.hz_end] at hsub; linarith
    have hT_eq : p.horizon = m.zStart / m.zDotMax := by
      have h0 := haff 0 ⟨le_rfl, hT.le⟩
      rw [p.hz_start] at h0; field_simp [m.hzDotMax.ne'] at h0 ⊢; linarith
    have hmax0 : (0 : ℝ) = max 0 (p.horizon - m.zExit / m.zDotMax) := (max_eq_left <| by
      rw [hT_eq, sub_nonpos]; exact div_le_div_of_nonneg_right hse.le m.hzDotMax.le).symm
    exact ⟨0, Set.left_mem_Icc.mpr hT.le, fun t ht => by
      rw [le_antisymm ht.2 ht.1, p.hz_start]; exact min_le_left _ _, haff, hmax0, fun _ => hT_eq⟩

private lemma distributionFun_exit_eq (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (hT : 0 < p.horizon)
    {a : ℝ} (ha0 : 0 ≤ a) (ha_min : a < min m.zStart m.zExit) :
    distributionFun (volume.restrict (Set.Icc 0 p.horizon)) p.z a =
      p.horizon - a / m.zDotMax := by
  obtain ⟨t_c, htc_mem, hge_before, haff, htc_max, _⟩ :=
    bidirectional_exit_structure p hcap hT
  set t_a := p.horizon - a / m.zDotMax
  have htc_lt_ta : t_c < t_a := by
    rw [htc_max]
    refine max_lt ?_ (sub_lt_sub_left (div_lt_div_of_pos_right
      (ha_min.trans_le (min_le_right _ _)) m.hzDotMax) _)
    have htrans := p.toDepthTrajectory.horizon_ge_transit le_rfl
    have hdiv : a / m.zDotMax < m.zStart / m.zDotMax :=
      div_lt_div_of_pos_right (ha_min.trans_le (min_le_left _ _)) m.hzDotMax
    linarith
  have hta_le_T : t_a ≤ p.horizon := sub_le_self _ (div_nonneg ha0 m.hzDotMax.le)
  have hset : {t ∈ Set.Icc 0 p.horizon | a < p.z t} = Set.Ico 0 t_a := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    refine ⟨fun ⟨⟨ht0, htT⟩, hlt⟩ => ⟨ht0, ?_⟩,
      fun ⟨ht0, htta⟩ => ⟨⟨ht0, htta.le.trans hta_le_T⟩, ?_⟩⟩
    · rcases le_or_gt t t_c with hle | hgt
      · exact hle.trans_lt htc_lt_ta
      · rw [haff t ⟨hgt.le, htT⟩] at hlt; linarith [(div_lt_iff₀' m.hzDotMax).mpr hlt]
    · rcases le_or_gt t t_c with hle | hgt
      · exact ha_min.trans_le (hge_before t ⟨ht0, hle⟩)
      · rw [haff t ⟨hgt.le, htta.le.trans hta_le_T⟩]
        exact (div_lt_iff₀' m.hzDotMax).mp (by dsimp only [t_a] at htta; linarith)
  rw [distributionFun_profile_eq, hset, Real.volume_real_Ico, sub_zero,
    max_eq_left (htc_mem.1.trans htc_lt_ta.le)]

/-- On the terminal exit interval `(max 0 (T - z_exit / ż_max), T)`, `rearrangeDepth p` equals
the exact max-rate descent `ż_max * (T - s)` (`thm:endpoint-monotone`). -/
theorem rearrangeDepth_exit_affine (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) {s : ℝ}
    (hs : s ∈ Set.Ioo (max 0 (p.horizon - m.zExit / m.zDotMax)) p.horizon) :
    rearrangeDepth p s = m.zDotMax * (p.horizon - s) := by
  have hfin := profile_restrict_finite p
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 p.horizon)
  have hs0 : 0 < s := (le_max_left _ _).trans_lt hs.1
  have hT : 0 < p.horizon := hs0.trans hs.2
  have hs_sub : p.horizon - m.zExit / m.zDotMax < s := (le_max_right _ _).trans_lt hs.1
  obtain ⟨_, _, _, _, _, hT_lt⟩ := bidirectional_exit_structure p hcap hT
  set v := m.zDotMax * (p.horizon - s)
  have hv_pos : 0 < v := mul_pos m.hzDotMax (sub_pos.mpr hs.2)
  have hv_exit : v < m.zExit := (lt_div_iff₀' m.hzDotMax).mp (by linarith)
  have hv_start : v < m.zStart := by
    by_cases hse : m.zExit ≤ m.zStart
    · exact hv_exit.trans_le hse
    · push Not at hse; dsimp only [v]
      rw [hT_lt hse, mul_sub, mul_div_cancel₀ _ m.hzDotMax.ne']; linarith [mul_pos m.hzDotMax hs0]
  have hv_min : v < min m.zStart m.zExit := lt_min hv_start hv_exit
  have hdist_v : distributionFun μ p.z v = s := by
    rw [distributionFun_exit_eq p hcap hT hv_pos.le hv_min]; dsimp only [v]
    field_simp [m.hzDotMax.ne']; ring
  rw [rearrangeDepth_eq_decreasingRearrangementReal p ⟨hs0, hs.2⟩]
  refine le_antisymm ((decreasingRearrangementReal_le_iff μ (profile_z_aemeasurable p)
    hs0 hv_pos.le).mpr hdist_v.le) ?_
  by_contra hlt; push Not at hlt
  set a := max 0 ((decreasingRearrangementReal μ p.z s + v) / 2)
  have ha0 : 0 ≤ a := le_max_left 0 _
  have ha_lt_v : a < v := max_lt hv_pos (by linarith)
  have hdist_a : s < distributionFun μ p.z a := by
    rw [distributionFun_exit_eq p hcap hT ha0 (ha_lt_v.trans hv_min)]
    have h1 : a / m.zDotMax < v / m.zDotMax := div_lt_div_of_pos_right ha_lt_v m.hzDotMax
    have h2 : v / m.zDotMax = p.horizon - s := by dsimp only [v]; field_simp [m.hzDotMax.ne']
    linarith
  have ha_lt_dr :=
    (lt_decreasingRearrangementReal_iff μ (profile_z_aemeasurable p) hs0 ha0).2 hdist_a
  linarith [le_max_right 0 ((decreasingRearrangementReal μ p.z s + v) / 2)]

/-- Whenever `s ∈ (0, p.horizon)` and `rearrangeDepth p s < m.zExit`, `rearrangeDepth p` is
differentiable at `s` with derivative `-m.zDotMax` (`thm:endpoint-monotone`). -/
theorem rearrangeDepth_exit_deriv (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 p.horizon) (hz_lt : rearrangeDepth p s < m.zExit) :
    HasDerivAt (rearrangeDepth p) (-m.zDotMax) s ∧ deriv (rearrangeDepth p) s = -m.zDotMax := by
  have hfin := profile_restrict_finite p
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 p.horizon)
  have hT : 0 < p.horizon := hs.1.trans hs.2
  obtain ⟨_, _, _, _, _, hT_lt⟩ := bidirectional_exit_structure p hcap hT
  have hs_exit : max 0 (p.horizon - m.zExit / m.zDotMax) < s := by
    refine max_lt hs.1 ?_
    by_cases hse : m.zExit ≤ m.zStart
    · have hdist := distributionFun_exit_eq p hcap hT (rearrangeDepth_nonneg p s)
        (lt_min (hz_lt.trans_le hse) hz_lt)
      have hle := distributionFun_decreasingRearrangementReal_le μ (profile_z_aemeasurable p) hs.1
      rw [← rearrangeDepth_eq_decreasingRearrangementReal p hs, hdist] at hle
      linarith [div_lt_div_of_pos_right hz_lt m.hzDotMax]
    · push Not at hse
      have hsub : p.horizon - m.zExit / m.zDotMax < 0 := by
        rw [hT_lt hse, sub_lt_zero]; exact div_lt_div_of_pos_right hse m.hzDotMax
      exact hsub.trans hs.1
  have hd_lin : HasDerivAt (fun u : ℝ => m.zDotMax * (p.horizon - u)) (-m.zDotMax) s := by
    convert ((hasDerivAt_const s p.horizon).sub (hasDerivAt_id' s)).const_mul m.zDotMax using 1
    ring
  have hd : HasDerivAt (rearrangeDepth p) (-m.zDotMax) s := hd_lin.congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨hs_exit, hs.2⟩)
      fun u hu => rearrangeDepth_exit_affine p hcap hu)
  exact ⟨hd, hd.deriv⟩

/-- Admissible monotone `DepthTrajectory m 0` obtained from a depth-capped bidirectional profile
`p` via `rearrangeDepth p`, preserving `p.horizon` (`thm:endpoint-monotone`). -/
noncomputable def rearrangeTrajectory (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) : DepthTrajectory m 0 where
  horizon := p.horizon
  hhorizon := p.hhorizon
  z := rearrangeDepth p
  hz_ac := (rearrangeDepth_lipschitzWith p hcap).lipschitzOnWith.absolutelyContinuousOnInterval
  hz_range := fun s _ =>
    ⟨rearrangeDepth_nonneg p s, (rearrangeDepth_le_zStart p hcap s).trans m.hzStart.2⟩
  hz_start := rearrangeDepth_zero p
  hz_end := rearrangeDepth_horizon p
  hz_first_hit := rearrangeDepth_first_hit p
  hz_rate := by
    have hanti := rearrangeDepth_antitone p hcap
    have hdiff_ae : ∀ᵐ s : ℝ, DifferentiableAt ℝ (rearrangeDepth p) s :=
      hanti.neg.ae_differentiableAt.mono fun s hs => by simpa using hs.neg
    refine ae_restrict_of_ae (hdiff_ae.mono fun s hs => ⟨hs.hasDerivAt, ?_, hanti.deriv_nonpos⟩)
    refine ge_of_tendsto hs.hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hdl := (rearrangeDepth_lipschitzWith p hcap).dist_le_mul (s + h) s
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le, add_sub_cancel_left,
      abs_of_pos hh] at hdl
    rw [smul_eq_mul]
    calc -m.zDotMax = -(m.zDotMax * h) * h⁻¹ := by field_simp [hh.ne']
      _ ≤ h⁻¹ * (rearrangeDepth p (s + h) - rearrangeDepth p s) := by
          rw [mul_comm h⁻¹]
          exact mul_le_mul_of_nonneg_right (neg_le_of_abs_le hdl) (inv_nonneg.mpr hh.le)
  hz_exit := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs _ hlt =>
      (rearrangeDepth_exit_deriv p hcap hs hlt).2

/-- Defining formula for `rearrangeTrajectory`. -/
theorem rearrangeTrajectory_def (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) :
    (rearrangeTrajectory p hcap).horizon = p.horizon ∧
      (rearrangeTrajectory p hcap).z = rearrangeDepth p := by exact ⟨rfl, rfl⟩

@[simp] theorem rearrangeTrajectory_horizon (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) :
    (rearrangeTrajectory p hcap).horizon = p.horizon := by rfl

@[simp] theorem rearrangeTrajectory_z (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) :
    (rearrangeTrajectory p hcap).z = rearrangeDepth p := by rfl

end RearrangementDepth

/-! ## Endpoint Monotonicity for Fixed Depth Selectors (`thm:endpoint-monotone`) -/

section EndpointMonotone
variable {G : Type*} [MeasurableSpace G] {m : DecompressionModel G}

/-- Replace the gas control of a depth-capped bidirectional profile `p` by a fixed measurable
feasible depth selector `gStar` (`thm:endpoint-monotone`). -/
noncomputable def bidirWithSelector (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z)) :
    BidirectionalProfile m where
  toDepthTrajectory := p.toDepthTrajectory
  g := fun t => gStar (clampedPath p.toDepthTrajectory t)
  hg_meas := hgStar_meas.comp (clampedPath_measurable p.toDepthTrajectory)
  hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
    rw [clampedPath_eq_on p.toDepthTrajectory ht]
    exact hgStar_feas (p.z t) ⟨(p.hz_range t ht).1, hcap t ht⟩

/-- Defining formula for `bidirWithSelector`. -/
theorem bidirWithSelector_def (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z)) :
    (bidirWithSelector p hcap gStar hgStar_meas hgStar_feas).toDepthTrajectory =
        p.toDepthTrajectory ∧
      (bidirWithSelector p hcap gStar hgStar_meas hgStar_feas).g =
        fun t => gStar (clampedPath p.toDepthTrajectory t) := by exact ⟨rfl, rfl⟩

@[simp] theorem bidirWithSelector_horizon (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z)) :
    (bidirWithSelector p hcap gStar hgStar_meas hgStar_feas).horizon = p.horizon := by rfl

@[simp] theorem bidirWithSelector_z (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z)) :
    (bidirWithSelector p hcap gStar hgStar_meas hgStar_feas).z = p.z := by rfl

@[simp] theorem bidirWithSelector_g (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z)) (t : ℝ) :
    (bidirWithSelector p hcap gStar hgStar_meas hgStar_feas).g t =
      gStar (clampedPath p.toDepthTrajectory t) := by rfl

/-- Monotone pure-gas profile constructed from `rearrangeTrajectory p hcap` and `gStar ∘ z^↓`
(`thm:endpoint-monotone`). -/
noncomputable def rearrangePureProfile (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z)) :
    PureProfile m where
  toDepthTrajectory := rearrangeTrajectory p hcap
  g := fun s => gStar (rearrangeDepth p s)
  hg_meas := hgStar_meas.comp (rearrangeDepth_measurable p)
  hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun s _ =>
    hgStar_feas _ (rearrangeDepth_range p hcap s)

/-- Defining formula for `rearrangePureProfile`. -/
theorem rearrangePureProfile_def (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z)) :
    (rearrangePureProfile p hcap gStar hgStar_meas hgStar_feas).toDepthTrajectory =
        rearrangeTrajectory p hcap ∧
      (rearrangePureProfile p hcap gStar hgStar_meas hgStar_feas).g =
        fun s => gStar (rearrangeDepth p s) := by exact ⟨rfl, rfl⟩

@[simp] theorem rearrangePureProfile_horizon (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z)) :
    (rearrangePureProfile p hcap gStar hgStar_meas hgStar_feas).horizon = p.horizon := by rfl

@[simp] theorem rearrangePureProfile_z (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z)) :
    (rearrangePureProfile p hcap gStar hgStar_meas hgStar_feas).z = rearrangeDepth p := by rfl

@[simp] theorem rearrangePureProfile_g (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z)) (s : ℝ) :
    (rearrangePureProfile p hcap gStar hgStar_meas hgStar_feas).g s =
      gStar (rearrangeDepth p s) := by rfl

omit [MeasurableSpace G] in
private lemma qClamped_props (m : DecompressionModel G) (gStar : ℝ → G)
    (hqStar_mono : MonotoneOn (fun z => m.inspiredInert (gStar z) z) (Set.Icc 0 m.zStart)) :
    let qC : ℝ → ℝ := fun z =>
      m.inspiredInert (gStar (max 0 (min z m.zStart))) (max 0 (min z m.zStart))
    Monotone qC ∧ Measurable qC ∧ (∀ z, 0 ≤ qC z) ∧
      (∀ z, qC z ≤ m.ambientPressure m.zMax - m.w) := by
  have hmem : ∀ z : ℝ, max 0 (min z m.zStart) ∈ Set.Icc 0 m.zStart := fun _ =>
    ⟨le_max_left 0 _, max_le m.hzStart.1 (min_le_right _ _)⟩
  have hm : Monotone (fun z =>
      m.inspiredInert (gStar (max 0 (min z m.zStart))) (max 0 (min z m.zStart))) :=
    fun z₁ z₂ hle =>
      hqStar_mono (hmem z₁) (hmem z₂) (max_le_max_left 0 (min_le_min_right m.zStart hle))
  exact ⟨hm, hm.measurable, fun z => m.inspiredInert_nonneg _ (hmem z).1,
    fun z => m.inspiredInert_le (hmem z).1 ((hmem z).2.trans m.hzStart.2)⟩

/-- Along the rearranged monotone trajectory, `qStar (z^↓ s)` agrees a.e. on `[0, p.horizon]` with
the decreasing rearrangement of `t ↦ qStar (p.z t)` (`thm:endpoint-monotone`). -/
theorem qStar_rearrangeDepth_ae_eq_decreasingRearrangementReal (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hqStar_mono : MonotoneOn (fun z => m.inspiredInert (gStar z) z) (Set.Icc 0 m.zStart)) :
    (fun s => m.inspiredInert (gStar (rearrangeDepth p s)) (rearrangeDepth p s)) =ᵐ[
        volume.restrict (Set.Icc 0 p.horizon)]
      decreasingRearrangementReal (volume.restrict (Set.Icc 0 p.horizon))
        (fun t => m.inspiredInert (gStar (p.z t)) (p.z t)) := by
  have hfin := profile_restrict_finite p
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 p.horizon)
  set qC : ℝ → ℝ := fun z =>
    m.inspiredInert (gStar (max 0 (min z m.zStart))) (max 0 (min z m.zStart))
  obtain ⟨hqC_mono, hqC_meas, hqC_nn, hqC_le⟩ := qClamped_props m gStar hqStar_mono
  set h : ℝ → ℝ := fun s => qC (rearrangeDepth p s)
  set u : ℝ → ℝ := fun t => qC (p.z t)
  have hh_meas : Measurable h := hqC_meas.comp (rearrangeDepth_measurable p)
  have hu_ae : u =ᵐ[μ] fun t => m.inspiredInert (gStar (p.z t)) (p.z t) :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      simp only [u, qC, min_eq_left (hcap t ht), max_eq_right (p.hz_range t ht).1]
  have hh_ae : h =ᵐ[μ] fun s =>
      m.inspiredInert (gStar (rearrangeDepth p s)) (rearrangeDepth p s) :=
    Eventually.of_forall fun s => by
      have hzI := rearrangeDepth_range p hcap s
      simp only [h, qC, min_eq_left hzI.2, max_eq_right hzI.1]
  have hdist_eq : distributionFun μ h = distributionFun μ u := by
    ext y; rw [distributionFun_def, distributionFun_def, Measure.real, Measure.real]
    have hmap : ∀ (k : ℝ → ℝ), AEMeasurable k μ →
        μ {x | y < |qC (k x)|} = (Measure.map k μ) {z | y < qC z} := fun k hk => by
      have hset : {x | y < |qC (k x)|} = k ⁻¹' {z | y < qC z} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; rw [abs_of_nonneg (hqC_nn _)]
      rw [hset, Measure.map_apply_of_aemeasurable hk (measurableSet_lt measurable_const hqC_meas)]
    rw [show {s | y < |h s|} = {s | y < |qC (rearrangeDepth p s)|} from rfl,
      show {t | y < |u t|} = {t | y < |qC (p.z t)|} from rfl,
      hmap _ (rearrangeDepth_measurable p).aemeasurable,
      hmap _ (profile_z_aemeasurable p), map_rearrangeDepth_eq]
  have hdr_eq : ∀ s ∈ Set.Ioo 0 p.horizon,
      decreasingRearrangementReal μ h s = decreasingRearrangementReal μ u s := fun s hs => by
    have hu_ae_meas : AEMeasurable u μ := hqC_meas.comp_aemeasurable (profile_z_aemeasurable p)
    exact le_antisymm
      ((decreasingRearrangementReal_le_iff μ hh_meas.aemeasurable hs.1
        (decreasingRearrangementReal_nonneg μ u s)).mpr
        (hdist_eq ▸ distributionFun_decreasingRearrangementReal_le μ hu_ae_meas hs.1))
      ((decreasingRearrangementReal_le_iff μ hu_ae_meas hs.1
        (decreasingRearrangementReal_nonneg μ h s)).mpr
        (hdist_eq.symm ▸
          distributionFun_decreasingRearrangementReal_le μ hh_meas.aemeasurable hs.1))
  have hh_anti : Antitone h := fun _ _ hs => hqC_mono (rearrangeDepth_antitone p hcap hs)
  have hdr_le_h : ∀ s ∈ Set.Ioo 0 p.horizon,
      decreasingRearrangementReal μ h s ≤ h s := fun s hs => by
    rw [decreasingRearrangementReal_le_iff μ hh_meas.aemeasurable hs.1 (hqC_nn _),
      distributionFun_def, Measure.real]
    have hsub : {x | h s < |h x|} ∩ Set.Icc 0 p.horizon ⊆ Set.Ico 0 s := fun x ⟨hx, hxI⟩ =>
      ⟨hxI.1, lt_of_not_ge fun hsx => by
        have hle := hh_anti hsx
        rw [Set.mem_ofPred_eq, abs_of_nonneg (hqC_nn _)] at hx; linarith⟩
    have hle_vol : μ {x | h s < |h x|} ≤ volume (Set.Ico 0 s) := by
      rw [Measure.restrict_apply' measurableSet_Icc]; exact measure_mono hsub
    simpa [Real.volume_real_Ico, hs.1.le] using
      ENNReal.toReal_mono (by simp [Real.volume_Ico]) hle_vol
  have hh_int : Integrable h μ :=
    (integrable_const (m.ambientPressure m.zMax - m.w)).mono' hh_meas.aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (hqC_nn _)]; exact hqC_le _)
  have hh_int_Ioo : IntegrableOn h (Set.Ioo 0 p.horizon) volume :=
    hh_int.mono_measure (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
  have hdr_int : IntegrableOn (decreasingRearrangementReal μ h) (Set.Ioo 0 p.horizon) volume := by
    simpa [μ, Measure.real, Real.volume_Icc, p.hhorizon] using
      integrableOn_decreasingRearrangementReal μ hh_int
  have hcongr_set : volume.restrict (Set.Ioo 0 p.horizon) = μ :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hint_eq : ∫ s in Set.Ioo 0 p.horizon, decreasingRearrangementReal μ h s =
      ∫ s in Set.Ioo 0 p.horizon, h s := by
    have h1 := integral_abs_eq_integral_decreasingRearrangementReal μ hh_int
    have hvol : (μ Set.univ).toReal = p.horizon := by simp [μ, Real.volume_Icc, p.hhorizon]
    change (∫ x in Set.Icc 0 p.horizon, |h x|) =
      ∫ s in Set.Ioo 0 (μ Set.univ).toReal, decreasingRearrangementReal μ h s at h1
    rw [hvol] at h1; rw [← h1, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact integral_congr_ae (Eventually.of_forall fun s => abs_of_nonneg (hqC_nn _))
  have hae_Icc : h =ᵐ[μ] decreasingRearrangementReal μ h := by
    have hsub := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => sub_nonneg.mpr (hdr_le_h s hs))
      (hh_int_Ioo.sub hdr_int)).mp (by rw [integral_sub hh_int_Ioo hdr_int, hint_eq, sub_self])
    exact (hsub.mono fun _ hs => sub_eq_zero.mp hs).filter_mono
      (ae_mono (le_of_eq hcongr_set.symm))
  have hdr_u : decreasingRearrangementReal μ h =ᵐ[μ] decreasingRearrangementReal μ u :=
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => hdr_eq s hs).filter_mono
      (ae_mono (le_of_eq hcongr_set.symm))
  exact (hh_ae.symm.trans hae_Icc).trans
    (hdr_u.trans (EventuallyEq.of_eq (decreasingRearrangementReal_congr_ae μ hu_ae)))

/-- **Theorem (`thm:endpoint-monotone`)**: For any depth-capped bidirectional profile `p` and any
measurable feasible depth selector `gStar` with nondecreasing inspired inert pressure `qStar`,
the nonincreasing rearrangement `rearrangePureProfile` shares the horizon `p.horizon`, preserves
every state-independent Borel depth integral exactly, achieves componentwise no greater terminal
tissue pressure `P_i^↓(T) ≤ P_i(T)`, reduces scalarized objective `T + ∫ c + λ Ψ(P(T))`, and
preserves any terminal risk cap `Ψ(P(T)) ≤ ρ`. -/
theorem endpoint_monotone (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z))
    (hqStar_mono : MonotoneOn (fun z => m.inspiredInert (gStar z) z) (Set.Icc 0 m.zStart)) :
    let p_g := bidirWithSelector p hcap gStar hgStar_meas hgStar_feas
    let pMon := rearrangePureProfile p hcap gStar hgStar_meas hgStar_feas
    pMon.horizon = p.horizon ∧
    (∀ i : Fin m.n, pMon.tissueState pMon.horizon i ≤
      bidirectionalProfileState p_g p.horizon i) ∧
    (∀ c : ℝ → ℝ, Measurable c →
      ∫ t in (0 : ℝ)..pMon.horizon, c (pMon.z t) = ∫ t in (0 : ℝ)..p.horizon, c (p.z t)) ∧
    (∀ c : ℝ → ℝ, Measurable c → ∀ lam : ℝ, 0 ≤ lam →
      pMon.horizon + (∫ t in (0 : ℝ)..pMon.horizon, c (pMon.z t)) +
          lam * m.psi (pMon.tissueState pMon.horizon) ≤
        p.horizon + (∫ t in (0 : ℝ)..p.horizon, c (p.z t)) +
          lam * m.psi (bidirectionalProfileState p_g p.horizon)) ∧
    (∀ rho : ℝ, m.psi (bidirectionalProfileState p_g p.horizon) ≤ rho →
      m.psi (pMon.tissueState pMon.horizon) ≤ rho) := by
  intro p_g pMon
  have hpMon_hor : pMon.horizon = p.horizon := rfl
  have hcomp : ∀ i : Fin m.n, pMon.tissueState pMon.horizon i ≤
      bidirectionalProfileState p_g p.horizon i := fun i => by
    rw [hpMon_hor, pure_tissueState_eq, bidirectionalProfileState_val,
      m.tissuePath_apply, m.tissuePath_apply, tissueCoord_val, tissueCoord_val]
    set k := m.rateConst i
    have hk : 0 < k := m.rateConst_pos i
    have hq_mon_eq : ∀ t, pMon.drivingInput t =
        m.inspiredInert (gStar (rearrangeDepth p t)) (rearrangeDepth p t) := fun t => by
      rw [pure_drivingInput_eq]; rfl
    have hq_g_eq : ∀ t ∈ Set.Icc 0 p.horizon, bidirectionalProfileInput p_g t =
        m.inspiredInert (gStar (p.z t)) (p.z t) := fun t ht => by
      rw [bidirectionalProfileInput_val, bidirWithSelector_z, bidirWithSelector_g,
        clampedPath_eq_on p.toDepthTrajectory ht]
    have hae_dr := qStar_rearrangeDepth_ae_eq_decreasingRearrangementReal p hcap gStar hqStar_mono
    set μ : Measure ℝ := volume.restrict (Set.Icc 0 p.horizon)
    set f : ℝ → ℝ := fun t => m.inspiredInert (gStar (p.z t)) (p.z t)
    set w : ℝ → ℝ := fun s => k * Real.exp (-k * (p.horizon - s))
    have hf_meas : AEMeasurable f μ :=
      ((qClamped_props m gStar hqStar_mono).2.1.comp_aemeasurable
        (profile_z_aemeasurable p)).congr
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
          simp only [Function.comp_apply, f, min_eq_left (hcap t ht),
            max_eq_right (p.hz_range t ht).1])
    have hHL := hardyLittlewood_monotone_decreasingRearrangementReal (w := w) p.hhorizon hf_meas
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
        m.inspiredInert_nonneg _ (p.hz_range t ht).1)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
        m.inspiredInert_le (p.hz_range t ht).1 (p.hz_range t ht).2)
      (fun s₁ _ s₂ _ hs => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hk.le)
      (fun s _ => mul_nonneg hk.le (Real.exp_pos _).le)
    have hLHS : k * ∫ s in (0 : ℝ)..p.horizon, Real.exp (-k * (p.horizon - s)) *
        pMon.drivingInput s =
        ∫ s in (0 : ℝ)..p.horizon, w s * decreasingRearrangementReal μ f s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_dr] with s hs hm
      rw [hq_mon_eq s, hs (Set.Ioc_subset_Icc_self (Set.uIoc_of_le p.hhorizon ▸ hm))]
      dsimp only [w]; ring
    have hRHS : k * ∫ s in (0 : ℝ)..p.horizon, Real.exp (-k * (p.horizon - s)) *
        bidirectionalProfileInput p_g s =
        ∫ s in (0 : ℝ)..p.horizon, w s * f s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s hs => by
        rw [hq_g_eq s (Set.uIcc_of_le p.hhorizon ▸ hs)]; dsimp only [w, f]; ring
    linarith
  have hocc : ∀ c : ℝ → ℝ, Measurable c →
      ∫ t in (0 : ℝ)..pMon.horizon, c (pMon.z t) = ∫ t in (0 : ℝ)..p.horizon, c (p.z t) := by
    intro c hc
    rw [hpMon_hor, rearrangePureProfile_z, intervalIntegral.integral_of_le p.hhorizon,
      intervalIntegral.integral_of_le p.hhorizon, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← integral_map (rearrangeDepth_measurable p).aemeasurable hc.aestronglyMeasurable,
      ← integral_map (profile_z_aemeasurable p) hc.aestronglyMeasurable, map_rearrangeDepth_eq]
  have hpsi_le : m.psi (pMon.tissueState pMon.horizon) ≤
      m.psi (bidirectionalProfileState p_g p.horizon) :=
    m.hpsi_mono _ _
      (pMon.tissueState_mem_nonnegOrthant (hpMon_hor ▸ Set.right_mem_Icc.mpr p.hhorizon))
      (hpMon_hor ▸ hcomp)
  refine ⟨hpMon_hor, hcomp, hocc, fun c hc lam hlam => ?_, fun rho hrho => hpsi_le.trans hrho⟩
  have hocc' := hocc c hc; rw [hpMon_hor] at hocc'; rw [hpMon_hor, hocc']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpsi_le hlam)

/-- Form of `endpoint_monotone` for a bidirectional profile `p` whose gas control already agrees
a.e. with `gStar (p.z t)` on `[0, p.horizon]` (`thm:endpoint-monotone`). -/
theorem endpoint_monotone_of_ae_selector (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z))
    (hqStar_mono : MonotoneOn (fun z => m.inspiredInert (gStar z) z) (Set.Icc 0 m.zStart))
    (hpg : ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon), p.g t = gStar (p.z t)) :
    let pMon := rearrangePureProfile p hcap gStar hgStar_meas hgStar_feas
    pMon.horizon = p.horizon ∧
    (∀ i : Fin m.n, pMon.tissueState pMon.horizon i ≤ bidirectionalProfileState p p.horizon i) ∧
    (∀ c : ℝ → ℝ, Measurable c →
      ∫ t in (0 : ℝ)..pMon.horizon, c (pMon.z t) = ∫ t in (0 : ℝ)..p.horizon, c (p.z t)) ∧
    (∀ c : ℝ → ℝ, Measurable c → ∀ lam : ℝ, 0 ≤ lam →
      pMon.horizon + (∫ t in (0 : ℝ)..pMon.horizon, c (pMon.z t)) +
          lam * m.psi (pMon.tissueState pMon.horizon) ≤
        p.horizon + (∫ t in (0 : ℝ)..p.horizon, c (p.z t)) +
          lam * m.psi (bidirectionalProfileState p p.horizon)) ∧
    (∀ rho : ℝ, m.psi (bidirectionalProfileState p p.horizon) ≤ rho →
      m.psi (pMon.tissueState pMon.horizon) ≤ rho) := by
  have hmain := endpoint_monotone p hcap gStar hgStar_meas hgStar_feas hqStar_mono
  set p_g := bidirWithSelector p hcap gStar hgStar_meas hgStar_feas
  have hst : bidirectionalProfileState p_g p.horizon = bidirectionalProfileState p p.horizon := by
    ext i; rw [bidirectionalProfileState_val, bidirectionalProfileState_val,
      m.tissuePath_apply, m.tissuePath_apply, tissueCoord_val, tissueCoord_val]
    congr 2; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hpg] with t ht hm
    have hm' : t ∈ Set.Icc 0 p.horizon := Set.Ioc_subset_Icc_self (Set.uIoc_of_le p.hhorizon ▸ hm)
    rw [bidirectionalProfileInput_val, bidirectionalProfileInput_val, bidirWithSelector_z,
      bidirWithSelector_g, clampedPath_eq_on p.toDepthTrajectory hm', ht hm']
  simpa only [hst] using hmain

/-- Specialization of `endpoint_monotone` to the post-surface tail functional
`m.surfaceTailPsi gSurf hSurf` (`thm:endpoint-monotone`, `prop:surface-tail`). -/
theorem endpoint_monotone_surfaceTail (p : BidirectionalProfile m)
    (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) (gStar : ℝ → G)
    (hgStar_meas : Measurable gStar)
    (hgStar_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gStar z))
    (hqStar_mono : MonotoneOn (fun z => m.inspiredInert (gStar z) z) (Set.Icc 0 m.zStart))
    (gSurf : G) {hSurf : ℝ} (hhSurf : 0 ≤ hSurf) :
    let p_g := bidirWithSelector p hcap gStar hgStar_meas hgStar_feas
    let pMon := rearrangePureProfile p hcap gStar hgStar_meas hgStar_feas
    m.surfaceTailPsi gSurf hSurf (pMon.tissueState pMon.horizon) ≤
      m.surfaceTailPsi gSurf hSurf (bidirectionalProfileState p_g p.horizon) :=
  have hmain := endpoint_monotone p hcap gStar hgStar_meas hgStar_feas hqStar_mono
  m.surfaceTailPsi_mono gSurf hhSurf (hmain.1 ▸ hmain.2.1)

end EndpointMonotone

/-! ## Derived Monotonicity for Aggregate Terminal Model (`cor:aggregate-endpoint-monotone`) -/

section AggregateEndpointMonotone
variable {G : Type*} [MeasurableSpace G] {m : DecompressionModel G}

/-- Pure terminal objective `T + λ Ψ(P(T))` without pathwise oversaturation penalty
(`cor:aggregate-endpoint-monotone`). -/
noncomputable def pureTerminalCost (p : PureProfile m) (lam : ℝ) : ℝ :=
  p.horizon + lam * m.psi (p.tissueState p.horizon)

/-- Defining formula for `pureTerminalCost`. -/
theorem pureTerminalCost_def (p : PureProfile m) (lam : ℝ) :
    pureTerminalCost p lam = p.horizon + lam * m.psi (p.tissueState p.horizon) := by rfl

/-- Bidirectional terminal objective `T + λ Ψ(P(T))` without pathwise oversaturation penalty
(`cor:aggregate-endpoint-monotone`). -/
noncomputable def bidirectionalTerminalCost (p : BidirectionalProfile m) (lam : ℝ) : ℝ :=
  p.horizon + lam * m.psi (bidirectionalProfileState p p.horizon)

/-- Defining formula for `bidirectionalTerminalCost`. -/
theorem bidirectionalTerminalCost_def (p : BidirectionalProfile m) (lam : ℝ) :
    bidirectionalTerminalCost p lam =
      p.horizon + lam * m.psi (bidirectionalProfileState p p.horizon) := by rfl

@[simp] theorem bidirectionalTerminalCost_toBidirectional (p : PureProfile m) (lam : ℝ) :
    bidirectionalTerminalCost p.toBidirectional lam = pureTerminalCost p lam := by
  rw [bidirectionalTerminalCost_def, pureTerminalCost_def, p.toBidirectional_horizon,
    bidirectionalProfileState_toBidirectional]

private lemma pureProfile_le_zStart (p : PureProfile m) :
    ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart := fun t ht => by
  have h := p.toDepthTrajectory.z_antitoneOn (Set.left_mem_Icc.mpr p.hhorizon) ht ht.1
  rwa [p.hz_start] at h

private lemma bidirectional_drivingInput_intervalIntegrable
    [Finite G] [MeasurableSingletonClass G] (p : BidirectionalProfile m) :
    IntervalIntegrable (bidirectionalProfileInput p) volume 0 p.horizon := by
  have hmeas_z : AEStronglyMeasurable (fun t => m.ambientPressure (p.z t) - m.w)
      (volume.restrict (Set.Ioc 0 p.horizon)) :=
    (((continuousOn_const.add (continuousOn_const.mul
      p.toDepthTrajectory.z_continuousOn)).sub continuousOn_const).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine intervalIntegrable_iff.mpr <| Set.uIoc_of_le p.hhorizon ▸
    MeasureTheory.Integrable.mono' (integrableOn_const (C := m.ambientPressure m.zMax - m.w)
      (by simp)) (((Measurable.of_discrete : Measurable m.inertFrac).comp
      p.hg_meas).aestronglyMeasurable.mul hmeas_z)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
  have hm := Set.Ioc_subset_Icc_self ht
  rw [bidirectionalProfileInput_val,
    Real.norm_of_nonneg (m.inspiredInert_nonneg (p.g t) (p.hz_range t hm).1)]
  exact m.inspiredInert_le (p.hz_range t hm).1 (p.hz_range t hm).2

private lemma bidirectionalTerminalCost_nonneg
    (p : BidirectionalProfile m) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ bidirectionalTerminalCost p lam := by
  rw [bidirectionalTerminalCost_def, bidirectionalProfileState_val]
  exact add_nonneg p.hhorizon (mul_nonneg hlam (m.hpsi_nonneg _
    (m.tissuePath_mem_nonnegOrthant p.hhorizon ((ae_restrict_mem measurableSet_Icc).mono
      fun s hs => by rw [bidirectionalProfileInput_val]
                     exact m.inspiredInert_nonneg (p.g s) (p.hz_range s hs).1))))

private lemma pureTerminalCost_nonneg (p : PureProfile m) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ pureTerminalCost p lam := by
  rw [pureTerminalCost_def]
  exact add_nonneg p.hhorizon (mul_nonneg hlam (m.hpsi_nonneg _
    (p.tissueState_mem_nonnegOrthant (Set.right_mem_Icc.mpr p.hhorizon))))

/-- **Corollary (`cor:aggregate-endpoint-monotone`, pointwise dominance)**: Under a measurable
minimum-inert selector `gMin` whose inspired inert input `z ↦ P_∞(gMin z, z)` is nondecreasing
on `[0, z_start]`, every bidirectional profile bounded above by `z_start` is weakly dominated in
horizon, every terminal tissue tension, terminal risk `Ψ(P(T))`, and unbudgeted terminal cost
`T + λ Ψ(P(T))` by the monotone `PureProfile` `(z^↓, gMin ∘ z^↓)`. -/
theorem aggregate_endpoint_monotone_dom [Finite G] [MeasurableSingletonClass G]
    (gMin : ℝ → G) (hgMin_meas : Measurable gMin)
    (hgMin_min : ∀ z ∈ Set.Icc 0 m.zStart, m.IsMinInertGas z (gMin z))
    (hqMin_mono : MonotoneOn (fun z => m.inspiredInert (gMin z) z) (Set.Icc 0 m.zStart))
    (p : BidirectionalProfile m) (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) :
    let pMon := rearrangePureProfile p hcap gMin hgMin_meas (fun z hz => (hgMin_min z hz).1)
    pMon.horizon = p.horizon ∧
    (∀ t ∈ Set.Icc 0 pMon.horizon, pMon.g t = gMin (pMon.z t)) ∧
    (∀ i : Fin m.n, pMon.tissueState pMon.horizon i ≤ bidirectionalProfileState p p.horizon i) ∧
    m.psi (pMon.tissueState pMon.horizon) ≤ m.psi (bidirectionalProfileState p p.horizon) ∧
    (∀ lam : ℝ, 0 ≤ lam → pureTerminalCost pMon lam ≤ bidirectionalTerminalCost p lam) := by
  have hgMin_feas : ∀ z ∈ Set.Icc 0 m.zStart, m.IsFeasibleGas z (gMin z) :=
    fun z hz => (hgMin_min z hz).1
  set p_g := bidirWithSelector p hcap gMin hgMin_meas hgMin_feas
  set pMon := rearrangePureProfile p hcap gMin hgMin_meas hgMin_feas
  have hmain := endpoint_monotone p hcap gMin hgMin_meas hgMin_feas hqMin_mono
  have hq_le : ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon),
      bidirectionalProfileInput p_g t ≤ bidirectionalProfileInput p t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, p.hg_feas] with t ht hfeas
    rw [bidirectionalProfileInput_val, bidirectionalProfileInput_val, bidirWithSelector_z,
      bidirWithSelector_g, clampedPath_eq_on p.toDepthTrajectory ht, inspiredInert_val,
      inspiredInert_val]
    exact mul_le_mul_of_nonneg_right ((hgMin_min (p.z t) ⟨(p.hz_range t ht).1, hcap t ht⟩).2
      (p.g t) hfeas) (m.ambientPressure_sub_w_pos (p.hz_range t ht).1).le
  have hcomp : ∀ i : Fin m.n,
      pMon.tissueState pMon.horizon i ≤ bidirectionalProfileState p p.horizon i := fun i => by
    refine (hmain.1 ▸ hmain.2.1 i).trans ?_
    rw [bidirectionalProfileState_val, bidirectionalProfileState_val,
      m.tissuePath_apply, m.tissuePath_apply]
    exact tissueCoord_mono p.hhorizon (m.rateConst_pos i).le
      (bidirectional_drivingInput_intervalIntegrable p_g)
      (bidirectional_drivingInput_intervalIntegrable p) le_rfl hq_le
  have hpsi : m.psi (pMon.tissueState pMon.horizon) ≤
      m.psi (bidirectionalProfileState p p.horizon) :=
    m.hpsi_mono _ _
      (pMon.tissueState_mem_nonnegOrthant (Set.right_mem_Icc.mpr pMon.hhorizon)) hcomp
  refine ⟨hmain.1, fun _ _ => rfl, hcomp, hpsi, fun lam hlam => ?_⟩
  rw [pureTerminalCost_def, bidirectionalTerminalCost_def, hmain.1]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpsi hlam)

private lemma sInf_eq_of_bdd_sets {S T : Set ℝ} (hS0 : ∀ v ∈ S, 0 ≤ v) (hT0 : ∀ v ∈ T, 0 ≤ v)
    (hTS : T ⊆ S) (hST : ∀ v ∈ S, ∃ w ∈ T, w ≤ v) : sInf S = sInf T := by
  by_cases hne : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne; obtain ⟨w₀, hw₀, _⟩ := hST v₀ hv₀
    exact le_antisymm (le_csInf ⟨w₀, hw₀⟩ fun w hw => csInf_le ⟨0, hS0⟩ (hTS hw))
      (le_csInf ⟨v₀, hv₀⟩ fun v hv =>
        let ⟨w, hw, hle⟩ := hST v hv; (csInf_le ⟨0, hT0⟩ hw).trans hle)
  · have hne' : ¬T.Nonempty := fun ⟨w, hw⟩ => hne ⟨w, hTS hw⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hne']

/-- **Corollary (`cor:aggregate-endpoint-monotone`, scalarized infimum equality)**: Allowing
re-descents no deeper than `z_start` does not improve the infimal unbudgeted terminal cost
`T + λ Ψ(P(T))`. -/
theorem aggregate_endpoint_monotone_inf_scalar (m : DecompressionModel G)
    [Finite G] [MeasurableSingletonClass G] (gMin : ℝ → G) (hgMin_meas : Measurable gMin)
    (hgMin_min : ∀ z ∈ Set.Icc 0 m.zStart, m.IsMinInertGas z (gMin z))
    (hqMin_mono : MonotoneOn (fun z => m.inspiredInert (gMin z) z) (Set.Icc 0 m.zStart))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf {v : ℝ | ∃ p : BidirectionalProfile m,
        (∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) ∧
        bidirectionalTerminalCost p lam = v} =
      sInf {v : ℝ | ∃ p : PureProfile m, pureTerminalCost p lam = v} :=
  sInf_eq_of_bdd_sets
    (fun _ ⟨p, _, hv⟩ => hv ▸ bidirectionalTerminalCost_nonneg p hlam)
    (fun _ ⟨p, hv⟩ => hv ▸ pureTerminalCost_nonneg p hlam)
    (fun _ ⟨p, hv⟩ => ⟨p.toBidirectional, pureProfile_le_zStart p,
      (bidirectionalTerminalCost_toBidirectional p lam).trans hv⟩)
    (fun _ ⟨p, hcap, hv⟩ =>
      ⟨_, ⟨_, rfl⟩, hv ▸ (aggregate_endpoint_monotone_dom gMin hgMin_meas hgMin_min hqMin_mono p
        hcap).2.2.2.2 lam hlam⟩)

/-- **Corollary (`cor:aggregate-endpoint-monotone`, capped infimum equality)**: Allowing
re-descents no deeper than `z_start` does not improve the infimal horizon under a terminal risk
cap `Ψ(P(T)) ≤ ρ`. -/
theorem aggregate_endpoint_monotone_inf_capped (m : DecompressionModel G)
    [Finite G] [MeasurableSingletonClass G] (gMin : ℝ → G) (hgMin_meas : Measurable gMin)
    (hgMin_min : ∀ z ∈ Set.Icc 0 m.zStart, m.IsMinInertGas z (gMin z))
    (hqMin_mono : MonotoneOn (fun z => m.inspiredInert (gMin z) z) (Set.Icc 0 m.zStart))
    (rho : ℝ) :
    sInf {T : ℝ | ∃ p : BidirectionalProfile m,
        (∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) ∧
        m.psi (bidirectionalProfileState p p.horizon) ≤ rho ∧ p.horizon = T} =
      sInf {T : ℝ | ∃ p : PureProfile m, m.psi (p.tissueState p.horizon) ≤ rho ∧ p.horizon = T} :=
  sInf_eq_of_bdd_sets
    (fun _ ⟨p, _, _, hT⟩ => hT ▸ p.hhorizon)
    (fun _ ⟨p, _, hT⟩ => hT ▸ p.hhorizon)
    (fun _ ⟨p, hpsi, hT⟩ => ⟨p.toBidirectional, pureProfile_le_zStart p, hpsi, hT⟩)
    (fun _ ⟨p, hcap, hpsi, hT⟩ =>
      let h := aggregate_endpoint_monotone_dom gMin hgMin_meas hgMin_min hqMin_mono p hcap
      ⟨_, ⟨_, h.2.2.2.1.trans hpsi, rfl⟩, h.1.trans hT ▸ le_rfl⟩)

/-- **Corollary (`cor:aggregate-endpoint-monotone`, scalarized minimizer existence)**: If the
unbudgeted aggregate terminal problem has a minimizer in the bidirectional class bounded above by
`z_start`, then it has a monotone `PureProfile` minimizer using `gMin`. -/
theorem aggregate_endpoint_monotone_minimizer_scalar [Finite G] [MeasurableSingletonClass G]
    (gMin : ℝ → G) (hgMin_meas : Measurable gMin)
    (hgMin_min : ∀ z ∈ Set.Icc 0 m.zStart, m.IsMinInertGas z (gMin z))
    (hqMin_mono : MonotoneOn (fun z => m.inspiredInert (gMin z) z) (Set.Icc 0 m.zStart))
    {lam : ℝ} (hlam : 0 ≤ lam) {pOpt : BidirectionalProfile m}
    (hcapOpt : ∀ t ∈ Set.Icc 0 pOpt.horizon, pOpt.z t ≤ m.zStart)
    (hmin : ∀ q : BidirectionalProfile m, (∀ t ∈ Set.Icc 0 q.horizon, q.z t ≤ m.zStart) →
      bidirectionalTerminalCost pOpt lam ≤ bidirectionalTerminalCost q lam) :
    ∃ pMon : PureProfile m,
      (∀ t ∈ Set.Icc 0 pMon.horizon, pMon.g t = gMin (pMon.z t)) ∧
      pureTerminalCost pMon lam = bidirectionalTerminalCost pOpt lam ∧
      (∀ q : PureProfile m, pureTerminalCost pMon lam ≤ pureTerminalCost q lam) ∧
      (∀ q : BidirectionalProfile m, (∀ t ∈ Set.Icc 0 q.horizon, q.z t ≤ m.zStart) →
        pureTerminalCost pMon lam ≤ bidirectionalTerminalCost q lam) := by
  have hdom := aggregate_endpoint_monotone_dom gMin hgMin_meas hgMin_min hqMin_mono pOpt hcapOpt
  set pMon := rearrangePureProfile pOpt hcapOpt gMin hgMin_meas (fun z hz => (hgMin_min z hz).1)
  have heq : pureTerminalCost pMon lam = bidirectionalTerminalCost pOpt lam :=
    le_antisymm (hdom.2.2.2.2 lam hlam) <| by
      rw [← bidirectionalTerminalCost_toBidirectional]
      exact hmin pMon.toBidirectional (pureProfile_le_zStart pMon)
  refine ⟨pMon, hdom.2.1, heq, fun q => ?_, fun q hq => heq ▸ hmin q hq⟩
  rw [heq, ← bidirectionalTerminalCost_toBidirectional]
  exact hmin q.toBidirectional (pureProfile_le_zStart q)

/-- **Corollary (`cor:aggregate-endpoint-monotone`, capped minimizer existence)**: If the capped
terminal-risk problem has a time minimizer in the bidirectional class bounded above by `z_start`,
then it has a monotone `PureProfile` minimizer using `gMin`. -/
theorem aggregate_endpoint_monotone_minimizer_capped [Finite G] [MeasurableSingletonClass G]
    (gMin : ℝ → G) (hgMin_meas : Measurable gMin)
    (hgMin_min : ∀ z ∈ Set.Icc 0 m.zStart, m.IsMinInertGas z (gMin z))
    (hqMin_mono : MonotoneOn (fun z => m.inspiredInert (gMin z) z) (Set.Icc 0 m.zStart))
    {rho : ℝ} {pOpt : BidirectionalProfile m}
    (hcapOpt : ∀ t ∈ Set.Icc 0 pOpt.horizon, pOpt.z t ≤ m.zStart)
    (hmin : m.psi (bidirectionalProfileState pOpt pOpt.horizon) ≤ rho ∧
      ∀ q : BidirectionalProfile m, (∀ t ∈ Set.Icc 0 q.horizon, q.z t ≤ m.zStart) →
        m.psi (bidirectionalProfileState q q.horizon) ≤ rho → pOpt.horizon ≤ q.horizon) :
    ∃ pMon : PureProfile m,
      (∀ t ∈ Set.Icc 0 pMon.horizon, pMon.g t = gMin (pMon.z t)) ∧
      m.psi (pMon.tissueState pMon.horizon) ≤ rho ∧
      pMon.horizon = pOpt.horizon ∧
      (∀ q : PureProfile m, m.psi (q.tissueState q.horizon) ≤ rho → pMon.horizon ≤ q.horizon) ∧
      (∀ q : BidirectionalProfile m, (∀ t ∈ Set.Icc 0 q.horizon, q.z t ≤ m.zStart) →
        m.psi (bidirectionalProfileState q q.horizon) ≤ rho → pMon.horizon ≤ q.horizon) := by
  have hdom := aggregate_endpoint_monotone_dom gMin hgMin_meas hgMin_min hqMin_mono pOpt hcapOpt
  set pMon := rearrangePureProfile pOpt hcapOpt gMin hgMin_meas (fun z hz => (hgMin_min z hz).1)
  exact ⟨pMon, hdom.2.1, hdom.2.2.2.1.trans hmin.1, hdom.1,
    fun q hq => hdom.1.symm ▸ hmin.2 q.toBidirectional (pureProfile_le_zStart q) hq,
    fun q hqc hq => hdom.1.symm ▸ hmin.2 q hqc hq⟩

omit [MeasurableSpace G] in
private lemma envelopeSelector_min_on_zStart [Fintype G] :
    ∀ z ∈ Set.Icc 0 m.zStart, m.IsMinInertGas z (m.envelopeSelector z) := fun _ hz =>
  m.envelopeSelector_isMinInertGas ⟨hz.1, hz.2.trans m.hzStart.2⟩

omit [MeasurableSpace G] in
private lemma envelopeSelector_inspiredInert_mono [Fintype G]
    (hq_mono : MonotoneOn (fun z => m.minInertFrac z * (m.ambientPressure z - m.w))
      (Set.Icc 0 m.zStart)) :
    MonotoneOn (fun z => m.inspiredInert (m.envelopeSelector z) z) (Set.Icc 0 m.zStart) := by
  intro z₁ hz₁ z₂ hz₂ hz
  have hval (z) (hz' : z ∈ Set.Icc 0 m.zStart) :
      m.inspiredInert (m.envelopeSelector z) z =
        m.minInertFrac z * (m.ambientPressure z - m.w) := by
    rw [inspiredInert_val, (envelopeSelector_min_on_zStart z hz').eq_minInertFrac]
  dsimp only; rw [hval z₁ hz₁, hval z₂ hz₂]; exact hq_mono hz₁ hz₂ hz

/-- Specialization of `aggregate_endpoint_monotone_dom` using `m.envelopeSelector` from
`GasPruning` (`cor:aggregate-endpoint-monotone`). -/
theorem aggregate_endpoint_monotone_envelope_dom [Fintype G] [MeasurableSingletonClass G]
    (hq_mono : MonotoneOn (fun z => m.minInertFrac z * (m.ambientPressure z - m.w))
      (Set.Icc 0 m.zStart))
    (p : BidirectionalProfile m) (hcap : ∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) :
    let pMon := rearrangePureProfile p hcap m.envelopeSelector m.envelopeSelector_measurable
      (fun _ hz => (m.envelopeSelector_isMinInertGas ⟨hz.1, hz.2.trans m.hzStart.2⟩).1)
    pMon.horizon = p.horizon ∧
    (∀ t ∈ Set.Icc 0 pMon.horizon, pMon.g t = m.envelopeSelector (pMon.z t)) ∧
    (∀ i : Fin m.n, pMon.tissueState pMon.horizon i ≤ bidirectionalProfileState p p.horizon i) ∧
    m.psi (pMon.tissueState pMon.horizon) ≤ m.psi (bidirectionalProfileState p p.horizon) ∧
    (∀ lam : ℝ, 0 ≤ lam → pureTerminalCost pMon lam ≤ bidirectionalTerminalCost p lam) :=
  aggregate_endpoint_monotone_dom m.envelopeSelector m.envelopeSelector_measurable
    envelopeSelector_min_on_zStart (envelopeSelector_inspiredInert_mono hq_mono) p hcap

/-- Specialization of `aggregate_endpoint_monotone_inf_scalar` using `m.envelopeSelector` from
`GasPruning` (`cor:aggregate-endpoint-monotone`). -/
theorem aggregate_endpoint_monotone_envelope_inf_scalar (m : DecompressionModel G)
    [Finite G] [MeasurableSingletonClass G]
    (hq_mono : MonotoneOn (fun z => m.minInertFrac z * (m.ambientPressure z - m.w))
      (Set.Icc 0 m.zStart))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf {v : ℝ | ∃ p : BidirectionalProfile m,
        (∀ t ∈ Set.Icc 0 p.horizon, p.z t ≤ m.zStart) ∧
        bidirectionalTerminalCost p lam = v} =
      sInf {v : ℝ | ∃ p : PureProfile m, pureTerminalCost p lam = v} := by
  let _ := Fintype.ofFinite G
  exact aggregate_endpoint_monotone_inf_scalar m m.envelopeSelector m.envelopeSelector_measurable
    envelopeSelector_min_on_zStart (envelopeSelector_inspiredInert_mono hq_mono) hlam

/-- Specialization of `aggregate_endpoint_monotone_minimizer_scalar` using `m.envelopeSelector`
from `GasPruning` (`cor:aggregate-endpoint-monotone`). -/
theorem aggregate_endpoint_monotone_envelope_minimizer_scalar
    [Fintype G] [MeasurableSingletonClass G]
    (hq_mono : MonotoneOn (fun z => m.minInertFrac z * (m.ambientPressure z - m.w))
      (Set.Icc 0 m.zStart))
    {lam : ℝ} (hlam : 0 ≤ lam) {pOpt : BidirectionalProfile m}
    (hcapOpt : ∀ t ∈ Set.Icc 0 pOpt.horizon, pOpt.z t ≤ m.zStart)
    (hmin : ∀ q : BidirectionalProfile m, (∀ t ∈ Set.Icc 0 q.horizon, q.z t ≤ m.zStart) →
      bidirectionalTerminalCost pOpt lam ≤ bidirectionalTerminalCost q lam) :
    ∃ pMon : PureProfile m,
      (∀ t ∈ Set.Icc 0 pMon.horizon, pMon.g t = m.envelopeSelector (pMon.z t)) ∧
      pureTerminalCost pMon lam = bidirectionalTerminalCost pOpt lam ∧
      (∀ q : PureProfile m, pureTerminalCost pMon lam ≤ pureTerminalCost q lam) ∧
      (∀ q : BidirectionalProfile m, (∀ t ∈ Set.Icc 0 q.horizon, q.z t ≤ m.zStart) →
        pureTerminalCost pMon lam ≤ bidirectionalTerminalCost q lam) :=
  aggregate_endpoint_monotone_minimizer_scalar m.envelopeSelector m.envelopeSelector_measurable
    envelopeSelector_min_on_zStart (envelopeSelector_inspiredInert_mono hq_mono) hlam hcapOpt hmin

end AggregateEndpointMonotone

end Papers.arxiv_2510_17551
end
