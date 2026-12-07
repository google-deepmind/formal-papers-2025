module

/-
  Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry of
  Decompression Schedules",
  arXiv:2510.17551 (v5), https://arxiv.org/abs/2510.17551.
  Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
  Modifications: mathematical statements and proofs translated and formalized in Lean 4;
  no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.MultiSpecies
public import Papers.arxiv_2510_17551.MultiSpeciesDensity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Species Gas-Envelope Counterexample and Zero-Slack Hard-Cap Gap

Section 11 (`prop:multi-structure`, `main.tex:2318–2319`) of Benjamin Marsh,
*The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean
axioms.

## Main declarations

* `msGapModel`, `msGapRelaxedHalf`, `multiSpecies_no_gasEnvelope_and_hardCap_gap`: explicit
  two-compartment, two-gas (`N2`/`He` symmetric rate-swap) counterexample proving that in the
  multi-species model, two minimum-inert gases trade lower nitrogen input against lower helium
  input, no pure profile pointwise dominates the 50–50 relaxed profile, `(P_λ)` has no optimal pure
  profile for any `λ > 0`, and zero-slack hard-cap purification fails (`prop:multi-structure`).

## Source correspondence

* `main.tex`: Section 11, lines 2317–2319 (`prop:multi-structure`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

section GasEnvelopeCounterexample

private lemma seg_ambientPressure_val {G : Type*} (m : DecompressionModel G) (z : ℝ) :
    m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma seg_inertFrac_val {G : Type*} (m : DecompressionModel G) (g : G) :
    m.inertFrac g = m.fN2 g + m.fHe g := rfl
private lemma seg_ppO2_val {G : Type*} (m : DecompressionModel G) (g : G) (z : ℝ) :
    m.ppO2 g z = m.fO2 g * (m.ambientPressure z - m.w) := rfl
private lemma seg_narFrac_val {G : Type*} (m : DecompressionModel G) (g : G) :
    m.narFrac g = m.fN2 g + m.eta * m.fO2 g := rfl
private lemma seg_endDepth_val {G : Type*} (m : DecompressionModel G) (g : G) (z : ℝ) :
    m.endDepth g z =
      (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure z - m.w) + m.w - m.pSurf) / m.gamma := rfl
private lemma seg_isFeasibleGas_iff {G : Type*} (m : DecompressionModel G) (z : ℝ) (g : G) :
    m.IsFeasibleGas z g ↔
      m.pMin ≤ m.ppO2 g z ∧ m.ppO2 g z ≤ m.pMax ∧ m.endDepth g z ≤ m.endMax := Iff.rfl
private lemma seg_ceiling_val {G : Type*} (m : DecompressionModel G) (i : Fin m.n) (z : ℝ) :
    m.ceiling i z = m.a i + m.b i * m.ambientPressure z := rfl
private lemma seg_normOversat_val {G : Type*} (m : DecompressionModel G) (i : Fin m.n) (z p : ℝ) :
    m.normOversat i z p = max 0 ((p - m.ceiling i z) / m.ceiling i z) := rfl
private lemma seg_runningPenalty_val {G : Type*} (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl
private lemma seg_tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

/-- Concrete two-compartment, two-gas (`Bool`: `false` = 50% O2 / 50% N2; `true` = 50% O2 / 50% He)
symmetric rate-swap multi-species decompression model witnessing failure of gas-envelope pointwise
dominance, pure scalar attainment, and zero-slack hard-cap purification (`prop:multi-structure`). -/
@[expose, reducible] noncomputable def msGapModel : MultiSpeciesModel Bool where
  pSurf := 2
  hpSurf := by norm_num
  gamma := 1
  hgamma := by norm_num
  w := 1
  hw_pos := by norm_num
  hw_lt := by norm_num
  zMax := 1
  hzMax := by norm_num
  fO2 := fun _ => 1 / 2
  fN2 := fun b => if b then 0 else 1 / 2
  fHe := fun b => if b then 1 / 2 else 0
  hfO2_nonneg _ := by norm_num
  hfN2_nonneg b := by cases b <;> norm_num
  hfHe_nonneg b := by cases b <;> norm_num
  hfrac_sum b := by cases b <;> norm_num
  pMin := 1 / 4
  pMax := 2
  hpMin := by norm_num
  hpMin_le := by norm_num
  eta := 0
  heta := ⟨le_rfl, zero_le_one⟩
  endMax := 1
  hendMax := ⟨zero_le_one, le_rfl⟩
  hfeasible_nonempty z hz := ⟨true, by norm_num; linarith [hz.1], by norm_num; linarith [hz.2],
    by norm_num⟩
  n := 2
  tau := ![1, 1]
  htau_pos i := by fin_cases i <;> norm_num
  a := ![1, 1]
  b := ![1 / 2, 1 / 2]
  ha_pos i := by fin_cases i <;> norm_num
  hb_pos i := by fin_cases i <;> norm_num
  hb_le i := by fin_cases i <;> norm_num
  pInit := WithLp.toLp 2 (fun _ => 8)
  hpInit_nonneg _ := by norm_num
  zStart := 1 / 2
  hzStart := by constructor <;> norm_num
  zExit := 1
  hzExit_pos := zero_lt_one
  hzExit_le := le_rfl
  zDotMax := 1
  hzDotMax := zero_lt_one
  phi _ := fun s => s ^ 2
  hphi_nonneg _ s _ := sq_nonneg s
  hphi_convex _ := ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => by
    simp only [smul_eq_mul]
    have hsq : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
        a * b * (x - y) ^ 2 + (a * x ^ 2 + b * y ^ 2) * (1 - (a + b)) := by ring
    rw [hab, sub_self, mul_zero, add_zero] at hid
    linarith⟩
  hphi_mono _ _ hx _ _ hxy := pow_le_pow_left₀ hx hxy 2
  hphi_lip _ s₀ _ := ⟨(2 * |s₀| + 2).toNNReal, Metric.ball s₀ 1,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ zero_lt_one),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      have hx' : |x - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      have hy' : |y - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
        show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
      have hsum : |x + y| ≤ 2 * |s₀| + 2 := by
        have h1 := abs_add_le (x - s₀) (y - s₀)
        have h2 := abs_add_le ((x - s₀) + (y - s₀)) (2 * s₀)
        rw [show (x - s₀) + (y - s₀) + 2 * s₀ = x + y by ring, abs_mul,
          abs_of_pos (zero_lt_two' ℝ)] at h2
        linarith
      exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)⟩
  hphi_zero _ := by norm_num
  psi _ := 0
  hpsi_nonneg _ _ := le_rfl
  hpsi_cont := continuousOn_const
  hpsi_lip := (LipschitzWith.const 0).locallyLipschitz.locallyLipschitzOn
  hpsi_mono _ _ _ _ := le_rfl
  tauSpecies i s := match i.1, s with
    | 0, .n2 => 1 / 2
    | 0, .he => 1
    | _, .n2 => 1
    | _, .he => 1 / 2
  htauSpecies_pos i s := by fin_cases i <;> cases s <;> norm_num
  pInitSpecies := WithLp.toLp 2 (fun _ => 4)
  hpInitSpecies_nonneg _ := by norm_num
  hpInit_sum i := by fin_cases i <;> norm_num

/-- All gases in `Bool` are physiologically feasible across `[0, msGapModel.zMax]`. -/
theorem msGap_feasible_all {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) msGapModel.zMax) (g : Bool) :
    msGapModel.IsFeasibleGas z g := by
  rw [seg_isFeasibleGas_iff, seg_ppO2_val, seg_endDepth_val, seg_ambientPressure_val,
    seg_narFrac_val]
  have hzm : msGapModel.zMax = 1 := by rfl
  rw [hzm] at hz
  have hz0 : 0 ≤ z := hz.1
  have hz1 : z ≤ 1 := hz.2
  cases g <;> (dsimp [msGapModel]; refine ⟨?_, ?_, ?_⟩ <;> linarith)

/-- The 50–50 relaxed breathing mix `α(t, false) = α(t, true) = 1 / 2` on `msGapModel`. -/
@[expose, reducible] noncomputable def msGapRelaxedHalf :
    MultiSpeciesRelaxedProfile msGapModel where
  toDepthTrajectory := noHoldTrajectory msGapModel.toDecompressionModel
  alpha _ _ := 1 / 2
  halpha_meas _ := measurable_const
  halpha_nonneg := Eventually.of_forall fun _ _ => by norm_num
  halpha_sum := Eventually.of_forall fun _ => by norm_num [Fintype.sum_bool]
  halpha_supp := (ae_restrict_mem measurableSet_Icc).mono fun t ht g hnf =>
    absurd (msGap_feasible_all
      ((noHoldTrajectory msGapModel.toDecompressionModel).hz_range t ht) g) hnf

private lemma msGap_traj_unique (traj : DepthTrajectory msGapModel.toDecompressionModel 0) :
    traj.horizon = 1 / 2 ∧ ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), traj.z t = 1 / 2 - t := by
  have hz0 : traj.z 0 < msGapModel.zExit := by
    rw [traj.hz_start]; change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨haff, hhor⟩ := ms_exit_affine (m := msGapModel) traj
    (Set.left_mem_Icc.mpr traj.hhorizon) hz0
  rw [traj.hz_start] at hhor haff
  have hhor' : traj.horizon = 1 / 2 := by
    change traj.horizon = 0 + (1 / 2 : ℝ) / 1 at hhor; linarith
  refine ⟨hhor', fun t ht => ?_⟩
  have h1 := haff t ⟨ht.1, ht.2.trans_eq hhor'.symm⟩
  change traj.z t = 1 / 2 - 1 * (t - 0) at h1; linarith

private lemma msGap_species_ge_two {q : InertSpecies → ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hq_nn : ∀ s, ∀ᵐ u ∂volume.restrict (Set.Icc 0 t), 0 ≤ q s u)
    (idx : Fin msGapModel.n × InertSpecies) :
    2 ≤ msGapModel.speciesPath q t idx := by
  rw [msGapModel.speciesPath_apply, seg_tissueCoord_val]
  have hk_pos := msGapModel.rateSpecies_pos idx.1 idx.2
  have hk_le : msGapModel.rateSpecies idx.1 idx.2 ≤ 2 * Real.log 2 := by
    rw [msGapModel.rateSpecies_def]
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rcases idx with ⟨i, s⟩
    fin_cases i <;> cases s <;> dsimp [msGapModel] <;> norm_num <;> linarith [hl2]
  have hexp_ge : 1 / 2 ≤ Real.exp (-msGapModel.rateSpecies idx.1 idx.2 * t) := by
    have hexp_log : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
    rw [← hexp_log]
    exact Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2, hk_pos])
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..t,
      Real.exp (-msGapModel.rateSpecies idx.1 idx.2 * (t - u)) * q idx.2 u :=
    intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      ((hq_nn idx.2).mono fun u hu => mul_nonneg (Real.exp_pos _).le hu)
  have hp0 : msGapModel.pInitSpecies idx = 4 := rfl
  rw [hp0]
  nlinarith [mul_nonneg hk_pos.le hint_nn]

private lemma msGap_cont_nonneg_eq_zero {f : ℝ → ℝ} (hf_c : ContinuousOn f (Set.Icc 0 (1 / 2)))
    (hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ f t)
    (hint_le : ∫ t in (0 : ℝ)..(1 / 2), f t ≤ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), f t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < f t₀ := lt_of_le_of_ne (hf_nn t₀ ht₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((tendsto_order.1 (hf_c t₀ ht₀).tendsto).1
      (f t₀ / 2) (half_lt_self hpos)))
  let a := max (0 : ℝ) (t₀ - δ / 2)
  let b := min (1 / 2 : ℝ) (t₀ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hab : a < b := max_lt (lt_min (by norm_num) (by linarith [ht₀.1]))
    (lt_min (by linarith [ht₀.2]) (by linarith))
  have hb_hi : b ≤ 1 / 2 := min_le_left _ _
  have hint_all : IntervalIntegrable f volume 0 (1 / 2) :=
    (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hf_c).intervalIntegrable
  have hsub_int : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 / 2 → IntervalIntegrable f volume x y :=
    fun {x y} hx hxy hy => hint_all.mono_set (by
      rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Set.Icc_subset_Icc hx hy)
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha0 fun t ht => hf_nn t ⟨ht.1, ht.2.trans (hab.le.trans hb_hi)⟩
  have h3 : 0 ≤ ∫ t in b..(1 / 2), f t :=
    intervalIntegral.integral_nonneg hb_hi fun t ht =>
      hf_nn t ⟨(ha0.trans hab.le).trans ht.1, ht.2⟩
  have h2 : (b - a) * (f t₀ / 2) ≤ ∫ t in a..b, f t := by
    have hm := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hsub_int ha0 hab.le hb_hi) fun t ht => by
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ha0.trans ht.1, ht.2.trans hb_hi⟩
        have hd : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (0 : ℝ) (t₀ - δ / 2), ht.1],
            by linarith [min_le_right (1 / 2 : ℝ) (t₀ + δ / 2), ht.2]⟩
        exact (hδ hd ht_Icc).le
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hsplit : ∫ t in (0 : ℝ)..(1 / 2), f t =
      (∫ t in (0 : ℝ)..a, f t) + (∫ t in a..b, f t) + ∫ t in b..(1 / 2), f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hsub_int le_rfl (ha0.trans hab.le) hb_hi) (hsub_int (ha0.trans hab.le) hb_hi le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hsub_int le_rfl ha0 (hab.le.trans hb_hi)) (hsub_int ha0 hab.le hb_hi)]
  have hpos_mid : 0 < (b - a) * (f t₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
  linarith

private lemma msGap_pure_strict_gap (p : MultiSpeciesPureProfile msGapModel) :
    msGapRelaxedHalf.totalRisk < p.totalRisk := by
  obtain ⟨hp_hor, hp_z⟩ := msGap_traj_unique p.toDepthTrajectory
  obtain ⟨hq_hor, hq_z⟩ := msGap_traj_unique msGapRelaxedHalf.toDepthTrajectory
  let kFast : ℝ := 2 * Real.log 2
  let kSlow : ℝ := Real.log 2
  have hk_vals : msGapModel.rateSpecies 0 .n2 = kFast ∧ msGapModel.rateSpecies 0 .he = kSlow ∧
      msGapModel.rateSpecies 1 .n2 = kSlow ∧ msGapModel.rateSpecies 1 .he = kFast := by
    simp only [msGapModel.rateSpecies_def, kFast, kSlow]
    refine ⟨by norm_num; ring, by norm_num, by norm_num, by norm_num; ring⟩
  have hqHalf_symm : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      msGapRelaxedHalf.tissueState t 0 = msGapRelaxedHalf.tissueState t 1 := fun t _ => by
    have hdrv : msGapRelaxedHalf.drivingInput .n2 = msGapRelaxedHalf.drivingInput .he := by
      ext u
      rw [MultiSpeciesRelaxedProfile.drivingInput_def, MultiSpeciesRelaxedProfile.drivingInput_def,
        Fintype.sum_bool, Fintype.sum_bool,
        msGapModel.inspiredSpecies_def, msGapModel.inspiredSpecies_def,
        msGapModel.inspiredSpecies_def, msGapModel.inspiredSpecies_def,
        msGapModel.speciesFrac_n2, msGapModel.speciesFrac_n2,
        msGapModel.speciesFrac_he, msGapModel.speciesFrac_he]
      dsimp [msGapRelaxedHalf, msGapModel]; ring
    rw [MultiSpeciesRelaxedProfile.tissueState_def, msGapModel.totalInertPressure_apply_add,
      msGapModel.totalInertPressure_apply_add, MultiSpeciesRelaxedProfile.speciesState_def,
      msGapModel.speciesPath_apply, msGapModel.speciesPath_apply,
      msGapModel.speciesPath_apply, msGapModel.speciesPath_apply,
      hk_vals.1, hk_vals.2.1, hk_vals.2.2.1, hk_vals.2.2.2, hdrv]
    change tissueCoord kFast 4 _ t + tissueCoord kSlow 4 _ t =
      tissueCoord kSlow 4 _ t + tissueCoord kFast 4 _ t
    ring
  have hsum_eq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      p.tissueState t 0 + p.tissueState t 1 =
        msGapRelaxedHalf.tissueState t 0 + msGapRelaxedHalf.tissueState t 1 := fun t ht => by
    have hsum_coord : ∀ (k : ℝ) (u₁ u₂ : ℝ → ℝ),
        IntervalIntegrable u₁ volume 0 t → IntervalIntegrable u₂ volume 0 t →
        tissueCoord k 4 u₁ t + tissueCoord k 4 u₂ t =
          tissueCoord k 8 (fun s => u₁ s + u₂ s) t := fun k u₁ u₂ hi₁ hi₂ => by
      have he_c : ContinuousOn (fun s => Real.exp (-k * (t - s))) (Set.uIcc 0 t) :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      rw [seg_tissueCoord_val, seg_tissueCoord_val, seg_tissueCoord_val,
        show (fun s => Real.exp (-k * (t - s)) * (u₁ s + u₂ s)) =
          fun s => Real.exp (-k * (t - s)) * u₁ s + Real.exp (-k * (t - s)) * u₂ s from
          funext fun _ => mul_add _ _ _,
        intervalIntegral.integral_add (hi₁.continuousOn_mul he_c) (hi₂.continuousOn_mul he_c)]
      ring
    have hsub_t : Set.uIcc 0 t ⊆ Set.uIcc 0 (1 / 2) := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Set.Icc_subset_Icc_right ht.2
    have hip : ∀ s, IntervalIntegrable (p.drivingInput s) volume 0 t := fun s =>
      (hp_hor ▸ p.drivingInput_intervalIntegrable s).mono_set hsub_t
    have hiq : ∀ s, IntervalIntegrable (msGapRelaxedHalf.drivingInput s) volume 0 t := fun s =>
      (hq_hor ▸ msGapRelaxedHalf.drivingInput_intervalIntegrable s).mono_set hsub_t
    let sumP : ℝ → ℝ := fun s => p.drivingInput .n2 s + p.drivingInput .he s
    let sumQ : ℝ → ℝ :=
      fun s => msGapRelaxedHalf.drivingInput .n2 s + msGapRelaxedHalf.drivingInput .he s
    have hp_sum : p.tissueState t 0 + p.tissueState t 1 =
        tissueCoord kFast 8 sumP t + tissueCoord kSlow 8 sumP t := by
      rw [MultiSpeciesPureProfile.tissueState_def, msGapModel.totalInertPressure_apply_add,
        msGapModel.totalInertPressure_apply_add, MultiSpeciesPureProfile.speciesState_def,
        msGapModel.speciesPath_apply, msGapModel.speciesPath_apply,
        msGapModel.speciesPath_apply, msGapModel.speciesPath_apply,
        hk_vals.1, hk_vals.2.1, hk_vals.2.2.1, hk_vals.2.2.2]
      change (tissueCoord kFast 4 _ t + tissueCoord kSlow 4 _ t) +
        (tissueCoord kSlow 4 _ t + tissueCoord kFast 4 _ t) = _
      dsimp only [sumP]
      rw [← hsum_coord kFast _ _ (hip .n2) (hip .he), ← hsum_coord kSlow _ _ (hip .n2) (hip .he)]
      ring
    have hq_sum : msGapRelaxedHalf.tissueState t 0 + msGapRelaxedHalf.tissueState t 1 =
        tissueCoord kFast 8 sumQ t + tissueCoord kSlow 8 sumQ t := by
      rw [MultiSpeciesRelaxedProfile.tissueState_def, msGapModel.totalInertPressure_apply_add,
        msGapModel.totalInertPressure_apply_add, MultiSpeciesRelaxedProfile.speciesState_def,
        msGapModel.speciesPath_apply, msGapModel.speciesPath_apply,
        msGapModel.speciesPath_apply, msGapModel.speciesPath_apply,
        hk_vals.1, hk_vals.2.1, hk_vals.2.2.1, hk_vals.2.2.2]
      change (tissueCoord kFast 4 _ t + tissueCoord kSlow 4 _ t) +
        (tissueCoord kSlow 4 _ t + tissueCoord kFast 4 _ t) = _
      dsimp only [sumQ]
      rw [← hsum_coord kFast _ _ (hiq .n2) (hiq .he), ← hsum_coord kSlow _ _ (hiq .n2) (hiq .he)]
      ring
    have h_in_eq : ∀ s ∈ Set.uIcc 0 t, sumP s = sumQ s := fun s hs => by
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) (1 / 2) := by
        rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
      dsimp only [sumP, sumQ]
      rw [MultiSpeciesPureProfile.drivingInput_def, MultiSpeciesPureProfile.drivingInput_def,
        MultiSpeciesRelaxedProfile.drivingInput_def, MultiSpeciesRelaxedProfile.drivingInput_def,
        Fintype.sum_bool, Fintype.sum_bool, hp_z s hs_Icc, hq_z s hs_Icc]
      simp only [msGapModel.inspiredSpecies_def, msGapModel.speciesFrac_n2,
        msGapModel.speciesFrac_he, seg_ambientPressure_val]
      cases p.g s <;> (dsimp [msGapRelaxedHalf, msGapModel]; ring)
    have htc_eq : ∀ k, tissueCoord k 8 sumP t = tissueCoord k 8 sumQ t := fun k => by
      rw [seg_tissueCoord_val, seg_tissueCoord_val]
      congr 2; exact intervalIntegral.integral_congr fun s hs => by rw [h_in_eq s hs]
    rw [hp_sum, hq_sum, htc_eq kFast, htc_eq kSlow]
  have hp_ge4 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ i : Fin 2,
      4 ≤ p.tissueState t i := fun t ht i => by
    rw [MultiSpeciesPureProfile.tissueState_def, msGapModel.totalInertPressure_apply_add,
      MultiSpeciesPureProfile.speciesState_def]
    have hnn : ∀ s, ∀ᵐ u ∂volume.restrict (Set.Icc 0 t), 0 ≤ p.drivingInput s u := fun s =>
      (ae_restrict_mem measurableSet_Icc).mono fun u hu => by
        rw [MultiSpeciesPureProfile.drivingInput_def]
        exact msGapModel.inspiredSpecies_nonneg s (p.g u)
          (p.hz_range u ⟨hu.1, hu.2.trans (ht.2.trans_eq hp_hor.symm)⟩).1
    have h1 := msGap_species_ge_two ht hnn (i, .n2)
    have h2 := msGap_species_ge_two ht hnn (i, .he)
    linarith
  have hq_ge4 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ i : Fin 2,
      4 ≤ msGapRelaxedHalf.tissueState t i := fun t ht i => by
    rw [MultiSpeciesRelaxedProfile.tissueState_def, msGapModel.totalInertPressure_apply_add,
      MultiSpeciesRelaxedProfile.speciesState_def]
    have hnn : ∀ s, ∀ᵐ u ∂volume.restrict (Set.Icc 0 t),
        0 ≤ msGapRelaxedHalf.drivingInput s u := fun s =>
      (ae_restrict_mem measurableSet_Icc).mono fun u hu => by
        rw [MultiSpeciesRelaxedProfile.drivingInput_def]
        exact Finset.sum_nonneg fun g _ => mul_nonneg (by dsimp [msGapRelaxedHalf]; norm_num)
          (msGapModel.inspiredSpecies_nonneg s g
            (msGapRelaxedHalf.hz_range u ⟨hu.1, hu.2.trans (ht.2.trans_eq hq_hor.symm)⟩).1)
    have h1 := msGap_species_ge_two ht hnn (i, .n2)
    have h2 := msGap_species_ge_two ht hnn (i, .he)
    linarith
  let M : ℝ → ℝ := fun t => 2 + (1 / 2 - t) / 2
  have hM_pos : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < M t ∧ M t ≤ 9 / 4 := fun t ht => by
    dsimp only [M]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hpen_diff : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      msGapModel.runningPenalty (p.z t) (p.tissueState t) -
        msGapModel.runningPenalty (msGapRelaxedHalf.z t) (msGapRelaxedHalf.tissueState t) =
      (p.tissueState t 0 - p.tissueState t 1) ^ 2 / (2 * M t ^ 2) := fun t ht => by
    have hceil : ∀ i : Fin 2, msGapModel.ceiling i (1 / 2 - t) = M t := fun i => by
      rw [seg_ceiling_val, seg_ambientPressure_val]
      fin_cases i <;> (dsimp [M, msGapModel]; ring)
    have hp_ov : ∀ i : Fin 2,
        msGapModel.normOversat i (1 / 2 - t) (p.tissueState t i) =
          (p.tissueState t i - M t) / M t := fun i => by
      rw [seg_normOversat_val, hceil i]
      exact max_eq_right (div_nonneg (by linarith [hp_ge4 t ht i, (hM_pos t ht).2])
        (hM_pos t ht).1.le)
    have hq_ov : ∀ i : Fin 2,
        msGapModel.normOversat i (1 / 2 - t) (msGapRelaxedHalf.tissueState t i) =
          (msGapRelaxedHalf.tissueState t i - M t) / M t := fun i => by
      rw [seg_normOversat_val, hceil i]
      exact max_eq_right (div_nonneg (by linarith [hq_ge4 t ht i, (hM_pos t ht).2])
        (hM_pos t ht).1.le)
    rw [hp_z t ht, hq_z t ht, seg_runningPenalty_val, seg_runningPenalty_val,
      Fin.sum_univ_two, Fin.sum_univ_two, hp_ov 0, hp_ov 1, hq_ov 0, hq_ov 1]
    have hphi_sq : ∀ (i : Fin 2) (x : ℝ), msGapModel.phi i x = x ^ 2 := fun _ _ => rfl
    rw [hphi_sq, hphi_sq, hphi_sq, hphi_sq]
    have hs := hsum_eq t ht; have hsym := hqHalf_symm t ht
    have hq0 : msGapRelaxedHalf.tissueState t 0 = (p.tissueState t 0 + p.tissueState t 1) / 2 := by
      linarith
    have hq1 : msGapRelaxedHalf.tissueState t 1 = (p.tissueState t 0 + p.tissueState t 1) / 2 := by
      linarith
    rw [hq0, hq1]
    have hM_ne := (hM_pos t ht).1.ne'
    field_simp [hM_ne]; ring
  have hrisk_eq : p.totalRisk - msGapRelaxedHalf.totalRisk =
      ∫ t in (0 : ℝ)..(1 / 2), (p.tissueState t 0 - p.tissueState t 1) ^ 2 / (2 * M t ^ 2) := by
    rw [MultiSpeciesPureProfile.totalRisk_def, MultiSpeciesRelaxedProfile.totalRisk_def]
    simp only [add_zero]
    have hip := p.runningPenalty_intervalIntegrable
    have hiq := msGapRelaxedHalf.runningPenalty_intervalIntegrable
    rw [hp_hor] at hip ⊢; rw [hq_hor] at hiq ⊢
    rw [← intervalIntegral.integral_sub hip hiq]
    exact intervalIntegral.integral_congr fun t ht =>
      hpen_diff t (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ ht)
  by_contra hle; push Not at hle
  have hint_le : ∫ t in (0 : ℝ)..(1 / 2),
      (p.tissueState t 0 - p.tissueState t 1) ^ 2 / (2 * M t ^ 2) ≤ 0 := by linarith
  have hts_c : ContinuousOn p.tissueState (Set.Icc 0 (1 / 2)) := by
    have hsp : ContinuousOn p.speciesState (Set.Icc 0 (1 / 2)) := by
      have hsp_eq : p.speciesState = msGapModel.speciesPath p.drivingInput :=
        funext p.speciesState_def
      rw [hsp_eq]
      exact Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸
        msGapModel.speciesPath_continuousOn (fun s => hp_hor ▸ p.drivingInput_intervalIntegrable s)
    rw [show p.tissueState = fun t => msGapModel.totalInertPressure (p.speciesState t) from
      funext p.tissueState_def]
    exact msGapModel.continuous_totalInertPressure.comp_continuousOn hsp
  have hfg_c : ContinuousOn
      (fun t => (p.tissueState t 0 - p.tissueState t 1) ^ 2 / (2 * M t ^ 2))
      (Set.Icc 0 (1 / 2)) := by
    have hc0 : ContinuousOn (fun t => p.tissueState t 0) (Set.Icc 0 (1 / 2)) :=
      (PiLp.continuous_apply 2 _ 0).comp_continuousOn hts_c
    have hc1 : ContinuousOn (fun t => p.tissueState t 1) (Set.Icc 0 (1 / 2)) :=
      (PiLp.continuous_apply 2 _ 1).comp_continuousOn hts_c
    have hM_c : ContinuousOn (fun t => 2 * M t ^ 2) (Set.Icc 0 (1 / 2)) := by
      dsimp only [M]; fun_prop
    exact ((hc0.sub hc1).pow 2).div hM_c fun t ht => by
      have hm := (hM_pos t ht).1; positivity
  have hzero_all := msGap_cont_nonneg_eq_zero hfg_c
    (fun t ht => div_nonneg (sq_nonneg _) (by have := (hM_pos t ht).1; positivity)) hint_le
  have hP0_eq_P1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), p.tissueState t 0 = p.tissueState t 1 :=
    fun t ht => by
      have hz := hzero_all t ht
      have hden : 2 * M t ^ 2 ≠ 0 := by have := (hM_pos t ht).1; positivity
      have hsq : (p.tissueState t 0 - p.tissueState t 1) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hz).resolve_right hden
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  let v : ℝ → ℝ := fun s => p.drivingInput .n2 s - p.drivingInput .he s
  have hv_int : IntervalIntegrable v volume 0 (1 / 2) :=
    (hp_hor ▸ p.drivingInput_intervalIntegrable .n2).sub
      (hp_hor ▸ p.drivingInput_intervalIntegrable .he)
  have hv_abs : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), 1 / 2 ≤ |v s| := fun s hs => by
    dsimp only [v]
    rw [MultiSpeciesPureProfile.drivingInput_def, MultiSpeciesPureProfile.drivingInput_def,
      hp_z s hs, msGapModel.inspiredSpecies_def, msGapModel.inspiredSpecies_def,
      msGapModel.speciesFrac_n2, msGapModel.speciesFrac_he, seg_ambientPressure_val]
    cases p.g s
    · have hv_eq : msGapModel.fN2 false * (msGapModel.pSurf + msGapModel.gamma * (1 / 2 - s) -
          msGapModel.w) - msGapModel.fHe false * (msGapModel.pSurf +
          msGapModel.gamma * (1 / 2 - s) - msGapModel.w) = (1 / 2) * (3 / 2 - s) := by
        dsimp [msGapModel]; ring
      rw [hv_eq, abs_of_pos (by linarith [hs.2])]; linarith [hs.2]
    · have hv_eq : msGapModel.fN2 true * (msGapModel.pSurf + msGapModel.gamma * (1 / 2 - s) -
          msGapModel.w) - msGapModel.fHe true * (msGapModel.pSurf +
          msGapModel.gamma * (1 / 2 - s) - msGapModel.w) = -(1 / 2) * (3 / 2 - s) := by
        dsimp [msGapModel]; ring
      rw [hv_eq, show -(1 / 2 : ℝ) * (3 / 2 - s) = -((1 / 2) * (3 / 2 - s)) by ring, abs_neg,
        abs_of_pos (by linarith [hs.2])]; linarith [hs.2]
  have hy_eq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      tissueCoord kFast 0 v t = tissueCoord kSlow 0 v t := fun t ht => by
    have hsub_t : Set.uIcc 0 t ⊆ Set.uIcc 0 (1 / 2) := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Set.Icc_subset_Icc_right ht.2
    have hip : ∀ s, IntervalIntegrable (p.drivingInput s) volume 0 t := fun s =>
      (hp_hor ▸ p.drivingInput_intervalIntegrable s).mono_set hsub_t
    have hdiff_coord : ∀ k,
        tissueCoord k 4 (p.drivingInput .n2) t - tissueCoord k 4 (p.drivingInput .he) t =
          tissueCoord k 0 v t := fun k => by
      have he_c : ContinuousOn (fun s => Real.exp (-k * (t - s))) (Set.uIcc 0 t) :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      rw [seg_tissueCoord_val, seg_tissueCoord_val, seg_tissueCoord_val, mul_zero, zero_add,
        show (fun s => Real.exp (-k * (t - s)) * v s) =
          fun s => Real.exp (-k * (t - s)) * p.drivingInput .n2 s -
            Real.exp (-k * (t - s)) * p.drivingInput .he s from
          funext fun _ => by dsimp only [v]; ring,
        intervalIntegral.integral_sub ((hip .n2).continuousOn_mul he_c)
          ((hip .he).continuousOn_mul he_c)]
      ring
    have heq01 := hP0_eq_P1 t ht
    rw [MultiSpeciesPureProfile.tissueState_def, msGapModel.totalInertPressure_apply_add,
      msGapModel.totalInertPressure_apply_add, MultiSpeciesPureProfile.speciesState_def,
      msGapModel.speciesPath_apply, msGapModel.speciesPath_apply,
      msGapModel.speciesPath_apply, msGapModel.speciesPath_apply,
      hk_vals.1, hk_vals.2.1, hk_vals.2.2.1, hk_vals.2.2.2] at heq01
    have hlin : (tissueCoord kFast 4 (p.drivingInput .n2) t -
          tissueCoord kFast 4 (p.drivingInput .he) t) -
        (tissueCoord kSlow 4 (p.drivingInput .n2) t -
          tissueCoord kSlow 4 (p.drivingInput .he) t) = 0 := by
      change (tissueCoord kFast 4 _ t + tissueCoord kSlow 4 _ t) =
        (tissueCoord kSlow 4 _ t + tissueCoord kFast 4 _ t) at heq01
      linarith
    rw [hdiff_coord kFast, hdiff_coord kSlow] at hlin
    linarith
  have hv_eq_y : ∀ᵐ t ∂volume.restrict (Set.Icc 0 (1 / 2)),
      v t = tissueCoord kFast 0 v t := by
    have hd1 := ae_hasDerivAt_tissueCoord (k := kFast) (p0 := 0) hv_int
    have hd2 := ae_hasDerivAt_tissueCoord (k := kSlow) (p0 := 0) hv_int
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have h12 : ∀ᵐ t : ℝ, t ≠ 1 / 2 := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hd1, hd2, h0, h12] with t hdt1 hdt2 ht0 ht12 ht_Icc
    have ht_u : t ∈ Set.uIcc 0 (1 / 2) :=
      Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ ht_Icc
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      ⟨lt_of_le_of_ne ht_Icc.1 ht0.symm, lt_of_le_of_ne ht_Icc.2 ht12⟩
    have hd1' := hdt1 ht_u
    have hd2' := (hdt2 ht_u).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds ht_oo.1 ht_oo.2) fun u hu =>
        hy_eq u ⟨hu.1.le, hu.2.le⟩)
    have hdeq : kFast * (v t - tissueCoord kFast 0 v t) =
        kSlow * (v t - tissueCoord kSlow 0 v t) := hd1'.unique hd2'
    rw [← hy_eq t ht_Icc] at hdeq
    have hk_ne : kFast ≠ kSlow := by
      dsimp only [kFast, kSlow]; linarith [Real.log_pos one_lt_two]
    have hdiff0 : (kFast - kSlow) * (v t - tissueCoord kFast 0 v t) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left (sub_ne_zero.mpr hk_ne))
  let yAbs : ℝ → ℝ := fun t => |tissueCoord kFast 0 v t|
  have hy_c : ContinuousOn yAbs (Set.Icc 0 (1 / 2)) :=
    continuous_abs.comp_continuousOn
      (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ continuousOn_tissueCoord hv_int)
  obtain ⟨tMax, htMax, hMax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, by norm_num⟩ hy_c
  let M_y := yAbs tMax
  have hMy_nn : 0 ≤ M_y := abs_nonneg _
  have hkF_pos : 0 < kFast := by
    dsimp only [kFast]; exact mul_pos zero_lt_two (Real.log_pos one_lt_two)
  have hMy_contr : M_y ≤ M_y * (1 - Real.exp (-kFast * tMax)) := by
    change yAbs tMax ≤ M_y * (1 - Real.exp (-kFast * tMax))
    dsimp only [yAbs]
    rw [seg_tissueCoord_val, mul_zero, zero_add, abs_mul, abs_of_pos hkF_pos, ← Real.norm_eq_abs]
    have hbound_int : ‖∫ s in (0 : ℝ)..tMax, Real.exp (-kFast * (tMax - s)) * v s‖ ≤
        ∫ s in (0 : ℝ)..tMax, Real.exp (-kFast * (tMax - s)) * M_y := by
      refine intervalIntegral.norm_integral_le_of_norm_le htMax.1 ?_
        (((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).mul continuous_const).intervalIntegrable 0 tMax)
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv_eq_y] with s hvs hs_oc
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hs_oc.1.le, hs_oc.2.trans htMax.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hvs hs_Icc]
      exact mul_le_mul_of_nonneg_left (hMax hs_Icc) (Real.exp_pos _).le
    have hftc : kFast * ∫ s in (0 : ℝ)..tMax, Real.exp (-kFast * (tMax - s)) * M_y =
        M_y * (1 - Real.exp (-kFast * tMax)) := by
      have hc : Continuous fun s => Real.exp (-kFast * (tMax - s)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => M_y * Real.exp (-kFast * (tMax - s)) / kFast)
        (f' := fun s => Real.exp (-kFast * (tMax - s)) * M_y) (a := 0) (b := tMax)
        (fun s _ => by
          have hd : HasDerivAt (fun x => -kFast * (tMax - x)) kFast s := by
            simpa only [Pi.sub_apply, id_eq] using
              (((hasDerivAt_const s tMax).sub (hasDerivAt_id' s)).const_mul (-kFast)).congr_deriv
                (by ring)
          exact ((hd.exp.const_mul M_y).div_const kFast).congr_deriv
            (by field_simp [hkF_pos.ne']))
        ((hc.mul continuous_const).intervalIntegrable 0 tMax)
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero] at h1
      rw [h1]; field_simp [hkF_pos.ne']
    exact (mul_le_mul_of_nonneg_left hbound_int hkF_pos.le).trans_eq hftc
  have hexp_pos : 0 < Real.exp (-kFast * tMax) := Real.exp_pos _
  have hMy_zero : M_y = 0 := le_antisymm (by nlinarith) hMy_nn
  have hy_zero : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), tissueCoord kFast 0 v t = 0 := fun t ht => by
    have hle : yAbs t ≤ M_y := hMax ht
    rw [hMy_zero] at hle
    exact abs_nonpos_iff.mp hle
  have hbad : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Icc (0 : ℝ) (1 / 2)), False := by
    filter_upwards [hv_eq_y, ae_restrict_mem measurableSet_Icc] with t hvt ht
    have hv0 : v t = 0 := hvt.trans (hy_zero t ht)
    have hge := hv_abs t ht
    rw [hv0, abs_zero] at hge; norm_num at hge
  have hvol0 := ae_iff.mp hbad
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hvol0
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol0
  norm_num at hvol0

/-- **Gas-envelope failure, pure non-attainment, and hard-cap gap (`prop:multi-structure`,
`main.tex:2318–2319`)**: on `msGapModel`,
1. Both gases `false` and `true` are `IsMinInertGas` at every depth `z ∈ [0, zMax]`, while `true`
   has strictly lower nitrogen fraction (`0 < 1/2`) and `false` has strictly lower helium fraction
   (`0 < 1/2`);
2. No admissible pure profile pointwise dominates `msGapRelaxedHalf` in total compartment pressure
   along its depth trajectory;
3. For every `λ > 0`, `msGapRelaxedHalf` is scalar-optimal in the relaxed class, while `(P_λ)` has
   no optimal pure profile (`¬ ∃ p, IsMultiSpeciesScalarOptimal lam p`);
4. At cap `ρ = msGapRelaxedHalf.totalRisk`, `msGapRelaxedHalf` is relaxed-feasible, whereas no
   admissible pure profile satisfies `p.totalRisk ≤ ρ` (zero-slack hard-cap gap). -/
theorem multiSpecies_no_gasEnvelope_and_hardCap_gap :
    (msGapModel.fN2 true < msGapModel.fN2 false ∧
      msGapModel.fHe false < msGapModel.fHe true ∧
      ∀ z ∈ Set.Icc 0 msGapModel.zMax,
        msGapModel.IsMinInertGas z false ∧ msGapModel.IsMinInertGas z true) ∧
    (¬ ∃ p : MultiSpeciesPureProfile msGapModel,
        p.toDepthTrajectory = msGapRelaxedHalf.toDepthTrajectory ∧
        ∀ i : Fin msGapModel.n, ∀ t ∈ Set.Icc 0 msGapRelaxedHalf.horizon,
          p.tissueState t i ≤ msGapRelaxedHalf.tissueState t i) ∧
    (∀ {lam : ℝ}, 0 < lam →
      IsMultiSpeciesRelaxedScalarOptimal lam msGapRelaxedHalf ∧
      ¬ ∃ p : MultiSpeciesPureProfile msGapModel, IsMultiSpeciesScalarOptimal lam p) ∧
    ((∃ q : MultiSpeciesRelaxedProfile msGapModel, q.totalRisk ≤ msGapRelaxedHalf.totalRisk) ∧
      ¬ ∃ p : MultiSpeciesPureProfile msGapModel, p.totalRisk ≤ msGapRelaxedHalf.totalRisk) := by
  have hmin_all : ∀ z ∈ Set.Icc (0 : ℝ) msGapModel.zMax,
      msGapModel.IsMinInertGas z false ∧ msGapModel.IsMinInertGas z true := fun z hz => by
    have hinert : ∀ g : Bool, msGapModel.inertFrac g = 1 / 2 := fun g => by
      rw [seg_inertFrac_val]; cases g <;> (dsimp [msGapModel]; norm_num)
    exact ⟨(msGapModel.isMinInertGas_def z false).mpr
        ⟨msGap_feasible_all hz false, fun g _ => by rw [hinert, hinert]⟩,
      (msGapModel.isMinInertGas_def z true).mpr
        ⟨msGap_feasible_all hz true, fun g _ => by rw [hinert, hinert]⟩⟩
  have hqHalf_min_risk : ∀ q : MultiSpeciesRelaxedProfile msGapModel,
      msGapRelaxedHalf.totalRisk ≤ q.totalRisk := fun q => by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨p, _, hR, _⟩ := exists_piecewiseConstGas_near_relaxed q hε
    have hlt := msGap_pure_strict_gap p
    linarith [(abs_le.mp hR).2]
  refine ⟨⟨by dsimp [msGapModel]; norm_num, by dsimp [msGapModel]; norm_num, hmin_all⟩,
    ?_, fun {lam} hlam => ⟨?_, ?_⟩, ⟨⟨msGapRelaxedHalf, le_rfl⟩, ?_⟩⟩
  · rintro ⟨p, htr, hdom⟩
    have hhor : p.horizon = msGapRelaxedHalf.horizon := congrArg DepthTrajectory.horizon htr
    have hz : p.z = msGapRelaxedHalf.z := congrArg DepthTrajectory.z htr
    have hrun_le : ∫ t in (0 : ℝ)..p.horizon, msGapModel.runningPenalty (p.z t) (p.tissueState t) ≤
        ∫ t in (0 : ℝ)..msGapRelaxedHalf.horizon,
          msGapModel.runningPenalty (msGapRelaxedHalf.z t) (msGapRelaxedHalf.tissueState t) := by
      rw [hhor]
      refine intervalIntegral.integral_mono_on msGapRelaxedHalf.hhorizon
        (hhor ▸ p.runningPenalty_intervalIntegrable)
        msGapRelaxedHalf.runningPenalty_intervalIntegrable fun t ht => ?_
      rw [hz]
      exact msGapModel.runningPenalty_mono_pressure (msGapRelaxedHalf.hz_range t ht).1
        fun i => hdom i t ht
    have hR_le : p.totalRisk ≤ msGapRelaxedHalf.totalRisk := by
      rw [MultiSpeciesPureProfile.totalRisk_def, MultiSpeciesRelaxedProfile.totalRisk_def]
      simpa only [add_zero] using hrun_le
    exact (msGap_pure_strict_gap p).not_ge hR_le
  · rw [isMultiSpeciesRelaxedScalarOptimal_iff]
    intro q
    rw [MultiSpeciesRelaxedProfile.scalarCost_def, MultiSpeciesRelaxedProfile.scalarCost_def,
      (msGap_traj_unique msGapRelaxedHalf.toDepthTrajectory).1,
      (msGap_traj_unique q.toDepthTrajectory).1]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hqHalf_min_risk q) hlam.le) _
  · rintro ⟨p, hp_opt⟩
    have hgap : 0 < p.totalRisk - msGapRelaxedHalf.totalRisk :=
      sub_pos.mpr (msGap_pure_strict_gap p)
    obtain ⟨p', _, hR', _⟩ := exists_piecewiseConstGas_near_relaxed msGapRelaxedHalf
      (half_pos hgap)
    have hp'_lt : p'.totalRisk < p.totalRisk := by linarith [(abs_le.mp hR').2]
    have hJ_lt : p'.scalarCost lam < p.scalarCost lam := by
      rw [MultiSpeciesPureProfile.scalarCost_def, MultiSpeciesPureProfile.scalarCost_def,
        (msGap_traj_unique p'.toDepthTrajectory).1, (msGap_traj_unique p.toDepthTrajectory).1]
      nlinarith
    exact hJ_lt.not_ge (isMultiSpeciesScalarOptimal_iff.mp hp_opt p')
  · rintro ⟨p, hp_le⟩
    exact (msGap_pure_strict_gap p).not_ge hp_le

end GasEnvelopeCounterexample

end Papers.arxiv_2510_17551
