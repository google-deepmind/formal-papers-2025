module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lazaros Kanellopoulos, "Some continuity
   estimates for ruin probability and other ruin-related quantities", arXiv:2511.12218,
   https://arxiv.org/abs/2511.12218. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Renewal.CramerLundberg
public import PaperLib.Probability.Renewal.IntegratedTail.Basic
public import TauCeti.Probability.Cdf

import PaperLib.Probability.Renewal.PollaczekKhinchine.Ruin
import PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Weighted Norms, Renewal Contraction, and Weighted Ruin Moments

This module formalizes Section 2 and the analytic/probabilistic renewal-operator foundations of
Section 3.1 of Lazaros Kanellopoulos, *"Some continuity estimates for ruin probability and other
ruin-related quantities"* (`arXiv:2511.12218v1`), under standard Lean axioms:

1. **Maximal aggregate loss, relative security loading, and Pollaczek–Khinchine bridge**:
   `maxAggregateLoss`, `relativeSecurityLoading`, almost-sure identification of ultimate strict ruin
   with `{ω | u < maxAggregateLoss c N X ω}` (`strictRuinProb_eq_prob_maxAggregateLoss`), and the
   equilibrium-convolution series in terms of relative security loading
   (`strictRuinProb_eq_tsum_relativeSecurityLoading`).
2. **Weighted norms, weighted integral distance, Kantorovich distance, and tail moments**:
   `weightedSupNorm`, `weightedDist`, `kantorovichDist`, `weightedTailMoment`, and
   `ruinWeightedMoment`, together with metric properties, survival-tail rewrites, Tonelli moment
   identities (`integrableOn_weightedTail`, `weightedTailMoment_eq_moment`,
   `weightedTailMoment_zero`, `weightedTailMoment_one`), and monotonicity.
3. **Renewal operator, contractivity, and weighted ruin moments**:
   the classical survival-tail renewal equation (`strictRuinProb_eq_renewal`), the renewal operator
   `ruinRenewalOp` and fixed-point property (`ruinRenewalOp_strictRuinProb`), weighted
   integrability invariance (`integrableOn_weighted_ruinRenewalOp`), contraction estimate
   (`weightedDist_ruinRenewalOp_le`), finiteness and upper bound of `ruinWeightedMoment`
   (`integrableOn_ruinWeightedMoment`, `ruinWeightedMoment_le`), and the exact Pollaczek–Khinchine
   mean loss formulas (`ruinWeightedMoment_zero`,
   `ruinWeightedMoment_zero_eq_div_relativeSecurityLoading`).

## Main declarations

* `Papers.«arxiv-2511.12218».maxAggregateLoss`,
  `Papers.«arxiv-2511.12218».relativeSecurityLoading`,
  `Papers.«arxiv-2511.12218».strictRuinProb_eq_prob_maxAggregateLoss`,
  `Papers.«arxiv-2511.12218».strictRuinProb_eq_tsum_relativeSecurityLoading`.
* `Papers.«arxiv-2511.12218».weightedSupNorm`,
  `Papers.«arxiv-2511.12218».weightedDist`,
  `Papers.«arxiv-2511.12218».kantorovichDist`,
  `Papers.«arxiv-2511.12218».weightedTailMoment`,
  `Papers.«arxiv-2511.12218».integrableOn_weightedTail`,
  `Papers.«arxiv-2511.12218».weightedTailMoment_eq_moment`,
  `Papers.«arxiv-2511.12218».weightedTailMoment_zero`,
  `Papers.«arxiv-2511.12218».weightedTailMoment_one`,
  `Papers.«arxiv-2511.12218».ruinWeightedMoment`.
* `Papers.«arxiv-2511.12218».strictRuinProb_eq_renewal`,
  `Papers.«arxiv-2511.12218».ruinRenewalOp`,
  `Papers.«arxiv-2511.12218».ruinRenewalOp_strictRuinProb`,
  `Papers.«arxiv-2511.12218».integrableOn_weighted_ruinRenewalOp`,
  `Papers.«arxiv-2511.12218».weightedDist_ruinRenewalOp_le`,
  `Papers.«arxiv-2511.12218».integrableOn_ruinWeightedMoment`,
  `Papers.«arxiv-2511.12218».ruinWeightedMoment_le`,
  `Papers.«arxiv-2511.12218».ruinWeightedMoment_zero`,
  `Papers.«arxiv-2511.12218».ruinWeightedMoment_zero_eq_div_relativeSecurityLoading`.

## Source correspondence

* Section 2, eqs. (1)–(5) (lines 72–105):
  `ProbabilityTheory.riskReserve`, `ProbabilityTheory.strictRuinProb`,
  `ProbabilityTheory.claimLoadRatio`, `maxAggregateLoss`, `relativeSecurityLoading`,
  `strictRuinProb_eq_prob_maxAggregateLoss`, `strictRuinProb_eq_tsum_relativeSecurityLoading`.
* Section 3.1, eq. (6) and lines 110–122, 174–187:
  `weightedSupNorm`, `weightedDist`, `kantorovichDist`, `weightedDist_cdf_eq_survival`,
  `weightedDist_zero_cdf_eq_kantorovichDist`, `kantorovichDist_eq_survival`,
  `weightedTailMoment`, `integrableOn_weightedTail`, `weightedTailMoment_eq_moment`,
  `weightedTailMoment_zero`, `weightedTailMoment_one`, `ruinWeightedMoment`.
* Section 3.1, eqs. (8)–(10) (lines 140–171, 255):
  `strictRuinProb_eq_renewal`, `ruinRenewalOp`, `ruinRenewalOp_strictRuinProb`,
  `integrableOn_weighted_ruinRenewalOp`, `weightedDist_ruinRenewalOp_le`,
  `integrableOn_ruinWeightedMoment`, `ruinWeightedMoment_le`, `ruinWeightedMoment_zero`,
  `ruinWeightedMoment_zero_eq_div_relativeSecurityLoading`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory.Measure
open scoped ENNReal Topology

namespace Papers.arxiv_2511_12218

/-! ### Section 2: Maximal aggregate loss, relative security loading, and Pollaczek–Khinchine -/

section Preliminaries

/-- Maximal aggregate loss `L(ω) = sup_{t ≥ 0} (∑_{i < N(t, ω)} X_i(ω) - c * t)`. -/
def maxAggregateLoss {Ω : Type*} (c : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  sSup ((fun t : ℝ ↦ (∑ i ∈ Finset.range (N t ω), X i ω) - c * t) '' Set.Ici 0)

/-- Function-level unfolding of `maxAggregateLoss`. -/
theorem maxAggregateLoss_def {Ω : Type*} (c : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    maxAggregateLoss c N X = fun ω ↦
      sSup ((fun t : ℝ ↦ (∑ i ∈ Finset.range (N t ω), X i ω) - c * t) '' Set.Ici 0) := (rfl)

/-- Pointwise evaluation of `maxAggregateLoss`. -/
@[simp, grind =]
theorem maxAggregateLoss_apply {Ω : Type*} (c : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    maxAggregateLoss c N X ω =
      sSup ((fun t : ℝ ↦ (∑ i ∈ Finset.range (N t ω), X i ω) - c * t) '' Set.Ici 0) := (rfl)

/-- Relative security loading `θ = (c - λ * ∫ x ∂μ_X) / (λ * ∫ x ∂μ_X)`. -/
def relativeSecurityLoading (lam : ℝ) (μX : Measure ℝ) (c : ℝ) : ℝ :=
  (c - lam * ∫ x, x ∂μX) / (lam * ∫ x, x ∂μX)

/-- Function-level unfolding of `relativeSecurityLoading`. -/
theorem relativeSecurityLoading_def (lam : ℝ) (μX : Measure ℝ) :
    relativeSecurityLoading lam μX = fun c ↦ (c - lam * ∫ x, x ∂μX) / (lam * ∫ x, x ∂μX) := (rfl)

/-- Pointwise evaluation of `relativeSecurityLoading`. -/
@[simp, grind =]
theorem relativeSecurityLoading_apply (lam : ℝ) (μX : Measure ℝ) (c : ℝ) :
    relativeSecurityLoading lam μX c = (c - lam * ∫ x, x ∂μX) / (lam * ∫ x, x ∂μX) := (rfl)

/-- Positivity of `relativeSecurityLoading` is equivalent to `claimLoadRatio lam μX c < 1`. -/
theorem relativeSecurityLoading_pos_iff {lam c : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) :
    0 < relativeSecurityLoading lam μX c ↔ claimLoadRatio lam μX c < 1 := by
  rw [relativeSecurityLoading_apply, claimLoadRatio_apply,
    div_pos_iff_of_pos_right (mul_pos hlam h_pos), div_lt_one hc, sub_pos]

/-- Algebraic identity `1 / (1 + θ) = claimLoadRatio lam μX c`. -/
theorem one_div_one_add_relativeSecurityLoading {lam c : ℝ} {μX : Measure ℝ}
    (hlam : lam ≠ 0) (hm : (∫ x, x ∂μX) ≠ 0) (hc : c ≠ 0) :
    1 / (1 + relativeSecurityLoading lam μX c) = claimLoadRatio lam μX c := by
  rw [relativeSecurityLoading_apply, claimLoadRatio_apply]
  have hprod : lam * ∫ x, x ∂μX ≠ 0 := mul_ne_zero hlam hm
  field_simp [hprod, hc]; ring

/-- Algebraic identity `θ / (1 + θ) = 1 - claimLoadRatio lam μX c`. -/
theorem div_one_add_relativeSecurityLoading {lam c : ℝ} {μX : Measure ℝ}
    (hlam : lam ≠ 0) (hm : (∫ x, x ∂μX) ≠ 0) (hc : c ≠ 0) :
    relativeSecurityLoading lam μX c / (1 + relativeSecurityLoading lam μX c) =
      1 - claimLoadRatio lam μX c := by
  rw [relativeSecurityLoading_apply, claimLoadRatio_apply]
  have hprod : lam * ∫ x, x ∂μX ≠ 0 := mul_ne_zero hlam hm
  field_simp [hprod, hc]; ring

/-- Under net profit `claimLoadRatio lam μX c < 1`, ultimate strict ruin equals
`P.real {ω | u < maxAggregateLoss c N X ω}`. -/
theorem strictRuinProb_eq_prob_maxAggregateLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ}
    {lam c : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_int : Integrable (fun x : ℝ ↦ |x|) μX) (hc : 0 < c)
    (h_net : claimLoadRatio lam μX c < 1) (u : ℝ) :
    strictRuinProb P u c N X = P.real {ω | u < maxAggregateLoss c N X ω} := by
  let _ : IsProbabilityMeasure μX := (hX_law 0).isProbabilityMeasure_iff.mp inferInstance
  obtain ⟨hΦ_meas, hΦ_map⟩ := map_pairSeq_eq_ruinStepMeasure hlam hT_meas hΔ_indep hΔ_law
    hX_meas hX_indep hX_law h_indep
  let Φ : Ω → ℕ → ℝ × ℝ := fun ω k ↦ (T_arr (k + 1) ω - T_arr k ω, X k ω)
  have h_ae : strictRuinEvent u c N X =ᵐ[P] {ω | u < maxAggregateLoss c N X ω} := by
    filter_upwards [ae_arrival_ruinStepWalk_eq (U := X) 0 c hlam h0 hΔ_indep hΔ_law hN,
      ae_of_ae_map hΦ_meas.aemeasurable
        (hΦ_map.symm ▸ ae_tendsto_ruinStepWalk_atBot h_int hlam hc h_net)] with
      ω ⟨_, h_unb, hR0_arr⟩ h_bot
    obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atBot.mp h_bot 0
    let B_fin := ((Finset.range (N₀ + 1)).image (ruinStepWalk c (Φ ω))).max' (by simp)
    have h_walk_le : ∀ n : ℕ, ruinStepWalk c (Φ ω) n ≤ max B_fin 0 := fun n ↦ by
      rcases le_or_gt n N₀ with hn | hn
      · exact (Finset.le_max' _ _ (Finset.mem_image.mpr
          ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)).trans (le_max_left _ 0)
      · exact (hN₀ n hn.le).trans (le_max_right _ _)
    let S : Set ℝ := (fun t : ℝ ↦ (∑ i ∈ Finset.range (N t ω), X i ω) - c * t) '' Set.Ici 0
    have hS_bdd : BddAbove S := ⟨max B_fin 0, by
      rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
      obtain ⟨K, hK⟩ := (tendsto_atTop.mp h_unb (t + 1)).exists_forall_of_atTop
      have hbdd_k : BddAbove {k : ℕ | T_arr k ω ≤ t} :=
        ⟨K, fun k (hk : T_arr k ω ≤ t) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩
      obtain ⟨n, _, h_arr_le⟩ := exists_arrival_le_riskReserve (u := 0) (U := X)
        (fun s ↦ hN s ω) (h0 ω) hc.le ht (Or.inl hbdd_k)
      have h_arr_eq := hR0_arr n
      simp only [riskReserve_apply, zero_add, zero_sub] at h_arr_le h_arr_eq
      linarith [h_walk_le n]⟩
    simp only [mem_strictRuinEvent_iff, maxAggregateLoss_apply]
    change (∃ t ≥ 0, riskReserve u c N X t ω < 0) ↔ u < sSup S
    rw [lt_csSup_iff hS_bdd (Set.nonempty_Ici.image _)]
    simp only [S, mem_image, mem_Ici, exists_exists_and_eq_and, riskReserve_apply]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith
  rw [strictRuinProb_apply, measureReal_congr h_ae]

/-- Pollaczek–Khinchine representation of ultimate strict ruin in terms of
`relativeSecurityLoading`. -/
theorem strictRuinProb_eq_tsum_relativeSecurityLoading {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ}
    {X : ℕ → Ω → ℝ} {lam c : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (h_net : claimLoadRatio lam μX c < 1)
    {u : ℝ} (hu : 0 ≤ u) :
    let θ := relativeSecurityLoading lam μX c
    strictRuinProb P u c N X = P.real {ω | u < maxAggregateLoss c N X ω} ∧
      strictRuinProb P u c N X = ∑' n : ℕ, (θ / (1 + θ)) * (1 / (1 + θ)) ^ (n + 1) *
        ((integratedTailMeasure μX).convolutionPower (n + 1)).real (Set.Ioi u) := by
  refine ⟨strictRuinProb_eq_prob_maxAggregateLoss hlam hT_meas h0 hΔ_indep hΔ_law hN
    hX_meas hX_indep hX_law h_indep h_int hc h_net u, ?_⟩
  rw [strictRuinProb_eq_tsum_convolutionPower_Ioi hlam hT_meas h0 hΔ_indep hΔ_law hN
      hX_meas hX_indep hX_law h_indep h_supp h_int h_pos hc h_net hu,
    ← div_one_add_relativeSecurityLoading hlam.ne' h_pos.ne' hc.ne',
    ← one_div_one_add_relativeSecurityLoading hlam.ne' h_pos.ne' hc.ne', ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

end Preliminaries

/-! ### Section 3.1: Weighted norms, distances, Kantorovich metric, and tail moments -/

section WeightedMetricsAndMoments

/-- Weighted supremum norm `‖h‖_γ = sup_{x ≥ 0} (1 + x)^γ |h(x)|` on `[0, ∞)`. -/
def weightedSupNorm (γ : ℝ) (h : ℝ → ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ (1 + x) ^ γ * |h x|) '' Set.Ici 0)

/-- Function-level unfolding of `weightedSupNorm`. -/
theorem weightedSupNorm_def (γ : ℝ) :
    weightedSupNorm γ = fun h ↦ sSup ((fun x : ℝ ↦ (1 + x) ^ γ * |h x|) '' Set.Ici 0) := (rfl)

/-- Pointwise evaluation of `weightedSupNorm`. -/
@[simp, grind =]
theorem weightedSupNorm_apply (γ : ℝ) (h : ℝ → ℝ) :
    weightedSupNorm γ h = sSup ((fun x : ℝ ↦ (1 + x) ^ γ * |h x|) '' Set.Ici 0) := (rfl)

/-- Nonnegativity of `weightedSupNorm γ h`. -/
theorem weightedSupNorm_nonneg (γ : ℝ) (h : ℝ → ℝ) : 0 ≤ weightedSupNorm γ h := by
  rw [weightedSupNorm_apply]
  refine Real.sSup_nonneg fun _ ⟨_, hx, hy⟩ ↦ ?_
  rw [← hy]
  exact mul_nonneg (Real.rpow_nonneg (by linarith [Set.mem_Ici.mp hx]) γ) (abs_nonneg _)

/-- Weighted integral distance `ν_γ(x, y) = ∫_{t > 0} (1 + t)^γ |x(t) - y(t)| dt`. -/
def weightedDist (γ : ℝ) (x y : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * |x t - y t|

/-- Function-level unfolding of `weightedDist`. -/
theorem weightedDist_def (γ : ℝ) :
    weightedDist γ = fun x y ↦ ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * |x t - y t| := (rfl)

/-- Pointwise evaluation of `weightedDist`. -/
@[simp, grind =]
theorem weightedDist_apply (γ : ℝ) (x y : ℝ → ℝ) :
    weightedDist γ x y = ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * |x t - y t| := (rfl)

/-- Self-distance vanishes: `weightedDist γ x x = 0`. -/
theorem weightedDist_self (γ : ℝ) (x : ℝ → ℝ) : weightedDist γ x x = 0 := by
  simp [weightedDist_apply]

/-- Symmetry of `weightedDist`. -/
theorem weightedDist_comm (γ : ℝ) (x y : ℝ → ℝ) : weightedDist γ x y = weightedDist γ y x := by
  simp_rw [weightedDist_apply, abs_sub_comm]

/-- Nonnegativity of `weightedDist γ x y`. -/
theorem weightedDist_nonneg (γ : ℝ) (x y : ℝ → ℝ) : 0 ≤ weightedDist γ x y :=
  setIntegral_nonneg measurableSet_Ioi fun _ (ht : 0 < _) ↦
    mul_nonneg (Real.rpow_nonneg (by linarith) γ) (abs_nonneg _)

/-- Triangle inequality for `weightedDist` on weighted-integrable differences with
a.e. strongly measurable weighted difference `t ↦ (1 + t) ^ γ * |x t - z t|`. -/
theorem weightedDist_triangle {γ : ℝ} {x y z : ℝ → ℝ}
    (hxz_meas : AEStronglyMeasurable
      (fun t ↦ (1 + t) ^ γ * |x t - z t|) (volume.restrict (Set.Ioi 0)))
    (hxy : IntegrableOn (fun t ↦ (1 + t) ^ γ * |x t - y t|) (Set.Ioi 0))
    (hyz : IntegrableOn (fun t ↦ (1 + t) ^ γ * |y t - z t|) (Set.Ioi 0)) :
    weightedDist γ x z ≤ weightedDist γ x y + weightedDist γ y z := by
  have hxz : IntegrableOn (fun t ↦ (1 + t) ^ γ * |x t - z t|) (Set.Ioi 0) := by
    refine Integrable.mono (hxy.add hyz) hxz_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have ht0 : 0 ≤ (1 + t) ^ γ := Real.rpow_nonneg (by linarith) γ
    rw [Real.norm_of_nonneg (mul_nonneg ht0 (abs_nonneg _)), Pi.add_apply,
      Real.norm_of_nonneg (add_nonneg (mul_nonneg ht0 (abs_nonneg _))
        (mul_nonneg ht0 (abs_nonneg _)))]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le (x t) (y t) (z t)) ht0).trans_eq
      (mul_add _ _ _)
  rw [weightedDist_apply, weightedDist_apply, weightedDist_apply, ← integral_add hxy hyz]
  refine setIntegral_mono_on hxz (hxy.add hyz) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  exact (mul_le_mul_of_nonneg_left (abs_sub_le (x t) (y t) (z t))
    (Real.rpow_nonneg (by linarith) γ)).trans_eq (mul_add _ _ _)

/-- Kantorovich distance `∫_{t > 0} |cdf μ₁ t - cdf μ₂ t| dt` on `(0, ∞)`. -/
def kantorovichDist (μ₁ μ₂ : Measure ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), |cdf μ₁ t - cdf μ₂ t|

/-- Function-level unfolding of `kantorovichDist`. -/
theorem kantorovichDist_def :
    kantorovichDist = fun μ₁ μ₂ ↦ ∫ t in Set.Ioi (0 : ℝ), |cdf μ₁ t - cdf μ₂ t| := (rfl)

/-- Pointwise evaluation of `kantorovichDist`. -/
@[simp, grind =]
theorem kantorovichDist_apply (μ₁ μ₂ : Measure ℝ) :
    kantorovichDist μ₁ μ₂ = ∫ t in Set.Ioi (0 : ℝ), |cdf μ₁ t - cdf μ₂ t| := (rfl)

/-- Weighted CDF distance coincides with weighted survival-tail distance. -/
theorem weightedDist_cdf_eq_survival (γ : ℝ) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    weightedDist γ (cdf μ₁) (cdf μ₂) =
      weightedDist γ (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) := by
  simp_rw [weightedDist_apply, Measure.measureReal_Ioi_eq_one_sub_cdf, sub_sub_sub_cancel_left,
    abs_sub_comm]

/-- At `γ = 0`, `weightedDist 0 (cdf μ₁) (cdf μ₂) = kantorovichDist μ₁ μ₂`. -/
theorem weightedDist_zero_cdf_eq_kantorovichDist (μ₁ μ₂ : Measure ℝ) :
    weightedDist 0 (cdf μ₁) (cdf μ₂) = kantorovichDist μ₁ μ₂ := by
  simp [weightedDist_apply, kantorovichDist_apply]

/-- Survival-tail integral representation of `kantorovichDist`. -/
theorem kantorovichDist_eq_survival (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    kantorovichDist μ₁ μ₂ =
      ∫ t in Set.Ioi (0 : ℝ), |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)| := by
  rw [← weightedDist_zero_cdf_eq_kantorovichDist, weightedDist_cdf_eq_survival]
  simp [weightedDist_apply]

/-- Weighted survival-tail moment `M^X_γ = ∫_{t > 0} (1 + t)^γ μ_X((t, ∞)) dt`. -/
def weightedTailMoment (γ : ℝ) (μX : Measure ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * μX.real (Set.Ioi t)

/-- Function-level unfolding of `weightedTailMoment`. -/
theorem weightedTailMoment_def (γ : ℝ) :
    weightedTailMoment γ = fun μX ↦ ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * μX.real (Set.Ioi t) :=
  (rfl)

/-- Pointwise evaluation of `weightedTailMoment`. -/
@[simp, grind =]
theorem weightedTailMoment_apply (γ : ℝ) (μX : Measure ℝ) :
    weightedTailMoment γ μX = ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * μX.real (Set.Ioi t) := (rfl)

/-- Nonnegativity of `weightedTailMoment γ μX`. -/
theorem weightedTailMoment_nonneg (γ : ℝ) (μX : Measure ℝ) : 0 ≤ weightedTailMoment γ μX :=
  setIntegral_nonneg measurableSet_Ioi fun _ (ht : 0 < _) ↦
    mul_nonneg (Real.rpow_nonneg (by linarith) γ) measureReal_nonneg

private lemma measurable_measureReal_Ioi (μ : Measure ℝ) :
    Measurable fun t : ℝ ↦ μ.real (Set.Ioi t) :=
  (Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ioi_subset_Ioi h)).ennreal_toReal

private lemma integrable_abs_rpow_of_le {μ : Measure ℝ} [IsFiniteMeasure μ] {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : Integrable (fun x : ℝ ↦ |x| ^ q) μ) :
    Integrable (fun x : ℝ ↦ |x| ^ p) μ := by
  refine (hq.add (integrable_const 1)).mono'
    (measurable_id.norm.pow_const p).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖|x| ^ p‖ ≤ |x| ^ q + 1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
  rcases le_or_gt |x| 1 with hx1 | hx1
  · have h1 : |x| ^ p ≤ 1 := by
      rcases eq_or_lt_of_le hp with rfl | hp_pos
      · simp
      · exact (Real.rpow_le_rpow (abs_nonneg x) hx1 hp_pos.le).trans_eq (Real.one_rpow p)
    linarith [Real.rpow_nonneg (abs_nonneg x) q]
  · linarith [Real.rpow_le_rpow_of_exponent_le hx1.le hpq]

private lemma integrable_abs_of_abs_rpow {μ : Measure ℝ} [IsFiniteMeasure μ] {q : ℝ} (hq1 : 1 ≤ q)
    (hq : Integrable (fun x : ℝ ↦ |x| ^ q) μ) : Integrable (fun x : ℝ ↦ |x|) μ := by
  simpa only [Real.rpow_one] using integrable_abs_rpow_of_le zero_le_one hq1 hq

private lemma max_add_one_rpow_le {x p : ℝ} (hp : 0 ≤ p) :
    (max x 0 + 1) ^ p ≤ 2 ^ p * (|x| ^ p + 1) := by
  have h1 : max x 0 + 1 ≤ 2 * max |x| 1 := by
    have : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
    linarith [le_max_left |x| 1, le_max_right |x| 1]
  have h2 := (Real.rpow_le_rpow (by positivity) h1 hp).trans_eq
    (Real.mul_rpow zero_le_two (zero_le_one.trans (le_max_right _ _)))
  have h3 : (max |x| 1) ^ p ≤ |x| ^ p + 1 := by
    rcases le_total |x| 1 with hx | hx
    · rw [max_eq_right hx, Real.one_rpow]; linarith [Real.rpow_nonneg (abs_nonneg x) p]
    · rw [max_eq_left hx]; linarith
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two p))

private lemma integrable_max_add_one_rpow_sub_div {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ}
    (hγ : 0 ≤ γ) (hint : Integrable (fun x : ℝ ↦ |x| ^ (γ + 1)) μ) :
    Integrable (fun x : ℝ ↦ ((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1)) μ := by
  refine (((hint.add (integrable_const 1)).const_mul (2 ^ (γ + 1))).div_const (γ + 1)).mono'
    ((((((measurable_id.max measurable_const).add_const 1).pow_const (γ + 1)).sub
      measurable_const).div_const (γ + 1)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hge1 : 1 ≤ (max x 0 + 1) ^ (γ + 1) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow zero_le_one (by linarith [le_max_right x 0]) (by linarith)
  rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hge1) (by linarith))]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ zero_le_one).trans (max_add_one_rpow_le (by linarith))) (by linarith)

private lemma setIntegral_Ioo_one_add_rpow {γ x : ℝ} (hγ : -1 < γ) (hx : 0 ≤ x) :
    (∫ t in Set.Ioo (0 : ℝ) x, (1 + t) ^ γ) = ((x + 1) ^ (γ + 1) - 1) / (γ + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ γ) 1, add_zero, add_comm 1 x,
    integral_rpow (Or.inl hγ), Real.one_rpow]

private lemma lintegral_Ioi_weighted_tail_eq {γ : ℝ} (hγ : 0 ≤ γ) (μX : Measure ℝ)
    [IsFiniteMeasure μX] :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ γ * μX.real (Set.Ioi t))) =
      ∫⁻ x, ENNReal.ofReal (((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1)) ∂μX := by
  let ν_pos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ≥0∞ := fun t x ↦ if t < x then ENNReal.ofReal ((1 + t) ^ γ) else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((measurable_const.add measurable_fst).pow_const γ).ennreal_ofReal) measurable_const
  have hswap := lintegral_lintegral_swap hF_meas.aemeasurable (μ := ν_pos) (ν := μX)
  have hlhs : (∫⁻ t, ∫⁻ x, F t x ∂μX ∂ν_pos) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ γ * μX.real (Set.Ioi t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [show (fun x ↦ F t x) = (Set.Ioi t).indicator fun _ ↦ ENNReal.ofReal ((1 + t) ^ γ) by
        ext x; simp [F, Set.indicator],
      lintegral_indicator measurableSet_Ioi, setLIntegral_const,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) γ), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μX _)]
  have hrhs : (∫⁻ x, ∫⁻ t, F t x ∂ν_pos ∂μX) =
      ∫⁻ x, ENNReal.ofReal (((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1)) ∂μX := by
    refine lintegral_congr fun x ↦ ?_
    rcases le_or_gt x 0 with hx | hx
    · have h0 : ∀ t ∈ Set.Ioi (0 : ℝ), F t x = 0 := fun t (ht : 0 < t) ↦
        ite_eq_right (not_lt.mpr (hx.trans ht.le))
      rw [(setLIntegral_congr_fun measurableSet_Ioi h0).trans lintegral_zero,
        max_eq_right hx, zero_add, Real.one_rpow, sub_self, zero_div, ENNReal.ofReal_zero]
    · have h_int_on : IntegrableOn (fun s : ℝ ↦ (1 + s) ^ γ) (Set.Ioo 0 x) :=
        (((Real.continuous_rpow_const hγ).comp
          (continuous_const.add continuous_id)).intervalIntegrable 0 x).1.mono_set
          Set.Ioo_subset_Ioc_self
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioo 0 x).indicator
            fun s ↦ ENNReal.ofReal ((1 + s) ^ γ)) (fun t (ht : 0 < t) ↦ by
            by_cases htx : t < x
            · rw [Set.indicator_of_mem (s := Set.Ioo 0 x) ⟨ht, htx⟩]; simp [F, htx]
            · rw [Set.indicator_of_notMem (s := Set.Ioo 0 x) fun h ↦ htx h.2]; simp [F, htx]),
        setLIntegral_indicator measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
        ← ofReal_integral_eq_lintegral_ofReal h_int_on
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
            Real.rpow_nonneg (by linarith [hs.1]) γ),
        setIntegral_Ioo_one_add_rpow (by linarith) hx.le, max_eq_left hx.le]
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- Weighted survival tail `t ↦ (1 + t)^γ * μX.real (Set.Ioi t)` is integrable on `(0, ∞)` under
finite `(γ + 1)`-th moment. -/
theorem integrableOn_weightedTail {γ : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX] (hγ : 0 ≤ γ)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (γ + 1)) μX) :
    IntegrableOn (fun t ↦ (1 + t) ^ γ * μX.real (Set.Ioi t)) (Set.Ioi 0) volume := by
  refine ⟨(((measurable_const.add measurable_id).pow_const γ).mul
    (measurable_measureReal_Ioi μX)).aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · rw [lintegral_Ioi_weighted_tail_eq hγ μX,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_max_add_one_rpow_sub_div hγ hint)]
    · exact ENNReal.ofReal_lt_top
    · exact ae_of_all _ fun x ↦ div_nonneg (sub_nonneg.mpr <| by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow zero_le_one (by linarith [le_max_right x 0]) (by linarith))
        (by linarith)
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) γ) measureReal_nonneg

private lemma weightedTailMoment_eq_integral_max {γ : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (hγ : 0 ≤ γ) (hint : Integrable (fun x : ℝ ↦ |x| ^ (γ + 1)) μX) :
    weightedTailMoment γ μX = ∫ x, ((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1) ∂μX := by
  have h_nn_t : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
      fun t : ℝ ↦ (1 + t) ^ γ * μX.real (Set.Ioi t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) γ) measureReal_nonneg
  have h_nn_x : 0 ≤ᵐ[μX] fun x : ℝ ↦ ((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1) :=
    ae_of_all _ fun x ↦ div_nonneg (sub_nonneg.mpr <| by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow zero_le_one (by linarith [le_max_right x 0]) (by linarith)) (by linarith)
  have h_ofReal := (ofReal_integral_eq_lintegral_ofReal (integrableOn_weightedTail hγ hint)
    h_nn_t).trans ((lintegral_Ioi_weighted_tail_eq hγ μX).trans
      (ofReal_integral_eq_lintegral_ofReal (integrable_max_add_one_rpow_sub_div hγ hint)
        h_nn_x).symm)
  rw [← ENNReal.toReal_ofReal (weightedTailMoment_nonneg γ μX), weightedTailMoment_apply,
    h_ofReal, ENNReal.toReal_ofReal (integral_nonneg_of_ae h_nn_x)]

/-- Tonelli identity `weightedTailMoment γ μX = ((∫ x, (x + 1) ^ (γ + 1) ∂μX) - 1) / (γ + 1)`. -/
theorem weightedTailMoment_eq_moment {γ : ℝ} {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (hγ : 0 ≤ γ)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (γ + 1)) μX) :
    weightedTailMoment γ μX = ((∫ x, (x + 1) ^ (γ + 1) ∂μX) - 1) / (γ + 1) := by
  have h_ae_nn : ∀ᵐ x ∂μX, 0 ≤ x := by simpa [ae_iff, Set.Iio_def] using h_supp
  have h_rpow_int : Integrable (fun x : ℝ ↦ (x + 1) ^ (γ + 1)) μX :=
    ((((integrable_max_add_one_rpow_sub_div hγ hint).mul_const (γ + 1)).add
      (integrable_const 1)).congr <| h_ae_nn.mono fun x hx ↦ by
        change (((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1)) * (γ + 1) + 1 = (x + 1) ^ (γ + 1)
        rw [max_eq_left hx, div_mul_cancel₀ _ (by linarith : γ + 1 ≠ 0), sub_add_cancel])
  rw [weightedTailMoment_eq_integral_max hγ hint, integral_div,
    integral_congr_ae (g := fun x ↦ (x + 1) ^ (γ + 1) - 1)
      (h_ae_nn.mono fun x hx ↦ by dsimp only; rw [max_eq_left hx]),
    integral_sub h_rpow_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
    mul_one]

/-- At `γ = 0`, `weightedTailMoment 0 μX = ∫ x, x ∂μX`. -/
theorem weightedTailMoment_zero {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μX) :
    weightedTailMoment 0 μX = ∫ x, x ∂μX := by
  simpa only [weightedTailMoment_apply, Real.rpow_zero, one_mul] using
    setIntegral_Ioi_zero_measureReal_Ioi h_supp hint

/-- At `γ = 1`, `weightedTailMoment 1 μX = (∫ x, x ∂μX) + (∫ x, x ^ 2 ∂μX) / 2`. -/
theorem weightedTailMoment_one {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ x ^ 2) μX) :
    weightedTailMoment 1 μX = (∫ x, x ∂μX) + (∫ x, x ^ 2 ∂μX) / 2 := by
  have hint_rpow2 : Integrable (fun x : ℝ ↦ |x| ^ ((1 : ℝ) + 1)) μX :=
    hint.congr (ae_of_all _ fun x ↦ by norm_num [sq_abs])
  have hint_id : Integrable (fun x : ℝ ↦ x) μX :=
    (integrable_norm_iff aestronglyMeasurable_id).mp
      (by simpa [Real.norm_eq_abs] using integrable_abs_of_abs_rpow (by norm_num) hint_rpow2)
  rw [weightedTailMoment_eq_moment h_supp zero_le_one hint_rpow2]
  have h2x_int : Integrable (fun x : ℝ ↦ 2 * x) μX := hint_id.const_mul 2
  have h_sum1_int : Integrable (fun x : ℝ ↦ x ^ 2 + 2 * x) μX :=
    (hint.add h2x_int).congr (ae_of_all _ fun _ ↦ rfl)
  rw [integral_congr_ae (g := fun x ↦ (x ^ 2 + 2 * x) + 1) (ae_of_all _ fun x ↦ by
        dsimp only; rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring),
    integral_add h_sum1_int (integrable_const 1), integral_add hint h2x_int,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-- Monotonicity of `weightedTailMoment` in `γ`. -/
theorem weightedTailMoment_mono {γ₁ γ₂ : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (hγ₁ : 0 ≤ γ₁) (h₁₂ : γ₁ ≤ γ₂) (hint : Integrable (fun x : ℝ ↦ |x| ^ (γ₂ + 1)) μX) :
    weightedTailMoment γ₁ μX ≤ weightedTailMoment γ₂ μX :=
  setIntegral_mono_on
    (integrableOn_weightedTail hγ₁ (integrable_abs_rpow_of_le (by linarith) (by linarith) hint))
    (integrableOn_weightedTail (hγ₁.trans h₁₂) hint) measurableSet_Ioi fun _ (ht : 0 < _) ↦
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) h₁₂)
        measureReal_nonneg

/-- First moment `∫ x, x ∂μX` is bounded above by `weightedTailMoment γ μX` for `0 ≤ γ`. -/
theorem integral_le_weightedTailMoment {γ : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (hγ : 0 ≤ γ)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (γ + 1)) μX) :
    (∫ x, x ∂μX) ≤ weightedTailMoment γ μX := by
  rw [← weightedTailMoment_zero h_supp (integrable_abs_of_abs_rpow (by linarith) hint)]
  exact weightedTailMoment_mono le_rfl hγ hint

/-- Weighted ruin moment `M^L_γ = ∫_{t > 0} (1 + t)^γ ψ(t) dt`. -/
def ruinWeightedMoment {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (c : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * strictRuinProb P t c N X

/-- Function-level unfolding of `ruinWeightedMoment`. -/
theorem ruinWeightedMoment_def {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (c : ℝ)
    (N : ℝ → Ω → ℕ) :
    ruinWeightedMoment γ P c N =
      fun X ↦ ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * strictRuinProb P t c N X := (rfl)

/-- Pointwise evaluation of `ruinWeightedMoment`. -/
@[simp, grind =]
theorem ruinWeightedMoment_apply {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (c : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    ruinWeightedMoment γ P c N X =
      ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * strictRuinProb P t c N X := (rfl)

/-- Nonnegativity of `ruinWeightedMoment γ P c N X`. -/
theorem ruinWeightedMoment_nonneg {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω)
    (c : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    0 ≤ ruinWeightedMoment γ P c N X :=
  setIntegral_nonneg measurableSet_Ioi fun _ (ht : 0 < _) ↦
    mul_nonneg (Real.rpow_nonneg (by linarith) γ) (by rw [strictRuinProb_apply]; positivity)

end WeightedMetricsAndMoments


end Papers.arxiv_2511_12218
