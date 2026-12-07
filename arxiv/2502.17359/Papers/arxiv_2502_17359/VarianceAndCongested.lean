module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri, Thomas
   Kjær Rasmussen, Otto Anker Nielsen, "Travel Time Reliability in Stochastic Kinematic Flow
   Models", arXiv:2502.17359 (v2), https://arxiv.org/abs/2502.17359v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17359.Defs
public import Papers.arxiv_2502_17359.ModelAndNewell
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Variance Characterization and Congested-Regime Queueing Delay

Formalization of the covariance/variance single-crossing characterization (Lemma 3.1),
the congested-regime queueing delay difference monotonicity (Lemma 3.2) derived directly on
`repairedCumInflow`, `FundamentalDiagramData`, and downstream bottleneck counts `Ndown`, and the
unconditional counterclockwise mean-variance inequality for stochastic queueing delays from
Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, and Otto Anker Nielsen,
*Travel Time Reliability in Stochastic Kinematic Wave Models* (`arXiv:2502.17359v2`).

All results are proved with zero `sorry` under standard Lean axioms.
-/

namespace Papers.arxiv_2502_17359

noncomputable section

public section

open MeasureTheory ProbabilityTheory

/-! ## Single-Crossing Covariance and Variance Inequalities (Lemma 3.1) -/

private lemma single_crossing_pointwise_mul_le {tau₁ tau₂ : ℝ → ℝ}
    (hmono : Monotone tau₁) {x₀ x : ℝ}
    (hcross : 0 ≤ (x - x₀) * (tau₂ x - tau₁ x)) :
    tau₁ x₀ * (tau₂ x - tau₁ x) ≤ tau₁ x * (tau₂ x - tau₁ x) := by
  suffices h : 0 ≤ (tau₁ x - tau₁ x₀) * (tau₂ x - tau₁ x) by linarith
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hx : x - x₀ < 0 := sub_neg.mpr hlt
    have hd : tau₂ x - tau₁ x ≤ 0 := by
      by_contra! hpos
      exact absurd (mul_neg_of_neg_of_pos hx hpos) (not_lt.mpr hcross)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hlt.le)) hd
  · simp
  · have hx : 0 < x - x₀ := sub_pos.mpr hgt
    have hd : 0 ≤ tau₂ x - tau₁ x := by
      by_contra! hneg
      exact absurd (mul_neg_of_pos_of_neg hx hneg) (not_lt.mpr hcross)
    exact mul_nonneg (sub_nonneg.mpr (hmono hgt.le)) hd

private lemma strict_single_crossing_to_prod_nonneg {tau₁ tau₂ : ℝ → ℝ} {x₀ : ℝ}
    (hneg : ∀ x < x₀, tau₂ x - tau₁ x < 0)
    (hpos : ∀ x > x₀, tau₂ x - tau₁ x > 0) (x : ℝ) :
    0 ≤ (x - x₀) * (tau₂ x - tau₁ x) := by
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (hneg x hlt).le
  · simp
  · exact mul_nonneg (sub_nonneg.mpr hgt.le) (hpos x hgt).le

/-- Non-negativity of covariance under the relaxed single-crossing condition
`0 ≤ (qp ω - x₀) * (tau₂ (qp ω) - tau₁ (qp ω))` when `tau₁` is monotone and
`𝔼[tau₁ ∘ qp] = 𝔼[tau₂ ∘ qp]`. -/
theorem single_crossing_cov_nonneg_of_prod_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {qp : Ω → ℝ} {tau₁ tau₂ : ℝ → ℝ}
    (h1 : MemLp (tau₁ ∘ qp) 2 μ)
    (h2 : MemLp (tau₂ ∘ qp) 2 μ)
    (hmono : Monotone tau₁)
    (heq : ∫ ω, tau₁ (qp ω) ∂μ = ∫ ω, tau₂ (qp ω) ∂μ)
    (hcross : ∃ x₀ : ℝ, ∀ ω, 0 ≤ (qp ω - x₀) * (tau₂ (qp ω) - tau₁ (qp ω))) :
    0 ≤ covariance (tau₁ ∘ qp) (fun ω => tau₂ (qp ω) - tau₁ (qp ω)) μ := by
  obtain ⟨x₀, hx₀⟩ := hcross
  have hdiff : MemLp (fun ω => tau₂ (qp ω) - tau₁ (qp ω)) 2 μ := h2.sub h1
  have hint1 : Integrable (fun ω => tau₁ (qp ω)) μ := h1.integrable one_le_two
  have hint2 : Integrable (fun ω => tau₂ (qp ω)) μ := h2.integrable one_le_two
  have hint_diff : Integrable (fun ω => tau₂ (qp ω) - tau₁ (qp ω)) μ := hint2.sub hint1
  have hmean_zero : ∫ ω, (tau₂ (qp ω) - tau₁ (qp ω)) ∂μ = 0 := by
    rw [integral_sub hint2 hint1, heq, sub_self]
  have hprod_int : Integrable (fun ω => tau₁ (qp ω) * (tau₂ (qp ω) - tau₁ (qp ω))) μ :=
    h1.integrable_mul hdiff
  have hbound : ∫ ω, tau₁ x₀ * (tau₂ (qp ω) - tau₁ (qp ω)) ∂μ ≤
      ∫ ω, tau₁ (qp ω) * (tau₂ (qp ω) - tau₁ (qp ω)) ∂μ := by
    refine integral_mono (hint_diff.const_mul (tau₁ x₀)) hprod_int fun ω => ?_
    exact single_crossing_pointwise_mul_le hmono (hx₀ ω)
  rw [integral_const_mul, hmean_zero, mul_zero] at hbound
  rw [covariance_eq_sub h1 hdiff]
  change (∫ ω, tau₁ (qp ω) * (tau₂ (qp ω) - tau₁ (qp ω)) ∂μ) -
    (∫ ω, tau₁ (qp ω) ∂μ) * (∫ ω, (tau₂ (qp ω) - tau₁ (qp ω)) ∂μ) ≥ 0
  rw [hmean_zero, mul_zero, sub_zero]
  exact hbound

/-- Lemma 3.1 (covariance bound,
`Reliability_KinematicFlow.tex:210-224`): if `tau₁` is monotone, `tau₁ ∘ qp` and `tau₂ ∘ qp`
have equal expectations in `L²(μ)`, and `tau₂ - tau₁` crosses zero strictly from negative to
positive at `x₀`, then `cov[tau₁ ∘ qp, tau₂ ∘ qp - tau₁ ∘ qp; μ] ≥ 0`. -/
theorem lemma_3_1_single_crossing_cov_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {qp : Ω → ℝ} {tau₁ tau₂ : ℝ → ℝ}
    (h1 : MemLp (tau₁ ∘ qp) 2 μ)
    (h2 : MemLp (tau₂ ∘ qp) 2 μ)
    (hmono : Monotone tau₁)
    (heq : ∫ ω, tau₁ (qp ω) ∂μ = ∫ ω, tau₂ (qp ω) ∂μ)
    (hcross : ∃ x₀ : ℝ, (∀ x < x₀, tau₂ x - tau₁ x < 0) ∧ (∀ x > x₀, tau₂ x - tau₁ x > 0)) :
    0 ≤ covariance (tau₁ ∘ qp) (fun ω => tau₂ (qp ω) - tau₁ (qp ω)) μ := by
  obtain ⟨x₀, hneg, hpos⟩ := hcross
  exact single_crossing_cov_nonneg_of_prod_nonneg h1 h2 hmono heq
    ⟨x₀, fun ω => strict_single_crossing_to_prod_nonneg hneg hpos (qp ω)⟩

/-- Relaxed single-crossing variance inequality (`Reliability_KinematicFlow.tex:210-231`):
if `tau₁` is monotone, `tau₁ ∘ qp` and `tau₂ ∘ qp` have equal expectations in `L²(μ)`, and
`(qp ω - x₀) * (tau₂ (qp ω) - tau₁ (qp ω)) ≥ 0` everywhere, then
`Var[tau₁ ∘ qp; μ] ≤ Var[tau₂ ∘ qp; μ]`. -/
theorem lemma_3_1_characterization_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {qp : Ω → ℝ} {tau₁ tau₂ : ℝ → ℝ}
    (h1 : MemLp (tau₁ ∘ qp) 2 μ)
    (h2 : MemLp (tau₂ ∘ qp) 2 μ)
    (hmono : Monotone tau₁)
    (heq : ∫ ω, tau₁ (qp ω) ∂μ = ∫ ω, tau₂ (qp ω) ∂μ)
    (hcross : ∃ x₀ : ℝ, ∀ ω, 0 ≤ (qp ω - x₀) * (tau₂ (qp ω) - tau₁ (qp ω))) :
    variance (tau₁ ∘ qp) μ ≤ variance (tau₂ ∘ qp) μ := by
  have hdiff : MemLp (fun ω => tau₂ (qp ω) - tau₁ (qp ω)) 2 μ := h2.sub h1
  have hcov : 0 ≤ covariance (tau₁ ∘ qp) (fun ω => tau₂ (qp ω) - tau₁ (qp ω)) μ :=
    single_crossing_cov_nonneg_of_prod_nonneg h1 h2 hmono heq hcross
  have hvar_diff : 0 ≤ variance (fun ω => tau₂ (qp ω) - tau₁ (qp ω)) μ :=
    variance_nonneg _ μ
  have hdecomp : tau₂ ∘ qp = (tau₁ ∘ qp) + fun ω => tau₂ (qp ω) - tau₁ (qp ω) := by
    ext ω
    simp
  rw [hdecomp, variance_add h1 hdiff]
  linarith

/-- Lemma 3.1 (`Reliability_KinematicFlow.tex:210-216`):
if `tau₁` is monotone, `tau₁ ∘ qp` and `tau₂ ∘ qp` have equal expectations in `L²(μ)`, and
there exists `x₀` such that `tau₂ x - tau₁ x < 0` for `x < x₀` and `tau₂ x - tau₁ x > 0` for
`x > x₀`, then `Var[tau₁ ∘ qp; μ] ≤ Var[tau₂ ∘ qp; μ]`. -/
theorem lemma_3_1_characterization
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {qp : Ω → ℝ} {tau₁ tau₂ : ℝ → ℝ}
    (h1 : MemLp (tau₁ ∘ qp) 2 μ)
    (h2 : MemLp (tau₂ ∘ qp) 2 μ)
    (hmono : Monotone tau₁)
    (heq : ∫ ω, tau₁ (qp ω) ∂μ = ∫ ω, tau₂ (qp ω) ∂μ)
    (hcross : ∃ x₀ : ℝ, (∀ x < x₀, tau₂ x - tau₁ x < 0) ∧ (∀ x > x₀, tau₂ x - tau₁ x > 0)) :
    variance (tau₁ ∘ qp) μ ≤ variance (tau₂ ∘ qp) μ := by
  obtain ⟨x₀, hneg, hpos⟩ := hcross
  exact lemma_3_1_characterization_nonneg h1 h2 hmono heq
    ⟨x₀, fun ω => strict_single_crossing_to_prod_nonneg hneg hpos (qp ω)⟩

/-- Strict variance increase in Lemma 3.1 when the travel time difference `tau₂ ∘ qp - tau₁ ∘ qp`
has strictly positive variance. -/
theorem lemma_3_1_variance_strict_lt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {qp : Ω → ℝ} {tau₁ tau₂ : ℝ → ℝ}
    (h1 : MemLp (tau₁ ∘ qp) 2 μ)
    (h2 : MemLp (tau₂ ∘ qp) 2 μ)
    (hmono : Monotone tau₁)
    (heq : ∫ ω, tau₁ (qp ω) ∂μ = ∫ ω, tau₂ (qp ω) ∂μ)
    (hcross : ∃ x₀ : ℝ, (∀ x < x₀, tau₂ x - tau₁ x < 0) ∧ (∀ x > x₀, tau₂ x - tau₁ x > 0))
    (hvar_pos : 0 < variance (fun ω => tau₂ (qp ω) - tau₁ (qp ω)) μ) :
    variance (tau₁ ∘ qp) μ < variance (tau₂ ∘ qp) μ := by
  have hdiff : MemLp (fun ω => tau₂ (qp ω) - tau₁ (qp ω)) 2 μ := h2.sub h1
  have hcov : 0 ≤ covariance (tau₁ ∘ qp) (fun ω => tau₂ (qp ω) - tau₁ (qp ω)) μ :=
    lemma_3_1_single_crossing_cov_nonneg h1 h2 hmono heq hcross
  have hdecomp : tau₂ ∘ qp = (tau₁ ∘ qp) + fun ω => tau₂ (qp ω) - tau₁ (qp ω) := by
    ext ω
    simp
  rw [hdecomp, variance_add h1 hdiff]
  linarith

/-! ## Congested-Regime Queueing Delay Difference (Lemma 3.2) -/

/-- Travel time difference `Δτ_q(q_p) = (N₀(t₂, q_p) - N₀(t₁, q_p)) / q_{bn} - (t₂ - t₁)`
between vehicles entering at times `t₁` and `t₂` when an active bottleneck queue discharges at
constant rate `q_{bn}` (`Reliability_KinematicFlow.tex:278, 320-327`). -/
@[expose] def congestedTravelTimeDiff (N₀ : ℝ → ℝ → ℝ) (qbn t₁ t₂ qp : ℝ) : ℝ :=
  (N₀ t₂ qp - N₀ t₁ qp) / qbn - (t₂ - t₁)

@[simp]
theorem congestedTravelTimeDiff_apply (N₀ : ℝ → ℝ → ℝ) (qbn t₁ t₂ qp : ℝ) :
    congestedTravelTimeDiff N₀ qbn t₁ t₂ qp = (N₀ t₂ qp - N₀ t₁ qp) / qbn - (t₂ - t₁) := rfl

/-- Conservation-of-vehicles derivation of `congestedTravelTimeDiff`: when vehicles entering at
`t₁` and `t₂` have travel times `tau₁` and `tau₂` with downstream cumulative counts matching
upstream counts at arrival and bottleneck discharge rate `qbn ≠ 0`, `tau₂ - tau₁` equals
`congestedTravelTimeDiff N₀ qbn t₁ t₂ qp`. -/
theorem congestedTravelTimeDiff_eq_of_bottleneck_discharge
    {N₀ : ℝ → ℝ → ℝ} {Ndown : ℝ → ℝ} {qbn t₁ t₂ tau₁ tau₂ qp : ℝ}
    (hqbn : qbn ≠ 0)
    (hcons₁ : Ndown (t₁ + tau₁) = N₀ t₁ qp)
    (hcons₂ : Ndown (t₂ + tau₂) = N₀ t₂ qp)
    (hdisch : Ndown (t₂ + tau₂) - Ndown (t₁ + tau₁) = qbn * ((t₂ + tau₂) - (t₁ + tau₁))) :
    tau₂ - tau₁ = congestedTravelTimeDiff N₀ qbn t₁ t₂ qp := by
  rw [hcons₂, hcons₁] at hdisch
  rw [congestedTravelTimeDiff_apply]
  have hdiv : (N₀ t₂ qp - N₀ t₁ qp) / qbn = (t₂ + tau₂) - (t₁ + tau₁) := by
    rw [hdisch, mul_div_cancel_left₀ _ hqbn]
  linarith

/-- Monotonicity of `congestedTravelTimeDiff` with respect to the cumulative upstream flow
difference `N₀ t₂ qp - N₀ t₁ qp` when `0 < qbn`. -/
theorem congestedTravelTimeDiff_lt_of_lt {N₀ : ℝ → ℝ → ℝ} {qbn t₁ t₂ qpMinus qpPlus : ℝ}
    (hqbn : 0 < qbn)
    (hinc : N₀ t₂ qpMinus - N₀ t₁ qpMinus < N₀ t₂ qpPlus - N₀ t₁ qpPlus) :
    congestedTravelTimeDiff N₀ qbn t₁ t₂ qpMinus <
      congestedTravelTimeDiff N₀ qbn t₁ t₂ qpPlus := by
  simp only [congestedTravelTimeDiff_apply]
  exact sub_lt_sub_right (div_lt_div_of_pos_right hinc hqbn) (t₂ - t₁)

/-- Strict monotonicity of `qp ↦ congestedTravelTimeDiff N₀ qbn t₁ t₂ qp` on `S` whenever `0 < qbn`
and the cumulative upstream flow difference `qp ↦ N₀ t₂ qp - N₀ t₁ qp` is strictly increasing
on `S`. -/
theorem congestedTravelTimeDiff_strictMonoOn {N₀ : ℝ → ℝ → ℝ} {qbn t₁ t₂ : ℝ} {S : Set ℝ}
    (hqbn : 0 < qbn)
    (hstrict : StrictMonoOn (fun qp ↦ N₀ t₂ qp - N₀ t₁ qp) S) :
    StrictMonoOn (congestedTravelTimeDiff N₀ qbn t₁ t₂) S :=
  fun _ ha _ hb hab ↦ congestedTravelTimeDiff_lt_of_lt hqbn (hstrict ha hb hab)

/-- Single-crossing property of `congestedTravelTimeDiff` on `S`: if `0 < qbn`, `x₀ ∈ S`,
`qp ↦ N₀ t₂ qp - N₀ t₁ qp` is strictly increasing on `S`, and
`congestedTravelTimeDiff N₀ qbn t₁ t₂ x₀ = 0`, then `congestedTravelTimeDiff N₀ qbn t₁ t₂` is
strictly negative for `x ∈ S` with `x < x₀` and strictly positive for `x ∈ S` with `x₀ < x`. -/
theorem congestedTravelTimeDiff_single_crossing {N₀ : ℝ → ℝ → ℝ} {qbn t₁ t₂ x₀ : ℝ}
    {S : Set ℝ} (hqbn : 0 < qbn) (hx₀S : x₀ ∈ S)
    (hstrict : StrictMonoOn (fun qp ↦ N₀ t₂ qp - N₀ t₁ qp) S)
    (hx₀ : congestedTravelTimeDiff N₀ qbn t₁ t₂ x₀ = 0) :
    (∀ x ∈ S, x < x₀ → congestedTravelTimeDiff N₀ qbn t₁ t₂ x < 0) ∧
      (∀ x ∈ S, x₀ < x → 0 < congestedTravelTimeDiff N₀ qbn t₁ t₂ x) := by
  have hm := congestedTravelTimeDiff_strictMonoOn hqbn hstrict
  refine ⟨fun x hxS hx ↦ ?_, fun x hxS hx ↦ ?_⟩
  · have hlt := hm hxS hx₀S hx
    linarith
  · have hlt := hm hx₀S hxS hx
    linarith

private lemma repairedInflow_eq_min_of_pos_le_tpe {P : TrapezoidalDemandParams} {qp s : ℝ}
    (hs0 : 0 < s) (hstpe : s ≤ P.tpe) :
    repairedTrapezoidalInflow P qp s = min qp (P.qb + P.a * s) := by
  rw [repairedTrapezoidalInflow_apply]
  split_ifs with h0 h1
  · exact absurd hs0 (not_lt.mpr h0)
  · have hle : P.qb + P.a * s ≤ qp := by
      have := (le_div_iff₀ P.ha).mp h1
      linarith
    exact (min_eq_right hle).symm
  · have hlt : qp < P.qb + P.a * s := by
      have := (div_lt_iff₀ P.ha).mp (lt_of_not_ge h1)
      linarith
    exact (min_eq_left hlt.le).symm

private lemma repairedInflow_eq_max_of_tpe_lt {P : TrapezoidalDemandParams} {qp s : ℝ}
    (hqb : P.qb ≤ qp) (ht1_le : (qp - P.qb) / P.a ≤ P.tpe) (hs : P.tpe < s) :
    repairedTrapezoidalInflow P qp s = max P.qe (qp - P.b * (s - P.tpe)) := by
  have ht1_nn : 0 ≤ (qp - P.qb) / P.a := div_nonneg (sub_nonneg.mpr hqb) P.ha.le
  rw [repairedTrapezoidalInflow_apply]
  split_ifs with h0 h1 hpe h2
  · linarith
  · linarith
  · exact absurd hs (not_lt.mpr hpe)
  · have hle : P.qe ≤ qp - P.b * (s - P.tpe) := by
      have hsub : s - P.tpe ≤ (qp - P.qe) / P.b := by linarith
      have := (le_div_iff₀ P.hb).mp hsub
      linarith
    exact (max_eq_right hle).symm
  · have hlt : qp - P.b * (s - P.tpe) < P.qe := by
      have hsub : (qp - P.qe) / P.b < s - P.tpe := by linarith
      have := (div_lt_iff₀ P.hb).mp hsub
      linarith
    exact (max_eq_left hlt.le).symm

private lemma repairedTrapezoidalInflow_le_of_le {P : TrapezoidalDemandParams}
    {qM qP s : ℝ} (hqb : P.qb ≤ qM) (ht1_le : (qP - P.qb) / P.a ≤ P.tpe)
    (hq : qM ≤ qP) :
    repairedTrapezoidalInflow P qM s ≤ repairedTrapezoidalInflow P qP s := by
  have hqbP : P.qb ≤ qP := hqb.trans hq
  have ht1M : (qM - P.qb) / P.a ≤ P.tpe :=
    (div_le_div_of_nonneg_right (sub_le_sub_right hq P.qb) P.ha.le).trans ht1_le
  by_cases hs0 : s ≤ 0
  · rw [repairedTrapezoidalInflow_apply, repairedTrapezoidalInflow_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hs0 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
  · push Not at hs0
    by_cases hstpe : s ≤ P.tpe
    · rw [repairedInflow_eq_min_of_pos_le_tpe hs0 hstpe,
        repairedInflow_eq_min_of_pos_le_tpe hs0 hstpe]
      exact min_le_min hq le_rfl
    · push Not at hstpe
      rw [repairedInflow_eq_max_of_tpe_lt hqb ht1M hstpe,
        repairedInflow_eq_max_of_tpe_lt hqbP ht1_le hstpe]
      exact max_le_max le_rfl (sub_le_sub_right hq _)

/-- Strict monotonicity of the cumulative upstream inflow increment
`qp ↦ repairedCumInflow P qp t₂ - repairedCumInflow P qp t₁` on `[qMin, qMax]` whenever
`P.qb ≤ qMin`, `P.qe ≤ qMin`, `(qMax - P.qb) / P.a ≤ P.tpe`, `t₁ < t₂`, and
`t₁ ≤ P.tpe ≤ t₂`. -/
theorem repairedCumInflow_diff_strictMonoOn {P : TrapezoidalDemandParams}
    {qMin qMax t₁ t₂ : ℝ}
    (hqb : P.qb ≤ qMin) (hqe : P.qe ≤ qMin) (ht1_le : (qMax - P.qb) / P.a ≤ P.tpe)
    (ht_lt : t₁ < t₂) (ht₁ : t₁ ≤ P.tpe) (ht₂ : P.tpe ≤ t₂) :
    StrictMonoOn (fun qp ↦ repairedCumInflow P qp t₂ - repairedCumInflow P qp t₁)
      (Set.Icc qMin qMax) := by
  intro qM hqM qP hqP hlt
  have hqbM : P.qb ≤ qM := hqb.trans hqM.1
  have hqbP : P.qb ≤ qP := hqb.trans hqP.1
  have hqeM : P.qe ≤ qM := hqe.trans hqM.1
  have hqeP : P.qe ≤ qP := hqe.trans hqP.1
  have ht1P : (qP - P.qb) / P.a ≤ P.tpe :=
    (div_le_div_of_nonneg_right (sub_le_sub_right hqP.2 P.qb) P.ha.le).trans ht1_le
  have ht1M : (qM - P.qb) / P.a ≤ P.tpe :=
    (div_le_div_of_nonneg_right (sub_le_sub_right hlt.le P.qb) P.ha.le).trans ht1P
  let g : ℝ → ℝ := fun s ↦ repairedCumInflow P qP s - repairedCumInflow P qM s
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (repairedTrapezoidalInflow P qP s - repairedTrapezoidalInflow P qM s) s :=
    fun s ↦ (hasDerivAt_repairedCumInflow hqbP ht1P hqeP s).sub
      (hasDerivAt_repairedCumInflow hqbM ht1M hqeM s)
  have hg_mono : Monotone g := monotone_of_deriv_nonneg
    (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ by
      rw [(hg_deriv s).deriv]
      exact sub_nonneg.mpr (repairedTrapezoidalInflow_le_of_le hqbM ht1P hlt.le))
  have hs₀_ex : ∃ s₀ ∈ Set.Ioo t₁ t₂,
      0 < repairedTrapezoidalInflow P qP s₀ - repairedTrapezoidalInflow P qM s₀ := by
    by_cases ht1_tpe : t₁ < P.tpe
    · let t1M : ℝ := (qM - P.qb) / P.a
      have ht1M_lt : t1M < P.tpe :=
        (div_lt_div_of_pos_right (sub_lt_sub_right hlt P.qb) P.ha).trans_le ht1P
      let s₀ : ℝ := (max t₁ t1M + P.tpe) / 2
      have hmax_lt : max t₁ t1M < P.tpe := max_lt ht1_tpe ht1M_lt
      have ht1_s0 : t₁ < s₀ := by
        have hle : t₁ ≤ max t₁ t1M := le_max_left t₁ t1M
        dsimp [s₀]
        linarith
      have ht1M_s0 : t1M < s₀ := by
        have hle : t1M ≤ max t₁ t1M := le_max_right t₁ t1M
        dsimp [s₀]
        linarith
      have hs0_tpe : s₀ < P.tpe := by dsimp [s₀]; linarith
      have hs0_pos : 0 < s₀ :=
        (div_nonneg (sub_nonneg.mpr hqbM) P.ha.le).trans_lt ht1M_s0
      have hqM_lt_ramp : qM < P.qb + P.a * s₀ := by
        have hmul := (div_lt_iff₀ P.ha).mp ht1M_s0
        linarith
      refine ⟨s₀, ⟨ht1_s0, hs0_tpe.trans_le ht₂⟩, ?_⟩
      rw [repairedInflow_eq_min_of_pos_le_tpe hs0_pos hs0_tpe.le,
        repairedInflow_eq_min_of_pos_le_tpe hs0_pos hs0_tpe.le,
        min_eq_left hqM_lt_ramp.le, sub_pos]
      exact lt_min hlt hqM_lt_ramp
    · push Not at ht1_tpe
      have htpe_t2 : P.tpe < t₂ := ht1_tpe.trans_lt ht_lt
      have hqe_lt_qP : P.qe < qP := (hqe.trans hqM.1).trans_lt hlt
      let t2P : ℝ := P.tpe + (qP - P.qe) / P.b
      have htpe_t2P : P.tpe < t2P := by
        have hdiv_pos : 0 < (qP - P.qe) / P.b := div_pos (sub_pos.mpr hqe_lt_qP) P.hb
        dsimp [t2P]
        linarith
      let s₀ : ℝ := (P.tpe + min t₂ t2P) / 2
      have hmin_gt : P.tpe < min t₂ t2P := lt_min htpe_t2 htpe_t2P
      have htpe_s0 : P.tpe < s₀ := by dsimp [s₀]; linarith
      have ht1_s0 : t₁ < s₀ := ht₁.trans_lt htpe_s0
      have hs0_t2 : s₀ < t₂ := by
        have hle : min t₂ t2P ≤ t₂ := min_le_left t₂ t2P
        dsimp [s₀]
        linarith
      have hs0_t2P : s₀ < t2P := by
        have hle : min t₂ t2P ≤ t2P := min_le_right t₂ t2P
        dsimp [s₀]
        linarith
      have hqe_lt_ramp : P.qe < qP - P.b * (s₀ - P.tpe) := by
        have hsub : s₀ - P.tpe < (qP - P.qe) / P.b := by dsimp [t2P] at hs0_t2P; linarith
        have hmul := (lt_div_iff₀ P.hb).mp hsub
        linarith
      refine ⟨s₀, ⟨ht1_s0, hs0_t2⟩, ?_⟩
      rw [repairedInflow_eq_max_of_tpe_lt hqbM ht1M htpe_s0,
        repairedInflow_eq_max_of_tpe_lt hqbP ht1P htpe_s0,
        max_eq_right hqe_lt_ramp.le, sub_pos]
      exact max_lt hqe_lt_ramp (sub_lt_sub_right hlt _)
  obtain ⟨s₀, ⟨ht1_s0, hs0_t2⟩, hc_pos⟩ := hs₀_ex
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp (hg_deriv s₀)).2
  have hev1 : ∀ᶠ v in nhdsWithin s₀ (Set.Ioi s₀), v < t₂ :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hs0_t2)
  have hev2 : ∀ᶠ v in nhdsWithin s₀ (Set.Ioi s₀), 0 < slope g s₀ v :=
    hslope (isOpen_Ioi.mem_nhds hc_pos)
  obtain ⟨v, ⟨hv_lt, hv_slope⟩, hv_gt⟩ := ((hev1.and hev2).and self_mem_nhdsWithin).exists
  have hvs₀ : 0 < v - s₀ := sub_pos.mpr hv_gt
  have hgv : g s₀ < g v := by
    rw [slope_def_field] at hv_slope
    have hmul := (div_pos_iff_of_pos_right hvs₀).mp hv_slope
    linarith
  have hgt₁ : g t₁ ≤ g s₀ := hg_mono ht1_s0.le
  have hgt₂ : g v ≤ g t₂ := hg_mono hv_lt.le
  have hg_lt : g t₁ < g t₂ := lt_of_le_of_lt hgt₁ (lt_of_lt_of_le hgv hgt₂)
  dsimp only [g] at hg_lt
  linarith

/-- Trapezoidal congested-regime travel-time difference monotonicity for `congestedTravelTimeDiff`
using `repairedCumInflow P` and `D.qbn > 0` (`Reliability_KinematicFlow.tex:320-327`). -/
theorem lemma_3_2_c_final_trapezoidal {P : TrapezoidalDemandParams} {D : FundamentalDiagramData}
    {qMin qMax t₁ t₂ qpMinus qpPlus : ℝ}
    (hqb : P.qb ≤ qMin) (hqe : P.qe ≤ qMin) (ht1_le : (qMax - P.qb) / P.a ≤ P.tpe)
    (ht_lt : t₁ < t₂) (ht₁ : t₁ ≤ P.tpe) (ht₂ : P.tpe ≤ t₂)
    (hqMinus : qpMinus ∈ Set.Icc qMin qMax) (hqPlus : qpPlus ∈ Set.Icc qMin qMax)
    (hlt : qpMinus < qpPlus)
    (hzero : congestedTravelTimeDiff (fun t qp ↦ repairedCumInflow P qp t)
      D.qbn t₁ t₂ qpMinus = 0) :
    0 < congestedTravelTimeDiff (fun t qp ↦ repairedCumInflow P qp t)
      D.qbn t₁ t₂ qpPlus := by
  have hmono := congestedTravelTimeDiff_strictMonoOn
    (N₀ := fun t qp ↦ repairedCumInflow P qp t) D.hqbn
    (repairedCumInflow_diff_strictMonoOn hqb hqe ht1_le ht_lt ht₁ ht₂)
  have hlt_diff := hmono hqMinus hqPlus hlt
  linarith

/-- Lemma 3.2 (`Reliability_KinematicFlow.tex:320-327`):
when two vehicles entering at `t₁ < t₂` (`t₁ ≤ P.tpe ≤ t₂`) both encounter an active downstream
bottleneck queue discharging at `D.qbn > 0` with cumulative conservation against the repaired
trapezoidal inflow `repairedCumInflow P`, if `qpMinus < qpPlus` in `[qMin, qMax]` (`P.qb ≤ qMin`,
`P.qe ≤ qMin`, `(qMax - P.qb) / P.a ≤ P.tpe`) and `tau₂ qpMinus - tau₁ qpMinus = 0`, then
`0 < tau₂ qpPlus - tau₁ qpPlus`. -/
theorem lemma_3_2_c_final {P : TrapezoidalDemandParams} {D : FundamentalDiagramData}
    {Ndown : ℝ → ℝ → ℝ} {tau₁ tau₂ : ℝ → ℝ} {qMin qMax t₁ t₂ qpMinus qpPlus : ℝ}
    (hqb : P.qb ≤ qMin) (hqe : P.qe ≤ qMin) (ht1_le : (qMax - P.qb) / P.a ≤ P.tpe)
    (ht_lt : t₁ < t₂) (ht₁ : t₁ ≤ P.tpe) (ht₂ : P.tpe ≤ t₂)
    (hqMinus : qpMinus ∈ Set.Icc qMin qMax) (hqPlus : qpPlus ∈ Set.Icc qMin qMax)
    (hlt : qpMinus < qpPlus)
    (hcons₁M : Ndown qpMinus (t₁ + tau₁ qpMinus) = repairedCumInflow P qpMinus t₁)
    (hcons₂M : Ndown qpMinus (t₂ + tau₂ qpMinus) = repairedCumInflow P qpMinus t₂)
    (hdischM : Ndown qpMinus (t₂ + tau₂ qpMinus) - Ndown qpMinus (t₁ + tau₁ qpMinus) =
      D.qbn * ((t₂ + tau₂ qpMinus) - (t₁ + tau₁ qpMinus)))
    (hcons₁P : Ndown qpPlus (t₁ + tau₁ qpPlus) = repairedCumInflow P qpPlus t₁)
    (hcons₂P : Ndown qpPlus (t₂ + tau₂ qpPlus) = repairedCumInflow P qpPlus t₂)
    (hdischP : Ndown qpPlus (t₂ + tau₂ qpPlus) - Ndown qpPlus (t₁ + tau₁ qpPlus) =
      D.qbn * ((t₂ + tau₂ qpPlus) - (t₁ + tau₁ qpPlus)))
    (hzero : tau₂ qpMinus - tau₁ qpMinus = 0) :
    0 < tau₂ qpPlus - tau₁ qpPlus := by
  have heqM := congestedTravelTimeDiff_eq_of_bottleneck_discharge
    (N₀ := fun t qp ↦ repairedCumInflow P qp t) D.hqbn.ne' hcons₁M hcons₂M hdischM
  have heqP := congestedTravelTimeDiff_eq_of_bottleneck_discharge
    (N₀ := fun t qp ↦ repairedCumInflow P qp t) D.hqbn.ne' hcons₁P hcons₂P hdischP
  have hzero_diff : congestedTravelTimeDiff (fun t qp ↦ repairedCumInflow P qp t)
      D.qbn t₁ t₂ qpMinus = 0 := heqM.symm.trans hzero
  have hpos := lemma_3_2_c_final_trapezoidal hqb hqe ht1_le ht_lt ht₁ ht₂
    hqMinus hqPlus hlt hzero_diff
  exact heqP.symm ▸ hpos

/-! ## Unconditional Counterclockwise Loop in the Congested Regime -/

private lemma strict_single_crossingOn_to_prod_nonneg {f : ℝ → ℝ} {S : Set ℝ} {x₀ : ℝ}
    (hneg : ∀ x ∈ S, x < x₀ → f x < 0)
    (hpos : ∀ x ∈ S, x₀ < x → 0 < f x) {x : ℝ} (hx : x ∈ S) :
    0 ≤ (x - x₀) * f x := by
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (hneg x hx hlt).le
  · simp
  · exact mul_nonneg (sub_nonneg.mpr hgt.le) (hpos x hx hgt).le

/-- Non-negative covariance between `tau₁ ∘ qp` and the congested queueing delay difference
`congestedTravelTimeDiff N₀ qbn t₁ t₂ ∘ qp` without requiring aggressive driving, assuming
strict monotonicity on a domain `S` containing `x₀` and the range of `qp`. -/
theorem congested_regime_counterclockwise_cov_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N₀ : ℝ → ℝ → ℝ} {qbn t₁ t₂ x₀ : ℝ} {S : Set ℝ} {qp : Ω → ℝ} {tau₁ : ℝ → ℝ}
    (hqbn : 0 < qbn)
    (hx₀S : x₀ ∈ S)
    (hqp_mem : ∀ ω, qp ω ∈ S)
    (hstrict : StrictMonoOn (fun q ↦ N₀ t₂ q - N₀ t₁ q) S)
    (hx₀ : congestedTravelTimeDiff N₀ qbn t₁ t₂ x₀ = 0)
    (h1 : MemLp (tau₁ ∘ qp) 2 μ)
    (hdiff : MemLp (fun ω ↦ congestedTravelTimeDiff N₀ qbn t₁ t₂ (qp ω)) 2 μ)
    (hmono : Monotone tau₁)
    (heq : ∫ ω, tau₁ (qp ω) ∂μ =
      ∫ ω, (tau₁ (qp ω) + congestedTravelTimeDiff N₀ qbn t₁ t₂ (qp ω)) ∂μ) :
    0 ≤ covariance (tau₁ ∘ qp) (fun ω ↦ congestedTravelTimeDiff N₀ qbn t₁ t₂ (qp ω)) μ := by
  let tau₂ : ℝ → ℝ := fun q ↦ tau₁ q + congestedTravelTimeDiff N₀ qbn t₁ t₂ q
  have h2 : MemLp (tau₂ ∘ qp) 2 μ := h1.add hdiff
  obtain ⟨hneg, hpos⟩ := congestedTravelTimeDiff_single_crossing hqbn hx₀S hstrict hx₀
  have hcross : ∃ c : ℝ, ∀ ω, 0 ≤ (qp ω - c) * (tau₂ (qp ω) - tau₁ (qp ω)) :=
    ⟨x₀, fun ω ↦ by
      have hsub : tau₂ (qp ω) - tau₁ (qp ω) = congestedTravelTimeDiff N₀ qbn t₁ t₂ (qp ω) :=
        add_sub_cancel_left _ _
      rw [hsub]
      exact strict_single_crossingOn_to_prod_nonneg hneg hpos (hqp_mem ω)⟩
  have hcov := single_crossing_cov_nonneg_of_prod_nonneg (tau₂ := tau₂) h1 h2 hmono heq hcross
  have hfn : (fun ω ↦ tau₂ (qp ω) - tau₁ (qp ω)) =
      (fun ω ↦ congestedTravelTimeDiff N₀ qbn t₁ t₂ (qp ω)) := by
    ext ω
    exact add_sub_cancel_left _ _
  rwa [hfn] at hcov

/-- Unconditional counterclockwise variance inequality in the congested regime
(`Reliability_KinematicFlow.tex:249, 320-327`): combining Lemma 3.2 and Lemma 3.1 without
requiring aggressive driving (`IsAggressiveDriving`), if `qp ↦ N₀ t₂ qp - N₀ t₁ qp` is strictly
increasing on a set `S` containing `x₀` and every `qp ω`,
`congestedTravelTimeDiff N₀ qbn t₁ t₂ x₀ = 0`, `tau₁` is monotone with `tau₁ ∘ qp ∈ L²(μ)`, and
`tau₁ ∘ qp` and `tau₁ ∘ qp + Δτ_q ∘ qp` have equal expectations, then
`Var[tau₁ ∘ qp; μ] ≤ Var[fun ω ↦ tau₁ (qp ω) + congestedTravelTimeDiff N₀ qbn t₁ t₂ (qp ω); μ]`. -/
theorem congested_regime_counterclockwise_variance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N₀ : ℝ → ℝ → ℝ} {qbn t₁ t₂ x₀ : ℝ} {S : Set ℝ} {qp : Ω → ℝ} {tau₁ : ℝ → ℝ}
    (hqbn : 0 < qbn)
    (hx₀S : x₀ ∈ S)
    (hqp_mem : ∀ ω, qp ω ∈ S)
    (hstrict : StrictMonoOn (fun q ↦ N₀ t₂ q - N₀ t₁ q) S)
    (hx₀ : congestedTravelTimeDiff N₀ qbn t₁ t₂ x₀ = 0)
    (h1 : MemLp (tau₁ ∘ qp) 2 μ)
    (hdiff : MemLp (fun ω ↦ congestedTravelTimeDiff N₀ qbn t₁ t₂ (qp ω)) 2 μ)
    (hmono : Monotone tau₁)
    (heq : ∫ ω, tau₁ (qp ω) ∂μ =
      ∫ ω, (tau₁ (qp ω) + congestedTravelTimeDiff N₀ qbn t₁ t₂ (qp ω)) ∂μ) :
    variance (tau₁ ∘ qp) μ ≤
      variance (fun ω ↦ tau₁ (qp ω) + congestedTravelTimeDiff N₀ qbn t₁ t₂ (qp ω)) μ := by
  let tau₂ : ℝ → ℝ := fun q ↦ tau₁ q + congestedTravelTimeDiff N₀ qbn t₁ t₂ q
  have h2 : MemLp (tau₂ ∘ qp) 2 μ := h1.add hdiff
  obtain ⟨hneg, hpos⟩ := congestedTravelTimeDiff_single_crossing hqbn hx₀S hstrict hx₀
  have hcross : ∃ c : ℝ, ∀ ω, 0 ≤ (qp ω - c) * (tau₂ (qp ω) - tau₁ (qp ω)) :=
    ⟨x₀, fun ω ↦ by
      have hsub : tau₂ (qp ω) - tau₁ (qp ω) = congestedTravelTimeDiff N₀ qbn t₁ t₂ (qp ω) :=
        add_sub_cancel_left _ _
      rw [hsub]
      exact strict_single_crossingOn_to_prod_nonneg hneg hpos (hqp_mem ω)⟩
  exact lemma_3_1_characterization_nonneg (tau₂ := tau₂) h1 h2 hmono heq hcross

/-- End-to-end unconditional counterclockwise variance inequality in the congested regime
(`Reliability_KinematicFlow.tex:249, 320-327`) for the repaired trapezoidal upstream inflow
`repairedCumInflow P`, fundamental diagram `D`, and downstream bottleneck count `Ndown`:
conservation and constant bottleneck discharge at rate `D.qbn > 0` on `[qMin, qMax]` yield
`Var[tau₁ ∘ qp; μ] ≤ Var[tau₂ ∘ qp; μ]` whenever `tau₂ x₀ - tau₁ x₀ = 0`, `tau₁` is monotone,
and `tau₁ ∘ qp`, `tau₂ ∘ qp` are square-integrable with equal expectations. -/
theorem congested_regime_counterclockwise_variance_trapezoidal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : TrapezoidalDemandParams} {D : FundamentalDiagramData}
    {Ndown : ℝ → ℝ → ℝ} {tau₁ tau₂ : ℝ → ℝ} {qp : Ω → ℝ} {qMin qMax t₁ t₂ x₀ : ℝ}
    (hqb : P.qb ≤ qMin) (hqe : P.qe ≤ qMin) (ht1_le : (qMax - P.qb) / P.a ≤ P.tpe)
    (ht_lt : t₁ < t₂) (ht₁ : t₁ ≤ P.tpe) (ht₂ : P.tpe ≤ t₂)
    (hx₀S : x₀ ∈ Set.Icc qMin qMax) (hqp_mem : ∀ ω, qp ω ∈ Set.Icc qMin qMax)
    (hcons₁ : ∀ q ∈ Set.Icc qMin qMax, Ndown q (t₁ + tau₁ q) = repairedCumInflow P q t₁)
    (hcons₂ : ∀ q ∈ Set.Icc qMin qMax, Ndown q (t₂ + tau₂ q) = repairedCumInflow P q t₂)
    (hdisch : ∀ q ∈ Set.Icc qMin qMax,
      Ndown q (t₂ + tau₂ q) - Ndown q (t₁ + tau₁ q) =
        D.qbn * ((t₂ + tau₂ q) - (t₁ + tau₁ q)))
    (hx₀ : tau₂ x₀ - tau₁ x₀ = 0)
    (h1 : MemLp (tau₁ ∘ qp) 2 μ) (h2 : MemLp (tau₂ ∘ qp) 2 μ)
    (hmono : Monotone tau₁)
    (heq : ∫ ω, tau₁ (qp ω) ∂μ = ∫ ω, tau₂ (qp ω) ∂μ) :
    variance (tau₁ ∘ qp) μ ≤ variance (tau₂ ∘ qp) μ := by
  let N₀ : ℝ → ℝ → ℝ := fun t qp ↦ repairedCumInflow P qp t
  have hdiff_eq : ∀ q ∈ Set.Icc qMin qMax,
      tau₂ q - tau₁ q = congestedTravelTimeDiff N₀ D.qbn t₁ t₂ q := fun q hq ↦
    congestedTravelTimeDiff_eq_of_bottleneck_discharge D.hqbn.ne'
      (hcons₁ q hq) (hcons₂ q hq) (hdisch q hq)
  have hdiff_ω : (fun ω ↦ congestedTravelTimeDiff N₀ D.qbn t₁ t₂ (qp ω)) =
      fun ω ↦ tau₂ (qp ω) - tau₁ (qp ω) := by
    ext ω
    exact (hdiff_eq (qp ω) (hqp_mem ω)).symm
  have hdiff_mem : MemLp (fun ω ↦ congestedTravelTimeDiff N₀ D.qbn t₁ t₂ (qp ω)) 2 μ := by
    rw [hdiff_ω]
    exact h2.sub h1
  have htau₂_fn :
      (fun ω ↦ tau₁ (qp ω) + congestedTravelTimeDiff N₀ D.qbn t₁ t₂ (qp ω)) =
        fun ω ↦ tau₂ (qp ω) := by
    ext ω
    rw [← hdiff_eq (qp ω) (hqp_mem ω)]
    ring
  have hx₀_diff : congestedTravelTimeDiff N₀ D.qbn t₁ t₂ x₀ = 0 :=
    (hdiff_eq x₀ hx₀S).symm.trans hx₀
  have heq' : ∫ ω, tau₁ (qp ω) ∂μ =
      ∫ ω, (tau₁ (qp ω) + congestedTravelTimeDiff N₀ D.qbn t₁ t₂ (qp ω)) ∂μ := by
    rw [htau₂_fn]
    exact heq
  have hvar := congested_regime_counterclockwise_variance
    (N₀ := N₀) D.hqbn hx₀S hqp_mem
    (repairedCumInflow_diff_strictMonoOn hqb hqe ht1_le ht_lt ht₁ ht₂)
    hx₀_diff h1 hdiff_mem hmono heq'
  have htau₂_comp :
      (fun ω ↦ tau₁ (qp ω) + congestedTravelTimeDiff N₀ D.qbn t₁ t₂ (qp ω)) = tau₂ ∘ qp :=
    htau₂_fn
  rwa [htau₂_comp] at hvar

/-! ## Non-Vacuity Witness -/

private def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private instance instIsProbFairCoin : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp [fairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_fairCoin (f : Bool → ℝ) :
    ∫ ω, f ω ∂fairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h1 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [fairCoinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

private lemma memLp_fairCoin (f : Bool → ℝ) : MemLp f 2 fairCoinMeasure := by
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    (max |f true| |f false|) (Filter.Eventually.of_forall fun b => ?_)
  cases b <;> simp [Real.norm_eq_abs]

/-- Non-vacuity witness showing that the hypotheses of Lemma 3.1, Lemma 3.2, and
`congested_regime_counterclockwise_variance_trapezoidal` are jointly satisfiable on a
non-degenerate Greenshields corridor `D` with repaired trapezoidal demand `repairedCumInflow P`,
explicit downstream bottleneck count `Ndown`, strictly positive travel times, equal means, and
strictly positive variance growth (`Var[τ₁] = 1 / 576 < 25 / 576 = Var[τ₂]`). -/
theorem congested_variance_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (P : TrapezoidalDemandParams)
      (D : FundamentalDiagramData) (Ndown : ℝ → ℝ → ℝ) (tau₁ tau₂ : ℝ → ℝ)
      (qp : Bool → ℝ) (qMin qMax t₁ t₂ x₀ : ℝ),
      P.qb ≤ qMin ∧
      P.qe < qMin ∧
      (qMax - P.qb) / P.a ≤ P.tpe ∧
      t₁ < t₂ ∧
      t₁ ≤ P.tpe ∧
      P.tpe ≤ t₂ ∧
      qMax ≤ D.qMax ∧
      D.qbn < D.qMax ∧
      x₀ ∈ Set.Icc qMin qMax ∧
      (∀ ω, qp ω ∈ Set.Icc qMin qMax) ∧
      (∀ q ∈ Set.Icc qMin qMax, Ndown q (t₁ + tau₁ q) = repairedCumInflow P q t₁) ∧
      (∀ q ∈ Set.Icc qMin qMax, Ndown q (t₂ + tau₂ q) = repairedCumInflow P q t₂) ∧
      (∀ q ∈ Set.Icc qMin qMax,
        Ndown q (t₂ + tau₂ q) - Ndown q (t₁ + tau₁ q) =
          D.qbn * ((t₂ + tau₂ q) - (t₁ + tau₁ q))) ∧
      tau₂ x₀ - tau₁ x₀ = 0 ∧
      MemLp (tau₁ ∘ qp) 2 μ ∧
      MemLp (tau₂ ∘ qp) 2 μ ∧
      Monotone tau₁ ∧
      (∀ ω, 0 < tau₁ (qp ω) ∧ 0 < tau₂ (qp ω)) ∧
      (∫ ω, tau₁ (qp ω) ∂μ = ∫ ω, tau₂ (qp ω) ∂μ) ∧
      0 < variance (tau₁ ∘ qp) μ ∧
      variance (tau₁ ∘ qp) μ < variance (tau₂ ∘ qp) μ := by
  let P : TrapezoidalDemandParams :=
    { qb := 1 / 24
      hqb := by norm_num
      qe := 1 / 24
      hqe := by norm_num
      tpe := 1
      htpe := by norm_num
      te := 2
      a := 1
      ha := by norm_num
      b := 1
      hb := by norm_num }
  let D : FundamentalDiagramData :=
    { kj := 1
      q := TrafficNetwork.greenshieldsFlux 1 1
      hk := isConcaveDiagramFlux_of_isConcaveTrafficFlux
        (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)
      l := 1
      hl := zero_lt_one
      qbn := 1 / 8
      hqbn := by norm_num }
  let t₁ : ℝ := 1 / 2
  let t₂ : ℝ := 1
  let qMin : ℝ := 1 / 12
  let x₀ : ℝ := 1 / 8
  let qMax : ℝ := 1 / 6
  let qp : Bool → ℝ := fun b ↦ bif b then 1 / 6 else 1 / 12
  let tau₁ : ℝ → ℝ := fun q ↦ q + 1
  let tau₂ : ℝ → ℝ := fun q ↦
    tau₁ q + congestedTravelTimeDiff (fun t q' ↦ repairedCumInflow P q' t) D.qbn t₁ t₂ q
  let Ndown : ℝ → ℝ → ℝ := fun q t ↦ repairedCumInflow P q t₁ + D.qbn * (t - (t₁ + tau₁ q))
  have hkCrit : D.kCrit = 1 / 2 :=
    (D.kCrit_eq_fluxMaximizer
      (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux zero_lt_one zero_lt_one)).trans
      (TrafficNetwork.fluxMaximizer_greenshieldsFlux zero_lt_one zero_lt_one)
  have hqmax : D.qMax = 1 / 4 := by
    rw [FundamentalDiagramData.qMax_def, hkCrit]
    simp [D, TrafficNetwork.greenshieldsFlux_apply]
    norm_num
  have hqbn : D.qbn = 1 / 8 := rfl
  have h1 : MemLp (tau₁ ∘ qp) 2 fairCoinMeasure := memLp_fairCoin _
  have h2 : MemLp (tau₂ ∘ qp) 2 fairCoinMeasure := memLp_fairCoin _
  have hcum_diff : ∀ q ∈ Set.Icc qMin qMax,
      repairedCumInflow P q t₂ - repairedCumInflow P q t₁ = q / 2 := by
    intro q hq
    have hq_lo : (1 / 12 : ℝ) ≤ q := hq.1
    have hq_hi : q ≤ (1 / 6 : ℝ) := hq.2
    have hnot0_1 : ¬ t₁ ≤ 0 := by dsimp [t₁]; norm_num
    have hnot1_1 : ¬ t₁ ≤ (q - P.qb) / P.a := by dsimp [t₁, P]; linarith
    have htpe_1 : t₁ ≤ P.tpe := by dsimp [t₁, P]; norm_num
    have hnot0_2 : ¬ t₂ ≤ 0 := by dsimp [t₂]; norm_num
    have hnot1_2 : ¬ t₂ ≤ (q - P.qb) / P.a := by dsimp [t₂, P]; linarith
    have htpe_2 : t₂ ≤ P.tpe := by dsimp [t₂, P]; norm_num
    simp only [repairedCumInflow_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0_1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1_1),
      ite_eq_left_iff.mpr (fun h ↦ absurd htpe_1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0_2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1_2),
      ite_eq_left_iff.mpr (fun h ↦ absurd htpe_2 h)]
    dsimp [t₁, t₂]
    ring
  have hdiff_eval : ∀ q ∈ Set.Icc qMin qMax,
      congestedTravelTimeDiff (fun t q' ↦ repairedCumInflow P q' t) D.qbn t₁ t₂ q =
        4 * q - 1 / 2 := by
    intro q hq
    rw [congestedTravelTimeDiff_apply, hcum_diff q hq, hqbn]
    dsimp [t₁, t₂]
    ring
  have htau₂_eval : ∀ q ∈ Set.Icc qMin qMax, tau₂ q = 5 * q + 1 / 2 := by
    intro q hq
    dsimp only [tau₂, tau₁]
    rw [hdiff_eval q hq]
    ring
  have hqp_true : qp true ∈ Set.Icc qMin qMax := by dsimp [qp, qMin, qMax]; norm_num
  have hqp_false : qp false ∈ Set.Icc qMin qMax := by dsimp [qp, qMin, qMax]; norm_num
  have ht_val : tau₂ (qp true) = 4 / 3 := by
    rw [htau₂_eval _ hqp_true]; dsimp only [qp]; norm_num
  have hf_val : tau₂ (qp false) = 11 / 12 := by
    rw [htau₂_eval _ hqp_false]; dsimp only [qp]; norm_num
  refine ⟨fairCoinMeasure, instIsProbFairCoin, P, D, Ndown, tau₁, tau₂, qp,
    qMin, qMax, t₁, t₂, x₀, ?_⟩
  refine ⟨by dsimp [P, qMin]; norm_num, by dsimp [P, qMin]; norm_num,
    by dsimp [P, qMax]; norm_num, by dsimp [t₁, t₂]; norm_num,
    by dsimp [t₁, P]; norm_num, by dsimp [t₂, P]; norm_num,
    by rw [hqmax]; dsimp [qMax]; norm_num, by rw [hqmax, hqbn]; norm_num,
    ⟨by dsimp [qMin, x₀]; norm_num, by dsimp [qMax, x₀]; norm_num⟩, ?_, ?_, ?_, ?_, ?_,
    h1, h2, fun a b hab ↦ by dsimp [tau₁]; linarith, ?_, ?_, ?_, ?_⟩
  · intro b
    cases b <;> [exact hqp_false; exact hqp_true]
  · intro q _
    dsimp only [Ndown]
    ring
  · intro q _
    dsimp only [Ndown, tau₂]
    rw [congestedTravelTimeDiff_apply]
    have hqbn_ne : D.qbn ≠ 0 := D.hqbn.ne'
    field_simp [hqbn_ne]
    ring
  · intro q _
    dsimp only [Ndown]
    ring
  · dsimp only [tau₂]
    rw [add_sub_cancel_left, hdiff_eval x₀ ⟨by dsimp [qMin, x₀]; norm_num,
      by dsimp [qMax, x₀]; norm_num⟩]
    dsimp only [x₀]
    norm_num
  · intro b
    have hb_mem : qp b ∈ Set.Icc qMin qMax := by
      cases b <;> [exact hqp_false; exact hqp_true]
    cases b
    · constructor
      · dsimp only [tau₁, qp]; norm_num
      · rw [htau₂_eval _ hb_mem]; dsimp only [qp]; norm_num
    · constructor
      · dsimp only [tau₁, qp]; norm_num
      · rw [htau₂_eval _ hb_mem]; dsimp only [qp]; norm_num
  · rw [integral_fairCoin, integral_fairCoin, ht_val, hf_val]
    dsimp only [tau₁, qp]
    norm_num
  · rw [variance_eq_sub h1, integral_fairCoin, integral_fairCoin]
    norm_num [tau₁, qp]
  · rw [variance_eq_sub h1, variance_eq_sub h2,
      integral_fairCoin, integral_fairCoin, integral_fairCoin, integral_fairCoin]
    change (1 / 2 * (tau₁ (qp true)) ^ 2 + 1 / 2 * (tau₁ (qp false)) ^ 2) -
        (1 / 2 * tau₁ (qp true) + 1 / 2 * tau₁ (qp false)) ^ 2 <
      (1 / 2 * (tau₂ (qp true)) ^ 2 + 1 / 2 * (tau₂ (qp false)) ^ 2) -
        (1 / 2 * tau₂ (qp true) + 1 / 2 * tau₂ (qp false)) ^ 2
    rw [ht_val, hf_val]
    norm_num [tau₁, qp]

end

end

end Papers.arxiv_2502_17359
