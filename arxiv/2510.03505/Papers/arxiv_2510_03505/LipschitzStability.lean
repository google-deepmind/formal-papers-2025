module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamsahel Noureddine, Carole Rosier, "A
   Direct Approach for Detection of Bottom Topography in Shallow Water", arXiv:2510.03505 (v1),
   https://arxiv.org/abs/2510.03505, DOI: https://doi.org/10.1111/sapm.70290. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03505.AppendixEstimates
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Lipschitz Stability of Reconstructed Bathymetry and Roughness Sensitivity

This module formalizes Proposition 3.1, Remark 3.7, and the bathymetry `L¹` reduction of Lamsahel
Noureddine and Carole Rosier, *"A Direct Approach for Detection of Bottom Topography in Shallow
Water"*, `arXiv:2510.03505v1`, under standard Lean axioms.

Building on `Papers.«arxiv-2510.03505».AppendixEstimates`, we prove:
1. The Appendix A bathymetry perturbation inequality (Equation (60)) and canonical
   `TauCeti.W1p.value` equivalences for `stabilityErrorTerm`.
2. Unconditional Lipschitz `L¹` stability across all free surfaces `ζ, ζ̃ ∈ W^{1,∞}(I)` together
   with Proposition 3.1's exact algebraic quotient `C_{1,2} = (e^{C₂ (a₂ - a₁)} - 1) / C₁` and
   positivity of `C₁, C₂, C₃, C₄` under non-flat free surfaces (`0 < ‖∂_x ζ‖_{L^∞(I)}`).
3. Strict monotonicity and unbounded exponential growth of `C_{1,2}` as free-surface roughness
   `‖∂_x ζ‖_{L^∞(I)}` grows (Remark 3.7).
4. A constant-surface Sobolev witness (`∂_x ζ = 0`, `∂_x ζ̃ = 0`) with `‖b - b̃‖_{L¹(0, 1)} = 1`
   and `C₁ = C₂ = C₃ = 0`.

## Main declarations

* `Papers.«arxiv-2510.03505».bottom_l1Norm_le_phi`,
  `Papers.«arxiv-2510.03505».stabilityErrorTerm_eq_value`: bathymetry `L¹` perturbation reduction
  and canonical `TauCeti.W1p.value` representation of `E`.
* `Papers.«arxiv-2510.03505».proposition_stability_unconditional`,
  `Papers.«arxiv-2510.03505».proposition_stability`: unconditional and non-flat-surface Lipschitz
  `L¹` stability of reconstructed bathymetry (Proposition 3.1).
* `Papers.«arxiv-2510.03505».roughnessAmplification`,
  `Papers.«arxiv-2510.03505».stabilityAmplificationPaper_eq_roughnessAmplification`,
  `Papers.«arxiv-2510.03505».strictMonoOn_roughnessAmplification`,
  `Papers.«arxiv-2510.03505».tendsto_roughnessAmplification_atTop`: exponential sensitivity of
  `C_{1,2}` to free-surface roughness `‖∂_x ζ‖_{L^∞(I)}` (Remark 3.7).
* `Papers.«arxiv-2510.03505».counterexample_stability_constants_pos_flat_surface`: constant-surface
  Sobolev witness with `‖b - b̃‖_{L¹(0, 1)} = 1` and `C₁ = C₂ = C₃ = 0`.

## Source correspondence

* `Inverse_p_SW.tex`, `arXiv:2510.03505v1`:
  - Proposition 3.1 (Equations (29)–(32), L467–492) & Appendix A Equation (60) (L1033–1046).
  - Remark 3.7 (L497–499).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03505

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

local instance instIsFiniteMeasureRestrictChannelOpensLipschitz (a₁ a₂ : ℝ) :
    IsFiniteMeasure (volume.restrict ((channelOpens a₁ a₂ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

private lemma memLp_channel_of_continuous {a₁ a₂ : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (p : ENNReal) : MemLp f p (volume.restrict (Set.Ioo a₁ a₂)) :=
  hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Set.Ioo_subset_Icc_self p

private lemma memLp_top_gradient {a₁ a₂ : ℝ}
    (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    MemLp (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) := by
  simpa only [coe_channelOpens] using Lp.memLp (TauCeti.W1p.gradient ζ)

private lemma memLp_top_gradient_mul_continuous {a₁ a₂ : ℝ}
    (ζ : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp (fun x ↦ TauCeti.W1p.gradient ζ x * f x) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) := by
  have hg := memLp_top_gradient ζ
  have hfm := memLp_channel_of_continuous (a₁ := a₁) (a₂ := a₂) hf ⊤
  refine memLp_top_of_bound (hg.aestronglyMeasurable.mul hfm.aestronglyMeasurable)
    (lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
      lpNorm f ⊤ (volume.restrict (Set.Ioo a₁ a₂))) ?_
  filter_upwards [ae_le_lpNorm_exponent_top hg, ae_le_lpNorm_exponent_top hfm] with x hx1 hx2
  rw [norm_mul]
  exact mul_le_mul hx1 hx2 (norm_nonneg _) lpNorm_nonneg

/-! ### Bathymetry `L¹` reduction and canonical `TauCeti.W1p.value` bridge for `E` -/

/-- Canonical `TauCeti.W1p.value` representation of `stabilityErrorTerm` (Equation (31)), replacing
`channelRep` in the interior `L¹` norms by `TauCeti.W1p.value`. -/
theorem stabilityErrorTerm_eq_value {a₁ a₂ : ℝ} (hab : a₁ < a₂) (g β : ℝ)
    (b bTilde q qTilde qt qtTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde =
      let h := sobolevDepth a₁ a₂ ζ b
      let hTilde := sobolevDepth a₁ a₂ ζTilde bTilde
      ((upstreamTrace hab q) ^ 2 / (upstreamTrace hab h * upstreamTrace hab hTilde)) *
          (|upstreamTrace hab b - upstreamTrace hab bTilde| +
            |upstreamTrace hab ζ - upstreamTrace hab ζTilde|) +
        ((upstreamTrace hab q + upstreamTrace hab qTilde) / upstreamTrace hab hTilde) *
          |upstreamTrace hab q - upstreamTrace hab qTilde| +
        stabilityConstC3 hab g β bTilde q qTilde ζTilde *
          lpNorm (TauCeti.W1p.value q - TauCeti.W1p.value qTilde) 1
            (volume.restrict (Set.Ioo a₁ a₂)) +
        stabilityConstC4 hab g β bTilde q ζTilde *
          lpNorm (TauCeti.W1p.gradient (ζ - ζTilde)) 1 (volume.restrict (Set.Ioo a₁ a₂)) +
        lpNorm (TauCeti.W1p.value qt - TauCeti.W1p.value qtTilde) 1
          (volume.restrict (Set.Ioo a₁ a₂)) := by
  rw [stabilityErrorTerm_def, lpNorm_value_sub_eq_lpNorm_channelRep_sub hab q qTilde 1,
    lpNorm_value_sub_eq_lpNorm_channelRep_sub hab qt qtTilde 1]

/-- Appendix A bathymetry perturbation estimate (Equation (60)), bounding `‖b - b̃‖_{L¹(I)}` in
terms of `‖φ - φ̃‖_{L¹(I)}`, `‖q - q̃‖_{L¹(I)}`, and `‖ζ - ζ̃‖_{L¹(I)}`. -/
theorem bottom_l1Norm_le_phi {a₁ a₂ g β : ℝ} (hab : a₁ < a₂) (hβ : 0 < β)
    {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    (hqTilde : ∀ x ∈ Set.Icc a₁ a₂, β ≤ channelRep hab qTilde x) :
    lpNorm (TauCeti.W1p.value b - TauCeti.W1p.value bTilde) 1
        (volume.restrict (Set.Ioo a₁ a₂)) ≤
      (lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζ b) x *
          channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x) ⊤
          (volume.restrict (Set.Ioo a₁ a₂)) / β ^ 2) *
        lpNorm (TauCeti.W1p.value φ - TauCeti.W1p.value φTilde) 1
          (volume.restrict (Set.Ioo a₁ a₂)) +
      (1 / β ^ 2) *
        lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x *
          (channelRep hab q x + channelRep hab qTilde x)) ⊤
          (volume.restrict (Set.Ioo a₁ a₂)) *
        lpNorm (TauCeti.W1p.value q - TauCeti.W1p.value qTilde) 1
          (volume.restrict (Set.Ioo a₁ a₂)) +
      lpNorm (TauCeti.W1p.value ζ - TauCeti.W1p.value ζTilde) 1
        (volume.restrict (Set.Ioo a₁ a₂)) := by
  let h := sobolevDepth a₁ a₂ ζ b
  let hTilde := sobolevDepth a₁ a₂ ζTilde bTilde
  let μ := volume.restrict (Set.Ioo a₁ a₂)
  rw [lpNorm_value_sub_eq_lpNorm_channelRep_sub hab b bTilde 1,
    lpNorm_value_sub_eq_lpNorm_channelRep_sub hab φ φTilde 1,
    lpNorm_value_sub_eq_lpNorm_channelRep_sub hab q qTilde 1,
    lpNorm_value_sub_eq_lpNorm_channelRep_sub hab ζ ζTilde 1]
  have hm_b : MemLp (channelRep hab b - channelRep hab bTilde) 1 μ :=
    memLp_channel_of_continuous
      ((continuous_channelRep hab b).sub (continuous_channelRep hab bTilde)) 1
  have hm_φ : MemLp (channelRep hab φ - channelRep hab φTilde) 1 μ :=
    memLp_channel_of_continuous
      ((continuous_channelRep hab φ).sub (continuous_channelRep hab φTilde)) 1
  have hm_q : MemLp (channelRep hab q - channelRep hab qTilde) 1 μ :=
    memLp_channel_of_continuous
      ((continuous_channelRep hab q).sub (continuous_channelRep hab qTilde)) 1
  have hm_ζ : MemLp (channelRep hab ζ - channelRep hab ζTilde) 1 μ :=
    memLp_channel_of_continuous
      ((continuous_channelRep hab ζ).sub (continuous_channelRep hab ζTilde)) 1
  have hm_hhT : MemLp (fun x ↦ channelRep hab h x * channelRep hab hTilde x) ⊤ μ :=
    memLp_channel_of_continuous
      ((continuous_channelRep hab h).mul (continuous_channelRep hab hTilde)) ⊤
  have hm_hTq : MemLp (fun x ↦ channelRep hab hTilde x *
      (channelRep hab q x + channelRep hab qTilde x)) ⊤ μ :=
    memLp_channel_of_continuous ((continuous_channelRep hab hTilde).mul
      ((continuous_channelRep hab q).add (continuous_channelRep hab qTilde))) ⊤
  let K₁ := lpNorm (fun x ↦ channelRep hab h x * channelRep hab hTilde x) ⊤ μ / β ^ 2
  let K₂ := (1 / β ^ 2) * lpNorm (fun x ↦ channelRep hab hTilde x *
      (channelRep hab q x + channelRep hab qTilde x)) ⊤ μ
  have hae : ∀ᵐ x ∂μ,
      |channelRep hab b x - channelRep hab bTilde x| ≤
        K₁ * |channelRep hab φ x - channelRep hab φTilde x| +
          K₂ * |channelRep hab q x - channelRep hab qTilde x| +
          |channelRep hab ζ x - channelRep hab ζTilde x| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_le_lpNorm_exponent_top hm_hhT,
      ae_le_lpNorm_exponent_top hm_hTq] with x hx hb_hhT hb_hTq
    have hxIcc : x ∈ Set.Icc a₁ a₂ := Set.Ioo_subset_Icc_self hx
    have hh_pos : 0 < channelRep hab h x := (isSobolevInverseSolution_iff.mp hsol).1 x hxIcc
    have hhT_pos : 0 < channelRep hab hTilde x :=
      (isSobolevInverseSolution_iff.mp hsolTilde).1 x hxIcc
    have hqT_ge : β ≤ channelRep hab qTilde x := hqTilde x hxIcc
    have hqT_pos : 0 < channelRep hab qTilde x := lt_of_lt_of_le hβ hqT_ge
    have hβ2_le : β ^ 2 ≤ (channelRep hab qTilde x) ^ 2 := pow_le_pow_left₀ hβ.le hqT_ge 2
    have hb_sub : channelRep hab b x - channelRep hab bTilde x =
        (channelRep hab ζ x - channelRep hab ζTilde x) -
          (channelRep hab h x - channelRep hab hTilde x) := by
      have hh_eq := channelRep_sobolevDepth hab ζ b x
      have hhT_eq := channelRep_sobolevDepth hab ζTilde bTilde x
      linarith
    simp only [Real.norm_eq_abs] at hb_hhT hb_hTq
    rw [abs_of_pos (mul_pos hh_pos hhT_pos)] at hb_hhT
    have ht1 : |(channelRep hab h x * channelRep hab hTilde x / (channelRep hab qTilde x) ^ 2) *
          (channelRep hab φTilde x - channelRep hab φ x)| ≤
        K₁ * |channelRep hab φ x - channelRep hab φTilde x| := by
      rw [abs_mul, abs_of_pos (div_pos (mul_pos hh_pos hhT_pos) (sq_pos_of_pos hqT_pos)),
        abs_sub_comm]
      have hdiv : channelRep hab h x * channelRep hab hTilde x / (channelRep hab qTilde x) ^ 2 ≤
          K₁ := by
        dsimp [K₁]
        exact (div_le_div_of_nonneg_left (mul_pos hh_pos hhT_pos).le (sq_pos_of_pos hβ)
          hβ2_le).trans (div_le_div_of_nonneg_right hb_hhT (sq_pos_of_pos hβ).le)
      exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
    have ht2 : |(channelRep hab hTilde x / (channelRep hab qTilde x) ^ 2) *
          ((channelRep hab q x) ^ 2 - (channelRep hab qTilde x) ^ 2)| ≤
        K₂ * |channelRep hab q x - channelRep hab qTilde x| := by
      have hsq : (channelRep hab q x) ^ 2 - (channelRep hab qTilde x) ^ 2 =
          (channelRep hab q x + channelRep hab qTilde x) *
            (channelRep hab q x - channelRep hab qTilde x) := by ring
      rw [hsq, ← mul_assoc, abs_mul, abs_mul,
        abs_of_pos (div_pos hhT_pos (sq_pos_of_pos hqT_pos))]
      have hprod : (channelRep hab hTilde x / (channelRep hab qTilde x) ^ 2) *
            |channelRep hab q x + channelRep hab qTilde x| =
          |channelRep hab hTilde x * (channelRep hab q x + channelRep hab qTilde x)| /
            (channelRep hab qTilde x) ^ 2 := by
        rw [abs_mul, abs_of_pos hhT_pos, div_mul_eq_mul_div]
      rw [hprod]
      have hdiv : |channelRep hab hTilde x * (channelRep hab q x + channelRep hab qTilde x)| /
            (channelRep hab qTilde x) ^ 2 ≤ K₂ := by
        dsimp [K₂]
        rw [one_div_mul_eq_div]
        exact (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hβ) hβ2_le).trans
          (div_le_div_of_nonneg_right hb_hTq (sq_pos_of_pos hβ).le)
      exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
    have hh_id := channelRep_sobolevDepth_sub_eq hab hsol hsolTilde hxIcc
    have hh_abs : |channelRep hab h x - channelRep hab hTilde x| ≤
        K₁ * |channelRep hab φ x - channelRep hab φTilde x| +
          K₂ * |channelRep hab q x - channelRep hab qTilde x| := by
      rw [hh_id]
      exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    rw [hb_sub]
    linarith [abs_sub (channelRep hab ζ x - channelRep hab ζTilde x)
      (channelRep hab h x - channelRep hab hTilde x)]
  rw [lpNorm_one_eq_integral_norm hm_b.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm hm_φ.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm hm_q.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm hm_ζ.aestronglyMeasurable]
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  have hi_b : Integrable (fun x ↦ |channelRep hab b x - channelRep hab bTilde x|) μ :=
    (memLp_one_iff_integrable.mp hm_b).abs
  have hi_φ : Integrable (fun x ↦ |channelRep hab φ x - channelRep hab φTilde x|) μ :=
    (memLp_one_iff_integrable.mp hm_φ).abs
  have hi_q : Integrable (fun x ↦ |channelRep hab q x - channelRep hab qTilde x|) μ :=
    (memLp_one_iff_integrable.mp hm_q).abs
  have hi_ζ : Integrable (fun x ↦ |channelRep hab ζ x - channelRep hab ζTilde x|) μ :=
    (memLp_one_iff_integrable.mp hm_ζ).abs
  have hi_12 : Integrable (fun x ↦ K₁ * |channelRep hab φ x - channelRep hab φTilde x| +
      K₂ * |channelRep hab q x - channelRep hab qTilde x|) μ :=
    (hi_φ.const_mul K₁).add (hi_q.const_mul K₂)
  have hi_rhs : Integrable (fun x ↦ K₁ * |channelRep hab φ x - channelRep hab φTilde x| +
      K₂ * |channelRep hab q x - channelRep hab qTilde x| +
      |channelRep hab ζ x - channelRep hab ζTilde x|) μ :=
    hi_12.add hi_ζ
  have hmono := integral_mono_ae hi_b hi_rhs hae
  rwa [integral_add hi_12 hi_ζ, integral_add (hi_φ.const_mul K₁) (hi_q.const_mul K₂),
    integral_const_mul, integral_const_mul] at hmono

/-! ### Proposition 3.1: Lipschitz `L¹` stability of reconstructed bathymetry -/

private lemma le_channelRep_Icc_of_Ioo {a₁ a₂ c : ℝ} (hab : a₁ < a₂) {p : ENNReal} [Fact (1 ≤ p)]
    {u : TauCeti.W1p volume (channelOpens a₁ a₂) p}
    (hu : ∀ x ∈ Set.Ioo a₁ a₂, c ≤ channelRep hab u x) :
    ∀ x ∈ Set.Icc a₁ a₂, c ≤ channelRep hab u x := by
  have hcl : Set.Icc a₁ a₂ ⊆ {x | c ≤ channelRep hab u x} := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal hu (isClosed_le continuous_const (continuous_channelRep hab u))
  exact fun x hx ↦ hcl hx

private lemma le_lpNorm_top_of_forall_Ioo {a₁ a₂ c : ℝ} (hab : a₁ < a₂) {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a₁ a₂)))
    (hfc : ∀ x ∈ Set.Ioo a₁ a₂, c ≤ f x) :
    c ≤ lpNorm f ⊤ (volume.restrict (Set.Ioo a₁ a₂)) := by
  have hμ : volume.restrict (Set.Ioo a₁ a₂) ≠ 0 := by
    intro h0
    have hv : volume (Set.Ioo a₁ a₂) = 0 := by
      simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using
        congrArg (fun m : Measure ℝ ↦ m Set.univ) h0
    rw [Real.volume_Ioo] at hv
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hv
  have : (ae (volume.restrict (Set.Ioo a₁ a₂))).NeBot := ae_neBot.mpr hμ
  obtain ⟨x, hx, hle⟩ :=
    ((ae_restrict_mem measurableSet_Ioo).and (ae_le_lpNorm_exponent_top hf)).exists
  exact (hfc x hx).trans ((le_abs_self _).trans (Real.norm_eq_abs (f x) ▸ hle))

/-- Unconditional form of Proposition 3.1 (Equation (29)),
establishing `C₁, C₂, C₃ ≥ 0`, `C₄ > 0`, and Lipschitz `L¹` stability of the reconstructed bed
across all free surfaces `ζ, ζ̃ ∈ W^{1,∞}(I)` via `stabilityAmplification`. -/
theorem proposition_stability_unconditional {a₁ a₂ g ε β : ℝ} (hab : a₁ < a₂) (hg : 0 < g)
    (hε : 0 < ε) (hβ : 0 < β)
    {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    (hh_ge : ∀ x ∈ Set.Ioo a₁ a₂, ε ≤ channelRep hab (sobolevDepth a₁ a₂ ζ b) x)
    (hhTilde_ge : ∀ x ∈ Set.Ioo a₁ a₂, ε ≤ channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x)
    (hq_ge : ∀ x ∈ Set.Ioo a₁ a₂, β ≤ channelRep hab q x)
    (hqTilde_ge : ∀ x ∈ Set.Ioo a₁ a₂, β ≤ channelRep hab qTilde x) :
    0 ≤ stabilityConstC1 a₁ a₂ g ζ ∧
    0 ≤ stabilityConstC2 hab g β b bTilde ζ ζTilde ∧
    0 ≤ stabilityConstC3 hab g β bTilde q qTilde ζTilde ∧
    0 < stabilityConstC4 hab g β bTilde q ζTilde ∧
    lpNorm (TauCeti.W1p.value b - TauCeti.W1p.value bTilde) 1
        (volume.restrict (Set.Ioo a₁ a₂)) ≤
      stabilityAmplification hab g β b bTilde ζ ζTilde *
          stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde +
        (1 / β ^ 2) *
          lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x *
            (channelRep hab q x + channelRep hab qTilde x)) ⊤
            (volume.restrict (Set.Ioo a₁ a₂)) *
          lpNorm (TauCeti.W1p.value q - TauCeti.W1p.value qTilde) 1
            (volume.restrict (Set.Ioo a₁ a₂)) +
        lpNorm (TauCeti.W1p.value ζ - TauCeti.W1p.value ζTilde) 1
          (volume.restrict (Set.Ioo a₁ a₂)) ∧
    ‖TauCeti.W1p.value (b - bTilde)‖ ≤
      stabilityAmplification hab g β b bTilde ζ ζTilde *
          stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde +
        (1 / β ^ 2) *
          lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x *
            (channelRep hab q x + channelRep hab qTilde x)) ⊤
            (volume.restrict (Set.Ioo a₁ a₂)) *
          lpNorm (TauCeti.W1p.value q - TauCeti.W1p.value qTilde) 1
            (volume.restrict (Set.Ioo a₁ a₂)) +
        lpNorm (TauCeti.W1p.value ζ - TauCeti.W1p.value ζTilde) 1
          (volume.restrict (Set.Ioo a₁ a₂)) := by
  let h := sobolevDepth a₁ a₂ ζ b
  let hTilde := sobolevDepth a₁ a₂ ζTilde bTilde
  let μ := volume.restrict (Set.Ioo a₁ a₂)
  have hq_Icc : ∀ x ∈ Set.Icc a₁ a₂, 0 ≤ channelRep hab q x :=
    fun x hx ↦ hβ.le.trans (le_channelRep_Icc_of_Ioo hab hq_ge x hx)
  have hqT_Icc : ∀ x ∈ Set.Icc a₁ a₂, β ≤ channelRep hab qTilde x :=
    le_channelRep_Icc_of_Ioo hab hqTilde_ge
  have hC₁_nn : 0 ≤ stabilityConstC1 a₁ a₂ g ζ := by
    rw [stabilityConstC1_def]; exact mul_nonneg hg.le lpNorm_nonneg
  have hC₂_nn : 0 ≤ stabilityConstC2 hab g β b bTilde ζ ζTilde := by
    rw [stabilityConstC2_def]
    exact mul_nonneg (mul_nonneg (div_nonneg hg.le (sq_pos_of_pos hβ).le) lpNorm_nonneg)
      lpNorm_nonneg
  have hC₃_nn : 0 ≤ stabilityConstC3 hab g β bTilde q qTilde ζTilde := by
    rw [stabilityConstC3_def]
    exact mul_nonneg (mul_nonneg (div_nonneg hg.le (sq_pos_of_pos hβ).le) lpNorm_nonneg)
      lpNorm_nonneg
  have hm_hT : MemLp (channelRep hab hTilde) ⊤ μ :=
    memLp_channel_of_continuous (continuous_channelRep hab hTilde) ⊤
  have hm_q2 : MemLp (fun x ↦ (channelRep hab q x) ^ 2) ⊤ μ :=
    memLp_channel_of_continuous ((continuous_channelRep hab q).pow 2) ⊤
  have hm_hhT : MemLp (fun x ↦ channelRep hab h x * channelRep hab hTilde x) ⊤ μ :=
    memLp_channel_of_continuous
      ((continuous_channelRep hab h).mul (continuous_channelRep hab hTilde)) ⊤
  have hhT_pos : 0 < lpNorm (channelRep hab hTilde) ⊤ μ :=
    lt_of_lt_of_le hε (le_lpNorm_top_of_forall_Ioo hab hm_hT hhTilde_ge)
  have hq2_pos : 0 < lpNorm (fun x ↦ (channelRep hab q x) ^ 2) ⊤ μ :=
    lt_of_lt_of_le (sq_pos_of_pos hβ) (le_lpNorm_top_of_forall_Ioo hab hm_q2
      fun x hx ↦ pow_le_pow_left₀ hβ.le (hq_ge x hx) 2)
  have hH_pos : 0 < lpNorm (fun x ↦ channelRep hab h x * channelRep hab hTilde x) ⊤ μ :=
    lt_of_lt_of_le (mul_pos hε hε) (le_lpNorm_top_of_forall_Ioo hab hm_hhT
      fun x hx ↦ mul_le_mul (hh_ge x hx) (hhTilde_ge x hx) hε.le (hε.le.trans (hh_ge x hx)))
  have hC₄_pos : 0 < stabilityConstC4 hab g β bTilde q ζTilde := by
    rw [stabilityConstC4_def]
    exact mul_pos (mul_pos (div_pos hg (sq_pos_of_pos hβ)) hhT_pos) hq2_pos
  have hbot := bottom_l1Norm_le_phi hab hβ hsol hsolTilde hqT_Icc
  have hgron := phi_l1Norm_le_gronwall hab hg.le hβ hsol hsolTilde hq_Icc hqT_Icc
  let H := lpNorm (fun x ↦ channelRep hab h x * channelRep hab hTilde x) ⊤ μ
  let M := lpNorm (TauCeti.W1p.gradient ζ) ⊤ μ
  let E := stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde
  have hamp : (H / β ^ 2) * lpNorm (TauCeti.W1p.value φ - TauCeti.W1p.value φTilde) 1 μ ≤
      stabilityAmplification hab g β b bTilde ζ ζTilde * E := by
    by_cases hC₁ : stabilityConstC1 a₁ a₂ g ζ = 0
    · have hM0 : M = 0 := by
        rw [stabilityConstC1_def] at hC₁
        exact (mul_eq_zero.mp hC₁).resolve_left hg.ne'
      have hC₂0 : stabilityConstC2 hab g β b bTilde ζ ζTilde = 0 := by
        rw [stabilityConstC2_def]; change (g / β ^ 2) * M * H = 0; rw [hM0, mul_zero, zero_mul]
      simp only [hC₂0, ↓reduceIte] at hgron
      rw [stabilityAmplification_def]
      simp only [hC₁, ↓reduceIte]
      calc (H / β ^ 2) * lpNorm (TauCeti.W1p.value φ - TauCeti.W1p.value φTilde) 1 μ
          ≤ (H / β ^ 2) * (E * (a₂ - a₁)) :=
            mul_le_mul_of_nonneg_left hgron (div_nonneg hH_pos.le (sq_pos_of_pos hβ).le)
        _ = (H / β ^ 2) * (a₂ - a₁) * E := by ring
    · have hM_pos : 0 < M := by
        refine lt_of_le_of_ne lpNorm_nonneg fun h0 ↦ hC₁ ?_
        rw [stabilityConstC1_def]; change g * M = 0; rw [← h0, mul_zero]
      have hC₂_pos : 0 < stabilityConstC2 hab g β b bTilde ζ ζTilde := by
        rw [stabilityConstC2_def]
        exact mul_pos (mul_pos (div_pos hg (sq_pos_of_pos hβ)) hM_pos) hH_pos
      simp only [hC₂_pos.ne', ↓reduceIte] at hgron
      rw [stabilityAmplification_def]
      simp only [hC₁, ↓reduceIte, stabilityAmplificationPaper_def]
      calc (H / β ^ 2) * lpNorm (TauCeti.W1p.value φ - TauCeti.W1p.value φTilde) 1 μ
          ≤ (H / β ^ 2) * ((E / stabilityConstC2 hab g β b bTilde ζ ζTilde) *
              (Real.exp (stabilityConstC2 hab g β b bTilde ζ ζTilde * (a₂ - a₁)) - 1)) :=
            mul_le_mul_of_nonneg_left hgron (div_nonneg hH_pos.le (sq_pos_of_pos hβ).le)
        _ = (1 / stabilityConstC1 a₁ a₂ g ζ) *
              (Real.exp (stabilityConstC2 hab g β b bTilde ζ ζTilde * (a₂ - a₁)) - 1) * E := by
            rw [stabilityConstC1_def, stabilityConstC2_def]
            dsimp only [H, M, h, hTilde, μ] at hM_pos hH_pos ⊢
            field_simp [hg.ne', hβ.ne', hM_pos.ne', hH_pos.ne']
  have hmain : lpNorm (TauCeti.W1p.value b - TauCeti.W1p.value bTilde) 1 μ ≤
      stabilityAmplification hab g β b bTilde ζ ζTilde * E +
        (1 / β ^ 2) *
          lpNorm (fun x ↦ channelRep hab hTilde x *
            (channelRep hab q x + channelRep hab qTilde x)) ⊤ μ *
          lpNorm (TauCeti.W1p.value q - TauCeti.W1p.value qTilde) 1 μ +
        lpNorm (TauCeti.W1p.value ζ - TauCeti.W1p.value ζTilde) 1 μ := by
    dsimp only [H, E, h, hTilde, μ] at hbot hamp ⊢
    linarith
  have hnorm : ‖TauCeti.W1p.value (b - bTilde)‖ =
      lpNorm (TauCeti.W1p.value b - TauCeti.W1p.value bTilde) 1 μ := by
    rw [norm_value_sub_eq_lpNorm_channelRep_sub hab b bTilde,
      lpNorm_value_sub_eq_lpNorm_channelRep_sub hab b bTilde 1]
  exact ⟨hC₁_nn, hC₂_nn, hC₃_nn, hC₄_pos, hmain, hnorm ▸ hmain⟩

/-- Proposition 3.1 (Equation (29)) for non-flat free surface
`0 < ‖∂_x ζ‖_{L^∞(I)}`: establishes `C₁ > 0`, `C₂ > 0`, `C₃ ≥ 0` (with
`C₃ > 0 ↔ 0 < ‖∂_x ζ̃‖_{L^∞(I)}`), `C₄ > 0`, and the exact paper Lipschitz bound with
`stabilityAmplificationPaper`. -/
theorem proposition_stability {a₁ a₂ g ε β : ℝ} (hab : a₁ < a₂) (hg : 0 < g)
    (hε : 0 < ε) (hβ : 0 < β)
    {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    (hh_ge : ∀ x ∈ Set.Ioo a₁ a₂, ε ≤ channelRep hab (sobolevDepth a₁ a₂ ζ b) x)
    (hhTilde_ge : ∀ x ∈ Set.Ioo a₁ a₂, ε ≤ channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x)
    (hq_ge : ∀ x ∈ Set.Ioo a₁ a₂, β ≤ channelRep hab q x)
    (hqTilde_ge : ∀ x ∈ Set.Ioo a₁ a₂, β ≤ channelRep hab qTilde x)
    (hζ_nonflat : 0 < lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂))) :
    0 < stabilityConstC1 a₁ a₂ g ζ ∧
    0 < stabilityConstC2 hab g β b bTilde ζ ζTilde ∧
    0 ≤ stabilityConstC3 hab g β bTilde q qTilde ζTilde ∧
    0 < stabilityConstC4 hab g β bTilde q ζTilde ∧
    (0 < lpNorm (TauCeti.W1p.gradient ζTilde) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) ↔
      0 < stabilityConstC3 hab g β bTilde q qTilde ζTilde) ∧
    lpNorm (TauCeti.W1p.value b - TauCeti.W1p.value bTilde) 1
        (volume.restrict (Set.Ioo a₁ a₂)) ≤
      stabilityAmplificationPaper hab g β b bTilde ζ ζTilde *
          stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde +
        (1 / β ^ 2) *
          lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x *
            (channelRep hab q x + channelRep hab qTilde x)) ⊤
            (volume.restrict (Set.Ioo a₁ a₂)) *
          lpNorm (TauCeti.W1p.value q - TauCeti.W1p.value qTilde) 1
            (volume.restrict (Set.Ioo a₁ a₂)) +
        lpNorm (TauCeti.W1p.value ζ - TauCeti.W1p.value ζTilde) 1
          (volume.restrict (Set.Ioo a₁ a₂)) ∧
    ‖TauCeti.W1p.value (b - bTilde)‖ ≤
      stabilityAmplificationPaper hab g β b bTilde ζ ζTilde *
          stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde +
        (1 / β ^ 2) *
          lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x *
            (channelRep hab q x + channelRep hab qTilde x)) ⊤
            (volume.restrict (Set.Ioo a₁ a₂)) *
          lpNorm (TauCeti.W1p.value q - TauCeti.W1p.value qTilde) 1
            (volume.restrict (Set.Ioo a₁ a₂)) +
        lpNorm (TauCeti.W1p.value ζ - TauCeti.W1p.value ζTilde) 1
          (volume.restrict (Set.Ioo a₁ a₂)) := by
  obtain ⟨_, _, hC₃_nn, hC₄_pos, hmain, hnorm⟩ :=
    proposition_stability_unconditional hab hg hε hβ hsol hsolTilde hh_ge hhTilde_ge hq_ge
      hqTilde_ge
  let μ := volume.restrict (Set.Ioo a₁ a₂)
  have hC₁_pos : 0 < stabilityConstC1 a₁ a₂ g ζ := by
    rw [stabilityConstC1_def]; exact mul_pos hg hζ_nonflat
  have hm_hhT : MemLp (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζ b) x *
      channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x) ⊤ μ :=
    memLp_channel_of_continuous ((continuous_channelRep hab _).mul (continuous_channelRep hab _)) ⊤
  have hH_pos : 0 < lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζ b) x *
      channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x) ⊤ μ :=
    lt_of_lt_of_le (mul_pos hε hε) (le_lpNorm_top_of_forall_Ioo hab hm_hhT
      fun x hx ↦ mul_le_mul (hh_ge x hx) (hhTilde_ge x hx) hε.le (hε.le.trans (hh_ge x hx)))
  have hC₂_pos : 0 < stabilityConstC2 hab g β b bTilde ζ ζTilde := by
    rw [stabilityConstC2_def]
    exact mul_pos (mul_pos (div_pos hg (sq_pos_of_pos hβ)) hζ_nonflat) hH_pos
  have hm_hT : MemLp (channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde)) ⊤ μ :=
    memLp_channel_of_continuous (continuous_channelRep hab _) ⊤
  have hhT_pos : 0 < lpNorm (channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde)) ⊤ μ :=
    lt_of_lt_of_le hε (le_lpNorm_top_of_forall_Ioo hab hm_hT hhTilde_ge)
  have hm_ζT := memLp_top_gradient ζTilde
  have hm_ζTq : MemLp (fun x ↦ TauCeti.W1p.gradient ζTilde x *
      (channelRep hab q x + channelRep hab qTilde x)) ⊤ μ :=
    memLp_top_gradient_mul_continuous ζTilde
      ((continuous_channelRep hab q).add (continuous_channelRep hab qTilde))
  have hC₃_iff : 0 < lpNorm (TauCeti.W1p.gradient ζTilde) ⊤ μ ↔
      0 < stabilityConstC3 hab g β bTilde q qTilde ζTilde := by
    rw [stabilityConstC3_def]
    have hpref : 0 < (g / β ^ 2) *
        lpNorm (channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde)) ⊤ μ :=
      mul_pos (div_pos hg (sq_pos_of_pos hβ)) hhT_pos
    rw [mul_pos_iff_of_pos_left hpref, lpNorm_nonneg.lt_iff_ne', lpNorm_nonneg.lt_iff_ne',
      Ne, Ne, lpNorm_eq_zero hm_ζT ENNReal.top_ne_zero,
      lpNorm_eq_zero hm_ζTq ENNReal.top_ne_zero]
    refine not_congr ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · filter_upwards [h0] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      rw [hx, zero_mul]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, h0] with x hx hmul
      simp only [Pi.zero_apply] at hmul ⊢
      have hsum_pos : 0 < channelRep hab q x + channelRep hab qTilde x :=
        add_pos (lt_of_lt_of_le hβ (hq_ge x hx)) (lt_of_lt_of_le hβ (hqTilde_ge x hx))
      exact (mul_eq_zero.mp hmul).resolve_right hsum_pos.ne'
  rw [stabilityAmplification_eq_paper hab b bTilde ζ ζTilde hg hζ_nonflat] at hmain hnorm
  exact ⟨hC₁_pos, hC₂_pos, hC₃_nn, hC₄_pos, hC₃_iff, hmain, hnorm⟩

/-! ### Remark 3.7: Exponential sensitivity to free-surface roughness -/

/-- Amplification factor `C_{1,2}` viewed as a function of the free-surface slope norm
`M = ‖∂_x ζ‖_{L^∞(I)}` for fixed `a₁, a₂`, `g`, `β`, and depth product `H = ‖h h̃‖_{L^∞(I)}`. -/
def roughnessAmplification (a₁ a₂ g β H M : ℝ) : ℝ :=
  (1 / (g * M)) * (Real.exp ((g / β ^ 2) * M * H * (a₂ - a₁)) - 1)

theorem roughnessAmplification_def (a₁ a₂ g β H : ℝ) :
    roughnessAmplification a₁ a₂ g β H =
      fun M ↦ (1 / (g * M)) * (Real.exp ((g / β ^ 2) * M * H * (a₂ - a₁)) - 1) := by rfl

@[simp, grind =]
theorem roughnessAmplification_apply (a₁ a₂ g β H M : ℝ) :
    roughnessAmplification a₁ a₂ g β H M =
      (1 / (g * M)) * (Real.exp ((g / β ^ 2) * M * H * (a₂ - a₁)) - 1) := by rfl

/-- Evaluating `roughnessAmplification` at `H = ‖h h̃‖_{L^∞(I)}` and `M = ‖∂_x ζ‖_{L^∞(I)}`
recovers `stabilityAmplificationPaper`. -/
theorem stabilityAmplificationPaper_eq_roughnessAmplification {a₁ a₂ : ℝ} (hab : a₁ < a₂)
    (g β : ℝ) (b bTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    stabilityAmplificationPaper hab g β b bTilde ζ ζTilde =
      roughnessAmplification a₁ a₂ g β
        (lpNorm (fun x ↦ channelRep hab (sobolevDepth a₁ a₂ ζ b) x *
          channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x) ⊤
          (volume.restrict (Set.Ioo a₁ a₂)))
        (lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂))) := by
  rw [stabilityAmplificationPaper_def, stabilityConstC1_def, stabilityConstC2_def,
    roughnessAmplification_apply]

private lemma strictMonoOn_exp_sub_one_div :
    StrictMonoOn (fun u : ℝ ↦ (Real.exp u - 1) / u) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun u hu ↦ ?_
  · exact ((Real.continuous_exp.sub continuous_const).continuousOn).div continuousOn_id
      fun _ hx ↦ ne_of_gt hx
  · rw [interior_Ioi] at hu
    have hd : HasDerivAt (fun x : ℝ ↦ (Real.exp x - 1) / x)
        ((Real.exp u * u - (Real.exp u - 1) * 1) / u ^ 2) u :=
      ((Real.hasDerivAt_exp u).sub_const 1).div (hasDerivAt_id u) hu.ne'
    rw [hd.deriv]
    have hlt := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne'))
      (Real.exp_pos u)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hlt
    exact div_pos (by linarith) (sq_pos_of_pos hu)

private lemma tendsto_exp_sub_one_div_atTop :
    Filter.Tendsto (fun u : ℝ ↦ (Real.exp u - 1) / u) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (tendsto_id.atTop_div_const two_pos)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hnum : u ^ 2 / 2 ≤ Real.exp u - 1 := by linarith
  have hdiv := div_le_div_of_nonneg_right hnum hu_pos.le
  rwa [show (u ^ 2 / 2) / u = u / 2 by field_simp] at hdiv

/-- Remark 3.7 (L497–499): for `a₁ < a₂`, `g > 0`, `β > 0`, and `H > 0`, the
stability amplification factor `roughnessAmplification a₁ a₂ g β H` is strictly increasing on
`(0, ∞)` as a function of free-surface slope norm `M = ‖∂_x ζ‖_{L^∞(I)}`. -/
theorem strictMonoOn_roughnessAmplification {a₁ a₂ g β H : ℝ} (hab : a₁ < a₂) (hg : 0 < g)
    (hβ : 0 < β) (hH : 0 < H) :
    StrictMonoOn (roughnessAmplification a₁ a₂ g β H) (Set.Ioi 0) := by
  let α := (g / β ^ 2) * H * (a₂ - a₁)
  have hα : 0 < α := mul_pos (mul_pos (div_pos hg (sq_pos_of_pos hβ)) hH) (sub_pos.mpr hab)
  have hrewrite : ∀ M : ℝ, M ≠ 0 → roughnessAmplification a₁ a₂ g β H M =
      (α / g) * ((Real.exp (α * M) - 1) / (α * M)) := by
    intro M hM
    rw [roughnessAmplification_apply]
    have hexp : (g / β ^ 2) * M * H * (a₂ - a₁) = α * M := by dsimp [α]; ring
    rw [hexp]
    field_simp [hg.ne', hα.ne', hM]
  intro M₁ hM₁ M₂ hM₂ h12
  rw [hrewrite M₁ (ne_of_gt hM₁), hrewrite M₂ (ne_of_gt hM₂)]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_exp_sub_one_div (mul_pos hα hM₁) (mul_pos hα hM₂)
      (mul_lt_mul_of_pos_left h12 hα))
    (div_pos hα hg)

/-- Remark 3.7 (L497–499): as free-surface roughness `M = ‖∂_x ζ‖_{L^∞(I)} → +∞`,
the stability amplification factor `roughnessAmplification a₁ a₂ g β H M` tends to `+∞`. -/
theorem tendsto_roughnessAmplification_atTop {a₁ a₂ g β H : ℝ} (hab : a₁ < a₂) (hg : 0 < g)
    (hβ : 0 < β) (hH : 0 < H) :
    Filter.Tendsto (roughnessAmplification a₁ a₂ g β H) Filter.atTop Filter.atTop := by
  let α := (g / β ^ 2) * H * (a₂ - a₁)
  have hα : 0 < α := mul_pos (mul_pos (div_pos hg (sq_pos_of_pos hβ)) hH) (sub_pos.mpr hab)
  have hcomp : Filter.Tendsto (fun M ↦ (α / g) * ((Real.exp (α * M) - 1) / (α * M)))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos hα hg)
      (tendsto_exp_sub_one_div_atTop.comp (Filter.Tendsto.const_mul_atTop hα tendsto_id))
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
  rw [roughnessAmplification_apply]
  have hexp : (g / β ^ 2) * M * H * (a₂ - a₁) = α * M := by dsimp [α]; ring
  rw [hexp]
  field_simp [hg.ne', hα.ne', hM.ne']

/-! ### Flat-surface witness for `C₁ = C₂ = C₃ = 0` in Proposition 3.1 -/

/-- Constant-profile Sobolev solutions on `(0, 1)` with `g = ε = β = 1` satisfying every standing
hypothesis of Proposition 3.1 (`IsSobolevInverseSolution`, `h, h̃ ≥ 1`, `q, q̃ ≥ 1`) and distinct
beds `‖b - b̃‖_{L¹(0, 1)} = 1`, while `C₁ = C₂ = C₃ = 0` (so strict positivity `C₁, C₂, C₃ > 0`
fails and the classical denominator `C₁` in `C_{1,2}` vanishes when `∂_x ζ = 0`). -/
theorem counterexample_stability_constants_pos_flat_surface :
    ∃ (b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens 0 1) 1)
      (ζ ζTilde : TauCeti.W1p volume (channelOpens 0 1) ⊤),
      IsSobolevInverseSolution zero_lt_one 1 b q qt φ ζ ∧
      IsSobolevInverseSolution zero_lt_one 1 bTilde qTilde qtTilde φTilde ζTilde ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        1 ≤ channelRep zero_lt_one (sobolevDepth 0 1 ζ b) x ∧
        1 ≤ channelRep zero_lt_one (sobolevDepth 0 1 ζTilde bTilde) x ∧
        1 ≤ channelRep zero_lt_one q x ∧
        1 ≤ channelRep zero_lt_one qTilde x) ∧
      lpNorm (TauCeti.W1p.value b - TauCeti.W1p.value bTilde) 1
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) = 1 ∧
      stabilityConstC1 0 1 1 ζ = 0 ∧
      stabilityConstC2 zero_lt_one 1 1 b bTilde ζ ζTilde = 0 ∧
      stabilityConstC3 zero_lt_one 1 1 bTilde q qTilde ζTilde = 0 := by
  let b : TauCeti.W1p volume (channelOpens 0 1) 1 := TauCeti.W1p.const 0
  let bTilde : TauCeti.W1p volume (channelOpens 0 1) 1 := TauCeti.W1p.const 1
  let q : TauCeti.W1p volume (channelOpens 0 1) 1 := TauCeti.W1p.const 1
  let qt : TauCeti.W1p volume (channelOpens 0 1) 1 := TauCeti.W1p.const 0
  let φ : TauCeti.W1p volume (channelOpens 0 1) 1 := TauCeti.W1p.const (1 / 2)
  let φTilde : TauCeti.W1p volume (channelOpens 0 1) 1 := TauCeti.W1p.const 1
  let ζ : TauCeti.W1p volume (channelOpens 0 1) ⊤ := TauCeti.W1p.const 2
  have hgrad1 : ∀ c : ℝ,
      (TauCeti.W1p.gradient (TauCeti.W1p.const c : TauCeti.W1p volume (channelOpens 0 1) 1) :
        ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
    intro c
    rw [TauCeti.W1p.gradient_const]
    simpa only [coe_channelOpens] using
      (Lp.coeFn_zero ℝ 1 (volume.restrict ((channelOpens 0 1 : Opens ℝ) : Set ℝ)))
  have hgrad_top :
      (TauCeti.W1p.gradient ζ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
    dsimp [ζ]
    rw [TauCeti.W1p.gradient_const]
    simpa only [coe_channelOpens] using
      (Lp.coeFn_zero ℝ ⊤ (volume.restrict ((channelOpens 0 1 : Opens ℝ) : Set ℝ)))
  have hnorm_ζ : lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) = 0 := by
    rw [lpNorm_congr_ae hgrad_top, lpNorm_zero]
  refine ⟨b, bTilde, q, q, qt, qt, φ, φTilde, ζ, ζ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSobolevInverseSolution_iff]
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_, ?_⟩
    · simp only [b, ζ, channelRep_sobolevDepth, channelRep_const_apply]; norm_num
    · simp only [b, q, φ, ζ, channelRep_sobolevDepth, channelRep_const_apply]; norm_num
    · filter_upwards [hgrad1 (1 / 2), hgrad_top] with x hφx hζx
      simp only [q, qt, φ, Pi.zero_apply, channelRep_const_apply] at hφx hζx ⊢
      rw [hφx, hζx]; norm_num
  · rw [isSobolevInverseSolution_iff]
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_, ?_⟩
    · simp only [bTilde, ζ, channelRep_sobolevDepth, channelRep_const_apply]; norm_num
    · simp only [bTilde, q, φTilde, ζ, channelRep_sobolevDepth, channelRep_const_apply]; norm_num
    · filter_upwards [hgrad1 1, hgrad_top] with x hφx hζx
      simp only [q, qt, φTilde, Pi.zero_apply, channelRep_const_apply] at hφx hζx ⊢
      rw [hφx, hζx]; norm_num
  · intro x _
    simp only [b, bTilde, q, ζ, channelRep_sobolevDepth, channelRep_const_apply]
    norm_num
  · rw [lpNorm_value_sub_eq_lpNorm_channelRep_sub zero_lt_one b bTilde 1]
    have hdiff : channelRep zero_lt_one b - channelRep zero_lt_one bTilde = fun _ ↦ (-1 : ℝ) := by
      ext x; simp only [b, bTilde, Pi.sub_apply, channelRep_const_apply]; norm_num
    rw [hdiff, lpNorm_const' one_ne_zero ENNReal.one_ne_top (-1 : ℝ),
      Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  · rw [stabilityConstC1_def, hnorm_ζ, mul_zero]
  · rw [stabilityConstC2_def, hnorm_ζ, mul_zero, zero_mul]
  · rw [stabilityConstC3_def]
    have h0 : (fun x ↦ TauCeti.W1p.gradient ζ x *
        (channelRep zero_lt_one q x + channelRep zero_lt_one q x)) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) 1)] (0 : ℝ → ℝ) := by
      filter_upwards [hgrad_top] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      rw [hx, zero_mul]
    rw [lpNorm_congr_ae h0, lpNorm_zero, mul_zero]

end Papers.arxiv_2510_03505
