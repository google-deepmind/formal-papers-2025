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

public import Papers.arxiv_2510_03505.Stability
import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Appendix A Gradient, Volterra, and Grönwall Perturbation Estimates

This module formalizes the Appendix A perturbation estimates of Lamsahel Noureddine and Carole
Rosier, *"A Direct Approach for Detection of Bottom Topography in Shallow Water"*,
`arXiv:2510.03505v1`, under standard Lean axioms.

Building on `Papers.«arxiv-2510.03505».Stability`, we establish the pointwise almost-everywhere
ODE gradient difference bound, integrated gradient difference bound, upstream Cauchy-trace
perturbation bound, integral Volterra inequality on `|φ - φ̃|`, almost-everywhere and `L¹`
Grönwall estimates on `φ - φ̃`, and the algebraic decomposition of water-depth perturbations
`h - h̃`.

## Main declarations

* `Papers.«arxiv-2510.03505».phi_sub_gradient_ae_le`,
  `Papers.«arxiv-2510.03505».integral_abs_phi_sub_gradient_le`,
  `Papers.«arxiv-2510.03505».abs_upstreamTrace_phi_sub_le`,
  `Papers.«arxiv-2510.03505».abs_phi_sub_le_error_add_integral`: Appendix A gradient,
  upstream-trace, and integral Volterra perturbation bounds.
* `Papers.«arxiv-2510.03505».abs_phi_sub_ae_le_mul_exp`,
  `Papers.«arxiv-2510.03505».phi_l1Norm_le_gronwall`,
  `Papers.«arxiv-2510.03505».phi_l1Norm_le_gronwall_paper`,
  `Papers.«arxiv-2510.03505».channelRep_sobolevDepth_sub_eq`: Grönwall pointwise and `L¹` bounds on
  `φ - φ̃` and algebraic water-depth perturbation identity.

## Source correspondence

* `Inverse_p_SW.tex`, `arXiv:2510.03505v1`:
  Appendix A (Equations (56)–(59), L972–1039).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03505

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

local instance instIsFiniteMeasureRestrictChannelOpensAppendix (a₁ a₂ : ℝ) :
    IsFiniteMeasure (volume.restrict ((channelOpens a₁ a₂ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-! ### Appendix A gradient and upstream-trace bounds -/

private lemma gradient_sub_ae {a₁ a₂ : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    (u v : TauCeti.W1p volume (channelOpens a₁ a₂) p) :
    (TauCeti.W1p.gradient (u - v) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a₁ a₂)]
      fun x ↦ TauCeti.W1p.gradient u x - TauCeti.W1p.gradient v x := by
  rw [TauCeti.W1p.gradient_sub]
  simpa only [coe_channelOpens, Pi.sub_def] using
    Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)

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

private lemma setIntegral_abs_sub_le_lpNorm_one {a₁ a₂ x : ℝ} (hx : x ∈ Set.Icc a₁ a₂)
    {f : ℝ → ℝ} (hf : MemLp f 1 (volume.restrict (Set.Ioo a₁ a₂))) :
    (∫ y in Set.Ioo a₁ x, |f y|) ≤ lpNorm f 1 (volume.restrict (Set.Ioo a₁ a₂)) := by
  have hint : IntegrableOn (fun y ↦ |f y|) (Set.Ioo a₁ a₂) volume :=
    (memLp_one_iff_integrable.mp hf).abs
  calc
    (∫ y in Set.Ioo a₁ x, |f y|) ≤ ∫ y in Set.Ioo a₁ a₂, |f y| :=
      setIntegral_mono_set hint (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Set.Ioo_subset_Ioo_right hx.2).eventuallySubset
    _ = lpNorm f 1 (volume.restrict (Set.Ioo a₁ a₂)) := by
      rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
      simp only [Real.norm_eq_abs]

/-- Pointwise almost-everywhere bound on `|∂_x (φ - φ̃)|` across `(a₁, a₂)` obtained by
subtracting the exact and perturbed Sobolev inverse momentum-flux ODEs. -/
theorem phi_sub_gradient_ae_le {a₁ a₂ g β : ℝ} (hab : a₁ < a₂) (hg : 0 ≤ g) (hβ : 0 < β)
    {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    (hqTilde : ∀ x ∈ Set.Icc a₁ a₂, β ≤ channelRep hab qTilde x) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo a₁ a₂),
      |TauCeti.W1p.gradient (φ - φTilde) x| ≤
        g * |TauCeti.W1p.gradient ζ x| *
          (channelRep hab (sobolevDepth a₁ a₂ ζ b) x *
            channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x / β ^ 2) *
          |channelRep hab φ x - channelRep hab φTilde x| +
        g * (channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x / β ^ 2) *
          (|TauCeti.W1p.gradient ζTilde x| *
            |channelRep hab q x + channelRep hab qTilde x| *
            |channelRep hab q x - channelRep hab qTilde x| +
            (channelRep hab q x) ^ 2 *
              |TauCeti.W1p.gradient (ζ - ζTilde) x|) +
        |channelRep hab qt x - channelRep hab qtTilde x| := by
  obtain ⟨hsol_h, hsol_φ, hsol_ode⟩ := isSobolevInverseSolution_iff.mp hsol
  obtain ⟨hsolT_h, hsolT_φ, hsolT_ode⟩ := isSobolevInverseSolution_iff.mp hsolTilde
  filter_upwards [ae_restrict_mem measurableSet_Ioo, gradient_sub_ae φ φTilde,
    gradient_sub_ae ζ ζTilde, hsol_ode, hsolT_ode] with x hx hgradφ hgradζ hode hodeTilde
  have hxIcc : x ∈ Set.Icc a₁ a₂ := Set.Ioo_subset_Icc_self hx
  obtain ⟨hφ_pos, hφ_eq⟩ := hsol_φ x hxIcc
  obtain ⟨hφT_pos, hφT_eq⟩ := hsolT_φ x hxIcc
  let hx_val := channelRep hab (sobolevDepth a₁ a₂ ζ b) x
  let hTx_val := channelRep hab (sobolevDepth a₁ a₂ ζTilde bTilde) x
  let qx := channelRep hab q x
  let qTx := channelRep hab qTilde x
  let φx := channelRep hab φ x
  let φTx := channelRep hab φTilde x
  have hh_pos : 0 < hx_val := hsol_h x hxIcc
  have hhT_pos : 0 < hTx_val := hsolT_h x hxIcc
  have hφ_eq' : φx = qx ^ 2 / hx_val := hφ_eq
  have hφT_eq' : φTx = qTx ^ 2 / hTx_val := hφT_eq
  have hq_ne : qx ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_div] at hφ_eq'
    exact hφ_pos.ne' hφ_eq'
  have hqT_ge : β ≤ qTx := hqTilde x hxIcc
  have hqT_pos : 0 < qTx := lt_of_lt_of_le hβ hqT_ge
  have hβ2_le : β ^ 2 ≤ qTx ^ 2 := pow_le_pow_left₀ hβ.le hqT_ge 2
  have hβ2_pos : 0 < β ^ 2 := sq_pos_of_pos hβ
  have hident : TauCeti.W1p.gradient (φ - φTilde) x =
      (-g * TauCeti.W1p.gradient ζ x * (hx_val * hTx_val / qTx ^ 2) * (φTx - φx) +
        g * (hTx_val / qTx ^ 2) *
          (TauCeti.W1p.gradient ζTilde x * (qTx + qx) * (qTx - qx) -
            qx ^ 2 * TauCeti.W1p.gradient (ζ - ζTilde) x)) -
        (channelRep hab qt x - channelRep hab qtTilde x) := by
    rw [hgradφ, hgradζ, hode, hodeTilde]
    change -g * (TauCeti.W1p.gradient ζ x * qx ^ 2 / φx) - channelRep hab qt x -
        (-g * (TauCeti.W1p.gradient ζTilde x * qTx ^ 2 / φTx) - channelRep hab qtTilde x) = _
    rw [hφ_eq', hφT_eq']
    field_simp [hh_pos.ne', hhT_pos.ne', hq_ne, hqT_pos.ne']
    ring
  rw [hident]
  have hinv_le : 1 / qTx ^ 2 ≤ 1 / β ^ 2 := one_div_le_one_div_of_le hβ2_pos hβ2_le
  have ht1 : |-g * TauCeti.W1p.gradient ζ x * (hx_val * hTx_val / qTx ^ 2) * (φTx - φx)| ≤
      g * |TauCeti.W1p.gradient ζ x| * (hx_val * hTx_val / β ^ 2) * |φx - φTx| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hg,
      abs_of_pos (div_pos (mul_pos hh_pos hhT_pos) (sq_pos_of_pos hqT_pos)), abs_sub_comm φTx φx]
    gcongr
  have ht2 : |g * (hTx_val / qTx ^ 2) *
        (TauCeti.W1p.gradient ζTilde x * (qTx + qx) * (qTx - qx) -
          qx ^ 2 * TauCeti.W1p.gradient (ζ - ζTilde) x)| ≤
      g * (hTx_val / β ^ 2) *
        (|TauCeti.W1p.gradient ζTilde x| * |qx + qTx| * |qx - qTx| +
          qx ^ 2 * |TauCeti.W1p.gradient (ζ - ζTilde) x|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hg,
      abs_of_pos (div_pos hhT_pos (sq_pos_of_pos hqT_pos))]
    have hsub_abs : |TauCeti.W1p.gradient ζTilde x * (qTx + qx) * (qTx - qx) -
          qx ^ 2 * TauCeti.W1p.gradient (ζ - ζTilde) x| ≤
        |TauCeti.W1p.gradient ζTilde x| * |qx + qTx| * |qx - qTx| +
          qx ^ 2 * |TauCeti.W1p.gradient (ζ - ζTilde) x| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg qx), add_comm qTx qx,
        abs_sub_comm qTx qx]
    have hdiv_le : hTx_val / qTx ^ 2 ≤ hTx_val / β ^ 2 := by gcongr
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le hg) hsub_abs (abs_nonneg _)
      (mul_nonneg hg (div_nonneg hhT_pos.le hβ2_pos.le))
  linarith [abs_sub (-g * TauCeti.W1p.gradient ζ x * (hx_val * hTx_val / qTx ^ 2) * (φTx - φx) +
      g * (hTx_val / qTx ^ 2) *
        (TauCeti.W1p.gradient ζTilde x * (qTx + qx) * (qTx - qx) -
          qx ^ 2 * TauCeti.W1p.gradient (ζ - ζTilde) x))
    (channelRep hab qt x - channelRep hab qtTilde x),
    abs_add_le (-g * TauCeti.W1p.gradient ζ x * (hx_val * hTx_val / qTx ^ 2) * (φTx - φx))
      (g * (hTx_val / qTx ^ 2) *
        (TauCeti.W1p.gradient ζTilde x * (qTx + qx) * (qTx - qx) -
          qx ^ 2 * TauCeti.W1p.gradient (ζ - ζTilde) x))]

/-- Integrated gradient difference bound across `(a₁, x)` for any `x ∈ [a₁, a₂]`, controlling
`∫_{a₁}^x |∂_x (φ - φ̃)|` in terms of `C₂ ∫_{a₁}^x |φ - φ̃|` and the `L¹` measurement errors. -/
theorem integral_abs_phi_sub_gradient_le {a₁ a₂ g β : ℝ} (hab : a₁ < a₂) (hg : 0 ≤ g)
    (hβ : 0 < β) {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    (hqTilde : ∀ x ∈ Set.Icc a₁ a₂, β ≤ channelRep hab qTilde x)
    {x : ℝ} (hx : x ∈ Set.Icc a₁ a₂) :
    (∫ y in a₁..x, |TauCeti.W1p.gradient (φ - φTilde) y|) ≤
      stabilityConstC2 hab g β b bTilde ζ ζTilde *
          (∫ y in a₁..x, |channelRep hab φ y - channelRep hab φTilde y|) +
        stabilityConstC3 hab g β bTilde q qTilde ζTilde *
          lpNorm (channelRep hab q - channelRep hab qTilde) 1 (volume.restrict (Set.Ioo a₁ a₂)) +
        stabilityConstC4 hab g β bTilde q ζTilde *
          lpNorm (TauCeti.W1p.gradient (ζ - ζTilde)) 1 (volume.restrict (Set.Ioo a₁ a₂)) +
        lpNorm (channelRep hab qt - channelRep hab qtTilde) 1
          (volume.restrict (Set.Ioo a₁ a₂)) := by
  let h := sobolevDepth a₁ a₂ ζ b
  let hTilde := sobolevDepth a₁ a₂ ζTilde bTilde
  have hsub : Set.Ioo a₁ x ⊆ Set.Ioo a₁ a₂ := Set.Ioo_subset_Ioo_right hx.2
  have hm_ζ := memLp_top_gradient ζ
  have hm_hhT : MemLp (fun y ↦ channelRep hab h y * channelRep hab hTilde y) ⊤
      (volume.restrict (Set.Ioo a₁ a₂)) :=
    memLp_channel_of_continuous
      ((continuous_channelRep hab h).mul (continuous_channelRep hab hTilde)) ⊤
  have hm_hT : MemLp (channelRep hab hTilde) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) :=
    memLp_channel_of_continuous (continuous_channelRep hab hTilde) ⊤
  have hm_ζTq : MemLp (fun y ↦ TauCeti.W1p.gradient ζTilde y *
      (channelRep hab q y + channelRep hab qTilde y)) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) :=
    memLp_top_gradient_mul_continuous ζTilde
      ((continuous_channelRep hab q).add (continuous_channelRep hab qTilde))
  have hm_q2 : MemLp (fun y ↦ (channelRep hab q y) ^ 2) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) :=
    memLp_channel_of_continuous ((continuous_channelRep hab q).pow 2) ⊤
  have hm_φdiff : MemLp (fun y ↦ |channelRep hab φ y - channelRep hab φTilde y|) 1
      (volume.restrict (Set.Ioo a₁ a₂)) :=
    memLp_channel_of_continuous
      (((continuous_channelRep hab φ).sub (continuous_channelRep hab φTilde)).abs) 1
  have hm_qdiff : MemLp (channelRep hab q - channelRep hab qTilde) 1
      (volume.restrict (Set.Ioo a₁ a₂)) :=
    memLp_channel_of_continuous
      ((continuous_channelRep hab q).sub (continuous_channelRep hab qTilde)) 1
  have hm_ζdiff : MemLp (TauCeti.W1p.gradient (ζ - ζTilde)) 1
      (volume.restrict (Set.Ioo a₁ a₂)) :=
    (memLp_top_gradient (ζ - ζTilde)).mono_exponent le_top
  have hm_qtdiff : MemLp (channelRep hab qt - channelRep hab qtTilde) 1
      (volume.restrict (Set.Ioo a₁ a₂)) :=
    memLp_channel_of_continuous
      ((continuous_channelRep hab qt).sub (continuous_channelRep hab qtTilde)) 1
  have hpointwise : ∀ᵐ y ∂volume.restrict (Set.Ioo a₁ a₂),
      |TauCeti.W1p.gradient (φ - φTilde) y| ≤
        stabilityConstC2 hab g β b bTilde ζ ζTilde *
            |channelRep hab φ y - channelRep hab φTilde y| +
          stabilityConstC3 hab g β bTilde q qTilde ζTilde *
            |channelRep hab q y - channelRep hab qTilde y| +
          stabilityConstC4 hab g β bTilde q ζTilde *
            |TauCeti.W1p.gradient (ζ - ζTilde) y| +
          |channelRep hab qt y - channelRep hab qtTilde y| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      phi_sub_gradient_ae_le hab hg hβ hsol hsolTilde hqTilde,
      ae_le_lpNorm_exponent_top hm_ζ, ae_le_lpNorm_exponent_top hm_hhT,
      ae_le_lpNorm_exponent_top hm_hT, ae_le_lpNorm_exponent_top hm_ζTq,
      ae_le_lpNorm_exponent_top hm_q2] with y hy hgrad hb_ζ hb_hhT hb_hT hb_ζTq hb_q2
    have hyIcc : y ∈ Set.Icc a₁ a₂ := Set.Ioo_subset_Icc_self hy
    have hh_nn : 0 ≤ channelRep hab h y := ((isSobolevInverseSolution_iff.mp hsol).1 y hyIcc).le
    have hhT_nn : 0 ≤ channelRep hab hTilde y :=
      ((isSobolevInverseSolution_iff.mp hsolTilde).1 y hyIcc).le
    simp only [Real.norm_eq_abs] at hb_ζ hb_hhT hb_hT hb_ζTq hb_q2
    rw [abs_of_nonneg (mul_nonneg hh_nn hhT_nn)] at hb_hhT
    rw [abs_of_nonneg hhT_nn] at hb_hT
    rw [abs_of_nonneg (sq_nonneg _)] at hb_q2
    rw [abs_mul] at hb_ζTq
    have hc2 : g * |TauCeti.W1p.gradient ζ y| *
          (channelRep hab h y * channelRep hab hTilde y / β ^ 2) ≤
        stabilityConstC2 hab g β b bTilde ζ ζTilde := by
      rw [stabilityConstC2_def]
      change g * |TauCeti.W1p.gradient ζ y| *
            (channelRep hab h y * channelRep hab hTilde y / β ^ 2) ≤
          (g / β ^ 2) * lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ channelRep hab h z * channelRep hab hTilde z) ⊤
              (volume.restrict (Set.Ioo a₁ a₂))
      have h1 : g * |TauCeti.W1p.gradient ζ y| *
            (channelRep hab h y * channelRep hab hTilde y) ≤
          g * lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ channelRep hab h z * channelRep hab hTilde z) ⊤
              (volume.restrict (Set.Ioo a₁ a₂)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb_ζ hg) hb_hhT (mul_nonneg hh_nn hhT_nn)
          (mul_nonneg hg lpNorm_nonneg)
      have h2 := div_le_div_of_nonneg_right h1 (sq_pos_of_pos hβ).le
      linarith [show g * |TauCeti.W1p.gradient ζ y| *
            (channelRep hab h y * channelRep hab hTilde y / β ^ 2) =
          (g * |TauCeti.W1p.gradient ζ y| *
            (channelRep hab h y * channelRep hab hTilde y)) / β ^ 2 by ring,
        show (g * lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ channelRep hab h z * channelRep hab hTilde z) ⊤
              (volume.restrict (Set.Ioo a₁ a₂))) / β ^ 2 =
          (g / β ^ 2) * lpNorm (TauCeti.W1p.gradient ζ) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ channelRep hab h z * channelRep hab hTilde z) ⊤
              (volume.restrict (Set.Ioo a₁ a₂)) by ring]
    have hc3 : g * (channelRep hab hTilde y / β ^ 2) *
          (|TauCeti.W1p.gradient ζTilde y| *
            |channelRep hab q y + channelRep hab qTilde y|) ≤
        stabilityConstC3 hab g β bTilde q qTilde ζTilde := by
      rw [stabilityConstC3_def]
      change g * (channelRep hab hTilde y / β ^ 2) *
            (|TauCeti.W1p.gradient ζTilde y| *
              |channelRep hab q y + channelRep hab qTilde y|) ≤
          (g / β ^ 2) * lpNorm (channelRep hab hTilde) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ TauCeti.W1p.gradient ζTilde z *
              (channelRep hab q z + channelRep hab qTilde z)) ⊤
              (volume.restrict (Set.Ioo a₁ a₂))
      have h1 : channelRep hab hTilde y *
            (|TauCeti.W1p.gradient ζTilde y| *
              |channelRep hab q y + channelRep hab qTilde y|) ≤
          lpNorm (channelRep hab hTilde) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ TauCeti.W1p.gradient ζTilde z *
              (channelRep hab q z + channelRep hab qTilde z)) ⊤
              (volume.restrict (Set.Ioo a₁ a₂)) :=
        mul_le_mul hb_hT hb_ζTq (mul_nonneg (abs_nonneg _) (abs_nonneg _)) lpNorm_nonneg
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hg (sq_pos_of_pos hβ).le)
      linarith [show g * (channelRep hab hTilde y / β ^ 2) *
            (|TauCeti.W1p.gradient ζTilde y| *
              |channelRep hab q y + channelRep hab qTilde y|) =
          (g / β ^ 2) * (channelRep hab hTilde y *
            (|TauCeti.W1p.gradient ζTilde y| *
              |channelRep hab q y + channelRep hab qTilde y|)) by ring,
        show (g / β ^ 2) * (lpNorm (channelRep hab hTilde) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ TauCeti.W1p.gradient ζTilde z *
              (channelRep hab q z + channelRep hab qTilde z)) ⊤
              (volume.restrict (Set.Ioo a₁ a₂))) =
          (g / β ^ 2) * lpNorm (channelRep hab hTilde) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ TauCeti.W1p.gradient ζTilde z *
              (channelRep hab q z + channelRep hab qTilde z)) ⊤
              (volume.restrict (Set.Ioo a₁ a₂)) by ring]
    have hc4 : g * (channelRep hab hTilde y / β ^ 2) * (channelRep hab q y) ^ 2 ≤
        stabilityConstC4 hab g β bTilde q ζTilde := by
      rw [stabilityConstC4_def]
      change g * (channelRep hab hTilde y / β ^ 2) * (channelRep hab q y) ^ 2 ≤
          (g / β ^ 2) * lpNorm (channelRep hab hTilde) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ (channelRep hab q z) ^ 2) ⊤ (volume.restrict (Set.Ioo a₁ a₂))
      have h1 : channelRep hab hTilde y * (channelRep hab q y) ^ 2 ≤
          lpNorm (channelRep hab hTilde) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ (channelRep hab q z) ^ 2) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) :=
        mul_le_mul hb_hT hb_q2 (sq_nonneg _) lpNorm_nonneg
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hg (sq_pos_of_pos hβ).le)
      linarith [show g * (channelRep hab hTilde y / β ^ 2) * (channelRep hab q y) ^ 2 =
          (g / β ^ 2) * (channelRep hab hTilde y * (channelRep hab q y) ^ 2) by ring,
        show (g / β ^ 2) * (lpNorm (channelRep hab hTilde) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ (channelRep hab q z) ^ 2) ⊤ (volume.restrict (Set.Ioo a₁ a₂))) =
          (g / β ^ 2) * lpNorm (channelRep hab hTilde) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) *
            lpNorm (fun z ↦ (channelRep hab q z) ^ 2) ⊤ (volume.restrict (Set.Ioo a₁ a₂)) by ring]
    refine hgrad.trans ?_
    have hmul2 := mul_le_mul_of_nonneg_right hc2 (abs_nonneg (channelRep hab φ y -
      channelRep hab φTilde y))
    have hmul3 := mul_le_mul_of_nonneg_right hc3 (abs_nonneg (channelRep hab q y -
      channelRep hab qTilde y))
    have hmul4 := mul_le_mul_of_nonneg_right hc4
      (abs_nonneg (TauCeti.W1p.gradient (ζ - ζTilde) y))
    linarith
  have hint_lhs : IntegrableOn (fun y ↦ |TauCeti.W1p.gradient (φ - φTilde) y|)
      (Set.Ioo a₁ x) volume := by
    have hlp : IntegrableOn (TauCeti.W1p.gradient (φ - φTilde)) (Set.Ioo a₁ a₂) volume := by
      simpa only [IntegrableOn, coe_channelOpens] using
        (Lp.memLp (TauCeti.W1p.gradient (φ - φTilde))).integrable le_rfl
    exact IntegrableOn.mono_set hlp.abs hsub
  have hint_φ : IntegrableOn (fun y ↦ |channelRep hab φ y - channelRep hab φTilde y|)
      (Set.Ioo a₁ x) volume := IntegrableOn.mono_set (memLp_one_iff_integrable.mp hm_φdiff) hsub
  have hint_q : IntegrableOn (fun y ↦ |channelRep hab q y - channelRep hab qTilde y|)
      (Set.Ioo a₁ x) volume :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.mp hm_qdiff).abs hsub
  have hint_ζ : IntegrableOn (fun y ↦ |TauCeti.W1p.gradient (ζ - ζTilde) y|)
      (Set.Ioo a₁ x) volume :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.mp hm_ζdiff).abs hsub
  have hint_qt : IntegrableOn (fun y ↦ |channelRep hab qt y - channelRep hab qtTilde y|)
      (Set.Ioo a₁ x) volume :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.mp hm_qtdiff).abs hsub
  let C₂ := stabilityConstC2 hab g β b bTilde ζ ζTilde
  let C₃ := stabilityConstC3 hab g β bTilde q qTilde ζTilde
  let C₄ := stabilityConstC4 hab g β bTilde q ζTilde
  have hC₃_nn : 0 ≤ C₃ := by
    dsimp [C₃]; rw [stabilityConstC3_def]
    exact mul_nonneg (mul_nonneg (div_nonneg hg (sq_pos_of_pos hβ).le) lpNorm_nonneg) lpNorm_nonneg
  have hC₄_nn : 0 ≤ C₄ := by
    dsimp [C₄]; rw [stabilityConstC4_def]
    exact mul_nonneg (mul_nonneg (div_nonneg hg (sq_pos_of_pos hβ).le) lpNorm_nonneg) lpNorm_nonneg
  rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
  have hint_12 : IntegrableOn
      (fun y ↦ C₂ * |channelRep hab φ y - channelRep hab φTilde y| +
        C₃ * |channelRep hab q y - channelRep hab qTilde y|) (Set.Ioo a₁ x) volume :=
    (hint_φ.const_mul C₂).add (hint_q.const_mul C₃)
  have hint_123 : IntegrableOn
      (fun y ↦ C₂ * |channelRep hab φ y - channelRep hab φTilde y| +
        C₃ * |channelRep hab q y - channelRep hab qTilde y| +
        C₄ * |TauCeti.W1p.gradient (ζ - ζTilde) y|) (Set.Ioo a₁ x) volume :=
    hint_12.add (hint_ζ.const_mul C₄)
  have hint_rhs : IntegrableOn
      (fun y ↦ C₂ * |channelRep hab φ y - channelRep hab φTilde y| +
        C₃ * |channelRep hab q y - channelRep hab qTilde y| +
        C₄ * |TauCeti.W1p.gradient (ζ - ζTilde) y| +
        |channelRep hab qt y - channelRep hab qtTilde y|) (Set.Ioo a₁ x) volume :=
    hint_123.add hint_qt
  have hmono := integral_mono_ae hint_lhs hint_rhs
    (ae_mono (Measure.restrict_mono hsub le_rfl) hpointwise)
  rw [integral_add hint_123 hint_qt, integral_add hint_12 (hint_ζ.const_mul C₄),
    integral_add (hint_φ.const_mul C₂) (hint_q.const_mul C₃),
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have hbq := mul_le_mul_of_nonneg_left (setIntegral_abs_sub_le_lpNorm_one hx hm_qdiff) hC₃_nn
  have hbζ := mul_le_mul_of_nonneg_left (setIntegral_abs_sub_le_lpNorm_one hx hm_ζdiff) hC₄_nn
  have hbqt := setIntegral_abs_sub_le_lpNorm_one hx hm_qtdiff
  simp only [Pi.sub_apply] at hbq hbqt
  dsimp only [C₂, C₃, C₄] at hmono hbq hbζ
  linarith

/-- Upstream boundary perturbation estimate for `|φ(a₁) - φ̃(a₁)|` in terms of the inlet errors
`|b(a₁) - b̃(a₁)|`, `|ζ(a₁) - ζ̃(a₁)|`, and `|q(a₁) - q̃(a₁)|`. -/
theorem abs_upstreamTrace_phi_sub_le {a₁ a₂ g : ℝ} (hab : a₁ < a₂)
    {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    (hq_nn : 0 ≤ upstreamTrace hab q) (hqTilde_nn : 0 ≤ upstreamTrace hab qTilde) :
    let h := sobolevDepth a₁ a₂ ζ b
    let hTilde := sobolevDepth a₁ a₂ ζTilde bTilde
    |upstreamTrace hab φ - upstreamTrace hab φTilde| ≤
      ((upstreamTrace hab q) ^ 2 / (upstreamTrace hab h * upstreamTrace hab hTilde)) *
          (|upstreamTrace hab b - upstreamTrace hab bTilde| +
            |upstreamTrace hab ζ - upstreamTrace hab ζTilde|) +
        ((upstreamTrace hab q + upstreamTrace hab qTilde) / upstreamTrace hab hTilde) *
          |upstreamTrace hab q - upstreamTrace hab qTilde| := by
  intro h hTilde
  have ha₁ : a₁ ∈ Set.Icc a₁ a₂ := Set.left_mem_Icc.mpr hab.le
  have hh_pos : 0 < upstreamTrace hab h := by
    rw [← channelRep_upstream]; exact (isSobolevInverseSolution_iff.mp hsol).1 a₁ ha₁
  have hhT_pos : 0 < upstreamTrace hab hTilde := by
    rw [← channelRep_upstream]; exact (isSobolevInverseSolution_iff.mp hsolTilde).1 a₁ ha₁
  rw [upstreamTrace_phi_of_isSobolevInverseSolution hsol,
    upstreamTrace_phi_of_isSobolevInverseSolution hsolTilde]
  have hid : (upstreamTrace hab q) ^ 2 / upstreamTrace hab h -
        (upstreamTrace hab qTilde) ^ 2 / upstreamTrace hab hTilde =
      ((upstreamTrace hab q) ^ 2 / (upstreamTrace hab h * upstreamTrace hab hTilde)) *
          ((upstreamTrace hab b - upstreamTrace hab bTilde) -
            (upstreamTrace hab ζ - upstreamTrace hab ζTilde)) +
        ((upstreamTrace hab q + upstreamTrace hab qTilde) / upstreamTrace hab hTilde) *
          (upstreamTrace hab q - upstreamTrace hab qTilde) := by
    have hh_eq := upstreamTrace_sobolevDepth hab ζ b
    have hhT_eq := upstreamTrace_sobolevDepth hab ζTilde bTilde
    change (upstreamTrace hab q) ^ 2 / upstreamTrace hab h -
        (upstreamTrace hab qTilde) ^ 2 / upstreamTrace hab hTilde = _
    field_simp [hh_pos.ne', hhT_pos.ne']
    linear_combination (upstreamTrace hab q) ^ 2 * (hhT_eq - hh_eq)
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos hh_pos hhT_pos).le),
    abs_of_nonneg (div_nonneg (add_nonneg hq_nn hqTilde_nn) hhT_pos.le)]
  gcongr
  exact abs_sub _ _

/-! ### Volterra inequality, Grönwall `L¹` bound, and water-depth decomposition -/

/-- Pointwise integral Volterra bound on `|φ(x) - φ̃(x)|` across `[a₁, a₂]` in terms of the
measurement error functional `E` and `C₂ ∫_{a₁}^x |φ - φ̃|`. -/
theorem abs_phi_sub_le_error_add_integral {a₁ a₂ g β : ℝ} (hab : a₁ < a₂) (hg : 0 ≤ g)
    (hβ : 0 < β) {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    (hq : ∀ x ∈ Set.Icc a₁ a₂, 0 ≤ channelRep hab q x)
    (hqTilde : ∀ x ∈ Set.Icc a₁ a₂, β ≤ channelRep hab qTilde x)
    {x : ℝ} (hx : x ∈ Set.Icc a₁ a₂) :
    |channelRep hab φ x - channelRep hab φTilde x| ≤
      stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde +
        stabilityConstC2 hab g β b bTilde ζ ζTilde *
          ∫ y in Set.Ioo a₁ x, |channelRep hab φ y - channelRep hab φTilde y| := by
  have ha₁ : a₁ ∈ Set.Icc a₁ a₂ := Set.left_mem_Icc.mpr hab.le
  have htr : upstreamTrace hab (φ - φTilde) = upstreamTrace hab φ - upstreamTrace hab φTilde := by
    rw [← channelRep_upstream, channelRep_sub_eq, Pi.sub_apply, channelRep_upstream,
      channelRep_upstream]
  have hftc := channelRep_sub_upstreamTrace_eq_integral hab (φ - φTilde) hx
  rw [channelRep_sub_eq, Pi.sub_apply, htr] at hftc
  have hdecomp : channelRep hab φ x - channelRep hab φTilde x =
      (upstreamTrace hab φ - upstreamTrace hab φTilde) +
        ∫ y in a₁..x, TauCeti.W1p.gradient (φ - φTilde) y := by linarith
  have habs_int : |∫ y in a₁..x, TauCeti.W1p.gradient (φ - φTilde) y| ≤
      ∫ y in Set.Ioo a₁ x, |TauCeti.W1p.gradient (φ - φTilde) y| := by
    have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun y ↦ TauCeti.W1p.gradient (φ - φTilde) y) hx.1
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_of_le hx.1,
      integral_Ioc_eq_integral_Ioo] using h
  have hup := abs_upstreamTrace_phi_sub_le hab hsol hsolTilde
    (channelRep_upstream hab q ▸ hq a₁ ha₁)
    (channelRep_upstream hab qTilde ▸ hβ.le.trans (hqTilde a₁ ha₁))
  dsimp only at hup
  have hgrad := integral_abs_phi_sub_gradient_le hab hg hβ hsol hsolTilde hqTilde hx
  rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo] at hgrad
  rw [hdecomp, stabilityErrorTerm_def]
  dsimp only
  linarith [habs_int, hup, hgrad, abs_add_le (upstreamTrace hab φ - upstreamTrace hab φTilde)
    (∫ y in a₁..x, TauCeti.W1p.gradient (φ - φTilde) y)]

private lemma stabilityConstC2_nonneg {a₁ a₂ g β : ℝ} (hab : a₁ < a₂) (hg : 0 ≤ g) (hβ : 0 < β)
    (b bTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1)
    (ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤) :
    0 ≤ stabilityConstC2 hab g β b bTilde ζ ζTilde := by
  rw [stabilityConstC2_def]
  exact mul_nonneg (mul_nonneg (div_nonneg hg (sq_pos_of_pos hβ).le) lpNorm_nonneg) lpNorm_nonneg

private lemma stabilityErrorTerm_nonneg {a₁ a₂ g β : ℝ} (hab : a₁ < a₂) (hg : 0 ≤ g) (hβ : 0 < β)
    {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    (hq : ∀ x ∈ Set.Icc a₁ a₂, 0 ≤ channelRep hab q x)
    (hqTilde : ∀ x ∈ Set.Icc a₁ a₂, β ≤ channelRep hab qTilde x) :
    0 ≤ stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde := by
  have ha₁ : a₁ ∈ Set.Icc a₁ a₂ := Set.left_mem_Icc.mpr hab.le
  have hh_pos : 0 < upstreamTrace hab (sobolevDepth a₁ a₂ ζ b) := by
    rw [← channelRep_upstream]; exact (isSobolevInverseSolution_iff.mp hsol).1 a₁ ha₁
  have hhT_pos : 0 < upstreamTrace hab (sobolevDepth a₁ a₂ ζTilde bTilde) := by
    rw [← channelRep_upstream]; exact (isSobolevInverseSolution_iff.mp hsolTilde).1 a₁ ha₁
  have hq_nn : 0 ≤ upstreamTrace hab q := channelRep_upstream hab q ▸ hq a₁ ha₁
  have hqT_nn : 0 ≤ upstreamTrace hab qTilde :=
    channelRep_upstream hab qTilde ▸ hβ.le.trans (hqTilde a₁ ha₁)
  have hC₃_nn : 0 ≤ stabilityConstC3 hab g β bTilde q qTilde ζTilde := by
    rw [stabilityConstC3_def]
    exact mul_nonneg (mul_nonneg (div_nonneg hg (sq_pos_of_pos hβ).le) lpNorm_nonneg) lpNorm_nonneg
  have hC₄_nn : 0 ≤ stabilityConstC4 hab g β bTilde q ζTilde := by
    rw [stabilityConstC4_def]
    exact mul_nonneg (mul_nonneg (div_nonneg hg (sq_pos_of_pos hβ).le) lpNorm_nonneg) lpNorm_nonneg
  rw [stabilityErrorTerm_def]
  dsimp only
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_)
    (mul_nonneg hC₃_nn lpNorm_nonneg)) (mul_nonneg hC₄_nn lpNorm_nonneg)) lpNorm_nonneg
  · exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos hh_pos hhT_pos).le)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  · exact mul_nonneg (div_nonneg (add_nonneg hq_nn hqT_nn) hhT_pos.le) (abs_nonneg _)

/-- Pointwise almost-everywhere Grönwall estimate `|φ(x) - φ̃(x)| ≤ E exp(C₂ (x - a₁))` across
`(a₁, a₂)`. -/
theorem abs_phi_sub_ae_le_mul_exp {a₁ a₂ g β : ℝ} (hab : a₁ < a₂) (hg : 0 ≤ g) (hβ : 0 < β)
    {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    (hq : ∀ x ∈ Set.Icc a₁ a₂, 0 ≤ channelRep hab q x)
    (hqTilde : ∀ x ∈ Set.Icc a₁ a₂, β ≤ channelRep hab qTilde x) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo a₁ a₂),
      |channelRep hab φ x - channelRep hab φTilde x| ≤
        stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde *
          Real.exp (stabilityConstC2 hab g β b bTilde ζ ζTilde * (x - a₁)) := by
  let E := stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde
  let C₂ := stabilityConstC2 hab g β b bTilde ζ ζTilde
  let y : ℝ → ℝ := fun x ↦ |channelRep hab φ x - channelRep hab φTilde x|
  have hE : 0 ≤ E := stabilityErrorTerm_nonneg hab hg hβ hsol hsolTilde hq hqTilde
  have hC₂ : 0 ≤ C₂ := stabilityConstC2_nonneg hab hg hβ b bTilde ζ ζTilde
  have hm_y : MemLp y ⊤ (volume.restrict (Set.Ioo a₁ a₂)) :=
    memLp_channel_of_continuous
      (((continuous_channelRep hab φ).sub (continuous_channelRep hab φTilde)).abs) ⊤
  have hy_bdd : ∃ M, ∀ᵐ x ∂volume.restrict (Set.Ioo a₁ a₂), y x ≤ M :=
    ⟨lpNorm y ⊤ (volume.restrict (Set.Ioo a₁ a₂)), by
      filter_upwards [ae_le_lpNorm_exponent_top hm_y] with x hx
      simpa only [y, Real.norm_eq_abs, abs_abs] using hx⟩
  have hw : IntegrableOn (fun _ : ℝ ↦ C₂) (Set.Ioo a₁ a₂) volume :=
    memLp_one_iff_integrable.mp (memLp_channel_of_continuous continuous_const 1)
  have hvolt : ∀ᵐ x ∂volume.restrict (Set.Ioo a₁ a₂),
      y x ≤ E + ∫ s in Set.Ioo a₁ x, C₂ * y s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [integral_const_mul]
    exact abs_phi_sub_le_error_add_integral hab hg hβ hsol hsolTilde hq hqTilde
      (Set.Ioo_subset_Icc_self hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_le_mul_exp_of_ae_le_add_setIntegral hE (ae_of_all _ fun _ ↦ abs_nonneg _)
      hy_bdd hw hvolt] with x hx hgron
  have hint_const : (∫ _ in Set.Ioo a₁ x, max C₂ 0) = C₂ * (x - a₁) := by
    rw [max_eq_left hC₂, setIntegral_const, Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.mpr hx.1.le), smul_eq_mul, mul_comm]
  rwa [hint_const] at hgron

/-- Unconditional Grönwall `L¹` bound on `φ - φ̃` across `(a₁, a₂)`, evaluating to `E (a₂ - a₁)`
when `C₂ = 0` and `(E / C₂) (exp (C₂ (a₂ - a₁)) - 1)` when `C₂ > 0`. -/
theorem phi_l1Norm_le_gronwall {a₁ a₂ g β : ℝ} (hab : a₁ < a₂) (hg : 0 ≤ g) (hβ : 0 < β)
    {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    (hq : ∀ x ∈ Set.Icc a₁ a₂, 0 ≤ channelRep hab q x)
    (hqTilde : ∀ x ∈ Set.Icc a₁ a₂, β ≤ channelRep hab qTilde x) :
    lpNorm (TauCeti.W1p.value φ - TauCeti.W1p.value φTilde) 1
        (volume.restrict (Set.Ioo a₁ a₂)) ≤
      if stabilityConstC2 hab g β b bTilde ζ ζTilde = 0 then
        stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde * (a₂ - a₁)
      else
        (stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde /
          stabilityConstC2 hab g β b bTilde ζ ζTilde) *
          (Real.exp (stabilityConstC2 hab g β b bTilde ζ ζTilde * (a₂ - a₁)) - 1) := by
  let E := stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde
  let C₂ := stabilityConstC2 hab g β b bTilde ζ ζTilde
  have hm_φ : MemLp (channelRep hab φ - channelRep hab φTilde) 1
      (volume.restrict (Set.Ioo a₁ a₂)) :=
    memLp_channel_of_continuous
      ((continuous_channelRep hab φ).sub (continuous_channelRep hab φTilde)) 1
  have hcont_rhs : Continuous fun x ↦ E * Real.exp (C₂ * (x - a₁)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have hint_lhs : IntegrableOn (fun x ↦ |channelRep hab φ x - channelRep hab φTilde x|)
      (Set.Ioo a₁ a₂) volume := (memLp_one_iff_integrable.mp hm_φ).abs
  have hint_rhs : IntegrableOn (fun x ↦ E * Real.exp (C₂ * (x - a₁))) (Set.Ioo a₁ a₂) volume :=
    memLp_one_iff_integrable.mp (memLp_channel_of_continuous hcont_rhs 1)
  rw [lpNorm_value_sub_eq_lpNorm_channelRep_sub hab φ φTilde 1,
    lpNorm_one_eq_integral_norm hm_φ.aestronglyMeasurable]
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  refine (integral_mono_ae hint_lhs hint_rhs
    (abs_phi_sub_ae_le_mul_exp hab hg hβ hsol hsolTilde hq hqTilde)).trans ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  change (∫ x in a₁..a₂, E * Real.exp (C₂ * (x - a₁))) ≤
    if C₂ = 0 then E * (a₂ - a₁) else (E / C₂) * (Real.exp (C₂ * (a₂ - a₁)) - 1)
  by_cases hC₂ : C₂ = 0
  · simp only [hC₂, ↓reduceIte, zero_mul, Real.exp_zero, mul_one,
      intervalIntegral.integral_const, smul_eq_mul]
    exact le_of_eq (mul_comm _ _)
  · simp only [hC₂, ↓reduceIte]
    have hderiv : ∀ x ∈ Set.uIcc a₁ a₂,
        HasDerivAt (fun t ↦ E * (Real.exp (C₂ * (t - a₁)) / C₂))
          (E * Real.exp (C₂ * (x - a₁))) x := by
      intro x _
      have hd := (((hasDerivAt_id x).sub_const a₁).const_mul C₂).exp.div_const C₂
      dsimp only [id] at hd
      convert hd.const_mul E using 1
      field_simp [hC₂]
    have hint_iv : IntervalIntegrable (fun x ↦ E * Real.exp (C₂ * (x - a₁))) volume a₁ a₂ :=
      hcont_rhs.intervalIntegrable a₁ a₂
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    simp only [sub_self, mul_zero, Real.exp_zero]
    exact le_of_eq (by ring)

/-- Exact Appendix A Grönwall `L¹` bound (Equation (59)) on `φ - φ̃` when `0 < C₂`. -/
theorem phi_l1Norm_le_gronwall_paper {a₁ a₂ g β : ℝ} (hab : a₁ < a₂) (hg : 0 ≤ g) (hβ : 0 < β)
    {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    (hq : ∀ x ∈ Set.Icc a₁ a₂, 0 ≤ channelRep hab q x)
    (hqTilde : ∀ x ∈ Set.Icc a₁ a₂, β ≤ channelRep hab qTilde x)
    (hC₂ : 0 < stabilityConstC2 hab g β b bTilde ζ ζTilde) :
    lpNorm (TauCeti.W1p.value φ - TauCeti.W1p.value φTilde) 1
        (volume.restrict (Set.Ioo a₁ a₂)) ≤
      (stabilityErrorTerm hab g β b bTilde q qTilde qt qtTilde ζ ζTilde /
        stabilityConstC2 hab g β b bTilde ζ ζTilde) *
        (Real.exp (stabilityConstC2 hab g β b bTilde ζ ζTilde * (a₂ - a₁)) - 1) := by
  have h := phi_l1Norm_le_gronwall hab hg hβ hsol hsolTilde hq hqTilde
  simpa only [hC₂.ne', ↓reduceIte] using h

/-- Pointwise algebraic identity decomposing the water-depth perturbation `h(x) - h̃(x)` on
`[a₁, a₂]` in terms of `φ̃(x) - φ(x)` and `q(x)² - q̃(x)²`. -/
theorem channelRep_sobolevDepth_sub_eq {a₁ a₂ g : ℝ} (hab : a₁ < a₂)
    {b bTilde q qTilde qt qtTilde φ φTilde : TauCeti.W1p volume (channelOpens a₁ a₂) 1}
    {ζ ζTilde : TauCeti.W1p volume (channelOpens a₁ a₂) ⊤}
    (hsol : IsSobolevInverseSolution hab g b q qt φ ζ)
    (hsolTilde : IsSobolevInverseSolution hab g bTilde qTilde qtTilde φTilde ζTilde)
    {x : ℝ} (hx : x ∈ Set.Icc a₁ a₂) :
    let h := sobolevDepth a₁ a₂ ζ b
    let hTilde := sobolevDepth a₁ a₂ ζTilde bTilde
    channelRep hab h x - channelRep hab hTilde x =
      (channelRep hab h x * channelRep hab hTilde x / (channelRep hab qTilde x) ^ 2) *
          (channelRep hab φTilde x - channelRep hab φ x) +
        (channelRep hab hTilde x / (channelRep hab qTilde x) ^ 2) *
          ((channelRep hab q x) ^ 2 - (channelRep hab qTilde x) ^ 2) := by
  intro h hTilde
  have hh_pos : 0 < channelRep hab h x := (isSobolevInverseSolution_iff.mp hsol).1 x hx
  have hhT_pos : 0 < channelRep hab hTilde x := (isSobolevInverseSolution_iff.mp hsolTilde).1 x hx
  obtain ⟨_, hφ_eq⟩ := (isSobolevInverseSolution_iff.mp hsol).2.1 x hx
  obtain ⟨hφT_pos, hφT_eq⟩ := (isSobolevInverseSolution_iff.mp hsolTilde).2.1 x hx
  have hqT_ne : channelRep hab qTilde x ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_div] at hφT_eq
    exact hφT_pos.ne' hφT_eq
  dsimp only [h, hTilde] at hh_pos hhT_pos ⊢
  rw [hφ_eq, hφT_eq]
  field_simp [hh_pos.ne', hhT_pos.ne', hqT_ne]
  ring

end Papers.arxiv_2510_03505
