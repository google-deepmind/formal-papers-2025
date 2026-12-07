module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.Karamata
public import Papers.arxiv_2503_02627.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Characteristic Function Radial Asymptotics and Slowly Varying Bounds (Appendices A and B)

Formalizes Appendix A and Appendix B of Gabriel
Mastrilli, *Asymptotic fluctuations of smooth linear statistics of independently perturbed
lattices*, `arXiv:2503.02627v1`: `HasCharFunRadialAsymptotic` and scaling bridges, Proposition A.1
(`prop_lim_al`), Lemma A.1 (`lemma_char_and_moment`, non-negativity guard `0 ≤ μ` witnessed by
`not_integrable_norm_rpow_neg_one_gaussian`), and Proposition B.1 (`prop_slwy`).
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Real RealInnerProductSpace Topology

/-! ### 1. Near-Origin Radial Asymptotics of Characteristic Functions -/

/-- Near-origin radial asymptotic $1 - \varphi(k) \sim L(\|k\|)\|k\|^\alpha$ as $\|k\| \to 0$. -/
def HasCharFunRadialAsymptotic {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ) (α : ℝ)
    (L : ℝ → ℝ) : Prop :=
  Tendsto (fun k ↦ (1 - φ k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 1)

/-- Definitional unfolding of `HasCharFunRadialAsymptotic`. -/
theorem hasCharFunRadialAsymptotic_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ) (α : ℝ)
    (L : ℝ → ℝ) : HasCharFunRadialAsymptotic φ α L =
      Tendsto (fun k ↦ (1 - φ k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 1) := by rfl

/-- Characterization of `HasCharFunRadialAsymptotic` as a punctured-origin ratio limit. -/
@[simp, grind =] theorem hasCharFunRadialAsymptotic_iff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    {α : ℝ} {L : ℝ → ℝ} : HasCharFunRadialAsymptotic φ α L ↔
      Tendsto (fun k ↦ (1 - φ k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 1) := by rfl

private theorem tendsto_norm_nhdsNE_zero_euclidean (d : ℕ) :
    Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦ ‖k‖) (𝓝[≠] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin d)))),
    eventually_mem_nhdsWithin.mono fun _ hk ↦ norm_pos_iff.mpr hk⟩

/-- Positive scalar multiple of a slowly varying function at $0^+$. -/
theorem isSlowlyVaryingAtZero_const_mul {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L) {c : ℝ}
    (hc : 0 < c) : IsSlowlyVaryingAtZero (fun r ↦ c * L r) :=
  isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mpr
    ((isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hL).const_mul hc)

/-- Scaling by $(2\pi)^{-\alpha} > 0$ preserves slow variation at $0^+$. -/
theorem isSlowlyVaryingAtZero_two_pi_rpow_neg_mul {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (α : ℝ) : IsSlowlyVaryingAtZero (fun r ↦ (2 * Real.pi) ^ (-α) * L r) :=
  isSlowlyVaryingAtZero_const_mul hL (Real.rpow_pos_of_pos Real.two_pi_pos (-α))

/-- Equivalence of `HasCharFunRadialAsymptotic` with `Asymptotics.IsEquivalent (𝓝[≠] 0)`. -/
theorem hasCharFunRadialAsymptotic_iff_isEquivalent {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    {α : ℝ} {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L) : HasCharFunRadialAsymptotic φ α L ↔
      (fun k ↦ 1 - φ k) ~[𝓝[≠] 0] (fun k ↦ ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)) := by
  refine (isEquivalent_iff_tendsto_one ?_).symm
  filter_upwards [(tendsto_norm_nhdsNE_zero_euclidean d).eventually hL.eventually_pos,
    eventually_mem_nhdsWithin] with k hLk hk
  exact Complex.ofReal_ne_zero.mpr (mul_pos hLk (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) α)).ne'

/-- Positive scalar dilation of the frequency variable in `HasCharFunRadialAsymptotic`. -/
theorem HasCharFunRadialAsymptotic.comp_smul {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℂ} {α : ℝ}
    {L : ℝ → ℝ} (hφ : HasCharFunRadialAsymptotic φ α L) (hL : IsSlowlyVaryingAtZero L) {c : ℝ}
    (hc : 0 < c) : HasCharFunRadialAsymptotic (fun u ↦ φ (c • u)) α (fun r ↦ c ^ α * L r) := by
  rw [hasCharFunRadialAsymptotic_iff]
  have hsmul : Tendsto (fun u : EuclideanSpace ℝ (Fin d) ↦ c • u) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using ((continuous_const_smul c).tendsto (0 : EuclideanSpace ℝ (Fin d)))),
      eventually_mem_nhdsWithin.mono fun _ hu ↦ smul_ne_zero hc.ne' hu⟩
  have hprod := (hφ.comp hsmul).mul ((Complex.continuous_ofReal.tendsto 1).comp
    ((hL.tendsto_div hc).comp (tendsto_norm_nhdsNE_zero_euclidean d)))
  rw [Complex.ofReal_one, mul_one] at hprod; refine hprod.congr' ?_
  have hc_norm : Tendsto (fun u : EuclideanSpace ℝ (Fin d) ↦ c * ‖u‖) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ c * ‖u‖).tendsto 0),
      eventually_mem_nhdsWithin.mono fun _ hu ↦ mul_pos hc (norm_pos_iff.mpr hu)⟩
  filter_upwards [(tendsto_norm_nhdsNE_zero_euclidean d).eventually hL.eventually_pos,
    hc_norm.eventually hL.eventually_pos, eventually_mem_nhdsWithin] with u hLu hLcu hu
  dsimp only [Function.comp_apply]; have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le hu_pos.le]
  have hLu_ne : (L ‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLu.ne'
  have hLcu_ne : (L (c * ‖u‖) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLcu.ne'
  have hca_ne : ((c ^ α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc α).ne'
  have hua_ne : ((‖u‖ ^ α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu_pos α).ne'
  push_cast; field_simp [hLu_ne, hLcu_ne, hca_ne, hua_ne]

/-- Scaling bridge from `perturbationCharFun X P` to `MeasureTheory.charFun (P.map X)`. -/
theorem HasCharFunRadialAsymptotic.charFun_of_perturbationCharFun {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    {α : ℝ} {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun X P) α L) :
    HasCharFunRadialAsymptotic (charFun (P.map X)) α (fun r ↦ (2 * Real.pi) ^ (-α) * L r) := by
  have hscaled := hφ.comp_smul hL (inv_pos.mpr Real.two_pi_pos)
  have h_eq_φ : (fun u ↦ perturbationCharFun X P ((2 * Real.pi)⁻¹ • u)) = charFun (P.map X) := by
    ext u
    rw [perturbationCharFun_eq_charFun hX, smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
  have h_eq_L : (fun r ↦ ((2 * Real.pi)⁻¹) ^ α * L r) = fun r ↦ (2 * Real.pi) ^ (-α) * L r := by
    ext r; rw [Real.inv_rpow Real.two_pi_pos.le, Real.rpow_neg Real.two_pi_pos.le]
  rwa [h_eq_φ, h_eq_L] at hscaled

/-- Modulus-squared bridge: $1 - \|\varphi(k)\|^2 \sim (2 L(\|k\|))\|k\|^\alpha$. -/
theorem HasCharFunRadialAsymptotic.norm_sq {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℂ} {α : ℝ}
    {L : ℝ → ℝ} (hφ : HasCharFunRadialAsymptotic φ α L) (hL : IsSlowlyVaryingAtZero L)
    (hcont : Tendsto φ (𝓝[≠] 0) (𝓝 1)) :
    HasCharFunRadialAsymptotic (fun k ↦ ((‖φ k‖ ^ 2 : ℝ) : ℂ)) α (fun r ↦ 2 * L r) := by
  rw [hasCharFunRadialAsymptotic_iff]
  have hconj_φ : Tendsto (fun k ↦ starRingEnd ℂ (φ k)) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Complex.continuous_conj.tendsto 1).comp hcont; rwa [map_one] at h
  have hconj_div : Tendsto (fun k ↦
      starRingEnd ℂ ((1 - φ k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ))) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Complex.continuous_conj.tendsto 1).comp hφ; rwa [map_one] at h
  have hsum := ((hφ.mul hconj_φ).add hconj_div).div_const 2
  rw [show ((1 * 1 + 1 : ℂ) / 2) = 1 by norm_num] at hsum; refine hsum.congr' ?_
  filter_upwards [(tendsto_norm_nhdsNE_zero_euclidean d).eventually hL.eventually_pos,
    eventually_mem_nhdsWithin] with k hLk hk
  have hD_ne : ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hLk (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) α)).ne'
  change ((1 - φ k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ) * starRingEnd ℂ (φ k) +
      starRingEnd ℂ ((1 - φ k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ))) / 2 =
    (1 - ((‖φ k‖ ^ 2 : ℝ) : ℂ)) / ((2 * L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_div₀, map_sub, map_one,
    Complex.conj_ofReal]; push_cast; field_simp [hD_ne]; ring

/-! ### 2. Appendix A: Degeneracy for $\alpha > 2$ and Fractional Moments for $\alpha \in (0, 2]$ -/

/-- Identity $1 - \mathrm{Re}\,\varphi(k) = 2\,\mathbb{E}[\sin^2(\langle X, k\rangle / 2)]$. -/
theorem one_sub_re_charFun_map_eq_two_mul_integral_sin_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) (k : EuclideanSpace ℝ (Fin d)) :
    1 - (charFun (P.map X) k).re = 2 * ∫ ω, Real.sin (⟪X ω, k⟫ / 2) ^ 2 ∂P := by
  rw [charFun_apply, integral_map hX (by fun_prop)]
  have hint_exp : Integrable (fun ω ↦ Complex.exp ((⟪X ω, k⟫ : ℂ) * Complex.I)) P :=
    Integrable.of_bound ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪v, k⟫ : ℂ) * Complex.I)).aestronglyMeasurable.comp_aemeasurable hX) 1
      (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hre : (∫ ω, Complex.exp ((⟪X ω, k⟫ : ℂ) * Complex.I) ∂P).re = ∫ ω, Real.cos ⟪X ω, k⟫ ∂P := by
    rw [← RCLike.re_eq_complex_re, ← RCLike.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ hint_exp]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ Complex.exp_ofReal_mul_I_re ⟪X ω, k⟫)
  have hint_cos : Integrable (fun ω ↦ Real.cos ⟪X ω, k⟫) P :=
    Integrable.of_bound ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.cos ⟪v, k⟫).aestronglyMeasurable.comp_aemeasurable hX) 1
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [hre, ← integral_const_mul, show (1 : ℝ) - ∫ ω, Real.cos ⟪X ω, k⟫ ∂P =
    ∫ ω, (1 - Real.cos ⟪X ω, k⟫) ∂P by
      rw [integral_sub (integrable_const 1) hint_cos, integral_const, probReal_univ, one_smul]]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
  have h2 : Real.cos ⟪X ω, k⟫ = Real.cos (⟪X ω, k⟫ / 2) ^ 2 - Real.sin (⟪X ω, k⟫ / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ _ two_ne_zero]
  linarith [h2, Real.sin_sq_add_cos_sq (⟪X ω, k⟫ / 2)]
private theorem lintegral_sin_sq_le_norm_one_sub_charFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (k : EuclideanSpace ℝ (Fin d)) : (∫⁻ ω, ENNReal.ofReal (Real.sin (⟪X ω, k⟫ / 2) ^ 2) ∂P) ≤
      ENNReal.ofReal (‖1 - charFun (P.map X) k‖ / 2) := by
  have hint : Integrable (fun ω ↦ Real.sin (⟪X ω, k⟫ / 2) ^ 2) P :=
    Integrable.of_bound (((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.sin (⟪v, k⟫ / 2) ^ 2).measurable.comp hX).aestronglyMeasurable) 1
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hre : 1 - (charFun (P.map X) k).re ≤ ‖1 - charFun (P.map X) k‖ := by
    simpa only [Complex.sub_re, Complex.one_re] using Complex.re_le_norm (1 - charFun (P.map X) k)
  exact ENNReal.ofReal_le_ofReal
    (by linarith [one_sub_re_charFun_map_eq_two_mul_integral_sin_sq (P := P) hX.aemeasurable k])
private theorem exists_punctured_ball_bound_of_hasCharFunRadialAsymptotic {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} {α : ℝ} {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic φ α L) : ∃ δ > 0, ∀ k : EuclideanSpace ℝ (Fin d),
      k ≠ 0 → ‖k‖ < δ → 0 < L ‖k‖ ∧ ‖1 - φ k‖ ≤ 2 * L ‖k‖ * ‖k‖ ^ α := by
  have hnorm_lim : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦
      ‖(1 - φ k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)‖) (𝓝[≠] 0) (𝓝 1) := by
    have h := (continuous_norm.tendsto (1 : ℂ)).comp hφ; rwa [norm_one] at h
  have hev := ((tendsto_norm_nhdsNE_zero_euclidean d).eventually hL.eventually_pos).and
    (hnorm_lim.eventually (gt_mem_nhds one_lt_two))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨δ, hδ_pos, fun k hk hknorm ↦ ?_⟩
  obtain ⟨hLk, hdiv⟩ := hδ (by simpa [dist_zero_right] using hknorm) hk
  have hpos : 0 < L ‖k‖ * ‖k‖ ^ α := mul_pos hLk (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) α)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_lt_iff₀ hpos] at hdiv
  exact ⟨hLk, by linarith⟩
private theorem tendsto_rpow_mul_nhdsGT_zero_of_isSlowlyVaryingAtZero {L : ℝ → ℝ}
    (hL : IsSlowlyVaryingAtZero L) (hL_meas : Measurable L) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun u : ℝ ↦ u ^ ε * L u) (𝓝[>] 0) (𝓝 0) := by
  have hlim := ((isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hL).tendsto_rpow_neg_mul_nhds_zero
    (hL_meas.comp measurable_inv) hε).comp tendsto_inv_nhdsGT_zero
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
  dsimp only [Function.comp_apply]; rw [inv_inv, Real.inv_rpow hu.le, Real.rpow_neg hu.le, inv_inv]

private theorem exists_measurable_slowlyVarying_charFun {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    {α : ℝ} {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (charFun (P.map X)) α L) :
    ∃ L₁ : ℝ → ℝ, Measurable L₁ ∧ IsSlowlyVaryingAtZero L₁ ∧
      HasCharFunRadialAsymptotic (charFun (P.map X)) α L₁ := by
  let φ := charFun (P.map X)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by intro h; simp [h] at he₀_norm
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hφ_cont : Continuous φ := continuous_charFun
  let L₁ : ℝ → ℝ := fun u ↦ if 0 < u then (1 - (φ (u • e₀)).re) / u ^ α else 1
  have hL₁_meas : Measurable L₁ := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (continuous_const.sub (Complex.continuous_re.comp
      (hφ_cont.comp (continuous_id.smul continuous_const)))).measurable.div
        (measurable_id.pow_const α)
  have hray : Tendsto (fun u : ℝ ↦ u • e₀) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa [zero_smul] using (by fun_prop : Continuous fun u : ℝ ↦ u • e₀).tendsto (0 : ℝ)),
      eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ smul_ne_zero hu.ne' he₀_ne⟩
  have hratio : Tendsto (fun u : ℝ ↦ L₁ u / L u) (𝓝[>] 0) (𝓝 1) := by
    have hre := (Complex.continuous_re.tendsto 1).comp ((hasCharFunRadialAsymptotic_iff.mp hφ).comp
      hray)
    rw [Complex.one_re] at hre
    refine hre.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
    dsimp only [Function.comp_apply, L₁, φ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg hu.le, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re, div_div,
      mul_comm (u ^ α) (L u)]
  have hL₁_sv : IsSlowlyVaryingAtZero L₁ := by
    rw [isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv]
    have hL_inv := isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hL
    exact hL_inv.of_isEquivalent ((isEquivalent_iff_tendsto_one hL_inv.eventually_ne_zero).mpr
      (hratio.comp tendsto_inv_atTop_nhdsGT_zero))
  have hφ₁ : HasCharFunRadialAsymptotic φ α L₁ := by
    rw [hasCharFunRadialAsymptotic_iff]
    have hinv_ratio : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦ ((L ‖k‖ / L₁ ‖k‖ : ℝ) : ℂ))
        (𝓝[≠] 0) (𝓝 1) := by
      have h := (hratio.comp (tendsto_norm_nhdsNE_zero_euclidean d)).inv₀ one_ne_zero
      rw [inv_one] at h
      have h2 := (Complex.continuous_ofReal.tendsto 1).comp
        (h.congr fun k ↦ inv_div (L₁ ‖k‖) (L ‖k‖))
      rwa [Complex.ofReal_one] at h2
    have hprod := (hasCharFunRadialAsymptotic_iff.mp hφ).mul hinv_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [(tendsto_norm_nhdsNE_zero_euclidean d).eventually hL.eventually_pos,
      (tendsto_norm_nhdsNE_zero_euclidean d).eventually hL₁_sv.eventually_pos,
      eventually_mem_nhdsWithin] with k hLk hL₁k hk
    have hka_ne : ((‖k‖ ^ α : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) α).ne'
    have hLk_ne : (L ‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLk.ne'
    have hL₁k_ne : (L₁ ‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₁k.ne'
    dsimp only [φ]; push_cast; field_simp [hka_ne, hLk_ne, hL₁k_ne]
  exact ⟨L₁, hL₁_meas, hL₁_sv, hφ₁⟩

/-- **Proposition A.1** (`main.tex` lines 1004–1013): for $\alpha > 2$ and
slowly varying $L$ at $0^+$, `HasCharFunRadialAsymptotic` implies $X = 0$ a.s. -/
theorem prop_lim_al {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P) {α : ℝ}
    (hα : 2 < α) {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (charFun (P.map X)) α L) : X =ᵐ[P] 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Filter.Eventually.of_forall fun ω ↦ Subsingleton.elim (X ω) 0
  obtain ⟨L₁, hL₁_meas, hL₁_sv, hφ₁⟩ :=
    exists_measurable_slowlyVarying_charFun hd hX hL hφ
  let X' := hX.mk X; have hX'_meas : Measurable X' := hX.measurable_mk; have hX_ae := hX.ae_eq_mk
  have hφ' : HasCharFunRadialAsymptotic (charFun (P.map X')) α L₁ := Measure.map_congr hX_ae ▸ hφ₁
  obtain ⟨δ, _, hδ⟩ := exists_punctured_ball_bound_of_hasCharFunRadialAsymptotic hL₁_sv hφ'
  have h_dir : ∀ k₀ : EuclideanSpace ℝ (Fin d), k₀ ≠ 0 → ∀ᵐ ω ∂P, ⟪X' ω, k₀⟫ = 0 := fun k₀ hk₀ ↦ by
    have hk₀_pos : 0 < ‖k₀‖ := norm_pos_iff.mpr hk₀; let ν : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
    have hν_pos : ∀ n : ℕ, 0 < ν n := fun _ ↦ inv_pos.mpr (by positivity)
    have hν_lim0 : Tendsto ν atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    let F : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Real.sin (ν n * ⟪X' ω, k₀⟫ / 2) ^ 2 / ν n ^ 2)
    have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦
      (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
        Real.sin (ν n * ⟪v, k₀⟫ / 2) ^ 2 / ν n ^ 2)).measurable.comp hX'_meas
    have h_sin_slope : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
      rw [Real.cos_zero] at h; exact h.congr fun _ ↦ by simp [div_eq_inv_mul]
    have hF_pt : ∀ ω, liminf (fun n ↦ F n ω) atTop = ENNReal.ofReal ((⟪X' ω, k₀⟫ / 2) ^ 2) := by
      intro ω; refine Tendsto.liminf_eq ?_; let a : ℝ := ⟪X' ω, k₀⟫ / 2
      suffices h_real : Tendsto (fun n : ℕ ↦ Real.sin (ν n * ⟪X' ω, k₀⟫ / 2) ^ 2 / ν n ^ 2)
          atTop (𝓝 (a ^ 2)) from (ENNReal.continuous_ofReal.tendsto (a ^ 2)).comp h_real
      by_cases ha : a = 0
      · simp [show ⟪X' ω, k₀⟫ = 0 by dsimp only [a] at ha; linarith, ha]
      · have h_arg : Tendsto (fun n : ℕ ↦ ν n * a) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using hν_lim0.mul_const a,
            Eventually.of_forall fun n ↦ mul_ne_zero (hν_pos n).ne' ha⟩
        have h_quot := tendsto_const_nhds (x := a) |>.mul (h_sin_slope.comp h_arg)
        rw [mul_one] at h_quot; refine (h_quot.pow 2).congr fun n ↦ ?_
        dsimp only [Function.comp_apply, a]
        have hx0 : ⟪X' ω, k₀⟫ ≠ 0 := fun h ↦ ha (by dsimp only [a]; rw [h, zero_div])
        rw [show ν n * (⟪X' ω, k₀⟫ / 2) = ν n * ⟪X' ω, k₀⟫ / 2 by ring]
        field_simp [(hν_pos n).ne', hx0]
    have h_int_lim : Tendsto (fun n : ℕ ↦ ∫⁻ ω, F n ω ∂P) atTop (𝓝 0) := by
      have h_scale_gt0 : Tendsto (fun n : ℕ ↦ ‖k₀‖ * ν n) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using hν_lim0.const_mul ‖k₀‖,
          Eventually.of_forall fun n ↦ mul_pos hk₀_pos (hν_pos n)⟩
      have h_upper : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
          (‖k₀‖ ^ (2 : ℝ) * ((‖k₀‖ * ν n) ^ (α - 2) * L₁ (‖k₀‖ * ν n)))) atTop (𝓝 0) := by
        have hr : Tendsto (fun n : ℕ ↦
            ‖k₀‖ ^ (2 : ℝ) * ((‖k₀‖ * ν n) ^ (α - 2) * L₁ (‖k₀‖ * ν n))) atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_mul_nhdsGT_zero_of_isSlowlyVaryingAtZero hL₁_sv hL₁_meas
            (sub_pos.mpr hα)).comp h_scale_gt0).const_mul (‖k₀‖ ^ (2 : ℝ))
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
        (Eventually.of_forall fun _ ↦ bot_le) ?_
      filter_upwards [(hν_lim0.const_mul ‖k₀‖).eventually
        (gt_mem_nhds (by rwa [mul_zero] : ‖k₀‖ * 0 < δ))] with n hn_lt
      have hk_norm : ‖ν n • k₀‖ = ‖k₀‖ * ν n := by simp [norm_smul, abs_of_pos (hν_pos n), mul_comm]
      have hbound_n := hδ (ν n • k₀) (smul_ne_zero (hν_pos n).ne' hk₀) (hk_norm ▸ hn_lt)
      rw [hk_norm] at hbound_n
      have h_lint_eq : (∫⁻ ω, F n ω ∂P) =
          (∫⁻ ω, ENNReal.ofReal (Real.sin (⟪X' ω, ν n • k₀⟫ / 2) ^ 2) ∂P) *
            ENNReal.ofReal ((ν n ^ 2)⁻¹) := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr fun ω ↦ ?_
        dsimp only [F]; rw [inner_smul_right, div_eq_mul_inv (Real.sin _ ^ 2),
          ENNReal.ofReal_mul (sq_nonneg _)]
      have hsin_le := (lintegral_sin_sq_le_norm_one_sub_charFun hX'_meas (ν n • k₀)).trans
        (ENNReal.ofReal_le_ofReal (show ‖1 - charFun (P.map X') (ν n • k₀)‖ / 2 ≤
          L₁ (‖k₀‖ * ν n) * (‖k₀‖ * ν n) ^ α by linarith [hbound_n.2]))
      calc (∫⁻ ω, F n ω ∂P) ≤ ENNReal.ofReal (L₁ (‖k₀‖ * ν n) * (‖k₀‖ * ν n) ^ α) *
              ENNReal.ofReal ((ν n ^ 2)⁻¹) := by rw [h_lint_eq]; gcongr
        _ = ENNReal.ofReal (‖k₀‖ ^ (2 : ℝ) * ((‖k₀‖ * ν n) ^ (α - 2) * L₁ (‖k₀‖ * ν n))) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hbound_n.1.le (by positivity))]; congr 1
            rw [Real.rpow_sub (mul_pos hk₀_pos (hν_pos n)), Real.rpow_two, Real.rpow_two, mul_pow]
            field_simp [hk₀_pos.ne', (hν_pos n).ne']
    have h_fatou := MeasureTheory.lintegral_liminf_le (μ := P) hF_meas (u := atTop)
    simp_rw [hF_pt] at h_fatou; rw [h_int_lim.liminf_eq, nonpos_iff_eq_zero] at h_fatou
    have h_meas_lim : Measurable (fun ω ↦ ENNReal.ofReal ((⟪X' ω, k₀⟫ / 2) ^ 2)) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop :
        Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ (⟪v, k₀⟫ / 2) ^ 2)).measurable.comp hX'_meas
    filter_upwards [(lintegral_eq_zero_iff h_meas_lim).mp h_fatou] with ω hω
    nlinarith [ENNReal.ofReal_eq_zero.mp hω, sq_nonneg (⟪X' ω, k₀⟫ / 2)]
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin d, ⟪X' ω, EuclideanSpace.single j (1 : ℝ)⟫ = 0 :=
    ae_all_iff.mpr fun j ↦ h_dir (EuclideanSpace.single j (1 : ℝ)) fun h0 ↦ by
      simpa using congrArg norm h0
  filter_upwards [hX_ae, hall] with ω hω hall_ω
  rw [hω]; apply PiLp.ext; intro j; simpa [EuclideanSpace.inner_single_right] using hall_ω j

/-- Companion to Proposition A.1 for `perturbationCharFun X P`. -/
theorem prop_lim_al_perturbationCharFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P) {α : ℝ}
    (hα : 2 < α) {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun X P) α L) : X =ᵐ[P] 0 :=
  prop_lim_al hX hα (isSlowlyVaryingAtZero_two_pi_rpow_neg_mul hL α)
    (hφ.charFun_of_perturbationCharFun hX hL)
private theorem half_le_sin_sq_of_abs_mem_Ico {t : ℝ} (ht1 : Real.pi / 2 ≤ |t|)
    (ht2 : |t| < Real.pi) : (1 / 2 : ℝ) ≤ Real.sin (t / 2) ^ 2 := by
  have h_eq : Real.sin (t / 2) ^ 2 = Real.sin (|t| / 2) ^ 2 := by
    rcases le_total 0 t with ht | ht <;> simp [abs_of_nonneg, abs_of_nonpos, neg_div, *]
  have hsin_le : Real.sqrt 2 / 2 ≤ Real.sin (|t| / 2) := Real.sin_pi_div_four ▸
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hsq := pow_le_pow_left₀ (by positivity) hsin_le 2
  rw [h_eq]; rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
private theorem norm_rpow_le_dim_rpow_mul_sum_abs_rpow {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ) : ‖v‖ ^ μ ≤ (d : ℝ) ^ μ * ∑ j : Fin d, |v j| ^ μ := by
  by_cases hv : v = 0
  · simp [hv, Real.zero_rpow hμ.ne']
  · have hex : ∃ j : Fin d, ‖v‖ ≤ (d : ℝ) * |v j| := by
      by_contra! hlt
      have hd : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact hv (Subsingleton.elim v 0)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hsq : ∑ j : Fin d, ((d : ℝ) * |v j|) ^ 2 < ∑ _j : Fin d, ‖v‖ ^ 2 :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun j _ ↦
          pow_lt_pow_left₀ (hlt j) (by positivity) two_ne_zero
      simp only [mul_pow, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] at hsq
      exact not_le_of_gt hsq
        (mul_le_mul_of_nonneg_right (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    obtain ⟨j₀, hj₀⟩ := hex
    calc ‖v‖ ^ μ ≤ ((d : ℝ) * |v j₀|) ^ μ := Real.rpow_le_rpow (norm_nonneg v) hj₀ hμ.le
      _ = (d : ℝ) ^ μ * |v j₀| ^ μ := Real.mul_rpow (Nat.cast_nonneg d) (abs_nonneg _)
      _ ≤ (d : ℝ) ^ μ * ∑ j : Fin d, |v j| ^ μ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) μ) (Finset.mem_univ j₀))
          (Real.rpow_nonneg (Nat.cast_nonneg d) μ)

/-- **Lemma A.1** (`main.tex` lines 1015–1032): slowly varying $L$
at $0^+$ and `HasCharFunRadialAsymptotic` imply $\mathbb{E}[\|X\|^\mu] < \infty$ for
$\mu \in [0, \alpha)$ (non-negativity guard `0 ≤ μ`). -/
theorem lemma_char_and_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P) {α : ℝ}
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (charFun (P.map X)) α L) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμα : μ < α) : Integrable (fun ω ↦ ‖X ω‖ ^ μ) P := by
  rcases eq_or_lt_of_le hμ0 with rfl | hμ_pos
  · simpa only [Real.rpow_zero] using integrable_const (1 : ℝ)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : (fun ω ↦ ‖X ω‖ ^ μ) = 0 := funext fun ω ↦ by
      simp [Subsingleton.elim (X ω) 0, Real.zero_rpow hμ_pos.ne']
    rw [h0]; exact integrable_zero _ _ P
  obtain ⟨L₁, hL₁_meas, hL₁_sv, hφ₁⟩ :=
    exists_measurable_slowlyVarying_charFun hd hX hL hφ
  let X' := hX.mk X; have hX'_meas : Measurable X' := hX.measurable_mk; have hX_ae := hX.ae_eq_mk
  suffices hX'_int : Integrable (fun ω ↦ ‖X' ω‖ ^ μ) P from
    hX'_int.congr (hX_ae.symm.mono fun ω hω ↦ by dsimp only [X']; rw [hω])
  have hφ' : HasCharFunRadialAsymptotic (charFun (P.map X')) α L₁ := Measure.map_congr hX_ae ▸ hφ₁
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_punctured_ball_bound_of_hasCharFunRadialAsymptotic hL₁_sv hφ'
  let ε : ℝ := (α - μ) / 2; let α' : ℝ := α - ε; have hμα' : μ < α' := by dsimp [α', ε]; linarith
  have hev_L : ∀ᶠ u : ℝ in 𝓝[>] 0, u ^ ε * L₁ u < 1 :=
    (tendsto_rpow_mul_nhdsGT_zero_of_isSlowlyVaryingAtZero hL₁_sv hL₁_meas
      (half_pos (sub_pos.mpr hμα))).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_L)
  have h_dyadic_lim : Tendsto (fun m : ℕ ↦ Real.pi / (2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (h_dyadic_lim.eventually (gt_mem_nhds (lt_min hδ₁_pos hδ₂_pos)))
  have hcoord_int : ∀ j : Fin d, Integrable (fun ω ↦ |X' ω j| ^ μ) P := fun j ↦ by
    let Y : Ω → ℝ := fun ω ↦ |X' ω j|
    have hY_meas : Measurable Y :=
      (continuous_abs.comp (PiLp.continuous_apply 2 _ j)).measurable.comp hX'_meas
    refine ⟨(hY_meas.pow_const μ).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) μ)).mpr ?_⟩
    let S : ℕ → Set Ω := fun m ↦ {ω | (2 : ℝ) ^ m ≤ Y ω ∧ Y ω < (2 : ℝ) ^ (m + 1)}
    have hS_meas : ∀ m : ℕ, MeasurableSet (S m) := fun m ↦
      (measurableSet_Ici.preimage hY_meas).inter (measurableSet_Iio.preimage hY_meas)
    have h_shell : ∀ m ≥ m₀, P (S m) ≤
        ENNReal.ofReal (2 * Real.pi ^ α' * (((2 : ℝ) ^ α')⁻¹) ^ (m + 1)) := fun m hm ↦ by
      let u_m : ℝ := Real.pi / (2 : ℝ) ^ (m + 1); have hu_m_pos : 0 < u_m := by positivity
      let k_m : EuclideanSpace ℝ (Fin d) := u_m • EuclideanSpace.single j (1 : ℝ)
      have hk_m_norm : ‖k_m‖ = u_m := by simp [k_m, norm_smul, Real.norm_of_nonneg hu_m_pos.le]
      have hk_m_ne : k_m ≠ 0 := fun h0 ↦ hu_m_pos.ne' (by rw [← hk_m_norm, h0, norm_zero])
      have h_char_bound :=
        (hδ₁ k_m hk_m_ne (hk_m_norm.trans_lt ((hm₀ m hm).trans_le (min_le_left _ _)))).2
      rw [hk_m_norm] at h_char_bound
      have hL_um_lt : u_m ^ ε * L₁ u_m < 1 := hδ₂ (by
        simpa [Real.dist_eq, abs_of_pos hu_m_pos] using
          (hm₀ m hm).trans_le (min_le_right _ _)) hu_m_pos
      have hL_um_le : L₁ u_m ≤ u_m ^ (-ε) := by
        have hm1 := mul_le_mul_of_nonneg_left hL_um_lt.le (Real.rpow_nonneg hu_m_pos.le (-ε))
        rwa [← mul_assoc, ← Real.rpow_add hu_m_pos, neg_add_cancel, Real.rpow_zero, one_mul,
          mul_one] at hm1
      have h_upper_m : L₁ u_m * u_m ^ α ≤ Real.pi ^ α' * (((2 : ℝ) ^ α')⁻¹) ^ (m + 1) := by
        calc L₁ u_m * u_m ^ α ≤ u_m ^ (-ε) * u_m ^ α :=
              mul_le_mul_of_nonneg_right hL_um_le (Real.rpow_nonneg hu_m_pos.le α)
          _ = u_m ^ α' := by rw [← Real.rpow_add hu_m_pos]; congr 1; dsimp only [α']; ring
          _ = Real.pi ^ α' * (((2 : ℝ) ^ α')⁻¹) ^ (m + 1) := by
              dsimp only [u_m]; rw [Real.div_rpow Real.pi_pos.le (by positivity), inv_pow,
                ← Real.rpow_natCast ((2 : ℝ) ^ α'), ← Real.rpow_mul two_pos.le,
                mul_comm α' ((m + 1 : ℕ) : ℝ), Real.rpow_mul two_pos.le, Real.rpow_natCast,
                div_eq_mul_inv]
      have h_markov : ENNReal.ofReal (1 / 2) * P (S m) ≤
          ENNReal.ofReal (Real.pi ^ α' * (((2 : ℝ) ^ α')⁻¹) ^ (m + 1)) := by
        rw [← setLIntegral_const]
        refine ((setLIntegral_mono' (hS_meas m) fun ω hω ↦ ?_).trans
          (setLIntegral_le_lintegral (S m) _)).trans
          ((lintegral_sin_sq_le_norm_one_sub_charFun hX'_meas k_m).trans
            (ENNReal.ofReal_le_ofReal (by linarith)))
        have h_ip : |⟪X' ω, k_m⟫| = u_m * Y ω := by
          dsimp only [k_m, Y]; rw [inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
            RCLike.conj_to_real, abs_mul, abs_of_pos hu_m_pos]
        refine ENNReal.ofReal_le_ofReal (half_le_sin_sq_of_abs_mem_Ico ?_ ?_)
        · rw [h_ip]; dsimp only [u_m]; rw [show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by ring]
          calc Real.pi / 2 = Real.pi / (2 * (2 : ℝ) ^ m) * (2 : ℝ) ^ m := by
                field_simp [pow_ne_zero m (two_ne_zero (α := ℝ))]
            _ ≤ Real.pi / (2 * (2 : ℝ) ^ m) * Y ω :=
                mul_le_mul_of_nonneg_left hω.1 (by positivity)
        · rw [h_ip]; dsimp only [u_m]; exact (mul_lt_mul_of_pos_left hω.2 hu_m_pos).trans_eq
            (div_mul_cancel₀ Real.pi (by positivity))
      calc P (S m) = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * P (S m)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two]; norm_num
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal
              (Real.pi ^ α' * (((2 : ℝ) ^ α')⁻¹) ^ (m + 1)) := by gcongr
        _ = ENNReal.ofReal (2 * Real.pi ^ α' * (((2 : ℝ) ^ α')⁻¹) ^ (m + 1)) := by
            rw [← ENNReal.ofReal_mul zero_le_two, mul_assoc]
    let head : Set Ω := {ω | Y ω < (2 : ℝ) ^ m₀}
    have h_cover : (univ : Set Ω) ⊆ head ∪ ⋃ n : ℕ, S (m₀ + n) := fun ω _ ↦ by
      by_cases hlt : Y ω < (2 : ℝ) ^ m₀
      · exact Or.inl hlt
      · push Not at hlt; refine Or.inr (mem_iUnion.mpr ?_)
        have hex : ∃ n : ℕ, Y ω < (2 : ℝ) ^ (m₀ + n + 1) := by
          obtain ⟨n, hn⟩ := exists_nat_gt (Y ω)
          refine ⟨n, hn.trans_le ((Nat.cast_le.mpr (Nat.lt_two_pow_self (n := n)).le).trans ?_)⟩
          exact_mod_cast Nat.pow_le_pow_right two_pos (by omega)
        classical have hn_lt : Y ω < (2 : ℝ) ^ (m₀ + Nat.find hex + 1) := Nat.find_spec hex
        rcases hfind : Nat.find hex with _ | k
        · rw [hfind] at hn_lt; exact ⟨0, by simpa using hlt, by simpa using hn_lt⟩
        · rw [hfind] at hn_lt
          exact ⟨k + 1, le_of_not_gt (Nat.find_min hex (by omega)), hn_lt⟩
    have h_head_lt : ∫⁻ ω in head, ENNReal.ofReal (Y ω ^ μ) ∂P < ⊤ :=
      ((setLIntegral_mono' (measurableSet_Iio.preimage hY_meas) fun ω (hω : Y ω < _) ↦
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hω.le hμ_pos.le)).trans_eq
        (setLIntegral_const head _)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P head))
    let q : ℝ := (2 : ℝ) ^ μ * ((2 : ℝ) ^ α')⁻¹; have hq_nonneg : 0 ≤ q := by positivity
    have hq_lt_one : q < 1 := by
      dsimp only [q]; rw [← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos two_pos α')]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hμα'
    let C₀ : ℝ := 2 * Real.pi ^ α' * q ^ (m₀ + 1)
    have h_term_le : ∀ n : ℕ, ∫⁻ ω in S (m₀ + n), ENNReal.ofReal (Y ω ^ μ) ∂P ≤
        ENNReal.ofReal (C₀ * q ^ n) := fun n ↦ by
      have h_on_S : ∫⁻ ω in S (m₀ + n), ENNReal.ofReal (Y ω ^ μ) ∂P ≤
          ENNReal.ofReal (((2 : ℝ) ^ μ) ^ (m₀ + n + 1)) * P (S (m₀ + n)) := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' (hS_meas (m₀ + n)) fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_
        calc Y ω ^ μ ≤ ((2 : ℝ) ^ (m₀ + n + 1)) ^ μ :=
              Real.rpow_le_rpow (abs_nonneg _) hω.2.le hμ_pos.le
          _ = ((2 : ℝ) ^ μ) ^ (m₀ + n + 1) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ μ), ← Real.rpow_mul two_pos.le,
                mul_comm μ, Real.rpow_mul two_pos.le, Real.rpow_natCast]
      have h_sh := h_shell (m₀ + n) (Nat.le_add_right m₀ n)
      calc ∫⁻ ω in S (m₀ + n), ENNReal.ofReal (Y ω ^ μ) ∂P ≤ ENNReal.ofReal
            (((2 : ℝ) ^ μ) ^ (m₀ + n + 1)) * ENNReal.ofReal
              (2 * Real.pi ^ α' * (((2 : ℝ) ^ α')⁻¹) ^ (m₀ + n + 1)) := h_on_S.trans (by gcongr)
        _ = ENNReal.ofReal (C₀ * q ^ n) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [C₀, q]
            rw [show m₀ + n + 1 = (m₀ + 1) + n by omega, pow_add, pow_add, mul_pow, mul_pow]; ring
    have h_tail_lt : (∑' n : ℕ, ∫⁻ ω in S (m₀ + n), ENNReal.ofReal (Y ω ^ μ) ∂P) < ⊤ := by
      have h_geom := (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left C₀
      exact ((tsum_le_tsum h_term_le).trans_eq (ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ by positivity) h_geom).symm).trans_lt ENNReal.ofReal_lt_top
    calc ∫⁻ ω, ENNReal.ofReal (Y ω ^ μ) ∂P
        = ∫⁻ ω in univ, ENNReal.ofReal (Y ω ^ μ) ∂P := (setLIntegral_univ _).symm
      _ ≤ (∫⁻ ω in head, ENNReal.ofReal (Y ω ^ μ) ∂P) +
            ∫⁻ ω in ⋃ n : ℕ, S (m₀ + n), ENNReal.ofReal (Y ω ^ μ) ∂P :=
          (lintegral_mono_set h_cover).trans (lintegral_union_le _ _ _)
      _ ≤ (∫⁻ ω in head, ENNReal.ofReal (Y ω ^ μ) ∂P) +
            ∑' n : ℕ, ∫⁻ ω in S (m₀ + n), ENNReal.ofReal (Y ω ^ μ) ∂P :=
          add_le_add le_rfl (lintegral_iUnion_le _ _)
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h_head_lt, h_tail_lt⟩
  have hsum_fn : Integrable (∑ j : Fin d, fun ω ↦ |X' ω j| ^ μ) P :=
    Finset.sum_induction _ (fun g ↦ Integrable g P) (fun _ _ ↦ Integrable.add)
      (integrable_zero _ _ _) fun j _ ↦ hcoord_int j
  have hsum_int : Integrable (fun ω ↦ (d : ℝ) ^ μ * ∑ j : Fin d, |X' ω j| ^ μ) P :=
    (hsum_fn.congr (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ _)).const_mul _
  refine hsum_int.mono'
    ((continuous_norm.measurable.comp hX'_meas).pow_const μ).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) μ)]
  exact norm_rpow_le_dim_rpow_mul_sum_abs_rpow (X' ω) hμ_pos

/-- Extended-nonnegative-integral corollary of `lemma_char_and_moment`. -/
theorem lemma_char_and_moment_lintegral_lt_top {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) {α : ℝ} {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (charFun (P.map X)) α L) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμα : μ < α) : (∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ μ) ∂P) < ⊤ :=
  (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦
    Real.rpow_nonneg (norm_nonneg (X ω)) μ)).mp
    (lemma_char_and_moment hX hL hφ hμ0 hμα).hasFiniteIntegral

/-- Companion to Lemma A.1 for `perturbationCharFun X P`. -/
theorem lemma_char_and_moment_perturbationCharFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) {α : ℝ} {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun X P) α L)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμα : μ < α) : Integrable (fun ω ↦ ‖X ω‖ ^ μ) P :=
  lemma_char_and_moment hX (isSlowlyVaryingAtZero_two_pi_rpow_neg_mul hL α)
    (hφ.charFun_of_perturbationCharFun hX hL) hμ0 hμα

/-- Extended-nonnegative-integral companion to `lemma_char_and_moment_perturbationCharFun`. -/
theorem lemma_char_and_moment_perturbationCharFun_lintegral_lt_top {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P) {α : ℝ} {L : ℝ → ℝ}
    (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun X P) α L) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμα : μ < α) : (∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ μ) ∂P) < ⊤ :=
  (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦
    Real.rpow_nonneg (norm_nonneg (X ω)) μ)).mp
    (lemma_char_and_moment_perturbationCharFun hX hL hφ hμ0 hμα).hasFiniteIntegral

/-! ### 3. Appendix B: Two-Regime Karamata Bounds for Slowly Varying Functions at Zero -/

private lemma intervalIntegrable_div_of_bdd_on_Ici {ε : ℝ → ℝ} {x₀ M : ℝ} (hx₀ : 0 < x₀)
    (hM : 0 ≤ M) (hmeas : Measurable ε) (hbdd : ∀ t ≥ x₀, |ε t| ≤ M) {a d : ℝ} (ha : x₀ ≤ a)
    (hd : x₀ ≤ d) : IntervalIntegrable (fun t ↦ ε t / t) volume a d := by
  refine intervalIntegrable_iff.mpr (IntegrableOn.mono_set ?_ uIoc_subset_uIcc)
  refine (integrableOn_const (C := M / x₀) (hs := measure_Icc_lt_top.ne)).mono'
    (hmeas.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht_x₀ : x₀ ≤ t := (le_min ha hd).trans ht.1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hx₀.trans_le ht_x₀)]
  exact div_le_div₀ hM (hbdd t ht_x₀) hx₀ ht_x₀

/-- **Proposition B.1** (`main.tex` lines 1036–1057): Karamata's
representation theorem yields $b, C, q > 0$ for Eq. (46) and Eq. (47). -/
theorem prop_slwy {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L) (hL_meas : Measurable L) :
    ∃ b > (0 : ℝ), ∃ C > (0 : ℝ), ∃ q > (0 : ℝ),
      (∀ r > (0 : ℝ), ∀ u : ℝ, 1 ≤ u → u ≤ b * r → L (u / r) ≤ C * u ^ q * L (1 / r)) ∧
      (∀ η > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r ≥ r₀, 0 < L (1 / r) ∧
        ∀ u : ℝ, 0 < u → u ≤ 1 → L (u / r) ≤ C * u ^ (-η) * L (1 / r)) ∧
      (∃ r₀ > (0 : ℝ), ∀ r ≥ r₀, ∀ u ∈ Ioc (0 : ℝ) 1,
        L (u / r) ≤ C * u ^ (-(1 / 2 : ℝ)) * L (1 / r)) := by
  obtain ⟨c, ε, x₀, c₀, hx₀, hc₀, hc_lim, hε_meas, ⟨M₀, hM₀⟩, hε_lim, hrep⟩ :=
    (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hL).hasKaramataRepresentation
      (hL_meas.comp measurable_inv)
  dsimp only at hrep; let q : ℝ := max M₀ 1; have hq_pos : 0 < q := by positivity
  have hε_le_q : ∀ t ≥ x₀, |ε t| ≤ q := fun t ht ↦
    (hM₀ (mem_image_of_mem _ ht)).trans (le_max_left M₀ 1)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (hc_lim.eventually (Ioo_mem_nhds (half_lt_self hc₀) (lt_two_mul_self hc₀)))
  let x₁ : ℝ := max x₀ X₁; have hx₁_pos : 0 < x₁ := hx₀.trans_le (le_max_left _ _)
  let b : ℝ := x₁⁻¹; have hc_bounds : ∀ t ≥ x₁, c₀ / 2 < c t ∧ c t < 2 * c₀ :=
    fun t ht ↦ hX₁ t ((le_max_right _ _).trans ht)
  have hc_ratio : ∀ t₁ ≥ x₁, ∀ t₂ ≥ x₁, c t₁ / c t₂ ≤ 4 := fun t₁ ht₁ t₂ ht₂ ↦ by
    rw [div_le_iff₀ (by linarith [(hc_bounds t₂ ht₂).1] : 0 < c t₂)]
    linarith [(hc_bounds t₁ ht₁).2, (hc_bounds t₂ ht₂).1]
  have hL_pos_x₁ : ∀ r ≥ x₁, 0 < L (1 / r) := fun r hr ↦ by
    rw [one_div, hrep r ((le_max_left _ _).trans hr)]
    exact mul_pos ((half_pos hc₀).trans (hc_bounds r hr).1) (Real.exp_pos _)
  have h_core : ∀ r u : ℝ, x₁ ≤ r → x₁ ≤ r / u →
      L (u / r) ≤ 4 * Real.exp (∫ τ in r..(r / u), ε τ / τ) * L (1 / r) := fun r u hr_x₁ hru_x₁ ↦ by
    have hr_x₀ := (le_max_left _ _).trans hr_x₁; have hru_x₀ := (le_max_left _ _).trans hru_x₁
    have h_ur : L (u / r) = c (r / u) * Real.exp (∫ τ in x₀..(r / u), ε τ / τ) := by
      rw [show u / r = (r / u)⁻¹ from (inv_div r u).symm]; exact hrep (r / u) hru_x₀
    have h_1r : L (1 / r) = c r * Real.exp (∫ τ in x₀..r, ε τ / τ) := one_div r ▸ hrep r hr_x₀
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_div_of_bdd_on_Ici hx₀ hq_pos.le hε_meas hε_le_q le_rfl hr_x₀)
      (intervalIntegrable_div_of_bdd_on_Ici hx₀ hq_pos.le hε_meas hε_le_q hr_x₀ hru_x₀)
    refine (div_le_iff₀ (hL_pos_x₁ r hr_x₁)).mp ?_
    rw [h_ur, h_1r, mul_div_mul_comm, ← Real.exp_sub, show (∫ τ in x₀..(r / u), ε τ / τ) -
      (∫ τ in x₀..r, ε τ / τ) = ∫ τ in r..(r / u), ε τ / τ by linarith]
    exact mul_le_mul_of_nonneg_right (hc_ratio (r / u) hru_x₁ r hr_x₁) (Real.exp_pos _).le
  have h_part1 : ∀ r > (0 : ℝ), ∀ u : ℝ, 1 ≤ u → u ≤ b * r →
      L (u / r) ≤ 4 * u ^ q * L (1 / r) := fun r hr u hu1 hubr ↦ by
    have hu_pos : 0 < u := zero_lt_one.trans_le hu1
    have hru_le_r : r / u ≤ r := div_le_self hr.le hu1
    have hru_ge_x₁ : x₁ ≤ r / u := by
      rw [le_div_iff₀ hu_pos]; have h1 := mul_le_mul_of_nonneg_left hubr hx₁_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hx₁_pos.ne', one_mul] at h1
    have hr_ge_x₁ : x₁ ≤ r := hru_ge_x₁.trans hru_le_r
    have hint_eps := intervalIntegrable_div_of_bdd_on_Ici hx₀ hq_pos.le hε_meas hε_le_q
      ((le_max_left _ _).trans hru_ge_x₁) ((le_max_left _ _).trans hr_ge_x₁)
    have hint_inv : IntervalIntegrable (fun τ : ℝ ↦ (-q) * τ⁻¹) volume (r / u) r :=
      (intervalIntegral.intervalIntegrable_inv (fun τ hτ ↦ by
        rw [uIcc_of_le hru_le_r] at hτ; exact ((div_pos hr hu_pos).trans_le hτ.1).ne')
        continuousOn_id).const_mul (-q)
    have h_int_ge : (-q) * Real.log u ≤ ∫ τ in (r / u)..r, ε τ / τ := by
      rw [show (-q) * Real.log u = ∫ τ in (r / u)..r, (-q) * τ⁻¹ by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (div_pos hr hu_pos) hr,
          div_div_cancel₀ hr.ne']]
      refine intervalIntegral.integral_mono_on hru_le_r hint_inv hint_eps fun τ hτ ↦ ?_
      have h_abs := abs_le.mp (hε_le_q τ (((le_max_left _ _).trans hru_ge_x₁).trans hτ.1))
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right h_abs.1
        (inv_nonneg.mpr ((div_pos hr hu_pos).trans_le hτ.1).le)
    have hexp_le : Real.exp (∫ τ in r..(r / u), ε τ / τ) ≤ u ^ q := by
      rw [intervalIntegral.integral_symm (r / u) r, Real.rpow_def_of_pos hu_pos,
        mul_comm (Real.log u) q]; exact Real.exp_le_exp.mpr (by linarith)
    exact (h_core r u hr_ge_x₁ hru_ge_x₁).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (hL_pos_x₁ r hr_ge_x₁).le)
  have h_part2 : ∀ η > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r ≥ r₀, 0 < L (1 / r) ∧
      ∀ u : ℝ, 0 < u → u ≤ 1 → L (u / r) ≤ 4 * u ^ (-η) * L (1 / r) := fun η hη ↦ by
    obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hε_lim η hη
    let r₀ : ℝ := max x₁ X₂; have hr₀_pos : 0 < r₀ := hx₁_pos.trans_le (le_max_left _ _)
    refine ⟨r₀, hr₀_pos, fun r hr ↦ ⟨hL_pos_x₁ r ((le_max_left _ _).trans hr), fun u hu0 hu1 ↦ ?_⟩⟩
    have hr_pos : 0 < r := hr₀_pos.trans_le hr; have hr_x₁ : x₁ ≤ r := (le_max_left _ _).trans hr
    have hr_le_ru : r ≤ r / u := le_div_self hr_pos.le hu0 hu1
    have hint_eps := intervalIntegrable_div_of_bdd_on_Ici hx₀ hq_pos.le hε_meas hε_le_q
      ((le_max_left _ _).trans hr_x₁) (((le_max_left _ _).trans hr_x₁).trans hr_le_ru)
    have hint_inv : IntervalIntegrable (fun τ : ℝ ↦ η * τ⁻¹) volume r (r / u) :=
      (intervalIntegral.intervalIntegrable_inv (fun τ hτ ↦ by
        rw [uIcc_of_le hr_le_ru] at hτ; exact (hr_pos.trans_le hτ.1).ne')
        continuousOn_id).const_mul η
    have h_int_le : ∫ τ in r..(r / u), ε τ / τ ≤ (-η) * Real.log u := by
      refine (intervalIntegral.integral_mono_on hr_le_ru hint_eps hint_inv
        fun τ hτ ↦ ?_).trans_eq ?_
      · have h_abs : ε τ ≤ η := (le_abs_self _).trans
          (by simpa [Real.dist_eq] using (hX₂ τ (((le_max_right _ _).trans hr).trans hτ.1)).le)
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right h_abs (inv_nonneg.mpr (hr_pos.trans_le hτ.1).le)
      · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr_pos (div_pos hr_pos hu0),
          show (r / u) / r = u⁻¹ by field_simp [hr_pos.ne', hu0.ne'], Real.log_inv]; ring
    have hexp_le : Real.exp (∫ τ in r..(r / u), ε τ / τ) ≤ u ^ (-η) := by
      rw [Real.rpow_def_of_pos hu0, mul_comm (Real.log u) (-η)]; exact Real.exp_le_exp.mpr h_int_le
    exact (h_core r u hr_x₁ (hr_x₁.trans hr_le_ru)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (hL_pos_x₁ r hr_x₁).le)
  obtain ⟨r₀_half, hr₀_half_pos, hr₀_half⟩ := h_part2 (1 / 2) (by norm_num)
  exact ⟨b, inv_pos.mpr hx₁_pos, 4, by norm_num, q, hq_pos, h_part1, h_part2,
    ⟨r₀_half, hr₀_half_pos, fun r hr u hu ↦ (hr₀_half r hr).2 u hu.1 hu.2⟩⟩

/-- Euclidean corollary of Proposition B.1 on `EuclideanSpace ℝ (Fin d)`. -/
theorem prop_slwy_euclidean (d : ℕ) {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hL_meas : Measurable L) : ∃ b > (0 : ℝ), ∃ C > (0 : ℝ), ∃ q > (0 : ℝ),
      (∀ r > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ ‖x‖ → ‖x‖ ≤ b * r →
        L (‖x‖ / r) ≤ C * ‖x‖ ^ q * L (1 / r)) ∧
      (∀ η > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r ≥ r₀, 0 < L (1 / r) ∧
        ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → ‖x‖ ≤ 1 →
          L (‖x‖ / r) ≤ C * ‖x‖ ^ (-η) * L (1 / r)) ∧
      (∃ r₀ > (0 : ℝ), ∀ r ≥ r₀, ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → ‖x‖ ≤ 1 →
        L (‖x‖ / r) ≤ C * ‖x‖ ^ (-(1 / 2 : ℝ)) * L (1 / r)) := by
  obtain ⟨b, hb, C, hC, q, hq, h1, h2, r₀, hr₀, h3⟩ := prop_slwy hL hL_meas
  refine ⟨b, hb, C, hC, q, hq, fun r hr x hx1 hx2 ↦ h1 r hr ‖x‖ hx1 hx2,
    fun η hη ↦ ?_, ⟨r₀, hr₀, fun r hr x hx0 hx1 ↦ h3 r hr ‖x‖ ⟨norm_pos_iff.mpr hx0, hx1⟩⟩⟩
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := h2 η hη
  exact ⟨r₁, hr₁_pos, fun r hr ↦
    ⟨(hr₁ r hr).1, fun x hx0 hx1 ↦ (hr₁ r hr).2 ‖x‖ (norm_pos_iff.mpr hx0) hx1⟩⟩

/-- Combined $\max(u^q, u^{-1/2})$ form of Proposition B.1 (`main.tex` lines 261 and 566). -/
theorem prop_slwy_max {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L) (hL_meas : Measurable L) :
    ∃ b > (0 : ℝ), ∃ C > (0 : ℝ), ∃ q > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r ≥ r₀, 0 < L (1 / r) ∧
      ∀ u : ℝ, 0 < u → u ≤ b * r →
        L (u / r) ≤ C * max (u ^ q) (u ^ (-(1 / 2 : ℝ))) * L (1 / r) := by
  obtain ⟨b, hb, C, hC, q, hq, h1, h2, _⟩ := prop_slwy hL hL_meas
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := h2 (1 / 2) (by norm_num)
  refine ⟨b, hb, C, hC, q, hq, r₀, hr₀_pos, fun r hr ↦ ⟨(hr₀ r hr).1, fun u hu0 hubr ↦ ?_⟩⟩
  rcases le_total u 1 with hu1 | hu1
  · exact ((hr₀ r hr).2 u hu0 hu1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le) (hr₀ r hr).1.le)
  · exact (h1 r (hr₀_pos.trans_le hr) u hu1 hubr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le) (hr₀ r hr).1.le)

/-- Euclidean combined $\max(\|x\|^q, \|x\|^{-1/2})$ corollary of Proposition B.1. -/
theorem prop_slwy_max_euclidean (d : ℕ) {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hL_meas : Measurable L) : ∃ b > (0 : ℝ), ∃ C > (0 : ℝ), ∃ q > (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ r ≥ r₀, 0 < L (1 / r) ∧ ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → ‖x‖ ≤ b * r →
        L (‖x‖ / r) ≤ C * max (‖x‖ ^ q) (‖x‖ ^ (-(1 / 2 : ℝ))) * L (1 / r) := by
  obtain ⟨b, hb, C, hC, q, hq, r₀, hr₀, h⟩ := prop_slwy_max hL hL_meas
  exact ⟨b, hb, C, hC, q, hq, r₀, hr₀, fun r hr ↦
    ⟨(h r hr).1, fun x hx0 hxbr ↦ (h r hr).2 ‖x‖ (norm_pos_iff.mpr hx0) hxbr⟩⟩

/-! ### 4. Joint Non-Vacuity and Negative-Moment Counterexample -/

private theorem tendsto_one_sub_cexp_neg_div :
    Tendsto (fun u : ℝ ↦ (1 - Complex.exp (-(u : ℂ))) / (u : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (-z)) 1 0 := by
    have h1 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((hasDerivAt_neg (0 : ℂ)).cexp)
    rw [neg_zero, Complex.exp_zero, mul_neg_one, sub_neg_eq_add, zero_add] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hinc : Tendsto (fun u : ℝ ↦ (u : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using Complex.continuous_ofReal.tendsto 0),
      eventually_mem_nhdsWithin.mono fun _ (hu : 0 < _) ↦ Complex.ofReal_ne_zero.mpr hu.ne'⟩
  exact ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp hinc).congr fun _ ↦ by
    simp [Function.comp_apply, div_eq_inv_mul]
private theorem tendsto_const_mul_norm_rpow_nhdsGT_zero {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun k : EuclideanSpace ℝ (Fin 1) ↦ c * ‖k‖ ^ α) (𝓝[≠] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
    have hcont : Continuous (fun k : EuclideanSpace ℝ (Fin 1) ↦ c * ‖k‖ ^ α) :=
      continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le)
    simpa [Real.zero_rpow hα.ne'] using hcont.tendsto 0),
    eventually_mem_nhdsWithin.mono fun _ hk ↦
      mul_pos hc (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) α)⟩

/-- Non-vacuity witness for `HasCharFunRadialAsymptotic` via `paperStableMeasure α 1`. -/
theorem hasCharFunRadialAsymptotic_paperStableMeasure {α : ℝ} (hα : α ∈ Ioc 0 2) :
    HasCharFunRadialAsymptotic (perturbationCharFun
      (euclideanOneEquiv.symm : ℝ → EuclideanSpace ℝ (Fin 1)) (paperStableMeasure α 1)) α
      (fun _ ↦ 1) := by
  rw [hasCharFunRadialAsymptotic_iff]
  refine (tendsto_one_sub_cexp_neg_div.comp
    (tendsto_const_mul_norm_rpow_nhdsGT_zero (c := 1) zero_lt_one hα.1)).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  have heq : perturbationCharFun (euclideanOneEquiv.symm : ℝ → EuclideanSpace ℝ (Fin 1))
      (paperStableMeasure α 1) k = perturbationCharFun1D id (paperStableMeasure α 1) (k 0) := by
    rw [perturbationCharFun_def, perturbationCharFun1D_def]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_); dsimp only
    rw [PiLp.inner_apply, Fin.sum_univ_one, euclideanOneEquiv_symm_apply]; simp [mul_comm]
  rw [heq, perturbationCharFun1D_id_paperStableMeasure hα 1 (k 0)]
  simp only [NNReal.coe_one, one_mul, show |k 0| = ‖k‖ by
    rw [← euclideanOneEquiv.norm_map k, euclideanOneEquiv_apply, Real.norm_eq_abs]]

/-- Counterexample for the `0 ≤ μ` guard in Lemma A.1: $\mathcal{N}(0, 1)$ satisfies
`HasCharFunRadialAsymptotic` ($\alpha = 2$, $L = 1 / 2$) yet $\mathbb{E}[\|X\|^{-1}] = \infty$. -/
theorem not_integrable_norm_rpow_neg_one_gaussian :
    let P : Measure ℝ := gaussianReal 0 1
    let X : ℝ → EuclideanSpace ℝ (Fin 1) := euclideanOneEquiv.symm
    IsProbabilityMeasure P ∧ AEMeasurable X P ∧
      HasCharFunRadialAsymptotic (charFun (P.map X)) 2 (fun _ ↦ 1 / 2) ∧
      ¬ Integrable (fun ω ↦ ‖X ω‖ ^ (-1 : ℝ)) P := by
  refine ⟨inferInstance, euclideanOneEquiv.symm.continuous.aemeasurable, ?_, ?_⟩
  · rw [hasCharFunRadialAsymptotic_iff]
    refine (tendsto_one_sub_cexp_neg_div.comp
      (tendsto_const_mul_norm_rpow_nhdsGT_zero (c := 1 / 2) (by norm_num) two_pos)).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    have h1 : charFun ((gaussianReal 0 1).map
        (euclideanOneEquiv.symm : ℝ → EuclideanSpace ℝ (Fin 1))) k =
        charFun (gaussianReal 0 1) (k 0) := by
      rw [charFun_apply, integral_map euclideanOneEquiv.symm.continuous.aemeasurable (by fun_prop),
        charFun_apply_real]
      refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_); dsimp only
      rw [PiLp.inner_apply, Fin.sum_univ_one, euclideanOneEquiv_symm_apply]; simp [mul_comm]
    have hnorm : ((k 0 : ℂ) ^ 2) = ((‖k‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.rpow_two, ← euclideanOneEquiv.norm_map k,
        euclideanOneEquiv_apply, Real.norm_eq_abs, sq_abs]
    rw [h1, charFun_gaussianReal, hnorm]; simp [div_eq_inv_mul, mul_comm]
  · intro hint; have h_eq_vol := gaussianReal_of_var_ne_zero 0 one_ne_zero
    have hint_vol : IntegrableOn (fun x : ℝ ↦ (gaussianPDF 0 1 x).toReal •
        ‖(euclideanOneEquiv.symm : ℝ → EuclideanSpace ℝ (Fin 1)) x‖ ^ (-1 : ℝ)) (Ioc 0 1) volume :=
      ((integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)).mp (h_eq_vol ▸ hint)).integrableOn
    let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1); have hc_pos : 0 < c := by positivity
    have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 0 1) volume := by
      refine (hint_vol.const_mul c⁻¹).mono' measurable_inv.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1), smul_eq_mul,
        LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hx.1.le, Real.rpow_neg_one,
        gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_def]
      calc x⁻¹ = c⁻¹ * (c * x⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
        _ ≤ c⁻¹ * ((Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
              Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) * x⁻¹) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hx.1.le)) (inv_nonneg.mpr hc_pos.le)
            simp only [c, NNReal.coe_one, mul_one, sub_zero]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2]))
              (by positivity)
    have h_int_iff := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_inv
    rw [intervalIntegrable_inv_iff, uIcc_of_le zero_le_one] at h_int_iff
    exact h_int_iff.elim (by norm_num) fun hmem ↦ hmem ⟨le_rfl, zero_le_one⟩

end Papers.arxiv_2503_02627
