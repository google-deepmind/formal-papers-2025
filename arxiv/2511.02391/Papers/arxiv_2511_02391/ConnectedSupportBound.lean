module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. T. Dung, H. T. P. Thao, "Total variation
   bounds in the Lindeberg central limit theorem", arXiv:2511.02391v2,
   https://arxiv.org/abs/2511.02391. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2511_02391.SteinAndScore

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Connected-Support Total Variation Estimate (Step 1 of Theorem 1.1)

Formalization of Step 1 in the proof of Theorem 1.1 from *Total variation bounds in the Lindeberg
central limit theorem* (`arXiv:2511.02391v2` by N. T. Dung and H. T. P. Thao), under standard Lean
axioms:

1. **Stein solution increment, Stein-kernel truncation, and Chebyshev association bounds**:
   `abs_normalSteinSol_shift_sub_le`, `integral_min_abs_mul_steinKernel_le`, and
   `integral_min_abs_mul_integral_sq_le`.
2. **Connected-support total variation estimate**:
   `totalVariationDist_partialNormSum_le_of_ordConnected`.

## Main declarations

- `Papers.arxiv_2511_02391.abs_normalSteinSol_shift_sub_le`
- `Papers.arxiv_2511_02391.integral_min_abs_mul_steinKernel_le`
- `Papers.arxiv_2511_02391.integral_min_abs_mul_integral_sq_le`
- `Papers.arxiv_2511_02391.totalVariationDist_partialNormSum_le_of_ordConnected`
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02391

/-! ### 1. Increment, Stein-Kernel Truncation, and Chebyshev Association Inequalities -/

section StepOneHelpers

private lemma measurable_setIntegral_Ioi_of_integrable {g : ℝ → ℝ} (hg : Integrable g volume) :
    Measurable (fun x : ℝ ↦ ∫ y in Set.Ioi x, g y) := by
  let gp : ℝ → ℝ := fun y ↦ max (g y) 0
  let gn : ℝ → ℝ := fun y ↦ max (-g y) 0
  have hgp_int : Integrable gp volume := hg.sup (integrable_zero ℝ ℝ volume)
  have hgn_int : Integrable gn volume := hg.neg.sup (integrable_zero ℝ ℝ volume)
  have hgp_mono : Antitone (fun x : ℝ ↦ ∫ y in Set.Ioi x, gp y) := fun a b hab ↦
    setIntegral_mono_set hgp_int.integrableOn (ae_of_all _ fun _ ↦ le_max_right _ _)
      (Eventually.of_forall (Set.Ioi_subset_Ioi hab))
  have hgn_mono : Antitone (fun x : ℝ ↦ ∫ y in Set.Ioi x, gn y) := fun a b hab ↦
    setIntegral_mono_set hgn_int.integrableOn (ae_of_all _ fun _ ↦ le_max_right _ _)
      (Eventually.of_forall (Set.Ioi_subset_Ioi hab))
  have heq : (fun x : ℝ ↦ ∫ y in Set.Ioi x, g y) =
      fun x ↦ (∫ y in Set.Ioi x, gp y) - (∫ y in Set.Ioi x, gn y) := by
    ext x
    have hsplit : g = fun y ↦ gp y - gn y := by
      ext y; dsimp only [gp, gn]; rcases le_total 0 (g y) with hy | hy <;> simp [hy]
    rw [hsplit, integral_sub hgp_int.integrableOn hgn_int.integrableOn]
  rw [heq]
  exact hgp_mono.measurable.sub hgn_mono.measurable

private lemma measurable_steinKernelOfDensity {p : ℝ → ℝ} (hp_meas : Measurable p)
    (hp_int : Integrable p volume) (hxp : Integrable (fun y ↦ y * p y) volume) :
    Measurable (steinKernelOfDensity p) := by
  have hint : Integrable (fun y ↦ (y - ∫ u, u * p u) * p y) volume := by
    have h_eq : (fun y ↦ (y - ∫ u, u * p u) * p y) =
        fun y ↦ y * p y - (∫ u, u * p u) * p y := by ext y; ring
    rw [h_eq]
    exact hxp.sub (hp_int.const_mul _)
  rw [show steinKernelOfDensity p =
      fun x ↦ (∫ y in Set.Ioi x, (y - ∫ u, u * p u) * p y) / p x from
    funext (steinKernelOfDensity_eq p)]
  exact (measurable_setIntegral_Ioi_of_integrable hint).div hp_meas

private lemma integrable_sq_mul_density_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : ℝ → ℝ} (hX : MemLp X 2 P)
    (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) :
    Integrable (fun x ↦ x ^ 2 * p x) volume := by
  have hmem_map : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      hX.aestronglyMeasurable.aemeasurable).mpr hX
  rw [hmap] at hmem_map
  have hint2 : Integrable (fun x ↦ ENNReal.toReal (ENNReal.ofReal (p x)) • (id x ^ 2)) volume :=
    (integrable_withDensity_iff_integrable_smul' hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hmem_map.integrable_sq
  refine hint2.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [id_eq]
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x), mul_comm]

private lemma integrable_id_mul_density_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ → ℝ} (hX : MemLp X 2 P)
    (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) :
    Integrable (fun x ↦ x * p x) volume := by
  have hX_aem : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_aem).mpr inferInstance
  have h1 := ((memLp_map_measure_iff aestronglyMeasurable_id hX_aem).mpr hX).integrable one_le_two
  rw [hmap, integrable_withDensity_iff_integrable_smul' hp_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  exact h1.congr (ae_of_all _ fun y ↦ by
    dsimp only [id_eq]; rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn y), mul_comm])

private lemma integral_id_mul_density_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : ℝ → ℝ} (hX : AEMeasurable X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) :
    ∫ u, u * p u = 0 := by
  have h1 : ∫ x : ℝ, x ∂(P.map X) = 0 := by
    rw [integral_map (φ := X) (f := fun x : ℝ ↦ x) hX aestronglyMeasurable_id]
    exact hmean
  rw [hmap, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  refine Eq.trans ?_ h1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn u), mul_comm]

private lemma density_integrability_facts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ → ℝ} (hX : MemLp X 2 P)
    (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_ac : InformationTheory.IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x) :
    AEMeasurable X P ∧ Measurable p ∧ Integrable p volume ∧
      Integrable (fun x ↦ x ^ 2 * p x) volume ∧ Integrable (fun x ↦ x * p x) volume := by
  have hX_aem : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hp_meas : Measurable p := hp_ac.measurable
  have hp_int : Integrable p volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hmap hp_meas.aemeasurable
      (ae_of_all _ hp_nn)
  exact ⟨hX_aem, hp_meas, hp_int,
    integrable_sq_mul_density_of_memLp hX hmap hp_meas hp_nn,
    integrable_id_mul_density_of_memLp hX hmap hp_meas hp_nn⟩

private lemma steinKernelOfDensity_nonneg_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ → ℝ} (hX : MemLp X 2 P)
    (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_ac : InformationTheory.IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x) (hp_mass : ∫ x, p x = 1)
    (x : ℝ) :
    0 ≤ steinKernelOfDensity p x := by
  obtain ⟨_, hp_meas, hp_int, _, hxp⟩ := density_integrability_facts hX hmap hp_ac hp_nn
  exact steinKernelOfDensity_nonneg hp_nn hp_int hp_mass hxp x

private lemma integrable_finset_sum_step1 {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_step1 {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_step1 s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P) :
    ∫ ω, |W ω| ∂P ≤ √(∫ ω, W ω ^ 2 ∂P) := by
  set c : ℝ := √(∫ ω, W ω ^ 2 ∂P)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = ∫ ω, W ω ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hW1 : Integrable (fun ω ↦ |W ω|) P := (hW.integrable one_le_two).abs
  have hW2 : Integrable (fun ω ↦ W ω ^ 2) P := hW.integrable_sq
  have hsub_int : Integrable (fun ω ↦ W ω ^ 2 - 2 * c * |W ω|) P :=
    hW2.sub (hW1.const_mul (2 * c))
  have h_quad : 0 ≤ ∫ ω, (|W ω| - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (|W ω| - c) ^ 2) = fun ω ↦ (W ω ^ 2 - 2 * c * |W ω|) + c ^ 2 := by
    ext ω
    calc (|W ω| - c) ^ 2 = |W ω| ^ 2 - 2 * c * |W ω| + c ^ 2 := by ring
      _ = (W ω ^ 2 - 2 * c * |W ω|) + c ^ 2 := by rw [sq_abs]
  rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
    integral_sub hW2 (hW1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul, ← hc_sq] at h_quad
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · have hW2_zero : ∫ ω, W ω ^ 2 ∂P = 0 := by rw [← hc_sq, ← hc0]; norm_num
    have hae0 : (fun ω ↦ W ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hW2).mp hW2_zero
    have h_abs0 : ∫ ω, |W ω| ∂P = 0 := by
      refine integral_eq_zero_of_ae (hae0.mono fun ω hω ↦ ?_)
      simp only [Pi.zero_apply, sq_eq_zero_iff] at hω
      simp [hω]
    linarith
  · nlinarith

/-- Increment bound `|f((b_{k,n} s + x) / b_n) - f(b_{k,n} s / b_n)| ≤ (√(8π) / b_n) min(b_n, |x|)`
for the normal Stein solution `f = normalSteinSol h` of a continuous `h` bounded by `1`. -/
theorem abs_normalSteinSol_shift_sub_le {h : ℝ → ℝ} (hcont : Continuous h)
    (hb : ∀ u, |h u| ≤ 1) {b_n : ℝ} (hb_pos : 0 < b_n) (b_kn s x : ℝ) :
    |ProbabilityTheory.normalSteinSol h ((b_kn * s + x) / b_n) -
        ProbabilityTheory.normalSteinSol h ((b_kn * s) / b_n)| ≤
      (√(8 * Real.pi) / b_n) * min b_n |x| := by
  have hsqrt_eq : 2 * √(2 * Real.pi) = √(8 * Real.pi) := by
    nth_rw 1 [(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm]
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  have hfour_le : (4 : ℝ) ≤ √(8 * Real.pi) := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have h16 : (4 : ℝ) = √16 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
    exact Real.sqrt_le_sqrt (by linarith)
  rcases le_or_gt |x| b_n with hx_le | hx_gt
  · have hh_int : Integrable h (gaussianReal 0 1) :=
      Integrable.of_bound hcont.aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hb u)
    have hdiff := ProbabilityTheory.differentiable_normalSteinSol hcont hh_int
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hdiff y)
      (fun y _ ↦ by
        rw [Real.norm_eq_abs]
        exact abs_deriv_normalSteinSol_le_four hcont.measurable hb y)
      convex_univ (Set.mem_univ ((b_kn * s) / b_n)) (Set.mem_univ ((b_kn * s + x) / b_n))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
    have hsub : (b_kn * s + x) / b_n - (b_kn * s) / b_n = x / b_n := by ring
    rw [hsub, abs_div, abs_of_pos hb_pos] at hlip
    rw [min_eq_right hx_le]
    calc |ProbabilityTheory.normalSteinSol h ((b_kn * s + x) / b_n) -
            ProbabilityTheory.normalSteinSol h ((b_kn * s) / b_n)|
        ≤ 4 * (|x| / b_n) := hlip
      _ = (4 / b_n) * |x| := by ring
      _ ≤ (√(8 * Real.pi) / b_n) * |x| :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfour_le hb_pos.le) (abs_nonneg x)
  · rw [min_eq_left hx_gt.le, div_mul_cancel₀ _ hb_pos.ne', ← hsqrt_eq]
    have h1 := abs_normalSteinSol_le_sqrt_two_mul_pi hcont.measurable hb ((b_kn * s + x) / b_n)
    have h2 := abs_normalSteinSol_le_sqrt_two_mul_pi hcont.measurable hb ((b_kn * s) / b_n)
    linarith [abs_sub (ProbabilityTheory.normalSteinSol h ((b_kn * s + x) / b_n))
      (ProbabilityTheory.normalSteinSol h ((b_kn * s) / b_n))]

/-- First Stein-kernel truncation estimate `E[min(b, |X|) τ_p(X)] ≤ E[|X|² min(b, |X|)]` for a
centered `L²` random variable `X` with locally AC density `p` supported on an order-connected
interval. -/
theorem integral_min_abs_mul_steinKernel_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ → ℝ} (hX : MemLp X 2 P)
    (hmean : ∫ ω, X ω ∂P = 0)
    (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_ac : InformationTheory.IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x) (hp_mass : ∫ x, p x = 1)
    (hconn : Set.OrdConnected {x : ℝ | 0 < p x}) {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, min b |X ω| * steinKernelOfDensity p (X ω) ∂P ≤
      ∫ ω, |X ω| ^ 2 * min b |X ω| ∂P := by
  obtain ⟨hX_aem, hp_meas, hp_int, h_sq, hxp⟩ := density_integrability_facts hX hmap hp_ac hp_nn
  have hmean_p := integral_id_mul_density_eq_zero hX_aem hmean hmap hp_meas hp_nn
  let Φ : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, min b |u|
  have hcont_min : Continuous (fun u : ℝ ↦ min b |u|) :=
    continuous_const.min continuous_abs
  have hΦ_hd : ∀ x : ℝ, HasDerivAt Φ (min b |x|) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_min.intervalIntegrable 0 x)
      (hcont_min.stronglyMeasurableAtFilter volume (𝓝 x)) hcont_min.continuousAt
  have hΦ_diff : Differentiable ℝ Φ := fun x ↦ (hΦ_hd x).differentiableAt
  have hΦ_deriv : ∀ x : ℝ, deriv Φ x = min b |x| := fun x ↦ (hΦ_hd x).deriv
  have hΦ_deriv_bdd : ∀ x : ℝ, |deriv Φ x| ≤ b := fun x ↦ by
    rw [hΦ_deriv x, abs_of_nonneg (le_min hb (abs_nonneg x))]
    exact min_le_left b |x|
  have hibp := integral_deriv_mul_steinKernelOfDensity_mul_eq_of_ordConnected
    hp_nn hp_int hp_mass h_sq hconn hΦ_diff hΦ_deriv_bdd
  simp_rw [hΦ_deriv, hmean_p, sub_zero] at hibp
  have hpoint (x : ℝ) : Φ x * x ≤ |x| ^ 2 * min b |x| := by
    rcases le_or_gt 0 x with hx | hx
    · have hΦ_le : Φ x ≤ x * min b |x| := by
        have h1 : Φ x ≤ ∫ _ in (0 : ℝ)..x, min b |x| :=
          intervalIntegral.integral_mono_on hx (hcont_min.intervalIntegrable 0 x)
            intervalIntegrable_const fun u hu ↦
              min_le_min_left b (by rw [abs_of_nonneg hu.1, abs_of_nonneg hx]; exact hu.2)
        simpa using h1
      calc Φ x * x ≤ (x * min b |x|) * x := mul_le_mul_of_nonneg_right hΦ_le hx
        _ = |x| ^ 2 * min b |x| := by rw [sq_abs]; ring
    · have hnegΦ_le : -Φ x ≤ (-x) * min b |x| := by
        dsimp only [Φ]
        rw [intervalIntegral.integral_symm, neg_neg]
        have h1 : (∫ u in x..(0 : ℝ), min b |u|) ≤ ∫ _ in x..(0 : ℝ), min b |x| :=
          intervalIntegral.integral_mono_on hx.le (hcont_min.intervalIntegrable x 0)
            intervalIntegrable_const fun u hu ↦
              min_le_min_left b (by
                rw [abs_of_nonpos hu.2, abs_of_nonpos hx.le]
                exact neg_le_neg hu.1)
        simpa using h1
      calc Φ x * x = (-Φ x) * (-x) := by ring
        _ ≤ ((-x) * min b |x|) * (-x) :=
            mul_le_mul_of_nonneg_right hnegΦ_le (neg_nonneg.mpr hx.le)
        _ = |x| ^ 2 * min b |x| := by rw [sq_abs]; ring
  have hΦ_abs (x : ℝ) : |Φ x| ≤ b * |x| := by
    dsimp only [Φ]
    rcases le_or_gt 0 x with hx | hx
    · have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..x, min b |u| :=
        intervalIntegral.integral_nonneg hx fun u _ ↦ le_min hb (abs_nonneg u)
      rw [abs_of_nonneg hnonneg, abs_of_nonneg hx]
      have h1 : (∫ u in (0 : ℝ)..x, min b |u|) ≤ ∫ _ in (0 : ℝ)..x, b :=
        intervalIntegral.integral_mono_on hx (hcont_min.intervalIntegrable 0 x)
          intervalIntegrable_const fun u _ ↦ min_le_left b |u|
      simpa [mul_comm] using h1
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_neg hx]
      have hnonneg : 0 ≤ ∫ u in x..(0 : ℝ), min b |u| :=
        intervalIntegral.integral_nonneg hx.le fun u _ ↦ le_min hb (abs_nonneg u)
      rw [abs_of_nonneg hnonneg]
      have h1 : (∫ u in x..(0 : ℝ), min b |u|) ≤ ∫ _ in x..(0 : ℝ), b :=
        intervalIntegral.integral_mono_on hx.le (hcont_min.intervalIntegrable x 0)
          intervalIntegrable_const fun u _ ↦ min_le_left b |u|
      simpa [mul_comm] using h1
  have hint_lhs : Integrable (fun x ↦ Φ x * x * p x) volume := by
    refine (h_sq.const_mul b).mono'
      (((hΦ_diff.continuous.mul continuous_id).measurable.mul hp_meas).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nn x)]
    calc |Φ x| * |x| * p x ≤ (b * |x|) * |x| * p x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hΦ_abs x) (abs_nonneg x)) (hp_nn x)
      _ = b * (x ^ 2 * p x) := by rw [← sq_abs]; ring
  have hint_rhs : Integrable (fun x ↦ (|x| ^ 2 * min b |x|) * p x) volume := by
    refine (h_sq.const_mul b).mono'
      ((((continuous_abs.pow 2).mul hcont_min).measurable.mul hp_meas).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (le_min hb (abs_nonneg x)), abs_of_nonneg (hp_nn x), sq_abs]
    calc x ^ 2 * min b |x| * p x ≤ x ^ 2 * b * p x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_left b |x|) (sq_nonneg x)) (hp_nn x)
      _ = b * (x ^ 2 * p x) := by ring
  have hsk_meas := measurable_steinKernelOfDensity hp_meas hp_int hxp
  have hmeas_lhs : AEStronglyMeasurable (fun x ↦ min b |x| * steinKernelOfDensity p x) (P.map X) :=
    (hcont_min.measurable.mul hsk_meas).aestronglyMeasurable
  have hmeas_rhs : AEStronglyMeasurable (fun x ↦ |x| ^ 2 * min b |x|) (P.map X) :=
    ((continuous_abs.pow 2).mul hcont_min).measurable.aestronglyMeasurable
  rw [← integral_map hX_aem hmeas_lhs, ← integral_map hX_aem hmeas_rhs, hmap,
    integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_eq_L : (∫ x, ENNReal.toReal (ENNReal.ofReal (p x)) •
        (min b |x| * steinKernelOfDensity p x)) =
      ∫ x, min b |x| * steinKernelOfDensity p x * p x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x)]
    ring
  have h_eq_R : (∫ x, ENNReal.toReal (ENNReal.ofReal (p x)) • (|x| ^ 2 * min b |x|)) =
      ∫ x, (|x| ^ 2 * min b |x|) * p x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x)]
    ring
  rw [h_eq_L, h_eq_R, hibp]
  exact integral_mono hint_lhs hint_rhs fun x ↦
    mul_le_mul_of_nonneg_right (hpoint x) (hp_nn x)

/-- Chebyshev's association inequality `E[min(b, |X|)] * E[X²] ≤ E[|X|² min(b, |X|)]` for any
`L²` random variable `X` and `b ≥ 0`. -/
theorem integral_min_abs_mul_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {b : ℝ} (hb : 0 ≤ b) :
    (∫ ω, min b |X ω| ∂P) * (∫ ω, X ω ^ 2 ∂P) ≤
      ∫ ω, |X ω| ^ 2 * min b |X ω| ∂P := by
  let μ : Measure ℝ := P.map X
  have hX_aem : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX_aem).mpr inferInstance
  have hcont_min : Continuous (fun x : ℝ ↦ min b |x|) := continuous_const.min continuous_abs
  have hf_int : Integrable (fun x : ℝ ↦ min b |x|) μ :=
    Integrable.of_bound hcont_min.aestronglyMeasurable b
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (le_min hb (abs_nonneg x))]
        exact min_le_left b |x|)
  have hg_mem : MemLp id 2 μ := (memLp_map_measure_iff aestronglyMeasurable_id hX_aem).mpr hX
  have hg_int : Integrable (fun x : ℝ ↦ |x| ^ 2) μ := by
    simpa [sq_abs] using hg_mem.integrable_sq
  have hfg_int : Integrable (fun x : ℝ ↦ |x| ^ 2 * min b |x|) μ := by
    refine (hg_int.const_mul b).mono'
      (((continuous_abs.pow 2).mul hcont_min).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (le_min hb (abs_nonneg x)))]
    nlinarith [sq_nonneg |x|, min_le_left b |x|]
  have h_nn :
      0 ≤ ∫ q : ℝ × ℝ, (min b |q.1| - min b |q.2|) * (|q.1| ^ 2 - |q.2| ^ 2) ∂(μ.prod μ) := by
    refine integral_nonneg fun q ↦ ?_
    rcases le_or_gt |q.1| |q.2| with h12 | h21
    · have ha : min b |q.1| - min b |q.2| ≤ 0 := sub_nonpos.mpr (min_le_min_left b h12)
      have hb' : |q.1| ^ 2 - |q.2| ^ 2 ≤ 0 :=
        sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h12 2)
      exact mul_nonneg_of_nonpos_of_nonpos ha hb'
    · have ha : 0 ≤ min b |q.1| - min b |q.2| := sub_nonneg.mpr (min_le_min_left b h21.le)
      have hb' : 0 ≤ |q.1| ^ 2 - |q.2| ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h21.le 2)
      exact mul_nonneg ha hb'
  have h1 : Integrable (fun q : ℝ × ℝ ↦ |q.1| ^ 2 * min b |q.1|) (μ.prod μ) := by
    simpa using hfg_int.mul_prod (integrable_const (1 : ℝ) (μ := μ))
  have h2 : Integrable (fun q : ℝ × ℝ ↦ |q.2| ^ 2 * min b |q.2|) (μ.prod μ) := by
    simpa using (integrable_const (1 : ℝ) (μ := μ)).mul_prod hfg_int
  have h3 : Integrable (fun q : ℝ × ℝ ↦ min b |q.1| * |q.2| ^ 2) (μ.prod μ) :=
    hf_int.mul_prod hg_int
  have h4 : Integrable (fun q : ℝ × ℝ ↦ min b |q.2| * |q.1| ^ 2) (μ.prod μ) :=
    (hg_int.mul_prod hf_int).congr (ae_of_all _ fun q ↦ mul_comm _ _)
  have h_eq_prod :
      (∫ q : ℝ × ℝ, (min b |q.1| - min b |q.2|) * (|q.1| ^ 2 - |q.2| ^ 2) ∂(μ.prod μ)) =
      (∫ q : ℝ × ℝ, |q.1| ^ 2 * min b |q.1| ∂(μ.prod μ)) +
        (∫ q : ℝ × ℝ, |q.2| ^ 2 * min b |q.2| ∂(μ.prod μ)) -
        ((∫ q : ℝ × ℝ, min b |q.1| * |q.2| ^ 2 ∂(μ.prod μ)) +
          (∫ q : ℝ × ℝ, min b |q.2| * |q.1| ^ 2 ∂(μ.prod μ))) := by
    rw [← integral_add h1 h2, ← integral_add h3 h4]
    refine Eq.trans ?_ (integral_sub (h1.add h2) (h3.add h4))
    refine integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; ring)
  rw [h_eq_prod] at h_nn
  have hi1 : ∫ q : ℝ × ℝ, |q.1| ^ 2 * min b |q.1| ∂(μ.prod μ) = ∫ x, |x| ^ 2 * min b |x| ∂μ := by
    have h := integral_prod_mul (μ := μ) (ν := μ)
      (f := fun x : ℝ ↦ |x| ^ 2 * min b |x|) (g := fun _ : ℝ ↦ (1 : ℝ))
    simpa [mul_one, integral_const, probReal_univ] using h
  have hi2 : ∫ q : ℝ × ℝ, |q.2| ^ 2 * min b |q.2| ∂(μ.prod μ) = ∫ x, |x| ^ 2 * min b |x| ∂μ := by
    have h := integral_prod_mul (μ := μ) (ν := μ)
      (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ |y| ^ 2 * min b |y|)
    simpa [one_mul, integral_const, probReal_univ] using h
  have hi3 : ∫ q : ℝ × ℝ, min b |q.1| * |q.2| ^ 2 ∂(μ.prod μ) =
      (∫ x, min b |x| ∂μ) * (∫ x, |x| ^ 2 ∂μ) :=
    integral_prod_mul (μ := μ) (ν := μ) (f := fun x : ℝ ↦ min b |x|) (g := fun y : ℝ ↦ |y| ^ 2)
  have hi4 : ∫ q : ℝ × ℝ, min b |q.2| * |q.1| ^ 2 ∂(μ.prod μ) =
      (∫ x, |x| ^ 2 ∂μ) * (∫ x, min b |x| ∂μ) := by
    rw [show (fun q : ℝ × ℝ ↦ min b |q.2| * |q.1| ^ 2) =
        fun q ↦ |q.1| ^ 2 * min b |q.2| from funext fun q ↦ mul_comm _ _]
    exact integral_prod_mul (μ := μ) (ν := μ)
      (f := fun x : ℝ ↦ |x| ^ 2) (g := fun y : ℝ ↦ min b |y|)
  rw [hi1, hi2, hi3, hi4] at h_nn
  have hμ_le : (∫ x, min b |x| ∂μ) * (∫ x, |x| ^ 2 ∂μ) ≤ ∫ x, |x| ^ 2 * min b |x| ∂μ := by
    linarith
  have hm1 : ∫ ω, min b |X ω| ∂P = ∫ x, min b |x| ∂μ :=
    (integral_map hX_aem hcont_min.aestronglyMeasurable).symm
  have hm2 : ∫ ω, X ω ^ 2 ∂P = ∫ x, |x| ^ 2 ∂μ := by
    have h := (integral_map hX_aem (continuous_abs.pow 2).aestronglyMeasurable).symm
    simpa [sq_abs] using h
  have hm3 : ∫ ω, |X ω| ^ 2 * min b |X ω| ∂P = ∫ x, |x| ^ 2 * min b |x| ∂μ :=
    (integral_map hX_aem ((continuous_abs.pow 2).mul hcont_min).aestronglyMeasurable).symm
  rw [hm1, hm2, hm3]
  exact hμ_le

private lemma indepFun_X_prod_leaveOneOut {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {p : ℕ → ℝ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (hp : ∀ i, Measurable (p i))
    (n k : ℕ) :
    IndepFun (X k) (fun ω ↦ (leaveOneOutSum P X n k ω, leaveOneOutSteinWeight P X p n k ω)) P := by
  let Y : ℕ → Ω → ℝ := fun i ↦ (hX i).mk (X i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX i).measurable_mk
  have hXY : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX i).ae_eq_mk
  have hindepY : iIndepFun Y P := hindep.congr hXY
  let s : Finset ℕ := (Finset.range n).erase k
  have hdisj : Disjoint ({k} : Set ℕ) (↑s : Set ℕ) :=
    Set.disjoint_singleton_left.mpr (Finset.mem_coe.not.mpr (Finset.notMem_erase k _))
  have hset := hindepY.indepFun_set ({k} : Set ℕ) (↑s : Set ℕ) hdisj hY_meas
  let b : ℝ := leaveOneOutStd P X n k
  let σ2 : ℕ → ℝ := fun i ↦ ∫ ω', X i ω' ^ 2 ∂P
  have hL : Measurable (fun z : ({k} : Set ℕ) → ℝ ↦ z ⟨k, Set.mem_singleton k⟩) :=
    measurable_pi_apply (⟨k, Set.mem_singleton k⟩ : ({k} : Set ℕ))
  have hR : Measurable (fun z : (↑s : Set ℕ) → ℝ ↦
      ((∑ i ∈ s.attach, z ⟨i.1, Finset.mem_coe.mpr i.2⟩) / b,
        (∑ i ∈ s.attach, σ2 i.1 * (-rawDensityScore (p i.1)
          (z ⟨i.1, Finset.mem_coe.mpr i.2⟩))) / b)) := by
    refine Measurable.prodMk ?_ ?_
    · refine (Finset.measurable_fun_sum s.attach fun i _ ↦ ?_).div_const b
      exact measurable_pi_apply (⟨i.1, Finset.mem_coe.mpr i.2⟩ : (↑s : Set ℕ))
    · refine (Finset.measurable_fun_sum s.attach fun i _ ↦ ?_).div_const b
      simp_rw [rawDensityScore_eq]
      exact measurable_const.mul
        (((measurable_deriv (p i.1)).div (hp i.1)).neg.comp
          (measurable_pi_apply (⟨i.1, Finset.mem_coe.mpr i.2⟩ : (↑s : Set ℕ))))
  have hind_comp := hset.comp hL hR
  have hR_eq : (fun ω ↦
        ((∑ i ∈ s.attach, Y i.1 ω) / b,
          (∑ i ∈ s.attach, σ2 i.1 * (-rawDensityScore (p i.1) (Y i.1 ω))) / b)) =
      fun ω ↦ ((∑ i ∈ s, Y i ω) / b, (∑ i ∈ s, σ2 i * (-rawDensityScore (p i) (Y i ω))) / b) := by
    ext ω
    · exact congrArg (· / b) (Finset.sum_attach s fun i ↦ Y i ω)
    · exact congrArg (· / b) (Finset.sum_attach s fun i ↦ σ2 i * (-rawDensityScore (p i) (Y i ω)))
  have hV_ae : (fun ω ↦ ((∑ i ∈ s, Y i ω) / b,
        (∑ i ∈ s, σ2 i * (-rawDensityScore (p i) (Y i ω))) / b)) =ᵐ[P]
      fun ω ↦ (leaveOneOutSum P X n k ω, leaveOneOutSteinWeight P X p n k ω) := by
    have h1 : (fun ω ↦ ∑ i ∈ s, Y i ω) =ᵐ[P] fun ω ↦ ∑ i ∈ s, X i ω :=
      (Filter.eventually_all_finset s).mpr (fun i _ ↦ (hXY i).symm) |>.mono fun ω hω ↦
        Finset.sum_congr rfl fun i hi ↦ hω i hi
    have h2 : (fun ω ↦ ∑ i ∈ s, σ2 i * (-rawDensityScore (p i) (Y i ω))) =ᵐ[P]
        fun ω ↦ ∑ i ∈ s, σ2 i * (-rawDensityScore (p i) (X i ω)) :=
      (Filter.eventually_all_finset s).mpr (fun i _ ↦ (hXY i).symm) |>.mono fun ω hω ↦
        Finset.sum_congr rfl fun i hi ↦ by rw [hω i hi]
    filter_upwards [h1, h2] with ω h1ω h2ω
    simp only [leaveOneOutSum_eq, leaveOneOutSteinWeight_eq, Finset.filter_ne', s, b, σ2]
    exact Prod.ext (congrArg (· / leaveOneOutStd P X n k) h1ω)
      (congrArg (· / leaveOneOutStd P X n k) h2ω)
  have hind_YV : IndepFun (Y k)
      (fun ω ↦ ((∑ i ∈ s, Y i ω) / b,
        (∑ i ∈ s, σ2 i * (-rawDensityScore (p i) (Y i ω))) / b)) P := by
    have hc : ((fun z : (↑s : Set ℕ) → ℝ ↦
        ((∑ i ∈ s.attach, z ⟨i.1, Finset.mem_coe.mpr i.2⟩) / b,
          (∑ i ∈ s.attach, σ2 i.1 * (-rawDensityScore (p i.1)
            (z ⟨i.1, Finset.mem_coe.mpr i.2⟩))) / b)) ∘
        fun ω (i : (↑s : Set ℕ)) ↦ Y i.1 ω) =
        fun ω ↦ ((∑ i ∈ s, Y i ω) / b,
          (∑ i ∈ s, σ2 i * (-rawDensityScore (p i) (Y i ω))) / b) := by
      rw [← hR_eq]; rfl
    have hl : ((fun z : ({k} : Set ℕ) → ℝ ↦ z ⟨k, Set.mem_singleton k⟩) ∘
        fun ω (i : ({k} : Set ℕ)) ↦ Y i.1 ω) = Y k := rfl
    rwa [hl, hc] at hind_comp
  exact hind_YV.congr (hXY k).symm hV_ae

private lemma integrable_steinKernelOfDensity_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ → ℝ} (hX : MemLp X 2 P)
    (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_ac : InformationTheory.IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x) (hp_mass : ∫ x, p x = 1)
    (hconn : Set.OrdConnected {x : ℝ | 0 < p x}) :
    Integrable (fun ω ↦ steinKernelOfDensity p (X ω)) P := by
  obtain ⟨hX_aem, hp_meas, hp_int, h_sq, hxp⟩ := density_integrability_facts hX hmap hp_ac hp_nn
  have hint_prod := integrable_steinKernelOfDensity_mul hp_nn hp_int hp_mass h_sq hconn
  have hsk_meas := measurable_steinKernelOfDensity hp_meas hp_int hxp
  have hint_map : Integrable (steinKernelOfDensity p) (P.map X) := by
    rw [hmap, integrable_withDensity_iff_integrable_smul' hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_prod.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x), mul_comm]
  exact (integrable_map_measure hint_map.aestronglyMeasurable hX_aem).mp hint_map

private lemma integral_steinKernelOfDensity_comp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ → ℝ} (hX : MemLp X 2 P)
    (hmean : ∫ ω, X ω ∂P = 0)
    (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_ac : InformationTheory.IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x) (hp_mass : ∫ x, p x = 1)
    (hconn : Set.OrdConnected {x : ℝ | 0 < p x}) :
    ∫ ω, steinKernelOfDensity p (X ω) ∂P = ∫ ω, X ω ^ 2 ∂P := by
  obtain ⟨hX_aem, hp_meas, hp_int, h_sq, hxp⟩ := density_integrability_facts hX hmap hp_ac hp_nn
  have hmean_p := integral_id_mul_density_eq_zero hX_aem hmean hmap hp_meas hp_nn
  have hsk_meas := measurable_steinKernelOfDensity hp_meas hp_int hxp
  rw [← integral_map hX_aem hsk_meas.aestronglyMeasurable, hmap,
    integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_eq1 : (∫ x, ENNReal.toReal (ENNReal.ofReal (p x)) • steinKernelOfDensity p x) =
      ∫ x, steinKernelOfDensity p x * p x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x), mul_comm]
  rw [h_eq1, integral_steinKernelOfDensity_mul_eq_variance hp_nn hp_int hp_mass h_sq hconn]
  simp_rw [hmean_p, sub_zero]
  have h_eq2 : (∫ x, x ^ 2 * p x) = ∫ x : ℝ, x ^ 2 ∂(P.map X) := by
    rw [hmap, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x), mul_comm]
  rw [h_eq2, integral_map (φ := X) (f := fun x : ℝ ↦ x ^ 2) hX_aem
    (continuous_id.pow 2).aestronglyMeasurable]

private lemma normalSteinSol_properties {h : ℝ → ℝ} (hcont : Continuous h)
    (hb : ∀ u, |h u| ≤ 1) :
    Integrable h (gaussianReal 0 1) ∧
      ContDiff ℝ 1 (ProbabilityTheory.normalSteinSol h) ∧
      (∀ u, |ProbabilityTheory.normalSteinSol h u| ≤ √(2 * Real.pi)) ∧
      (∀ u, |deriv (ProbabilityTheory.normalSteinSol h) u| ≤ 4) := by
  have hh_int : Integrable h (gaussianReal 0 1) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hb u)
  exact ⟨hh_int, ProbabilityTheory.contDiff_one_normalSteinSol hcont hh_int,
    abs_normalSteinSol_le_sqrt_two_mul_pi hcont.measurable hb,
    abs_deriv_normalSteinSol_le_four hcont.measurable hb⟩

private lemma integral_X_mul_normalSteinSol_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {p : ℕ → ℝ → ℝ} (hindep : iIndepFun X P)
    (hmem : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P)
    (hmap : ∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    (hp_ac : ∀ i, InformationTheory.IsLocallyAC (p i))
    (hp_nn : ∀ i x, 0 ≤ p i x) (hp_mass : ∀ i, ∫ x, p i x = 1)
    {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (hconn : Set.OrdConnected {x : ℝ | 0 < p k x})
    {h : ℝ → ℝ} (hcont : Continuous h) (hb : ∀ u, |h u| ≤ 1) :
    ∫ ω, X k ω * ProbabilityTheory.normalSteinSol h (partialNormSum P X n ω) ∂P =
      (partialNormStd P X n)⁻¹ *
        ∫ ω, deriv (ProbabilityTheory.normalSteinSol h) (partialNormSum P X n ω) *
          steinKernelOfDensity (p k) (X k ω) ∂P := by
  have hX : ∀ i, AEMeasurable (X i) P := fun i ↦ (hmem i).aestronglyMeasurable.aemeasurable
  let b_n : ℝ := partialNormStd P X n
  let b_kn : ℝ := leaveOneOutStd P X n k
  have hb_n_pos : 0 < b_n := partialNormStd_pos P X (by omega) (fun i _ ↦ hpos i)
  have hb_kn_pos : 0 < b_kn := leaveOneOutStd_pos P X hn hk (fun i _ ↦ hpos i)
  let f : ℝ → ℝ := ProbabilityTheory.normalSteinSol h
  obtain ⟨_, hf_c1, hf_bdd, hf'_bdd⟩ := normalSteinSol_properties hcont hb
  let S_kn : Ω → ℝ := leaveOneOutSum P X n k
  have hS_aem : AEMeasurable S_kn P := aemeasurable_leaveOneOutSum (fun i _ ↦ hX i) k
  have hind : IndepFun (X k) S_kn P := indepFun_X_leaveOneOutSum hindep hX hk
  have hprod_eq : P.map (fun ω ↦ (X k ω, S_kn ω)) = (P.map (X k)).prod (P.map S_kn) :=
    hind.map_prod_eq_prod_map_map (hX k) hS_aem
  have : IsProbabilityMeasure (P.map (X k)) :=
    (Measure.isProbabilityMeasure_map_iff (hX k)).mpr inferInstance
  have : IsProbabilityMeasure (P.map S_kn) :=
    (Measure.isProbabilityMeasure_map_iff hS_aem).mpr inferInstance
  let G₁ : ℝ × ℝ → ℝ := fun q ↦ q.1 * f ((b_kn * q.2 + q.1) / b_n)
  let G₂ : ℝ × ℝ → ℝ := fun q ↦ deriv f ((b_kn * q.2 + q.1) / b_n) * steinKernelOfDensity (p k) q.1
  have hG₁_meas : Measurable G₁ :=
    measurable_fst.mul (hf_c1.continuous.measurable.comp
      (((continuous_const.mul continuous_snd).add continuous_fst).div_const b_n).measurable)
  have hG₁_int : Integrable G₁ ((P.map (X k)).prod (P.map S_kn)) := by
    have hXk1 : Integrable (fun x : ℝ ↦ |x|) (P.map (X k)) :=
      ((memLp_map_measure_iff aestronglyMeasurable_id (hX k)).mpr (hmem k)).integrable one_le_two
        |>.abs
    have hdom : Integrable (fun q : ℝ × ℝ ↦ (√(2 * Real.pi) * |q.1|) * (1 : ℝ))
        ((P.map (X k)).prod (P.map S_kn)) :=
      (hXk1.const_mul √(2 * Real.pi)).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hG₁_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_one]
    calc |q.1| * |f ((b_kn * q.2 + q.1) / b_n)| ≤ |q.1| * √(2 * Real.pi) :=
          mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg q.1)
      _ = √(2 * Real.pi) * |q.1| := mul_comm _ _
  have hp_meas := (hp_ac k).measurable
  have hp_int : Integrable (p k) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity (hmap k) hp_meas.aemeasurable
      (ae_of_all _ (hp_nn k))
  have hxp := integrable_id_mul_density_of_memLp (hmem k) (hmap k) hp_meas (hp_nn k)
  have hsk_meas := measurable_steinKernelOfDensity hp_meas hp_int hxp
  have hsk_map_int : Integrable (steinKernelOfDensity (p k)) (P.map (X k)) := by
    have h1 := integrable_steinKernelOfDensity_comp (hmem k) (hmap k) (hp_ac k) (hp_nn k)
      (hp_mass k) hconn
    exact (integrable_map_measure hsk_meas.aestronglyMeasurable (hX k)).mpr h1
  have hG₂_meas : Measurable G₂ :=
    (((hf_c1.continuous_deriv le_rfl).comp
      (((continuous_const.mul continuous_snd).add continuous_fst).div_const b_n)).measurable).mul
      (hsk_meas.comp measurable_fst)
  have hG₂_int : Integrable G₂ ((P.map (X k)).prod (P.map S_kn)) := by
    have hdom : Integrable (fun q : ℝ × ℝ ↦ (4 * steinKernelOfDensity (p k) q.1) * (1 : ℝ))
        ((P.map (X k)).prod (P.map S_kn)) :=
      (hsk_map_int.const_mul 4).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hG₂_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have hsk_nn := steinKernelOfDensity_nonneg_of_memLp (hmem k) (hmap k) (hp_ac k) (hp_nn k)
      (hp_mass k) q.1
    rw [Real.norm_eq_abs, abs_mul, mul_one, abs_of_nonneg hsk_nn]
    exact mul_le_mul_of_nonneg_right (hf'_bdd _) hsk_nn
  have hinner (s : ℝ) : ∫ x, G₁ (x, s) ∂(P.map (X k)) =
      b_n⁻¹ * ∫ x, G₂ (x, s) ∂(P.map (X k)) := by
    let φ : ℝ → ℝ := fun x ↦ f ((b_kn * s + x) / b_n)
    have hφ_diff : Differentiable ℝ φ := fun x ↦
      (hf_c1.differentiable one_ne_zero _).comp x
        (((hasDerivAt_id x).const_add (b_kn * s)).div_const b_n).differentiableAt
    have hφ_der (x : ℝ) : deriv φ x = b_n⁻¹ * deriv f ((b_kn * s + x) / b_n) := by
      have hd := ((hf_c1.differentiable one_ne_zero ((b_kn * s + x) / b_n)).hasDerivAt.comp x
        (((hasDerivAt_id x).const_add (b_kn * s)).div_const b_n)).deriv
      simpa [φ, f, Function.comp_def, div_eq_inv_mul, mul_comm] using hd
    have hφ_B : ∀ x, |deriv φ x| ≤ b_n⁻¹ * 4 := fun x ↦ by
      rw [hφ_der x, abs_mul, abs_of_pos (inv_pos.mpr hb_n_pos)]
      exact mul_le_mul_of_nonneg_left (hf'_bdd _) (inv_pos.mpr hb_n_pos).le
    have h_sq := integrable_sq_mul_density_of_memLp (hmem k) (hmap k) hp_meas (hp_nn k)
    have hmean_p := integral_id_mul_density_eq_zero (hX k) (hmean k) (hmap k) hp_meas (hp_nn k)
    have hibp := integral_deriv_mul_steinKernelOfDensity_mul_eq_of_ordConnected
      (hp_nn k) hp_int (hp_mass k) h_sq hconn hφ_diff hφ_B
    simp_rw [hφ_der, hmean_p, sub_zero] at hibp
    rw [hmap k, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hL_eq : (∫ x, ENNReal.toReal (ENNReal.ofReal (p k x)) • G₁ (x, s)) =
        ∫ x, φ x * x * p k x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [G₁, φ]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn k x)]; ring
    have hR_eq : (∫ x, ENNReal.toReal (ENNReal.ofReal (p k x)) • G₂ (x, s)) =
        ∫ x, deriv f ((b_kn * s + x) / b_n) * steinKernelOfDensity (p k) x * p k x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [G₂]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn k x)]; ring
    rw [hL_eq, hR_eq, ← hibp, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  have hdecomp (ω : Ω) : partialNormSum P X n ω = (b_kn * S_kn ω + X k ω) / b_n :=
    partialNormSum_eq_leaveOneOut P X hn hk (fun i _ ↦ hpos i) ω
  calc ∫ ω, X k ω * f (partialNormSum P X n ω) ∂P
      = ∫ ω, G₁ (X k ω, S_kn ω) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only [G₁]; rw [hdecomp ω]
    _ = ∫ q, G₁ q ∂((P.map (X k)).prod (P.map S_kn)) := by
        rw [← hprod_eq, integral_map ((hX k).prodMk hS_aem) hG₁_meas.aestronglyMeasurable]
    _ = ∫ s, (∫ x, G₁ (x, s) ∂(P.map (X k))) ∂(P.map S_kn) :=
        integral_prod_symm G₁ hG₁_int
    _ = ∫ s, (b_n⁻¹ * ∫ x, G₂ (x, s) ∂(P.map (X k))) ∂(P.map S_kn) := by
        refine integral_congr_ae (ae_of_all _ fun s ↦ hinner s)
    _ = b_n⁻¹ * ∫ s, (∫ x, G₂ (x, s) ∂(P.map (X k))) ∂(P.map S_kn) :=
        integral_const_mul _ _
    _ = b_n⁻¹ * ∫ q, G₂ q ∂((P.map (X k)).prod (P.map S_kn)) := by
        rw [integral_prod_symm G₂ hG₂_int]
    _ = b_n⁻¹ * ∫ ω, deriv f (partialNormSum P X n ω) *
          steinKernelOfDensity (p k) (X k ω) ∂P := by
        rw [← hprod_eq, integral_map ((hX k).prodMk hS_aem) hG₂_meas.aestronglyMeasurable]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only [G₂]; rw [hdecomp ω]

private lemma abs_integral_deriv_mul_sub_steinKernel_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {p : ℕ → ℝ → ℝ}
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P)
    (hmap : ∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    (hp_ac : ∀ i, InformationTheory.IsLocallyAC (p i))
    (hp_nn : ∀ i x, 0 ≤ p i x) (hp_mass : ∀ i, ∫ x, p i x = 1)
    (hJ_int : ∀ i, Integrable (fun x ↦ (deriv (p i) x) ^ 2 / p i x) volume)
    {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (hconn : Set.OrdConnected {x : ℝ | 0 < p k x})
    {h : ℝ → ℝ} (hcont : Continuous h) (hb : ∀ u, |h u| ≤ 1) :
    |∫ ω, deriv (ProbabilityTheory.normalSteinSol h) (partialNormSum P X n ω) *
        ((∫ ω', X k ω' ^ 2 ∂P) - steinKernelOfDensity (p k) (X k ω)) ∂P| ≤
      (2 * √(8 * Real.pi) / leaveOneOutStd P X n k) *
        √((Finset.range n).fold max 0 (fun i ↦ fisherInfoIndex (P.map (X i)))) *
        ∫ ω, |X k ω| ^ 2 * min (partialNormStd P X n) |X k ω| ∂P := by
  have hX : ∀ i, AEMeasurable (X i) P := fun i ↦ (hmem i).aestronglyMeasurable.aemeasurable
  let b_n : ℝ := partialNormStd P X n
  let b_kn : ℝ := leaveOneOutStd P X n k
  have hb_n_pos : 0 < b_n := partialNormStd_pos P X (by omega) (fun i _ ↦ hpos i)
  have hb_kn_pos : 0 < b_kn := leaveOneOutStd_pos P X hn hk (fun i _ ↦ hpos i)
  let f : ℝ → ℝ := ProbabilityTheory.normalSteinSol h
  obtain ⟨_, hf_c1, hf_bdd, hf'_bdd⟩ := normalSteinSol_properties hcont hb
  let S_kn : Ω → ℝ := leaveOneOutSum P X n k
  let W_kn : Ω → ℝ := leaveOneOutSteinWeight P X p n k
  let σ2 : ℝ := ∫ ω', X k ω' ^ 2 ∂P
  let D : Ω → ℝ := fun ω ↦ σ2 - steinKernelOfDensity (p k) (X k ω)
  have hp_meas := (hp_ac k).measurable
  have hp_int : Integrable (p k) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity (hmap k) hp_meas.aemeasurable
      (ae_of_all _ (hp_nn k))
  have hxp := integrable_id_mul_density_of_memLp (hmem k) (hmap k) hp_meas (hp_nn k)
  have hsk_meas := measurable_steinKernelOfDensity hp_meas hp_int hxp
  have hsk_int : Integrable (fun ω ↦ steinKernelOfDensity (p k) (X k ω)) P :=
    integrable_steinKernelOfDensity_comp (hmem k) (hmap k) (hp_ac k) (hp_nn k) (hp_mass k) hconn
  have hD_int : Integrable D P := (integrable_const σ2).sub hsk_int
  have hD_mean : ∫ ω, D ω ∂P = 0 := by
    rw [integral_sub (integrable_const σ2) hsk_int, integral_const, probReal_univ, one_smul,
      integral_steinKernelOfDensity_comp_eq (hmem k) (hmean k) (hmap k) (hp_ac k) (hp_nn k)
        (hp_mass k) hconn, sub_self]
  have hW_mem : MemLp W_kn 2 P :=
    memLp_leaveOneOutSteinWeight hX hmap hp_ac hp_nn hJ_int n k
  have hW_int : Integrable W_kn P := hW_mem.integrable one_le_two
  have hSW_aem : AEMeasurable (fun ω ↦ (S_kn ω, W_kn ω)) P :=
    (aemeasurable_leaveOneOutSum (fun i _ ↦ hX i) k).prodMk hW_mem.aestronglyMeasurable.aemeasurable
  have hind : IndepFun (X k) (fun ω ↦ (S_kn ω, W_kn ω)) P :=
    indepFun_X_prod_leaveOneOut hindep hX (fun i ↦ (hp_ac i).measurable) n k
  have hprod_eq : P.map (fun ω ↦ (X k ω, (S_kn ω, W_kn ω))) =
      (P.map (X k)).prod (P.map (fun ω ↦ (S_kn ω, W_kn ω))) :=
    hind.map_prod_eq_prod_map_map (hX k) hSW_aem
  have : IsProbabilityMeasure (P.map (X k)) :=
    (Measure.isProbabilityMeasure_map_iff (hX k)).mpr inferInstance
  have : IsProbabilityMeasure (P.map (fun ω ↦ (S_kn ω, W_kn ω))) :=
    (Measure.isProbabilityMeasure_map_iff hSW_aem).mpr inferInstance
  let d : ℝ → ℝ := fun x ↦ σ2 - steinKernelOfDensity (p k) x
  have hd_meas : Measurable d := measurable_const.sub hsk_meas
  have hd_map_int : Integrable d (P.map (X k)) :=
    (integrable_map_measure hd_meas.aestronglyMeasurable (hX k)).mpr hD_int
  let H₁ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ deriv f ((b_kn * q.2.1 + q.1) / b_n) * d q.1
  let H₂ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ f ((b_kn * q.2.1 + q.1) / b_n) * d q.1 * q.2.2
  have hH₁_meas : Measurable H₁ :=
    (((hf_c1.continuous_deriv le_rfl).comp
      (((continuous_const.mul (continuous_fst.comp continuous_snd)).add continuous_fst).div_const
        b_n)).measurable).mul (hd_meas.comp measurable_fst)
  have hH₁_int : Integrable H₁ ((P.map (X k)).prod (P.map (fun ω ↦ (S_kn ω, W_kn ω)))) := by
    have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ (4 * |d q.1|) * (1 : ℝ))
        ((P.map (X k)).prod (P.map (fun ω ↦ (S_kn ω, W_kn ω)))) :=
      (hd_map_int.abs.const_mul 4).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hH₁_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_one]
    exact mul_le_mul_of_nonneg_right (hf'_bdd _) (abs_nonneg _)
  have hW_map_int : Integrable (fun z : ℝ × ℝ ↦ z.2) (P.map (fun ω ↦ (S_kn ω, W_kn ω))) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable hSW_aem).mpr hW_int
  have hH₂_meas : Measurable H₂ :=
    ((hf_c1.continuous.measurable.comp
      (((continuous_const.mul (continuous_fst.comp continuous_snd)).add continuous_fst).div_const
        b_n).measurable).mul (hd_meas.comp measurable_fst)).mul
      (measurable_snd.comp measurable_snd)
  have hH₂_int : Integrable H₂ ((P.map (X k)).prod (P.map (fun ω ↦ (S_kn ω, W_kn ω)))) := by
    have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) ↦
        (√(2 * Real.pi) * |d q.1|) * |q.2.2|)
        ((P.map (X k)).prod (P.map (fun ω ↦ (S_kn ω, W_kn ω)))) :=
      (hd_map_int.abs.const_mul √(2 * Real.pi)).mul_prod hW_map_int.abs
    refine hdom.mono' hH₂_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _)) (abs_nonneg _)
  have hinner_sw (x : ℝ) : ∫ z : ℝ × ℝ, H₁ (x, z) ∂(P.map (fun ω ↦ (S_kn ω, W_kn ω))) =
      (b_n / b_kn) * ∫ z : ℝ × ℝ, H₂ (x, z) ∂(P.map (fun ω ↦ (S_kn ω, W_kn ω))) := by
    let ψ : ℝ → ℝ := fun s ↦ f ((b_kn * s + x) / b_n)
    have hψ_c1 : ContDiff ℝ 1 ψ :=
      hf_c1.comp (((contDiff_const.mul contDiff_id).add contDiff_const).div_const b_n)
    have hψ_der (s : ℝ) : deriv ψ s = (b_kn / b_n) * deriv f ((b_kn * s + x) / b_n) := by
      have hd := ((hf_c1.differentiable one_ne_zero ((b_kn * s + x) / b_n)).hasDerivAt.comp s
        ((((hasDerivAt_id s).const_mul b_kn).add_const x).div_const b_n)).deriv
      simpa [ψ, f, Function.comp_def, div_eq_inv_mul, mul_comm] using hd
    have hψ_A : ∃ A, ∀ s, |ψ s| ≤ A := ⟨√(2 * Real.pi), fun s ↦ hf_bdd _⟩
    have hψ_B : ∃ B, ∀ s, |deriv ψ s| ≤ B := ⟨(b_kn / b_n) * 4, fun s ↦ by
      rw [hψ_der s, abs_mul, abs_of_pos (div_pos hb_kn_pos hb_n_pos)]
      exact mul_le_mul_of_nonneg_left (hf'_bdd _) (div_pos hb_kn_pos hb_n_pos).le⟩
    have hstein := integral_deriv_leaveOneOutSum_eq hindep hX hpos hmap hp_ac hp_nn hp_mass
      hJ_int hn hk hψ_c1 hψ_A hψ_B
    have hmap_lhs_meas : Measurable (fun z : ℝ × ℝ ↦ H₁ (x, z)) :=
      ((hf_c1.continuous_deriv le_rfl).measurable.comp
        (((continuous_const.mul continuous_fst).add continuous_const).div_const b_n).measurable).mul
        (measurable_const (a := d x))
    have hmap_rhs_meas : Measurable (fun z : ℝ × ℝ ↦ H₂ (x, z)) :=
      ((hf_c1.continuous.measurable.comp
        (((continuous_const.mul continuous_fst).add continuous_const).div_const
          b_n).measurable).mul (measurable_const (a := d x))).mul measurable_snd
    rw [integral_map hSW_aem hmap_lhs_meas.aestronglyMeasurable,
      integral_map hSW_aem hmap_rhs_meas.aestronglyMeasurable]
    have h_eq_L : (∫ ω, H₁ (x, (S_kn ω, W_kn ω)) ∂P) =
        (b_n / b_kn) * d x * ∫ ω, deriv ψ (S_kn ω) ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [H₁]
      rw [hψ_der (S_kn ω)]
      field_simp [hb_n_pos.ne', hb_kn_pos.ne']
    have h_eq_R : (∫ ω, H₂ (x, (S_kn ω, W_kn ω)) ∂P) =
        d x * ∫ ω, ψ (S_kn ω) * W_kn ω ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [H₂, ψ]; ring
    rw [h_eq_L, h_eq_R, hstein]
    ring
  have hdecomp (ω : Ω) : partialNormSum P X n ω = (b_kn * S_kn ω + X k ω) / b_n :=
    partialNormSum_eq_leaveOneOut P X hn hk (fun i _ ↦ hpos i) ω
  have h_ibp_id : (∫ ω, deriv f (partialNormSum P X n ω) * D ω ∂P) =
      (b_n / b_kn) * ∫ ω, f ((b_kn * S_kn ω + X k ω) / b_n) * D ω * W_kn ω ∂P := by
    calc ∫ ω, deriv f (partialNormSum P X n ω) * D ω ∂P
        = ∫ ω, H₁ (X k ω, (S_kn ω, W_kn ω)) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only [H₁, D, d]; rw [hdecomp ω]
      _ = ∫ q, H₁ q ∂((P.map (X k)).prod (P.map (fun ω ↦ (S_kn ω, W_kn ω)))) := by
          rw [← hprod_eq, integral_map ((hX k).prodMk hSW_aem) hH₁_meas.aestronglyMeasurable]
      _ = ∫ x, (∫ z, H₁ (x, z) ∂(P.map (fun ω ↦ (S_kn ω, W_kn ω)))) ∂(P.map (X k)) :=
          integral_prod H₁ hH₁_int
      _ = ∫ x, ((b_n / b_kn) * ∫ z, H₂ (x, z) ∂(P.map (fun ω ↦ (S_kn ω, W_kn ω))))
            ∂(P.map (X k)) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ hinner_sw x)
      _ = (b_n / b_kn) * ∫ x, (∫ z, H₂ (x, z) ∂(P.map (fun ω ↦ (S_kn ω, W_kn ω))))
            ∂(P.map (X k)) := integral_const_mul _ _
      _ = (b_n / b_kn) * ∫ q, H₂ q ∂((P.map (X k)).prod (P.map (fun ω ↦ (S_kn ω, W_kn ω)))) := by
          rw [integral_prod H₂ hH₂_int]
      _ = (b_n / b_kn) * ∫ ω, f ((b_kn * S_kn ω + X k ω) / b_n) * D ω * W_kn ω ∂P := by
          rw [← hprod_eq, integral_map ((hX k).prodMk hSW_aem) hH₂_meas.aestronglyMeasurable]
  let Z : Ω → ℝ := fun ω ↦ f ((b_kn * S_kn ω) / b_n) * W_kn ω
  have hZ_meas : Measurable (fun z : ℝ × ℝ ↦ f ((b_kn * z.1) / b_n) * z.2) :=
    (hf_c1.continuous.measurable.comp
      ((continuous_const.mul continuous_fst).div_const b_n).measurable).mul measurable_snd
  have hZ_int : Integrable Z P := by
    refine (hW_int.abs.const_mul √(2 * Real.pi)).mono'
      (hZ_meas.comp_aemeasurable hSW_aem).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _)
  have hind_DZ : IndepFun D Z P :=
    hind.comp hd_meas hZ_meas
  have hDZ_int : Integrable (fun ω ↦ D ω * Z ω) P :=
    IndepFun.integrable_mul hind_DZ hD_int hZ_int
  have hDZ_zero : ∫ ω, f ((b_kn * S_kn ω) / b_n) * D ω * W_kn ω ∂P = 0 := by
    have hrew : (fun ω ↦ f ((b_kn * S_kn ω) / b_n) * D ω * W_kn ω) = fun ω ↦ D ω * Z ω := by
      ext ω; dsimp only [Z]; ring
    rw [hrew, IndepFun.integral_fun_mul_eq_mul_integral hind_DZ hD_int.aestronglyMeasurable
      hZ_int.aestronglyMeasurable, hD_mean, zero_mul]
  have hterm1_int : Integrable (fun ω ↦ f ((b_kn * S_kn ω + X k ω) / b_n) * D ω * W_kn ω) P :=
    (integrable_map_measure hH₂_meas.aestronglyMeasurable ((hX k).prodMk hSW_aem)).mp
      (hprod_eq.symm ▸ hH₂_int)
  have hterm2_int : Integrable (fun ω ↦ f ((b_kn * S_kn ω) / b_n) * D ω * W_kn ω) P := by
    simpa [Z, mul_assoc, mul_left_comm, mul_comm] using hDZ_int
  have h_sub_id : (∫ ω, deriv f (partialNormSum P X n ω) * D ω ∂P) =
      (b_n / b_kn) * ∫ ω, (f ((b_kn * S_kn ω + X k ω) / b_n) - f ((b_kn * S_kn ω) / b_n)) *
        D ω * W_kn ω ∂P := by
    rw [h_ibp_id]
    congr 1
    have h_eq : (fun ω ↦ (f ((b_kn * S_kn ω + X k ω) / b_n) - f ((b_kn * S_kn ω) / b_n)) *
          D ω * W_kn ω) =
        fun ω ↦ f ((b_kn * S_kn ω + X k ω) / b_n) * D ω * W_kn ω -
          f ((b_kn * S_kn ω) / b_n) * D ω * W_kn ω := by
      ext ω; ring
    rw [h_eq, integral_sub hterm1_int hterm2_int, hDZ_zero, sub_zero]
  let G_bound : Ω → ℝ := fun ω ↦
    ((√(8 * Real.pi) / b_n) * min b_n |X k ω| * (σ2 + steinKernelOfDensity (p k) (X k ω))) *
      |W_kn ω|
  have hG_meas : Measurable (fun x : ℝ ↦
      (√(8 * Real.pi) / b_n) * min b_n |x| * (σ2 + steinKernelOfDensity (p k) x)) :=
    (measurable_const.mul (continuous_const.min continuous_abs).measurable).mul
      (measurable_const.add hsk_meas)
  have hmin_int : Integrable (fun ω ↦ min b_n |X k ω|) P :=
    Integrable.of_bound
      ((continuous_const.min continuous_abs).aestronglyMeasurable.comp_aemeasurable (hX k)) b_n
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min hb_n_pos.le (abs_nonneg _))]
        exact min_le_left b_n |X k ω|)
  have hprod_sk : Integrable (fun ω ↦ min b_n |X k ω| * steinKernelOfDensity (p k) (X k ω)) P := by
    refine (hsk_int.const_mul b_n).mono'
      (((continuous_const.min continuous_abs).measurable.mul hsk_meas).comp_aemeasurable
        (hX k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hsk_nn := steinKernelOfDensity_nonneg_of_memLp (hmem k) (hmap k) (hp_ac k) (hp_nn k)
      (hp_mass k) (X k ω)
    rw [Real.norm_of_nonneg (mul_nonneg (le_min hb_n_pos.le (abs_nonneg _)) hsk_nn)]
    exact mul_le_mul_of_nonneg_right (min_le_left b_n |X k ω|) hsk_nn
  have hG1_L1 : Integrable (fun ω ↦
      (√(8 * Real.pi) / b_n) * min b_n |X k ω| * (σ2 + steinKernelOfDensity (p k) (X k ω))) P := by
    have h_eq : (fun ω ↦ (√(8 * Real.pi) / b_n) * min b_n |X k ω| *
          (σ2 + steinKernelOfDensity (p k) (X k ω))) =
        fun ω ↦ (√(8 * Real.pi) / b_n) *
          (σ2 * min b_n |X k ω| + min b_n |X k ω| * steinKernelOfDensity (p k) (X k ω)) := by
      ext ω; ring
    rw [h_eq]
    exact ((hmin_int.const_mul σ2).add hprod_sk).const_mul _
  have hind_GW : IndepFun
      (fun ω ↦ (√(8 * Real.pi) / b_n) * min b_n |X k ω| *
        (σ2 + steinKernelOfDensity (p k) (X k ω)))
      (fun ω ↦ |W_kn ω|) P :=
    hind.comp hG_meas (continuous_abs.measurable.comp measurable_snd)
  have hG_bound_int : Integrable G_bound P :=
    IndepFun.integrable_mul hind_GW hG1_L1 hW_int.abs
  have hpoint_abs (ω : Ω) :
      |(f ((b_kn * S_kn ω + X k ω) / b_n) - f ((b_kn * S_kn ω) / b_n)) * D ω * W_kn ω| ≤
        G_bound ω := by
    rw [abs_mul, abs_mul]
    have hinc := abs_normalSteinSol_shift_sub_le hcont hb hb_n_pos b_kn (S_kn ω) (X k ω)
    have hsk_nn := steinKernelOfDensity_nonneg_of_memLp (hmem k) (hmap k) (hp_ac k) (hp_nn k)
      (hp_mass k) (X k ω)
    have hD_abs : |D ω| ≤ σ2 + steinKernelOfDensity (p k) (X k ω) := by
      have hσ_nn : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
      linarith [abs_sub σ2 (steinKernelOfDensity (p k) (X k ω)), abs_of_nonneg hσ_nn,
        abs_of_nonneg hsk_nn]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hinc hD_abs (abs_nonneg _) (by positivity)) (abs_nonneg _)
  have habs_le : |∫ ω, deriv f (partialNormSum P X n ω) * D ω ∂P| ≤
      (b_n / b_kn) * ∫ ω, G_bound ω ∂P := by
    rw [h_sub_id, abs_mul, abs_of_pos (div_pos hb_n_pos hb_kn_pos)]
    have hdiff_int : Integrable (fun ω ↦
          (f ((b_kn * S_kn ω + X k ω) / b_n) - f ((b_kn * S_kn ω) / b_n)) * D ω * W_kn ω) P := by
      have h_eq : (fun ω ↦ (f ((b_kn * S_kn ω + X k ω) / b_n) - f ((b_kn * S_kn ω) / b_n)) *
            D ω * W_kn ω) =
          fun ω ↦ f ((b_kn * S_kn ω + X k ω) / b_n) * D ω * W_kn ω -
            f ((b_kn * S_kn ω) / b_n) * D ω * W_kn ω := by ext ω; ring
      rw [h_eq]; exact hterm1_int.sub hterm2_int
    exact mul_le_mul_of_nonneg_left
      ((abs_integral_le_integral_abs).trans
        (integral_mono hdiff_int.abs hG_bound_int hpoint_abs))
      (div_pos hb_n_pos hb_kn_pos).le
  have hG_factor : ∫ ω, G_bound ω ∂P =
      (√(8 * Real.pi) / b_n) *
        (σ2 * ∫ ω, min b_n |X k ω| ∂P +
          ∫ ω, min b_n |X k ω| * steinKernelOfDensity (p k) (X k ω) ∂P) *
        ∫ ω, |W_kn ω| ∂P := by
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind_GW hG1_L1.aestronglyMeasurable
      hW_int.abs.aestronglyMeasurable]
    congr 1
    have h_eq : (fun ω ↦ (√(8 * Real.pi) / b_n) * min b_n |X k ω| *
          (σ2 + steinKernelOfDensity (p k) (X k ω))) =
        fun ω ↦ (√(8 * Real.pi) / b_n) *
          (σ2 * min b_n |X k ω| + min b_n |X k ω| * steinKernelOfDensity (p k) (X k ω)) := by
      ext ω; ring
    rw [h_eq, integral_const_mul, integral_add (hmin_int.const_mul σ2) hprod_sk,
      integral_const_mul]
  have h1_est := integral_min_abs_mul_steinKernel_le (hmem k) (hmean k) (hmap k) (hp_ac k)
    (hp_nn k) (hp_mass k) hconn hb_n_pos.le
  have h2_est : σ2 * ∫ ω, min b_n |X k ω| ∂P ≤ ∫ ω, |X k ω| ^ 2 * min b_n |X k ω| ∂P := by
    rw [mul_comm]
    exact integral_min_abs_mul_integral_sq_le (hmem k) hb_n_pos.le
  set maxJ : ℝ := (Finset.range n).fold max 0 (fun i ↦ fisherInfoIndex (P.map (X i)))
  have hW_cs : ∫ ω, |W_kn ω| ∂P ≤ √maxJ := by
    have hsq_le : ∫ ω, W_kn ω ^ 2 ∂P ≤ maxJ :=
      integral_sq_leaveOneOutSteinWeight_le hindep hmem hmean hpos hmap hp_ac hp_nn hp_mass
        hJ_int hn hk
    exact (integral_abs_le_sqrt_integral_sq hW_mem).trans (Real.sqrt_le_sqrt hsq_le)
  have hmom_nn : 0 ≤ ∫ ω, |X k ω| ^ 2 * min b_n |X k ω| ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (le_min hb_n_pos.le (abs_nonneg _))
  calc |∫ ω, deriv f (partialNormSum P X n ω) * D ω ∂P|
      ≤ (b_n / b_kn) * ∫ ω, G_bound ω ∂P := habs_le
    _ = (b_n / b_kn) * ((√(8 * Real.pi) / b_n) *
          (σ2 * ∫ ω, min b_n |X k ω| ∂P +
            ∫ ω, min b_n |X k ω| * steinKernelOfDensity (p k) (X k ω) ∂P) *
          ∫ ω, |W_kn ω| ∂P) := by rw [hG_factor]
    _ ≤ (b_n / b_kn) * ((√(8 * Real.pi) / b_n) *
          (2 * ∫ ω, |X k ω| ^ 2 * min b_n |X k ω| ∂P) * √maxJ) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_pos hb_n_pos hb_kn_pos).le
        refine mul_le_mul ?_ hW_cs (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = (2 * √(8 * Real.pi) / b_kn) * √maxJ *
          ∫ ω, |X k ω| ^ 2 * min b_n |X k ω| ∂P := by
        field_simp [hb_n_pos.ne', hb_kn_pos.ne']

/-- **Step 1 of Theorem 1.1 (`arXiv:2511.02391`)**: quantitative total variation bound for the
normalized partial sum `partialNormSum P X n` when each density `p k` (`k < n`) is supported on an
order-connected interval of `ℝ`. -/
theorem totalVariationDist_partialNormSum_le_of_ordConnected {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {p : ℕ → ℝ → ℝ}
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P)
    (hmap : ∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    (hp_ac : ∀ i, InformationTheory.IsLocallyAC (p i))
    (hp_nn : ∀ i x, 0 ≤ p i x) (hp_mass : ∀ i, ∫ x, p i x = 1)
    (hJ_int : ∀ i, Integrable (fun x ↦ (deriv (p i) x) ^ 2 / p i x) volume)
    {n : ℕ} (hn : 2 ≤ n)
    (hconn : ∀ k < n, Set.OrdConnected {x : ℝ | 0 < p k x}) :
    let b : ℝ := partialNormStd P X n
    let maxJ : ℝ := (Finset.range n).fold max 0 (fun k ↦ fisherInfoIndex (P.map (X k)))
    let maxRatio : ℝ :=
      (Finset.range n).fold max 0 (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b ^ 2)
    totalVariationDist (P.map (partialNormSum P X n)) (gaussianReal 0 1) ≤
      √((8 * Real.pi * maxJ) / (1 - maxRatio)) *
        ((∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P) / b ^ 3) := by
  intro b maxJ maxRatio
  have hX : ∀ i, AEMeasurable (X i) P := fun i ↦ (hmem i).aestronglyMeasurable.aemeasurable
  have hb_pos : 0 < b := partialNormStd_pos P X (by omega) (fun i _ ↦ hpos i)
  have hS_aem : AEMeasurable (partialNormSum P X n) P :=
    aemeasurable_partialNormSum (fun i _ ↦ hX i)
  have : IsProbabilityMeasure (P.map (partialNormSum P X n)) :=
    (Measure.isProbabilityMeasure_map_iff hS_aem).mpr inferInstance
  have hmaxRatio_lt : maxRatio < 1 := by
    have hlt : ∀ k ∈ Finset.range n, (∫ ω, X k ω ^ 2 ∂P) / b ^ 2 < 1 := fun k hk ↦ by
      rw [div_lt_one (sq_pos_of_pos hb_pos)]
      have hdecomp := partialNormStd_sq_eq_leaveOneOutStd_sq_add P X (Finset.mem_range.mp hk)
      have hb_kn_pos := leaveOneOutStd_pos P X hn (Finset.mem_range.mp hk) (fun i _ ↦ hpos i)
      nlinarith [sq_pos_of_pos hb_kn_pos]
    have h_ind (S : Finset ℕ) (hS : ∀ k ∈ S, (∫ ω, X k ω ^ 2 ∂P) / b ^ 2 < 1) :
        S.fold max 0 (fun k ↦ (∫ ω, X k ω ^ 2 ∂P) / b ^ 2) < 1 := by
      induction S using Finset.induction with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        exact max_lt (hS a (Finset.mem_insert_self a s))
          (ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))
    exact h_ind (Finset.range n) hlt
  have hden_pos : 0 < 1 - maxRatio := sub_pos.mpr hmaxRatio_lt
  have hmaxJ_nn : 0 ≤ maxJ := by
    dsimp only [maxJ]
    induction Finset.range n using Finset.induction with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.fold_insert_idem]
      exact le_max_of_le_right ih
  have hrhs_nn : 0 ≤ √((8 * Real.pi * maxJ) / (1 - maxRatio)) *
      ((∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P) / b ^ 3) := by
    refine mul_nonneg (Real.sqrt_nonneg _) (div_nonneg ?_ (pow_nonneg hb_pos.le 3))
    exact Finset.sum_nonneg fun k _ ↦
      integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (le_min hb_pos.le (abs_nonneg _))
  refine totalVariationDist_le_of_forall_continuous hrhs_nn fun h hcont hb ↦ ?_
  let f : ℝ → ℝ := ProbabilityTheory.normalSteinSol h
  obtain ⟨hh_int, hf_c1, hf_bdd, hf'_bdd⟩ := normalSteinSol_properties hcont hb
  have hS_int_map : ∫ x, h x ∂(P.map (partialNormSum P X n)) =
      ∫ ω, h (partialNormSum P X n ω) ∂P :=
    integral_map hS_aem hcont.aestronglyMeasurable
  rw [hS_int_map]
  have hstein_pt (ω : Ω) : h (partialNormSum P X n ω) - ∫ z, h z ∂gaussianReal 0 1 =
      deriv f (partialNormSum P X n ω) -
        partialNormSum P X n ω * f (partialNormSum P X n ω) := by
    have hode :=
      ProbabilityTheory.normalSteinOp_normalSteinSol hcont hh_int (partialNormSum P X n ω)
    rw [ProbabilityTheory.normalSteinOp_apply] at hode
    exact hode.symm
  have hf'_int : Integrable (fun ω ↦ deriv f (partialNormSum P X n ω)) P :=
    Integrable.of_bound
      ((hf_c1.continuous_deriv le_rfl).aestronglyMeasurable.comp_aemeasurable hS_aem) 4
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hf'_bdd _)
  have hXk_f_int (k : ℕ) : Integrable (fun ω ↦ X k ω * f (partialNormSum P X n ω)) P := by
    have hXk1 : Integrable (fun ω ↦ |X k ω|) P := ((hmem k).integrable one_le_two).abs
    refine (hXk1.const_mul √(2 * Real.pi)).mono'
      (((hmem k).aestronglyMeasurable).mul
        (hf_c1.continuous.aestronglyMeasurable.comp_aemeasurable hS_aem))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |X k ω| * |f (partialNormSum P X n ω)| ≤ |X k ω| * √(2 * Real.pi) :=
          mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg _)
      _ = √(2 * Real.pi) * |X k ω| := mul_comm _ _
  have hSf_int : Integrable (fun ω ↦ partialNormSum P X n ω * f (partialNormSum P X n ω)) P := by
    have h_eq : (fun ω ↦ partialNormSum P X n ω * f (partialNormSum P X n ω)) =
        fun ω ↦ b⁻¹ * ∑ k ∈ Finset.range n, X k ω * f (partialNormSum P X n ω) := by
      ext ω
      dsimp only [b]
      rw [partialNormSum_eq, div_eq_inv_mul, mul_assoc, Finset.sum_mul]
    rw [h_eq]
    exact (integrable_finset_sum_step1 (Finset.range n) fun k _ ↦ hXk_f_int k).const_mul _
  have h_id1 : ∫ ω, h (partialNormSum P X n ω) ∂P - ∫ z, h z ∂gaussianReal 0 1 =
      (b ^ 2)⁻¹ * ∑ k ∈ Finset.range n,
        ∫ ω, deriv f (partialNormSum P X n ω) *
          ((∫ ω', X k ω' ^ 2 ∂P) - steinKernelOfDensity (p k) (X k ω)) ∂P := by
    have h_int_h : Integrable (fun ω ↦ h (partialNormSum P X n ω)) P :=
      Integrable.of_bound (hcont.aestronglyMeasurable.comp_aemeasurable hS_aem) 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hb _)
    have h_sub : ∫ ω, (h (partialNormSum P X n ω) - ∫ z, h z ∂gaussianReal 0 1) ∂P =
        ∫ ω, h (partialNormSum P X n ω) ∂P - ∫ z, h z ∂gaussianReal 0 1 := by
      rw [integral_sub h_int_h (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [← h_sub]
    simp_rw [hstein_pt]
    rw [integral_sub hf'_int hSf_int]
    have hSf_eq : ∫ ω, partialNormSum P X n ω * f (partialNormSum P X n ω) ∂P =
        (b ^ 2)⁻¹ * ∑ k ∈ Finset.range n,
          ∫ ω, deriv f (partialNormSum P X n ω) * steinKernelOfDensity (p k) (X k ω) ∂P := by
      have h_eq : (fun ω ↦ partialNormSum P X n ω * f (partialNormSum P X n ω)) =
          fun ω ↦ b⁻¹ * ∑ k ∈ Finset.range n, X k ω * f (partialNormSum P X n ω) := by
        ext ω
        dsimp only [b]
        rw [partialNormSum_eq, div_eq_inv_mul, mul_assoc, Finset.sum_mul]
      rw [h_eq, integral_const_mul,
        integral_finset_sum_step1 (Finset.range n) fun k _ ↦ hXk_f_int k]
      have h_term_sum : (∑ k ∈ Finset.range n,
            ∫ ω, X k ω * f (partialNormSum P X n ω) ∂P) =
          ∑ k ∈ Finset.range n, b⁻¹ *
            ∫ ω, deriv f (partialNormSum P X n ω) * steinKernelOfDensity (p k) (X k ω) ∂P := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact integral_X_mul_normalSteinSol_eq hindep hmem hmean hpos hmap hp_ac hp_nn hp_mass hn
          (Finset.mem_range.mp hk) (hconn k (Finset.mem_range.mp hk)) hcont hb
      rw [h_term_sum, ← Finset.mul_sum, ← mul_assoc, ← sq, inv_pow]
    have hf'_eq : ∫ ω, deriv f (partialNormSum P X n ω) ∂P =
        (b ^ 2)⁻¹ * ∑ k ∈ Finset.range n,
          ∫ ω, deriv f (partialNormSum P X n ω) * (∫ ω', X k ω' ^ 2 ∂P) ∂P := by
      have hsum_σ2 : ∑ k ∈ Finset.range n, ∫ ω', X k ω' ^ 2 ∂P = b ^ 2 :=
        (partialNormStd_sq P X n).symm
      have h_rhs : (∑ k ∈ Finset.range n,
            ∫ ω, deriv f (partialNormSum P X n ω) * (∫ ω', X k ω' ^ 2 ∂P) ∂P) =
          (∑ k ∈ Finset.range n, ∫ ω', X k ω' ^ 2 ∂P) *
            ∫ ω, deriv f (partialNormSum P X n ω) ∂P := by
        simp_rw [integral_mul_const]
        rw [← Finset.mul_sum, mul_comm]
      rw [h_rhs, hsum_σ2, inv_mul_cancel_left₀ (pow_ne_zero 2 hb_pos.ne')]
    rw [hf'_eq, hSf_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsk_int := integrable_steinKernelOfDensity_comp (hmem k) (hmap k) (hp_ac k) (hp_nn k)
      (hp_mass k) (hconn k (Finset.mem_range.mp hk))
    have hsk_nn (ω : Ω) : 0 ≤ steinKernelOfDensity (p k) (X k ω) :=
      steinKernelOfDensity_nonneg_of_memLp (hmem k) (hmap k) (hp_ac k) (hp_nn k)
        (hp_mass k) (X k ω)
    have hint_prod : Integrable (fun ω ↦ deriv f (partialNormSum P X n ω) *
          steinKernelOfDensity (p k) (X k ω)) P := by
      refine (hsk_int.const_mul 4).mono'
        (((hf_c1.continuous_deriv le_rfl).aestronglyMeasurable.comp_aemeasurable hS_aem).mul
          hsk_int.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsk_nn ω)]
      exact mul_le_mul_of_nonneg_right (hf'_bdd _) (hsk_nn ω)
    rw [← integral_sub (hf'_int.mul_const _) hint_prod]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  rw [h_id1, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hb_pos))]
  have hsum_le : |∑ k ∈ Finset.range n,
        ∫ ω, deriv f (partialNormSum P X n ω) *
          ((∫ ω', X k ω' ^ 2 ∂P) - steinKernelOfDensity (p k) (X k ω)) ∂P| ≤
      ∑ k ∈ Finset.range n,
        (2 * √(8 * Real.pi) / leaveOneOutStd P X n k) * √maxJ *
          ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk ↦
        abs_integral_deriv_mul_sub_steinKernel_le hindep hmem hmean hpos hmap hp_ac hp_nn hp_mass
          hJ_int hn (Finset.mem_range.mp hk) (hconn k (Finset.mem_range.mp hk)) hcont hb)
  have hratio_le (k : ℕ) (hk : k ∈ Finset.range n) :
      (leaveOneOutStd P X n k)⁻¹ ≤ (b * √(1 - maxRatio))⁻¹ := by
    have hb_kn_pos := leaveOneOutStd_pos P X hn (Finset.mem_range.mp hk) (fun i _ ↦ hpos i)
    rw [inv_le_inv₀ hb_kn_pos (mul_pos hb_pos (Real.sqrt_pos.mpr hden_pos))]
    have hle_max : (∫ ω, X k ω ^ 2 ∂P) / b ^ 2 ≤ maxRatio :=
      (Finset.le_fold_max (b := 0) (f := fun i ↦ (∫ ω, X i ω ^ 2 ∂P) / b ^ 2)
        (s := Finset.range n) (c := (∫ ω, X k ω ^ 2 ∂P) / b ^ 2)).mpr
        (Or.inr ⟨k, hk, le_rfl⟩)
    have hsq1 : (b * √(1 - maxRatio)) ^ 2 = b ^ 2 * (1 - maxRatio) := by
      rw [mul_pow, Real.sq_sqrt hden_pos.le]
    have hsq2 : leaveOneOutStd P X n k ^ 2 = b ^ 2 * (1 - (∫ ω, X k ω ^ 2 ∂P) / b ^ 2) := by
      have hdecomp := partialNormStd_sq_eq_leaveOneOutStd_sq_add P X (Finset.mem_range.mp hk)
      have hsub : leaveOneOutStd P X n k ^ 2 = b ^ 2 - ∫ ω, X k ω ^ 2 ∂P := by
        dsimp only [b]; linarith
      rw [hsub]
      field_simp [hb_pos.ne']
    have hsq_le : (b * √(1 - maxRatio)) ^ 2 ≤ leaveOneOutStd P X n k ^ 2 := by
      rw [hsq1, hsq2]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hle_max 1) (sq_nonneg b)
    exact nonneg_le_nonneg_of_sq_le_sq hb_kn_pos.le (by simpa [sq] using hsq_le)
  calc (b ^ 2)⁻¹ * |∑ k ∈ Finset.range n,
          ∫ ω, deriv f (partialNormSum P X n ω) *
            ((∫ ω', X k ω' ^ 2 ∂P) - steinKernelOfDensity (p k) (X k ω)) ∂P|
      ≤ (b ^ 2)⁻¹ * ∑ k ∈ Finset.range n,
          (2 * √(8 * Real.pi) / leaveOneOutStd P X n k) * √maxJ *
            ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (sq_nonneg b))
    _ ≤ (b ^ 2)⁻¹ * ∑ k ∈ Finset.range n,
          (2 * √(8 * Real.pi) / (b * √(1 - maxRatio))) * √maxJ *
            ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
          (inv_nonneg.mpr (sq_nonneg b))
        have hmom_nn : 0 ≤ ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P :=
          integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (le_min hb_pos.le (abs_nonneg _))
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hratio_le k hk) (by positivity))
            (Real.sqrt_nonneg _)) hmom_nn
    _ = 2 * (√((8 * Real.pi * maxJ) / (1 - maxRatio)) *
          ((∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ 2 * min b |X k ω| ∂P) / b ^ 3)) := by
        have hsq_rhs : √(8 * Real.pi * maxJ) = √(8 * Real.pi) * √maxJ :=
          Real.sqrt_mul (by positivity) maxJ
        rw [← Finset.mul_sum, Real.sqrt_div (by positivity), hsq_rhs]
        field_simp [hb_pos.ne', (Real.sqrt_pos.mpr hden_pos).ne']

end StepOneHelpers

end Papers.arxiv_2511_02391
