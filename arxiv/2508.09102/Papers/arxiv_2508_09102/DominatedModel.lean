module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García Meixide, "Covariance as a
   commutator", arXiv:2508.09102, https://arxiv.org/abs/2508.09102. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09102.PathwiseEIC

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated Bounded-Likelihood Statistical Model and Tangent Space

This module defines the dominated bounded-likelihood statistical model `dominatedBoundedModel P`
used to extend the pathwise-derivative calculus from bounded measurable observables on
`probMeasureModel 𝒳` to general $L^2(P)$ and $L^4(P)$ random variables:

- `dominatedBoundedModel P :=`
  `{Q | IsProbabilityMeasure Q ∧ Q ≪ P ∧ ∀ᵐ x ∂P, (Q.rnDeriv P x).toReal ≤ 4}`
  (bounded likelihood ratio $\le 4$).
- Maximal tangent space `semiparametricTangentSpace_dominatedBoundedModel` showing that
  `semiparametricTangentSpace (dominatedBoundedModel P) P = zeroMeanL2 P` via bounded rational
  tilting paths.

See `Papers/arxiv_2508_09102/DominatedEIC.lean` for the $L^2(P)$ and $L^4(P)$ EIC calculus on
this model.

## Main declarations

- `Papers.arxiv_2508_09102.dominatedBoundedModel`, `self_mem_dominatedBoundedModel`
- `Papers.arxiv_2508_09102.tangentSet_dominatedBoundedModel`
- `Papers.arxiv_2508_09102.semiparametricTangentSpace_dominatedBoundedModel`

## Source correspondence

Source: `arxiv.tex` (`arXiv:2508.09102`).

- Section 2 dominated model and tangent space (`L81–L86`): `dominatedBoundedModel`,
  `tangentSet_dominatedBoundedModel`, `semiparametricTangentSpace_dominatedBoundedModel`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2508_09102

section DominatedBoundedModel

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The dominated bounded-likelihood statistical model around $P$: all probability measures $Q$
absolutely continuous with respect to $P$ whose Radon–Nikodym derivative satisfies
$\frac{\mathrm{d}Q}{\mathrm{d}P} \le 4$ almost everywhere with respect to $P$. -/
@[expose] noncomputable def dominatedBoundedModel (P : Measure 𝒳) : Set (Measure 𝒳) :=
  {Q : Measure 𝒳 | IsProbabilityMeasure Q ∧ Q ≪ P ∧ ∀ᵐ x ∂P, (Q.rnDeriv P x).toReal ≤ 4}

/-- Definitional unfolding of `dominatedBoundedModel`. -/
lemma dominatedBoundedModel_def (P : Measure 𝒳) :
    dominatedBoundedModel P =
      {Q : Measure 𝒳 | IsProbabilityMeasure Q ∧ Q ≪ P ∧ ∀ᵐ x ∂P, (Q.rnDeriv P x).toReal ≤ 4} :=
  rfl

/-- Membership characterization for `dominatedBoundedModel`. -/
@[simp]
theorem mem_dominatedBoundedModel_iff {P Q : Measure 𝒳} :
    Q ∈ dominatedBoundedModel P ↔
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ ∀ᵐ x ∂P, (Q.rnDeriv P x).toReal ≤ 4 :=
  Iff.rfl

/-- The reference probability measure $P$ belongs to `dominatedBoundedModel P`. -/
theorem self_mem_dominatedBoundedModel (P : Measure 𝒳) [IsProbabilityMeasure P] :
    P ∈ dominatedBoundedModel P := by
  refine ⟨inferInstance, Measure.AbsolutelyContinuous.rfl, ?_⟩
  filter_upwards [Measure.rnDeriv_self P] with x hx
  rw [hx, ENNReal.toReal_one]
  norm_num

private noncomputable def tiltFnDom (u : ℝ) : ℝ :=
  1 + u / (1 + u ^ 2)

private lemma tiltFnDom_zero : tiltFnDom 0 = 1 := by
  simp [tiltFnDom]

private lemma continuous_tiltFnDom : Continuous tiltFnDom := by
  change Continuous fun u : ℝ ↦ 1 + u / (1 + u ^ 2)
  fun_prop (disch := intro u; positivity)

private lemma tiltFnDom_bounds (u : ℝ) : 1 / 2 ≤ tiltFnDom u ∧ tiltFnDom u ≤ 3 / 2 := by
  rw [tiltFnDom]
  constructor
  · rw [← sub_nonneg]
    have h_eq : 1 + u / (1 + u ^ 2) - 1 / 2 = (1 + u) ^ 2 / (2 * (1 + u ^ 2)) := by
      field_simp; ring
    rw [h_eq]
    positivity
  · rw [← sub_nonneg]
    have h_eq : 3 / 2 - (1 + u / (1 + u ^ 2)) = (1 - u) ^ 2 / (2 * (1 + u ^ 2)) := by
      field_simp; ring
    rw [h_eq]
    positivity

private lemma abs_tiltFnDom_sub_one_sub_le (u : ℝ) : |tiltFnDom u - 1 - u| ≤ u ^ 2 := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  have h_eq : tiltFnDom u - 1 - u = -(u ^ 2 * u) / (1 + u ^ 2) := by
    rw [tiltFnDom]; field_simp; ring
  rw [h_eq, abs_div, abs_neg, abs_mul, abs_sq, abs_of_pos hden, div_le_iff₀ hden]
  have hu_le : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (1 - |u|), sq_abs u]
  nlinarith [sq_nonneg u]

private lemma sqrt_tiltFnDom_sub_one_eq (u : ℝ) :
    √(tiltFnDom u) - 1 = u / ((1 + u ^ 2) * (√(tiltFnDom u) + 1)) := by
  have hpos : 0 ≤ tiltFnDom u := by linarith [(tiltFnDom_bounds u).1]
  have hden1 : 0 < 1 + u ^ 2 := by positivity
  have hden2 : 0 < √(tiltFnDom u) + 1 := by positivity
  have hprod : (√(tiltFnDom u) - 1) * (√(tiltFnDom u) + 1) = u / (1 + u ^ 2) := by
    calc (√(tiltFnDom u) - 1) * (√(tiltFnDom u) + 1)
        = √(tiltFnDom u) ^ 2 - 1 := by ring
      _ = tiltFnDom u - 1 := by rw [Real.sq_sqrt hpos]
      _ = u / (1 + u ^ 2) := by rw [tiltFnDom]; ring
  rw [eq_div_iff (mul_pos hden1 hden2).ne']
  calc (√(tiltFnDom u) - 1) * ((1 + u ^ 2) * (√(tiltFnDom u) + 1))
      = (1 + u ^ 2) * ((√(tiltFnDom u) - 1) * (√(tiltFnDom u) + 1)) := by ring
    _ = (1 + u ^ 2) * (u / (1 + u ^ 2)) := by rw [hprod]
    _ = u := by field_simp

private lemma abs_sqrt_tiltFnDom_sub_one_le (u : ℝ) : |√(tiltFnDom u) - 1| ≤ |u| := by
  rw [sqrt_tiltFnDom_sub_one_eq, abs_div]
  have hden : 1 ≤ (1 + u ^ 2) * (√(tiltFnDom u) + 1) := by
    have h1 : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    have h2 : 1 ≤ √(tiltFnDom u) + 1 := by linarith [Real.sqrt_nonneg (tiltFnDom u)]
    nlinarith
  have hden_pos : 0 < (1 + u ^ 2) * (√(tiltFnDom u) + 1) := by linarith
  rw [abs_of_pos hden_pos]
  exact div_le_self (abs_nonneg u) hden

private lemma normConstDom_bounds {P : Measure 𝒳} [IsProbabilityMeasure P] (g : Lp ℝ 2 P)
    (t : ℝ) :
    let ψ : 𝒳 → ℝ := fun x ↦ tiltFnDom (t * g x)
    Integrable ψ P ∧ 1 / 2 ≤ ∫ x, ψ x ∂P ∧ ∫ x, ψ x ∂P ≤ 3 / 2 := by
  intro ψ
  have hg_meas : Measurable (g : 𝒳 → ℝ) := g.1.measurable
  have hψ_meas : Measurable ψ :=
    continuous_tiltFnDom.measurable.comp (measurable_const.mul hg_meas)
  have hψ_int : Integrable ψ P :=
    (integrable_const (3 / 2 : ℝ)).mono' hψ_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        obtain ⟨hl, hu⟩ := tiltFnDom_bounds (t * g x)
        rw [Real.norm_of_nonneg (by linarith)]
        exact hu)
  refine ⟨hψ_int, ?_, ?_⟩
  · calc (1 / 2 : ℝ) = ∫ _ : 𝒳, (1 / 2 : ℝ) ∂P := by simp [probReal_univ]
      _ ≤ ∫ x, ψ x ∂P :=
          integral_mono (integrable_const _) hψ_int fun x ↦ (tiltFnDom_bounds _).1
  · calc ∫ x, ψ x ∂P ≤ ∫ _ : 𝒳, (3 / 2 : ℝ) ∂P :=
          integral_mono hψ_int (integrable_const _) fun x ↦ (tiltFnDom_bounds _).2
      _ = 3 / 2 := by simp [probReal_univ]

private lemma normConstDom_sub_one_le {P : Measure 𝒳} [IsProbabilityMeasure P] {g : Lp ℝ 2 P}
    (hg0 : ∫ x, g x ∂P = 0) (t : ℝ) :
    |(∫ x, tiltFnDom (t * g x) ∂P) - 1| ≤ t ^ 2 * ∫ x, g x ^ 2 ∂P := by
  let ψ : 𝒳 → ℝ := fun x ↦ tiltFnDom (t * g x)
  have hψ_int : Integrable ψ P := (normConstDom_bounds g t).1
  have hg_int : Integrable g P := (Lp.memLp g).integrable one_le_two
  have hg2_int : Integrable (fun x ↦ g x ^ 2) P := (Lp.memLp g).integrable_sq
  have h_eq : (∫ x, ψ x ∂P) - 1 = ∫ x, (ψ x - 1 - t * g x) ∂P := by
    have h1 : Integrable (fun _ : 𝒳 ↦ (1 : ℝ)) P := integrable_const 1
    have hψ1 : Integrable (fun x ↦ ψ x - 1) P := hψ_int.sub h1
    have htg : Integrable (fun x ↦ t * g x) P := hg_int.const_mul t
    rw [integral_sub hψ1 htg, integral_sub hψ_int h1, integral_const_mul, hg0, mul_zero, sub_zero]
    simp [probReal_univ]
  rw [h_eq, ← Real.norm_eq_abs]
  calc ‖∫ x, (ψ x - 1 - t * g x) ∂P‖
      ≤ ∫ x, ‖ψ x - 1 - t * g x‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ x, t ^ 2 * g x ^ 2 ∂P := by
        refine integral_mono ((hψ_int.sub (integrable_const 1)).sub (hg_int.const_mul t)).norm
          (hg2_int.const_mul (t ^ 2)) fun x ↦ ?_
        rw [Real.norm_eq_abs]
        calc |ψ x - 1 - t * g x| ≤ (t * g x) ^ 2 := abs_tiltFnDom_sub_one_sub_le (t * g x)
          _ = t ^ 2 * g x ^ 2 := by ring
    _ = t ^ 2 * ∫ x, g x ^ 2 ∂P := integral_const_mul _ _

private lemma sqrt_inv_normConstDom_sub_one_le {c K t : ℝ} (hc_pos : 1 / 2 ≤ c)
    (hc_sub : |c - 1| ≤ t ^ 2 * K) :
    |√(c⁻¹) - 1| ≤ 2 * t ^ 2 * K := by
  have hden_pos : 1 / 2 ≤ c * (√(c⁻¹) + 1) := by nlinarith [Real.sqrt_nonneg (c⁻¹)]
  have h_id : (√(c⁻¹) - 1) * (c * (√(c⁻¹) + 1)) = 1 - c := by
    have hinv_nonneg : 0 ≤ c⁻¹ := by positivity
    have hc_ne : c ≠ 0 := by linarith
    calc (√(c⁻¹) - 1) * (c * (√(c⁻¹) + 1))
        = c * (√(c⁻¹) ^ 2 - 1) := by ring
      _ = c * (c⁻¹ - 1) := by rw [Real.sq_sqrt hinv_nonneg]
      _ = 1 - c := by field_simp
  have habs := congrArg abs h_id
  have hden0 : 0 < c * (√(c⁻¹) + 1) := by linarith
  rw [abs_mul, abs_of_pos hden0, abs_sub_comm 1 c] at habs
  nlinarith [abs_nonneg (√(c⁻¹) - 1)]

private lemma tendsto_tiltFnDom_diff_quot (y : ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (√(tiltFnDom (t * y)) - 1 - (t / 2) * y)) (𝓝[≠] 0) (𝓝 0) := by
  have hlim_t : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim_u : Tendsto (fun t : ℝ ↦ t * y) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using hlim_t.mul_const y
  have hlim_sqrt : Tendsto (fun t : ℝ ↦ √(tiltFnDom (t * y))) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ tiltFnDom (t * y)) (𝓝[≠] 0) (𝓝 1) := by
      simpa only [Function.comp_def, tiltFnDom_zero] using
        (continuous_tiltFnDom.tendsto 0).comp hlim_u
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
  have hlim_den :
      Tendsto (fun t : ℝ ↦ (1 + (t * y) ^ 2) * (√(tiltFnDom (t * y)) + 1)) (𝓝[≠] 0) (𝓝 2) := by
    have hd1 : Tendsto (fun t : ℝ ↦ 1 + (t * y) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlim_u.pow 2)
    have hd2 : Tendsto (fun t : ℝ ↦ √(tiltFnDom (t * y)) + 1) (𝓝[≠] 0) (𝓝 2) := by
      simpa only [one_add_one_eq_two] using hlim_sqrt.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [one_mul] using hd1.mul hd2
  have hlim_alt : Tendsto
      (fun t : ℝ ↦ y / ((1 + (t * y) ^ 2) * (√(tiltFnDom (t * y)) + 1)) - (1 / 2) * y)
      (𝓝[≠] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ y / ((1 + (t * y) ^ 2) * (√(tiltFnDom (t * y)) + 1)))
        (𝓝[≠] 0) (𝓝 (y / 2)) :=
      (tendsto_const_nhds (x := y)).div hlim_den two_ne_zero
    have htarget : y / 2 - (1 / 2) * y = 0 := by ring
    simpa only [htarget] using hdiv.sub (tendsto_const_nhds (x := (1 / 2) * y))
  refine hlim_alt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht_ne
  have ht0 : t ≠ 0 := ht_ne
  rw [sqrt_tiltFnDom_sub_one_eq (t * y)]
  field_simp [ht0]

/-- The bounded-likelihood dominated model `dominatedBoundedModel P` realizes every zero-mean
score $g \in L^2_0(P)$ via bounded rational tilting paths with density $\le 3 \le 4$. -/
theorem tangentSet_dominatedBoundedModel (P : Measure 𝒳) [IsProbabilityMeasure P] :
    tangentSet (dominatedBoundedModel P) P = (zeroMeanL2 P : Set (Lp ℝ 2 P)) := by
  refine Set.Subset.antisymm (tangentSet_subset_zeroMeanL2 (dominatedBoundedModel P) P) ?_
  intro g hg
  have hg0 : ∫ x, g x ∂P = 0 := mem_zeroMeanL2_iff.mp hg
  have hg_meas : Measurable (g : 𝒳 → ℝ) := g.1.measurable
  have hg2_int : Integrable (fun x ↦ g x ^ 2) P := (Lp.memLp g).integrable_sq
  let ψ : ℝ → 𝒳 → ℝ := fun t x ↦ tiltFnDom (t * g x)
  have hψ_meas : ∀ t : ℝ, Measurable (ψ t) := fun t ↦
    continuous_tiltFnDom.measurable.comp (measurable_const.mul hg_meas)
  let c : ℝ → ℝ := fun t ↦ ∫ x, ψ t x ∂P
  have hc0 : c 0 = 1 := by simp [c, ψ, tiltFnDom_zero, probReal_univ]
  have hc_bounds : ∀ t : ℝ, 1 / 2 ≤ c t ∧ c t ≤ 3 / 2 := fun t ↦
    ⟨(normConstDom_bounds g t).2.1, (normConstDom_bounds g t).2.2⟩
  let ρ : ℝ → 𝒳 → ℝ := fun t x ↦ (c t)⁻¹ * ψ t x
  let P_path : ℝ → Measure 𝒳 := fun t ↦ P.withDensity fun x ↦ ENNReal.ofReal (ρ t x)
  have hρ_nonneg : ∀ t x, 0 ≤ ρ t x := fun t x ↦
    mul_nonneg (inv_nonneg.mpr (by linarith [(hc_bounds t).1]))
      (by linarith [(tiltFnDom_bounds (t * g x)).1])
  have hρ_le : ∀ t x, ρ t x ≤ 4 := fun t x ↦ by
    have hc_inv : (c t)⁻¹ ≤ 2 := by
      have hc1 : 1 / 2 ≤ c t := (hc_bounds t).1
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    have hψ_le : ψ t x ≤ 3 / 2 := (tiltFnDom_bounds (t * g x)).2
    have hψ_nonneg : 0 ≤ ψ t x := by linarith [(tiltFnDom_bounds (t * g x)).1]
    calc ρ t x = (c t)⁻¹ * ψ t x := rfl
      _ ≤ 2 * (3 / 2) := mul_le_mul hc_inv hψ_le hψ_nonneg (by positivity)
      _ ≤ 4 := by norm_num
  have hρ_meas : ∀ t, Measurable (ρ t) := fun t ↦ measurable_const.mul (hψ_meas t)
  have hpath_prob : ∀ t : ℝ, IsProbabilityMeasure (P_path t) := fun t ↦ by
    refine ⟨?_⟩
    have hc_ne : c t ≠ 0 := by linarith [(hc_bounds t).1]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((normConstDom_bounds g t).1.const_mul (c t)⁻¹)
        (ae_of_all _ (hρ_nonneg t)),
      integral_const_mul, inv_mul_cancel₀ hc_ne, ENNReal.ofReal_one]
  have hpath_mem : ∀ t : ℝ, P_path t ∈ dominatedBoundedModel P := fun t ↦ by
    refine ⟨hpath_prob t, withDensity_absolutelyContinuous _ _, ?_⟩
    filter_upwards [Measure.rnDeriv_withDensity P (hρ_meas t).ennreal_ofReal] with x hx
    rw [hx, ENNReal.toReal_ofReal (hρ_nonneg t x)]
    exact hρ_le t x
  have hpath0 : P_path 0 = P := by
    have h1 : (fun x ↦ ENNReal.ofReal (ρ 0 x)) = 1 := by
      ext x; simp [ρ, hc0, ψ, tiltFnDom_zero]
    dsimp only [P_path]; rw [h1, withDensity_one]
  refine ⟨P_path, Eventually.of_forall hpath_mem, hpath0, Eventually.of_forall hpath_prob, ?_⟩
  let Φ : ℝ → 𝒳 → ℝ := fun t x ↦ t⁻¹ * (√(ρ t x) - 1 - (t / 2) * g x)
  have h_rem_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g = ∫ x, Φ t x ^ 2 ∂P := by
    filter_upwards [self_mem_nhdsWithin] with t _
    have : IsProbabilityMeasure (P_path t) := hpath_prob t
    rw [dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
      (withDensity_absolutelyContinuous _ _) t g, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_self P,
      Measure.rnDeriv_withDensity P (hρ_meas t).ennreal_ofReal] with x hxP hxQ
    change P.rnDeriv P x = 1 at hxP
    rw [hxP, hxQ, ENNReal.toReal_one, Real.sqrt_one, mul_one,
      ENNReal.toReal_ofReal (hρ_nonneg t x)]
    dsimp [Φ]; ring
  refine (tendsto_congr' h_rem_eq).mpr ?_
  let K : ℝ := ∫ y, g y ^ 2 ∂P
  have h_a_bound : ∀ t : ℝ, |√((c t)⁻¹) - 1| ≤ 2 * t ^ 2 * K := fun t ↦
    sqrt_inv_normConstDom_sub_one_le (hc_bounds t).1 (normConstDom_sub_one_le hg0 t)
  have hlim_a : Tendsto (fun t : ℝ ↦ t⁻¹ * (√((c t)⁻¹) - 1)) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * |t| * K) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht_ne
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      have h1 := mul_le_mul_of_nonneg_left (h_a_bound t) (inv_nonneg.mpr (abs_nonneg t))
      have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
      have h2 : |t|⁻¹ * (2 * t ^ 2 * K) = 2 * |t| * K := by rw [← sq_abs t]; field_simp [ht_abs]
      linarith
    · have h_abs : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa only [mul_zero, zero_mul] using (h_abs.const_mul 2).mul_const K
  let bound : 𝒳 → ℝ := fun x ↦ 32 * K ^ 2 + (9 / 2) * g x ^ 2
  have hbound_int : Integrable bound P :=
    (integrable_const (32 * K ^ 2)).add (hg2_int.const_mul (9 / 2))
  have hF_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (fun x ↦ Φ t x ^ 2) P :=
    Eventually.of_forall fun t ↦
      ((measurable_const.mul (((Real.continuous_sqrt.measurable.comp (hρ_meas t)).sub
        measurable_const).sub (measurable_const.mul hg_meas))).pow_const 2).aestronglyMeasurable
  have h_dom : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂P, ‖Φ t x ^ 2‖ ≤ bound x := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with t ht_ball ht_ne
    have ht_le1 : |t| ≤ 1 := by
      have hd : dist t 0 < 1 := Metric.mem_ball.mp ht_ball
      rw [Real.dist_eq, sub_zero] at hd; exact hd.le
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hinv_pos : 0 ≤ (c t)⁻¹ := inv_nonneg.mpr (by linarith [(hc_bounds t).1])
    set p₁ := t⁻¹ * (√((c t)⁻¹) - 1) * √(ψ t x)
    set p₂ := t⁻¹ * (√(ψ t x) - 1 - (t / 2) * g x)
    have hΦ_split : Φ t x = p₁ + p₂ := by dsimp [Φ, p₁, p₂]; rw [Real.sqrt_mul hinv_pos]; ring
    have hψ_le2 : √(ψ t x) ≤ 2 := by
      calc √(ψ t x) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith [(tiltFnDom_bounds (t * g x)).2])
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hp₁_abs : |p₁| ≤ 4 * K := by
      have hK_nonneg : 0 ≤ K := integral_nonneg fun _ ↦ sq_nonneg _
      have ha_t : |t⁻¹ * (√((c t)⁻¹) - 1)| ≤ 2 * K := by
        rw [abs_mul, abs_inv]
        have h1 := mul_le_mul_of_nonneg_left (h_a_bound t) (inv_nonneg.mpr (abs_nonneg t))
        have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
        have h2 : |t|⁻¹ * (2 * t ^ 2 * K) = 2 * |t| * K := by rw [← sq_abs t]; field_simp [ht_abs]
        nlinarith
      rw [show p₁ = (t⁻¹ * (√((c t)⁻¹) - 1)) * √(ψ t x) from rfl, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [abs_nonneg (t⁻¹ * (√((c t)⁻¹) - 1))]
    have hp₂_abs : |p₂| ≤ (3 / 2) * |g x| := by
      have ht0 : t ≠ 0 := ht_ne
      have hsub : p₂ = t⁻¹ * (√(ψ t x) - 1) - (1 / 2) * g x := by dsimp [p₂]; field_simp [ht0]
      rw [hsub]
      have hterm1 : |t⁻¹ * (√(ψ t x) - 1)| ≤ |g x| := by
        rw [abs_mul, abs_inv]
        have hle := mul_le_mul_of_nonneg_left
          (abs_sqrt_tiltFnDom_sub_one_le (t * g x)) (inv_nonneg.mpr (abs_nonneg t))
        rwa [abs_mul, inv_mul_cancel_left₀ (abs_ne_zero.mpr ht0)] at hle
      have htri := abs_sub (t⁻¹ * (√(ψ t x) - 1)) ((1 / 2) * g x)
      have hhalf : |(1 / 2 : ℝ) * g x| = (1 / 2) * |g x| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have hp₁_sq : p₁ ^ 2 ≤ (4 * K) ^ 2 := by
      rw [← sq_abs p₁]; exact pow_le_pow_left₀ (abs_nonneg _) hp₁_abs 2
    have hp₂_sq : p₂ ^ 2 ≤ (9 / 4) * g x ^ 2 := by
      have hsq : ((3 / 2) * |g x|) ^ 2 = (9 / 4) * g x ^ 2 := by
        calc ((3 / 2) * |g x|) ^ 2 = (9 / 4) * |g x| ^ 2 := by ring
          _ = (9 / 4) * g x ^ 2 := by rw [sq_abs]
      rw [← sq_abs p₂, ← hsq]; exact pow_le_pow_left₀ (abs_nonneg _) hp₂_abs 2
    rw [hΦ_split]; dsimp [bound]; nlinarith [sq_nonneg (p₁ - p₂), hp₁_sq, hp₂_sq]
  have h_pt_lim : ∀ᵐ x ∂P, Tendsto (fun t ↦ Φ t x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine ae_of_all _ fun x ↦ ?_
    have hlim_t : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlim_u : Tendsto (fun t : ℝ ↦ t * g x) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul] using hlim_t.mul_const (g x)
    have hlim_sqrt_ψ : Tendsto (fun t : ℝ ↦ √(ψ t x)) (𝓝[≠] 0) (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ ψ t x) (𝓝[≠] 0) (𝓝 1) := by
        simpa only [Function.comp_def, tiltFnDom_zero] using
          (continuous_tiltFnDom.tendsto 0).comp hlim_u
      simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
    have hlim_p₁ : Tendsto (fun t : ℝ ↦ t⁻¹ * (√((c t)⁻¹) - 1) * √(ψ t x)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul] using hlim_a.mul hlim_sqrt_ψ
    have hlim_sum : Tendsto
        (fun t : ℝ ↦ t⁻¹ * (√((c t)⁻¹) - 1) * √(ψ t x) +
          t⁻¹ * (√(ψ t x) - 1 - (t / 2) * g x)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [add_zero] using hlim_p₁.add (tendsto_tiltFnDom_diff_quot (g x))
    have hlim_Φ : Tendsto (fun t : ℝ ↦ Φ t x) (𝓝[≠] 0) (𝓝 0) := by
      refine hlim_sum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      have hinv_pos : 0 ≤ (c t)⁻¹ := inv_nonneg.mpr (by linarith [(hc_bounds t).1])
      dsimp [Φ]; rw [Real.sqrt_mul hinv_pos (ψ t x)]; ring
    simpa using hlim_Φ.pow 2
  simpa using tendsto_integral_filter_of_dominated_convergence bound hF_meas h_dom hbound_int
    h_pt_lim

/-- The semiparametric tangent space of `dominatedBoundedModel P` at $P$ is the entire zero-mean
space `zeroMeanL2 P`. -/
@[simp]
theorem semiparametricTangentSpace_dominatedBoundedModel (P : Measure 𝒳)
    [IsProbabilityMeasure P] :
    semiparametricTangentSpace (dominatedBoundedModel P) P = zeroMeanL2 P := by
  refine le_antisymm (semiparametricTangentSpace_le_zeroMeanL2 (dominatedBoundedModel P) P) ?_
  calc zeroMeanL2 P
      = Submodule.span ℝ (zeroMeanL2 P : Set (Lp ℝ 2 P)) := (Submodule.span_eq _).symm
    _ = Submodule.span ℝ (tangentSet (dominatedBoundedModel P) P) := by
        rw [tangentSet_dominatedBoundedModel]
    _ ≤ semiparametricTangentSpace (dominatedBoundedModel P) P :=
        Submodule.le_topologicalClosure _

end DominatedBoundedModel

end Papers.arxiv_2508_09102
