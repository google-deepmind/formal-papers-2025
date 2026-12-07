module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rotnitzky, Ezequiel Smucler, James
   M. Robins, "A note on the relation between one-step, outcome regression and IPW-type
   estimators of parameters with the mixed bias property", arXiv:2509.22452,
   https://arxiv.org/abs/2509.22452v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22452.CounterfactualMean.StrictOverlapAtoms

/-!
# Strict-Overlap Nonparametric Model and Mixed Bias Decomposition

This module proves that the strict-overlap probability model `cfStrictOverlapModel` over
`Bool × Bool × ℝ` (defined and re-exported from
`Papers.arxiv_2509_22452.CounterfactualMean.StrictOverlapAtoms`) is a nonparametric statistical
model (`IsNonparametricModel`) and verifies the full linear-map mixed-bias decomposition
(`IsMixedBiasDecomposition`) and mixed bias property (`HasMixedBiasProperty`) for the
counterfactual outcome mean functional using `cfCondOutcomeReg` from
`Papers.arxiv_2509_22452.CounterfactualMean`.

## Main declarations

- `Papers.arxiv_2509_22452.isNonparametricModel_cfStrictOverlapModel`: proof that the tangent
  space of `cfStrictOverlapModel` at every $P$ coincides with `MeasureTheory.zeroMeanL2 P`.
- `Papers.arxiv_2509_22452.isMixedBiasDecomposition_cfStrictOverlap`,
  `Papers.arxiv_2509_22452.hasMixedBiasProperty_cfStrictOverlap`: full conditional outcome
  regression Riesz representer (`cfCondOutcomeReg` from `CounterfactualMean`) and mixed-bias
  decomposition on `cfStrictOverlapModel`.

## Source correspondence

Source: `augmented_note_v6.tex`, Sections 2--3 (lines 102--158
and 212--221).

- Section 2, lines 102--136 and Section 3, lines 212--221: `cfStrictOverlapModel` (re-exported
  from `StrictOverlapAtoms`), `isNonparametricModel_cfStrictOverlapModel`,
  `isMixedBiasDecomposition_cfStrictOverlap`, `hasMixedBiasProperty_cfStrictOverlap`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2509_22452

section StrictOverlapModel

private instance instIsFiniteMeasureCfRefMeasure : IsFiniteMeasure cfRefMeasure :=
  isFiniteMeasure_cfRefMeasure

private noncomputable def cfTiltFn (u : ℝ) : ℝ := 1 + u / (1 + u ^ 2)

private lemma cfTiltFn_zero : cfTiltFn 0 = 1 := by simp [cfTiltFn]

private lemma continuous_cfTiltFn : Continuous cfTiltFn := by
  change Continuous fun u : ℝ ↦ 1 + u / (1 + u ^ 2)
  fun_prop (disch := intro u; positivity)

private lemma cfTiltFn_bounds (u : ℝ) : 1 / 2 ≤ cfTiltFn u ∧ cfTiltFn u ≤ 3 / 2 := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [cfTiltFn]
  exact ⟨by rw [← sub_nonneg, show 1 + u / (1 + u ^ 2) - 1 / 2 =
      (1 + u) ^ 2 / (2 * (1 + u ^ 2)) by field_simp; ring]; positivity,
    by rw [← sub_nonneg, show 3 / 2 - (1 + u / (1 + u ^ 2)) =
      (1 - u) ^ 2 / (2 * (1 + u ^ 2)) by field_simp; ring]; positivity⟩

private lemma abs_cfTiltFn_sub_one_sub_le (u : ℝ) : |cfTiltFn u - 1 - u| ≤ u ^ 2 := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  have h_eq : cfTiltFn u - 1 - u = -(u ^ 2 * u) / (1 + u ^ 2) := by
    rw [cfTiltFn]; field_simp; ring
  rw [h_eq, abs_div, abs_neg, abs_mul, abs_sq, abs_of_pos hden, div_le_iff₀ hden]
  have hu_le : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (1 - |u|), sq_abs u]
  nlinarith [sq_nonneg u]

private lemma sqrt_cfTiltFn_sub_one_eq (u : ℝ) :
    √(cfTiltFn u) - 1 = u / ((1 + u ^ 2) * (√(cfTiltFn u) + 1)) := by
  have hpos : 0 ≤ cfTiltFn u := by linarith [(cfTiltFn_bounds u).1]
  have hden_pos : 0 < (1 + u ^ 2) * (√(cfTiltFn u) + 1) := by
    have : 1 ≤ (1 + u ^ 2) * (√(cfTiltFn u) + 1) := by
      nlinarith [sq_nonneg u, Real.sqrt_nonneg (cfTiltFn u)]
    linarith
  rw [eq_div_iff hden_pos.ne']
  have hprod : (√(cfTiltFn u) - 1) * (√(cfTiltFn u) + 1) = u / (1 + u ^ 2) := by
    calc (√(cfTiltFn u) - 1) * (√(cfTiltFn u) + 1) = √(cfTiltFn u) ^ 2 - 1 := by ring
      _ = cfTiltFn u - 1 := by rw [Real.sq_sqrt hpos]
      _ = u / (1 + u ^ 2) := by rw [cfTiltFn]; ring
  calc (√(cfTiltFn u) - 1) * ((1 + u ^ 2) * (√(cfTiltFn u) + 1))
      = (1 + u ^ 2) * ((√(cfTiltFn u) - 1) * (√(cfTiltFn u) + 1)) := by ring
    _ = u := by rw [hprod]; field_simp

private lemma abs_sqrt_cfTiltFn_sub_one_le (u : ℝ) : |√(cfTiltFn u) - 1| ≤ |u| := by
  have hden : 1 ≤ (1 + u ^ 2) * (√(cfTiltFn u) + 1) := by
    nlinarith [sq_nonneg u, Real.sqrt_nonneg (cfTiltFn u)]
  have hden_pos : 0 < (1 + u ^ 2) * (√(cfTiltFn u) + 1) := by linarith
  rw [sqrt_cfTiltFn_sub_one_eq, abs_div, abs_of_pos hden_pos]
  exact div_le_self (abs_nonneg u) hden

private lemma sqrt_inv_cfNorm_sub_one_le {c K t : ℝ} (hc_pos : 1 / 2 ≤ c)
    (hc_sub : |c - 1| ≤ t ^ 2 * K) : |√(c⁻¹) - 1| ≤ 2 * t ^ 2 * K := by
  have hden_pos : 1 / 2 ≤ c * (√(c⁻¹) + 1) := by nlinarith [Real.sqrt_nonneg (c⁻¹)]
  have h_id : (√(c⁻¹) - 1) * (c * (√(c⁻¹) + 1)) = 1 - c := by
    have hc_ne : c ≠ 0 := by linarith
    calc (√(c⁻¹) - 1) * (c * (√(c⁻¹) + 1)) = c * (√(c⁻¹) ^ 2 - 1) := by ring
      _ = c * (c⁻¹ - 1) := by rw [Real.sq_sqrt (by positivity)]
      _ = 1 - c := by field_simp
  have habs := congrArg abs h_id
  rw [abs_mul, abs_of_pos (show 0 < c * (√(c⁻¹) + 1) by linarith), abs_sub_comm 1 c] at habs
  nlinarith [abs_nonneg (√(c⁻¹) - 1)]

/-- `cfStrictOverlapModel` is a nonparametric statistical model: bounded rational tilting preserves
mutual absolute continuity with `cfRefMeasure` and strict overlap, so the tangent space at every
$P \in \text{cfStrictOverlapModel}$ coincides with `MeasureTheory.zeroMeanL2 P`. -/
theorem isNonparametricModel_cfStrictOverlapModel :
    IsNonparametricModel cfStrictOverlapModel := by
  intro P hP _
  refine le_antisymm (MeasureTheory.semiparametricTangentSpace_le_zeroMeanL2 _ P) ?_
  rw [← Submodule.span_eq (MeasureTheory.zeroMeanL2 P)]
  refine Submodule.span_le.mpr fun g hg ↦
    MeasureTheory.mem_semiparametricTangentSpace_of_mem_tangentSet ?_
  obtain ⟨_, hP_ref, href_P, δ, hδ_pos, hδ_stratum⟩ := hP
  have hg0 : ∫ x, g x ∂P = 0 := MeasureTheory.mem_zeroMeanL2_iff.mp hg
  have hg_meas : Measurable (g : Bool × Bool × ℝ → ℝ) := g.1.measurable
  have hg_int : Integrable (g : Bool × Bool × ℝ → ℝ) P := (Lp.memLp g).integrable one_le_two
  have hg2_int : Integrable (fun x ↦ g x ^ 2) P := (Lp.memLp g).integrable_sq
  let ψ : ℝ → Bool × Bool × ℝ → ℝ := fun t x ↦ cfTiltFn (t * g x)
  have hψ_meas : ∀ t : ℝ, Measurable (ψ t) := fun t ↦
    continuous_cfTiltFn.measurable.comp (measurable_const.mul hg_meas)
  have hψ_int : ∀ t : ℝ, Integrable (ψ t) P := fun t ↦
    (integrable_const (3 / 2 : ℝ)).mono' (hψ_meas t).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by linarith [(cfTiltFn_bounds (t * g x)).1])]
        exact (cfTiltFn_bounds (t * g x)).2)
  let c : ℝ → ℝ := fun t ↦ ∫ x, ψ t x ∂P
  have hc0 : c 0 = 1 := by simp [c, ψ, cfTiltFn_zero, probReal_univ]
  have hc_bounds : ∀ t : ℝ, 1 / 2 ≤ c t ∧ c t ≤ 3 / 2 := fun t ↦ ⟨by
    calc (1 / 2 : ℝ) = ∫ _ : Bool × Bool × ℝ, (1 / 2 : ℝ) ∂P := by simp [probReal_univ]
      _ ≤ ∫ x, ψ t x ∂P := integral_mono (integrable_const _) (hψ_int t)
          fun x ↦ (cfTiltFn_bounds _).1, by
    calc ∫ x, ψ t x ∂P ≤ ∫ _ : Bool × Bool × ℝ, (3 / 2 : ℝ) ∂P :=
          integral_mono (hψ_int t) (integrable_const _) fun x ↦ (cfTiltFn_bounds _).2
      _ = 3 / 2 := by simp [probReal_univ]⟩
  let ρ : ℝ → Bool × Bool × ℝ → ℝ := fun t x ↦ (c t)⁻¹ * ψ t x
  let P_path : ℝ → Measure (Bool × Bool × ℝ) :=
    fun t ↦ P.withDensity fun x ↦ ENNReal.ofReal (ρ t x)
  have hρ_bounds : ∀ t x, 1 / 3 ≤ ρ t x ∧ ρ t x ≤ 3 := fun t x ↦ by
    obtain ⟨hc_lo, hc_hi⟩ := hc_bounds t
    obtain ⟨hψ_lo, hψ_hi⟩ := cfTiltFn_bounds (t * g x)
    have hinv_lo : 2 / 3 ≤ (c t)⁻¹ := by
      have := inv_anti₀ (by linarith) hc_hi; linarith
    have hinv_hi : (c t)⁻¹ ≤ 2 := by
      have := inv_anti₀ (by linarith) hc_lo; linarith
    dsimp [ρ]; exact ⟨by nlinarith, by nlinarith⟩
  have hρ_meas : ∀ t, Measurable (ρ t) := fun t ↦ measurable_const.mul (hψ_meas t)
  have hpath_prob : ∀ t : ℝ, IsProbabilityMeasure (P_path t) := fun t ↦ by
    refine ⟨?_⟩
    have hc_ne : c t ≠ 0 := by linarith [(hc_bounds t).1]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((hψ_int t).const_mul (c t)⁻¹)
        (ae_of_all _ fun x ↦ by dsimp [ρ]; linarith [(hρ_bounds t x).1]),
      integral_const_mul, inv_mul_cancel₀ hc_ne, ENNReal.ofReal_one]
  have hpath_mem : ∀ t : ℝ, P_path t ∈ cfStrictOverlapModel := fun t ↦ by
    have : IsProbabilityMeasure (P_path t) := hpath_prob t
    refine ⟨inferInstance, (withDensity_absolutelyContinuous _ _).trans hP_ref,
      href_P.trans (Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_),
      δ / 3, by positivity, fun l a ↦ ?_⟩
    · rw [withDensity_apply _ hs] at h0
      have hae := (lintegral_eq_zero_iff (hρ_meas t).ennreal_ofReal).mp h0
      have hempty : ∀ᵐ x ∂P.restrict s, False := by
        filter_upwards [hae] with x hx
        exact (ENNReal.ofReal_pos.mpr (by linarith [(hρ_bounds t x).1])).ne' hx
      have hnull : P.restrict s Set.univ = 0 := by rw [ae_iff] at hempty; simpa using hempty
      rwa [Measure.restrict_apply_univ] at hnull
    · have hs : MeasurableSet {o : Bool × Bool × ℝ | o.1 = l ∧ o.2.1 = a} :=
        (measurable_fst (measurableSet_singleton l)).inter
          ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
      have hle_lint : ∫⁻ _ in {o : Bool × Bool × ℝ | o.1 = l ∧ o.2.1 = a},
            ENNReal.ofReal (1 / 3) ∂P ≤
          ∫⁻ x in {o : Bool × Bool × ℝ | o.1 = l ∧ o.2.1 = a}, ENNReal.ofReal (ρ t x) ∂P :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hρ_bounds t x).1
      rw [lintegral_const, Measure.restrict_apply_univ, ← withDensity_apply _ hs] at hle_lint
      have hreal_le := ENNReal.toReal_mono
        (measure_ne_top (P.withDensity fun x ↦ ENNReal.ofReal (ρ t x))
          {o : Bool × Bool × ℝ | o.1 = l ∧ o.2.1 = a}) hle_lint
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal_le
      have hstr := hδ_stratum l a
      rw [measureReal_def] at hstr ⊢
      linarith
  have hpath0 : P_path 0 = P := by
    have h1 : (fun x ↦ ENNReal.ofReal (ρ 0 x)) = 1 := by ext x; simp [ρ, hc0, ψ, cfTiltFn_zero]
    dsimp only [P_path]; rw [h1, withDensity_one]
  refine ⟨P_path, Eventually.of_forall hpath_mem, hpath0, Eventually.of_forall hpath_prob, ?_⟩
  let Φ : ℝ → Bool × Bool × ℝ → ℝ := fun t x ↦ t⁻¹ * (√(ρ t x) - 1 - (t / 2) * g x)
  have h_rem_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P (P_path t) t g = ∫ x, Φ t x ^ 2 ∂P := by
    filter_upwards [self_mem_nhdsWithin] with t _
    have : IsProbabilityMeasure (P_path t) := hpath_prob t
    rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
      (withDensity_absolutelyContinuous _ _) t g, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_self P,
      Measure.rnDeriv_withDensity P (hρ_meas t).ennreal_ofReal] with x hxP hxQ
    change P.rnDeriv P x = 1 at hxP
    rw [hxP, hxQ, ENNReal.toReal_one, Real.sqrt_one, mul_one,
      ENNReal.toReal_ofReal (by linarith [(hρ_bounds t x).1])]
    dsimp [Φ]; ring
  refine (tendsto_congr' h_rem_eq).mpr ?_
  let K : ℝ := ∫ y, g y ^ 2 ∂P
  have h_c_sub : ∀ t : ℝ, |c t - 1| ≤ t ^ 2 * K := fun t ↦ by
    have h_eq : c t - 1 = ∫ x, (ψ t x - 1 - t * g x) ∂P := by
      have h1 : Integrable (fun x ↦ ψ t x - 1) P := (hψ_int t).sub (integrable_const 1)
      have h2 : Integrable (fun x ↦ t * g x) P := hg_int.const_mul t
      dsimp only [c]
      rw [integral_sub h1 h2, integral_sub (hψ_int t) (integrable_const 1), integral_const_mul,
        hg0, mul_zero, sub_zero]
      simp [probReal_univ]
    rw [h_eq, ← Real.norm_eq_abs]
    calc ‖∫ x, (ψ t x - 1 - t * g x) ∂P‖ ≤ ∫ x, ‖ψ t x - 1 - t * g x‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, t ^ 2 * g x ^ 2 ∂P := by
          refine integral_mono (((hψ_int t).sub (integrable_const 1)).sub (hg_int.const_mul t)).norm
            (hg2_int.const_mul (t ^ 2)) fun x ↦ ?_
          rw [Real.norm_eq_abs]
          calc |ψ t x - 1 - t * g x| ≤ (t * g x) ^ 2 := abs_cfTiltFn_sub_one_sub_le (t * g x)
            _ = t ^ 2 * g x ^ 2 := by ring
      _ = t ^ 2 * K := integral_const_mul _ _
  have h_a_bound : ∀ t : ℝ, |√((c t)⁻¹) - 1| ≤ 2 * t ^ 2 * K := fun t ↦
    sqrt_inv_cfNorm_sub_one_le (hc_bounds t).1 (h_c_sub t)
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
  let bound : Bool × Bool × ℝ → ℝ := fun x ↦ 32 * K ^ 2 + (9 / 2) * g x ^ 2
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
      rw [Real.dist_eq, sub_zero] at hd
      exact hd.le
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hinv_pos : 0 ≤ (c t)⁻¹ := inv_nonneg.mpr (by linarith [(hc_bounds t).1])
    set p₁ := t⁻¹ * (√((c t)⁻¹) - 1) * √(ψ t x)
    set p₂ := t⁻¹ * (√(ψ t x) - 1 - (t / 2) * g x)
    have hΦ_split : Φ t x = p₁ + p₂ := by dsimp [Φ, p₁, p₂]; rw [Real.sqrt_mul hinv_pos]; ring
    have hψ_le2 : √(ψ t x) ≤ 2 := by
      calc √(ψ t x) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith [(cfTiltFn_bounds (t * g x)).2])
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
          (abs_sqrt_cfTiltFn_sub_one_le (t * g x)) (inv_nonneg.mpr (abs_nonneg t))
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
    have hlim_u : Tendsto (fun t : ℝ ↦ t * g x) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * g x) (𝓝[≠] 0) (𝓝 (0 * g x)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (g x)
      rwa [zero_mul] at h1
    have hlim_sqrt_ψ : Tendsto (fun t : ℝ ↦ √(ψ t x)) (𝓝[≠] 0) (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ ψ t x) (𝓝[≠] 0) (𝓝 1) := by
        simpa only [Function.comp_def, cfTiltFn_zero] using
          (continuous_cfTiltFn.tendsto 0).comp hlim_u
      simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
    have hlim_p₁ : Tendsto (fun t : ℝ ↦ t⁻¹ * (√((c t)⁻¹) - 1) * √(ψ t x)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul] using hlim_a.mul hlim_sqrt_ψ
    have hlim_p₂ : Tendsto (fun t : ℝ ↦ t⁻¹ * (√(ψ t x) - 1 - (t / 2) * g x)) (𝓝[≠] 0) (𝓝 0) := by
      have hden : Tendsto (fun t : ℝ ↦ (1 + (t * g x) ^ 2) * (√(ψ t x) + 1)) (𝓝[≠] 0) (𝓝 2) := by
        have hd1 : Tendsto (fun t : ℝ ↦ 1 + (t * g x) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlim_u.pow 2)
        have hd2 : Tendsto (fun t : ℝ ↦ √(ψ t x) + 1) (𝓝[≠] 0) (𝓝 2) := by
          simpa only [one_add_one_eq_two] using hlim_sqrt_ψ.add (tendsto_const_nhds (x := (1 : ℝ)))
        simpa only [one_mul] using hd1.mul hd2
      have hdiv : Tendsto (fun t : ℝ ↦ g x / ((1 + (t * g x) ^ 2) * (√(ψ t x) + 1)))
          (𝓝[≠] 0) (𝓝 (g x / 2)) :=
        (tendsto_const_nhds (x := g x)).div hden two_ne_zero
      have htarget : g x / 2 - (1 / 2) * g x = 0 := by ring
      have hsub : Tendsto
          (fun t : ℝ ↦ g x / ((1 + (t * g x) ^ 2) * (√(ψ t x) + 1)) - (1 / 2) * g x)
          (𝓝[≠] 0) (𝓝 0) := by
        have hsub' := hdiv.sub (tendsto_const_nhds (x := (1 / 2) * g x))
        rwa [htarget] at hsub'
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht_ne
      have ht0 : t ≠ 0 := ht_ne
      have hden0 : (1 + (t * g x) ^ 2) * (√(ψ t x) + 1) ≠ 0 := by positivity
      dsimp only [ψ]; rw [sqrt_cfTiltFn_sub_one_eq (t * g x)]; field_simp [ht0, hden0]
    have hlim_Φ : Tendsto (fun t : ℝ ↦ Φ t x) (𝓝[≠] 0) (𝓝 0) := by
      have hsum := hlim_p₁.add hlim_p₂; rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      have hinv_pos : 0 ≤ (c t)⁻¹ := inv_nonneg.mpr (by linarith [(hc_bounds t).1])
      dsimp [Φ]; rw [Real.sqrt_mul hinv_pos (ψ t x)]; ring
    simpa using hlim_Φ.pow 2
  simpa using tendsto_integral_filter_of_dominated_convergence bound hF_meas h_dom hbound_int
    h_pt_lim


private lemma tendsto_quot_deriv {f d : ℝ → ℝ} {f₀ df d₀ dd : ℝ} (hd₀ : d₀ ≠ 0)
    (hf_deriv : Tendsto (fun t : ℝ ↦ t⁻¹ * (f t - f₀)) (𝓝[≠] 0) (𝓝 df))
    (hd_deriv : Tendsto (fun t : ℝ ↦ t⁻¹ * (d t - d₀)) (𝓝[≠] 0) (𝓝 dd))
    (hd_cont : Tendsto d (𝓝[≠] 0) (𝓝 d₀)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (f t / d t - f₀ / d₀)) (𝓝[≠] 0)
      (𝓝 ((df * d₀ - f₀ * dd) / d₀ ^ 2)) := by
  have hnum := (hf_deriv.mul_const d₀).sub (hd_deriv.const_mul f₀)
  have hden : Tendsto (fun t : ℝ ↦ d t * d₀) (𝓝[≠] 0) (𝓝 (d₀ ^ 2)) := by
    simpa [sq] using hd_cont.mul_const d₀
  refine (hnum.div hden (pow_ne_zero 2 hd₀)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hd_cont.eventually_ne hd₀] with t _ hdt_ne
  simp only [Pi.div_apply]
  have h1 : (t⁻¹ * (f t - f₀) * d₀ - f₀ * (t⁻¹ * (d t - d₀))) / (d t * d₀) =
      t⁻¹ * ((f t * d₀ - f₀ * d t) / (d t * d₀)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have h2 : (f t * d₀ - f₀ * d t) / (d t * d₀) = f t / d t - f₀ / d₀ := by
    rw [div_sub_div _ _ hdt_ne hd₀, mul_comm (d t) d₀]; ring
  rw [h1, h2]


private lemma pathwiseDifferentiable_counterfactualMeanParam {P : Measure (Bool × Bool × ℝ)}
    (hP : P ∈ cfStrictOverlapModel) [IsProbabilityMeasure P] :
    MeasureTheory.IsPathwiseDifferentiableAt cfStrictOverlapModel
      (scalarToEuclidean1 counterfactualMeanParam) P ∧
    (influenceFunction cfStrictOverlapModel counterfactualMeanParam P : Bool × Bool × ℝ → ℝ) =ᵐ[P]
      fun o ↦ cfSab o * cfNuisanceA P (cfSubvector o) * cfNuisanceB P (cfSubvector o) +
        cfM₁ Bool (cfNuisanceA P) o + cfM₂ Bool (cfNuisanceB P) o + 0 -
        counterfactualMeanParam P := by
  have ⟨_, hP_ref, href_P, _, _, _⟩ := hP
  let φ : Bool × Bool × ℝ → ℝ :=
    MeasureTheory.aipwScore (cfPropensity P) (cfOutcomeReg P) (counterfactualMeanParam P)
  have hφ_meas : Measurable φ := by
    have h_eq : φ = fun o : Bool × Bool × ℝ ↦
        (if o.2.1 then (1 : ℝ) else 0) / cfPropensity P o.1 *
          (o.2.2 - cfOutcomeReg P o.1) + cfOutcomeReg P o.1 - counterfactualMeanParam P := by
      ext o; simp only [φ, MeasureTheory.aipwScore_apply, MeasureTheory.trtInd_def]
    rw [h_eq]
    have htrt : Measurable fun o : Bool × Bool × ℝ ↦ if o.2.1 then (1 : ℝ) else 0 :=
      Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
        measurable_const measurable_const
    exact ((htrt.div ((measurable_cfPropensity P).comp measurable_fst)).mul
      ((measurable_snd.comp measurable_snd).sub
        ((measurable_cfOutcomeReg P).comp measurable_fst))).add
      ((measurable_cfOutcomeReg P).comp measurable_fst) |>.sub measurable_const
  have hφ_lp : MemLp φ 2 P := by
    refine MemLp.of_bound hφ_meas.aestronglyMeasurable (∑ x ∈ cfRefAtoms, |φ x|) ?_
    filter_upwards [mem_ae_iff.mpr (hP_ref cfRefMeasure_compl_cfRefAtoms)] with o ho
    rw [Real.norm_eq_abs]; exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (φ y)) ho
  have hφ_int0 : ∫ o, φ o ∂P = 0 := by
    let δ₀ : ℝ := min (cfPropensity P true) (cfPropensity P false)
    have hδ₀_pos : 0 < δ₀ :=
      lt_min (cfPropensity_pos hP_ref href_P true) (cfPropensity_pos hP_ref href_P false)
    have hδ₀_le : ∀ᵐ o ∂P, δ₀ ≤ cfPropensity P o.1 :=
      ae_of_all _ fun o ↦ by cases o.1 <;> simp [δ₀]
    simpa only [φ, counterfactualMeanParam_def] using
      MeasureTheory.integral_aipwScore_true_eq_zero
        (integrable_of_ac_cfRefMeasure hP_ref (measurable_snd.comp measurable_snd))
        (measurable_cfPropensity P) (measurable_cfOutcomeReg P)
        (integrable_of_ac_cfRefMeasure hP_ref ((measurable_cfOutcomeReg P).comp measurable_fst))
        (ae_of_all _ fun o ↦ (cfPropensity_comp_fst P o).symm)
        (ae_of_all _ fun o ↦
          (cfPropensity_mul_cfOutcomeReg_comp_fst (cfPropensity_pos hP_ref href_P o.1).ne').symm)
        hδ₀_pos hδ₀_le
  have hφ_tan : hφ_lp.toLp φ ∈ MeasureTheory.semiparametricTangentSpace cfStrictOverlapModel P := by
    rw [isNonparametricModel_cfStrictOverlapModel P hP]
    exact MeasureTheory.mem_zeroMeanL2_iff.mpr
      ((integral_congr_ae hφ_lp.coeFn_toLp).trans hφ_int0)
  let D : Fin 1 → Lp ℝ 2 P := fun _ ↦ hφ_lp.toLp φ
  have hcan : MeasureTheory.IsCanonicalGradientAt cfStrictOverlapModel
      (scalarToEuclidean1 counterfactualMeanParam) P D := by
    rw [MeasureTheory.isCanonicalGradientAt_iff]
    refine ⟨fun _ ↦ hφ_tan, fun P_path g hpath ↦ ?_⟩
    have hderiv_scalar : Tendsto
        (fun t : ℝ ↦ t⁻¹ * (counterfactualMeanParam (P_path t) - counterfactualMeanParam P))
        (𝓝[≠] 0) (𝓝 ⟪hφ_lp.toLp φ, g⟫_ℝ) := by
      let N_l : Bool → Measure (Bool × Bool × ℝ) → ℝ := fun l Q ↦
        ∑ x ∈ cfRefAtoms, if x.1 = l then Q.real {x} * 1 else 0
      let A_l : Bool → Measure (Bool × Bool × ℝ) → ℝ := fun l Q ↦
        ∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then Q.real {x} * x.2.2 else 0
      let B_l : Bool → Measure (Bool × Bool × ℝ) → ℝ := fun l Q ↦
        ∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then Q.real {x} * 1 else 0
      let dN_l : Bool → ℝ := fun l ↦
        ∑ x ∈ cfRefAtoms, if x.1 = l then (g x * P.real {x}) * 1 else 0
      let dA_l : Bool → ℝ := fun l ↦
        ∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then (g x * P.real {x}) * x.2.2 else 0
      let dB_l : Bool → ℝ := fun l ↦
        ∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then (g x * P.real {x}) * 1 else 0
      let L_l : Bool → ℝ := fun l ↦
        dN_l l * (A_l l P / B_l l P) +
          N_l l P * ((dA_l l * B_l l P - A_l l P * dB_l l) / (B_l l P) ^ 2)
      have hterm_lim : ∀ l : Bool, Tendsto (fun t : ℝ ↦
            t⁻¹ * (N_l l (P_path t) * (A_l l (P_path t) / B_l l (P_path t)) -
              N_l l P * (A_l l P / B_l l P))) (𝓝[≠] 0) (𝓝 (L_l l)) := by
        intro l
        have hB_pos : 0 < B_l l P := by
          simpa [B_l] using atom_sum_pos_of_mem href_P (fun x ↦ x.1 = l ∧ x.2.1 = true)
            (x₀ := (l, true, 0)) (by simp [cfRefAtoms_def]) ⟨rfl, rfl⟩
        have hdN := tendsto_atom_if_deriv hP_ref href_P hpath (fun x ↦ x.1 = l) (fun _ ↦ 1)
        have hdA := tendsto_atom_if_deriv hP_ref href_P hpath
          (fun x ↦ x.1 = l ∧ x.2.1 = true) (fun x ↦ x.2.2)
        have hdB := tendsto_atom_if_deriv hP_ref href_P hpath
          (fun x ↦ x.1 = l ∧ x.2.1 = true) (fun _ ↦ 1)
        have hcA := tendsto_atom_if_cont hP_ref href_P hpath
          (fun x ↦ x.1 = l ∧ x.2.1 = true) (fun x ↦ x.2.2)
        have hcB := tendsto_atom_if_cont hP_ref href_P hpath
          (fun x ↦ x.1 = l ∧ x.2.1 = true) (fun _ ↦ 1)
        have hquot := tendsto_quot_deriv hB_pos.ne' hdA hdB hcB
        have hlim_prod := (hdN.mul (hcA.div hcB hB_pos.ne')).add (hquot.const_mul (N_l l P))
        refine hlim_prod.congr' ?_
        filter_upwards [hcB.eventually_ne hB_pos.ne'] with t _
        dsimp only [N_l, A_l, B_l]
        simp only [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
        ring
      have hsum_lim : Tendsto
          (fun t : ℝ ↦ t⁻¹ * (counterfactualMeanParam (P_path t) - counterfactualMeanParam P))
          (𝓝[≠] 0) (𝓝 (∑ l : Bool, L_l l)) := by
        refine (tendsto_finset_sum_real Finset.univ fun l _ ↦ hterm_lim l).congr' ?_
        obtain ⟨hmem, _, hprob, _⟩ := hpath
        filter_upwards [nhdsWithin_le_nhds hmem, nhdsWithin_le_nhds hprob] with t ht_mem ht_prob
        have : IsProbabilityMeasure (P_path t) := ht_prob
        obtain ⟨_, ht_ref, href_t, _, _, _⟩ := ht_mem
        rw [counterfactualMeanParam_eq_atom_sum ht_ref href_t,
          counterfactualMeanParam_eq_atom_sum hP_ref href_P, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        simp [N_l, A_l, B_l]
      have hL_sum_eq : ∑ l : Bool, L_l l = ⟪hφ_lp.toLp φ, g⟫_ℝ := by
        have hL_term : ∀ l : Bool, L_l l = ∑ x ∈ cfRefAtoms, if x.1 = l then
              P.real {x} * (((if x.2.1 then (1 : ℝ) else 0) / cfPropensity P l *
                (x.2.2 - cfOutcomeReg P l) + cfOutcomeReg P l) * g x) else 0 := by
          intro l
          have hB_pos : 0 < B_l l P := by
            simpa [B_l] using atom_sum_pos_of_mem href_P (fun x ↦ x.1 = l ∧ x.2.1 = true)
              (x₀ := (l, true, 0)) (by simp [cfRefAtoms_def]) ⟨rfl, rfl⟩
          have hπ_eq : cfPropensity P l = B_l l P / N_l l P := by
            simpa [B_l, N_l] using cfPropensity_eq_atom_ratio hP_ref href_P l
          have hμ_eq : cfOutcomeReg P l = A_l l P / B_l l P := by
            simpa [A_l, B_l] using cfOutcomeReg_eq_atom_ratio hP_ref href_P l
          have hB_ne : B_l l P ≠ 0 := hB_pos.ne'
          have hratio : N_l l P / B_l l P = (cfPropensity P l)⁻¹ := by rw [hπ_eq, inv_div]
          have hnum_rew : (dA_l l * B_l l P - A_l l P * dB_l l) / B_l l P ^ 2 =
              (dA_l l - cfOutcomeReg P l * dB_l l) / B_l l P := by
            rw [hμ_eq]; field_simp [hB_ne]
          have h_alg : N_l l P * ((dA_l l * B_l l P - A_l l P * dB_l l) / B_l l P ^ 2) =
              ∑ x ∈ cfRefAtoms, if x.1 = l then P.real {x} *
                ((if x.2.1 then (1 : ℝ) else 0) / cfPropensity P l *
                  (x.2.2 - cfOutcomeReg P l) * g x) else 0 := by
            calc N_l l P * ((dA_l l * B_l l P - A_l l P * dB_l l) / B_l l P ^ 2)
                = (N_l l P / B_l l P) * (dA_l l - cfOutcomeReg P l * dB_l l) := by
                  rw [hnum_rew]; ring
              _ = (cfPropensity P l)⁻¹ * (dA_l l - cfOutcomeReg P l * dB_l l) := by rw [hratio]
              _ = ∑ x ∈ cfRefAtoms, if x.1 = l then P.real {x} *
                    ((if x.2.1 then (1 : ℝ) else 0) / cfPropensity P l *
                      (x.2.2 - cfOutcomeReg P l) * g x) else 0 := by
                  dsimp only [dA_l, dB_l]
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  by_cases hxl : x.1 = l <;> cases hxa : x.2.1 <;> simp [hxl]; ring
          dsimp only [L_l, dN_l]
          rw [← hμ_eq, h_alg, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> ring
        rw [Finset.sum_congr rfl fun l _ ↦ hL_term l, Finset.sum_comm]
        have h_inner_sum : ∑ x ∈ cfRefAtoms, ∑ l : Bool,
            (if x.1 = l then P.real {x} * (((if x.2.1 then (1 : ℝ) else 0) / cfPropensity P l *
              (x.2.2 - cfOutcomeReg P l) + cfOutcomeReg P l) * g x) else 0) =
            ∑ x ∈ cfRefAtoms, P.real {x} * ((φ x + counterfactualMeanParam P) * g x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hφx : (if x.2.1 then (1 : ℝ) else 0) / cfPropensity P x.1 *
              (x.2.2 - cfOutcomeReg P x.1) + cfOutcomeReg P x.1 =
              φ x + counterfactualMeanParam P := by
            simp only [φ, MeasureTheory.aipwScore_apply, MeasureTheory.trtInd_def]; ring
          cases hxl : x.1 <;>
            simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
              Bool.true_eq_false, add_zero, zero_add] <;>
            { simp only [hxl] at hφx ⊢; exact congrArg (fun z ↦ P.real {x} * (z * g x)) hφx }
        rw [h_inner_sum, ← integral_eq_sum_cfRefAtoms hP_ref]
        have h_int1 : Integrable (fun o : Bool × Bool × ℝ ↦ φ o * g o) P :=
          hφ_lp.integrable_mul (Lp.memLp g)
        have h_int2 : Integrable (fun o : Bool × Bool × ℝ ↦ counterfactualMeanParam P * g o) P :=
          ((Lp.memLp g).integrable one_le_two).const_mul (counterfactualMeanParam P)
        have h_split : (fun o : Bool × Bool × ℝ ↦ (φ o + counterfactualMeanParam P) * g o) =
            fun o ↦ φ o * g o + counterfactualMeanParam P * g o := by ext o; ring
        rw [h_split, integral_add h_int1 h_int2, integral_const_mul, hpath.2.integral_eq_zero,
          mul_zero, add_zero, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hφ_lp.coeFn_toLp] with o ho
        rw [RCLike.inner_apply, RCLike.conj_to_real, ho, mul_comm]
      rwa [hL_sum_eq] at hsum_lim
    have hpi : Tendsto
        (fun t : ℝ ↦ fun _ : Fin 1 ↦
          t⁻¹ * (counterfactualMeanParam (P_path t) - counterfactualMeanParam P))
        (𝓝[≠] 0) (𝓝 (fun _ : Fin 1 ↦ ⟪hφ_lp.toLp φ, g⟫_ℝ)) :=
      tendsto_pi_nhds.mpr fun _ ↦ hderiv_scalar
    refine (((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.tendsto _).comp hpi).congr'
      (Eventually.of_forall fun t ↦ ?_)
    ext i; dsimp only [D]
    simp [scalarToEuclidean1_apply]
  refine ⟨hcan.isGradientAt.2.isPathwiseDifferentiableAt, ?_⟩
  have h_if_eq : influenceFunction cfStrictOverlapModel counterfactualMeanParam P =
      MeasureTheory.canonicalGradient cfStrictOverlapModel
        (scalarToEuclidean1 counterfactualMeanParam) P 0 := rfl
  rw [h_if_eq, ← congrFun hcan.eq_canonicalGradient 0]
  filter_upwards [hφ_lp.coeFn_toLp] with o ho
  rw [ho]; exact (cfMixedBiasScore_true_eq_aipwScore P o).symm


private lemma cfCondOutcomeReg_eq_atom_ratio {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (hP : P ≪ cfRefMeasure) (href : cfRefMeasure ≪ P) (z : Bool × Bool) :
    cfCondOutcomeReg P z =
      (∑ x ∈ cfRefAtoms, if x.1 = z.1 ∧ x.2.1 = z.2 then P.real {x} * x.2.2 else 0) /
        (∑ x ∈ cfRefAtoms, if x.1 = z.1 ∧ x.2.1 = z.2 then P.real {x} else 0) :=
  condExp_covarTrtSigma_eq_sum_ratio hP href (fun o ↦ o.2.2)
    (integrable_of_ac_cfRefMeasure hP (measurable_snd.comp measurable_snd)) z.1 z.2

private lemma cfCondOutcomeReg_true_eq_cfOutcomeReg {P : Measure (Bool × Bool × ℝ)}
    [IsFiniteMeasure P] (hP : P ≪ cfRefMeasure) (href : cfRefMeasure ≪ P) (l : Bool) :
    cfCondOutcomeReg P (l, true) = cfOutcomeReg P l := by
  rw [cfCondOutcomeReg_eq_atom_ratio hP href (l, true), cfOutcomeReg_eq_atom_ratio hP href l]

private lemma memLp_two_bool_prod (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ]
    (f : Bool × Bool → ℝ) : MemLp f 2 μ :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ z : Bool × Bool, |f z|)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun w _ ↦ abs_nonneg (f w)) (Finset.mem_univ z))

/-- Full linear-map mixed-bias decomposition for the counterfactual outcome mean over
`cfStrictOverlapModel` with Riesz representers $a_P^{\mathrm{full}}(l, a) = \mathbb{E}_P[Y \mid
L = l, A = a]$ and $b_P(l, a) = \mathbf{1}_{\{a = 1\}} / \pi_P(l)$. -/
theorem isMixedBiasDecomposition_cfStrictOverlap :
    IsMixedBiasDecomposition cfStrictOverlapModel cfSubvector counterfactualMeanParam cfSab
      (cfCondOutcomeReg (ℒ := Bool)) (cfNuisanceB (ℒ := Bool)) (cfM₁ Bool) (cfM₂ Bool) 0 := by
  have hZ_meas : Measurable (cfSubvector (ℒ := Bool)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hpull : ∀ (q : Bool × Bool × ℝ → Prop) [DecidablePred q] (u : Bool × Bool × ℝ → ℝ)
      (c : ℝ), (∑ x ∈ cfRefAtoms, if q x then u x * c else 0) =
      (∑ x ∈ cfRefAtoms, if q x then u x else 0) * c := fun q _ u c ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  refine ⟨⟨fun _ hP ↦ hP.1,
      fun P hP _ ↦ (pathwiseDifferentiable_counterfactualMeanParam hP).1, ?_⟩,
    ?_, fun _ _ ↦ integrable_zero _ _ _, ?_, ?_, ?_⟩
  · intro P hP _
    have ⟨_, hP_ref, href_P, _, _, _⟩ := hP
    filter_upwards [(pathwiseDifferentiable_counterfactualMeanParam hP).2] with o ho
    rw [ho]
    have h_eq : cfCondOutcomeReg P (cfSubvector o) * cfNuisanceB P (cfSubvector o) =
        cfNuisanceA P (cfSubvector o) * cfNuisanceB P (cfSubvector o) := by
      cases hoa : o.2.1
      · simp [cfSubvector_apply, cfNuisanceB_apply, hoa]
      · rw [cfSubvector_apply, hoa, cfNuisanceA_apply,
          cfCondOutcomeReg_true_eq_cfOutcomeReg hP_ref href_P o.1]
    have hm1 : cfM₁ Bool (cfCondOutcomeReg P) o = cfM₁ Bool (cfNuisanceA P) o := by
      rw [cfM₁_apply, cfM₁_apply, cfNuisanceA_apply,
        cfCondOutcomeReg_true_eq_cfOutcomeReg hP_ref href_P o.1]
    simp only [Pi.zero_apply, mul_assoc] at h_eq ⊢
    rw [← h_eq, ← hm1]
  · intro P hP
    have : IsProbabilityMeasure P := hP.1
    have : IsFiniteMeasure (P.map (cfSubvector (ℒ := Bool))) :=
      ⟨by rw [Measure.map_apply hZ_meas MeasurableSet.univ]; exact measure_lt_top P _⟩
    exact ⟨memLp_two_bool_prod _ _, memLp_two_bool_prod _ _⟩
  · intro P hP h g _ _
    have : IsProbabilityMeasure P := hP.1
    have h_meas : Measurable fun o : Bool × Bool × ℝ ↦
        cfSab o * h (cfSubvector o) * g (cfSubvector o) :=
      (measurable_const.mul (Measurable.of_discrete.comp hZ_meas)).mul
        (Measurable.of_discrete.comp hZ_meas)
    exact integrable_of_ac_cfRefMeasure hP.2.1 h_meas
  · intro P hP h _
    have : IsProbabilityMeasure P := hP.1
    obtain ⟨_, hP_ref, href_P, _, _, _⟩ := hP
    have hm1_meas : Measurable (cfM₁ Bool h) :=
      (Measurable.of_discrete (f := h)).comp (measurable_fst.prodMk measurable_const)
    refine ⟨integrable_of_ac_cfRefMeasure hP_ref hm1_meas, ?_⟩
    rw [integral_eq_sum_cfRefAtoms hP_ref, integral_eq_sum_cfRefAtoms hP_ref,
      ← Finset.sum_neg_distrib]
    have h_lhs : ∀ x ∈ cfRefAtoms, P.real {x} * cfM₁ Bool h x =
        ∑ l : Bool, if x.1 = l then P.real {x} * h (l, true) else 0 :=
      fun x _ ↦ by cases hxl : x.1 <;> simp [cfM₁_apply, hxl]
    have h_rhs : ∀ x ∈ cfRefAtoms,
        -(P.real {x} * (cfSab x * h (cfSubvector x) * cfNuisanceB P (cfSubvector x))) =
        ∑ l : Bool, if x.1 = l ∧ x.2.1 = true then
          P.real {x} * (h (l, true) / cfPropensity P l) else 0 := fun x _ ↦ by
      cases hxl : x.1 <;> cases hxa : x.2.1 <;>
        simp [cfSab_apply, cfSubvector_apply, cfNuisanceB_apply, hxl, hxa, div_eq_mul_inv]
    conv_lhs => rw [Finset.sum_congr rfl h_lhs, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_congr rfl h_rhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hpull, hpull, cfPropensity_eq_atom_ratio hP_ref href_P l]
    have hx0 : (l, true, (0 : ℝ)) ∈ cfRefAtoms := by simp [cfRefAtoms_def]
    have hden_ne := (atom_sum_pos_of_mem href_P (fun x ↦ x.1 = l) hx0 rfl).ne'
    have hnum_ne := (atom_sum_pos_of_mem href_P (fun x ↦ x.1 = l ∧ x.2.1 = true) hx0 ⟨rfl, rfl⟩).ne'
    field_simp [hden_ne, hnum_ne]
  · intro P hP g _
    have : IsProbabilityMeasure P := hP.1
    obtain ⟨_, hP_ref, href_P, _, _, _⟩ := hP
    have hm2_meas : Measurable (cfM₂ Bool g) :=
      (Measurable.of_discrete.comp hZ_meas).mul (measurable_snd.comp measurable_snd)
    refine ⟨integrable_of_ac_cfRefMeasure hP_ref hm2_meas, ?_⟩
    rw [integral_eq_sum_cfRefAtoms hP_ref, integral_eq_sum_cfRefAtoms hP_ref,
      ← Finset.sum_neg_distrib]
    have h_lhs : ∀ x ∈ cfRefAtoms, P.real {x} * cfM₂ Bool g x =
        ∑ z : Bool × Bool, if x.1 = z.1 ∧ x.2.1 = z.2 then
          (P.real {x} * x.2.2) * g z else 0 := fun x _ ↦ by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
      cases hxl : x.1 <;> cases hxa : x.2.1 <;> simp [cfM₂_apply, hxl, hxa] <;> ring
    have h_rhs : ∀ x ∈ cfRefAtoms,
        -(P.real {x} * (cfSab x * cfCondOutcomeReg P (cfSubvector x) * g (cfSubvector x))) =
        ∑ z : Bool × Bool, if x.1 = z.1 ∧ x.2.1 = z.2 then
          P.real {x} * (cfCondOutcomeReg P z * g z) else 0 := fun x _ ↦ by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
      cases hxl : x.1 <;> cases hxa : x.2.1 <;>
        simp [cfSab_apply, cfSubvector_apply, hxl, hxa]
    conv_lhs => rw [Finset.sum_congr rfl h_lhs, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_congr rfl h_rhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hpull, hpull, cfCondOutcomeReg_eq_atom_ratio hP_ref href_P z]
    have hx0 : (z.1, z.2, (0 : ℝ)) ∈ cfRefAtoms := by simp [cfRefAtoms_def]
    have hden_ne :=
      (atom_sum_pos_of_mem href_P (fun x ↦ x.1 = z.1 ∧ x.2.1 = z.2) hx0 ⟨rfl, rfl⟩).ne'
    field_simp [hden_ne]

/-- The counterfactual outcome mean satisfies `HasMixedBiasProperty` on `cfStrictOverlapModel`
with `cfNuisanceA` and `cfNuisanceB`. -/
theorem hasMixedBiasProperty_cfStrictOverlap :
    HasMixedBiasProperty cfStrictOverlapModel cfSubvector counterfactualMeanParam cfSab
      (cfNuisanceA (ℒ := Bool)) (cfNuisanceB (ℒ := Bool)) := by
  have hZ_meas : Measurable (cfSubvector (ℒ := Bool)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hmemLp_Z : ∀ P ∈ cfStrictOverlapModel, ∀ P' ∈ cfStrictOverlapModel,
      MemLp (cfNuisanceA P') 2 (P.map (cfSubvector (ℒ := Bool))) ∧
        MemLp (cfNuisanceB P') 2 (P.map (cfSubvector (ℒ := Bool))) := fun P hP _ _ ↦ by
    have : IsProbabilityMeasure P := hP.1
    have : IsFiniteMeasure (P.map (cfSubvector (ℒ := Bool))) :=
      ⟨by rw [Measure.map_apply hZ_meas MeasurableSet.univ]; exact measure_lt_top P _⟩
    exact ⟨memLp_two_bool_prod _ _, memLp_two_bool_prod _ _⟩
  have hmb_full := isMixedBiasDecomposition_cfStrictOverlap.hasMixedBiasProperty
    (fun P hP P' hP' ↦ hP.2.1.trans hP'.2.2.1)
    (fun P hP P' _ ↦ by
      have : IsProbabilityMeasure P := hP.1
      have : IsFiniteMeasure (P.map (cfSubvector (ℒ := Bool))) :=
        ⟨by rw [Measure.map_apply hZ_meas MeasurableSet.univ]; exact measure_lt_top P _⟩
      exact ⟨memLp_two_bool_prod _ _, memLp_two_bool_prod _ _⟩)
  refine ⟨hmb_full.1, hmb_full.2.1, hmemLp_Z, ?_, ?_⟩
  · intro P hP P' hP' _
    have : IsProbabilityMeasure P := hP.1
    have h_meas : Measurable fun o : Bool × Bool × ℝ ↦
        cfSab o * (cfNuisanceA P' (cfSubvector o) - cfNuisanceA P (cfSubvector o)) *
          (cfNuisanceB P' (cfSubvector o) - cfNuisanceB P (cfSubvector o)) :=
      (measurable_const.mul
        ((Measurable.of_discrete (f := fun z ↦ cfNuisanceA P' z - cfNuisanceA P z)).comp
          hZ_meas)).mul
        ((Measurable.of_discrete (f := fun z ↦ cfNuisanceB P' z - cfNuisanceB P z)).comp
          hZ_meas)
    exact ⟨(hmb_full.2.2.2.1 P hP P' hP').1, integrable_of_ac_cfRefMeasure hP.2.1 h_meas⟩
  · intro P hP P' hP' _
    have : IsProbabilityMeasure P := hP.1
    have : IsProbabilityMeasure P' := hP'.1
    rw [hmb_full.2.2.2.2 P hP P' hP']
    obtain ⟨_, hP_ref, href_P, _, _, _⟩ := hP
    obtain ⟨_, hP'_ref, href_P', _, _, _⟩ := hP'
    refine integral_congr_ae (ae_of_all _ fun o ↦ ?_)
    cases hoa : o.2.1
    · simp [cfSubvector_apply, cfNuisanceB_apply, hoa]
    · simp only [cfSubvector_apply, hoa, cfNuisanceA_apply,
        cfCondOutcomeReg_true_eq_cfOutcomeReg hP_ref href_P o.1,
        cfCondOutcomeReg_true_eq_cfOutcomeReg hP'_ref href_P' o.1]

end StrictOverlapModel

end Papers.arxiv_2509_22452
