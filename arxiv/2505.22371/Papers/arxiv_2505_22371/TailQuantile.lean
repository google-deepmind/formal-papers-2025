module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Lederer, Anne Sabourin, Mahsa
   Taheri, "Adaptive tail index estimation: minimal assumptions and non-asymptotic guarantees",
   arXiv:2505.22371 (v2), https://arxiv.org/abs/2505.22371. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.Karamata
public import PaperLib.Statistics.Survival.Defs
public import Papers.arxiv_2505_22371.AdaptiveValidation
public import Papers.arxiv_2505_22371.ConcentrationBounds
public import TauCeti.Probability.Quantile

import PaperLib.Analysis.Asymptotics.KaramataInverse

/-!
# Tail Quantile Functions, Karamata Representations, and Hill Bias Envelopes

Develops the tail quantile function `tailQuantile μ t = μ.quantile (1 - 1 / t)` for Borel
probability measures on `ℝ`, proves regular-variation inversion from `survivalFun μ` to
`tailQuantile μ`, defines the logarithmic, standardized, and von Mises Karamata representations of
`tailQuantile μ`, and constructs the running supremum envelopes `karamataSupA`, `karamataSupB`, and
Hill bias profile `hillBiasB`.

## Main declarations

* `Papers.«arxiv-2505.22371».tailQuantile`,
  `Papers.«arxiv-2505.22371».isRegularlyVarying_tailQuantile`,
  `Papers.«arxiv-2505.22371».map_cdf_eq_uniformMeasure`,
  `Papers.«arxiv-2505.22371».ae_cdf_mem_Ioo_and_tailQuantile_eq`
* `Papers.«arxiv-2505.22371».IsLogKaramataTailQuantile`,
  `Papers.«arxiv-2505.22371».exists_isLogKaramataTailQuantile`
* `Papers.«arxiv-2505.22371».IsStandardKaramataTailQuantile`,
  `Papers.«arxiv-2505.22371».IsVonMisesTailQuantile`
* `Papers.«arxiv-2505.22371».karamataSupA`, `Papers.«arxiv-2505.22371».karamataSupB`,
  `Papers.«arxiv-2505.22371».hillBiasB`, `Papers.«arxiv-2505.22371».isBiasProfile_hillBiasB`

## Source correspondence

Corresponds to `arXiv:2505.22371v2` (`Contents2/SectionHill.tex`
and `SecondOrder.tex`): `\eqref{eq:rv-definition}`, `\eqref{eq:karamata}`, `\eqref{eq:barabarb}`,
`\eqref{eq:expressionB}`, `\label{cond:vonMises}`, and `\eqref{eq:karamataStrong}`.
See `Papers/arxiv_2505_22371/HillDecomposition.lean` and `README.md#formalization-notes` for
the logarithmic vs. multiplicative prefactor convention in `\eqref{eq:karamata}` and
`\eqref{eq:bias1}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2505_22371

/-! ### 1. Tail Quantile Function and Regular-Variation Inversion -/

/-- Tail quantile function `Q(t) = F^←(1 - 1 / t)` of a Borel measure `μ` on `ℝ`. -/
noncomputable def tailQuantile (μ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.quantile (1 - 1 / t)

lemma tailQuantile_def (μ : Measure ℝ) (t : ℝ) :
    tailQuantile μ t = μ.quantile (1 - 1 / t) := by
  rfl

/-- Borel measurability of `tailQuantile μ`. -/
theorem measurable_tailQuantile (μ : Measure ℝ) : Measurable (tailQuantile μ) :=
  (Measure.measurable_quantile μ).comp (measurable_const.sub (measurable_const.div measurable_id))

/-- Monotonicity of `tailQuantile μ` on `(1, ∞)`. -/
theorem monotoneOn_tailQuantile (μ : Measure ℝ) : MonotoneOn (tailQuantile μ) (Ioi 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁_pos : 0 < t₁ := zero_lt_one.trans ht₁
  have ht₂_pos : 0 < t₂ := zero_lt_one.trans ht₂
  have h1 : 1 - 1 / t₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one ht₁_pos).mpr ht₁), sub_lt_self 1 (by positivity)⟩
  have h2 : 1 - 1 / t₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one ht₂_pos).mpr ht₂), sub_lt_self 1 (by positivity)⟩
  exact Measure.monotoneOn_quantile μ h1 h2
    (sub_le_sub_left (one_div_le_one_div_of_le ht₁_pos hle) 1)

/-- If `μ` is supported on `[m₀, ∞)`, then `m₀ ≤ tailQuantile μ t` for all `t > 1`. -/
theorem tailQuantile_ge_of_measure_Iio_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m₀ : ℝ} (hm₀ : μ (Iio m₀) = 0) {t : ℝ} (ht : 1 < t) :
    m₀ ≤ tailQuantile μ t := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hae : ∀ᵐ x ∂μ, x ∈ Ici m₀ := by
    rw [ae_iff, show {x : ℝ | x ∉ Ici m₀} = Iio m₀ by ext x; simp]
    exact hm₀
  exact Set.OrdConnected.quantile_mem ordConnected_Ici hae
    (sub_pos.mpr ((div_lt_one ht_pos).mpr ht)) (sub_lt_self 1 (by positivity))

/-- If `μ` is supported on `[m₀, ∞)` with `0 < m₀`, then `0 < tailQuantile μ t` for all `t > 1`. -/
theorem tailQuantile_pos_of_measure_Iio_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m₀ : ℝ} (hm₀_pos : 0 < m₀) (hm₀ : μ (Iio m₀) = 0) {t : ℝ} (ht : 1 < t) :
    0 < tailQuantile μ t :=
  hm₀_pos.trans_le (tailQuantile_ge_of_measure_Iio_eq_zero hm₀ ht)

/-- Probability integral transform: if `cdf μ` is continuous, `cdf μ` pushes `μ` forward to
`uniformMeasure 0 1`. -/
theorem map_cdf_eq_uniformMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) :
    Measure.map (cdf μ) μ = uniformMeasure 0 1 := by
  let _ : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  rw [Measure.cdf_map_eq_volume_restrict μ, uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one,
    inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- For any probability measure `μ` with continuous CDF, `μ`-almost every `x` satisfies
`cdf μ x ∈ (0, 1)` and `tailQuantile μ ((1 - cdf μ x)⁻¹) = x`. -/
theorem ae_cdf_mem_Ioo_and_tailQuantile_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) :
    ∀ᵐ x ∂μ, cdf μ x ∈ Ioo (0 : ℝ) 1 ∧ tailQuantile μ ((1 - cdf μ x)⁻¹) = x := by
  have hunif_Ioo : ∀ᵐ u ∂uniformMeasure 0 1, u ∈ Ioo (0 : ℝ) 1 := by
    have hne1 : ∀ᵐ u ∂uniformMeasure 0 1, u ≠ (1 : ℝ) := by
      rw [ae_iff, show {u : ℝ | ¬ u ≠ 1} = {(1 : ℝ)} by ext u; simp,
        uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
      exact measure_mono_null inter_subset_left (measure_singleton 1)
    filter_upwards [ae_mem_Ioc_uniformMeasure (a := 0) (b := 1), hne1] with u hu hne
      using ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩
  have hcdf_Ioo : ∀ᵐ x ∂μ, cdf μ x ∈ Ioo (0 : ℝ) 1 := by
    rw [← map_cdf_eq_uniformMeasure μ hcont] at hunif_Ioo
    exact (ae_map_iff (monotone_cdf μ).measurable.aemeasurable measurableSet_Ioo).mp hunif_Ioo
  filter_upwards [hcdf_Ioo, Measure.quantile_cdf_ae μ] with x hx hqx
  refine ⟨hx, ?_⟩
  rw [tailQuantile_def, one_div, inv_inv, sub_sub_cancel]
  exact hqx

/-- Regular-variation inversion: if `survivalFun μ` is regularly varying at `+∞` with index
`-(1 / γ)` (`γ > 0`), then `tailQuantile μ` is regularly varying at `+∞` with index `γ`. -/
theorem isRegularlyVarying_tailQuantile {μ : Measure ℝ}
    {γ : ℝ} (hγ : 0 < γ) (hrv : Asymptotics.IsRegularlyVarying (survivalFun μ) (-(1 / γ))) :
    Asymptotics.IsRegularlyVarying (tailQuantile μ) γ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hrv.eventually_pos
  have hsurv_pos : ∀ x : ℝ, 0 < survivalFun μ x := fun x ↦
    (hT (max x T) (le_max_right x T)).trans_le (antitone_survivalFun μ (le_max_left x T))
  let g : ℝ → ℝ := fun x ↦ (survivalFun μ x)⁻¹
  have hg_rv : Asymptotics.IsRegularlyVarying g (1 / γ) := by
    simpa only [g, neg_neg] using hrv.inv
  have hg_meas : Measurable g := (measurable_survivalFun μ).inv
  have hg_mono : Monotone g := fun x y hxy ↦
    inv_anti₀ (hsurv_pos y) (antitone_survivalFun μ hxy)
  have hα : 0 < 1 / γ := one_div_pos.mpr hγ
  have hinv := hg_rv.isAsymptoticInverseAtTop_generalizedInverse hα (hg_mono.monotoneOn (Ioi 0))
  have hgi_rv : Asymptotics.IsRegularlyVarying (Asymptotics.generalizedInverse g) γ := by
    simpa only [one_div_one_div] using
      hg_rv.isRegularlyVarying_of_comp_isEquivalent_id hg_meas hα hinv
  refine hgi_rv.congr ?_
  filter_upwards [eventually_gt_atTop (max 1 (g 1))] with t ht
  have ht1 : 1 < t := (le_max_left 1 (g 1)).trans_lt ht
  have htg1 : g 1 < t := (le_max_right 1 (g 1)).trans_lt ht
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  rw [Asymptotics.generalizedInverse_def, tailQuantile_def, Measure.quantile_def]
  congr 1; ext x
  simp only [mem_ofPred_eq]
  have hiff : t ≤ g x ↔ 1 - 1 / t ≤ cdf μ x := by
    dsimp [g]
    rw [le_inv_comm₀ ht_pos (hsurv_pos x), inv_eq_one_div, survivalFun_def]
    constructor <;> intro h <;> linarith
  exact ⟨fun ⟨_, htx⟩ ↦ hiff.mp htx, fun hcdf ↦ ⟨lt_of_not_ge fun hx0 ↦
    not_le_of_gt htg1 ((hiff.mpr hcdf).trans (hg_mono (hx0.trans zero_le_one))), hiff.mpr hcdf⟩⟩

/-! ### 2. Karamata Representations of the Tail Quantile Function -/

/-- Logarithmic Karamata representation of `tailQuantile μ` on `(1, ∞)`: `a(t) → A`, `b(t) → 0`,
`|a(x) - A|` and `|b(x)|` are bounded on `[1, ∞)`, and
`tailQuantile μ t = t ^ γ * exp (a t + ∫ u in 1..t, b u / u)` for all `t > 1`. -/
def IsLogKaramataTailQuantile (μ : Measure ℝ) (γ : ℝ) (a b : ℝ → ℝ) (A : ℝ) : Prop :=
  0 < γ ∧ Measurable b ∧ BddAbove ((fun x ↦ |a x - A|) '' Ici 1) ∧
    BddAbove ((fun x ↦ |b x|) '' Ici 1) ∧ Tendsto a atTop (𝓝 A) ∧ Tendsto b atTop (𝓝 0) ∧
    ∀ t > 1, tailQuantile μ t = t ^ γ * Real.exp (a t + ∫ u in (1 : ℝ)..t, b u / u)

@[simp, grind =]
lemma isLogKaramataTailQuantile_iff {μ : Measure ℝ} {γ : ℝ} {a b : ℝ → ℝ} {A : ℝ} :
    IsLogKaramataTailQuantile μ γ a b A ↔
      0 < γ ∧ Measurable b ∧ BddAbove ((fun x ↦ |a x - A|) '' Ici 1) ∧
        BddAbove ((fun x ↦ |b x|) '' Ici 1) ∧ Tendsto a atTop (𝓝 A) ∧ Tendsto b atTop (𝓝 0) ∧
        ∀ t > 1, tailQuantile μ t = t ^ γ * Real.exp (a t + ∫ u in (1 : ℝ)..t, b u / u) :=
  Iff.rfl

/-- Interval integrability of `u ↦ b u / u` on `[t₁, t₂] ⊆ [t₀, ∞)` when `|b|` is bounded above on
`[t₀, ∞)` and `0 < t₀`. -/
theorem intervalIntegrable_div_of_bddAbove {b : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hmeas : Measurable b) (hbdd : BddAbove ((fun x ↦ |b x|) '' Ici t₀))
    {t₁ t₂ : ℝ} (ht₁ : t₀ ≤ t₁) (ht₂ : t₀ ≤ t₂) :
    IntervalIntegrable (fun u ↦ b u / u) volume t₁ t₂ := by
  obtain ⟨M, hM⟩ := hbdd
  refine intervalIntegrable_iff.mpr (IntegrableOn.mono_set ?_ uIoc_subset_uIcc)
  refine (integrableOn_const (C := max M 0 / t₀) (hs := measure_Icc_lt_top.ne)).mono'
    (hmeas.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu_ge : t₀ ≤ u := (le_min ht₁ ht₂).trans hu.1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht₀.trans_le hu_ge)]
  exact div_le_div₀ (le_max_right M 0)
    ((hM (mem_image_of_mem _ hu_ge)).trans (le_max_left M 0)) ht₀ hu_ge

/-- Every Borel probability measure `μ` supported on `[m₀, ∞)` (`m₀ > 0`) whose survival function
is regularly varying with index `-(1 / γ)` (`γ > 0`) admits a logarithmic Karamata representation
of `tailQuantile μ` on `(1, ∞)`. -/
theorem exists_isLogKaramataTailQuantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ : 0 < γ) (hm₀ : ∃ m₀ > 0, μ (Iio m₀) = 0)
    (hrv : Asymptotics.IsRegularlyVarying (survivalFun μ) (-(1 / γ))) :
    ∃ (a b : ℝ → ℝ) (A : ℝ), IsLogKaramataTailQuantile μ γ a b A := by
  rcases hm₀ with ⟨m₀, hm₀_pos, hm₀_null⟩
  have hQ_rv := isRegularlyVarying_tailQuantile hγ hrv
  let L : ℝ → ℝ := fun t ↦ t ^ (-γ) * tailQuantile μ t
  have hL_sv : Asymptotics.IsSlowlyVarying L :=
    Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hQ_rv
  have hL_meas : Measurable L := (measurable_id.pow_const (-γ)).mul (measurable_tailQuantile μ)
  obtain ⟨c, ε, x₀, c₀, hK⟩ := hL_sv.hasKaramataRepresentation hL_meas
  rcases Asymptotics.isKaramataRepresentation_iff.mp hK with
    ⟨hx₀, hc₀, hc_lim, hε_meas, hε_bdd, hε_lim, hL_eq⟩
  have hlogc_lim : Tendsto (fun t ↦ Real.log (c t)) atTop (𝓝 (Real.log c₀)) :=
    (Real.continuousAt_log hc₀.ne').tendsto.comp hc_lim
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hc_lim.eventually (Ioi_mem_nhds (half_lt_self hc₀)))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlogc_lim 1 zero_lt_one).mono fun t ht ↦ by
      rw [Real.dist_eq] at ht; exact ht.le)
  set t₁ : ℝ := max (max 2 x₀) (max T₁ T₂)
  have ht₁_ge2 : 2 ≤ t₁ := (le_max_left 2 x₀).trans (le_max_left _ _)
  have ht₁_gex₀ : x₀ ≤ t₁ := (le_max_right 2 x₀).trans (le_max_left _ _)
  have ht₁_geT₁ : T₁ ≤ t₁ := (le_max_left T₁ T₂).trans (le_max_right _ _)
  have ht₁_geT₂ : T₂ ≤ t₁ := (le_max_right T₁ T₂).trans (le_max_right _ _)
  set I₀ : ℝ := ∫ u in x₀..t₁, ε u / u
  let A : ℝ := Real.log c₀ + I₀
  let b : ℝ → ℝ := (Ioi t₁).indicator ε
  let a : ℝ → ℝ := fun t ↦
    if t ≤ 1 then A else if t < t₁ then Real.log (L t) else Real.log (c t) + I₀
  have hb_meas : Measurable b := hε_meas.indicator measurableSet_Ioi
  have ⟨Mε, hMε⟩ := hε_bdd
  have hb_bdd : BddAbove ((fun x ↦ |b x|) '' Ici 1) := ⟨max Mε 0, by
    rintro _ ⟨x, _, rfl⟩
    dsimp [b]; by_cases hx : x ∈ Ioi t₁
    · rw [indicator_of_mem hx]
      exact (hMε (mem_image_of_mem _ (ht₁_gex₀.trans hx.le))).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx, abs_zero]; exact le_max_right _ _⟩
  have ha_bdd : BddAbove ((fun x ↦ |a x - A|) '' Ici 1) := by
    let B_mid : ℝ := max (|Real.log (t₁ ^ (-γ) * m₀) - A|) (|Real.log (tailQuantile μ t₁) - A|)
    refine ⟨max 1 B_mid, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    dsimp [a]; split_ifs with hle1 hlt1
    · rw [sub_self, abs_zero]; exact zero_le_one.trans (le_max_left _ _)
    · push Not at hle1
      have hx_pos : 0 < x := zero_lt_one.trans hle1
      have hQ_lo : m₀ ≤ tailQuantile μ x := tailQuantile_ge_of_measure_Iio_eq_zero hm₀_null hle1
      have hQ_hi : tailQuantile μ x ≤ tailQuantile μ t₁ :=
        monotoneOn_tailQuantile μ hle1 (one_lt_two.trans_le ht₁_ge2) hlt1.le
      have hpow_lo : t₁ ^ (-γ) ≤ x ^ (-γ) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg hx_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos γ)
          (Real.rpow_le_rpow hx_pos.le hlt1.le hγ.le)
      have hpow_hi : x ^ (-γ) ≤ 1 := by
        rw [Real.rpow_neg hx_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hle1.le hγ.le)
      have hL_lo : t₁ ^ (-γ) * m₀ ≤ L x :=
        mul_le_mul hpow_lo hQ_lo hm₀_pos.le (Real.rpow_pos_of_pos hx_pos (-γ)).le
      have hL_hi : L x ≤ tailQuantile μ t₁ :=
        (mul_le_mul hpow_hi hQ_hi (hm₀_pos.le.trans hQ_lo) zero_le_one).trans_eq (one_mul _)
      have hlog_lo : Real.log (t₁ ^ (-γ) * m₀) ≤ Real.log (L x) :=
        Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hm₀_pos) hL_lo
      have hlog_hi : Real.log (L x) ≤ Real.log (tailQuantile μ t₁) :=
        Real.log_le_log ((mul_pos (Real.rpow_pos_of_pos (by linarith) _) hm₀_pos).trans_le hL_lo)
          hL_hi
      have hB1 : |Real.log (t₁ ^ (-γ) * m₀) - A| ≤ B_mid := le_max_left _ _
      have hB2 : |Real.log (tailQuantile μ t₁) - A| ≤ B_mid := le_max_right _ _
      have habs : |Real.log (L x) - A| ≤ B_mid := abs_le.mpr
        ⟨by linarith [neg_abs_le (Real.log (t₁ ^ (-γ) * m₀) - A)],
         by linarith [le_abs_self (Real.log (tailQuantile μ t₁) - A)]⟩
      exact habs.trans (le_max_right _ _)
    · push Not at hlt1
      have h := hT₂ x (ht₁_geT₂.trans hlt1)
      have heq : Real.log (c x) + I₀ - A = Real.log (c x) - Real.log c₀ := by dsimp [A]; ring
      rw [heq]; exact h.trans (le_max_left _ _)
  have ha_lim : Tendsto a atTop (𝓝 A) := by
    refine (hlogc_lim.add_const I₀).congr' ?_
    filter_upwards [eventually_ge_atTop t₁] with t ht
    dsimp [a]; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hb_lim : Tendsto b atTop (𝓝 0) :=
    hε_lim.congr' (by filter_upwards [eventually_gt_atTop t₁] with t ht
                      exact (indicator_of_mem ht ε).symm)
  refine ⟨a, b, A, hγ, hb_meas, ha_bdd, hb_bdd, ha_lim, hb_lim, fun t ht1 ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  rcases lt_or_ge t t₁ with hlt | hge
  · have hint0 : ∫ u in (1 : ℝ)..t, b u / u = 0 := by
      rw [intervalIntegral.integral_of_le ht1.le]
      have hzero : ∀ u ∈ Ioc (1 : ℝ) t, b u / u = 0 := fun u hu ↦ by
        have hnot : u ∉ Ioi t₁ := not_lt.mpr (hu.2.trans hlt.le)
        dsimp [b]; rw [indicator_of_notMem hnot, zero_div]
      rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
    have hL_pos : 0 < L t := mul_pos (Real.rpow_pos_of_pos ht_pos _)
      (tailQuantile_pos_of_measure_Iio_eq_zero hm₀_pos hm₀_null ht1)
    dsimp [a]
    rw [ite_eq_right (not_le.mpr ht1), ite_eq_left hlt, hint0, add_zero, Real.exp_log hL_pos]
    dsimp [L]; rw [← mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  · have hint_split : ∫ u in (1 : ℝ)..t, b u / u = ∫ u in t₁..t, ε u / u := by
      have h1 : IntervalIntegrable (fun u ↦ b u / u) volume 1 t₁ :=
        intervalIntegrable_div_of_bddAbove zero_lt_one hb_meas hb_bdd le_rfl (by linarith)
      have h2 : IntervalIntegrable (fun u ↦ b u / u) volume t₁ t :=
        intervalIntegrable_div_of_bddAbove zero_lt_one hb_meas hb_bdd (by linarith) (by linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hleft : ∫ u in (1 : ℝ)..t₁, b u / u = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hzero : ∀ u ∈ Ioc (1 : ℝ) t₁, b u / u = 0 := fun u hu ↦ by
          have hnot : u ∉ Ioi t₁ := not_lt.mpr hu.2
          dsimp [b]; rw [indicator_of_notMem hnot, zero_div]
        rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
      have hright : ∫ u in t₁..t, b u / u = ∫ u in t₁..t, ε u / u := by
        rw [intervalIntegral.integral_of_le hge, intervalIntegral.integral_of_le hge]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        dsimp [b]; rw [indicator_of_mem hu.1]
      rw [hleft, zero_add, hright]
    have hadj : I₀ + ∫ u in t₁..t, ε u / u = ∫ u in x₀..t, ε u / u :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_div_of_bddAbove hx₀ hε_meas hε_bdd le_rfl ht₁_gex₀)
        (intervalIntegrable_div_of_bddAbove hx₀ hε_meas hε_bdd ht₁_gex₀ (ht₁_gex₀.trans hge))
    have hct_pos : 0 < c t := (half_pos hc₀).trans (hT₁ t (ht₁_geT₁.trans hge))
    dsimp [a]
    rw [ite_eq_right (not_le.mpr ht1), ite_eq_right (not_lt.mpr hge), hint_split, add_assoc, hadj,
      Real.exp_add, Real.exp_log hct_pos, ← hL_eq t (ht₁_gex₀.trans hge)]
    dsimp [L]; rw [← mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Standardized (constant-prefactor) Karamata representation of `tailQuantile μ` on `[t₀, ∞)`:
`tailQuantile μ t = A * t ^ γ * exp (∫ u in t₀..t, b u / u)` with `A > 0`, `t₀ > 0`, `b(u) → 0`. -/
def IsStandardKaramataTailQuantile (μ : Measure ℝ) (γ : ℝ) (b : ℝ → ℝ) (A t₀ : ℝ) : Prop :=
  0 < γ ∧ 0 < A ∧ 0 < t₀ ∧ Measurable b ∧ BddAbove ((fun x ↦ |b x|) '' Ici t₀) ∧
    Tendsto b atTop (𝓝 0) ∧
    ∀ t ≥ t₀, tailQuantile μ t = A * t ^ γ * Real.exp (∫ u in t₀..t, b u / u)

@[simp, grind =]
lemma isStandardKaramataTailQuantile_iff {μ : Measure ℝ} {γ : ℝ} {b : ℝ → ℝ} {A t₀ : ℝ} :
    IsStandardKaramataTailQuantile μ γ b A t₀ ↔
      0 < γ ∧ 0 < A ∧ 0 < t₀ ∧ Measurable b ∧ BddAbove ((fun x ↦ |b x|) '' Ici t₀) ∧
        Tendsto b atTop (𝓝 0) ∧
        ∀ t ≥ t₀, tailQuantile μ t = A * t ^ γ * Real.exp (∫ u in t₀..t, b u / u) :=
  Iff.rfl

/-- Second-order von Mises condition on `(1, ∞)` (Boucheron–Thomas standardized Karamata form):
`tailQuantile μ t = A * t ^ γ * exp (∫ u in 1..t, b u / u)` for `t > 1` with `|b x| ≤ C * t ^ ρ`
for `1 ≤ t ≤ x`, `A > 0`, `C > 0`, and `ρ < 0`. -/
def IsVonMisesTailQuantile (μ : Measure ℝ) (γ : ℝ) (b : ℝ → ℝ) (A C ρ : ℝ) : Prop :=
  0 < γ ∧ 0 < A ∧ 0 < C ∧ ρ < 0 ∧ Measurable b ∧
    (∀ t ≥ 1, ∀ x ≥ t, |b x| ≤ C * t ^ ρ) ∧
    ∀ t > 1, tailQuantile μ t = A * t ^ γ * Real.exp (∫ u in (1 : ℝ)..t, b u / u)

@[simp, grind =]
lemma isVonMisesTailQuantile_iff {μ : Measure ℝ} {γ : ℝ} {b : ℝ → ℝ} {A C ρ : ℝ} :
    IsVonMisesTailQuantile μ γ b A C ρ ↔
      0 < γ ∧ 0 < A ∧ 0 < C ∧ ρ < 0 ∧ Measurable b ∧
        (∀ t ≥ 1, ∀ x ≥ t, |b x| ≤ C * t ^ ρ) ∧
        ∀ t > 1, tailQuantile μ t = A * t ^ γ * Real.exp (∫ u in (1 : ℝ)..t, b u / u) :=
  Iff.rfl

/-- Every `IsVonMisesTailQuantile` satisfies `IsStandardKaramataTailQuantile` on `[t₀, ∞)` for any
`t₀ > 1`. -/
theorem IsVonMisesTailQuantile.isStandardKaramataTailQuantile
    {μ : Measure ℝ} {γ : ℝ} {b : ℝ → ℝ} {A C ρ t₀ : ℝ}
    (hvm : IsVonMisesTailQuantile μ γ b A C ρ) (ht₀ : 1 < t₀) :
    IsStandardKaramataTailQuantile μ γ b (A * Real.exp (∫ u in (1 : ℝ)..t₀, b u / u)) t₀ := by
  rcases hvm with ⟨hγ, hA, hC, hρ, hb_meas, hb_bound, hrep⟩
  have hbdd1 : BddAbove ((fun x ↦ |b x|) '' Ici 1) := ⟨C, by
    rintro _ ⟨x, hx, rfl⟩; simpa using hb_bound 1 le_rfl x hx⟩
  have hC0 : Tendsto (fun t : ℝ ↦ C * t ^ ρ) atTop (𝓝 0) := by
    have hneg := (tendsto_rpow_neg_atTop (neg_pos.mpr hρ)).const_mul C
    simpa only [neg_neg, mul_zero] using hneg
  have hlim : Tendsto b atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          rw [Real.norm_eq_abs]; exact hb_bound t ht t le_rfl) hC0
  refine ⟨hγ, mul_pos hA (Real.exp_pos _), zero_lt_one.trans ht₀, hb_meas,
    hbdd1.mono (image_mono (Ici_subset_Ici.mpr ht₀.le)), hlim, fun t ht ↦ ?_⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_div_of_bddAbove zero_lt_one hb_meas hbdd1 le_rfl ht₀.le)
    (intervalIntegrable_div_of_bddAbove zero_lt_one hb_meas hbdd1 ht₀.le (ht₀.le.trans ht))
  rw [hrep t (ht₀.trans_le ht), ← hadj, Real.exp_add]; ring

/-- Every `IsVonMisesTailQuantile` yields `IsLogKaramataTailQuantile` with constant prefactor
`fun _ ↦ log A`. -/
theorem IsVonMisesTailQuantile.isLogKaramataTailQuantile
    {μ : Measure ℝ} {γ : ℝ} {b : ℝ → ℝ} {A C ρ : ℝ}
    (hvm : IsVonMisesTailQuantile μ γ b A C ρ) :
    IsLogKaramataTailQuantile μ γ (fun _ ↦ Real.log A) b (Real.log A) := by
  have hstd := hvm.isStandardKaramataTailQuantile one_lt_two
  rcases hvm with ⟨hγ, hA, _, _, hb_meas, hb_bound, hrep⟩
  have hbdd1 : BddAbove ((fun x ↦ |b x|) '' Ici 1) := ⟨C, by
    rintro _ ⟨x, hx, rfl⟩; simpa using hb_bound 1 le_rfl x hx⟩
  refine ⟨hγ, hb_meas, ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩, hbdd1, tendsto_const_nhds,
    hstd.2.2.2.2.2.1, fun t ht ↦ ?_⟩
  rw [hrep t ht, Real.exp_add, Real.exp_log hA]; ring

/-! ### 3. Running-Supremum Envelopes and Hill Bias Profile -/

/-- Tail supremum envelope `ā(t) = sup_{x ≥ max(1, t)} |a(x) - A|` of a Karamata log-prefactor. -/
noncomputable def karamataSupA (a : ℝ → ℝ) (A t : ℝ) : ℝ :=
  sSup ((fun x ↦ |a x - A|) '' Ici (max 1 t))

lemma karamataSupA_def (a : ℝ → ℝ) (A t : ℝ) :
    karamataSupA a A t = sSup ((fun x ↦ |a x - A|) '' Ici (max 1 t)) := by
  rfl

/-- Tail supremum envelope `b̄(t) = sup_{x ≥ max(1, t)} |b(x)|` of a Karamata integrand. -/
noncomputable def karamataSupB (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun x ↦ |b x|) '' Ici (max 1 t))

lemma karamataSupB_def (b : ℝ → ℝ) (t : ℝ) :
    karamataSupB b t = sSup ((fun x ↦ |b x|) '' Ici (max 1 t)) := by
  rfl

/-- Constant log-prefactors have identically zero `karamataSupA`. -/
@[simp]
theorem karamataSupA_const (A t : ℝ) : karamataSupA (fun _ ↦ A) A t = 0 := by
  have himg : ((fun _ : ℝ ↦ |A - A|) '' Ici (max 1 t)) = {(0 : ℝ)} := by
    ext y; simp [nonempty_Ici]
  rw [karamataSupA_def, himg, csSup_singleton]

/-- Note `karamataSupB b t = karamataSupA b 0 t`. -/
theorem karamataSupB_eq_karamataSupA_zero (b : ℝ → ℝ) (t : ℝ) :
    karamataSupB b t = karamataSupA b 0 t := by
  simp [karamataSupB_def, karamataSupA_def]

/-- Nonnegativity of `karamataSupA`. -/
theorem karamataSupA_nonneg {a : ℝ → ℝ} {A : ℝ}
    (hbdd : BddAbove ((fun x ↦ |a x - A|) '' Ici 1)) (t : ℝ) :
    0 ≤ karamataSupA a A t := by
  have hmem : |a (max 1 t) - A| ∈ (fun x ↦ |a x - A|) '' Ici (max 1 t) :=
    mem_image_of_mem _ le_rfl
  exact (abs_nonneg _).trans
    (le_csSup (hbdd.mono (image_mono (Ici_subset_Ici.mpr (le_max_left 1 t)))) hmem)

/-- Nonnegativity of `karamataSupB`. -/
theorem karamataSupB_nonneg {b : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |b x|) '' Ici 1)) (t : ℝ) :
    0 ≤ karamataSupB b t := by
  rw [karamataSupB_eq_karamataSupA_zero]
  exact karamataSupA_nonneg (by simpa using hbdd) t

/-- Pointwise bound `|a x - A| ≤ karamataSupA a A t` for `x ≥ max 1 t`. -/
theorem abs_sub_le_karamataSupA {a : ℝ → ℝ} {A : ℝ}
    (hbdd : BddAbove ((fun x ↦ |a x - A|) '' Ici 1))
    {t x : ℝ} (hx1 : 1 ≤ x) (hxt : t ≤ x) :
    |a x - A| ≤ karamataSupA a A t :=
  le_csSup (hbdd.mono (image_mono (Ici_subset_Ici.mpr (le_max_left 1 t))))
    (mem_image_of_mem _ (max_le hx1 hxt))

/-- Pointwise bound `|b x| ≤ karamataSupB b t` for `x ≥ max 1 t`. -/
theorem abs_le_karamataSupB {b : ℝ → ℝ} (hbdd : BddAbove ((fun x ↦ |b x|) '' Ici 1))
    {t x : ℝ} (hx1 : 1 ≤ x) (hxt : t ≤ x) :
    |b x| ≤ karamataSupB b t := by
  rw [karamataSupB_eq_karamataSupA_zero]
  simpa using abs_sub_le_karamataSupA (a := b) (A := 0) (by simpa using hbdd) hx1 hxt

/-- Antitonicity of `karamataSupA a A`. -/
theorem antitone_karamataSupA {a : ℝ → ℝ} {A : ℝ}
    (hbdd : BddAbove ((fun x ↦ |a x - A|) '' Ici 1)) :
    Antitone (karamataSupA a A) := fun t₁ t₂ (hle : t₁ ≤ t₂) ↦
  csSup_le_csSup (hbdd.mono (image_mono (Ici_subset_Ici.mpr (le_max_left 1 t₁))))
    (nonempty_Ici.image _) (image_mono (Ici_subset_Ici.mpr (max_le_max_left 1 hle)))

/-- Antitonicity of `karamataSupB b`. -/
theorem antitone_karamataSupB {b : ℝ → ℝ} (hbdd : BddAbove ((fun x ↦ |b x|) '' Ici 1)) :
    Antitone (karamataSupB b) := fun t₁ t₂ hle ↦ by
  rw [karamataSupB_eq_karamataSupA_zero b t₁, karamataSupB_eq_karamataSupA_zero b t₂]
  exact antitone_karamataSupA (by simpa using hbdd) hle

/-- Convergence `karamataSupA a A t → 0` as `t → ∞` whenever `a(t) → A`. -/
theorem tendsto_karamataSupA_atTop_zero {a : ℝ → ℝ} {A : ℝ}
    (hbdd : BddAbove ((fun x ↦ |a x - A|) '' Ici 1)) (hlim : Tendsto a atTop (𝓝 A)) :
    Tendsto (karamataSupA a A) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))
  refine ⟨max 1 T, fun t ht ↦ ?_⟩
  have hle : karamataSupA a A t ≤ ε / 2 := csSup_le (nonempty_Ici.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    have hxT : T ≤ x := ((le_max_right 1 T).trans ht).trans ((le_max_right 1 t).trans hx)
    exact (by simpa [Real.dist_eq] using hT x hxT : |a x - A| < ε / 2).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (karamataSupA_nonneg hbdd t)]
  linarith

/-- Convergence `karamataSupB b t → 0` as `t → ∞` whenever `b(t) → 0`. -/
theorem tendsto_karamataSupB_atTop_zero {b : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |b x|) '' Ici 1)) (hlim : Tendsto b atTop (𝓝 0)) :
    Tendsto (karamataSupB b) atTop (𝓝 0) := by
  have : karamataSupB b = karamataSupA b 0 := funext (karamataSupB_eq_karamataSupA_zero b)
  rw [this]; exact tendsto_karamataSupA_atTop_zero (by simpa using hbdd) hlim

/-- Under `IsVonMisesTailQuantile μ γ b A C ρ`, `karamataSupB b t ≤ C * t ^ ρ` for all `t > 0`. -/
theorem IsVonMisesTailQuantile.karamataSupB_le {μ : Measure ℝ} {γ : ℝ} {b : ℝ → ℝ} {A C ρ : ℝ}
    (hvm : IsVonMisesTailQuantile μ γ b A C ρ) {t : ℝ} (ht : 0 < t) :
    karamataSupB b t ≤ C * t ^ ρ := by
  rcases hvm with ⟨_, _, hC, hρ, _, hb_bound, _⟩
  refine csSup_le (nonempty_Ici.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [max_eq_right ht1] at hx; exact hb_bound t ht1 x hx
  · rw [max_eq_left ht1.le] at hx
    have h1 : |b x| ≤ C := by simpa using hb_bound 1 le_rfl x hx
    have hpow : 1 ≤ t ^ ρ := by
      rw [show ρ = -(-ρ) by ring, Real.rpow_neg ht.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos ht (-ρ))).mpr
        (Real.rpow_le_one ht.le ht1.le (neg_nonneg.mpr hρ.le))
    exact h1.trans (le_mul_of_one_le_right hC.le hpow)

/-- Explicit Hill bias upper-bound profile `B(k, n, δ)` combining running Karamata suprema. -/
noncomputable def hillBiasB (a b : ℝ → ℝ) (A : ℝ) (k n : ℕ) (δ : ℝ) : ℝ :=
  let s := (n : ℝ) / (((k : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2)))
  2 * karamataSupA a A s + (1 + subGammaUpperV 1 (δ / 2)) * karamataSupB b s

lemma hillBiasB_def (a b : ℝ → ℝ) (A : ℝ) (k n : ℕ) (δ : ℝ) :
    hillBiasB a b A k n δ =
      2 * karamataSupA a A ((n : ℝ) / (((k : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2)))) +
        (1 + subGammaUpperV 1 (δ / 2)) *
          karamataSupB b ((n : ℝ) / (((k : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2)))) := by
  rfl

/-- Whenever `a(t) → A` and `b(t) → 0` are bounded on `[1, ∞)`, `hillBiasB a b A` satisfies
`IsBiasProfile`. -/
theorem isBiasProfile_hillBiasB {a b : ℝ → ℝ} {A : ℝ}
    (ha_bdd : BddAbove ((fun x ↦ |a x - A|) '' Ici 1))
    (hb_bdd : BddAbove ((fun x ↦ |b x|) '' Ici 1))
    (ha_lim : Tendsto a atTop (𝓝 A)) (hb_lim : Tendsto b atTop (𝓝 0)) :
    IsBiasProfile (hillBiasB a b A) := by
  refine isBiasProfile_iff.mpr fun δ hδ ↦ ?_
  have hδ2 : δ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hδ.1, by linarith [hδ.2]⟩
  have hR_pos : 0 < 1 + orderStatDevR 1 (δ / 2) := by
    linarith [orderStatDevR_nonneg (k := 1) hδ2.1 hδ2.2.le]
  have hV_nn : 0 ≤ 1 + subGammaUpperV 1 (δ / 2) := by
    linarith [subGammaUpperV_nonneg (k := 1) hδ2.1 (by linarith [hδ2.2])]
  refine ⟨fun k n ↦ ?_, fun n k₁ k₂ _ hle ↦ ?_, fun ε hε ↦ ?_⟩
  · rw [hillBiasB_def]
    exact add_nonneg (mul_nonneg zero_le_two (karamataSupA_nonneg ha_bdd _))
      (mul_nonneg hV_nn (karamataSupB_nonneg hb_bdd _))
  · rw [hillBiasB_def, hillBiasB_def]
    have hk_le : ((k₁ : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2)) ≤
        ((k₂ : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hle 1) hR_pos.le
    have hs_anti : (n : ℝ) / (((k₂ : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2))) ≤
        (n : ℝ) / (((k₁ : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2))) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hk_le
    exact add_le_add
      (mul_le_mul_of_nonneg_left (antitone_karamataSupA ha_bdd hs_anti) zero_le_two)
      (mul_le_mul_of_nonneg_left (antitone_karamataSupB hb_bdd hs_anti) hV_nn)
  · have htend : Tendsto (fun s ↦ 2 * karamataSupA a A s +
        (1 + subGammaUpperV 1 (δ / 2)) * karamataSupB b s) atTop (𝓝 0) := by
      simpa using ((tendsto_karamataSupA_atTop_zero ha_bdd ha_lim).const_mul 2).add
        ((tendsto_karamataSupB_atTop_zero hb_bdd hb_lim).const_mul _)
    obtain ⟨S, hS⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
    set S' : ℝ := max 1 S
    have hS'_pos : 0 < S' := zero_lt_one.trans_le (le_max_left 1 S)
    refine ⟨1 / (2 * (1 + orderStatDevR 1 (δ / 2)) * S'), by positivity,
      fun k n hk1 hn0 hkn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    have hs_ge : S ≤ (n : ℝ) / (((k : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2))) := by
      have h1 : S' * (((k : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2))) ≤ (n : ℝ) := by
        have hlt := (div_lt_div_iff₀ hn_pos (by positivity)).mp hkn
        nlinarith [mul_pos hR_pos hS'_pos]
      exact (le_max_right 1 S).trans ((le_div_iff₀ (by positivity)).mpr h1)
    exact hS _ hs_ge

end Papers.arxiv_2505_22371
