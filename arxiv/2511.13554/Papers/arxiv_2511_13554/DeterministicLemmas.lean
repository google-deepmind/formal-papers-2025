module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2511_13554.KernelsBase
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# $L^1$ Translation Continuity Modulus and Hawkes Increment Decomposition

This file develops the $L^1$ translation continuity modulus (`lemma:translation_continuous_L1`)
and the exact Hawkes integrated-intensity Fubini identity and increment decomposition from
Subsection 2.1 of Abi Jaber, Attal, and Sotnikov (`arXiv:2511.13554`),
under standard Lean axioms:

1. **$L^1$ translation continuity modulus** (`l1TranslationModulus`, `le_l1TranslationModulus`,
   `tendsto_l1TranslationModulus_nhdsGT_zero`, `tendsto_integral_abs_translate_sub_div_atTop`):
   uniform vanishing of $\sup_{0 \le \eta \le \delta} \int_0^{T-\eta} |K(s+\eta) - K(s)|\,ds$ as
   $\delta \to 0^+$.
2. **Hawkes integrated-intensity Fubini identity and increment decomposition**
   (`setIntegral_hawkes_intensity_eq_volterra`, `setIntegral_hawkes_intensity_Ioc_eq_volterra`,
   `hawkesIncrementG`, `volterra_increment_eq_hawkesIncrementG_add`,
   `volterra_increment_eq_hawkesIncrementG_add_stieltjes`,
   `not_volterra_increment_eq_hawkesIncrementG_add_sub_right`).

## Main declarations

* `Papers.arxiv_2511_13554.l1TranslationModulus`,
  `Papers.arxiv_2511_13554.le_l1TranslationModulus`,
  `Papers.arxiv_2511_13554.tendsto_l1TranslationModulus_nhdsGT_zero`,
  `Papers.arxiv_2511_13554.tendsto_integral_abs_translate_sub_div_atTop`
* `Papers.arxiv_2511_13554.setIntegral_hawkes_intensity_eq_volterra`,
  `Papers.arxiv_2511_13554.setIntegral_hawkes_intensity_Ioc_eq_volterra`,
  `Papers.arxiv_2511_13554.hawkesIncrementG`,
  `Papers.arxiv_2511_13554.volterra_increment_eq_hawkesIncrementG_add`,
  `Papers.arxiv_2511_13554.volterra_increment_eq_hawkesIncrementG_add_stieltjes`,
  `Papers.arxiv_2511_13554.not_volterra_increment_eq_hawkesIncrementG_add_sub_right`

## Source correspondence

* Subsection 2.1 (`main.tex` L228–251, Equation (2.1),
  Equation (2.2), and `main.tex` L1286–1290):
  `setIntegral_hawkes_intensity_eq_volterra`, `setIntegral_hawkes_intensity_Ioc_eq_volterra`,
  `hawkesIncrementG`, `volterra_increment_eq_hawkesIncrementG_add`,
  `volterra_increment_eq_hawkesIncrementG_add_stieltjes`.
* Lemma 5.9 (`main.tex` L1306–1323):
  `l1TranslationModulus`, `le_l1TranslationModulus`, `tendsto_l1TranslationModulus_nhdsGT_zero`,
  `tendsto_integral_abs_translate_sub_div_atTop`.

## Formalization notes

* In `arXiv:2511.13554v1` (`main.tex` L234 and Equation (2.2) at L250), the
  motivational increment display writes $\int_s^t K(t-r)(N_t - N_r)\,dr$ in the decomposition of
  $\Lambda_t - \Lambda_s - G_s(t)$. Under the standing assumptions $0 < T$,
  $g_0, K \in L^1([0, T], \mathbb{R}_+)$, and a unit-jump counting trajectory $N$ on $(0, T]$ with
  $N_0 = 0$, the exact integrand factor is $(N_r - N_s)$ (equivalently, the Stieltjes integral
  $\int_{(s, t]} (\int_r^t K(u-r)\,du)\,dN_r$, whose left-endpoint approximation $r \approx s$
  still yields $k_0^n \widehat{N}_{i,i+1}^n$, leaving Algorithm 1 and all subsequent results
  unaffected). We prove the sharp identities `volterra_increment_eq_hawkesIncrementG_add` and
  `volterra_increment_eq_hawkesIncrementG_add_stieltjes`, together with the counterexample
  `not_volterra_increment_eq_hawkesIncrementG_add_sub_right`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators unitInterval

namespace Papers.arxiv_2511_13554

/-! ### 1. $L^1$ Translation Continuity Modulus -/

/-- Upper $L^1$ translation continuity modulus
$\sup_{0 \le \eta \le \delta} \int_0^{T - \eta} |K(s + \eta) - K(s)|\,ds$ on $[0, T]$. -/
@[nolint defsWithUnderscore]
def l1TranslationModulus (K : ℝ → ℝ) (T δ : ℝ) : ℝ :=
  sSup ((fun η : ℝ ↦ ∫ s in (0 : ℝ)..(T - η), |K (s + η) - K s|) '' Icc 0 δ)

theorem l1TranslationModulus_def (K : ℝ → ℝ) (T δ : ℝ) :
    l1TranslationModulus K T δ =
      sSup ((fun η : ℝ ↦ ∫ s in (0 : ℝ)..(T - η), |K (s + η) - K s|) '' Icc 0 δ) := by
  unfold l1TranslationModulus; rfl

private lemma intervalIntegral_abs_translate_sub_le_norm_indicator
    {K : ℝ → ℝ} {T : ℝ} (hK : IntegrableOn K (Icc 0 T)) {η : ℝ} (hη0 : 0 ≤ η) :
    ∫ s in (0 : ℝ)..(T - η), |K (s + η) - K s| ≤
      ∫ s : ℝ, ‖(Icc 0 T).indicator K (s - (-η)) - (Icc 0 T).indicator K (s - 0)‖ := by
  let K₀ : ℝ → ℝ := (Icc 0 T).indicator K
  have hK₀ : Integrable K₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hK
  have hdiff_int : Integrable (fun s : ℝ ↦ ‖K₀ (s - (-η)) - K₀ (s - 0)‖) volume :=
    ((hK₀.comp_sub_right (-η)).sub (hK₀.comp_sub_right 0)).norm
  have hdiff_nonneg : 0 ≤ ∫ s : ℝ, ‖K₀ (s - (-η)) - K₀ (s - 0)‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rcases lt_or_ge T η with hlt | hle
  · have hle0 : T - η ≤ 0 := by linarith
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle0]
    have hnn : 0 ≤ ∫ s in Ioc (T - η) 0, |K (s + η) - K s| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    linarith
  · have h0le : 0 ≤ T - η := sub_nonneg.mpr hle
    rw [intervalIntegral.integral_of_le h0le]
    have heq : EqOn (fun s ↦ |K (s + η) - K s|)
        (fun s ↦ ‖K₀ (s - (-η)) - K₀ (s - 0)‖) (Ioc 0 (T - η)) := fun s hs ↦ by
      have hs1 : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans (sub_le_self T hη0)⟩
      have hs2 : s + η ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [K₀, sub_neg_eq_add, sub_zero, indicator_of_mem hs1, indicator_of_mem hs2,
        Real.norm_eq_abs]
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    exact setIntegral_le_integral hdiff_int (ae_of_all _ fun _ ↦ norm_nonneg _)

lemma bddAbove_l1TranslationModulus_image {K : ℝ → ℝ} {T : ℝ}
    (hK : IntegrableOn K (Icc 0 T)) (δ : ℝ) :
    BddAbove ((fun η : ℝ ↦ ∫ s in (0 : ℝ)..(T - η), |K (s + η) - K s|) '' Icc 0 δ) := by
  let K₀ : ℝ → ℝ := (Icc 0 T).indicator K
  have hK₀ : Integrable K₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hK
  refine ⟨2 * ∫ s : ℝ, ‖K₀ s‖, ?_⟩
  rintro _ ⟨η, hη, rfl⟩
  refine (intervalIntegral_abs_translate_sub_le_norm_indicator hK hη.1).trans ?_
  have h1 : Integrable (fun s : ℝ ↦ ‖K₀ (s - (-η))‖) volume := (hK₀.comp_sub_right (-η)).norm
  have h2 : Integrable (fun s : ℝ ↦ ‖K₀ s‖) volume := hK₀.norm
  calc ∫ s : ℝ, ‖K₀ (s - (-η)) - K₀ (s - 0)‖
      ≤ ∫ s : ℝ, (‖K₀ (s - (-η))‖ + ‖K₀ s‖) :=
        integral_mono (((hK₀.comp_sub_right (-η)).sub (hK₀.comp_sub_right 0)).norm)
          (h1.add h2) fun s ↦ by simpa [sub_zero] using norm_sub_le (K₀ (s - (-η))) (K₀ s)
    _ = (∫ s : ℝ, ‖K₀ (s - (-η))‖) + ∫ s : ℝ, ‖K₀ s‖ := integral_add h1 h2
    _ = 2 * ∫ s : ℝ, ‖K₀ s‖ := by rw [integral_sub_right_eq_self (fun s ↦ ‖K₀ s‖) (-η)]; ring

/-- Pointwise bound by `l1TranslationModulus` for any shift `0 ≤ η ≤ δ`. -/
theorem le_l1TranslationModulus {K : ℝ → ℝ} {T δ η : ℝ}
    (hK : IntegrableOn K (Icc 0 T)) (hη0 : 0 ≤ η) (hηδ : η ≤ δ) :
    ∫ s in (0 : ℝ)..(T - η), |K (s + η) - K s| ≤ l1TranslationModulus K T δ :=
  le_csSup (bddAbove_l1TranslationModulus_image hK δ) ⟨η, ⟨hη0, hηδ⟩, rfl⟩

lemma l1TranslationModulus_nonneg {K : ℝ → ℝ} {T δ : ℝ}
    (hK : IntegrableOn K (Icc 0 T)) (hδ : 0 ≤ δ) :
    0 ≤ l1TranslationModulus K T δ := by
  simpa using le_l1TranslationModulus hK le_rfl hδ

/-- Right-continuity at `0` of the $L^1([0, T])$ translation modulus:
$\lim_{\delta \to 0^+} \sup_{0 \le \eta \le \delta} \int_0^{T-\eta} |K(s+\eta) - K(s)|\,ds = 0$. -/
theorem tendsto_l1TranslationModulus_nhdsGT_zero {K : ℝ → ℝ} {T : ℝ}
    (hK : IntegrableOn K (Icc 0 T)) :
    Tendsto (l1TranslationModulus K T) (𝓝[>] 0) (𝓝 0) := by
  let K₀ : ℝ → ℝ := (Icc 0 T).indicator K
  have hK₀ : Integrable K₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hK
  let g : ℝ → ℝ := fun η ↦ ∫ s : ℝ, ‖K₀ (s - (-η)) - K₀ (s - 0)‖
  have hg_cont : Continuous g :=
    (hK₀.continuous_integral_norm_translate_sub 0).comp continuous_neg
  have hg0 : g 0 = 0 := by simp [g]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rcases Metric.continuousAt_iff.mp hg_cont.continuousAt (ε / 2) (half_pos hε) with ⟨δ₀, hδ₀, hlt⟩
  refine ⟨δ₀ / 2, half_pos hδ₀, fun δ hδ_pos hδ_dist ↦ ?_⟩
  have hδ0' : 0 < δ := hδ_pos
  have hδ_lt : δ < δ₀ / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0'] at hδ_dist; exact hδ_dist
  have hnn : 0 ≤ l1TranslationModulus K T δ := l1TranslationModulus_nonneg hK hδ0'.le
  have hle : l1TranslationModulus K T δ ≤ ε / 2 := by
    rw [l1TranslationModulus_def]
    have hne : ((fun η : ℝ ↦ ∫ s in (0 : ℝ)..(T - η), |K (s + η) - K s|) '' Icc 0 δ).Nonempty :=
      ⟨∫ s in (0 : ℝ)..(T - 0), |K (s + 0) - K s|, 0, ⟨le_rfl, hδ0'.le⟩, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨η, ⟨hη0, hηδ⟩, rfl⟩
    have hη_dist : dist η 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hη0]; linarith
    have hgη : g η < ε / 2 := by
      have h1 := hlt hη_dist
      rw [hg0, Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
      exact h1
    exact (intervalIntegral_abs_translate_sub_le_norm_indicator hK hη0).trans hgη.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Discrete grid-step specialization:
$\int_0^{T - T/n} |K(s + T/n) - K(s)|\,ds \to 0$ as $n \to \infty$. -/
theorem tendsto_integral_abs_translate_sub_div_atTop {K : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hK : IntegrableOn K (Icc 0 T)) :
    Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..(T - T / (n : ℝ)), |K (s + T / (n : ℝ)) - K s|)
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · have hdiv : Tendsto (fun n : ℕ ↦ T / (n : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        (by filter_upwards [eventually_gt_atTop 0] with n hn
            exact div_pos hT_pos (Nat.cast_pos.mpr hn))
    have hmod := (tendsto_l1TranslationModulus_nhdsGT_zero hK).comp hdiv
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_) hmod
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hle : 0 ≤ T - T / (n : ℝ) :=
          sub_nonneg.mpr (div_le_self hT_pos.le (Nat.one_le_cast.mpr hn))
        exact intervalIntegral.integral_nonneg hle fun _ _ ↦ abs_nonneg _
    · exact le_l1TranslationModulus hK (by positivity) le_rfl

/-! ### 2. Hawkes Integrated-Intensity Fubini Identity and Increment Decomposition -/

private lemma quasiMeasurePreserving_sub_prod (ν : Measure ℝ) [IsFiniteMeasure ν] :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2) (volume.prod ν) volume where
  aemeasurable := (measurable_fst.sub measurable_snd).aemeasurable
  absolutelyContinuous s hs := by
    obtain ⟨B, hsb, hBm, hB0⟩ := exists_measurable_superset_of_null hs
    refine measure_mono_null hsb ?_
    have hm_sub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
    rw [Measure.map_apply hm_sub hBm, Measure.prod_apply_symm (hm_sub hBm)]
    have hzero :
        (fun y : ℝ ↦ volume ((fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' B))) =
          fun _ ↦ 0 := by
      ext y
      have hmp : MeasurePreserving (fun x : ℝ ↦ x - y) volume volume :=
        measurePreserving_sub_right volume y
      have hpre : ((fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' B)) =
          (fun x : ℝ ↦ x - y) ⁻¹' B := rfl
      rw [hpre, hmp.measure_preimage hBm.nullMeasurableSet, hB0]
    rw [hzero, lintegral_zero]

private lemma integrable_sub_prod_of_integrable {K₀ : ℝ → ℝ} (hK₀ : Integrable K₀ volume)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun p : ℝ × ℝ ↦ K₀ (p.1 - p.2)) (volume.prod ν) := by
  have haem : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K₀ (p.1 - p.2)) (volume.prod ν) :=
    hK₀.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_prod ν)
  refine ⟨haem, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ haem.eNorm]
  have hinner : ∀ y : ℝ, (∫⁻ x : ℝ, ‖K₀ (x - y)‖ₑ ∂volume) = ∫⁻ x : ℝ, ‖K₀ x‖ₑ ∂volume :=
    fun y ↦ lintegral_sub_right_eq_self (fun x ↦ ‖K₀ x‖ₑ) y
  simp_rw [hinner, lintegral_const]
  exact ENNReal.mul_lt_top hK₀.hasFiniteIntegral.lt_top (measure_lt_top ν univ)

private lemma setIntegral_stieltjes_triangle_eq {K : ℝ → ℝ} {T : ℝ}
    (hK_int : IntegrableOn K (Icc 0 T)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    (∫ u in Ioc a b, (∫ r in Ioo a u, K (u - r) ∂μ)) =
      ∫ r in Ioc a b, (∫ u in r..b, K (u - r)) ∂μ ∧
    (∫ u in Ioc a b, (∫ r in Ioc a u, K (u - r) ∂μ)) =
      ∫ r in Ioc a b, (∫ u in r..b, K (u - r)) ∂μ ∧
    (∫ r in Ioc a b, (∫ u in r..b, K (u - r)) ∂μ) =
      ∫ v in a..b, K (b - v) * μ.real (Ioc a v) := by
  let K₀ : ℝ → ℝ := (Icc 0 T).indicator K
  have hK₀ : Integrable K₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hK_int
  have hbase := integrable_sub_prod_of_integrable hK₀ μ
  let D₁ : Set (ℝ × ℝ) := {p | a < p.1 ∧ p.1 ≤ b ∧ a < p.2 ∧ p.2 < p.1}
  let D₂ : Set (ℝ × ℝ) := {p | a < p.1 ∧ p.1 ≤ b ∧ a < p.2 ∧ p.2 ≤ p.1}
  have hD₁m : MeasurableSet D₁ :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)))
  have hD₂m : MeasurableSet D₂ :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)))
  let F₁ : ℝ × ℝ → ℝ := D₁.indicator fun p ↦ K₀ (p.1 - p.2)
  let F₂ : ℝ × ℝ → ℝ := D₂.indicator fun p ↦ K₀ (p.1 - p.2)
  have hF₁ : Integrable F₁ (volume.prod μ) := hbase.indicator hD₁m
  have hF₂ : Integrable F₂ (volume.prod μ) := hbase.indicator hD₂m
  have hdiag : (volume.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply_symm (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp
  have hF₁₂_ae : F₁ =ᵐ[volume.prod μ] F₂ := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{p : ℝ × ℝ | p.1 = p.2}ᶜ,
      mem_ae_iff.mpr (by simpa using hdiag), fun ⟨u, r⟩ hne ↦ ?_⟩
    have hur : r ≠ u := fun h ↦ hne h.symm
    by_cases h1 : (u, r) ∈ D₁
    · have h2 : (u, r) ∈ D₂ := ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.le⟩
      simp [F₁, F₂, h1, h2]
    · have h2 : (u, r) ∉ D₂ := fun h2 ↦
        h1 ⟨h2.1, h2.2.1, h2.2.2.1, lt_of_le_of_ne h2.2.2.2 hur⟩
      simp [F₁, F₂, h1, h2]
  have hL₁ : (∫ p, F₁ p ∂volume.prod μ) = ∫ u in Ioc a b, (∫ r in Ioo a u, K (u - r) ∂μ) := by
    rw [integral_prod _ hF₁, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Ioc a b
    · rw [indicator_of_mem hu, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases hr : r ∈ Ioo a u
      · have hd : (u, r) ∈ D₁ := ⟨hu.1, hu.2, hr.1, hr.2⟩
        have hmem : u - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1, hu.2]⟩
        simp [F₁, K₀, indicator_of_mem hr, indicator_of_mem hd, indicator_of_mem hmem]
      · have hd : (u, r) ∉ D₁ := fun h ↦ hr ⟨h.2.2.1, h.2.2.2⟩
        simp [F₁, indicator_of_notMem hr, indicator_of_notMem hd]
    · rw [indicator_of_notMem hu]
      refine integral_eq_zero_of_ae (ae_of_all _ fun r ↦ ?_)
      have hd : (u, r) ∉ D₁ := fun h ↦ hu ⟨h.1, h.2.1⟩
      simp [F₁, indicator_of_notMem hd]
  have hL₂ : (∫ p, F₂ p ∂volume.prod μ) = ∫ u in Ioc a b, (∫ r in Ioc a u, K (u - r) ∂μ) := by
    rw [integral_prod _ hF₂, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Ioc a b
    · rw [indicator_of_mem hu, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases hr : r ∈ Ioc a u
      · have hd : (u, r) ∈ D₂ := ⟨hu.1, hu.2, hr.1, hr.2⟩
        have hmem : u - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1, hu.2]⟩
        simp [F₂, K₀, indicator_of_mem hr, indicator_of_mem hd, indicator_of_mem hmem]
      · have hd : (u, r) ∉ D₂ := fun h ↦ hr ⟨h.2.2.1, h.2.2.2⟩
        simp [F₂, indicator_of_notMem hr, indicator_of_notMem hd]
    · rw [indicator_of_notMem hu]
      refine integral_eq_zero_of_ae (ae_of_all _ fun r ↦ ?_)
      have hd : (u, r) ∉ D₂ := fun h ↦ hu ⟨h.1, h.2.1⟩
      simp [F₂, indicator_of_notMem hd]
  have hR₁ : (∫ p, F₁ p ∂volume.prod μ) = ∫ r in Ioc a b, (∫ u in r..b, K (u - r)) ∂μ := by
    rw [integral_prod_symm _ hF₁, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hr : r ∈ Ioc a b
    · rw [indicator_of_mem hr, intervalIntegral.integral_of_le hr.2,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with u hub
      have hub' : u ≠ b := hub
      by_cases hu : u ∈ Ioc r b
      · have hu_lt : u < b := lt_of_le_of_ne hu.2 hub'
        have hd : (u, r) ∈ D₁ := ⟨hr.1.trans hu.1, hu_lt.le, hr.1, hu.1⟩
        have hmem : u - r ∈ Icc 0 T := ⟨by linarith [hu.1], by linarith [hr.1, hu.2]⟩
        simp [F₁, K₀, indicator_of_mem hu, indicator_of_mem hd, indicator_of_mem hmem]
      · have hd : (u, r) ∉ D₁ := fun h ↦ hu ⟨h.2.2.2, h.2.1⟩
        simp [F₁, indicator_of_notMem hu, indicator_of_notMem hd]
    · rw [indicator_of_notMem hr]
      refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
      have hd : (u, r) ∉ D₁ := fun h ↦ hr ⟨h.2.2.1, h.2.2.2.le.trans h.2.1⟩
      simp [F₁, indicator_of_notMem hd]
  have h_sub_conv : (∫ p, F₁ p ∂volume.prod μ) = ∫ v in a..b, K (b - v) * μ.real (Ioc a v) := by
    have h_lin : ∀ r ∈ Ioc a b, (∫ u in r..b, K (u - r)) = ∫ s in (0 : ℝ)..(b - r), K s := by
      intro r _
      have h := intervalIntegral.integral_comp_sub_right K r (a := r) (b := b)
      simp only [sub_self] at h
      exact h
    have hG₃_prod : (∫ r in Ioc a b, (∫ u in r..b, K (u - r)) ∂μ) =
        ∫ v in a..b, K (b - v) * μ.real (Ioc a v) := by
      rw [setIntegral_congr_fun measurableSet_Ioc h_lin]
      let H : ℝ × ℝ → ℝ := fun q ↦
        ({q : ℝ × ℝ | a < q.2 ∧ q.2 ≤ b ∧ 0 < q.1 ∧ q.1 ≤ b - q.2}).indicator (fun q ↦ K₀ q.1) q
      have hHm : MeasurableSet {q : ℝ × ℝ | a < q.2 ∧ q.2 ≤ b ∧ 0 < q.1 ∧ q.1 ≤ b - q.2} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          ((measurableSet_le measurable_snd measurable_const).inter
            ((measurableSet_lt measurable_const measurable_fst).inter
              (measurableSet_le measurable_fst (measurable_const.sub measurable_snd))))
      have hK₀_prod : Integrable (fun q : ℝ × ℝ ↦ K₀ q.1) (volume.prod μ) :=
        hK₀.comp_fst (by exact μ)
      have hH_int : Integrable H (volume.prod μ) := hK₀_prod.indicator hHm
      have h1 : (∫ r in Ioc a b, (∫ s in (0 : ℝ)..(b - r), K s) ∂μ) = ∫ q, H q ∂volume.prod μ := by
        rw [integral_prod_symm _ hH_int, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
        by_cases hr : r ∈ Ioc a b
        · rw [indicator_of_mem hr, intervalIntegral.integral_of_le (sub_nonneg.mpr hr.2),
            ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
          by_cases hs : s ∈ Ioc 0 (b - r)
          · have hm : s ∈ Icc 0 T := ⟨hs.1.le, by linarith [hs.2, hr.1]⟩
            simp [H, K₀, hr.1, hr.2, hs.1, hs.2, indicator_of_mem hm]
          · have hd : (s, r) ∉ {q : ℝ × ℝ | a < q.2 ∧ q.2 ≤ b ∧ 0 < q.1 ∧ q.1 ≤ b - q.2} :=
              fun h ↦ hs ⟨h.2.2.1, h.2.2.2⟩
            dsimp only [H]
            rw [indicator_of_notMem hs, indicator_of_notMem hd]
        · rw [indicator_of_notMem hr]
          symm
          refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
          have hn : ¬ (a < r ∧ r ≤ b ∧ 0 < s ∧ s ≤ b - r) := fun h ↦ hr ⟨h.1, h.2.1⟩
          simp [H, hn]
      have h2 : (∫ q, H q ∂volume.prod μ) =
          ∫ s in (0 : ℝ)..(b - a), K s * μ.real (Ioc a (b - s)) := by
        rw [integral_prod _ hH_int, intervalIntegral.integral_of_le (sub_nonneg.mpr hab),
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        by_cases hs : s ∈ Ioc 0 (b - a)
        · have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, by linarith [hs.2]⟩
          rw [indicator_of_mem hs]
          have heq_r : (fun r ↦ H (s, r)) = (Ioc a (b - s)).indicator (fun _ ↦ K s) := by
            ext r
            by_cases hr1 : a < r <;> by_cases hr2 : r ≤ b - s
            · have hr_le : r ≤ b := by linarith [hs.1]
              have hs_le : s ≤ b - r := by linarith
              simp [H, K₀, hr1, hr_le, hs.1, hs_le, hr2, indicator_of_mem hs_mem]
            · have hd : (s, r) ∉ {q : ℝ × ℝ | a < q.2 ∧ q.2 ≤ b ∧ 0 < q.1 ∧ q.1 ≤ b - q.2} :=
                fun h ↦ hr2 (by linarith [h.2.2.2])
              have hnot : r ∉ Ioc a (b - s) := fun h ↦ hr2 h.2
              dsimp only [H]
              rw [indicator_of_notMem hd, indicator_of_notMem hnot]
            all_goals simp [H, hr1, hr2]
          dsimp only
          rw [heq_r, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
            mul_comm]
        · rw [indicator_of_notMem hs]
          dsimp only
          refine integral_eq_zero_of_ae (ae_of_all _ fun r ↦ ?_)
          have hd : (s, r) ∉ {q : ℝ × ℝ | a < q.2 ∧ q.2 ≤ b ∧ 0 < q.1 ∧ q.1 ≤ b - q.2} :=
            fun h ↦ hs ⟨h.2.2.1, by linarith [h.1, h.2.2.2]⟩
          exact indicator_of_notMem hd _
      have h3 : (∫ s in (0 : ℝ)..(b - a), K s * μ.real (Ioc a (b - s))) =
          ∫ v in a..b, K (b - v) * μ.real (Ioc a v) := by
        have h := intervalIntegral.integral_comp_sub_left
          (fun v ↦ K (b - v) * μ.real (Ioc a v)) b (a := 0) (b := b - a)
        simp only [sub_zero, sub_sub_cancel] at h
        simpa [sub_sub_cancel] using h
      exact h1.trans (h2.trans h3)
    exact hR₁.trans hG₃_prod
  have h12 : (∫ p, F₁ p ∂volume.prod μ) = ∫ p, F₂ p ∂volume.prod μ := integral_congr_ae hF₁₂_ae
  refine ⟨hL₁.symm.trans hR₁, (hL₂.symm.trans h12.symm).trans hR₁, hR₁.symm.trans h_sub_conv⟩

/-- **Fubini equivalence for integrated Hawkes intensity on `[0, t]`**:
for nonnegative integrable `K` on `[0, T]` and any finite counting measure `ν` on `(0, T]`,
`∫_0^t (∫_{(0, s)} K(s-r) dν_r) ds = ∫_0^t (∫_{(0, s]} K(s-r) dν_r) ds = ∫_0^t K(t-r) ν((0, r]) dr`.
-/
theorem setIntegral_hawkes_intensity_eq_volterra {K : ℝ → ℝ} {T : ℝ}
    (hK_int : IntegrableOn K (Icc 0 T)) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (∫ s in (0 : ℝ)..t, (∫ r in Ioo 0 s, K (s - r) ∂ν)) =
      ∫ s in (0 : ℝ)..t, K (t - s) * ν.real (Ioc 0 s) ∧
    (∫ s in (0 : ℝ)..t, (∫ r in Ioc 0 s, K (s - r) ∂ν)) =
      ∫ s in (0 : ℝ)..t, K (t - s) * ν.real (Ioc 0 s) := by
  obtain ⟨h1, h2, h3⟩ := setIntegral_stieltjes_triangle_eq hK_int ν le_rfl ht0 htT
  rw [← intervalIntegral.integral_of_le ht0] at h1 h2
  exact ⟨h1.trans h3, h2.trans h3⟩

/-- **Exogenous + endogenous Hawkes integrated intensity identity**
(Equation (1.2), Equation (1.1), `main.tex` L118–122 & L228–231):
if `λ_s = g₀(s) + ∫_{(0, s)} K(s - r) dN_r` (or `Ioc 0 s`), then
`∫_0^t λ_s ds = ∫_0^t g₀(s) ds + ∫_0^t K(t - s) N_s ds` for `t ∈ [0, T]`. -/
theorem setIntegral_hawkes_intensity_Ioc_eq_volterra {g₀ K : ℝ → ℝ} {T : ℝ}
    (hg₀_int : IntegrableOn g₀ (Icc 0 T)) (hK_int : IntegrableOn K (Icc 0 T))
    (ν : Measure ℝ) [IsFiniteMeasure ν] {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (∫ s in (0 : ℝ)..t, (g₀ s + ∫ r in Ioo 0 s, K (s - r) ∂ν)) =
      (∫ s in (0 : ℝ)..t, g₀ s) + ∫ s in (0 : ℝ)..t, K (t - s) * ν.real (Ioc 0 s) := by
  let K₀ : ℝ → ℝ := (Icc 0 T).indicator K
  have hK₀ : Integrable K₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hK_int
  have hbase := integrable_sub_prod_of_integrable hK₀ ν
  let D₁ : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ t ∧ 0 < p.2 ∧ p.2 < p.1}
  have hD₁m : MeasurableSet D₁ :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)))
  have hF₁ : Integrable (D₁.indicator fun p ↦ K₀ (p.1 - p.2)) (volume.prod ν) :=
    hbase.indicator hD₁m
  have hint_inner : IntervalIntegrable (fun s ↦ ∫ r in Ioo 0 s, K (s - r) ∂ν) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    have hprod := hF₁.integral_prod_left
    refine hprod.integrableOn.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hr : r ∈ Ioo 0 s
    · have hm : s - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1, hs.2]⟩
      have hd : (s, r) ∈ D₁ := ⟨hs.1, hs.2, hr.1, hr.2⟩
      simp [K₀, indicator_of_mem hr, indicator_of_mem hd, indicator_of_mem hm]
    · have hd : (s, r) ∉ D₁ := fun h ↦ hr ⟨h.2.2.1, h.2.2.2⟩
      simp [indicator_of_notMem hr, indicator_of_notMem hd]
  have hg₀_ii : IntervalIntegrable g₀ volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      (hg₀_int.mono_set (Icc_subset_Icc_right htT))
  rw [intervalIntegral.integral_add hg₀_ii hint_inner,
    (setIntegral_hawkes_intensity_eq_volterra hK_int ν ht0 htT).1]

/-- **Section 2.1 predictable increment component `G_s(t)`** (Equation (2.1), `main.tex` L239):
for a counting measure `ν` on `(0, T]`,
`G_s(t) = ∫_s^t g₀(r) dr + ∫_{(0, s]} (∫_s^t K(u - r) du) dν_r`. -/
@[nolint defsWithUnderscore]
def hawkesIncrementG (g₀ K : ℝ → ℝ) (ν : Measure ℝ) (s t : ℝ) : ℝ :=
  (∫ r in s..t, g₀ r) + ∫ r in Ioc 0 s, (∫ u in s..t, K (u - r)) ∂ν

theorem hawkesIncrementG_def (g₀ K : ℝ → ℝ) (ν : Measure ℝ) (s t : ℝ) :
    hawkesIncrementG g₀ K ν s t =
      (∫ r in s..t, g₀ r) + ∫ r in Ioc 0 s, (∫ u in s..t, K (u - r)) ∂ν := by
  unfold hawkesIncrementG; rfl

/-- **Sharp Hawkes integrated-intensity increment decomposition** (Equation (2.1),
Equation (2.2), correcting `main.tex` L234 & L250):
if `Λ_t = ∫_0^t g₀(r) dr + ∫_0^t K(t - r) N_r dr` with `N_r = ν((0, r])`, then for `0 ≤ s ≤ t ≤ T`:
`Λ_t - Λ_s = G_s(t) + ∫_s^t K(t - r) (N_r - N_s) dr`. -/
theorem volterra_increment_eq_hawkesIncrementG_add {g₀ K : ℝ → ℝ} {T : ℝ}
    (hg₀_int : IntegrableOn g₀ (Icc 0 T)) (hK_int : IntegrableOn K (Icc 0 T))
    (ν : Measure ℝ) [IsFiniteMeasure ν] {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ((∫ u in (0 : ℝ)..t, g₀ u) + ∫ r in (0 : ℝ)..t, K (t - r) * ν.real (Ioc 0 r)) -
      ((∫ u in (0 : ℝ)..s, g₀ u) + ∫ r in (0 : ℝ)..s, K (s - r) * ν.real (Ioc 0 r)) =
      hawkesIncrementG g₀ K ν s t +
        ∫ r in s..t, K (t - r) * (ν.real (Ioc 0 r) - ν.real (Ioc 0 s)) := by
  let K₀ : ℝ → ℝ := (Icc 0 T).indicator K
  have hK₀ : Integrable K₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hK_int
  have hbase := integrable_sub_prod_of_integrable hK₀ ν
  have h_lam_t := (setIntegral_hawkes_intensity_eq_volterra hK_int ν (hs0.trans hst) htT).2
  have h_lam_s := (setIntegral_hawkes_intensity_eq_volterra hK_int ν hs0 (hst.trans htT)).2
  have h_tri := setIntegral_stieltjes_triangle_eq hK_int ν hs0 hst htT
  have h_st_int : (∫ u in Ioc s t, ∫ r in Ioc 0 u, K (u - r) ∂ν) =
      (∫ r in Ioc 0 s, (∫ u in s..t, K (u - r)) ∂ν) +
        ∫ r in s..t, K (t - r) * (ν.real (Ioc 0 r) - ν.real (Ioc 0 s)) := by
    let D₀ : Set (ℝ × ℝ) := {p | s < p.1 ∧ p.1 ≤ t ∧ 0 < p.2 ∧ p.2 ≤ s}
    have hD₀m : MeasurableSet D₀ :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_const)))
    have hF₀ : Integrable (D₀.indicator fun p ↦ K₀ (p.1 - p.2)) (volume.prod ν) :=
      hbase.indicator hD₀m
    have h_rect : (∫ p, D₀.indicator (fun q ↦ K₀ (q.1 - q.2)) p ∂volume.prod ν) =
        ∫ r in Ioc 0 s, (∫ u in s..t, K (u - r)) ∂ν := by
      rw [integral_prod_symm _ hF₀, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases hr : r ∈ Ioc 0 s
      · rw [indicator_of_mem hr, intervalIntegral.integral_of_le hst,
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        by_cases hu : u ∈ Ioc s t
        · have hm : u - r ∈ Icc 0 T := ⟨by linarith [hr.2, hu.1], by linarith [hr.1, hu.2]⟩
          have hd : (u, r) ∈ D₀ := ⟨hu.1, hu.2, hr.1, hr.2⟩
          simp [K₀, indicator_of_mem hu, indicator_of_mem hd, indicator_of_mem hm]
        · have hd : (u, r) ∉ D₀ := fun h ↦ hu ⟨h.1, h.2.1⟩
          simp [indicator_of_notMem hu, indicator_of_notMem hd]
      · rw [indicator_of_notMem hr]
        refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
        have hd : (u, r) ∉ D₀ := fun h ↦ hr ⟨h.2.2.1, h.2.2.2⟩
        simp [indicator_of_notMem hd]
    have h_diff_prod : (∫ u in Ioc s t, ∫ r in Ioc 0 u, K (u - r) ∂ν) -
        (∫ r in Ioc 0 s, (∫ u in s..t, K (u - r)) ∂ν) =
        ∫ r in s..t, K (t - r) * (ν.real (Ioc 0 r) - ν.real (Ioc 0 s)) := by
      let Dt : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ t ∧ 0 < p.2 ∧ p.2 ≤ p.1}
      let Ds : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ s ∧ 0 < p.2 ∧ p.2 ≤ p.1}
      let D₂ : Set (ℝ × ℝ) := {p | s < p.1 ∧ p.1 ≤ t ∧ s < p.2 ∧ p.2 ≤ p.1}
      have hDtm : MeasurableSet Dt :=
        (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_le measurable_fst measurable_const).inter
            ((measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd measurable_fst)))
      have hDsm : MeasurableSet Ds :=
        (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_le measurable_fst measurable_const).inter
            ((measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd measurable_fst)))
      have hD₂m : MeasurableSet D₂ :=
        (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_le measurable_fst measurable_const).inter
            ((measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd measurable_fst)))
      have hFt : Integrable (Dt.indicator fun p ↦ K₀ (p.1 - p.2)) (volume.prod ν) :=
        hbase.indicator hDtm
      have hFs : Integrable (Ds.indicator fun p ↦ K₀ (p.1 - p.2)) (volume.prod ν) :=
        hbase.indicator hDsm
      have hF₂ : Integrable (D₂.indicator fun p ↦ K₀ (p.1 - p.2)) (volume.prod ν) :=
        hbase.indicator hD₂m
      have h_part : ∀ p : ℝ × ℝ,
          Dt.indicator (fun q ↦ K₀ (q.1 - q.2)) p =
            (Ds.indicator (fun q ↦ K₀ (q.1 - q.2)) p +
              D₀.indicator (fun q ↦ K₀ (q.1 - q.2)) p) +
              D₂.indicator (fun q ↦ K₀ (q.1 - q.2)) p := by
        rintro ⟨u, r⟩
        by_cases hDt : (u, r) ∈ Dt
        · rcases hDt with ⟨hu0, hut, hr0, hru⟩
          rw [indicator_of_mem (Set.mem_ofPred_eq.mpr ⟨hu0, hut, hr0, hru⟩)]
          rcases le_or_gt u s with hus | hsu
          · have hDs : (u, r) ∈ Ds := ⟨hu0, hus, hr0, hru⟩
            have hn0 : (u, r) ∉ D₀ := fun h ↦ h.1.not_ge hus
            have hn2 : (u, r) ∉ D₂ := fun h ↦ h.1.not_ge hus
            rw [indicator_of_mem hDs, indicator_of_notMem hn0, indicator_of_notMem hn2]; ring
          · have hnDs : (u, r) ∉ Ds := fun h ↦ hsu.not_ge h.2.1
            rcases le_or_gt r s with hrs | hsr
            · have hD0 : (u, r) ∈ D₀ := ⟨hsu, hut, hr0, hrs⟩
              have hn2 : (u, r) ∉ D₂ := fun h ↦ h.2.2.1.not_ge hrs
              rw [indicator_of_notMem hnDs, indicator_of_mem hD0, indicator_of_notMem hn2]; ring
            · have hn0 : (u, r) ∉ D₀ := fun h ↦ hsr.not_ge h.2.2.2
              have hD2 : (u, r) ∈ D₂ := ⟨hsu, hut, hsr, hru⟩
              rw [indicator_of_notMem hnDs, indicator_of_notMem hn0, indicator_of_mem hD2]; ring
        · have hnDs : (u, r) ∉ Ds := fun h ↦ hDt ⟨h.1, h.2.1.trans hst, h.2.2.1, h.2.2.2⟩
          have hn0 : (u, r) ∉ D₀ :=
            fun h ↦ hDt ⟨hs0.trans_lt h.1, h.2.1, h.2.2.1, h.2.2.2.trans h.1.le⟩
          have hn2 : (u, r) ∉ D₂ :=
            fun h ↦ hDt ⟨hs0.trans_lt h.1, h.2.1, hs0.trans_lt h.2.2.1, h.2.2.2⟩
          rw [indicator_of_notMem hDt, indicator_of_notMem hnDs, indicator_of_notMem hn0,
            indicator_of_notMem hn2]
          ring
      have h_sum_int : (∫ p, Dt.indicator (fun q ↦ K₀ (q.1 - q.2)) p ∂volume.prod ν) =
          (∫ p, Ds.indicator (fun q ↦ K₀ (q.1 - q.2)) p ∂volume.prod ν) +
            (∫ p, D₀.indicator (fun q ↦ K₀ (q.1 - q.2)) p ∂volume.prod ν) +
            (∫ p, D₂.indicator (fun q ↦ K₀ (q.1 - q.2)) p ∂volume.prod ν) := by
        have hsum_fun : (Dt.indicator fun q : ℝ × ℝ ↦ K₀ (q.1 - q.2)) =
            fun q ↦ (Ds.indicator (fun p ↦ K₀ (p.1 - p.2)) q +
              D₀.indicator (fun p ↦ K₀ (p.1 - p.2)) q) +
              D₂.indicator (fun p ↦ K₀ (p.1 - p.2)) q := funext h_part
        rw [hsum_fun,
          integral_add (f := fun q ↦ Ds.indicator (fun p ↦ K₀ (p.1 - p.2)) q +
              D₀.indicator (fun p ↦ K₀ (p.1 - p.2)) q)
            (g := D₂.indicator (fun p ↦ K₀ (p.1 - p.2))) (hFs.add hF₀) hF₂,
          integral_add (f := Ds.indicator (fun p ↦ K₀ (p.1 - p.2)))
            (g := D₀.indicator (fun p ↦ K₀ (p.1 - p.2))) hFs hF₀]
      have hIt_eq : (∫ p, Dt.indicator (fun q ↦ K₀ (q.1 - q.2)) p ∂volume.prod ν) =
          ∫ u in Ioc 0 t, ∫ r in Ioc 0 u, K (u - r) ∂ν := by
        rw [integral_prod _ hFt, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        by_cases hu : u ∈ Ioc 0 t
        · rw [indicator_of_mem hu, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
          by_cases hr : r ∈ Ioc 0 u
          · have hm : u - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1, hu.2]⟩
            have hd : (u, r) ∈ Dt := ⟨hu.1, hu.2, hr.1, hr.2⟩
            simp [K₀, indicator_of_mem hr, indicator_of_mem hd, indicator_of_mem hm]
          · have hd : (u, r) ∉ Dt := fun h ↦ hr ⟨h.2.2.1, h.2.2.2⟩
            simp [indicator_of_notMem hr, indicator_of_notMem hd]
        · rw [indicator_of_notMem hu]
          refine integral_eq_zero_of_ae (ae_of_all _ fun r ↦ ?_)
          have hd : (u, r) ∉ Dt := fun h ↦ hu ⟨h.1, h.2.1⟩
          simp [indicator_of_notMem hd]
      have hIs_eq : (∫ p, Ds.indicator (fun q ↦ K₀ (q.1 - q.2)) p ∂volume.prod ν) =
          ∫ u in Ioc 0 s, ∫ r in Ioc 0 u, K (u - r) ∂ν := by
        rw [integral_prod _ hFs, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        by_cases hu : u ∈ Ioc 0 s
        · rw [indicator_of_mem hu, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
          by_cases hr : r ∈ Ioc 0 u
          · have hm : u - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1, hu.2, hst]⟩
            have hd : (u, r) ∈ Ds := ⟨hu.1, hu.2, hr.1, hr.2⟩
            simp [K₀, indicator_of_mem hr, indicator_of_mem hd, indicator_of_mem hm]
          · have hd : (u, r) ∉ Ds := fun h ↦ hr ⟨h.2.2.1, h.2.2.2⟩
            simp [indicator_of_notMem hr, indicator_of_notMem hd]
        · rw [indicator_of_notMem hu]
          refine integral_eq_zero_of_ae (ae_of_all _ fun r ↦ ?_)
          have hd : (u, r) ∉ Ds := fun h ↦ hu ⟨h.1, h.2.1⟩
          simp [indicator_of_notMem hd]
      have hI₂_eq : (∫ p, D₂.indicator (fun q ↦ K₀ (q.1 - q.2)) p ∂volume.prod ν) =
          ∫ u in Ioc s t, ∫ r in Ioc s u, K (u - r) ∂ν := by
        rw [integral_prod _ hF₂, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        by_cases hu : u ∈ Ioc s t
        · rw [indicator_of_mem hu, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
          by_cases hr : r ∈ Ioc s u
          · have hm : u - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1, hs0, hu.2]⟩
            have hd : (u, r) ∈ D₂ := ⟨hu.1, hu.2, hr.1, hr.2⟩
            simp [K₀, indicator_of_mem hr, indicator_of_mem hd, indicator_of_mem hm]
          · have hd : (u, r) ∉ D₂ := fun h ↦ hr ⟨h.2.2.1, h.2.2.2⟩
            simp [indicator_of_notMem hr, indicator_of_notMem hd]
        · rw [indicator_of_notMem hu]
          refine integral_eq_zero_of_ae (ae_of_all _ fun r ↦ ?_)
          have hd : (u, r) ∉ D₂ := fun h ↦ hu ⟨h.1, h.2.1⟩
          simp [indicator_of_notMem hd]
      have h_int_split : (∫ u in Ioc 0 t, ∫ r in Ioc 0 u, K (u - r) ∂ν) -
          (∫ u in Ioc 0 s, ∫ r in Ioc 0 u, K (u - r) ∂ν) =
          ∫ u in Ioc s t, ∫ r in Ioc 0 u, K (u - r) ∂ν := by
        have hFt_l : IntegrableOn (fun u ↦ ∫ r in Ioc 0 u, K (u - r) ∂ν) (Ioc 0 t) := by
          refine hFt.integral_prod_left.integrableOn.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
          rw [← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
          by_cases hr : r ∈ Ioc 0 u
          · have hm : u - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1, hu.2]⟩
            have hd : (u, r) ∈ Dt := ⟨hu.1, hu.2, hr.1, hr.2⟩
            simp [K₀, indicator_of_mem hr, indicator_of_mem hd, indicator_of_mem hm]
          · have hd : (u, r) ∉ Dt := fun h ↦ hr ⟨h.2.2.1, h.2.2.2⟩
            simp [indicator_of_notMem hr, indicator_of_notMem hd]
        have hIoc_union : Ioc 0 s ∪ Ioc s t = Ioc 0 t := Ioc_union_Ioc_eq_Ioc hs0 hst
        have h_disj : Disjoint (Ioc 0 s) (Ioc s t) :=
          Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy.1
        have h_add := setIntegral_union h_disj
          measurableSet_Ioc (hFt_l.mono_set (Ioc_subset_Ioc_right hst))
          (hFt_l.mono_set (Ioc_subset_Ioc_left hs0))
        rw [hIoc_union] at h_add
        linarith
      have h_tri_eq : (∫ u in Ioc s t, ∫ r in Ioc s u, K (u - r) ∂ν) =
          ∫ r in s..t, K (t - r) * (ν.real (Ioc 0 r) - ν.real (Ioc 0 s)) := by
        rw [h_tri.2.1, h_tri.2.2]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hst] at hr
        have h_union : Ioc 0 s ∪ Ioc s r = Ioc 0 r := Ioc_union_Ioc_eq_Ioc hs0 hr.1
        have h_disj : Disjoint (Ioc 0 s) (Ioc s r) :=
          Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy.1
        have hm_r : ν.real (Ioc 0 r) = ν.real (Ioc 0 s) + ν.real (Ioc s r) := by
          rw [← h_union, measureReal_union h_disj measurableSet_Ioc]
        have hsub : ν.real (Ioc s r) = ν.real (Ioc 0 r) - ν.real (Ioc 0 s) := by linarith
        rw [hsub]
      linarith [h_sum_int, hIt_eq, hIs_eq, h_int_split, hI₂_eq, h_rect, h_tri_eq]
    linarith [h_diff_prod]
  have hg₀_0s : IntervalIntegrable g₀ volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs0).mpr
      (hg₀_int.mono_set (Icc_subset_Icc_right (hst.trans htT)))
  have hg₀_st : IntervalIntegrable g₀ volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
      (hg₀_int.mono_set fun r hr ↦ ⟨hs0.trans hr.1, hr.2.trans htT⟩)
  have hg₀_diff : (∫ u in (0 : ℝ)..t, g₀ u) - (∫ u in (0 : ℝ)..s, g₀ u) = ∫ r in s..t, g₀ r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg₀_0s hg₀_st]; ring
  have hK_t_eq : ∫ r in (0 : ℝ)..t, K (t - r) * ν.real (Ioc 0 r) =
      ∫ u in Ioc 0 t, ∫ r in Ioc 0 u, K (u - r) ∂ν := by
    rw [← h_lam_t, intervalIntegral.integral_of_le (hs0.trans hst)]
  have hK_s_eq : ∫ r in (0 : ℝ)..s, K (s - r) * ν.real (Ioc 0 r) =
      ∫ u in Ioc 0 s, ∫ r in Ioc 0 u, K (u - r) ∂ν := by
    rw [← h_lam_s, intervalIntegral.integral_of_le hs0]
  have h_Ioc_st : (∫ u in Ioc 0 t, ∫ r in Ioc 0 u, K (u - r) ∂ν) -
      (∫ u in Ioc 0 s, ∫ r in Ioc 0 u, K (u - r) ∂ν) =
      ∫ u in Ioc s t, ∫ r in Ioc 0 u, K (u - r) ∂ν := by
    let Dt : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ t ∧ 0 < p.2 ∧ p.2 ≤ p.1}
    have hDtm : MeasurableSet Dt :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst)))
    have hFt : Integrable (Dt.indicator fun p ↦ K₀ (p.1 - p.2)) (volume.prod ν) :=
      hbase.indicator hDtm
    have hFt_l : IntegrableOn (fun u ↦ ∫ r in Ioc 0 u, K (u - r) ∂ν) (Ioc 0 t) := by
      refine hFt.integral_prod_left.integrableOn.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases hr : r ∈ Ioc 0 u
      · have hm : u - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1, hu.2]⟩
        have hd : (u, r) ∈ Dt := ⟨hu.1, hu.2, hr.1, hr.2⟩
        simp [K₀, indicator_of_mem hr, indicator_of_mem hd, indicator_of_mem hm]
      · have hd : (u, r) ∉ Dt := fun h ↦ hr ⟨h.2.2.1, h.2.2.2⟩
        simp [indicator_of_notMem hr, indicator_of_notMem hd]
    have hIoc_union : Ioc 0 s ∪ Ioc s t = Ioc 0 t := Ioc_union_Ioc_eq_Ioc hs0 hst
    have h_disj : Disjoint (Ioc 0 s) (Ioc s t) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy.1
    have h_add := setIntegral_union h_disj
      measurableSet_Ioc (hFt_l.mono_set (Ioc_subset_Ioc_right hst))
      (hFt_l.mono_set (Ioc_subset_Ioc_left hs0))
    rw [hIoc_union] at h_add
    linarith
  rw [hawkesIncrementG_def]
  linarith [hg₀_diff, hK_t_eq, hK_s_eq, h_Ioc_st, h_st_int]

/-- Stieltjes form of `volterra_increment_eq_hawkesIncrementG_add` on `[0, T]` matching the
left-endpoint approximation to `α_i^n + k_0^n N̂_{i,i+1}^n` in `main.tex` L250. -/
theorem volterra_increment_eq_hawkesIncrementG_add_stieltjes {g₀ K : ℝ → ℝ} {T : ℝ}
    (hg₀_int : IntegrableOn g₀ (Icc 0 T)) (hK_int : IntegrableOn K (Icc 0 T))
    (ν : Measure ℝ) [IsFiniteMeasure ν] {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ((∫ u in (0 : ℝ)..t, g₀ u) + ∫ r in (0 : ℝ)..t, K (t - r) * ν.real (Ioc 0 r)) -
      ((∫ u in (0 : ℝ)..s, g₀ u) + ∫ r in (0 : ℝ)..s, K (s - r) * ν.real (Ioc 0 r)) =
      hawkesIncrementG g₀ K ν s t + ∫ r in Ioc s t, (∫ u in r..t, K (u - r)) ∂ν := by
  have h1 := volterra_increment_eq_hawkesIncrementG_add hg₀_int hK_int ν hs0 hst htT
  have h_tri := (setIntegral_stieltjes_triangle_eq hK_int ν hs0 hst htT).2.2
  have h_congr : (∫ v in s..t, K (t - v) * ν.real (Ioc s v)) =
      ∫ r in s..t, K (t - r) * (ν.real (Ioc 0 r) - ν.real (Ioc 0 s)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hst] at hr
    have h_union : Ioc 0 s ∪ Ioc s r = Ioc 0 r := Ioc_union_Ioc_eq_Ioc hs0 hr.1
    have h_disj : Disjoint (Ioc 0 s) (Ioc s r) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy.1
    have hm_r : ν.real (Ioc 0 r) = ν.real (Ioc 0 s) + ν.real (Ioc s r) := by
      rw [← h_union, measureReal_union h_disj measurableSet_Ioc]
    congr 1; linarith
  linarith

/-- **Source discrepancy counterexample** (`main.tex` L234 & Equation (2.2) at
L250):
for constant exogenous intensity `g₀ ≡ 0` and kernel `K ≡ 1` on `[0, T]` with `T = 2`, `s = 0`,
`t = 2`, and a unit jump at `τ = 1/2` (`ν = δ_{1/2}`, `N_r = 1_{[1/2, ∞)}(r)`), the literal paper
display `∫_s^t K(t - r) (N_t - N_r) dr` evaluates to `1/2`, whereas the true residual
`Λ_t - Λ_s - G_s(t)` equals `3/2`. -/
theorem not_volterra_increment_eq_hawkesIncrementG_add_sub_right :
    ∃ (T : ℝ) (_ : 0 < T) (g₀ K : ℝ → ℝ)
      (_ : ∀ r ∈ Icc 0 T, 0 ≤ g₀ r) (_ : IntegrableOn g₀ (Icc 0 T))
      (_ : ∀ r ∈ Icc 0 T, 0 ≤ K r) (_ : IntegrableOn K (Icc 0 T))
      (ν : Measure ℝ) (_ : IsFiniteMeasure ν) (s t : ℝ),
      0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧
      ((∫ u in (0 : ℝ)..t, g₀ u) + ∫ r in (0 : ℝ)..t, K (t - r) * ν.real (Ioc 0 r)) -
        ((∫ u in (0 : ℝ)..s, g₀ u) + ∫ r in (0 : ℝ)..s, K (s - r) * ν.real (Ioc 0 r)) ≠
        hawkesIncrementG g₀ K ν s t +
          ∫ r in s..t, K (t - r) * (ν.real (Ioc 0 t) - ν.real (Ioc 0 r)) := by
  let T : ℝ := 2
  let g₀ : ℝ → ℝ := fun _ ↦ 0
  let K : ℝ → ℝ := fun _ ↦ 1
  let ν : Measure ℝ := Measure.dirac (1 / 2)
  refine ⟨T, by norm_num, g₀, K, fun _ _ ↦ le_rfl,
    integrableOn_const measure_Icc_lt_top.ne, fun _ _ ↦ zero_le_one,
    integrableOn_const measure_Icc_lt_top.ne, ν, inferInstance, 0, 2, le_rfl, by norm_num, le_rfl,
    ?_⟩
  have hG0 : hawkesIncrementG g₀ K ν 0 2 = 0 := by simp [hawkesIncrementG, g₀]
  have hIoc_ind : ∀ r : ℝ,
      ν.real (Ioc 0 r) = (Set.Ici (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) r := by
    intro r
    by_cases hr : (1 / 2 : ℝ) ≤ r
    · have hmem : (1 / 2 : ℝ) ∈ Ioc 0 r := ⟨by norm_num, hr⟩
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioc, indicator_of_mem hmem,
        Pi.one_apply, ENNReal.toReal_one, indicator_of_mem hr]
    · have hnot : (1 / 2 : ℝ) ∉ Ioc 0 r := fun h ↦ hr h.2
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioc, indicator_of_notMem hnot,
        ENNReal.toReal_zero, indicator_of_notMem hr]
  have h_sub_ind : ∀ r : ℝ,
      ν.real (Ioc 0 2) - ν.real (Ioc 0 r) =
        (Set.Iio (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) r := by
    intro r
    rw [hIoc_ind 2, hIoc_ind r]
    have h2 : (2 : ℝ) ∈ Set.Ici (1 / 2 : ℝ) := by norm_num
    by_cases hr : (1 / 2 : ℝ) ≤ r
    · have hm : r ∈ Set.Ici (1 / 2 : ℝ) := hr
      have hn : r ∉ Set.Iio (1 / 2 : ℝ) := not_lt.mpr hr
      rw [indicator_of_mem hm, indicator_of_mem h2, indicator_of_notMem hn, sub_self]
    · have hm : r ∉ Set.Ici (1 / 2 : ℝ) := hr
      have hn : r ∈ Set.Iio (1 / 2 : ℝ) := not_le.mp hr
      rw [indicator_of_mem h2, indicator_of_notMem hm, indicator_of_mem hn, sub_zero]
  have hLHS : ((∫ u in (0 : ℝ)..2, g₀ u) + ∫ r in (0 : ℝ)..2, K (2 - r) * ν.real (Ioc 0 r)) -
      ((∫ u in (0 : ℝ)..0, g₀ u) + ∫ r in (0 : ℝ)..0, K (0 - r) * ν.real (Ioc 0 r)) = 3 / 2 := by
    simp only [g₀, K, one_mul, intervalIntegral.integral_zero, zero_add,
      intervalIntegral.integral_same, sub_zero]
    simp_rw [hIoc_ind]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo]
    have heq : Set.indicator (Ioo (0 : ℝ) 2)
        ((Set.Ici (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) =
        (Set.Ico (1 / 2 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) := by
      ext r
      by_cases hr0 : 0 < r <;> by_cases hr12 : 1 / 2 ≤ r <;> by_cases hr2 : r < 2 <;>
        simp [Set.indicator_apply, hr0, hr2] <;> linarith
    rw [heq, integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
      smul_eq_mul, mul_one]
    norm_num
  have hRHS : hawkesIncrementG g₀ K ν 0 2 +
      ∫ r in (0 : ℝ)..2, K (2 - r) * (ν.real (Ioc 0 2) - ν.real (Ioc 0 r)) = 1 / 2 := by
    rw [hG0, zero_add]
    simp only [K, one_mul]
    simp_rw [h_sub_ind]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo]
    have heq : Set.indicator (Ioo (0 : ℝ) 2)
        ((Set.Iio (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) =
        (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext r
      by_cases hr0 : 0 < r <;> by_cases hr12 : r < 1 / 2 <;> by_cases hr2 : r < 2 <;>
        simp [Set.indicator_apply, hr0, hr2] <;> linarith
    rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
      smul_eq_mul, mul_one]
    norm_num
  rw [hLHS, hRHS]
  norm_num

end Papers.arxiv_2511_13554
