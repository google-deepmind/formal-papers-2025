module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Beslikas, "Composition Operators
   and Rational Inner Functions II: Boundedness between two different Bergman Spaces",
   arXiv:2509.04366, https://arxiv.org/abs/2509.04366. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.BidiscWeightedBergman

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boundary-Product Volume Estimates on the Weighted Bidisc

Evaluates the exact weighted Bergman volume
$$V_\beta(\{z \in \mathbb{D}^2 : (1 - |z_1|^2)(1 - |z_2|^2) \le \delta\})
  = \frac{\delta^{\beta + 1}}{\beta + 1}
    \left(\frac{1}{\beta + 1} + \log \frac{1}{\delta}\right)$$
for all $\beta > -1$ and $\delta \in (0, 1]$, establishes the two-sided asymptotic bounds,
disproves the literal global $(0, 1)$ upper bound with pure logarithmic factor as $\delta \to 1^-$,
and proves the logarithmic absorption and geometric-mean volume bounds used in the Carleson
measure estimate.

## Main declarations

* `Papers.arxiv_2509_04366.boundaryProdSublevel`:
  the sublevel set $\{z \in \mathbb{D}^2 : (1 - |z_1|^2)(1 - |z_2|^2) \le \delta\}$ with its
  membership, measurability, monotonicity, and inclusion API.
* `Papers.arxiv_2509_04366.weightedBidiscMeasure_boundaryProdSublevel_eq`,
  `Papers.arxiv_2509_04366.weightedBidiscMeasure_boundaryProdSublevel_eq_ofReal`:
  exact closed-form evaluation of the weighted bidisc volume of `boundaryProdSublevel δ` in `ℝ`
  and `ℝ≥0∞` for all $\beta > -1$ and $\delta \in (0, 1]$.
* `Papers.arxiv_2509_04366.lemma_vollema_on_Ioc`,
  `Papers.arxiv_2509_04366.lemma_vollema_global`,
  `Papers.arxiv_2509_04366.lemma_vollema_counterexample`,
  `Papers.arxiv_2509_04366.not_lemma_vollema_global_log`:
  repaired two-sided volume bounds on $(0, \delta_0]$ and globally on $(0, 1)$ with
  $\delta^{\beta+1}(1 + \log(1/\delta))$, together with a counterexample showing that the pure
  logarithmic upper bound fails as $\delta \to 1^-$.
* `Papers.arxiv_2509_04366.log_one_div_le_rpow_inv`,
  `Papers.arxiv_2509_04366.weightedBidiscMeasure_boundaryProdSublevel_le_rpow`,
  `Papers.arxiv_2509_04366.weightedBidiscMeasure_preimage_le_of_two_bounds`:
  logarithmic absorption inequality and geometric-mean volume bound for sets contained in two
  boundary-product sublevel sets.

## Source correspondence

* `main.tex` (`arXiv:2509.04366`):
  - Lemma 2.4 (lines 64–70):
    `boundaryProdSublevel`, `weightedBidiscMeasure_boundaryProdSublevel_eq`,
    `weightedBidiscMeasure_boundaryProdSublevel_eq_ofReal`, `lemma_vollema_on_Ioc`,
    `lemma_vollema_global`, `lemma_vollema_global_lower`, `lemma_vollema_counterexample`,
    `not_lemma_vollema_global_log`.
  - Proof of Theorem 2.5 (lines 83–99):
    `log_one_div_le_rpow_inv`, `weightedBidiscMeasure_boundaryProdSublevel_le_rpow`,
    `weightedBidiscMeasure_preimage_le_of_two_bounds`.

## Formalization Notes

* In Lemma 2.4 (`main.tex`, lines 64–68,
  `arXiv:2509.04366`), the two-sided equivalence
  $V_\beta(\{z \in \mathbb{D}^2 : (1 - |z_1|^2)(1 - |z_2|^2) \le \delta\})
  \simeq \delta^{\beta + 1} \log(1/\delta)$ is stated for all $\delta \in (0, 1)$ with a constant
  depending only on $\beta > 0$. As $\delta \to 1^-$, the left-hand side tends to
  $(\beta + 1)^{-2} > 0$ whereas $\delta^{\beta + 1} \log(1/\delta) \to 0$, so no finite upper
  constant holds on all of $(0, 1)$ (`lemma_vollema_counterexample`,
  `not_lemma_vollema_global_log`). The exact closed-form identity
  (`weightedBidiscMeasure_boundaryProdSublevel_eq`) recovers the two-sided bound on $(0, \delta_0]$
  for any $\delta_0 \in (0, 1)$ (`lemma_vollema_on_Ioc`) and the global equivalence with
  $\delta^{\beta + 1}(1 + \log(1/\delta))$ on $(0, 1)$ (`lemma_vollema_global`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_04366

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### Boundary-Product Sublevel Set -/

section SublevelSet

/-- The boundary-product sublevel set
$\{z = (z_1, z_2) \in \mathbb{D}^2 : (1 - |z_1|^2)(1 - |z_2|^2) \le \delta\}$. -/
@[nolint defsWithUnderscore]
def boundaryProdSublevel (δ : ℝ) : Set (ℂ × ℂ) :=
  {z ∈ Complex.bidisc | (1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2) ≤ δ}

/-- Definitional expansion of `boundaryProdSublevel`. -/
theorem boundaryProdSublevel_def (δ : ℝ) :
    boundaryProdSublevel δ =
      {z ∈ Complex.bidisc | (1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2) ≤ δ} := by
  rfl

/-- Membership characterization for `boundaryProdSublevel`. -/
@[simp, grind =]
theorem mem_boundaryProdSublevel_iff {δ : ℝ} {z : ℂ × ℂ} :
    z ∈ boundaryProdSublevel δ ↔
      ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 ∧ (1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2) ≤ δ := by
  rw [boundaryProdSublevel_def, mem_ofPred_eq, Complex.mem_bidisc_iff, and_assoc]

/-- Every `boundaryProdSublevel δ` is contained in `Complex.bidisc`. -/
theorem boundaryProdSublevel_subset_bidisc (δ : ℝ) :
    boundaryProdSublevel δ ⊆ Complex.bidisc :=
  fun _ hz ↦ hz.1

/-- Every `boundaryProdSublevel δ` is measurable. -/
theorem measurableSet_boundaryProdSublevel (δ : ℝ) :
    MeasurableSet (boundaryProdSublevel δ) := by
  have hcont : Continuous (fun z : ℂ × ℂ ↦ (1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) :=
    (continuous_const.sub ((continuous_norm.comp continuous_fst).pow 2)).mul
      (continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2))
  exact Complex.measurableSet_bidisc.inter (isClosed_le hcont continuous_const).measurableSet

/-- `boundaryProdSublevel` is monotone in the threshold `δ`. -/
theorem boundaryProdSublevel_mono {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    boundaryProdSublevel δ₁ ⊆ boundaryProdSublevel δ₂ :=
  fun _ hz ↦ ⟨hz.1, hz.2.trans h⟩

/-- For `1 ≤ δ`, `boundaryProdSublevel δ` equals the entire open unit bidisc `Complex.bidisc`. -/
theorem boundaryProdSublevel_eq_bidisc_of_one_le {δ : ℝ} (hδ : 1 ≤ δ) :
    boundaryProdSublevel δ = Complex.bidisc := by
  refine Subset.antisymm (boundaryProdSublevel_subset_bidisc δ) fun z hz ↦ ⟨hz, ?_⟩
  rw [Complex.mem_bidisc_iff] at hz
  have h1 : 0 ≤ 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1]
  have h1' : 1 - ‖z.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z.1]
  have h2' : 1 - ‖z.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z.2]
  nlinarith

end SublevelSet

/-! ### Exact Closed-Form Volume Formula -/

section ExactVolume

private lemma integrableOn_radial_weight (β : ℝ) [Fact (-1 < β)] :
    IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ β) (Ioo (0 : ℝ) 1) volume := by
  have h := Complex.integrableOn_radial_circleAverage_weighted (α := β) (integrable_const (1 : ℝ))
  refine h.congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
  simp [Real.circleAverage_const]

private lemma setIntegral_Ioo_zero_one_radial_weight (β : ℝ) [Fact (-1 < β)] :
    ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ β = 1 / (β + 1) := by
  have h := Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real (α := β)
    (integrable_const (1 : ℝ))
  rw [integral_const, Complex.weightedDiskAreaMeasure_real_univ β, smul_eq_mul, mul_one] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  simp [Real.circleAverage_const]

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) :
    ∫ r in Ioo (0 : ℝ) 1, f r = (∫ r in Ioo (0 : ℝ) a, f r) + ∫ r in Ioo a 1, f r := by
  have hunion : Ioo (0 : ℝ) a ∪ Ico a 1 = Ioo (0 : ℝ) 1 := Ioo_union_Ico_eq_Ioo ha0 ha1.le
  have hdisj : Disjoint (Ioo (0 : ℝ) a) (Ico a 1) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₂.1 hx₁.2
  rw [← hunion, setIntegral_union hdisj measurableSet_Ico
    (hf.mono_set (Ioo_subset_Ioo_right ha1.le)) (hf.mono_set (Ico_subset_Ioo_left ha0)),
    MeasureTheory.integral_Ico_eq_integral_Ioo]

private lemma setIntegral_Ioo_right_radial_weight (β : ℝ) [Fact (-1 < β)]
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ r in Ioo a 1, 2 * r * (1 - r ^ 2) ^ β = (1 - a ^ 2) ^ (β + 1) / (β + 1) := by
  have hsplit := setIntegral_Ioo_split ha0 ha1 (integrableOn_radial_weight β)
  rw [setIntegral_Ioo_zero_one_radial_weight β,
    Complex.setIntegral_Ioo_two_mul_r_mul_one_sub_sq_rpow (Fact.out : -1 < β) ha0 ha1,
    sub_div] at hsplit
  linarith

private lemma setIntegral_Ioo_two_mul_div_one_sub_sq {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ∫ r in Ioo (0 : ℝ) R, 2 * r / (1 - r ^ 2) = Real.log (1 / (1 - R ^ 2)) := by
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x ^ 2)) (2 * r / (1 - r ^ 2)) r := fun r hr ↦ by
    rw [uIcc_of_le hR0.le] at hr
    have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
    convert (hsub.log hpos.ne').neg using 1
    ring
  have hcont : ContinuousOn (fun r : ℝ ↦ 2 * r / (1 - r ^ 2)) (uIcc 0 R) := by
    rw [uIcc_of_le hR0.le]
    exact (continuous_const.mul continuous_id).continuousOn.div
      (continuous_const.sub (continuous_pow 2)).continuousOn
      fun r hr ↦ (by nlinarith [hr.1, hr.2] : 0 < 1 - r ^ 2).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR0.le, hint]
  simp

private lemma circleAverage_eq_of_sphere {f : ℂ → ℝ} {r a : ℝ}
    (h : ∀ z ∈ sphere (0 : ℂ) |r|, f z = a) :
    Real.circleAverage f 0 r = a := by
  rw [← Real.circleAverage_const a (0 : ℂ) r]
  exact Real.circleAverage_congr_sphere h

private lemma inner_circleAverage_boundaryProdSublevel {δ r₁ r₂ : ℝ}
    (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) {z₁ : ℂ} (hz₁ : ‖z₁‖ = r₁) :
    Real.circleAverage
        (fun z₂ : ℂ ↦ (boundaryProdSublevel δ).indicator (1 : ℂ × ℂ → ℝ) (z₁, z₂)) 0 r₂ =
      if (1 - r₁ ^ 2) * (1 - r₂ ^ 2) ≤ δ then 1 else 0 := by
  refine circleAverage_eq_of_sphere fun z₂ hz₂ ↦ ?_
  have hz₂n : ‖z₂‖ = r₂ := by
    simpa [mem_sphere_zero_iff_norm, abs_of_pos hr₂0] using hz₂
  by_cases hcond : (1 - r₁ ^ 2) * (1 - r₂ ^ 2) ≤ δ
  · have hmem : (z₁, z₂) ∈ boundaryProdSublevel δ := by
      rw [mem_boundaryProdSublevel_iff, hz₁, hz₂n]
      exact ⟨hr₁1, hr₂1, hcond⟩
    simp [indicator_of_mem hmem, hcond]
  · have hnot : (z₁, z₂) ∉ boundaryProdSublevel δ := by
      rw [mem_boundaryProdSublevel_iff, hz₁, hz₂n]
      exact fun h ↦ hcond h.2.2
    simp [indicator_of_notMem hnot, hcond]

private lemma integrable_slice_boundaryProdSublevel (β : ℝ) [Fact (-1 < β)] (δ : ℝ) (z₁ : ℂ) :
    Integrable (fun z₂ : ℂ ↦ (boundaryProdSublevel δ).indicator (1 : ℂ × ℂ → ℝ) (z₁, z₂))
      (Complex.weightedDiskAreaMeasure β) := by
  let S : Set ℂ := {z₂ : ℂ | (z₁, z₂) ∈ boundaryProdSublevel δ}
  have hS : MeasurableSet S :=
    (measurableSet_boundaryProdSublevel δ).preimage (measurable_const.prodMk measurable_id)
  have heq : (fun z₂ : ℂ ↦ (boundaryProdSublevel δ).indicator (1 : ℂ × ℂ → ℝ) (z₁, z₂)) =
      S.indicator (1 : ℂ → ℝ) := by
    funext z₂
    by_cases hz : (z₁, z₂) ∈ boundaryProdSublevel δ
    · simp [indicator_of_mem hz, indicator_of_mem (show z₂ ∈ S from hz)]
    · simp [indicator_of_notMem hz, indicator_of_notMem (show z₂ ∉ S from hz)]
  rw [heq]
  exact (integrable_const (1 : ℝ)).indicator hS

private lemma inner_integral_of_gt_R (β : ℝ) [Fact (-1 < β)] {δ r₁ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hgt : 1 - r₁ ^ 2 ≤ δ)
    {z₁ : ℂ} (hz₁ : ‖z₁‖ = r₁) :
    ∫ z₂, (boundaryProdSublevel δ).indicator (1 : ℂ × ℂ → ℝ) (z₁, z₂)
        ∂Complex.weightedDiskAreaMeasure β =
      1 / (β + 1) := by
  rw [Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
    (integrable_slice_boundaryProdSublevel β δ z₁), ← setIntegral_Ioo_zero_one_radial_weight β]
  refine setIntegral_congr_fun measurableSet_Ioo fun r₂ ⟨hr₂0, hr₂1⟩ ↦ ?_
  rw [inner_circleAverage_boundaryProdSublevel hr₁1 hr₂0 hr₂1 hz₁]
  have hcond : (1 - r₁ ^ 2) * (1 - r₂ ^ 2) ≤ δ := by
    have h1 : 0 < 1 - r₁ ^ 2 := by nlinarith
    have h2 : 1 - r₂ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  simp [hcond]

private lemma inner_integral_of_lt_R (β : ℝ) [Fact (-1 < β)] {δ r₁ : ℝ}
    (hδ0 : 0 < δ) (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hlt : δ < 1 - r₁ ^ 2)
    {z₁ : ℂ} (hz₁ : ‖z₁‖ = r₁) :
    ∫ z₂, (boundaryProdSublevel δ).indicator (1 : ℂ × ℂ → ℝ) (z₁, z₂)
        ∂Complex.weightedDiskAreaMeasure β =
      (δ / (1 - r₁ ^ 2)) ^ (β + 1) / (β + 1) := by
  have h1r : 0 < 1 - r₁ ^ 2 := by nlinarith
  have hfrac0 : 0 < δ / (1 - r₁ ^ 2) := div_pos hδ0 h1r
  have hfrac1 : δ / (1 - r₁ ^ 2) < 1 := (div_lt_one h1r).mpr hlt
  set a : ℝ := Real.sqrt (1 - δ / (1 - r₁ ^ 2))
  have ha_sq : a ^ 2 = 1 - δ / (1 - r₁ ^ 2) := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha1 : a < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  rw [Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
    (integrable_slice_boundaryProdSublevel β δ z₁)]
  have hcongr :
      ∫ r₂ in Ioo (0 : ℝ) 1, 2 * r₂ * (1 - r₂ ^ 2) ^ β *
          Real.circleAverage
            (fun z₂ : ℂ ↦ (boundaryProdSublevel δ).indicator (1 : ℂ × ℂ → ℝ) (z₁, z₂)) 0 r₂ =
        ∫ r₂ in Ioo (0 : ℝ) 1,
          (Ici a).indicator (fun r₂ : ℝ ↦ 2 * r₂ * (1 - r₂ ^ 2) ^ β) r₂ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r₂ ⟨hr₂0, hr₂1⟩ ↦ ?_
    rw [inner_circleAverage_boundaryProdSublevel hr₁1 hr₂0 hr₂1 hz₁]
    have hiff : (1 - r₁ ^ 2) * (1 - r₂ ^ 2) ≤ δ ↔ a ≤ r₂ := by
      rw [show (1 - r₁ ^ 2) * (1 - r₂ ^ 2) ≤ δ ↔ 1 - r₂ ^ 2 ≤ δ / (1 - r₁ ^ 2) by
        rw [le_div_iff₀' h1r]]
      exact ⟨fun h ↦ by nlinarith [ha_sq, ha0, hr₂0], fun h ↦ by nlinarith [ha_sq, ha0, hr₂0]⟩
    by_cases hcond : (1 - r₁ ^ 2) * (1 - r₂ ^ 2) ≤ δ
    · simp [hcond, indicator_of_mem (mem_Ici.mpr (hiff.mp hcond))]
    · simp [hcond, indicator_of_notMem (show r₂ ∉ Ici a by rwa [mem_Ici, ← hiff])]
  rw [hcongr, setIntegral_indicator measurableSet_Ici]
  have hinter : Ioo (0 : ℝ) 1 ∩ Ici a = Ico a 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    exact ⟨fun ⟨⟨_, hx1⟩, hxa⟩ ↦ ⟨hxa, hx1⟩, fun ⟨hxa, hx1⟩ ↦ ⟨⟨ha0.trans_le hxa, hx1⟩, hxa⟩⟩
  rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioo,
    setIntegral_Ioo_right_radial_weight β ha0 ha1, ha_sq]
  ring_nf

/-- Exact closed-form evaluation of the weighted Bergman volume of `boundaryProdSublevel δ`:
for every $\beta > -1$ and $\delta \in (0, 1]$,
$$(V_\beta)^{\mathrm{real}}(\{z \in \mathbb{D}^2 : (1 - |z_1|^2)(1 - |z_2|^2) \le \delta\})
  = \frac{\delta^{\beta + 1}}{\beta + 1}
    \left(\frac{1}{\beta + 1} + \log \frac{1}{\delta}\right).$$ -/
theorem weightedBidiscMeasure_boundaryProdSublevel_eq (β : ℝ) [Fact (-1 < β)]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Complex.weightedBidiscMeasure β).real (boundaryProdSublevel δ) =
      δ ^ (β + 1) / (β + 1) * (1 / (β + 1) + Real.log (1 / δ)) := by
  have hβ1 : 0 < β + 1 := by linarith [(Fact.out : -1 < β)]
  rcases eq_or_lt_of_le hδ1 with rfl | hδ1
  · have hbidisc :
        (Complex.weightedBidiscMeasure β).real Complex.bidisc =
          (Complex.weightedBidiscMeasure β).real univ := by
      rw [Measure.real, Measure.real]
      congr 1
      calc Complex.weightedBidiscMeasure β Complex.bidisc
          = (Complex.weightedBidiscMeasure β).restrict Complex.bidisc univ :=
              (Measure.restrict_apply_univ _).symm
        _ = Complex.weightedBidiscMeasure β univ := by
              rw [Complex.weightedBidiscMeasure_restrict_bidisc β]
    rw [boundaryProdSublevel_eq_bidisc_of_one_le le_rfl, hbidisc,
      Complex.weightedBidiscMeasure_real_univ β]
    simp [div_eq_mul_inv, pow_two]
  set R : ℝ := Real.sqrt (1 - δ)
  have hR_sq : R ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hR0 : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR1 : R < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  let ind : ℂ × ℂ → ℝ := (boundaryProdSublevel δ).indicator (1 : ℂ × ℂ → ℝ)
  have hind_int : Integrable ind
      ((Complex.weightedDiskAreaMeasure β).prod (Complex.weightedDiskAreaMeasure β)) := by
    rw [← Complex.weightedBidiscMeasure_eq_prod β]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_boundaryProdSublevel δ)
  let g : ℂ → ℝ := fun z₁ ↦ ∫ z₂, ind (z₁, z₂) ∂Complex.weightedDiskAreaMeasure β
  have hg_int : Integrable g (Complex.weightedDiskAreaMeasure β) := hind_int.integral_prod_left
  have hstep1 : (Complex.weightedBidiscMeasure β).real (boundaryProdSublevel δ) =
      ∫ r₁ in Ioo (0 : ℝ) 1,
        2 * r₁ * (1 - r₁ ^ 2) ^ β * Real.circleAverage g 0 r₁ := by
    rw [← integral_indicator_one (measurableSet_boundaryProdSublevel δ),
      Complex.weightedBidiscMeasure_eq_prod β, integral_prod ind hind_int,
      Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hg_int]
  have hsplit := setIntegral_Ioo_split hR0 hR1
    (Complex.integrableOn_radial_circleAverage_weighted hg_int)
  have hleft :
      ∫ r₁ in Ioo (0 : ℝ) R, 2 * r₁ * (1 - r₁ ^ 2) ^ β * Real.circleAverage g 0 r₁ =
        δ ^ (β + 1) / (β + 1) * Real.log (1 / δ) := by
    have hcongr :
        ∫ r₁ in Ioo (0 : ℝ) R, 2 * r₁ * (1 - r₁ ^ 2) ^ β * Real.circleAverage g 0 r₁ =
          ∫ r₁ in Ioo (0 : ℝ) R,
            (δ ^ (β + 1) / (β + 1)) * (2 * r₁ / (1 - r₁ ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r₁ ⟨hr₁0, hr₁R⟩ ↦ ?_
      have hr₁1 : r₁ < 1 := hr₁R.trans hR1
      have hlt : δ < 1 - r₁ ^ 2 := by nlinarith [hR_sq]
      have h1r : 0 < 1 - r₁ ^ 2 := by nlinarith
      have havg : Real.circleAverage g 0 r₁ = (δ / (1 - r₁ ^ 2)) ^ (β + 1) / (β + 1) :=
        circleAverage_eq_of_sphere fun z₁ hz₁ ↦
          inner_integral_of_lt_R β hδ0 hr₁0 hr₁1 hlt
            (by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr₁0] using hz₁)
      rw [havg, Real.div_rpow hδ0.le h1r.le, Real.rpow_add_one h1r.ne']
      have hpow_ne : (1 - r₁ ^ 2) ^ β ≠ 0 := (Real.rpow_pos_of_pos h1r β).ne'
      field_simp [h1r.ne', hpow_ne, hβ1.ne']
    rw [hcongr, integral_const_mul, setIntegral_Ioo_two_mul_div_one_sub_sq hR0 hR1, hR_sq]
    ring_nf
  have hright :
      ∫ r₁ in Ioo R 1, 2 * r₁ * (1 - r₁ ^ 2) ^ β * Real.circleAverage g 0 r₁ =
        δ ^ (β + 1) / (β + 1) * (1 / (β + 1)) := by
    have hcongr :
        ∫ r₁ in Ioo R 1, 2 * r₁ * (1 - r₁ ^ 2) ^ β * Real.circleAverage g 0 r₁ =
          ∫ r₁ in Ioo R 1, (2 * r₁ * (1 - r₁ ^ 2) ^ β) * (1 / (β + 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r₁ ⟨hr₁R, hr₁1⟩ ↦ ?_
      have hr₁0 : 0 < r₁ := hR0.trans hr₁R
      have hgt : 1 - r₁ ^ 2 ≤ δ := by nlinarith [hR_sq]
      have havg : Real.circleAverage g 0 r₁ = 1 / (β + 1) :=
        circleAverage_eq_of_sphere fun z₁ hz₁ ↦
          inner_integral_of_gt_R β hr₁0 hr₁1 hgt
            (by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr₁0] using hz₁)
      rw [havg]
    rw [hcongr, integral_mul_const, setIntegral_Ioo_right_radial_weight β hR0 hR1, hR_sq]
    ring_nf
  rw [hstep1, hsplit, hleft, hright]
  ring

/-- Extended nonnegative real (`ℝ≥0∞`) closed-form evaluation of the weighted Bergman volume of
`boundaryProdSublevel δ` for every $\beta > -1$ and $\delta \in (0, 1]$. -/
theorem weightedBidiscMeasure_boundaryProdSublevel_eq_ofReal (β : ℝ) [Fact (-1 < β)]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Complex.weightedBidiscMeasure β (boundaryProdSublevel δ) =
      ENNReal.ofReal (δ ^ (β + 1) / (β + 1) * (1 / (β + 1) + Real.log (1 / δ))) := by
  rw [← weightedBidiscMeasure_boundaryProdSublevel_eq β hδ0 hδ1, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end ExactVolume

/-! ### Two-Sided Volume Equivalences and Counterexample Near `δ = 1` -/

section VolumeEquivalence

/-- On any compact subinterval $(0, \delta_0]$ with $0 < \delta_0 < 1$, the weighted Bergman
volume of `boundaryProdSublevel δ` is comparable up to positive constants (depending only on
$\beta$ and $\delta_0$) to $\delta^{\beta + 1} \log(1/\delta)$, for every $\beta > -1$. -/
theorem lemma_vollema_on_Ioc (β : ℝ) [Fact (-1 < β)] {δ₀ : ℝ}
    (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        c₁ * (δ ^ (β + 1) * Real.log (1 / δ)) ≤
          (Complex.weightedBidiscMeasure β).real (boundaryProdSublevel δ) ∧
        (Complex.weightedBidiscMeasure β).real (boundaryProdSublevel δ) ≤
          c₂ * (δ ^ (β + 1) * Real.log (1 / δ)) := by
  have hβ1 : 0 < β + 1 := by linarith [(Fact.out : -1 < β)]
  have hlog₀ : 0 < Real.log (1 / δ₀) := Real.log_pos ((one_lt_div hδ₀0).mpr hδ₀1)
  refine ⟨1 / (β + 1), (1 / (β + 1)) * (1 + 1 / ((β + 1) * Real.log (1 / δ₀))),
    by positivity, by positivity, ?_⟩
  intro δ ⟨hδ0, hδle⟩
  rw [weightedBidiscMeasure_boundaryProdSublevel_eq β hδ0 (hδle.trans hδ₀1.le)]
  have hpow : 0 < δ ^ (β + 1) := Real.rpow_pos_of_pos hδ0 (β + 1)
  have hlog_ge : Real.log (1 / δ₀) ≤ Real.log (1 / δ) :=
    Real.log_le_log (one_div_pos.mpr hδ₀0) (one_div_le_one_div_of_le hδ0 hδle)
  constructor
  · have hsum : Real.log (1 / δ) ≤ 1 / (β + 1) + Real.log (1 / δ) := by
      linarith [div_pos one_pos hβ1]
    calc (1 / (β + 1)) * (δ ^ (β + 1) * Real.log (1 / δ))
        = δ ^ (β + 1) / (β + 1) * Real.log (1 / δ) := by ring
      _ ≤ δ ^ (β + 1) / (β + 1) * (1 / (β + 1) + Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  · have hbound : 1 / (β + 1) ≤ (1 / ((β + 1) * Real.log (1 / δ₀))) * Real.log (1 / δ) := by
      have h1 : 1 ≤ Real.log (1 / δ) / Real.log (1 / δ₀) := (one_le_div hlog₀).mpr hlog_ge
      calc 1 / (β + 1) = (1 / (β + 1)) * 1 := (mul_one _).symm
        _ ≤ (1 / (β + 1)) * (Real.log (1 / δ) / Real.log (1 / δ₀)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / ((β + 1) * Real.log (1 / δ₀))) * Real.log (1 / δ) := by
            field_simp [hβ1.ne', hlog₀.ne']
    have hsum : 1 / (β + 1) + Real.log (1 / δ) ≤
        (1 + 1 / ((β + 1) * Real.log (1 / δ₀))) * Real.log (1 / δ) := by
      linarith
    calc δ ^ (β + 1) / (β + 1) * (1 / (β + 1) + Real.log (1 / δ))
        ≤ δ ^ (β + 1) / (β + 1) *
            ((1 + 1 / ((β + 1) * Real.log (1 / δ₀))) * Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 / (β + 1)) * (1 + 1 / ((β + 1) * Real.log (1 / δ₀))) *
            (δ ^ (β + 1) * Real.log (1 / δ)) := by ring

/-- Globally on $(0, 1)$, for every $\beta > -1$, the weighted Bergman volume of
`boundaryProdSublevel δ` is comparable up to positive constants depending only on $\beta$ to
$\delta^{\beta + 1}(1 + \log(1/\delta))$. -/
theorem lemma_vollema_global (β : ℝ) [Fact (-1 < β)] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ δ ∈ Ioo (0 : ℝ) 1,
        c₁ * (δ ^ (β + 1) * (1 + Real.log (1 / δ))) ≤
          (Complex.weightedBidiscMeasure β).real (boundaryProdSublevel δ) ∧
        (Complex.weightedBidiscMeasure β).real (boundaryProdSublevel δ) ≤
          c₂ * (δ ^ (β + 1) * (1 + Real.log (1 / δ))) := by
  have hβ1 : 0 < β + 1 := by linarith [(Fact.out : -1 < β)]
  refine ⟨min (1 / (β + 1)) 1 / (β + 1), max (1 / (β + 1)) 1 / (β + 1),
    by positivity, by positivity, ?_⟩
  intro δ ⟨hδ0, hδ1⟩
  rw [weightedBidiscMeasure_boundaryProdSublevel_eq β hδ0 hδ1.le]
  have hpow : 0 < δ ^ (β + 1) := Real.rpow_pos_of_pos hδ0 (β + 1)
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  constructor
  · have hlow : min (1 / (β + 1)) 1 * (1 + Real.log (1 / δ)) ≤
        1 / (β + 1) + Real.log (1 / δ) := by
      nlinarith [min_le_left (1 / (β + 1)) 1, min_le_right (1 / (β + 1)) 1]
    calc min (1 / (β + 1)) 1 / (β + 1) * (δ ^ (β + 1) * (1 + Real.log (1 / δ)))
        = δ ^ (β + 1) / (β + 1) * (min (1 / (β + 1)) 1 * (1 + Real.log (1 / δ))) := by ring
      _ ≤ δ ^ (β + 1) / (β + 1) * (1 / (β + 1) + Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  · have hhigh : 1 / (β + 1) + Real.log (1 / δ) ≤
        max (1 / (β + 1)) 1 * (1 + Real.log (1 / δ)) := by
      nlinarith [le_max_left (1 / (β + 1)) 1, le_max_right (1 / (β + 1)) 1]
    calc δ ^ (β + 1) / (β + 1) * (1 / (β + 1) + Real.log (1 / δ))
        ≤ δ ^ (β + 1) / (β + 1) * (max (1 / (β + 1)) 1 * (1 + Real.log (1 / δ))) :=
          mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = max (1 / (β + 1)) 1 / (β + 1) * (δ ^ (β + 1) * (1 + Real.log (1 / δ))) := by ring

/-- Globally on $(0, 1)$, for every $\beta > -1$, the lower bound in Lemma 2.4 holds with
constant $c_1 = (\beta + 1)^{-1}$. -/
theorem lemma_vollema_global_lower (β : ℝ) [Fact (-1 < β)] :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ δ ∈ Ioo (0 : ℝ) 1,
      c₁ * (δ ^ (β + 1) * Real.log (1 / δ)) ≤
        (Complex.weightedBidiscMeasure β).real (boundaryProdSublevel δ) := by
  have hβ1 : 0 < β + 1 := by linarith [(Fact.out : -1 < β)]
  refine ⟨1 / (β + 1), by positivity, fun δ ⟨hδ0, hδ1⟩ ↦ ?_⟩
  rw [weightedBidiscMeasure_boundaryProdSublevel_eq β hδ0 hδ1.le]
  have hpow : 0 ≤ δ ^ (β + 1) := (Real.rpow_pos_of_pos hδ0 (β + 1)).le
  have hsum : Real.log (1 / δ) ≤ 1 / (β + 1) + Real.log (1 / δ) := by
    linarith [div_pos one_pos hβ1]
  calc (1 / (β + 1)) * (δ ^ (β + 1) * Real.log (1 / δ))
      = δ ^ (β + 1) / (β + 1) * Real.log (1 / δ) := by ring
    _ ≤ δ ^ (β + 1) / (β + 1) * (1 / (β + 1) + Real.log (1 / δ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Counterexample showing that for every $\beta > 0$ and every constant $C \in \mathbb{R}$,
there exists $\delta \in (0, 1)$ (close to $1$) at which the weighted Bergman volume of
`boundaryProdSublevel δ` strictly exceeds $C \delta^{\beta + 1} \log(1/\delta)$. -/
theorem lemma_vollema_counterexample (β : ℝ) (hβ : 0 < β) (C : ℝ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      C * (δ ^ (β + 1) * Real.log (1 / δ)) <
        (Complex.weightedBidiscMeasure β).real (boundaryProdSublevel δ) := by
  have : Fact (-1 < β) := ⟨by linarith⟩
  have hβ1 : 0 < β + 1 := by linarith
  set M : ℝ := max C 0 + 1
  have hM : 0 < M := by positivity
  have hCM : C < M := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
  set t : ℝ := 1 / ((β + 1) ^ 2 * M)
  have ht : 0 < t := by positivity
  have hδ0 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hδ1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  refine ⟨Real.exp (-t), ⟨hδ0, hδ1⟩, ?_⟩
  rw [weightedBidiscMeasure_boundaryProdSublevel_eq β hδ0 hδ1.le,
    show Real.log (1 / Real.exp (-t)) = t by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]]
  have hCt : C * t < 1 / (β + 1) ^ 2 := by
    have h1 : C * t < M * t := mul_lt_mul_of_pos_right hCM ht
    have h2 : M * t = 1 / (β + 1) ^ 2 := by dsimp only [t]; field_simp [hM.ne', hβ1.ne']
    linarith
  have hinner : C * t < (1 / (β + 1)) * (1 / (β + 1) + t) := by
    have heq : (1 / (β + 1)) * (1 / (β + 1) + t) = 1 / (β + 1) ^ 2 + t / (β + 1) := by
      field_simp [hβ1.ne']
    linarith [div_pos ht hβ1]
  calc C * (Real.exp (-t) ^ (β + 1) * t)
      = Real.exp (-t) ^ (β + 1) * (C * t) := by ring
    _ < Real.exp (-t) ^ (β + 1) * ((1 / (β + 1)) * (1 / (β + 1) + t)) :=
        mul_lt_mul_of_pos_left hinner (Real.rpow_pos_of_pos hδ0 (β + 1))
    _ = Real.exp (-t) ^ (β + 1) / (β + 1) * (1 / (β + 1) + t) := by ring

/-- Negation form of `lemma_vollema_counterexample`: for every $\beta > 0$, no positive constant
$c_2$ satisfies $V_\beta(\{z \in \mathbb{D}^2 : (1 - |z_1|^2)(1 - |z_2|^2) \le \delta\}) \le
c_2 \delta^{\beta + 1} \log(1/\delta)$ uniformly for all $\delta \in (0, 1)$. -/
theorem not_lemma_vollema_global_log (β : ℝ) (hβ : 0 < β) :
    ¬ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ δ ∈ Ioo (0 : ℝ) 1,
      (Complex.weightedBidiscMeasure β).real (boundaryProdSublevel δ) ≤
        c₂ * (δ ^ (β + 1) * Real.log (1 / δ)) := by
  rintro ⟨c₂, _, hc₂⟩
  obtain ⟨δ, hδ, hlt⟩ := lemma_vollema_counterexample β hβ c₂
  exact hlt.not_ge (hc₂ δ hδ)

end VolumeEquivalence

/-! ### Logarithmic Absorption and Geometric-Mean Carleson Volume Bound -/

section LogarithmicAbsorption

/-- Elementary logarithmic absorption inequality: for all $\varepsilon > 0$ and $\delta > 0$,
$\log(1/\delta) \le \varepsilon^{-1} \delta^{-\varepsilon}$. -/
theorem log_one_div_le_rpow_inv {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ0 : 0 < δ) :
    Real.log (1 / δ) ≤ (1 / ε) * δ ^ (-ε) := by
  have hlog_pow : Real.log (δ ^ (-ε)) = ε * Real.log (1 / δ) := by
    rw [Real.log_rpow hδ0, one_div, Real.log_inv]
    ring
  have hle : Real.log (δ ^ (-ε)) ≤ δ ^ (-ε) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hδ0 (-ε))).trans (sub_le_self _ zero_le_one)
  rw [hlog_pow] at hle
  calc Real.log (1 / δ) = (1 / ε) * (ε * Real.log (1 / δ)) := by field_simp [hε.ne']
    _ ≤ (1 / ε) * δ ^ (-ε) := mul_le_mul_of_nonneg_left hle (by positivity)

/-- Absorbing the logarithmic factor in the boundary-product volume estimate: for every
$\beta > 0$, $q > 0$, and $K > 0$, there exists $C > 0$ such that
$V_\beta(\{z \in \mathbb{D}^2 : (1 - |z_1|^2)(1 - |z_2|^2) \le (K\delta)^{1/q}\})
\le C \delta^{\beta / q}$ for all $\delta \in (0, 2)$. -/
theorem weightedBidiscMeasure_boundaryProdSublevel_le_rpow (β q : ℝ)
    (hβ : 0 < β) (hq : 0 < q) (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioo (0 : ℝ) 2,
      Complex.weightedBidiscMeasure β (boundaryProdSublevel ((K * δ) ^ (1 / q))) ≤
        ENNReal.ofReal (C * δ ^ (β / q)) := by
  have : Fact (-1 < β) := ⟨by linarith⟩
  have hβ1 : 0 < β + 1 := by linarith
  let C₀ : ℝ := (1 / (β + 1) + 1) / (β + 1)
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀ * K ^ (β / q), by positivity, fun δ hδ ↦ ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have hKδ : 0 < K * δ := mul_pos hK hδ0
  set t : ℝ := (K * δ) ^ (1 / q)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hKδ (1 / q)
  have ht_pow : t ^ β = K ^ (β / q) * δ ^ (β / q) := by
    dsimp only [t]
    rw [← Real.rpow_mul hKδ.le, show 1 / q * β = β / q by ring, Real.mul_rpow hK.le hδ0.le]
  by_cases hKδ1 : K * δ ≤ 1
  · have ht1 : t ≤ 1 := Real.rpow_le_one hKδ.le hKδ1 (by positivity)
    rw [weightedBidiscMeasure_boundaryProdSublevel_eq_ofReal β ht0 ht1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog : Real.log (1 / t) ≤ t ^ (-1 : ℝ) := by
      simpa using log_one_div_le_rpow_inv zero_lt_one ht0
    have h1le : 1 ≤ t ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      exact (one_le_inv₀ ht0).mpr ht1
    have hsum : 1 / (β + 1) + Real.log (1 / t) ≤ (1 / (β + 1) + 1) * t ^ (-1 : ℝ) := by
      have h1 : 1 / (β + 1) ≤ (1 / (β + 1)) * t ^ (-1 : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left h1le (by positivity : 0 ≤ 1 / (β + 1))
      linarith
    have hmul : t ^ (β + 1) * t ^ (-1 : ℝ) = t ^ β := by
      rw [← Real.rpow_add ht0]
      ring_nf
    calc t ^ (β + 1) / (β + 1) * (1 / (β + 1) + Real.log (1 / t))
        ≤ t ^ (β + 1) / (β + 1) * ((1 / (β + 1) + 1) * t ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C₀ * (t ^ (β + 1) * t ^ (-1 : ℝ)) := by dsimp only [C₀]; ring
      _ = C₀ * K ^ (β / q) * δ ^ (β / q) := by rw [hmul, ht_pow]; ring
  · push Not at hKδ1
    have hle_univ : Complex.weightedBidiscMeasure β (boundaryProdSublevel t) ≤
        ENNReal.ofReal (1 / (β + 1) ^ 2) := by
      rw [← Complex.weightedBidiscMeasure_univ β]
      exact measure_mono (subset_univ _)
    refine hle_univ.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1le : 1 ≤ K ^ (β / q) * δ ^ (β / q) := by
      rw [← Real.mul_rpow hK.le hδ0.le]
      exact Real.one_le_rpow hKδ1.le (by positivity)
    have hC0_ge : 1 / (β + 1) ^ 2 ≤ C₀ := by
      have heq : C₀ = 1 / (β + 1) ^ 2 + 1 / (β + 1) := by dsimp only [C₀]; field_simp [hβ1.ne']
      linarith [div_pos one_pos hβ1]
    calc 1 / (β + 1) ^ 2 ≤ C₀ * 1 := by linarith
      _ ≤ C₀ * (K ^ (β / q) * δ ^ (β / q)) := mul_le_mul_of_nonneg_left h1le hC₀.le
      _ = C₀ * K ^ (β / q) * δ ^ (β / q) := by ring

private lemma rpow_le_const_mul_rpow_of_le {δ a b : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ < 2) (hab : b ≤ a) :
    δ ^ a ≤ (2 ^ a / 2 ^ b) * δ ^ b := by
  have hle : (δ / 2) ^ a ≤ (δ / 2) ^ b :=
    Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hab
  rw [Real.div_rpow hδ0.le zero_le_two, Real.div_rpow hδ0.le zero_le_two] at hle
  have h2a : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos zero_lt_two a
  calc δ ^ a = (2 : ℝ) ^ a * (δ ^ a / (2 : ℝ) ^ a) := by field_simp [h2a.ne']
    _ ≤ (2 : ℝ) ^ a * (δ ^ b / (2 : ℝ) ^ b) := mul_le_mul_of_nonneg_left hle h2a.le
    _ = ((2 : ℝ) ^ a / (2 : ℝ) ^ b) * δ ^ b := by ring

/-- Geometric-mean Carleson volume bound: if a set $S \subseteq \mathbb{C}^2$ lies inside two
boundary-product sublevel sets with thresholds $(K_1 \delta_1)^{1/q_1}$ and
$(K_2 \delta_2)^{1/q_2}$ for $\delta_1, \delta_2 \in (0, 2)$, then
$V_\beta(S) \le C \delta_1^{\beta/(2q)} \delta_2^{\beta/(2q)}$ where $q = \max(q_1, q_2)$
and $C > 0$ depends only on $\beta, q_1, q_2, K_1, K_2$. -/
theorem weightedBidiscMeasure_preimage_le_of_two_bounds (β q₁ q₂ : ℝ)
    (hβ : 0 < β) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (K₁ K₂ : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (ℂ × ℂ)) (δ₁ δ₂ : ℝ),
      δ₁ ∈ Ioo (0 : ℝ) 2 → δ₂ ∈ Ioo (0 : ℝ) 2 →
      S ⊆ boundaryProdSublevel ((K₁ * δ₁) ^ (1 / q₁)) →
      S ⊆ boundaryProdSublevel ((K₂ * δ₂) ^ (1 / q₂)) →
      Complex.weightedBidiscMeasure β S ≤
        ENNReal.ofReal
          (C * (δ₁ ^ (β / (2 * max q₁ q₂)) * δ₂ ^ (β / (2 * max q₁ q₂)))) := by
  have : Fact (-1 < β) := ⟨by linarith⟩
  obtain ⟨C₁, hC₁, hvol₁⟩ :=
    weightedBidiscMeasure_boundaryProdSublevel_le_rpow β q₁ hβ hq₁ K₁ hK₁
  obtain ⟨C₂, hC₂, hvol₂⟩ :=
    weightedBidiscMeasure_boundaryProdSublevel_le_rpow β q₂ hβ hq₂ K₂ hK₂
  set q : ℝ := max q₁ q₂
  have hq : 0 < q := lt_of_lt_of_le hq₁ (le_max_left q₁ q₂)
  let A₁ : ℝ := (2 : ℝ) ^ (β / (2 * q₁)) / (2 : ℝ) ^ (β / (2 * q))
  let A₂ : ℝ := (2 : ℝ) ^ (β / (2 * q₂)) / (2 : ℝ) ^ (β / (2 * q))
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  refine ⟨Real.sqrt (C₁ * C₂) * A₁ * A₂, by positivity, ?_⟩
  intro S δ₁ δ₂ hδ₁ hδ₂ hS₁ hS₂
  have hδ₁0 : 0 < δ₁ := hδ₁.1
  have hδ₂0 : 0 < δ₂ := hδ₂.1
  set v : ℝ := (Complex.weightedBidiscMeasure β S).toReal
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hv_eq : Complex.weightedBidiscMeasure β S = ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hv₁ : v ≤ C₁ * δ₁ ^ (β / q₁) := by
    have h := (measure_mono hS₁).trans (hvol₁ δ₁ hδ₁)
    rw [hv_eq] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hv₂ : v ≤ C₂ * δ₂ ^ (β / q₂) := by
    have h := (measure_mono hS₂).trans (hvol₂ δ₂ hδ₂)
    rw [hv_eq] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hv_sq : v ^ 2 ≤ (C₁ * C₂) * (δ₁ ^ (β / q₁) * δ₂ ^ (β / q₂)) := by
    have hmul := mul_le_mul hv₁ hv₂ hv0 (by positivity)
    linarith
  have hv_sqrt : v ≤ Real.sqrt (C₁ * C₂) * (δ₁ ^ (β / (2 * q₁)) * δ₂ ^ (β / (2 * q₂))) := by
    have h1 := Real.sqrt_le_sqrt hv_sq
    rw [Real.sqrt_sq hv0, Real.sqrt_mul (mul_nonneg hC₁.le hC₂.le),
      Real.sqrt_mul (Real.rpow_nonneg hδ₁0.le _)] at h1
    have hs₁ : Real.sqrt (δ₁ ^ (β / q₁)) = δ₁ ^ (β / (2 * q₁)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ₁0.le]; congr 1; ring
    have hs₂ : Real.sqrt (δ₂ ^ (β / q₂)) = δ₂ ^ (β / (2 * q₂)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ₂0.le]; congr 1; ring
    rwa [hs₁, hs₂] at h1
  have hexp₁ : β / (2 * q) ≤ β / (2 * q₁) :=
    div_le_div_of_nonneg_left hβ.le (by positivity) (by linarith [le_max_left q₁ q₂])
  have hexp₂ : β / (2 * q) ≤ β / (2 * q₂) :=
    div_le_div_of_nonneg_left hβ.le (by positivity) (by linarith [le_max_right q₁ q₂])
  have hd₁ : δ₁ ^ (β / (2 * q₁)) ≤ A₁ * δ₁ ^ (β / (2 * q)) :=
    rpow_le_const_mul_rpow_of_le hδ₁0 hδ₁.2 hexp₁
  have hd₂ : δ₂ ^ (β / (2 * q₂)) ≤ A₂ * δ₂ ^ (β / (2 * q)) :=
    rpow_le_const_mul_rpow_of_le hδ₂0 hδ₂.2 hexp₂
  rw [hv_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc v ≤ Real.sqrt (C₁ * C₂) * (δ₁ ^ (β / (2 * q₁)) * δ₂ ^ (β / (2 * q₂))) := hv_sqrt
    _ ≤ Real.sqrt (C₁ * C₂) * ((A₁ * δ₁ ^ (β / (2 * q))) * (A₂ * δ₂ ^ (β / (2 * q)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact mul_le_mul hd₁ hd₂ (by positivity) (by positivity)
    _ = Real.sqrt (C₁ * C₂) * A₁ * A₂ * (δ₁ ^ (β / (2 * q)) * δ₂ ^ (β / (2 * q))) := by ring

end LogarithmicAbsorption

end Papers.arxiv_2509_04366
