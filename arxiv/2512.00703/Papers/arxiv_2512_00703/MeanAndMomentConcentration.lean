module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyue Cheng, Yalu Feng, "Concentration and
   relevant properties of Finsler metric measure manifolds", arXiv:2512.00703,
   https://arxiv.org/abs/2512.00703v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2512_00703.IrreversibleMetric
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Mean Deviation and Moment Concentration on Irreversible Metric Measure Spaces

This module formalizes the passage between median concentration and Bochner-mean concentration for
`1`-Lipschitz functions on irreversible metric measure spaces, mean-deviation characterizations of
normal and exponential concentration, and the quantitative relations between normal/exponential
concentration, `(p, q)`-moment concentration, and linear tail-decay under standard Lean axioms.

## Main declarations and source correspondence

- `arXiv:2512.00703`, §3, Proposition 3.2 (`\label{f-mean}`, eqs. `\label{3.2-1}`):
  `one_sub_measureReal_thickening_le_of_lipschitz_mean_tail`,
  `concentrationFunction_le_of_lipschitz_mean_tail`,
  `integrable_and_abs_integral_sub_le_of_tail_bound`, `measureReal_abs_sub_integral_ge_add_le`,
  `weibullGammaConst`, `weibullKappa`, `weibullMeanPrefactor`, `integral_mul_exp_neg_mul_rpow`,
  `measureReal_abs_sub_integral_ge_le_weibull_of_beta`,
  `measureReal_abs_sub_integral_ge_le_weibull`.
- `arXiv:2512.00703`, §3, Theorems 3.3 and 3.4: `integrable_of_mean_weibull_tail`,
  `lipschitz_mean_tail_of_hasNormalConcentrationWith`,
  `hasNormalConcentrationWith_of_lipschitz_mean_tail`,
  `hasNormalConcentration_iff_lipschitz_mean_tail`,
  `lipschitz_mean_tail_of_hasExponentialConcentrationWith`,
  `hasExponentialConcentrationWith_of_lipschitz_mean_tail`,
  `hasExponentialConcentration_iff_lipschitz_mean_tail`.
- `arXiv:2512.00703`, §3, Definitions 3.5 and 3.6:
  `HasMomentConcentrationWith`, `HasMomentConcentration`, `HasLinearTailDecayWith`,
  `HasLinearTailDecay`.
- `arXiv:2512.00703`, §3, Theorems 3.7–3.11:
  `exists_hasMomentConcentrationWith_two_of_hasNormalConcentration`,
  `hasMomentConcentration_two_of_hasNormalConcentration`,
  `hasLinearTailDecayWith_of_hasMomentConcentrationWith_one`,
  `hasLinearTailDecay_of_hasMomentConcentration_one`,
  `hasLinearTailDecayWith_of_hasMomentConcentrationWith_two`,
  `measureReal_le_inv_sqrt_mul_of_hasMomentConcentrationWith_two`,
  `measureReal_le_exp_sq_of_hasMomentConcentrationWith_two`,
  `hasNormalConcentration_of_forall_hasMomentConcentrationWith_two`,
  `exists_hasMomentConcentrationWith_one_of_hasExponentialConcentration`,
  `hasMomentConcentration_one_of_hasExponentialConcentration`,
  `hasLinearTailDecayWith_of_hasMomentConcentrationWith_one_one`,
  `measureReal_le_inv_mul_of_hasMomentConcentrationWith_one`,
  `measureReal_le_exp_of_hasMomentConcentrationWith_one`,
  `hasExponentialConcentration_of_forall_hasMomentConcentrationWith_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_00703

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Mean-deviation tails control thickenings and the concentration function -/

private lemma one_sub_measureReal_forwardThickening_le_of_mean_tail {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {β : ℝ → ℝ}
    (hmean : ∀ f : X → ℝ, IsIrrevLipschitz d 1 f → ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ β r)
    {A : Set X} (hA : MeasurableSet A) (hμA : 0 < μ.real A) {r : ℝ} (hr : 0 < r) :
    1 - μ.real (forwardThickening d A r) ≤ β (μ.real A * r) := by
  have hprob := hX.isProbability
  have hd := hX.isIrreversibleMetric
  have hAne : A.Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hμA
    exact lt_irrefl 0 hμA
  let f : X → ℝ := fun x ↦ min (sInf ((fun z ↦ d z x) '' A)) r
  have hf_lip : IsIrrevLipschitz d 1 f := isIrrevLipschitz_min_csInf_dist_right hd hAne r
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦
    le_min (Real.sInf_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ hd.nonneg z x) hr.le
  have hf_le_r : ∀ x, f x ≤ r := fun _ ↦ min_le_right _ _
  have hf_int : Integrable f μ := by
    refine Integrable.mono' (integrable_const r) (hf_lip.measurable hX).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]; exact hf_le_r x
  have hint_A : ∫ y in A, f y ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ le_antisymm ?_ (hf_nonneg x)
    have hbdd : BddBelow ((fun z ↦ d z x) '' A) := ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ hd.nonneg z x⟩
    exact (min_le_left _ _).trans (by simpa [hd.self x] using csInf_le hbdd ⟨x, hx, rfl⟩)
  have hint_compl : ∫ y in Aᶜ, f y ∂μ ≤ r * μ.real Aᶜ := by
    refine (setIntegral_mono_on hf_int.integrableOn
      (integrableOn_const (hs := measure_ne_top μ _)) hA.compl fun x _ ↦ hf_le_r x).trans_eq ?_
    simp [smul_eq_mul, mul_comm]
  have hint_le : ∫ y, f y ∂μ ≤ r * (1 - μ.real A) := by
    have hsplit := integral_add_compl hA hf_int
    have hsum := measureReal_add_measureReal_compl (μ := μ) hA
    rw [probReal_univ] at hsum; nlinarith
  have hsub : (forwardThickening d A r)ᶜ ⊆ {x : X | μ.real A * r ≤ |f x - ∫ y, f y ∂μ|} := by
    intro x hx
    have hge : r ≤ sInf ((fun z ↦ d z x) '' A) := by
      by_contra hlt
      exact hx ((mem_forwardThickening_iff_csInf_lt hd.nonneg hAne).mpr (lt_of_not_ge hlt))
    have hfx : f x = r := min_eq_right hge
    exact mem_ofPred.mpr ((le_abs_self _).trans' (by nlinarith))
  have hopens := hX.opensMeasurable
  have hsum_th := measureReal_add_measureReal_compl (μ := μ)
    (measurableSet_forwardThickening hd.nonneg hX.continuous_dist A r)
  rw [probReal_univ] at hsum_th
  linarith [measureReal_mono hsub (measure_ne_top μ _),
    hmean f hf_lip (μ.real A * r) (mul_pos hμA hr)]

/-- If every `1`-Lipschitz function satisfies `μ.real {x | r ≤ |f x - ∫ f ∂μ|} ≤ β r` for all
`0 < r`, then both `1 - μ.real (forwardThickening d A r)` and
`1 - μ.real (backwardThickening d A r)` are bounded by `β (μ.real A * r)` whenever
`MeasurableSet A`, `0 < μ.real A`, and `0 < r`. -/
theorem one_sub_measureReal_thickening_le_of_lipschitz_mean_tail {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {β : ℝ → ℝ}
    (hmean : ∀ f : X → ℝ, IsIrrevLipschitz d 1 f → ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ β r)
    {A : Set X} (hA : MeasurableSet A) (hμA : 0 < μ.real A) {r : ℝ} (hr : 0 < r) :
    1 - μ.real (forwardThickening d A r) ≤ β (μ.real A * r) ∧
      1 - μ.real (backwardThickening d A r) ≤ β (μ.real A * r) := by
  refine ⟨one_sub_measureReal_forwardThickening_le_of_mean_tail hX hmean hA hμA hr, ?_⟩
  have hmean_rev : ∀ g : X → ℝ, IsIrrevLipschitz (fun x z ↦ d z x) 1 g → ∀ s : ℝ, 0 < s →
      μ.real {x : X | s ≤ |g x - ∫ y, g y ∂μ|} ≤ β s := by
    intro g hg s hs
    have hset : {x : X | s ≤ |-g x - ∫ y, -g y ∂μ|} = {x : X | s ≤ |g x - ∫ y, g y ∂μ|} := by
      ext x; simp only [mem_ofPred_eq, integral_neg]
      rw [show -g x - -∫ y, g y ∂μ = -(g x - ∫ y, g y ∂μ) by ring, abs_neg]
    simpa [hset] using hmean (fun x ↦ -g x) (isIrrevLipschitz_neg_iff.mpr hg) s hs
  simpa [backwardThickening_eq_forwardThickening_reverse] using
    one_sub_measureReal_forwardThickening_le_of_mean_tail hX.reverse hmean_rev hA hμA hr

/-- Under an antitone `1`-Lipschitz mean-deviation bound `β` on `(0, ∞)`, the concentration
function satisfies `concentrationFunction d μ r ≤ β (r / 2)` for every `0 < r`. -/
theorem concentrationFunction_le_of_lipschitz_mean_tail {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {β : ℝ → ℝ} (hβ_anti : AntitoneOn β (Ioi 0))
    (hmean : ∀ f : X → ℝ, IsIrrevLipschitz d 1 f → ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ β r)
    {r : ℝ} (hr : 0 < r) :
    concentrationFunction d μ r ≤ β (r / 2) := by
  have hprob := hX.isProbability
  rw [concentrationFunction_le_iff]
  intro A hA hμA
  have hμA_pos : 0 < μ.real A := by linarith
  rcases one_sub_measureReal_thickening_le_of_lipschitz_mean_tail hX hmean hA hμA_pos hr with
    ⟨hf, hb⟩
  have hβ_le : β (μ.real A * r) ≤ β (r / 2) :=
    hβ_anti (mem_Ioi.mpr (half_pos hr)) (mem_Ioi.mpr (mul_pos hμA_pos hr)) (by nlinarith)
  have h1 : 1 - μ.real (forwardThickening d A r) ≤ β (r / 2) := hf.trans hβ_le
  have h2 : 1 - μ.real (backwardThickening d A r) ≤ β (r / 2) := hb.trans hβ_le
  rcases min_cases (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) with
    ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith

/-! ### Layer-cake mean-median comparison and Weibull tail transfer -/

/-- Layer-cake integrability and mean-centering estimate: if `f` is measurable on a probability
space and `μ.real {x | r ≤ |f x - m|} ≤ β r` for an integrable nonnegative `β` on `(0, ∞)`, then
`f` is Bochner integrable and `|∫ x, f x ∂μ - m| ≤ ∫ r in Ioi 0, β r`. -/
theorem integrable_and_abs_integral_sub_le_of_tail_bound {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {m : ℝ} {β : ℝ → ℝ} (hβ_int : IntegrableOn β (Ioi 0) volume)
    (hβ_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ β r)
    (htail : ∀ r : ℝ, 0 < r → μ.real {x : X | r ≤ |f x - m|} ≤ β r) :
    Integrable f μ ∧ |∫ x, f x ∂μ - m| ≤ ∫ r in Ioi 0, β r := by
  let g : X → ℝ := fun x ↦ |f x - m|
  have hg_meas : Measurable g :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp hf
  have hle_lint : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ∫⁻ r in Ioi 0, ENNReal.ofReal (β r) := by
    rw [lintegral_eq_lintegral_meas_lt μ
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hg_meas.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
    calc
      μ {x : X | r < g x} ≤ μ {x : X | r ≤ g x} :=
        measure_mono fun _ hx ↦ (mem_ofPred.mp hx).le
      _ = ENNReal.ofReal (μ.real {x : X | r ≤ g x}) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ ENNReal.ofReal (β r) := ENNReal.ofReal_le_ofReal (htail r (mem_Ioi.mp hr))
  have hβ_ae_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] β :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ hβ_nonneg r (mem_Ioi.mp hr)
  have hβ_lint_eq : ∫⁻ r in Ioi 0, ENNReal.ofReal (β r) = ENNReal.ofReal (∫ r in Ioi 0, β r) :=
    (ofReal_integral_eq_lintegral_ofReal hβ_int hβ_ae_nn).symm
  have hsub_int : Integrable (fun x ↦ f x - m) μ := by
    refine ⟨(hf.sub measurable_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : (fun x ↦ ENNReal.ofReal ‖f x - m‖) = fun x ↦ ENNReal.ofReal (g x) := by
      ext x; simp [g, Real.norm_eq_abs]
    rw [heq]
    exact lt_of_le_of_lt (hle_lint.trans_eq hβ_lint_eq) ENNReal.ofReal_lt_top
  have hf_int : Integrable f μ :=
    (hsub_int.add (integrable_const m)).congr
      (Filter.Eventually.of_forall fun x ↦ sub_add_cancel (f x) m)
  refine ⟨hf_int, ?_⟩
  have hg_integral_eq : ENNReal.ofReal (∫ x, g x ∂μ) = ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hsub_int.norm
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hint_β_nn : 0 ≤ ∫ r in Ioi 0, β r :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦ hβ_nonneg r (mem_Ioi.mp hr)
  have hofReal_le : ENNReal.ofReal (∫ x, g x ∂μ) ≤ ENNReal.ofReal (∫ r in Ioi 0, β r) := by
    rw [hg_integral_eq, ← hβ_lint_eq]; exact hle_lint
  have hg_le : ∫ x, g x ∂μ ≤ ∫ r in Ioi 0, β r := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hofReal_le
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal hint_β_nn] at h
  have hmean_sub : ∫ x, (f x - m) ∂μ = ∫ x, f x ∂μ - m := by
    rw [integral_sub hf_int (integrable_const m), integral_const, probReal_univ, one_smul]
  calc
    |∫ x, f x ∂μ - m| = |∫ x, (f x - m) ∂μ| := by rw [hmean_sub]
    _ ≤ ∫ x, |f x - m| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ r in Ioi 0, β r := hg_le

/-- Shifted mean-deviation inequality from a median tail bound: for every `0 < r`,
`μ.real {x | r + ∫_(0,∞) β ≤ |f x - ∫ f ∂μ|} ≤ β r`. -/
theorem measureReal_abs_sub_integral_ge_add_le {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {f : X → ℝ} (hf : IsIrrevLipschitz d 1 f)
    {m : ℝ} {β : ℝ → ℝ} (hβ_int : IntegrableOn β (Ioi 0) volume)
    (hβ_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ β r)
    (htail : ∀ r : ℝ, 0 < r → μ.real {x : X | r ≤ |f x - m|} ≤ β r)
    {r : ℝ} (hr : 0 < r) :
    μ.real {x : X | r + (∫ s in Ioi 0, β s) ≤ |f x - ∫ y, f y ∂μ|} ≤ β r := by
  have hprob := hX.isProbability
  have hbar := (integrable_and_abs_integral_sub_le_of_tail_bound (hf.measurable hX)
    hβ_int hβ_nonneg htail).2
  refine (measureReal_mono fun x hx ↦ ?_).trans (htail r hr)
  have hx' : r + (∫ s in Ioi 0, β s) ≤ |f x - ∫ y, f y ∂μ| := mem_ofPred.mp hx
  have htri : |f x - ∫ y, f y ∂μ| ≤ |f x - m| + |∫ y, f y ∂μ - m| := by
    rw [show f x - ∫ y, f y ∂μ = (f x - m) - (∫ y, f y ∂μ - m) by ring]
    exact abs_sub _ _
  exact mem_ofPred.mpr (by linarith)

/-- Gamma factor `\mathfrak{c}_p = \Gamma(1 / p + 1)` appearing in Weibull tail integration. -/
noncomputable def weibullGammaConst (p : ℝ) : ℝ := Real.Gamma (1 / p + 1)

theorem weibullGammaConst_def (p : ℝ) : weibullGammaConst p = Real.Gamma (1 / p + 1) := by rfl

@[simp, grind =]
theorem weibullGammaConst_apply (p : ℝ) : weibullGammaConst p = Real.Gamma (1 / p + 1) := by rfl

/-- Exponent factor `\kappa_p = \min(1, 2^{1 - p})` in the Weibull mean-deviation inequality. -/
noncomputable def weibullKappa (p : ℝ) : ℝ := min 1 ((2 : ℝ) ^ (1 - p))

theorem weibullKappa_def (p : ℝ) : weibullKappa p = min 1 ((2 : ℝ) ^ (1 - p)) := by rfl

@[simp, grind =]
theorem weibullKappa_apply (p : ℝ) : weibullKappa p = min 1 ((2 : ℝ) ^ (1 - p)) := by rfl

/-- Prefactor `C' = \max(C, 1) \exp(\mathfrak{c}_p^p C^p)` in the Weibull mean-deviation
inequality. -/
noncomputable def weibullMeanPrefactor (C p : ℝ) : ℝ :=
  max C 1 * Real.exp (weibullGammaConst p ^ p * C ^ p)

theorem weibullMeanPrefactor_def (C p : ℝ) :
    weibullMeanPrefactor C p = max C 1 * Real.exp (weibullGammaConst p ^ p * C ^ p) := by rfl

@[simp, grind =]
theorem weibullMeanPrefactor_apply (C p : ℝ) :
    weibullMeanPrefactor C p = max C 1 * Real.exp (weibullGammaConst p ^ p * C ^ p) := by rfl

/-- Integrability of `r ↦ C * exp (-c * r ^ p)` on `(0, ∞)` for `0 < c` and `0 < p`. -/
theorem integrableOn_mul_exp_neg_mul_rpow {C c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    IntegrableOn (fun r : ℝ ↦ C * Real.exp (-c * r ^ p)) (Ioi 0) volume := by
  have heq := integral_exp_neg_mul_rpow hp hc
  have hpos : 0 < c ^ (-1 / p) * Real.Gamma (1 / p + 1) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.Gamma_pos_of_pos (by positivity))
  have hint : IntegrableOn (fun r : ℝ ↦ Real.exp (-c * r ^ p)) (Ioi 0) volume := by
    by_contra hni
    rw [integral_undef hni] at heq
    exact hpos.ne heq
  exact hint.const_mul C

/-- Exact value of the Weibull tail integral `\int_0^\infty C e^{-c r^p} dr`. -/
theorem integral_mul_exp_neg_mul_rpow {C c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∫ r in Ioi (0 : ℝ), C * Real.exp (-c * r ^ p) =
      C * c ^ (-(1 / p)) * weibullGammaConst p := by
  rw [integral_const_mul, integral_exp_neg_mul_rpow hp hc, weibullGammaConst_apply,
    show -(1 / p) = -1 / p by ring, mul_assoc]

private lemma add_rpow_le_max_mul_rpow_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ max 1 ((2 : ℝ) ^ (p - 1)) * (a ^ p + b ^ p) := by
  by_cases hab : a + b = 0
  · simp [show a = 0 by linarith, show b = 0 by linarith, Real.zero_rpow hp.ne']
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hnn : 0 ≤ a ^ p + b ^ p := add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)
    by_cases hp1 : p ≤ 1
    · have hfrac : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → u ≤ u ^ p := by
        intro u hu0 hu1
        rcases eq_or_lt_of_le hu0 with rfl | hu_pos
        · simp [Real.zero_rpow hp.ne']
        · simpa using Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hp1
      have h1 : a / (a + b) ≤ a ^ p / (a + b) ^ p := by
        rw [← Real.div_rpow ha hab_pos.le]
        exact hfrac (div_nonneg ha hab_pos.le) (div_le_one_of_le₀ (by linarith) hab_pos.le)
      have h2 : b / (a + b) ≤ b ^ p / (a + b) ^ p := by
        rw [← Real.div_rpow hb hab_pos.le]
        exact hfrac (div_nonneg hb hab_pos.le) (div_le_one_of_le₀ (by linarith) hab_pos.le)
      have hsum : 1 ≤ (a ^ p + b ^ p) / (a + b) ^ p := by
        have hadd : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
        linarith [show a ^ p / (a + b) ^ p + b ^ p / (a + b) ^ p =
          (a ^ p + b ^ p) / (a + b) ^ p from (add_div _ _ _).symm]
      have hsubadd : (a + b) ^ p ≤ a ^ p + b ^ p := by
        linarith [(le_div_iff₀ (Real.rpow_pos_of_pos hab_pos p)).mp hsum]
      exact hsubadd.trans (le_mul_of_one_le_left hnn (le_max_left 1 _))
    · have hp1' : 1 ≤ p := le_of_not_ge hp1
      have hconv := (convexOn_rpow hp1').2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      rw [show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring,
        Real.div_rpow hab_pos.le zero_le_two] at hconv
      have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two p)).mp hconv
      have hpow : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
        calc
          (2 : ℝ) ^ p = (2 : ℝ) ^ (1 + (p - 1)) := by ring_nf
          _ = 2 * (2 : ℝ) ^ (p - 1) := by rw [Real.rpow_add zero_lt_two, Real.rpow_one]
      have hrhs : (1 / 2 * a ^ p + 1 / 2 * b ^ p) * (2 : ℝ) ^ p =
          (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by rw [hpow]; ring
      rw [hrhs] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hnn)

/-- Stretched-exponential / Weibull transfer from median deviations to mean deviations: if
`μ.real {x | r ≤ |f x - m|} ≤ β r ≤ C * exp (-c * r ^ p)` for an integrable nonnegative `β` on
`(0, ∞)`, then `f` is Bochner integrable and
`μ.real {x | r ≤ |f x - ∫ f ∂μ|} ≤ weibullMeanPrefactor C p * exp (-weibullKappa p * c * r ^ p)`
for all `0 < r`. -/
theorem measureReal_abs_sub_integral_ge_le_weibull_of_beta {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {f : X → ℝ} (hf : IsIrrevLipschitz d 1 f)
    {m : ℝ} {β : ℝ → ℝ} (hβ_int : IntegrableOn β (Ioi 0) volume)
    (hβ_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ β r)
    (htail : ∀ r : ℝ, 0 < r → μ.real {x : X | r ≤ |f x - m|} ≤ β r)
    {C c p : ℝ} (hC : 0 < C) (hc : 0 < c) (hp : 0 < p)
    (hβ_le : ∀ r : ℝ, 0 < r → β r ≤ C * Real.exp (-c * r ^ p)) :
    Integrable f μ ∧ ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤
        weibullMeanPrefactor C p * Real.exp (-weibullKappa p * c * r ^ p) := by
  have hprob := hX.isProbability
  have hf_int := (integrable_and_abs_integral_sub_le_of_tail_bound (hf.measurable hX)
    hβ_int hβ_nonneg htail).1
  refine ⟨hf_int, fun r hr ↦ ?_⟩
  let βbar : ℝ := ∫ s in Ioi 0, β s
  have hβbar_nn : 0 ≤ βbar :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hβ_nonneg s (mem_Ioi.mp hs)
  have hβbar_le : βbar ≤ C * c ^ (-(1 / p)) * weibullGammaConst p := by
    calc
      βbar ≤ ∫ s in Ioi 0, C * Real.exp (-c * s ^ p) :=
        setIntegral_mono_on hβ_int (integrableOn_mul_exp_neg_mul_rpow hc hp)
          measurableSet_Ioi fun s hs ↦ hβ_le s (mem_Ioi.mp hs)
      _ = C * c ^ (-(1 / p)) * weibullGammaConst p := integral_mul_exp_neg_mul_rpow hc hp
  have hcβbar : c * βbar ^ p ≤ weibullGammaConst p ^ p * C ^ p := by
    have hγ_pos : 0 < weibullGammaConst p := by
      rw [weibullGammaConst_apply]; exact Real.Gamma_pos_of_pos (by positivity)
    have hpow := Real.rpow_le_rpow hβbar_nn hβbar_le hp.le
    rw [Real.mul_rpow (mul_nonneg hC.le (Real.rpow_nonneg hc.le _)) hγ_pos.le,
      Real.mul_rpow hC.le (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hc.le,
      show -(1 / p) * p = -1 by field_simp [hp.ne'], Real.rpow_neg_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hc.le
    have hcancel : c * (C ^ p * c⁻¹ * weibullGammaConst p ^ p) =
        weibullGammaConst p ^ p * C ^ p := by field_simp [hc.ne']
    linarith
  have hκ_pos : 0 < weibullKappa p := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
  have hκ_le_one : weibullKappa p ≤ 1 := min_le_left 1 _
  by_cases hrle : r ≤ βbar
  · have hrp : r ^ p ≤ βbar ^ p := Real.rpow_le_rpow hr.le hrle hp.le
    have h1 : weibullKappa p * c * r ^ p ≤ c * βbar ^ p := by
      calc
        weibullKappa p * c * r ^ p ≤ 1 * c * r ^ p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hκ_le_one hc.le) (Real.rpow_nonneg hr.le p)
        _ = c * r ^ p := by ring
        _ ≤ c * βbar ^ p := mul_le_mul_of_nonneg_left hrp hc.le
    have hexp_ge_one : 1 ≤ Real.exp (weibullGammaConst p ^ p * C ^ p -
        weibullKappa p * c * r ^ p) := Real.one_le_exp (by linarith)
    calc
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ 1 := measureReal_le_one
      _ ≤ max C 1 * Real.exp (weibullGammaConst p ^ p * C ^ p - weibullKappa p * c * r ^ p) :=
        one_le_mul_of_one_le_of_one_le (le_max_right C 1) hexp_ge_one
      _ = weibullMeanPrefactor C p * Real.exp (-weibullKappa p * c * r ^ p) := by
        rw [weibullMeanPrefactor_apply, sub_eq_add_neg, Real.exp_add, ← mul_assoc]
        congr 2; ring
  · have hs_pos : 0 < r - βbar := sub_pos.mpr (lt_of_not_ge hrle)
    have hshift := measureReal_abs_sub_integral_ge_add_le hX hf hβ_int hβ_nonneg htail hs_pos
    have hadd_eq : r - βbar + βbar = r := sub_add_cancel r βbar
    rw [hadd_eq] at hshift
    have hpow_ineq := add_rpow_le_max_mul_rpow_add hs_pos.le hβbar_nn hp
    rw [hadd_eq] at hpow_ineq
    have hκ_inv : weibullKappa p * max 1 ((2 : ℝ) ^ (p - 1)) = 1 := by
      rw [weibullKappa_apply]
      by_cases h : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 1)
      · have h' : (2 : ℝ) ^ (1 - p) ≤ 1 := by
          rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg zero_le_two]
          exact inv_le_one_of_one_le₀ h
        rw [max_eq_right h, min_eq_right h', show 1 - p = -(p - 1) by ring,
          Real.rpow_neg zero_le_two, inv_mul_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne']
      · have hlt : (2 : ℝ) ^ (p - 1) ≤ 1 := (lt_of_not_ge h).le
        have h' : 1 ≤ (2 : ℝ) ^ (1 - p) := by
          rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg zero_le_two]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos zero_lt_two _)).mpr hlt
        rw [max_eq_left hlt, min_eq_left h', mul_one]
    have hκ_rpow : weibullKappa p * r ^ p ≤ (r - βbar) ^ p + βbar ^ p := by
      have h := mul_le_mul_of_nonneg_left hpow_ineq hκ_pos.le
      rwa [← mul_assoc, hκ_inv, one_mul] at h
    have hexp_le : -c * (r - βbar) ^ p ≤
        weibullGammaConst p ^ p * C ^ p + (-weibullKappa p * c * r ^ p) := by
      have h1 : c * (weibullKappa p * r ^ p - βbar ^ p) ≤ c * (r - βbar) ^ p :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
      nlinarith
    calc
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ β (r - βbar) := hshift
      _ ≤ C * Real.exp (-c * (r - βbar) ^ p) := hβ_le (r - βbar) hs_pos
      _ ≤ max C 1 * Real.exp (weibullGammaConst p ^ p * C ^ p + (-weibullKappa p * c * r ^ p)) :=
        mul_le_mul (le_max_left C 1) (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _)
          (hC.le.trans (le_max_left C 1))
      _ = weibullMeanPrefactor C p * Real.exp (-weibullKappa p * c * r ^ p) := by
        rw [weibullMeanPrefactor_apply, Real.exp_add, ← mul_assoc]

/-- Direct Weibull median-to-mean transfer when
`μ.real {x | r ≤ |f x - m|} ≤ C * exp (-c * r ^ p)` for all `0 < r`. -/
theorem measureReal_abs_sub_integral_ge_le_weibull {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {f : X → ℝ} (hf : IsIrrevLipschitz d 1 f)
    {m C c p : ℝ} (hC : 0 < C) (hc : 0 < c) (hp : 0 < p)
    (htail : ∀ r : ℝ, 0 < r → μ.real {x : X | r ≤ |f x - m|} ≤ C * Real.exp (-c * r ^ p)) :
    Integrable f μ ∧ ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤
        weibullMeanPrefactor C p * Real.exp (-weibullKappa p * c * r ^ p) :=
  measureReal_abs_sub_integral_ge_le_weibull_of_beta hX hf
    (integrableOn_mul_exp_neg_mul_rpow hc hp)
    (fun _ _ ↦ mul_nonneg hC.le (Real.exp_nonneg _)) htail hC hc hp (fun _ _ ↦ le_rfl)

/-! ### Characterizations of normal and exponential concentration -/

/-- Any measurable function satisfying a Weibull tail bound around its Bochner integral is
automatically Bochner integrable. -/
theorem integrable_of_mean_weibull_tail {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {C c p : ℝ} (hC : 0 < C) (hc : 0 < c) (hp : 0 < p)
    (htail : ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ C * Real.exp (-c * r ^ p)) :
    Integrable f μ :=
  (integrable_and_abs_integral_sub_le_of_tail_bound hf
    (integrableOn_mul_exp_neg_mul_rpow hc hp)
    (fun _ _ ↦ mul_nonneg hC.le (Real.exp_nonneg _)) htail).1

/-- Quantitative normal concentration around the mean: `HasNormalConcentrationWith d μ C c`
implies that every `1`-Lipschitz `f` is integrable and satisfies
`μ.real {x | r ≤ |f x - ∫ f ∂μ|} ≤ max (2 * C) 1 * exp (4 * Γ(3/2)^2 * C^2) * exp (-(c/2) * r^2)`
for all `0 < r`. -/
theorem lipschitz_mean_tail_of_hasNormalConcentrationWith {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C c : ℝ}
    (hconc : HasNormalConcentrationWith d μ C c) {f : X → ℝ} (hf : IsIrrevLipschitz d 1 f) :
    Integrable f μ ∧ ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤
        max (2 * C) 1 * Real.exp (4 * Real.Gamma (3 / 2) ^ 2 * C ^ 2) *
          Real.exp (-(c / 2) * r ^ 2) := by
  have hprob := hX.isProbability
  rcases exists_isMedian μ (hf.measurable hX) with ⟨m, hm⟩
  have hmed_tail : ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - m|} ≤ (2 * C) * Real.exp (-c * r ^ (2 : ℝ)) := by
    intro r hr
    have h1 := measureReal_abs_sub_median_ge_le hX zero_lt_one hf hm hr
    rw [div_one] at h1; rw [Real.rpow_two]; linarith [hconc.bound hr]
  rcases measureReal_abs_sub_integral_ge_le_weibull hX hf
    (mul_pos zero_lt_two hconc.C_pos) hconc.c_pos zero_lt_two hmed_tail with ⟨hf_int, hmean⟩
  refine ⟨hf_int, fun r hr ↦ (hmean r hr).trans_eq ?_⟩
  have hκ : weibullKappa 2 = 1 / 2 := by
    rw [weibullKappa_apply, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]; norm_num
  have hγ : weibullGammaConst 2 ^ (2 : ℝ) * (2 * C) ^ (2 : ℝ) =
      4 * Real.Gamma (3 / 2) ^ 2 * C ^ 2 := by
    rw [weibullGammaConst_apply, show (1 : ℝ) / 2 + 1 = 3 / 2 by ring, Real.rpow_two,
      Real.rpow_two]
    ring
  rw [weibullMeanPrefactor_apply, hκ, hγ, Real.rpow_two]; ring_nf

/-- Quantitative converse for normal concentration: sub-Gaussian mean-deviation tails with
constants `C', c' > 0` imply `HasNormalConcentrationWith d μ C' (c' / 4)`. -/
theorem hasNormalConcentrationWith_of_lipschitz_mean_tail {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C' c' : ℝ} (hC' : 0 < C') (hc' : 0 < c')
    (hmean : ∀ f : X → ℝ, IsIrrevLipschitz d 1 f → ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ C' * Real.exp (-c' * r ^ 2)) :
    HasNormalConcentrationWith d μ C' (c' / 4) := by
  refine hasNormalConcentrationWith_iff.mpr ⟨hC', by positivity, fun r hr ↦ ?_⟩
  have hanti : AntitoneOn (fun s : ℝ ↦ C' * Real.exp (-c' * s ^ 2)) (Ioi 0) := by
    intro s₁ hs₁ s₂ _ hs
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC'.le
    have hsq : s₁ ^ 2 ≤ s₂ ^ 2 := sq_le_sq' (by linarith [mem_Ioi.mp hs₁]) hs
    nlinarith
  refine (concentrationFunction_le_of_lipschitz_mean_tail hX hanti hmean hr).trans_eq ?_
  congr 2; ring

/-- Equivalence between normal concentration and sub-Gaussian mean-deviation bounds for all
`1`-Lipschitz functions on an irreversible metric measure space. -/
theorem hasNormalConcentration_iff_lipschitz_mean_tail {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) :
    HasNormalConcentration d μ ↔
      ∃ C' > 0, ∃ c' > 0, ∀ f : X → ℝ, IsIrrevLipschitz d 1 f → ∀ r : ℝ, 0 < r →
        μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ C' * Real.exp (-c' * r ^ 2) := by
  constructor
  · intro h
    rcases hasNormalConcentration_iff.mp h with ⟨C, c, hconc⟩
    refine ⟨max (2 * C) 1 * Real.exp (4 * Real.Gamma (3 / 2) ^ 2 * C ^ 2), ?_, c / 2,
      half_pos hconc.c_pos, fun f hf r hr ↦
        (lipschitz_mean_tail_of_hasNormalConcentrationWith hX hconc hf).2 r hr⟩
    exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos _)
  · rintro ⟨C', hC', c', hc', hmean⟩
    exact (hasNormalConcentrationWith_of_lipschitz_mean_tail
      hX hC' hc' hmean).hasNormalConcentration

/-- Quantitative exponential concentration around the mean:
`HasExponentialConcentrationWith d μ C c` implies that every `1`-Lipschitz `f` is integrable and
satisfies both the sharp rate `c` and half rate `c / 2` exponential tail bounds with prefactor
`max (2 * C) 1 * exp (2 * C)`. -/
theorem lipschitz_mean_tail_of_hasExponentialConcentrationWith {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C c : ℝ}
    (hconc : HasExponentialConcentrationWith d μ C c) {f : X → ℝ} (hf : IsIrrevLipschitz d 1 f) :
    Integrable f μ ∧
      (∀ r : ℝ, 0 < r →
        μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤
          max (2 * C) 1 * Real.exp (2 * C) * Real.exp (-c * r)) ∧
      (∀ r : ℝ, 0 < r →
        μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤
          max (2 * C) 1 * Real.exp (2 * C) * Real.exp (-(c / 2) * r)) := by
  have hprob := hX.isProbability
  rcases exists_isMedian μ (hf.measurable hX) with ⟨m, hm⟩
  have hmed_tail : ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - m|} ≤ (2 * C) * Real.exp (-c * r ^ (1 : ℝ)) := by
    intro r hr
    have h1 := measureReal_abs_sub_median_ge_le hX zero_lt_one hf hm hr
    rw [div_one] at h1; rw [Real.rpow_one]; linarith [hconc.bound hr]
  rcases measureReal_abs_sub_integral_ge_le_weibull hX hf
    (mul_pos zero_lt_two hconc.C_pos) hconc.c_pos zero_lt_one hmed_tail with ⟨hf_int, hmean⟩
  have hsharp : ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤
        max (2 * C) 1 * Real.exp (2 * C) * Real.exp (-c * r) := by
    intro r hr; refine (hmean r hr).trans_eq ?_
    have hκ : weibullKappa 1 = 1 := by
      rw [weibullKappa_apply, sub_self, Real.rpow_zero, min_self]
    have hγ : weibullGammaConst 1 = 1 := by
      rw [weibullGammaConst_apply, div_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    rw [weibullMeanPrefactor_apply, hκ, hγ, Real.rpow_one, Real.rpow_one, Real.rpow_one, one_mul,
      neg_one_mul]
  refine ⟨hf_int, hsharp, fun r hr ↦ (hsharp r hr).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (zero_le_one.trans (le_max_right _ _)) (Real.exp_nonneg _))
  have hc_pos := hconc.c_pos; nlinarith

/-- Quantitative converse for exponential concentration: sub-exponential mean-deviation tails with
constants `C', c' > 0` imply `HasExponentialConcentrationWith d μ C' (c' / 2)`. -/
theorem hasExponentialConcentrationWith_of_lipschitz_mean_tail {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C' c' : ℝ} (hC' : 0 < C') (hc' : 0 < c')
    (hmean : ∀ f : X → ℝ, IsIrrevLipschitz d 1 f → ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ C' * Real.exp (-c' * r)) :
    HasExponentialConcentrationWith d μ C' (c' / 2) := by
  refine hasExponentialConcentrationWith_iff.mpr ⟨hC', half_pos hc', fun r hr ↦ ?_⟩
  have hanti : AntitoneOn (fun s : ℝ ↦ C' * Real.exp (-c' * s)) (Ioi 0) := fun _ _ _ _ hs ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC'.le
  refine (concentrationFunction_le_of_lipschitz_mean_tail hX hanti hmean hr).trans_eq ?_
  congr 2; ring

/-- Equivalence between exponential concentration and sub-exponential mean-deviation bounds for
all `1`-Lipschitz functions on an irreversible metric measure space. -/
theorem hasExponentialConcentration_iff_lipschitz_mean_tail {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) :
    HasExponentialConcentration d μ ↔
      ∃ C' > 0, ∃ c' > 0, ∀ f : X → ℝ, IsIrrevLipschitz d 1 f → ∀ r : ℝ, 0 < r →
        μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ C' * Real.exp (-c' * r) := by
  constructor
  · intro h
    rcases hasExponentialConcentration_iff.mp h with ⟨C, c, hconc⟩
    refine ⟨max (2 * C) 1 * Real.exp (2 * C), ?_, c / 2, half_pos hconc.c_pos,
      fun f hf r hr ↦
        (lipschitz_mean_tail_of_hasExponentialConcentrationWith hX hconc hf).2.2 r hr⟩
    exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos _)
  · rintro ⟨C', hC', c', hc', hmean⟩
    exact (hasExponentialConcentrationWith_of_lipschitz_mean_tail
      hX hC' hc' hmean).hasExponentialConcentration

/-! ### `(p, q)`-moment concentration and linear tail-decay -/

/-- `(p, q)`-moment concentration with explicit positive constant `C`: every `1`-Lipschitz
function belongs to `L^q(μ)` and satisfies `‖f - ∫ f ∂μ‖_{L^q(μ)}^p ≤ q / C`. -/
def HasMomentConcentrationWith {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (p q C : ℝ) : Prop :=
  0 < C ∧ ∀ f : X → ℝ, IsIrrevLipschitz d 1 f →
    MeasureTheory.MemLp f (ENNReal.ofReal q) μ ∧
      (MeasureTheory.eLpNorm (fun x ↦ f x - ∫ y, f y ∂μ) (ENNReal.ofReal q) μ).toReal ^ p ≤ q / C

theorem hasMomentConcentrationWith_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (p q C : ℝ) :
    HasMomentConcentrationWith d μ p q C =
      (0 < C ∧ ∀ f : X → ℝ, IsIrrevLipschitz d 1 f →
        MeasureTheory.MemLp f (ENNReal.ofReal q) μ ∧
          (MeasureTheory.eLpNorm (fun x ↦ f x - ∫ y, f y ∂μ)
            (ENNReal.ofReal q) μ).toReal ^ p ≤ q / C) := by rfl

@[simp, grind =]
theorem hasMomentConcentrationWith_iff {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {p q C : ℝ} :
    HasMomentConcentrationWith d μ p q C ↔
      0 < C ∧ ∀ f : X → ℝ, IsIrrevLipschitz d 1 f →
        MeasureTheory.MemLp f (ENNReal.ofReal q) μ ∧
          (MeasureTheory.eLpNorm (fun x ↦ f x - ∫ y, f y ∂μ)
            (ENNReal.ofReal q) μ).toReal ^ p ≤ q / C := Iff.rfl

/-- `(p, q)`-moment concentration: existence of `C > 0` satisfying
`HasMomentConcentrationWith d μ p q C`. -/
def HasMomentConcentration {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (p q : ℝ) : Prop :=
  ∃ C : ℝ, HasMomentConcentrationWith d μ p q C

theorem hasMomentConcentration_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (p q : ℝ) :
    HasMomentConcentration d μ p q = ∃ C : ℝ, HasMomentConcentrationWith d μ p q C := by rfl

@[simp, grind =]
theorem hasMomentConcentration_iff {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {p q : ℝ} :
    HasMomentConcentration d μ p q ↔ ∃ C : ℝ, HasMomentConcentrationWith d μ p q C := Iff.rfl

/-- Linear tail-decay with explicit positive constant `C`: every `1`-Lipschitz function is Bochner
integrable and satisfies `μ.real {x | r ≤ |f x - ∫ f ∂μ|} ≤ 1 / (C * r)` for all `0 < r`. -/
def HasLinearTailDecayWith {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (C : ℝ) : Prop :=
  0 < C ∧ ∀ f : X → ℝ, IsIrrevLipschitz d 1 f →
    MeasureTheory.Integrable f μ ∧
      ∀ r : ℝ, 0 < r → μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ 1 / (C * r)

theorem hasLinearTailDecayWith_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (C : ℝ) :
    HasLinearTailDecayWith d μ C =
      (0 < C ∧ ∀ f : X → ℝ, IsIrrevLipschitz d 1 f →
        MeasureTheory.Integrable f μ ∧
          ∀ r : ℝ, 0 < r → μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ 1 / (C * r)) := by rfl

@[simp, grind =]
theorem hasLinearTailDecayWith_iff {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {C : ℝ} :
    HasLinearTailDecayWith d μ C ↔
      0 < C ∧ ∀ f : X → ℝ, IsIrrevLipschitz d 1 f →
        MeasureTheory.Integrable f μ ∧
          ∀ r : ℝ, 0 < r → μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ 1 / (C * r) := Iff.rfl

/-- Linear tail-decay: existence of `C > 0` satisfying `HasLinearTailDecayWith d μ C`. -/
def HasLinearTailDecay {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) : Prop :=
  ∃ C : ℝ, HasLinearTailDecayWith d μ C

theorem hasLinearTailDecay_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) :
    HasLinearTailDecay d μ = ∃ C : ℝ, HasLinearTailDecayWith d μ C := by rfl

@[simp, grind =]
theorem hasLinearTailDecay_iff {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} :
    HasLinearTailDecay d μ ↔ ∃ C : ℝ, HasLinearTailDecayWith d μ C := Iff.rfl

/-! ### Gamma upper bound, Weibull `L^q` control, and Chebyshev-Markov consequences -/

private lemma gamma_add_one_le_two_mul_rpow {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1) ≤ 2 * (2 * x) ^ x := by
  have hx1 : 0 < x + 1 := by linarith
  rw [Real.Gamma_eq_integral hx1]; simp only [add_sub_cancel_right]
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-t) * t ^ x ≤ (2 * x) ^ x * Real.exp (-(1 / 2) * t) := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have h2x_pos : 0 < 2 * x := by positivity
    have hu_pos : 0 < t / (2 * x) := div_pos ht_pos h2x_pos
    have hexp_u : t / (2 * x) ≤ Real.exp (t / (2 * x) - 1) := by
      simpa using Real.add_one_le_exp (t / (2 * x) - 1)
    have hrpow := Real.rpow_le_rpow hu_pos.le hexp_u hx.le
    rw [Real.div_rpow ht_pos.le h2x_pos.le, ← Real.exp_mul,
      show (t / (2 * x) - 1) * x = t / 2 - x by field_simp [hx.ne'],
      sub_eq_add_neg, Real.exp_add] at hrpow
    have h1 : t ^ x ≤ Real.exp (t / 2) * Real.exp (-x) * (2 * x) ^ x :=
      (div_le_iff₀ (Real.rpow_pos_of_pos h2x_pos x)).mp hrpow
    have h1' : t ^ x ≤ (2 * x) ^ x * Real.exp (t / 2) := by
      refine h1.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_nonneg _))
        (Real.rpow_nonneg h2x_pos.le x)).trans_eq (by ring))
    refine (mul_le_mul_of_nonneg_left h1' (Real.exp_nonneg _)).trans_eq ?_
    rw [show Real.exp (-t) * ((2 * x) ^ x * Real.exp (t / 2)) =
      (2 * x) ^ x * (Real.exp (-t) * Real.exp (t / 2)) by ring, ← Real.exp_add]
    congr 2; ring
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ x) (Ioi 0) volume := by
    have heq := Real.Gamma_eq_integral hx1; simp only [add_sub_cancel_right] at heq
    by_contra hni; rw [integral_undef hni] at heq; exact (Real.Gamma_pos_of_pos hx1).ne' heq
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ (2 * x) ^ x * Real.exp (-(1 / 2) * t)) (Ioi 0) volume := by
    simpa [Real.rpow_one] using integrableOn_mul_exp_neg_mul_rpow (C := (2 * x) ^ x)
      (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  calc
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ x ≤
        ∫ t in Ioi (0 : ℝ), (2 * x) ^ x * Real.exp (-(1 / 2) * t) :=
      setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpoint
    _ = (2 * x) ^ x * (1 / 2 : ℝ) ^ (-(1 / 1 : ℝ)) * weibullGammaConst 1 := by
      simpa [Real.rpow_one] using integral_mul_exp_neg_mul_rpow (C := (2 * x) ^ x)
        (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
    _ = 2 * (2 * x) ^ x := by
      rw [weibullGammaConst_apply, div_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        Real.rpow_neg_one]
      ring

private lemma memLp_and_eLpNorm_rpow_le_of_weibull_tail {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {C' c' p q : ℝ} (hC' : 0 < C') (hc' : 0 < c') (hp : 0 < p) (hq : 1 ≤ q)
    (htail : ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ C' * Real.exp (-c' * r ^ p)) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm (fun x ↦ f x - ∫ y, f y ∂μ) (ENNReal.ofReal q) μ).toReal ^ p ≤
        (max (2 * C') 1) ^ p * (2 / (p * c')) * q := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let g : X → ℝ := fun x ↦ f x - ∫ y, f y ∂μ
  have hg_meas : Measurable g := hf.sub measurable_const
  have hpq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hlint_eq : (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) =
      ENNReal.ofReal q * ∫⁻ r in Ioi 0, μ {x : X | r < |g x|} * ENNReal.ofReal (r ^ (q - 1)) := by
    have heq : (fun x ↦ ‖g x‖ₑ ^ q) = fun x ↦ ENNReal.ofReal (|g x| ^ q) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
    rw [heq]
    exact lintegral_rpow_eq_lintegral_meas_lt_mul (μ := μ)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hg_meas.norm.aemeasurable hq_pos
  let φ : ℝ → ℝ := fun r ↦ C' * (r ^ (q - 1) * Real.exp (-c' * r ^ p))
  have hφ_eval : ∫ r in Ioi (0 : ℝ), φ r =
      C' * (c' ^ (-q / p) * (1 / p) * Real.Gamma (q / p)) := by
    dsimp [φ]
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow hp (by linarith) hc',
      sub_add_cancel]
  have hφ_int : IntegrableOn φ (Ioi 0) volume := by
    have hpos : 0 < C' * (c' ^ (-q / p) * (1 / p) * Real.Gamma (q / p)) :=
      mul_pos hC' (mul_pos (mul_pos (Real.rpow_pos_of_pos hc' _) (one_div_pos.mpr hp))
        (Real.Gamma_pos_of_pos (div_pos hq_pos hp)))
    by_contra hni; rw [integral_undef hni] at hφ_eval; exact hpos.ne hφ_eval
  have hφ_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] φ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
      mul_nonneg hC'.le (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _) (Real.exp_nonneg _))
  have hlint_le : (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) ≤
      ENNReal.ofReal (C' * c' ^ (-q / p) * Real.Gamma (q / p + 1)) := by
    rw [hlint_eq]
    have hmono : (∫⁻ r in Ioi 0, μ {x : X | r < |g x|} * ENNReal.ofReal (r ^ (q - 1))) ≤
        ∫⁻ r in Ioi 0, ENNReal.ofReal (φ r) := by
      refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
      have hμ_le : μ {x : X | r < |g x|} ≤ ENNReal.ofReal (C' * Real.exp (-c' * r ^ p)) :=
        (measure_mono fun _ hx ↦ (mem_ofPred.mp hx).le).trans
          ((ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.trans_le
            (ENNReal.ofReal_le_ofReal (htail r (mem_Ioi.mp hr))))
      refine (mul_le_mul_of_nonneg_right hμ_le zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hC'.le (Real.exp_nonneg _))]; dsimp [φ]; ring_nf
    calc
      ENNReal.ofReal q * ∫⁻ r in Ioi 0, μ {x : X | r < |g x|} * ENNReal.ofReal (r ^ (q - 1)) ≤
          ENNReal.ofReal q * ∫⁻ r in Ioi 0, ENNReal.ofReal (φ r) := by gcongr
      _ = ENNReal.ofReal (q * ∫ r in Ioi 0, φ r) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hφ_int hφ_nn, ← ENNReal.ofReal_mul hq_pos.le]
      _ = ENNReal.ofReal (C' * c' ^ (-q / p) * Real.Gamma (q / p + 1)) := by
        rw [hφ_eval, Real.Gamma_add_one (div_pos hq_pos hp).ne']; congr 1; field_simp [hp.ne']
  have hB_le : C' * c' ^ (-q / p) * Real.Gamma (q / p + 1) ≤
      (2 * C') * (2 * q / (p * c')) ^ (q / p) := by
    have hbase : c' ^ (-q / p) * (2 * (q / p)) ^ (q / p) = (2 * q / (p * c')) ^ (q / p) := by
      rw [show -q / p = -(q / p) by ring, Real.rpow_neg hc'.le, ← Real.inv_rpow hc'.le,
        ← Real.mul_rpow (inv_nonneg.mpr hc'.le) (by positivity)]
      congr 1; field_simp [hp.ne', hc'.ne']
    refine (mul_le_mul_of_nonneg_left (gamma_add_one_le_two_mul_rpow (div_pos hq_pos hp))
      (mul_nonneg hC'.le (Real.rpow_nonneg hc'.le _))).trans_eq ?_
    rw [show C' * c' ^ (-q / p) * (2 * (2 * (q / p)) ^ (q / p)) =
      (2 * C') * (c' ^ (-q / p) * (2 * (q / p)) ^ (q / p)) by ring, hbase]
  have help_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) hpq0 ENNReal.ofReal_ne_top
    hg_meas.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hq_pos.le] at help_eq
  let U : ℝ := (2 * C') * (2 * q / (p * c')) ^ (q / p)
  have hU_nn : 0 ≤ U := mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have help_le : eLpNorm g (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (U ^ (1 / q)) := by
    rw [help_eq, ← ENNReal.ofReal_rpow_of_nonneg hU_nn (by positivity)]
    exact ENNReal.rpow_le_rpow (hlint_le.trans (ENNReal.ofReal_le_ofReal hB_le)) (by positivity)
  have hg_memLp : MemLp g (ENNReal.ofReal q) μ :=
    memLp_iff.mpr (lt_of_le_of_lt help_le ENNReal.ofReal_lt_top)
  refine ⟨(hg_memLp.add (memLp_const (∫ y, f y ∂μ))).congr_norm hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp [g]), ?_⟩
  have htoReal_le : (eLpNorm g (ENNReal.ofReal q) μ).toReal ≤ U ^ (1 / q) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top help_le
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hU_nn _)] at h
  have hUp : (U ^ (1 / q)) ^ p = (2 * C') ^ (p / q) * (2 * q / (p * c')) := by
    rw [← Real.rpow_mul hU_nn, show 1 / q * p = p / q by ring]; dsimp [U]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity),
      show q / p * (p / q) = 1 by field_simp [hp.ne', hq_pos.ne'], Real.rpow_one]
  have h2C_le : (2 * C') ^ (p / q) ≤ (max (2 * C') 1) ^ p :=
    (Real.rpow_le_rpow (by positivity) (le_max_left _ _) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) (div_le_self hp.le hq))
  calc
    (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ p ≤ (U ^ (1 / q)) ^ p :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal_le hp.le
    _ = (2 * C') ^ (p / q) * (2 * q / (p * c')) := hUp
    _ ≤ (max (2 * C') 1) ^ p * (2 * q / (p * c')) :=
      mul_le_mul_of_nonneg_right h2C_le (by positivity)
    _ = (max (2 * C') 1) ^ p * (2 / (p * c')) * q := by ring

/-- Normal concentration implies `(2, q)`-moment concentration with a single positive constant `C`
uniform across all `q ≥ 1`. -/
theorem exists_hasMomentConcentrationWith_two_of_hasNormalConcentration {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) (hconc : HasNormalConcentration d μ) :
    ∃ C : ℝ, ∀ q : ℝ, 1 ≤ q → HasMomentConcentrationWith d μ 2 q C := by
  have hprob := hX.isProbability
  rcases (hasNormalConcentration_iff_lipschitz_mean_tail hX).mp hconc with
    ⟨C', hC', c', hc', hmean⟩
  let C : ℝ := c' / (max (2 * C') 1) ^ (2 : ℝ)
  have hmax_pos : 0 < max (2 * C') 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, fun q hq ↦ hasMomentConcentrationWith_iff.mpr
    ⟨div_pos hc' (Real.rpow_pos_of_pos hmax_pos 2), fun f hf ↦ ?_⟩⟩
  have htail : ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ C' * Real.exp (-c' * r ^ (2 : ℝ)) := by
    intro r hr; rw [Real.rpow_two]; exact hmean f hf r hr
  rcases memLp_and_eLpNorm_rpow_le_of_weibull_tail (hf.measurable hX) hC' hc' zero_lt_two hq
    htail with ⟨hmem, hbound⟩
  refine ⟨hmem, hbound.trans_eq ?_⟩
  dsimp [C]; field_simp [hc'.ne', (Real.rpow_pos_of_pos hmax_pos 2).ne']

/-- Normal concentration implies `(2, q)`-moment concentration for every `q ≥ 1`. -/
theorem hasMomentConcentration_two_of_hasNormalConcentration {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {q : ℝ} (hq : 1 ≤ q)
    (hconc : HasNormalConcentration d μ) :
    HasMomentConcentration d μ 2 q := by
  rcases exists_hasMomentConcentrationWith_two_of_hasNormalConcentration hX hconc with ⟨C, hC⟩
  exact ⟨C, hC q hq⟩

/-- Exponential concentration implies `(1, q)`-moment concentration with a single positive
constant `C` uniform across all `q ≥ 1`. -/
theorem exists_hasMomentConcentrationWith_one_of_hasExponentialConcentration {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) (hconc : HasExponentialConcentration d μ) :
    ∃ C : ℝ, ∀ q : ℝ, 1 ≤ q → HasMomentConcentrationWith d μ 1 q C := by
  have hprob := hX.isProbability
  rcases (hasExponentialConcentration_iff_lipschitz_mean_tail hX).mp hconc with
    ⟨C', hC', c', hc', hmean⟩
  let C : ℝ := c' / (2 * max (2 * C') 1)
  have hmax_pos : 0 < max (2 * C') 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, fun q hq ↦ hasMomentConcentrationWith_iff.mpr
    ⟨div_pos hc' (mul_pos zero_lt_two hmax_pos), fun f hf ↦ ?_⟩⟩
  have htail : ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ C' * Real.exp (-c' * r ^ (1 : ℝ)) := by
    intro r hr; rw [Real.rpow_one]; exact hmean f hf r hr
  rcases memLp_and_eLpNorm_rpow_le_of_weibull_tail (hf.measurable hX) hC' hc' zero_lt_one hq
    htail with ⟨hmem, hbound⟩
  refine ⟨hmem, hbound.trans_eq ?_⟩
  rw [Real.rpow_one]; dsimp [C]; field_simp [hc'.ne', hmax_pos.ne']

/-- Exponential concentration implies `(1, q)`-moment concentration for every `q ≥ 1`. -/
theorem hasMomentConcentration_one_of_hasExponentialConcentration {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {q : ℝ} (hq : 1 ≤ q)
    (hconc : HasExponentialConcentration d μ) :
    HasMomentConcentration d μ 1 q := by
  rcases exists_hasMomentConcentrationWith_one_of_hasExponentialConcentration hX hconc with
    ⟨C, hC⟩
  exact ⟨C, hC q hq⟩

/-! ### Chebyshev-Markov consequences of `(p, q)`-moment concentration -/

private lemma integrable_and_chebyshev_of_hasMomentConcentrationWith {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {p q C : ℝ} (hp : 0 < p) (hq : 1 ≤ q)
    (hmom : HasMomentConcentrationWith d μ p q C) {f : X → ℝ} (hf : IsIrrevLipschitz d 1 f) :
    Integrable f μ ∧ ∀ r : ℝ, 0 < r →
      μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ r ^ (-q) * (q / C) ^ (q / p) := by
  have hprob := hX.isProbability
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rcases (hasMomentConcentrationWith_iff.mp hmom).2 f hf with ⟨hf_lp, hnorm_p⟩
  have h1_le_q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq
  refine ⟨hf_lp.integrable h1_le_q, fun r hr ↦ ?_⟩
  let g : X → ℝ := fun x ↦ f x - ∫ y, f y ∂μ
  have hg_lp : MemLp g (ENNReal.ofReal q) μ := hf_lp.sub (memLp_const _)
  have hcheb := mul_meas_ge_le_pow_eLpNorm' μ (ENNReal.ofReal_pos.mpr hq_pos).ne'
    ENNReal.ofReal_ne_top (f := g) (ENNReal.ofReal r)
  have hset : {x : X | ENNReal.ofReal r ≤ ‖g x‖ₑ} = {x : X | r ≤ |g x|} := by
    ext x; simp only [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
  rw [ENNReal.toReal_ofReal hq_pos.le, hset] at hcheb
  have htoReal := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg hq_pos.le hg_lp.eLpNorm_lt_top.ne) hcheb
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hr.le,
    ← ENNReal.toReal_rpow] at htoReal
  have hnorm_q : (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ q ≤ (q / C) ^ (q / p) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg p) hnorm_p
      (div_pos hq_pos hp).le
    rwa [← Real.rpow_mul ENNReal.toReal_nonneg,
      show p * (q / p) = q by field_simp [hp.ne']] at h
  have hprod : r ^ q * μ.real {x : X | r ≤ |g x|} ≤ (q / C) ^ (q / p) := htoReal.trans hnorm_q
  calc
    μ.real {x : X | r ≤ |g x|} ≤ (q / C) ^ (q / p) / r ^ q :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hr q)).mpr (by linarith)
    _ = r ^ (-q) * (q / C) ^ (q / p) := by rw [div_eq_inv_mul, Real.rpow_neg hr.le]

/-- `(p, 1)`-moment concentration with constant `C` implies linear tail-decay with constant
`C ^ (1 / p)` for any `1 ≤ p`. -/
theorem hasLinearTailDecayWith_of_hasMomentConcentrationWith_one {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {p C : ℝ} (hp : 1 ≤ p)
    (hmom : HasMomentConcentrationWith d μ p 1 C) :
    HasLinearTailDecayWith d μ (C ^ (1 / p)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hC : 0 < C := (hasMomentConcentrationWith_iff.mp hmom).1
  refine hasLinearTailDecayWith_iff.mpr ⟨Real.rpow_pos_of_pos hC _, fun f hf ↦ ?_⟩
  rcases integrable_and_chebyshev_of_hasMomentConcentrationWith hX hp_pos le_rfl hmom hf with
    ⟨hf_int, hcheb⟩
  refine ⟨hf_int, fun r hr ↦ (hcheb r hr).trans_eq ?_⟩
  rw [Real.rpow_neg_one, one_div C, Real.inv_rpow hC.le]
  field_simp [hr.ne', (Real.rpow_pos_of_pos hC (1 / p)).ne']

/-- `(p, 1)`-moment concentration implies linear tail-decay for any `1 ≤ p`. -/
theorem hasLinearTailDecay_of_hasMomentConcentration_one {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {p : ℝ} (hp : 1 ≤ p)
    (hmom : HasMomentConcentration d μ p 1) :
    HasLinearTailDecay d μ := by
  rcases hasMomentConcentration_iff.mp hmom with ⟨C, hC⟩
  exact ⟨C ^ (1 / p), hasLinearTailDecayWith_of_hasMomentConcentrationWith_one hX hp hC⟩

/-- Under `(2, 1)`-moment concentration with constant `C`, every `1`-Lipschitz `f` satisfies the
linear tail-decay bound `μ.real {x | r ≤ |f x - ∫ f ∂μ|} ≤ 1 / (√C * r)` for all `0 < r` (in
particular for `0 < r < √(e / C)`). -/
theorem hasLinearTailDecayWith_of_hasMomentConcentrationWith_two {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C : ℝ}
    (hmom1 : HasMomentConcentrationWith d μ 2 1 C) :
    HasLinearTailDecayWith d μ (Real.sqrt C) := by
  have h := hasLinearTailDecayWith_of_hasMomentConcentrationWith_one hX one_le_two hmom1
  rwa [← Real.sqrt_eq_rpow] at h

/-- Small-deviation linear tail bound under `(2, q)`-moment concentration (`q ≥ 1`): for `0 < r`
(in particular `0 < r < √(e / C)`), `μ.real {x | r ≤ |f x - ∫ f ∂μ|} ≤ 1 / (√C * r)`. -/
theorem measureReal_le_inv_sqrt_mul_of_hasMomentConcentrationWith_two {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C : ℝ}
    (hmom : ∀ q : ℝ, 1 ≤ q → HasMomentConcentrationWith d μ 2 q C)
    {f : X → ℝ} (hf : IsIrrevLipschitz d 1 f) {r : ℝ} (hr : 0 < r) :
    μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ 1 / (Real.sqrt C * r) :=
  ((hasLinearTailDecayWith_iff.mp
    (hasLinearTailDecayWith_of_hasMomentConcentrationWith_two hX (hmom 1 le_rfl))).2 f hf).2 r hr

/-- Large-deviation Gaussian tail bound under `(2, q)`-moment concentration (`q ≥ 1`): whenever
`√(e / C) < r`, `μ.real {x | r ≤ |f x - ∫ f ∂μ|} ≤ exp (-C * r^2 / (2 * e))`. -/
theorem measureReal_le_exp_sq_of_hasMomentConcentrationWith_two {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C : ℝ}
    (hmom : ∀ q : ℝ, 1 ≤ q → HasMomentConcentrationWith d μ 2 q C)
    {f : X → ℝ} (hf : IsIrrevLipschitz d 1 f) {r : ℝ}
    (hr : Real.sqrt (Real.exp 1 / C) < r) :
    μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ Real.exp (-C * r ^ 2 / (2 * Real.exp 1)) := by
  have hC : 0 < C := (hasMomentConcentrationWith_iff.mp (hmom 1 le_rfl)).1
  have hr_pos : 0 < r := lt_of_le_of_lt (Real.sqrt_nonneg _) hr
  have hsq : Real.exp 1 / C < r ^ 2 := by
    have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg (Real.exp 1 / C)]) hr
    rwa [Real.sq_sqrt (div_nonneg (Real.exp_nonneg 1) hC.le)] at h
  let q₀ : ℝ := C * r ^ 2 / Real.exp 1
  have hq₀ : 1 ≤ q₀ := by
    dsimp [q₀]; rw [le_div_iff₀ (Real.exp_pos 1)]; linarith [(div_lt_iff₀ hC).mp hsq]
  have hcheb := (integrable_and_chebyshev_of_hasMomentConcentrationWith hX zero_lt_two hq₀
    (hmom q₀ hq₀) hf).2 r hr_pos
  refine hcheb.trans_eq ?_
  have hratio : q₀ / C = r ^ 2 / Real.exp 1 := by dsimp [q₀]; field_simp [hC.ne']
  rw [hratio, Real.div_rpow (sq_nonneg r) (Real.exp_nonneg 1), div_eq_mul_inv,
    ← Real.rpow_two r, ← Real.rpow_mul hr_pos.le, show 2 * (q₀ / 2) = q₀ by ring, ← mul_assoc,
    ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, one_mul,
    ← Real.rpow_neg (Real.exp_nonneg 1), ← Real.exp_mul, one_mul]
  congr 1; dsimp [q₀]; field_simp [(Real.exp_pos 1).ne']; rw [Real.rpow_two]

/-- Uniform `(2, q)`-moment concentration across all `q ≥ 1` implies global normal concentration
on `(X, d, μ)`. -/
theorem hasNormalConcentration_of_forall_hasMomentConcentrationWith_two {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C : ℝ}
    (hmom : ∀ q : ℝ, 1 ≤ q → HasMomentConcentrationWith d μ 2 q C) :
    HasNormalConcentration d μ := by
  have hprob := hX.isProbability
  have hC : 0 < C := (hasMomentConcentrationWith_iff.mp (hmom 1 le_rfl)).1
  refine (hasNormalConcentration_iff_lipschitz_mean_tail hX).mpr
    ⟨Real.exp (1 / 2), Real.exp_pos _, C / (2 * Real.exp 1), by positivity, fun f hf r hr ↦ ?_⟩
  by_cases hlt : Real.sqrt (Real.exp 1 / C) < r
  · refine (measureReal_le_exp_sq_of_hasMomentConcentrationWith_two hX hmom hf hlt).trans ?_
    calc
      Real.exp (-C * r ^ 2 / (2 * Real.exp 1)) =
          1 * Real.exp (-(C / (2 * Real.exp 1)) * r ^ 2) := by rw [one_mul]; congr 1; ring
      _ ≤ Real.exp (1 / 2) * Real.exp (-(C / (2 * Real.exp 1)) * r ^ 2) :=
        mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num)) (Real.exp_nonneg _)
  · have hsq : r ^ 2 ≤ Real.exp 1 / C := by
      have h := sq_le_sq' (by linarith) (le_of_not_gt hlt)
      rwa [Real.sq_sqrt (div_nonneg (Real.exp_nonneg 1) hC.le)] at h
    refine measureReal_le_one.trans ?_
    rw [← Real.exp_add]; apply Real.one_le_exp
    have hmul : C * r ^ 2 ≤ Real.exp 1 := by linarith [(le_div_iff₀ hC).mp hsq]
    have hdiv : C / (2 * Real.exp 1) * r ^ 2 ≤ 1 / 2 := by
      rw [show C / (2 * Real.exp 1) * r ^ 2 = C * r ^ 2 / (2 * Real.exp 1) by ring,
        div_le_div_iff₀ (mul_pos zero_lt_two (Real.exp_pos 1)) zero_lt_two]
      linarith
    linarith

/-- `(1, 1)`-moment concentration with constant `C` implies linear tail-decay with constant
`C`. -/
theorem hasLinearTailDecayWith_of_hasMomentConcentrationWith_one_one {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C : ℝ}
    (hmom1 : HasMomentConcentrationWith d μ 1 1 C) :
    HasLinearTailDecayWith d μ C := by
  have h := hasLinearTailDecayWith_of_hasMomentConcentrationWith_one hX le_rfl hmom1
  rwa [div_one, Real.rpow_one] at h

/-- Small-deviation linear tail bound under `(1, q)`-moment concentration (`q ≥ 1`): for `0 < r`
(in particular `0 < r < e / C`), `μ.real {x | r ≤ |f x - ∫ f ∂μ|} ≤ 1 / (C * r)`. -/
theorem measureReal_le_inv_mul_of_hasMomentConcentrationWith_one {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C : ℝ}
    (hmom : ∀ q : ℝ, 1 ≤ q → HasMomentConcentrationWith d μ 1 q C)
    {f : X → ℝ} (hf : IsIrrevLipschitz d 1 f) {r : ℝ} (hr : 0 < r) :
    μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ 1 / (C * r) :=
  ((hasLinearTailDecayWith_iff.mp (hasLinearTailDecayWith_of_hasMomentConcentrationWith_one_one
    hX (hmom 1 le_rfl))).2 f hf).2 r hr

/-- Large-deviation exponential tail bound under `(1, q)`-moment concentration (`q ≥ 1`): whenever
`e / C < r`, `μ.real {x | r ≤ |f x - ∫ f ∂μ|} ≤ exp (-C * r / e)`. -/
theorem measureReal_le_exp_of_hasMomentConcentrationWith_one {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C : ℝ}
    (hmom : ∀ q : ℝ, 1 ≤ q → HasMomentConcentrationWith d μ 1 q C)
    {f : X → ℝ} (hf : IsIrrevLipschitz d 1 f) {r : ℝ} (hr : Real.exp 1 / C < r) :
    μ.real {x : X | r ≤ |f x - ∫ y, f y ∂μ|} ≤ Real.exp (-C * r / Real.exp 1) := by
  have hC : 0 < C := (hasMomentConcentrationWith_iff.mp (hmom 1 le_rfl)).1
  have hr_pos : 0 < r := lt_trans (div_pos (Real.exp_pos 1) hC) hr
  let q₀ : ℝ := C * r / Real.exp 1
  have hq₀ : 1 ≤ q₀ := by
    dsimp [q₀]; rw [le_div_iff₀ (Real.exp_pos 1)]; linarith [(div_lt_iff₀ hC).mp hr]
  have hcheb := (integrable_and_chebyshev_of_hasMomentConcentrationWith hX zero_lt_one hq₀
    (hmom q₀ hq₀) hf).2 r hr_pos
  refine hcheb.trans_eq ?_
  have hratio : q₀ / C = r / Real.exp 1 := by dsimp [q₀]; field_simp [hC.ne']
  rw [div_one, hratio, Real.div_rpow hr_pos.le (Real.exp_nonneg 1), div_eq_mul_inv,
    ← mul_assoc, ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, one_mul,
    ← Real.rpow_neg (Real.exp_nonneg 1), ← Real.exp_mul, one_mul]
  congr 1; dsimp [q₀]; ring

/-- Uniform `(1, q)`-moment concentration across all `q ≥ 1` implies global exponential
concentration on `(X, d, μ)`. -/
theorem hasExponentialConcentration_of_forall_hasMomentConcentrationWith_one {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {C : ℝ}
    (hmom : ∀ q : ℝ, 1 ≤ q → HasMomentConcentrationWith d μ 1 q C) :
    HasExponentialConcentration d μ := by
  have hprob := hX.isProbability
  have hC : 0 < C := (hasMomentConcentrationWith_iff.mp (hmom 1 le_rfl)).1
  refine (hasExponentialConcentration_iff_lipschitz_mean_tail hX).mpr
    ⟨Real.exp 1, Real.exp_pos 1, C / Real.exp 1, by positivity, fun f hf r hr ↦ ?_⟩
  by_cases hlt : Real.exp 1 / C < r
  · refine (measureReal_le_exp_of_hasMomentConcentrationWith_one hX hmom hf hlt).trans ?_
    calc
      Real.exp (-C * r / Real.exp 1) = 1 * Real.exp (-(C / Real.exp 1) * r) := by
        rw [one_mul]; congr 1; ring
      _ ≤ Real.exp 1 * Real.exp (-(C / Real.exp 1) * r) :=
        mul_le_mul_of_nonneg_right (Real.one_le_exp zero_le_one) (Real.exp_nonneg _)
  · refine measureReal_le_one.trans ?_
    rw [← Real.exp_add]; apply Real.one_le_exp
    have hmul : C * r ≤ Real.exp 1 := by linarith [(le_div_iff₀ hC).mp (le_of_not_gt hlt)]
    have hdiv : C / Real.exp 1 * r ≤ 1 := by
      rw [show C / Real.exp 1 * r = C * r / Real.exp 1 by ring]
      exact (div_le_one (Real.exp_pos 1)).mpr hmul
    linarith

end Papers.arxiv_2512_00703
