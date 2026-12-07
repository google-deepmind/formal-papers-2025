module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou Faycal, Ibrahim
   Issa, "The Generalized Chernoff-Stein Lemma, Applications and Examples", arXiv:2501.12066
   (v2), https://arxiv.org/abs/2501.12066. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.Distributions.ChiSquaredLimit
import PaperLib.Probability.GaussianTail.SzarekWerner
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.StrongLaw

/-!
# Entropy δ-Typical Sets, ε-Goodness, IID Asymptotics, and Dependent Gaussians

Formalizes Section II (`sec:Typical`, `sec:typicalG`) of Fahs, Abou Faycal, and Issa
(`arXiv:2501.12066v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
`gaussianQInv`, `entropyTypicalSet`, `isEntropyGood`, equipartition
(`mem_entropyTypicalSet_iff_rpow_le`, `measure_entropyTypicalSet_le`,
`eventually_measureReal_entropyTypicalSet_ge`, `eventually_measureReal_ge_of_isEntropyGood`),
i.i.d. WLLN/CLT asymptotics (`isEntropyGood_iid_linear`, `not_eq_IIDeG_unrestricted`), and
dependent Gaussian typical sets (`map_whiten_multivariateGaussian`,
`map_quadForm_multivariateGaussian`, `tendsto_multivariateGaussian_entropyTypicalSet_clt`,
`not_prop_epsdeltaCG_unrestricted`).

## Source correspondence
- `sec:Typical`, `def:good`, `ex:TTDG`, `eq:IIDeG`, `prop:Tset_1`, `lm:OtherSets`, `sec:typicalG`,
  `eq:matSQRT`, `prop:epsdeltaCG`, and the universal goodness equivalence in `sec:typicalG`.

## Formalization notes
- `ex:TTDG` (`eq:IIDeG`, `ISIT_arxiv.tex` L264–278) and `prop:epsdeltaCG` (`ISIT_arxiv.tex`
  L405–417): both unrestricted finite-`n`/varying-`ε` `iff` claims fail on the `χ²_n` upper tail
  at `δ_n = 2 n`, `ε_n = 2 Q(√(8 n))` (`not_eq_IIDeG_unrestricted`,
  `not_prop_epsdeltaCG_unrestricted`); both are repaired asymptotically for constant `ε₀ ∈ (0, 1)`
  and `δ_n = c √n` (or `c √(n / 2)`) via strict threshold inequalities `<`.
-/

public section
namespace Papers.arxiv_2501_12066
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix MatrixOrder

/-! ### 1. Gaussian Q-function inverse -/
section GaussianQInv
/-- Inverse of `ProbabilityTheory.gaussianQ`, given by `√2 * Real.erfInv (1 - 2 * u)`. -/
@[expose] def gaussianQInv (u : ℝ) : ℝ := Real.sqrt 2 * Real.erfInv (1 - 2 * u)

/-- Definitional unfolding of `gaussianQInv`. -/
theorem gaussianQInv_def (u : ℝ) : gaussianQInv u = Real.sqrt 2 * Real.erfInv (1 - 2 * u) := rfl

/-- Relation to `(gaussianReal 0 1).quantile (1 - u)` for `u ∈ (0, 1)`. -/
theorem gaussianQInv_eq_quantile_one_sub {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianQInv u = (gaussianReal 0 1).quantile (1 - u) := by
  rw [gaussianQInv_def, quantile_gaussianReal_zero_one ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩]
  ring_nf

/-- Relation to `-((gaussianReal 0 1).quantile u)` for `u ∈ (0, 1)`. -/
theorem gaussianQInv_eq_neg_quantile {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianQInv u = -((gaussianReal 0 1).quantile u) := by
  rw [gaussianQInv_eq_quantile_one_sub hu, quantile_gaussianReal_zero_one_one_sub hu]

/-- Right-inverse identity `gaussianQ (gaussianQInv u) = u` for `u ∈ (0, 1)`. -/
theorem gaussianQ_gaussianQInv {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianQ (gaussianQInv u) = u := by
  rw [gaussianQInv_eq_neg_quantile hu, gaussianQ_neg_quantile_gaussianReal hu]

/-- Left-inverse identity `gaussianQInv (gaussianQ x) = x` for all `x : ℝ`. -/
@[simp, grind =] theorem gaussianQInv_gaussianQ (x : ℝ) : gaussianQInv (gaussianQ x) = x := by
  rw [gaussianQInv_def, gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def,
    show 1 - 2 * ((1 - TauCeti.Real.erf (x / √2)) / 2) = TauCeti.Real.erf (x / √2) by ring,
    Real.erfInv_erf, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]

/-- Galois equivalence `gaussianQInv u ≤ x ↔ gaussianQ x ≤ u` for `u ∈ (0, 1)`. -/
theorem gaussianQInv_le_iff {u x : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianQInv u ≤ x ↔ gaussianQ x ≤ u := by
  rw [gaussianQInv_def, ← le_div_iff₀' (Real.sqrt_pos.mpr two_pos), Real.erfInv_le_iff
    ⟨by linarith [hu.2], by linarith [hu.1]⟩, gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Galois equivalence `x ≤ gaussianQInv u ↔ u ≤ gaussianQ x` for `u ∈ (0, 1)`. -/
theorem le_gaussianQInv_iff {u x : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    x ≤ gaussianQInv u ↔ u ≤ gaussianQ x := by
  rw [gaussianQInv_def, ← div_le_iff₀' (Real.sqrt_pos.mpr two_pos), Real.le_erfInv_iff
    ⟨by linarith [hu.2], by linarith [hu.1]⟩, gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Strict Galois equivalence `gaussianQInv u < x ↔ gaussianQ x < u` for `u ∈ (0, 1)`. -/
theorem gaussianQInv_lt_iff {u x : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianQInv u < x ↔ gaussianQ x < u := by rw [← not_le, le_gaussianQInv_iff hu, not_le]

/-- Strict Galois equivalence `x < gaussianQInv u ↔ u < gaussianQ x` for `u ∈ (0, 1)`. -/
theorem lt_gaussianQInv_iff {u x : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    x < gaussianQInv u ↔ u < gaussianQ x := by rw [← not_le, gaussianQInv_le_iff hu, not_le]

/-- `gaussianQInv` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_gaussianQInv : StrictAntiOn gaussianQInv (Set.Ioo (0 : ℝ) 1) :=
  fun _ hu _ hv huv ↦ (gaussianQInv_lt_iff hv).mpr (by rwa [gaussianQ_gaussianQInv hu])
end GaussianQInv

/-! ### 2. Entropy δ-typical sets and ε-goodness -/
section TypicalSetDefs
/-- Entropy `δ`-typical set `A^[n](p, δ)` in base `b`, guarding `0 < f x`. -/
@[expose] def entropyTypicalSet {X : Type*} (b : ℝ) (f : X → ℝ) (h δ : ℝ) : Set X :=
  {x | 0 < f x ∧ h - δ ≤ -Real.logb b (f x) ∧ -Real.logb b (f x) ≤ h + δ}

/-- Definitional unfolding of `entropyTypicalSet`. -/
theorem entropyTypicalSet_def {X : Type*} (b : ℝ) (f : X → ℝ) (h δ : ℝ) :
    entropyTypicalSet b f h δ =
      {x | 0 < f x ∧ h - δ ≤ -Real.logb b (f x) ∧ -Real.logb b (f x) ≤ h + δ} := rfl

/-- Membership characterization for `entropyTypicalSet`. -/
@[simp, grind =] theorem mem_entropyTypicalSet_iff {X : Type*} (b : ℝ) (f : X → ℝ) (h δ : ℝ)
    (x : X) : x ∈ entropyTypicalSet b f h δ ↔
      0 < f x ∧ h - δ ≤ -Real.logb b (f x) ∧ -Real.logb b (f x) ≤ h + δ := Iff.rfl

/-- Absolute-value membership characterization for `entropyTypicalSet`. -/
theorem mem_entropyTypicalSet_iff_abs {X : Type*} (b : ℝ) (f : X → ℝ) (h δ : ℝ) (x : X) :
    x ∈ entropyTypicalSet b f h δ ↔ 0 < f x ∧ |-Real.logb b (f x) - h| ≤ δ := by
  simp only [mem_entropyTypicalSet_iff, abs_sub_le_iff]
  constructor <;> rintro ⟨h0, _, _⟩ <;> exact ⟨h0, by linarith, by linarith⟩

/-- Measurability of `entropyTypicalSet b f h δ` when `f` is measurable. -/
theorem measurableSet_entropyTypicalSet {X : Type*} [MeasurableSpace X] {b : ℝ} {f : X → ℝ}
    (hf : Measurable f) (h δ : ℝ) : MeasurableSet (entropyTypicalSet b f h δ) :=
  let hl : Measurable fun x ↦ -Real.logb b (f x) :=
    ((Real.measurable_log.comp hf).div_const (Real.log b)).neg
  (measurableSet_lt measurable_const hf).inter
    ((measurableSet_le measurable_const hl).inter (measurableSet_le hl measurable_const))

/-- Monotonicity of `entropyTypicalSet` in `δ`. -/
theorem entropyTypicalSet_mono {X : Type*} (b : ℝ) (f : X → ℝ) (h : ℝ) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : entropyTypicalSet b f h δ₁ ⊆ entropyTypicalSet b f h δ₂ :=
  fun _ ⟨hf, _, _⟩ ↦ ⟨hf, by linarith, by linarith⟩

private lemma entropyTypicalSet_eq_empty_of_neg {X : Type*} (b : ℝ) (f : X → ℝ) {h δ : ℝ}
    (hδ : δ < 0) : entropyTypicalSet b f h δ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _⟩ ↦ by linarith

/-- `δ` is `ε`-good (`def:good`) if `p n (A^[n](p, δ)) ≥ 1 - ε n` for large `n`. -/
@[expose] def isEntropyGood {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (b : ℝ)
    (p : ∀ n, Measure (X n)) (f : ∀ n, X n → ℝ) (h δ ε : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, (p n).real (entropyTypicalSet b (f n) (h n) (δ n)) ≥ 1 - ε n

/-- Definitional unfolding of `isEntropyGood`. -/
theorem isEntropyGood_def {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (b : ℝ)
    (p : ∀ n, Measure (X n)) (f : ∀ n, X n → ℝ) (h δ ε : ℕ → ℝ) : isEntropyGood b p f h δ ε =
      (∀ᶠ n in atTop, (p n).real (entropyTypicalSet b (f n) (h n) (δ n)) ≥ 1 - ε n) := rfl

/-- Characterization of `isEntropyGood`. -/
theorem isEntropyGood_iff {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (b : ℝ)
    (p : ∀ n, Measure (X n)) (f : ∀ n, X n → ℝ) (h δ ε : ℕ → ℝ) : isEntropyGood b p f h δ ε ↔
      ∀ᶠ n in atTop, 1 - ε n ≤ (p n).real (entropyTypicalSet b (f n) (h n) (δ n)) := Iff.rfl

/-- Enlarging `δ` eventually preserves `isEntropyGood` for finite measures. -/
theorem isEntropyGood_mono_delta {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {b : ℝ}
    {p : ∀ n, Measure (X n)} [∀ n, IsFiniteMeasure (p n)] {f : ∀ n, X n → ℝ}
    {h δ₁ δ₂ ε : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, δ₁ n ≤ δ₂ n) (hg : isEntropyGood b p f h δ₁ ε) :
    isEntropyGood b p f h δ₂ ε := (hδ.and hg).mono fun n ⟨hnδ, hng⟩ ↦
  hng.trans (measureReal_mono (entropyTypicalSet_mono b (f n) (h n) hnδ))
end TypicalSetDefs

/-! ### 3. Equipartition properties (`prop:Tset_1`) and other sets (`lm:OtherSets`) -/
section Equipartition
private lemma ofReal_rpow_mul_neg {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ENNReal.ofReal (b ^ t) * ENNReal.ofReal (b ^ (-t)) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _), ← Real.rpow_add hb, add_neg_cancel,
    Real.rpow_zero, ENNReal.ofReal_one]

/-- **Property `prop:Tset_1` (a):** pointwise density bounds on `entropyTypicalSet`. -/
theorem mem_entropyTypicalSet_iff_rpow_le {X : Type*} {b : ℝ} (hb : 1 < b) (f : X → ℝ)
    (h δ : ℝ) (x : X) :
    x ∈ entropyTypicalSet b f h δ ↔ b ^ (-(h + δ)) ≤ f x ∧ f x ≤ b ^ (-(h - δ)) := by
  refine ⟨fun ⟨hf, _, _⟩ ↦ ⟨(Real.le_logb_iff_rpow_le hb hf).mp (by linarith),
    (Real.logb_le_iff_le_rpow hb hf).mp (by linarith)⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  have hf : 0 < f x := (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _).trans_le hlo
  exact ⟨hf, by linarith [(Real.logb_le_iff_le_rpow hb hf).mpr hhi],
    by linarith [(Real.le_logb_iff_rpow_le hb hf).mpr hlo]⟩

/-- **Property `prop:Tset_1` (b), `ℝ≥0∞` form:** upper volume bound without finiteness of `μ`. -/
theorem measure_entropyTypicalSet_le {X : Type*} [MeasurableSpace X] {b : ℝ} (hb : 1 < b)
    {μ p : Measure X} [IsProbabilityMeasure p] {f : X → ℝ} (hf : Measurable f)
    (hp : p = μ.withDensity fun x ↦ ENNReal.ofReal (f x)) (h δ : ℝ) :
    μ (entropyTypicalSet b f h δ) ≤ ENNReal.ofReal (b ^ (h + δ)) := by
  have hmul : ENNReal.ofReal (b ^ (-(h + δ))) * μ (entropyTypicalSet b f h δ) ≤ 1 := by
    rw [← setLIntegral_const (entropyTypicalSet b f h δ)]
    refine (setLIntegral_mono' (measurableSet_entropyTypicalSet hf h δ) fun x hx ↦
      ENNReal.ofReal_le_ofReal ((mem_entropyTypicalSet_iff_rpow_le hb f h δ x).1 hx).1).trans ?_
    rw [← withDensity_apply _ (measurableSet_entropyTypicalSet hf h δ), ← hp]; exact prob_le_one
  simpa only [← mul_assoc, ofReal_rpow_mul_neg (zero_lt_one.trans hb), one_mul, mul_one] using
    mul_le_mul_right hmul (ENNReal.ofReal (b ^ (h + δ)))

/-- **Property `prop:Tset_1` (b), real-valued form.** -/
theorem measureReal_entropyTypicalSet_le {X : Type*} [MeasurableSpace X] {b : ℝ} (hb : 1 < b)
    {μ p : Measure X} [IsProbabilityMeasure p] {f : X → ℝ} (hf : Measurable f)
    (hp : p = μ.withDensity fun x ↦ ENNReal.ofReal (f x)) (h δ : ℝ) :
    μ.real (entropyTypicalSet b f h δ) ≤ b ^ (h + δ) :=
  ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (zero_lt_one.trans hb).le _)
    (measure_entropyTypicalSet_le hb hf hp h δ)

private lemma measure_inter_entropyTypicalSet_le {X : Type*} [MeasurableSpace X] {b : ℝ}
    (hb : 1 < b) {μ p : Measure X} {f : X → ℝ} (hf : Measurable f)
    (hp : p = μ.withDensity fun x ↦ ENNReal.ofReal (f x)) {h δ : ℝ} {B : Set X}
    (hB : MeasurableSet B) :
    p (entropyTypicalSet b f h δ ∩ B) ≤ ENNReal.ofReal (b ^ (-(h - δ))) * μ B := by
  have hm := (measurableSet_entropyTypicalSet (b := b) hf h δ).inter hB
  rw [hp, withDensity_apply _ hm]
  refine (setLIntegral_mono' hm fun x hx ↦ ENNReal.ofReal_le_ofReal
    ((mem_entropyTypicalSet_iff_rpow_le hb f h δ x).1 hx.1).2).trans ?_
  rw [setLIntegral_const]; gcongr; exact Set.inter_subset_right

/-- Single-dimension volume lower bound underlying `prop:Tset_1` (c). -/
theorem measureReal_entropyTypicalSet_ge_of_le {X : Type*} [MeasurableSpace X] {b : ℝ}
    (hb : 1 < b) {μ p : Measure X} [IsProbabilityMeasure p] {f : X → ℝ} (hf : Measurable f)
    (hp : p = μ.withDensity fun x ↦ ENNReal.ofReal (f x)) {h δ ε : ℝ}
    (hgood : 1 - ε ≤ p.real (entropyTypicalSet b f h δ)) :
    (1 - ε) * b ^ (h - δ) ≤ μ.real (entropyTypicalSet b f h δ) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb; have hpow := Real.rpow_nonneg hb_pos.le (h - δ)
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((measure_entropyTypicalSet_le hb hf hp h δ).trans_lt ENNReal.ofReal_lt_top).ne)
    (Set.inter_self _ ▸
      measure_inter_entropyTypicalSet_le hb hf hp (measurableSet_entropyTypicalSet hf h δ))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hb_pos.le _),
    ← measureReal_def, ← measureReal_def] at h1
  have hmul := mul_le_mul_of_nonneg_left (hgood.trans h1) hpow
  rwa [mul_comm (b ^ (h - δ)) (1 - ε), ← mul_assoc, ← Real.rpow_add hb_pos, add_neg_cancel,
    Real.rpow_zero, one_mul] at hmul

/-- **Property `prop:Tset_1` (c):** eventual lower volume bound for `ε`-good `δ`. -/
theorem eventually_measureReal_entropyTypicalSet_ge {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {μ p : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (p n)]
    {f : ∀ n, X n → ℝ} (hf : ∀ n, Measurable (f n))
    (hp : ∀ n, p n = (μ n).withDensity fun x ↦ ENNReal.ofReal (f n x)) {h δ ε : ℕ → ℝ}
    (hgood : isEntropyGood b p f h δ ε) : ∀ᶠ n in atTop,
      (1 - ε n) * b ^ (h n - δ n) ≤ (μ n).real (entropyTypicalSet b (f n) (h n) (δ n)) :=
  hgood.mono fun n hn ↦ measureReal_entropyTypicalSet_ge_of_le hb (hf n) (hp n) hn

/-- **Lemma `lm:OtherSets`, unconditional `ℝ≥0∞` form:** holds even when `μ B = ⊤`. -/
theorem measure_ge_of_entropyTypicalSet {X : Type*} [MeasurableSpace X] {b : ℝ} (hb : 1 < b)
    {μ p : Measure X} [IsProbabilityMeasure p] {f : X → ℝ} (hf : Measurable f)
    (hp : p = μ.withDensity fun x ↦ ENNReal.ofReal (f x)) {h δ ε η : ℝ} {B : Set X}
    (hB : MeasurableSet B) (hgood : 1 - ε ≤ p.real (entropyTypicalSet b f h δ))
    (hB_prob : 1 - η ≤ p.real B) :
    ENNReal.ofReal (1 - ε - η) * ENNReal.ofReal (b ^ (h - δ)) ≤ μ B := by
  have hA := measurableSet_entropyTypicalSet (b := b) hf h δ
  have hu := Set.compl_inter (entropyTypicalSet b f h δ) B ▸ measureReal_union_le (μ := p) _ Bᶜ
  simp only [measureReal_compl (hA.inter hB), measureReal_compl hA, measureReal_compl hB,
    probReal_univ] at hu
  have hinter : ENNReal.ofReal (1 - ε - η) ≤ p (entropyTypicalSet b f h δ ∩ B) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top p _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1 := mul_le_mul_right (hinter.trans (measure_inter_entropyTypicalSet_le hb hf hp hB))
    (ENNReal.ofReal (b ^ (h - δ)))
  rwa [← mul_assoc, ofReal_rpow_mul_neg (zero_lt_one.trans hb), one_mul, mul_comm] at h1

/-- **Lemma `lm:OtherSets`, family `ℝ≥0∞` form.** -/
theorem eventually_measure_ge_of_isEntropyGood {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {μ p : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (p n)]
    {f : ∀ n, X n → ℝ} (hf : ∀ n, Measurable (f n))
    (hp : ∀ n, p n = (μ n).withDensity fun x ↦ ENNReal.ofReal (f n x)) {h δ ε η : ℕ → ℝ}
    {B : ∀ n, Set (X n)} (hB : ∀ n, MeasurableSet (B n)) (hgood : isEntropyGood b p f h δ ε)
    (hB_prob : ∀ᶠ n in atTop, (p n).real (B n) ≥ 1 - η n) : ∀ᶠ n in atTop,
      ENNReal.ofReal (1 - ε n - η n) * ENNReal.ofReal (b ^ (h n - δ n)) ≤ μ n (B n) :=
  (hgood.and hB_prob).mono fun n ⟨hgn, hBn⟩ ↦
    measure_ge_of_entropyTypicalSet hb (hf n) (hp n) (hB n) hgn hBn

/-- **Lemma `lm:OtherSets`, real-valued form** (guarded by `μ n (B n) ≠ ⊤`). -/
theorem eventually_measureReal_ge_of_isEntropyGood {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {b : ℝ} (hb : 1 < b) {μ p : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (p n)]
    {f : ∀ n, X n → ℝ} (hf : ∀ n, Measurable (f n))
    (hp : ∀ n, p n = (μ n).withDensity fun x ↦ ENNReal.ofReal (f n x)) {h δ ε η : ℕ → ℝ}
    {B : ∀ n, Set (X n)} (hB : ∀ n, MeasurableSet (B n)) (hB_fin : ∀ᶠ n in atTop, μ n (B n) ≠ ⊤)
    (hgood : isEntropyGood b p f h δ ε) (hB_prob : ∀ᶠ n in atTop, (p n).real (B n) ≥ 1 - η n) :
    ∀ᶠ n in atTop, (1 - ε n - η n) * b ^ (h n - δ n) ≤ (μ n).real (B n) := by
  filter_upwards [eventually_measure_ge_of_isEntropyGood hb hf hp hB hgood hB_prob,
    hB_fin] with n hn hfin
  have hpow := Real.rpow_nonneg (zero_lt_one.trans hb).le (h n - δ n)
  rcases le_total (1 - ε n - η n) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg hpow).trans measureReal_nonneg
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos, ENNReal.toReal_ofReal hpow,
      ← measureReal_def] using ENNReal.toReal_mono hfin hn
end Equipartition

/-! ### 4. The IID scenario (`ex:TTDG`) -/
section IIDScenario
variable {X : Type*} [MeasurableSpace X]

private lemma ae_pos_withDensity_of_nonneg {μ : Measure X} {f : X → ℝ} (hf : Measurable f) :
    ∀ᵐ x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (f x)), 0 < f x := by
  have hS : MeasurableSet {x : X | ¬ 0 < f x} := (measurableSet_lt measurable_const hf).compl
  rw [ae_iff, withDensity_apply _ hS, setLIntegral_congr_fun hS fun x hx ↦
    ENNReal.ofReal_of_nonpos (not_lt.mp hx)]; simp

/-- Product-density identification for IID copies. -/
theorem iid_measure_pi_eq_withDensity {μ₁ p₁ : Measure X} [SigmaFinite μ₁] {f₁ : X → ℝ}
    (hf₁ : Measurable f₁) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hp₁ : p₁ = μ₁.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ p₁) =
      (Measure.pi fun _ : Fin n ↦ μ₁).withDensity fun x ↦ ENNReal.ofReal (∏ k, f₁ (x k)) := by
  rw [hp₁, TauCeti.pi_withDensity (fun _ : Fin n ↦ μ₁) (fun _ ↦ hf₁.ennreal_ofReal)]
  congr 1; ext x; exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hf₁_nonneg (x k)).symm

/-- Almost every sequence under the IID product law has strictly positive coordinate densities. -/
theorem iid_ae_pos_density {μ₁ p₁ : Measure X} [SigmaFinite p₁] {f₁ : X → ℝ} (hf₁ : Measurable f₁)
    (hp₁ : p₁ = μ₁.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ p₁), ∀ k : Fin n, 0 < f₁ (x k) :=
  ae_all_iff.2 fun k ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ p₁) k).ae
    (hp₁ ▸ ae_pos_withDensity_of_nonneg hf₁)

/-- Linear additivity of entropy for IID copies. -/
theorem iid_entropy_eq_mul {μ₁ p₁ : Measure X} [IsProbabilityMeasure p₁] {f₁ : X → ℝ}
    (hf₁ : Measurable f₁) (hp₁ : p₁ = μ₁.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) (b : ℝ)
    (hint : Integrable (fun x ↦ Real.logb b (f₁ x)) p₁) (n : ℕ) :
    Integrable (fun x : Fin n → X ↦ Real.logb b (∏ k : Fin n, f₁ (x k)))
        (Measure.pi fun _ : Fin n ↦ p₁) ∧
      -∫ x : Fin n → X, Real.logb b (∏ k : Fin n, f₁ (x k)) ∂(Measure.pi fun _ : Fin n ↦ p₁) =
        (n : ℝ) * (-∫ x, Real.logb b (f₁ x) ∂p₁) := by
  have hae : (fun x : Fin n → X ↦ Real.logb b (∏ k, f₁ (x k))) =ᵐ[Measure.pi fun _ ↦ p₁]
      fun x ↦ ∑ k, Real.logb b (f₁ (x k)) := (iid_ae_pos_density hf₁ hp₁ n).mono
    fun x hx ↦ Real.logb_prod Finset.univ (fun k ↦ f₁ (x k)) fun k _ ↦ (hx k).ne'
  have hk (k : Fin n) : Integrable (fun x : Fin n → X ↦ Real.logb b (f₁ (x k)))
      (Measure.pi fun _ ↦ p₁) := (measurePreserving_eval _ k).integrable_comp_of_integrable
    (g := fun x ↦ Real.logb b (f₁ x)) hint
  refine ⟨(integrable_finsetSum Finset.univ fun k _ ↦ hk k).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _ fun k _ ↦ hk k]
  simp_rw [fun k : Fin n ↦ integral_comp_eval (μ := fun _ : Fin n ↦ p₁) (i := k)
    hint.aestronglyMeasurable]; simp [Finset.sum_const, nsmul_eq_mul]

/-- Relative differential entropy additivity in nats (`InformationTheory.relDiffEntropy`). -/
theorem iid_relDiffEntropy_eq_mul {μ₁ p₁ : Measure X} [SigmaFinite μ₁] [IsProbabilityMeasure p₁]
    {f₁ : X → ℝ} (hf₁ : Measurable f₁) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hp₁ : p₁ = μ₁.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    (hint : Integrable (fun x ↦ Real.log (f₁ x)) p₁) (n : ℕ) :
    relDiffEntropy (Measure.pi fun _ : Fin n ↦ μ₁) (Measure.pi fun _ : Fin n ↦ p₁) =
      (((n : ℝ) * (-∫ x, Real.log (f₁ x) ∂p₁) : ℝ) : EReal) := by
  let μn := Measure.pi fun _ : Fin n ↦ μ₁; let pn := Measure.pi fun _ : Fin n ↦ p₁
  let fn : (Fin n → X) → ℝ := fun x ↦ ∏ k : Fin n, f₁ (x k)
  have hfm : Measurable fn := by fun_prop
  have hfnn (x) : 0 ≤ fn x := Finset.prod_nonneg fun k _ ↦ hf₁_nonneg (x k)
  have hpn := iid_measure_pi_eq_withDensity hf₁ hf₁_nonneg hp₁ n
  have he := iid_entropy_eq_mul hf₁ hp₁ (Real.exp 1) (by simpa [Real.logb] using hint) n
  simp only [Real.logb, Real.log_exp, div_one] at he
  have hwd : Integrable (fun x ↦ (ENNReal.ofReal (fn x)).toReal • Real.log (fn x)) μn :=
    ((integrable_withDensity_iff hfm.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
      (hpn ▸ he.1)).congr (.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hcg : (fun x ↦ (pn.rnDeriv μn x).toReal * Real.log (pn.rnDeriv μn x).toReal) =ᵐ[μn]
      fun x ↦ (ENNReal.ofReal (fn x)).toReal • Real.log (fn x) :=
    (hpn ▸ Measure.rnDeriv_withDensity μn hfm.ennreal_ofReal).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, ENNReal.toReal_ofReal (hfnn x), smul_eq_mul]
  have h_ac : pn ≪ μn := by
    dsimp only [pn, μn]; rw [hpn]; exact withDensity_absolutelyContinuous _ _
  rw [relDiffEntropy_of_integrable h_ac (hwd.congr hcg.symm)]; congr 1
  rw [integral_congr_ae hcg, ← integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← hpn]; exact he.2

/-- Explicit Chebyshev WLLN lower bound for the IID `δ`-typical set (`ex:TTDG`). -/
theorem iid_measureReal_entropyTypicalSet_ge_chebyshev {μ₁ p₁ : Measure X}
    [IsProbabilityMeasure p₁] {f₁ : X → ℝ} (hf₁ : Measurable f₁)
    (hp₁ : p₁ = μ₁.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) {b ξ : ℝ} (hξ : 0 < ξ)
    (hmem : MemLp (fun x ↦ -Real.logb b (f₁ x)) 2 p₁) {n : ℕ} (hn : 1 ≤ n) :
    1 - Var[fun x ↦ -Real.logb b (f₁ x); p₁] / ((n : ℝ) * ξ ^ 2) ≤
      (Measure.pi fun _ : Fin n ↦ p₁).real
        (entropyTypicalSet b (fun x : Fin n → X ↦ ∏ k : Fin n, f₁ (x k))
          ((n : ℝ) * (-∫ x, Real.logb b (f₁ x) ∂p₁)) ((n : ℝ) * ξ)) := by
  let h₁ := -∫ x, Real.logb b (f₁ x) ∂p₁; let pn := Measure.pi fun _ : Fin n ↦ p₁
  let g : X → ℝ := fun x ↦ -Real.logb b (f₁ x); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let A := entropyTypicalSet b (fun x : Fin n → X ↦ ∏ k : Fin n, f₁ (x k))
    ((n : ℝ) * h₁) ((n : ℝ) * ξ)
  let B : Set (Fin n → X) := {x | ξ ≤ |(∑ k : Fin n, g (x k)) / (n : ℝ) - h₁|}
  have hAm : MeasurableSet A := measurableSet_entropyTypicalSet (by fun_prop) _ _
  have hsub : Aᶜ ≤ᵐ[pn] B := (iid_ae_pos_density hf₁ hp₁ n).mono fun x hx hxA ↦ by
    change ξ ≤ |(∑ k : Fin n, g (x k)) / (n : ℝ) - h₁|; refine not_lt.mp fun hlt ↦ hxA ?_
    rw [show (∑ k : Fin n, g (x k)) / (n : ℝ) - h₁ = ((∑ k : Fin n, g (x k)) - n * h₁) / n by
      field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos] at hlt
    exact (mem_entropyTypicalSet_iff_abs _ _ _ _ _).2 ⟨Finset.prod_pos fun k _ ↦ hx k, by
      rw [show -Real.logb b (∏ k : Fin n, f₁ (x k)) = ∑ k : Fin n, g (x k) by
        simp [g, Real.logb_prod _ _ fun k _ ↦ (hx k).ne', Finset.sum_neg_distrib]]; linarith⟩
  have hcheb : pn.real B ≤ Var[g; p₁] / ((n : ℝ) * ξ ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))
      (by simpa [B, g, h₁, integral_neg, pn] using
        TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin n) hmem hξ)
  have hsr := ENNReal.toReal_mono (measure_ne_top pn _) (measure_mono_ae hsub)
  rw [← measureReal_def, ← measureReal_def, measureReal_compl hAm, probReal_univ] at hsr
  linarith

/-- **IID WLLN goodness (`ex:TTDG`):** `δ n = n * ξ` is `ε₀`-good for `ξ, ε₀ > 0` whenever
`-log_b f₁` is `p₁`-integrable (without requiring finite second moment). -/
theorem isEntropyGood_iid_linear {μ₁ p₁ : Measure X} [IsProbabilityMeasure p₁] {f₁ : X → ℝ}
    (hf₁ : Measurable f₁) (hp₁ : p₁ = μ₁.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    {b ξ ε₀ : ℝ} (hξ : 0 < ξ) (hε₀ : 0 < ε₀)
    (hint : Integrable (fun x ↦ -Real.logb b (f₁ x)) p₁) :
    isEntropyGood b (fun n ↦ Measure.pi fun _ : Fin n ↦ p₁) (fun n x ↦ ∏ k : Fin n, f₁ (x k))
      (fun n ↦ (n : ℝ) * (-∫ x, Real.logb b (f₁ x) ∂p₁)) (fun n ↦ (n : ℝ) * ξ)
      (fun _ ↦ ε₀) := by
  let g : X → ℝ := fun x ↦ -Real.logb b (f₁ x)
  let h₁ : ℝ := -∫ x, Real.logb b (f₁ x) ∂p₁
  let P : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ p₁
  let proj : ∀ n, (ℕ → X) → (Fin n → X) := fun n ω k ↦ ω k.1
  let A : ∀ n, Set (Fin n → X) := fun n ↦
    entropyTypicalSet b (fun x : Fin n → X ↦ ∏ k : Fin n, f₁ (x k)) ((n : ℝ) * h₁) ((n : ℝ) * ξ)
  let F : ℕ → (ℕ → X) → ℝ := fun n ω ↦ (proj n ⁻¹' A n).indicator (fun _ ↦ (1 : ℝ)) ω
  have hπ (n : ℕ) : Measurable (proj n) :=
    Measurable.of_eval fun k : Fin n ↦ measurable_pi_apply k.1
  have hAm (n : ℕ) : MeasurableSet (A n) := measurableSet_entropyTypicalSet (by fun_prop) _ _
  have hmap (n : ℕ) : P.map (proj n) = Measure.pi fun _ : Fin n ↦ p₁ := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hae_pos : ∀ᵐ ω ∂P, ∀ i : ℕ, 0 < f₁ (ω i) := ae_all_iff.2 fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ p₁) i).quasiMeasurePreserving.ae
      (hp₁ ▸ ae_pos_withDensity_of_nonneg hf₁)
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ F n ω) atTop (𝓝 1) := by
    filter_upwards [strong_law_ae_infinitePi p₁ hint, hae_pos] with ω hsl hpos
    have hsl' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i)) atTop (𝓝 h₁) := by
      simpa only [smul_eq_mul, g, h₁, integral_neg] using hsl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hsl').1 (h₁ - ξ) (by linarith),
      (tendsto_order.mp hsl').2 (h₁ + ξ) (by linarith), eventually_ge_atTop 1] with n hlo hhi hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_eq : -Real.logb b (∏ k : Fin n, f₁ (ω k.1)) =
        ∑ i ∈ Finset.range n, g (ω i) := by
      rw [Real.logb_prod _ _ fun k _ ↦ (hpos k.1).ne', ← Finset.sum_neg_distrib]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ g (ω i)) n
    have hlo' : (n : ℝ) * h₁ - (n : ℝ) * ξ ≤ -Real.logb b (∏ k : Fin n, f₁ (ω k.1)) := by
      rw [hsum_eq]; rw [inv_mul_eq_div, lt_div_iff₀ hnpos] at hlo; linarith
    have hhi' : -Real.logb b (∏ k : Fin n, f₁ (ω k.1)) ≤ (n : ℝ) * h₁ + (n : ℝ) * ξ := by
      rw [hsum_eq]; rw [inv_mul_eq_div, div_lt_iff₀ hnpos] at hhi; linarith
    have hmem : ω ∈ proj n ⁻¹' A n := by
      rw [Set.mem_preimage, mem_entropyTypicalSet_iff]
      exact ⟨Finset.prod_pos fun k _ ↦ hpos k.1, hlo', hhi'⟩
    exact (Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))).symm
  have htend_int := tendsto_integral_of_dominated_convergence (F := F)
    (fun _ : ℕ → X ↦ (1 : ℝ))
    (fun n ↦ (measurable_one.indicator ((hAm n).preimage (hπ n))).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ .of_forall fun ω ↦ by
      change ‖(proj n ⁻¹' A n).indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1
      by_cases hω : ω ∈ proj n ⁻¹' A n <;> simp [hω]) hae_lim
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at htend_int
  have htend : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ p₁).real (A n)) atTop (𝓝 1) :=
    htend_int.congr fun n ↦ by
      change ∫ ω, (proj n ⁻¹' A n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
      rw [integral_indicator_const (1 : ℝ) ((hAm n).preimage (hπ n)), smul_eq_mul, mul_one,
        ← map_measureReal_apply (hπ n) (hAm n), hmap n]
  exact ((tendsto_order.mp htend).1 (1 - ε₀) (by linarith)).mono fun _ hn ↦ hn.le

private lemma null_frontier_Icc {ν : Measure ℝ} [NullSingletonClass ν] (a b : ℝ) :
    ν (frontier (Set.Icc a b)) = 0 :=
  measure_mono_null (fun _ hx ↦ by
    rw [isClosed_Icc.frontier_eq, Set.mem_sdiff, Set.mem_Icc, interior_Icc, Set.mem_Ioo] at hx
    exact hx.1.1.eq_or_lt.elim (fun h ↦ Or.inl h.symm)
      (fun hal ↦ Or.inr (le_antisymm hx.1.2 (not_lt.mp fun hlt ↦ hx.2 ⟨hal, hlt⟩))))
    (measure_union_null (measure_singleton a) (measure_singleton b))

private lemma measureReal_gaussianReal_Icc {v : ℝ≥0} (hv : v ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    (gaussianReal 0 v).real (Set.Icc (-c) c) = 1 - 2 * gaussianQ (c / √(v : ℝ)) := by
  rw [measureReal_gaussianReal_eq_cdf_zero_one 0 hv (by linarith) Ioo_subset_Icc_self le_rfl,
    sub_zero, sub_zero, neg_div, ← gaussianQ_eq_cdf_neg]
  linarith [gaussianQ_eq_one_sub_cdf (c / √(v : ℝ))]

/-- **IID CLT convergence (`ex:TTDG`):** `p^[n](A^[n](p, c * √n)) → 1 - 2 * Q(c / σ)`. -/
theorem tendsto_iid_entropyTypicalSet_clt {μ₁ p₁ : Measure X} [IsProbabilityMeasure p₁]
    {f₁ : X → ℝ} (hf₁ : Measurable f₁) (hp₁ : p₁ = μ₁.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    {b c : ℝ} (hc : 0 ≤ c) (hmem : MemLp (fun x ↦ -Real.logb b (f₁ x)) 2 p₁)
    (hvar : 0 < Var[fun x ↦ -Real.logb b (f₁ x); p₁]) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ p₁).real
      (entropyTypicalSet b (fun x : Fin n → X ↦ ∏ k : Fin n, f₁ (x k))
        ((n : ℝ) * (-∫ x, Real.logb b (f₁ x) ∂p₁)) (c * √(n : ℝ))))
      atTop (𝓝 (1 - 2 * gaussianQ (c / √Var[fun x ↦ -Real.logb b (f₁ x); p₁]))) := by
  let h₁ := -∫ x, Real.logb b (f₁ x) ∂p₁; let P := Measure.infinitePi fun _ : ℕ ↦ p₁
  let g : X → ℝ := fun x ↦ -Real.logb b (f₁ x); let Y : ℕ → (ℕ → X) → ℝ := fun k ω ↦ g (ω k)
  have hgm : Measurable g := ((Real.measurable_log.comp hf₁).div_const _).neg
  have hY0 : IdentDistrib (Y 0) g P p₁ := ⟨(hgm.comp (measurable_pi_apply 0)).aemeasurable,
    hgm.aemeasurable, by rw [show (Y 0) = g ∘ fun ω : ℕ → X ↦ ω 0 from rfl,
      ← Measure.map_map hgm (measurable_pi_apply 0), Measure.infinitePi_map_eval]⟩
  have hY0_int : P[Y 0] = h₁ := by rw [hY0.integral_eq]; simp [g, h₁, integral_neg]
  let v : ℝ≥0 := Var[g; p₁].toNNReal; have hv_ne : v ≠ 0 := (Real.toNNReal_pos.mpr hvar).ne'
  have hv_coe : (v : ℝ) = Var[g; p₁] := Real.coe_toNNReal _ (variance_nonneg _ _)
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hlim := (tendstoInDistribution_inv_sqrt_mul_sum_sub (X := Y) (P := P)
    (P' := gaussianReal 0 v) (Y := id) (hY0.variance_eq ▸ hZ) (hY0.memLp_iff.mpr hmem)
    ((iIndepFun_eval_infinitePi (fun _ : ℕ ↦ p₁)).comp (fun _ ↦ g) (fun _ ↦ hgm))
    (fun k ↦ (Measure.identDistrib_eval_infinitePi p₁ k 0).comp hgm)).tendsto
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv_ne
  have hport := (ENNReal.tendsto_toReal (measure_ne_top (Measure.map id (gaussianReal 0 v))
    (Set.Icc (-c) c))).comp (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim
      (by simpa [hZ.map_eq] using null_frontier_Icc (ν := gaussianReal 0 v) (-c) c))
  simp only [ProbabilityMeasure.coe_mk, hZ.map_eq, ← measureReal_def,
    measureReal_gaussianReal_Icc hv_ne hc, hv_coe] at hport
  refine hport.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  let S : (Fin n → X) → ℝ := fun x ↦ (√(n : ℝ))⁻¹ * (∑ k : Fin n, g (x k) - (n : ℝ) * h₁)
  have hSm : Measurable S := by fun_prop
  have hmap : P.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * P[Y 0])) =
      (Measure.pi fun _ : Fin n ↦ p₁).map S := by
    rw [← show P.map (fun (ω : ℕ → X) (k : Fin n) ↦ ω k.1) = Measure.pi fun _ : Fin n ↦ p₁ by
      rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi],
      Measure.map_map hSm (Measurable.of_eval fun k : Fin n ↦ measurable_pi_apply k.1)]
    congr 1; ext ω; simp [S, Y, hY0_int, Finset.sum_range]
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ p₁),
      x ∈ entropyTypicalSet b (fun x ↦ ∏ k : Fin n, f₁ (x k)) ((n : ℝ) * h₁) (c * √(n : ℝ)) ↔
        S x ∈ Set.Icc (-c) c := (iid_ae_pos_density hf₁ hp₁ n).mono fun x hx ↦ by
    rw [mem_entropyTypicalSet_iff_abs, show -Real.logb b (∏ k : Fin n, f₁ (x k)) = ∑ k, g (x k)
      by simp [g, Real.logb_prod _ _ fun k _ ↦ (hx k).ne', Finset.sum_neg_distrib]]
    simp only [Finset.prod_pos fun k _ ↦ hx k, true_and]
    rw [Set.mem_Icc, ← abs_le]; dsimp only [S]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hsq), inv_mul_le_iff₀ hsq, mul_comm (√(n : ℝ)) c]
  dsimp only [Function.comp_apply]
  rw [← measureReal_def, hmap, map_measureReal_apply hSm measurableSet_Icc]
  exact measureReal_congr (hae.mono fun _ h ↦ h.symm)

private lemma gaussianQInv_half_pos {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < gaussianQInv (ε₀ / 2) := by
  rw [← gaussianQInv_gaussianQ 0, gaussianQ_zero]; exact strictAntiOn_gaussianQInv
    ⟨half_pos hε₀.1, by linarith [hε₀.2]⟩ (by norm_num) (by linarith [hε₀.2])

/-- **IID CLT sharp goodness (`ex:TTDG`):** `2 * Q(c / σ) < ε₀ → isEntropyGood`. -/
theorem isEntropyGood_iid_of_gt_two_mul_gaussianQ {μ₁ p₁ : Measure X} [IsProbabilityMeasure p₁]
    {f₁ : X → ℝ} (hf₁ : Measurable f₁) (hp₁ : p₁ = μ₁.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    {b c ε₀ : ℝ} (hc : 0 ≤ c) (hmem : MemLp (fun x ↦ -Real.logb b (f₁ x)) 2 p₁)
    (hvar : 0 < Var[fun x ↦ -Real.logb b (f₁ x); p₁])
    (hstrict : 2 * gaussianQ (c / √Var[fun x ↦ -Real.logb b (f₁ x); p₁]) < ε₀) :
    isEntropyGood b (fun n ↦ Measure.pi fun _ : Fin n ↦ p₁) (fun n x ↦ ∏ k : Fin n, f₁ (x k))
      (fun n ↦ (n : ℝ) * (-∫ x, Real.logb b (f₁ x) ∂p₁)) (fun n ↦ c * √(n : ℝ)) (fun _ ↦ ε₀) :=
  ((tendsto_order.mp (tendsto_iid_entropyTypicalSet_clt hf₁ hp₁ hc hmem hvar)).1
    (1 - ε₀) (by linarith)).mono fun _ hn ↦ hn.le

/-- **IID CLT sharp non-goodness (`ex:TTDG`):** `ε₀ < 2 * Q(c / σ) → ¬ isEntropyGood`. -/
theorem not_isEntropyGood_iid_of_lt_two_mul_gaussianQ {μ₁ p₁ : Measure X}
    [IsProbabilityMeasure p₁] {f₁ : X → ℝ} (hf₁ : Measurable f₁)
    (hp₁ : p₁ = μ₁.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) {b c ε₀ : ℝ} (hε₀ : ε₀ < 1)
    (hmem : MemLp (fun x ↦ -Real.logb b (f₁ x)) 2 p₁)
    (hvar : 0 < Var[fun x ↦ -Real.logb b (f₁ x); p₁])
    (hstrict : ε₀ < 2 * gaussianQ (c / √Var[fun x ↦ -Real.logb b (f₁ x); p₁])) :
    ¬ isEntropyGood b (fun n ↦ Measure.pi fun _ : Fin n ↦ p₁) (fun n x ↦ ∏ k : Fin n, f₁ (x k))
      (fun n ↦ (n : ℝ) * (-∫ x, Real.logb b (f₁ x) ∂p₁)) (fun n ↦ c * √(n : ℝ))
      (fun _ ↦ ε₀) := by
  intro hg; rcases lt_or_ge c 0 with hc | hc
  · obtain ⟨n, hn, hle⟩ := ((eventually_ge_atTop 1).and hg).exists
    rw [entropyTypicalSet_eq_empty_of_neg _ _ (mul_neg_of_neg_of_pos hc
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))), measureReal_empty] at hle; linarith
  · obtain ⟨_, hlt, hge⟩ := (((tendsto_order.mp (tendsto_iid_entropyTypicalSet_clt hf₁ hp₁ hc
      hmem hvar)).2 (1 - ε₀) (by linarith)).and hg).exists; linarith

/-- **`eq:IIDeG` goodness form:** `σ * Q⁻¹(ε₀ / 2) < c → isEntropyGood` for `ε₀ ∈ (0, 1)`. -/
theorem isEntropyGood_iid_of_gaussianQInv_lt {μ₁ p₁ : Measure X} [IsProbabilityMeasure p₁]
    {f₁ : X → ℝ} (hf₁ : Measurable f₁) (hp₁ : p₁ = μ₁.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    {b c ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmem : MemLp (fun x ↦ -Real.logb b (f₁ x)) 2 p₁)
    (hvar : 0 < Var[fun x ↦ -Real.logb b (f₁ x); p₁])
    (hstrict : √Var[fun x ↦ -Real.logb b (f₁ x); p₁] * gaussianQInv (ε₀ / 2) < c) :
    isEntropyGood b (fun n ↦ Measure.pi fun _ : Fin n ↦ p₁) (fun n x ↦ ∏ k : Fin n, f₁ (x k))
      (fun n ↦ (n : ℝ) * (-∫ x, Real.logb b (f₁ x) ∂p₁)) (fun n ↦ c * √(n : ℝ)) (fun _ ↦ ε₀) :=
  isEntropyGood_iid_of_gt_two_mul_gaussianQ hf₁ hp₁
    ((mul_nonneg (Real.sqrt_nonneg _) (gaussianQInv_half_pos hε₀).le).trans hstrict.le) hmem hvar
    (by have hq := (gaussianQInv_lt_iff ⟨half_pos hε₀.1, by linarith [hε₀.2]⟩).mp
          ((lt_div_iff₀' (Real.sqrt_pos.mpr hvar)).mpr hstrict); linarith)

/-- For all `n ≥ 20`, the `χ²_n` central probability on `[n - 4 n, n + 4 n]` is strictly below
`1 - 2 Q(√(8 n))`, witnessing slower `χ²_n` upper-tail decay than Gaussian `Q(√(8 n))`. -/
theorem chiSquared_Icc_four_mul_lt_one_sub_two_mul_gaussianQ {n : ℕ} (hn20 : 20 ≤ n) :
    (chiSquaredMeasure (n : ℝ)).real
        (Set.Icc ((n : ℝ) - 2 * (2 * (n : ℝ))) ((n : ℝ) + 2 * (2 * (n : ℝ)))) <
      1 - 2 * gaussianQ (√(8 * (n : ℝ))) := by
  have hn1 : 1 ≤ n := by omega
  have hn20r : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
  have := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  have hle := measureReal_mono (μ := chiSquaredMeasure (n : ℝ))
    (show Set.Ioi (5 * (n : ℝ)) ⊆ (Set.Icc ((n : ℝ) - 2 * (2 * (n : ℝ)))
      ((n : ℝ) + 2 * (2 * (n : ℝ))))ᶜ from fun _ (hx : 5 * (n : ℝ) < _) ⟨_, _⟩ ↦ by linarith)
  rw [measureReal_compl measurableSet_Icc, probReal_univ] at hle
  have hlow : gaussianPDFReal 0 1 (√(5 * (n : ℝ)) + 1) ≤
      (chiSquaredMeasure (n : ℝ)).real (Set.Ioi (5 * (n : ℝ))) := by
    rw [show chiSquaredMeasure (n : ℝ) = (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun y : Fin n → ℝ ↦ ∑ i, y i ^ 2) by
        simpa [Fintype.card_fin] using (map_sum_sq_pi_gaussianReal (ι := Fin n) 1).symm,
      map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    refine (gaussianPDFReal_add_one_le_measureReal_map_abs_Ioi (Real.sqrt_nonneg _)).trans ?_
    rw [map_measureReal_apply continuous_abs.measurable measurableSet_Ioi]
    nth_rw 1 [← (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) ⟨0, hn1⟩).map_eq]
    rw [map_measureReal_apply (by exact measurable_pi_apply (⟨0, hn1⟩ : Fin n))
      (measurableSet_Ioi.preimage continuous_abs.measurable)]
    refine measureReal_mono fun y (hy : √(5 * (n : ℝ)) < |y ⟨0, hn1⟩|) ↦ ?_
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt_sqrt_iff (by positivity)] at hy
    exact lt_of_lt_of_le hy (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _))
  have hqub := gaussianQ_le_half_mul_exp_neg_sq_div_two (Real.sqrt_nonneg (8 * (n : ℝ)))
  rw [Real.sq_sqrt (by positivity), show -(8 * (n : ℝ)) / 2 = -4 * (n : ℝ) by ring] at hqub
  have hs : 2 * √(5 * (n : ℝ)) ≤ (n : ℝ) :=
    (le_div_iff₀' two_pos).mp (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hn20r]⟩)
  have hpi : √(2 * π) < Real.exp (4 * (n : ℝ) - (√(5 * (n : ℝ)) + 1) ^ 2 / 2) := by
    have h2 : √(2 * π) < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
    linarith [h2, Real.add_one_le_exp (4 * (n : ℝ) - (√(5 * (n : ℝ)) + 1) ^ 2 / 2), hs,
      hn20r, show (√(5 * (n : ℝ)) + 1) ^ 2 = 5 * (n : ℝ) + 2 * √(5 * (n : ℝ)) + 1 by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 5 * (n : ℝ))]]
  have hgap : Real.exp (-4 * (n : ℝ)) < gaussianPDFReal 0 1 (√(5 * (n : ℝ)) + 1) := by
    have hm := mul_lt_mul_of_pos_right hpi (Real.exp_pos (-4 * (n : ℝ)))
    rw [← Real.exp_add, show 4 * (n : ℝ) - (√(5 * (n : ℝ)) + 1) ^ 2 / 2 + -4 * (n : ℝ) =
      -((√(5 * (n : ℝ)) + 1) ^ 2 / 2) by ring] at hm
    rwa [gaussianPDFReal_zero_one, lt_inv_mul_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  linarith

/-- Reusable `χ²_n` lower-tail violation showing that `[n - 4 n, n + 4 n]` does not eventually
carry probability `≥ 1 - 2 Q(√(8 n))`. -/
theorem not_eventually_gaussianQ_eight_mul_le_chiSquared :
    ¬ ∀ᶠ n : ℕ in atTop, 1 - 2 * gaussianQ (√(8 * (n : ℝ))) ≤
      (chiSquaredMeasure (n : ℝ)).real
        (Set.Icc ((n : ℝ) - 2 * (2 * (n : ℝ))) ((n : ℝ) + 2 * (2 * (n : ℝ)))) := by
  intro h
  obtain ⟨n, hn20, hn_le⟩ := ((eventually_ge_atTop 20).and h).exists
  exact absurd (chiSquared_Icc_four_mul_lt_one_sub_two_mul_gaussianQ hn20) (not_lt.mpr hn_le)

/-- Counterexample to the unrestricted `ex:TTDG` / `eq:IIDeG` (L264–278) equivalence: even for
i.i.d. standard Gaussian observations `X_k ∼ N(0, 1)` (`b = exp 1`), taking `δ n = 2 n` and
`ε n = 2 Q(√(8 n))` satisfies both CLT threshold inequalities for all `n ≥ 1`, yet fails
`ε`-goodness. -/
theorem not_eq_IIDeG_unrestricted :
    ∃ (μ₁ p₁ : Measure ℝ) (f₁ : ℝ → ℝ) (b : ℝ) (δ ε : ℕ → ℝ),
      IsProbabilityMeasure p₁ ∧ Measurable f₁ ∧
      (p₁ = μ₁.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ∧
      1 < b ∧ MemLp (fun x ↦ -Real.logb b (f₁ x)) 2 p₁ ∧
      0 < Var[fun x ↦ -Real.logb b (f₁ x); p₁] ∧
      (∀ᶠ n in atTop, 0 < δ n ∧ 0 < ε n ∧ ε n < 1) ∧
      (∀ᶠ n in atTop, ε n ≥ 2 * gaussianQ (δ n /
        (√Var[fun x ↦ -Real.logb b (f₁ x); p₁] * √(n : ℝ)))) ∧
      (∀ᶠ n in atTop, δ n ≥ √Var[fun x ↦ -Real.logb b (f₁ x); p₁] *
        √(n : ℝ) * gaussianQInv (ε n / 2)) ∧
      ¬ isEntropyGood b (fun n ↦ Measure.pi fun _ : Fin n ↦ p₁)
          (fun n x ↦ ∏ k : Fin n, f₁ (x k))
          (fun n ↦ (n : ℝ) * (-∫ x, Real.logb b (f₁ x) ∂p₁)) δ ε := by
  let p₁ : Measure ℝ := gaussianReal 0 1
  let f₁ : ℝ → ℝ := gaussianPDFReal 0 1
  let b : ℝ := Real.exp 1
  let δ : ℕ → ℝ := fun n ↦ 2 * (n : ℝ)
  let ε : ℕ → ℝ := fun n ↦ 2 * gaussianQ (√(8 * (n : ℝ)))
  have hg_eq (x : ℝ) : -Real.logb b (f₁ x) = Real.log (√(2 * π)) + 2⁻¹ * x ^ 2 := by
    simp only [b, f₁, gaussianPDFReal_def, Real.logb, Real.log_exp, div_one, NNReal.coe_one,
      mul_one, sub_zero]
    rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]; ring
  have hsq_memLp : MemLp (fun x : ℝ ↦ x ^ 2) 2 p₁ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      ((show (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x ↦ x ^ 4 from by ext x; ring) ▸
        TauCeti.integrable_pow_gaussianReal 0 1 4)
  have hg_memLp : MemLp (fun x ↦ -Real.logb b (f₁ x)) 2 p₁ := by
    rw [show (fun x ↦ -Real.logb b (f₁ x)) = fun x ↦ Real.log (√(2 * π)) + 2⁻¹ * x ^ 2 from
      funext hg_eq]
    exact (memLp_const (Real.log (√(2 * π)))).add (hsq_memLp.const_mul 2⁻¹)
  have hvar_sq : Var[fun x ↦ x ^ 2; p₁] = 2 := by
    rw [variance_eq_sub hsq_memLp]
    simp only [Pi.pow_apply, p₁, TauCeti.Probability.integral_sq_gaussianReal]
    rw [show (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x ↦ (x - 0) ^ (2 * 2) by ext x; ring,
      TauCeti.Probability.integral_sub_pow_four_gaussianReal]; norm_num
  have hvar : Var[fun x ↦ -Real.logb b (f₁ x); p₁] = 1 / 2 := by
    rw [variance_congr (.of_forall hg_eq),
      variance_const_add (hsq_memLp.aestronglyMeasurable.const_mul _) _, variance_const_mul,
      hvar_sq]; norm_num
  have hint_g : -∫ x, Real.logb b (f₁ x) ∂p₁ = Real.log (√(2 * π)) + 2⁻¹ := by
    rw [← integral_neg]; simp_rw [show (fun x ↦ -Real.logb b (f₁ x)) =
      fun x ↦ Real.log (√(2 * π)) + 2⁻¹ * x ^ 2 from funext hg_eq]
    rw [integral_add (integrable_const _) ((hsq_memLp.integrable one_le_two).const_mul _),
      integral_const, integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal]; simp
  refine ⟨volume, p₁, f₁, b, δ, ε, inferInstance, measurable_gaussianPDFReal 0 1,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, Real.one_lt_exp_iff.mpr zero_lt_one,
    hg_memLp, by linarith [hvar], ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hq := strictAnti_gaussianQ (by positivity : 0 < √(8 * (n : ℝ)))
    exact ⟨by positivity, mul_pos two_pos (gaussianQ_pos _), by linarith [gaussianQ_zero]⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hvar, ← Real.sqrt_sq (by positivity : 0 ≤ δ n / (√(1 / 2 : ℝ) * √(n : ℝ))),
      show (δ n / (√(1 / 2 : ℝ) * √(n : ℝ))) ^ 2 = 8 * (n : ℝ) by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp.le]
        field_simp; ring]
  · refine Eventually.of_forall fun n ↦ ?_
    rw [hvar, show ε n / 2 = gaussianQ (√(8 * (n : ℝ))) by dsimp only [ε]; ring,
      gaussianQInv_gaussianQ, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg n),
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) * ((n : ℝ) * (8 * (n : ℝ))) = (2 * (n : ℝ)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  · intro hgood
    refine not_eventually_gaussianQ_eight_mul_le_chiSquared (hgood.mono fun n hn ↦ ?_)
    have hset : entropyTypicalSet b (fun x : Fin n → ℝ ↦ ∏ k, f₁ (x k))
        ((n : ℝ) * (-∫ x, Real.logb b (f₁ x) ∂p₁)) (δ n) =
        (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k ^ 2) ⁻¹'
          Set.Icc ((n : ℝ) - 2 * (2 * (n : ℝ))) ((n : ℝ) + 2 * (2 * (n : ℝ))) := by
      ext x
      rw [mem_entropyTypicalSet_iff_abs, hint_g]
      have hf_ne (k : Fin n) : f₁ (x k) ≠ 0 := (gaussianPDFReal_pos 0 1 (x k) one_ne_zero).ne'
      have hpos : 0 < ∏ k : Fin n, f₁ (x k) :=
        Finset.prod_pos fun k _ ↦ gaussianPDFReal_pos 0 1 (x k) one_ne_zero
      have hlog : -Real.logb b (∏ k : Fin n, f₁ (x k)) =
          (n : ℝ) * Real.log (√(2 * π)) + 2⁻¹ * ∑ k : Fin n, x k ^ 2 := by
        rw [Real.logb_prod _ _ fun k _ ↦ hf_ne k, ← Finset.sum_neg_distrib]
        simp_rw [hg_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
      simp only [hpos, true_and, hlog, Set.mem_preimage, Set.mem_Icc, abs_sub_le_iff]
      dsimp only [δ]
      constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Icc,
      show (Measure.pi fun _ : Fin n ↦ p₁).map (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k ^ 2) =
        chiSquaredMeasure (n : ℝ) by
        simpa [Fintype.card_fin, p₁] using map_sum_sq_pi_gaussianReal (ι := Fin n) 1]
      at hn
    exact hn
end IIDScenario

/-! ### 5. The dependent Gaussian case (`sec:typicalG`) -/
section DependentGaussian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact Gaussian log-density identity (`sec:typicalG`). -/
theorem multivariateGaussian_neg_log_pdf_sub_entropy {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (x : EuclideanSpace ℝ ι) :
    -Real.log (multivariateGaussianPDFReal 0 Λ x) -
        (multivariateDiffEntropy (multivariateGaussian 0 Λ)).toReal =
      2⁻¹ * (⟪x, Λ⁻¹.toEuclideanLin x⟫ - (Fintype.card ι : ℝ)) := by
  rw [multivariateDiffEntropy_multivariateGaussian 0 hΛ, EReal.toReal_coe,
    multivariateGaussianPDFReal_def]; dsimp only
  rw [sub_zero, Real.log_mul (mul_ne_zero (by positivity)
    (Real.rpow_pos_of_pos hΛ.det_pos _).ne') (by positivity), Real.log_mul (by positivity)
    (Real.rpow_pos_of_pos hΛ.det_pos _).ne', Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow hΛ.det_pos, Real.log_exp, Real.log_exp]; ring

/-- Quadratic-form characterization of the Gaussian `δ`-typical set in nats (`L360-363`). -/
theorem mem_entropyTypicalSet_multivariateGaussian_iff {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (δ : ℝ) (x : EuclideanSpace ℝ ι) :
    x ∈ entropyTypicalSet (Real.exp 1) (multivariateGaussianPDFReal 0 Λ)
        (multivariateDiffEntropy (multivariateGaussian 0 Λ)).toReal δ ↔
      |⟪x, Λ⁻¹.toEuclideanLin x⟫ - (Fintype.card ι : ℝ)| ≤ 2 * δ := by
  rw [mem_entropyTypicalSet_iff_abs, Real.logb, Real.log_exp, div_one,
    multivariateGaussian_neg_log_pdf_sub_entropy hΛ x, abs_mul, abs_of_pos (by norm_num)]
  simp only [multivariateGaussianPDFReal_pos hΛ.det_pos (0 : EuclideanSpace ℝ ι) x, true_and]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Whitening transformation (`eq:matSQRT`): `(CFC.sqrt Λ)⁻¹` sends `N(0, Λ)` to `N(0, I)`. -/
theorem map_whiten_multivariateGaussian {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) Λ).map ((CFC.sqrt Λ)⁻¹.toEuclideanLin) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) 1 := by
  let R := CFC.sqrt Λ; have hRR : R * R = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.posSemidef.nonneg
  have hR_det : IsUnit R.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hp := hΛ.det_pos; rw [← hRR, Matrix.det_mul, h0, mul_zero] at hp; exact lt_irrefl 0 hp
  have hcov : R⁻¹ * Λ * (R⁻¹)ᵀ = 1 := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Λ)).isHermitian.eq]
    nth_rw 1 [← hRR]; rw [← Matrix.mul_assoc R⁻¹ R R, Matrix.nonsing_inv_mul R hR_det,
      one_mul, Matrix.mul_nonsing_inv R hR_det]
  simpa [hcov] using map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) hΛ.posSemidef R⁻¹ 0

/-- Quadratic form law: under `N(0, Λ)` with `Λ.PosDef`, `⟪X, Λ⁻¹ X⟫ ∼ χ²_d`. -/
theorem map_quadForm_multivariateGaussian {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) Λ).map (fun x ↦ ⟪x, Λ⁻¹.toEuclideanLin x⟫) =
      chiSquaredMeasure (Fintype.card ι) := by
  let R := CFC.sqrt Λ
  have hA : (R⁻¹)ᴴ * 1 * R⁻¹ = Λ⁻¹ := by
    rw [mul_one, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Λ)).isHermitian.inv.eq,
      ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self Λ hΛ.posSemidef.nonneg]
  have hAm : Measurable fun x : EuclideanSpace ℝ ι ↦ R⁻¹.toEuclideanLin x :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹).continuous.measurable
  have hnm : Measurable fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2 := (continuous_norm.pow 2).measurable
  rw [show (fun x : EuclideanSpace ℝ ι ↦ ⟪x, Λ⁻¹.toEuclideanLin x⟫) =
      (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ∘ fun x ↦ R⁻¹.toEuclideanLin x from by
    ext x; dsimp only [Function.comp_apply]
    rw [← real_inner_self_eq_norm_sq, ← hA,
      ← Matrix.inner_toEuclideanLin_toEuclideanLin R⁻¹ 1 x]; simp,
    ← Measure.map_map hnm hAm, map_whiten_multivariateGaussian hΛ,
    multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map hnm (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable]
  trans (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map fun y : ι → ℝ ↦ ∑ i : ι, y i ^ 2
  · congr 1; ext y; simp [EuclideanSpace.real_norm_sq_eq]
  · rw [map_sum_sq_pi_gaussianReal 1]; simp

/-- Exact chi-squared probability identity for the Gaussian `δ`-typical set (`L370-374`). -/
theorem measureReal_entropyTypicalSet_multivariateGaussian {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (δ : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) Λ).real
        (entropyTypicalSet (Real.exp 1) (multivariateGaussianPDFReal 0 Λ)
          (multivariateDiffEntropy (multivariateGaussian 0 Λ)).toReal δ) =
      (chiSquaredMeasure (Fintype.card ι)).real
        (Set.Icc ((Fintype.card ι : ℝ) - 2 * δ) ((Fintype.card ι : ℝ) + 2 * δ)) := by
  have hm : Measurable fun x : EuclideanSpace ℝ ι ↦ ⟪x, Λ⁻¹.toEuclideanLin x⟫ :=
    (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) Λ⁻¹).continuous).measurable
  rw [show entropyTypicalSet (Real.exp 1) (multivariateGaussianPDFReal 0 Λ)
      (multivariateDiffEntropy (multivariateGaussian 0 Λ)).toReal δ =
      (fun x : EuclideanSpace ℝ ι ↦ ⟪x, Λ⁻¹.toEuclideanLin x⟫) ⁻¹'
        Set.Icc ((Fintype.card ι : ℝ) - 2 * δ) ((Fintype.card ι : ℝ) + 2 * δ) from by
    ext x; rw [mem_entropyTypicalSet_multivariateGaussian_iff hΛ, Set.mem_preimage, Set.mem_Icc,
      abs_sub_le_iff]; constructor <;> intro _ <;> exact ⟨by linarith, by linarith⟩,
    ← map_measureReal_apply hm measurableSet_Icc, map_quadForm_multivariateGaussian hΛ]

/-- **Gaussian WLLN goodness (`sec:typicalG`):** `δ n = n * ξ` is `ε₀`-good for `ξ, ε₀ > 0`. -/
theorem isEntropyGood_multivariateGaussian_linear
    (Λ : ∀ n, Matrix (Fin n) (Fin n) ℝ) (hΛ : ∀ n, (Λ n).PosDef)
    {ξ ε₀ : ℝ} (hξ : 0 < ξ) (hε₀ : 0 < ε₀) :
    isEntropyGood (Real.exp 1) (fun n ↦ multivariateGaussian 0 (Λ n))
      (fun n ↦ multivariateGaussianPDFReal 0 (Λ n))
      (fun n ↦ (multivariateDiffEntropy (multivariateGaussian 0 (Λ n))).toReal)
      (fun n ↦ (n : ℝ) * ξ) (fun _ ↦ ε₀) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ) * ξ ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const (sq_pos_of_pos hξ))
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hlim).2 ε₀ hε₀] with n hn _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have := isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  rw [measureReal_entropyTypicalSet_multivariateGaussian (hΛ n), Fintype.card_fin]
  have hc := meas_ge_le_variance_div_sq
    ((memLp_two_iff_integrable_sq (μ := chiSquaredMeasure (n : ℝ)) aestronglyMeasurable_id).mpr
      (by simpa [Real.rpow_two] using
        (integrable_rpow_chiSquaredMeasure_iff hn_pos 2).mpr (by linarith)))
    (c := 2 * (n : ℝ) * ξ) (by positivity)
  simp only [id_eq, integral_id_chiSquaredMeasure hn_pos.le,
    variance_id_chiSquaredMeasure hn_pos.le] at hc
  have hcheb : (chiSquaredMeasure (n : ℝ)).real {x : ℝ | 2 * (n : ℝ) * ξ ≤ |x - (n : ℝ)|} ≤
      1 / (2 * (n : ℝ) * ξ ^ 2) := (ENNReal.toReal_le_of_le_ofReal (by positivity) hc).trans_eq
    (by field_simp [hn_pos.ne', hξ.ne'])
  have hcompl := measureReal_mono (μ := chiSquaredMeasure (n : ℝ))
    (show (Set.Icc ((n : ℝ) - 2 * ((n : ℝ) * ξ)) ((n : ℝ) + 2 * ((n : ℝ) * ξ)))ᶜ ⊆
      {x : ℝ | 2 * (n : ℝ) * ξ ≤ |x - (n : ℝ)|} from fun x hx ↦
        show 2 * (n : ℝ) * ξ ≤ |x - (n : ℝ)| from not_lt.mp fun hlt ↦
          hx ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩)
  rw [measureReal_compl measurableSet_Icc, probReal_univ] at hcompl; linarith

/-- **Dependent Gaussian CLT limit (`sec:typicalG`):**
`p^[n](A^[n](p, c * √(n / 2))) → 1 - 2 * Q(c)` for `c ≥ 0`. -/
theorem tendsto_multivariateGaussian_entropyTypicalSet_clt
    (Λ : ∀ n, Matrix (Fin n) (Fin n) ℝ) (hΛ : ∀ n, (Λ n).PosDef) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Λ n)).real
      (entropyTypicalSet (Real.exp 1) (multivariateGaussianPDFReal 0 (Λ n))
        (multivariateDiffEntropy (multivariateGaussian 0 (Λ n))).toReal
        (c * √((n : ℝ) / 2))))
      atTop (𝓝 (1 - 2 * gaussianQ c)) := by
  have hstd := tendsto_chiSquaredMeasure_standardized (k := fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ))
    (fun _ ↦ by positivity) (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hport := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Icc (-c) c))).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hstd
      (by simpa using null_frontier_Icc (ν := gaussianReal 0 1) (-c) c))
  simp only [Measure.coe_toProbabilityMeasure, ← measureReal_def, NNReal.coe_one, Real.sqrt_one,
    measureReal_gaussianReal_Icc (v := 1) one_ne_zero hc, div_one] at hport
  rw [← tendsto_add_atTop_iff_nat 1]; refine hport.congr fun m ↦ ?_
  let n := m + 1; have h2n : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have h2sq : 2 * √((n : ℝ) / 2) = √(2 * (n : ℝ)) := by
    nth_rw 1 [← Real.sqrt_sq zero_le_two]; rw [← Real.sqrt_mul (sq_nonneg 2)]; congr 1; ring
  have hset : Set.Icc ((n : ℝ) - 2 * (c * √((n : ℝ) / 2))) ((n : ℝ) + 2 * (c * √((n : ℝ) / 2))) =
      (fun x : ℝ ↦ (x - (n : ℝ)) / √(2 * (n : ℝ))) ⁻¹' Set.Icc (-c) c := by
    ext x; simp only [Set.mem_Icc, Set.mem_preimage, le_div_iff₀ h2n, div_le_iff₀ h2n]
    constructor <;> intro _ <;> exact ⟨by nlinarith [h2sq], by nlinarith [h2sq]⟩
  change (Measure.map (fun x ↦ (x - (n : ℝ)) / √(2 * (n : ℝ)))
    (chiSquaredMeasure (n : ℝ))).real (Set.Icc (-c) c) = _
  rw [measureReal_entropyTypicalSet_multivariateGaussian (hΛ n), Fintype.card_fin, hset,
    map_measureReal_apply (by fun_prop) measurableSet_Icc]

/-- Counterexample to the unrestricted `prop:epsdeltaCG` (L405–417) equivalence: `Λ n = 1`,
`δ n = 2 n`, `ε n = 2 Q(√(8 n))` satisfy the finite-`n` criterion yet fail `ε`-goodness. -/
theorem not_prop_epsdeltaCG_unrestricted :
    ∃ (Λ : ∀ n, Matrix (Fin n) (Fin n) ℝ) (δ ε : ℕ → ℝ),
      (∀ n, (Λ n).PosDef) ∧ (∀ᶠ n in atTop, 0 < δ n ∧ 0 < ε n ∧ ε n < 1) ∧
      (∀ᶠ n in atTop, ε n ≥ 2 * gaussianQ (Real.sqrt 2 * δ n / Real.sqrt n)) ∧
      (∀ᶠ n in atTop, δ n ≥ Real.sqrt ((n : ℝ) / 2) * gaussianQInv (ε n / 2)) ∧
      ¬ isEntropyGood (Real.exp 1) (fun n ↦ multivariateGaussian 0 (Λ n))
          (fun n ↦ multivariateGaussianPDFReal 0 (Λ n))
          (fun n ↦ (multivariateDiffEntropy (multivariateGaussian 0 (Λ n))).toReal)
          δ ε := by
  refine ⟨fun _ ↦ 1, fun n ↦ 2 * (n : ℝ), fun n ↦ 2 * gaussianQ (√(8 * (n : ℝ))),
    fun _ ↦ Matrix.PosDef.one, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hq := strictAnti_gaussianQ (by positivity : 0 < √(8 * (n : ℝ)))
    exact ⟨by positivity, mul_pos two_pos (gaussianQ_pos _), by linarith [gaussianQ_zero]⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √2 * (2 * (n : ℝ)) / √(n : ℝ)),
      show (√2 * (2 * (n : ℝ)) / √(n : ℝ)) ^ 2 = 8 * (n : ℝ) by
        rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hp.le]; field_simp; ring]
  · refine Eventually.of_forall fun n ↦ ?_
    rw [show 2 * gaussianQ (√(8 * (n : ℝ))) / 2 = gaussianQ (√(8 * (n : ℝ))) by ring,
      gaussianQInv_gaussianQ, ← Real.sqrt_mul (by positivity),
      show (n : ℝ) / 2 * (8 * (n : ℝ)) = (2 * (n : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  · intro hgood
    refine not_eventually_gaussianQ_eight_mul_le_chiSquared (hgood.mono fun n hn ↦ ?_)
    rwa [measureReal_entropyTypicalSet_multivariateGaussian Matrix.PosDef.one,
      Fintype.card_fin] at hn

/-- **Repaired `prop:epsdeltaCG`, goodness half:** `2 * gaussianQ c < ε₀ → isEntropyGood`. -/
theorem isEntropyGood_gaussian_of_gt_two_mul_gaussianQ (Λ : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (hΛ : ∀ n, (Λ n).PosDef) {c ε₀ : ℝ} (hc : 0 ≤ c) (hstrict : 2 * gaussianQ c < ε₀) :
    isEntropyGood (Real.exp 1) (fun n ↦ multivariateGaussian 0 (Λ n))
      (fun n ↦ multivariateGaussianPDFReal 0 (Λ n))
      (fun n ↦ (multivariateDiffEntropy (multivariateGaussian 0 (Λ n))).toReal)
      (fun n ↦ c * √((n : ℝ) / 2)) (fun _ ↦ ε₀) :=
  ((tendsto_order.mp (tendsto_multivariateGaussian_entropyTypicalSet_clt Λ hΛ hc)).1
    (1 - ε₀) (by linarith)).mono fun _ hn ↦ hn.le

/-- **Repaired `prop:epsdeltaCG`, non-goodness half:** `ε₀ < 2 * Q c → ¬ isEntropyGood`. -/
theorem not_isEntropyGood_gaussian_of_lt_two_mul_gaussianQ (Λ : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (hΛ : ∀ n, (Λ n).PosDef) {c ε₀ : ℝ} (hε₀ : ε₀ < 1) (hstrict : ε₀ < 2 * gaussianQ c) :
    ¬ isEntropyGood (Real.exp 1) (fun n ↦ multivariateGaussian 0 (Λ n))
      (fun n ↦ multivariateGaussianPDFReal 0 (Λ n))
      (fun n ↦ (multivariateDiffEntropy (multivariateGaussian 0 (Λ n))).toReal)
      (fun n ↦ c * √((n : ℝ) / 2)) (fun _ ↦ ε₀) := by
  intro hg; rcases lt_or_ge c 0 with hc | hc
  · obtain ⟨n, _, hle⟩ := ((eventually_ge_atTop 1).and hg).exists
    rw [entropyTypicalSet_eq_empty_of_neg _ _ (mul_neg_of_neg_of_pos hc
      (Real.sqrt_pos.mpr (by positivity))), measureReal_empty] at hle; linarith
  · obtain ⟨_, _, _⟩ := (((tendsto_order.mp (tendsto_multivariateGaussian_entropyTypicalSet_clt Λ
      hΛ hc)).2 (1 - ε₀) (by linarith)).and hg).exists; linarith

/-- **Repaired `prop:epsdeltaCG` (`Q⁻¹` form):** `gaussianQInv (ε₀ / 2) < c → isEntropyGood`. -/
theorem isEntropyGood_gaussian_of_gaussianQInv_lt
    (Λ : ∀ n, Matrix (Fin n) (Fin n) ℝ) (hΛ : ∀ n, (Λ n).PosDef)
    {c ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) (hstrict : gaussianQInv (ε₀ / 2) < c) :
    isEntropyGood (Real.exp 1) (fun n ↦ multivariateGaussian 0 (Λ n))
      (fun n ↦ multivariateGaussianPDFReal 0 (Λ n))
      (fun n ↦ (multivariateDiffEntropy (multivariateGaussian 0 (Λ n))).toReal)
      (fun n ↦ c * √((n : ℝ) / 2)) (fun _ ↦ ε₀) :=
  isEntropyGood_gaussian_of_gt_two_mul_gaussianQ Λ hΛ
    ((gaussianQInv_half_pos hε₀).le.trans hstrict.le)
    (by linarith [(gaussianQInv_lt_iff ⟨half_pos hε₀.1, by linarith [hε₀.2]⟩).mp hstrict])

/-- **Universal goodness equivalence (`sec:typicalG`, L420–429):** `δ` is `(fun _ ↦ ε₀)`-good
for all `ε₀ > 0` if and only if `δ n / √n → ∞`. -/
theorem forall_const_isEntropyGood_gaussian_iff_tendsto_div_sqrt
    (Λ : ∀ n, Matrix (Fin n) (Fin n) ℝ) (hΛ : ∀ n, (Λ n).PosDef) (δ : ℕ → ℝ) :
    (∀ ε₀ : ℝ, 0 < ε₀ → isEntropyGood (Real.exp 1) (fun n ↦ multivariateGaussian 0 (Λ n))
      (fun n ↦ multivariateGaussianPDFReal 0 (Λ n))
      (fun n ↦ (multivariateDiffEntropy (multivariateGaussian 0 (Λ n))).toReal)
      δ (fun _ ↦ ε₀)) ↔ Tendsto (fun n : ℕ ↦ δ n / Real.sqrt n) atTop atTop := by
  constructor
  · intro hg; rw [Filter.tendsto_atTop]; intro M; let M' : ℝ := max M 1; let c : ℝ := M' * √2
    have hcp : 0 < c := mul_pos (by positivity) (Real.sqrt_pos.mpr two_pos)
    have hlt_ev := (tendsto_order.mp (tendsto_multivariateGaussian_entropyTypicalSet_clt Λ hΛ
      hcp.le)).2 (1 - gaussianQ c) (by linarith [gaussianQ_pos c])
    filter_upwards [eventually_ge_atTop 1, hg _ (gaussianQ_pos c), hlt_ev] with n hn hge hlt
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hδ : c * √((n : ℝ) / 2) < δ n := not_le.mp fun hle ↦ by
      linarith [measureReal_mono (μ := multivariateGaussian 0 (Λ n)) (entropyTypicalSet_mono
        (Real.exp 1) (multivariateGaussianPDFReal 0 (Λ n))
        (multivariateDiffEntropy (multivariateGaussian 0 (Λ n))).toReal hle)]
    have hc_eq : c * √((n : ℝ) / 2) = M' * √n := by
      rw [Real.sqrt_div hnp.le]; simp only [c]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    rw [hc_eq, ← lt_div_iff₀ (Real.sqrt_pos.mpr hnp)] at hδ; exact (le_max_left M 1).trans hδ.le
  · intro htop ε₀ hε₀; obtain ⟨c, _, hc_nn⟩ := ((tendsto_order.mp tendsto_gaussianQ_atTop).2
      (ε₀ / 2) (half_pos hε₀)).and (eventually_ge_atTop (0 : ℝ)) |>.exists
    refine isEntropyGood_mono_delta ?_
      (isEntropyGood_gaussian_of_gt_two_mul_gaussianQ Λ hΛ hc_nn (by linarith))
    filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.mp htop) (c / √2)] with n hn hle
    rwa [Real.sqrt_div (Nat.cast_nonneg n), show c * (√n / √2) = (c / √2) * √n by ring,
      ← le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))]
end DependentGaussian
end
end Papers.arxiv_2501_12066
end
