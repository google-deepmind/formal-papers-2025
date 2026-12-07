module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Matteo Zecchin,
   Osvaldo Simeone, "Synthetic Counterfactual Labels for Efficient Conformal Counterfactual
   Inference", arXiv:2509.04112 (v3), https://arxiv.org/abs/2509.04112. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04112.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Causal Witnesses, Benchmark Models, and Threshold Counterexamples

This module provides:
1. A non-degenerate causal probability space jointly satisfying all structural unconfoundedness,
   propensity-overlap, synthetic conditional-independence, and calibration-grouping hypotheses
   of SP-CCI (`exists_spcci_intended_domain_witness`).
2. Benchmark and application results corresponding to the synthetic-data propensity model and
   nonlinear response (Appendix K), GESPI interval aggregation (Appendix M), and counterfactual
   policy regret (Appendix N, Eq. (34)).
3. Explicit counterexamples demonstrating the role of the Hoeffding range scale $C$ and
   upward-closed monotonicity in the calibrated widening thresholds:
   - `erratum_approxSpcciWideningRaw_counterexample`: omitting the Hoeffding range factor $C$
     in Proposition 4.2, Eq. (22) causes empirical coverage to fall strictly below $1 - \alpha$
     with outer probability strictly exceeding $\delta$, even when the estimated importance
     weights are exact ($\epsilon = \tilde{\epsilon} = 0$).
   - `erratum_debiasedLossUCB_not_antitone`: the debiased upper confidence bound
     $\eta \mapsto \hat{L}^+_\eta$ in Section 4.2, Eq. (19) is not antitone in $\eta$,
     separating `spcciWideningRaw` from the upward-closed threshold `spcciWidening`.

## Main declarations

- `Papers.arxiv_2509_04112.exists_spcci_intended_domain_witness`
- `Papers.arxiv_2509_04112.eSynth`, `Papers.arxiv_2509_04112.synthetic_propensity_overlap`,
  `Papers.arxiv_2509_04112.syntheticResponse`,
  `Papers.arxiv_2509_04112.syntheticResponse_mem_Ioo`
- `Papers.arxiv_2509_04112.gespi_coverage_of_component`,
  `Papers.arxiv_2509_04112.expectedMiscoverageLoss_gespiWidening_le`
- `Papers.arxiv_2509_04112.counterfactualRegret_antisymm`,
  `Papers.arxiv_2509_04112.counterfactualRegret_eq_realizedOutcome_sub`
- `Papers.arxiv_2509_04112.erratum_approxSpcciWideningRaw_counterexample`,
  `Papers.arxiv_2509_04112.erratum_debiasedLossUCB_not_antitone`

## Source correspondence

Compiled source `neurips_2026.tex` (`arXiv:2509.04112v3`) under
standard Lean axioms:
- Section 2 and Section 4 (lines 137–318): `exists_spcci_intended_domain_witness`.
- Appendix K (lines 942–955): `eSynth`, `synthetic_propensity_overlap`, `syntheticResponse`,
  `syntheticResponse_mem_Ioo`.
- Appendix M (lines 971–995): `gespi_coverage_of_component`,
  `expectedMiscoverageLoss_gespiWidening_le`.
- Appendix N, Eq. (34) (lines 998–1012): `counterfactualRegret_antisymm`,
  `counterfactualRegret_eq_realizedOutcome_sub`.
- Section 4.2, Eq. (19) (line 316) and Proposition 4.2, Eq. (22) (lines 345–358):
  `erratum_approxSpcciWideningRaw_counterexample`, `erratum_debiasedLossUCB_not_antitone`.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_04112

public section

/-! ### Internal finite weighted measure helpers -/

private noncomputable def weightedFiniteMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (w : Ω → ℝ≥0) : Measure Ω :=
  ∑ ω : Ω, (w ω : ℝ≥0∞) • Measure.dirac ω

private lemma weightedFiniteMeasure_apply {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (w : Ω → ℝ≥0) {s : Set Ω} (hs : MeasurableSet s) :
    weightedFiniteMeasure w s = ↑(∑ ω : Ω, s.indicator w ω) := by
  classical
  rw [weightedFiniteMeasure]
  change (∑ ω ∈ (Finset.univ : Finset Ω), (w ω : ℝ≥0∞) • Measure.dirac ω) s =
    ↑(∑ ω ∈ (Finset.univ : Finset Ω), s.indicator w ω)
  refine Finset.induction_on Finset.univ (by simp) fun a t hat ih ↦ ?_
  rw [Finset.sum_insert hat, Finset.sum_insert hat, ENNReal.coe_add]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, Measure.dirac_apply' a hs, smul_eq_mul, ih]
  by_cases ha : a ∈ s <;> simp [ha]

private lemma weightedFiniteMeasure_singleton {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (w : Ω → ℝ≥0) (ω₀ : Ω) :
    weightedFiniteMeasure w {ω₀} = (w ω₀ : ℝ≥0∞) := by
  classical
  rw [weightedFiniteMeasure_apply w (measurableSet_singleton ω₀)]
  congr 1
  simp [Set.indicator_apply]

private instance instIsFiniteMeasureWeightedFiniteMeasure {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] (w : Ω → ℝ≥0) : IsFiniteMeasure (weightedFiniteMeasure w) := by
  constructor
  rw [weightedFiniteMeasure_apply w MeasurableSet.univ]
  exact ENNReal.coe_lt_top

private lemma isProbabilityMeasure_weightedFiniteMeasure {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] {w : Ω → ℝ≥0} (hw : ∑ ω : Ω, w ω = 1) :
    IsProbabilityMeasure (weightedFiniteMeasure w) := by
  constructor
  rw [weightedFiniteMeasure_apply w MeasurableSet.univ]
  simp [hw]

private lemma integral_weightedFiniteMeasure {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (w : Ω → ℝ≥0) (f : Ω → ℝ) :
    ∫ ω, f ω ∂weightedFiniteMeasure w = ∑ ω : Ω, (w ω : ℝ) * f ω := by
  rw [integral_fintype (f := f) Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [measureReal_def, weightedFiniteMeasure_singleton, ENNReal.coe_toReal, smul_eq_mul]

private lemma measurableSet_comap_bool_cases {Ω : Type*} (A : Ω → Bool) {s : Set Ω}
    (hs : MeasurableSet[MeasurableSpace.comap A inferInstance] s) :
    s = ∅ ∨ s = Set.univ ∨ s = {ω | A ω = true} ∨ s = {ω | A ω = false} := by
  rcases hs with ⟨t, _, rfl⟩
  by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
  · right; left; ext ω; cases h : A ω <;> simp [h, ht, hf]
  · right; right; left; ext ω; cases h : A ω <;> simp [h, ht, hf]
  · right; right; right; ext ω; cases h : A ω <;> simp [h, ht, hf]
  · left; ext ω; cases h : A ω <;> simp [h, ht, hf]

private lemma condIndep_comap_bool_of_condExp_eq {Ω : Type*} {mC mM mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Bool}
    (hA : Measurable A) (hmC : mC ≤ mΩ) (hmM : mM ≤ mΩ)
    (hEq : μ[{ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) | mM ⊔ mC] =ᵐ[μ]
      μ[{ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) | mC]) :
    CondIndep mC (MeasurableSpace.comap A inferInstance) mM hmC μ := by
  refine CondIndep.symm (TauCeti.Probability.condIndep_of_indicator_condExp_eq
    hmM hmC hA.comap_le fun s hs ↦ ?_)
  rcases measurableSet_comap_bool_cases A hs with rfl | rfl | rfl | rfl
  · simp
  · have hu₁ : μ[Set.univ.indicator (fun _ ↦ (1 : ℝ)) | mM ⊔ mC] = fun _ ↦ (1 : ℝ) := by
      simpa using condExp_const (sup_le hmM hmC) (1 : ℝ)
    have hu₂ : μ[Set.univ.indicator (fun _ ↦ (1 : ℝ)) | mC] = fun _ ↦ (1 : ℝ) := by
      simpa using condExp_const hmC (1 : ℝ)
    rw [hu₁, hu₂]
  · exact hEq
  · refine (condExp_indicator_false_ae_eq_one_sub_propensityScore (sup_le hmM hmC) hA).trans ?_
    refine EventuallyEq.trans ?_
      (condExp_indicator_false_ae_eq_one_sub_propensityScore hmC hA).symm
    rw [propensityScore_def, propensityScore_def]
    exact EventuallyEq.sub EventuallyEq.rfl hEq

/-! ### 1. Intended-domain joint non-vacuity witness -/

private abbrev WitnessSpace : Type := Bool × Bool × Bool

private noncomputable def witnessWeight (ω : WitnessSpace) : ℝ≥0 :=
  if ω.1 == ω.2.1 then 3 / 16 else 1 / 16

private noncomputable def witnessMeasure : Measure WitnessSpace :=
  weightedFiniteMeasure witnessWeight

private lemma sum_witnessWeight : (∑ ω : WitnessSpace, witnessWeight ω) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, witnessWeight]
  norm_num

private instance instIsProbabilityMeasureWitness : IsProbabilityMeasure witnessMeasure :=
  isProbabilityMeasure_weightedFiniteMeasure sum_witnessWeight

private lemma integral_witnessMeasure (f : WitnessSpace → ℝ) :
    ∫ ω, f ω ∂witnessMeasure =
      ((3 / 16 : ℝ) * f (false, false, false) + (3 / 16 : ℝ) * f (false, false, true) +
        (1 / 16 : ℝ) * f (false, true, false) + (1 / 16 : ℝ) * f (false, true, true) +
        (1 / 16 : ℝ) * f (true, false, false) + (1 / 16 : ℝ) * f (true, false, true) +
        (3 / 16 : ℝ) * f (true, true, false) + (3 / 16 : ℝ) * f (true, true, true)) := by
  rw [witnessMeasure, integral_weightedFiniteMeasure, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, witnessWeight]
  norm_num
  ring

/-- Non-degenerate causal probability space jointly satisfying all unconfoundedness,
propensity-overlap, synthetic conditional-independence, and calibration-grouping hypotheses
of SP-CCI: non-constant covariate `X` taking values with equal probability `1 / 2`,
heterogeneous propensity score `e false = 1 / 4` and `e true = 3 / 4`, strong ignorability
`IsUnconfounded`, conditional independence of synthetic outcome `Yhat₁` from treatment `A`
given `X`, nonzero average treatment effect, and valid calibration sizes `n₀ = 2, n₁ = 1,
r = 2`. -/
theorem exists_spcci_intended_domain_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → Bool) (A : Ω → Bool) (Y₀ Y₁ Yhat₁ : Ω → ℝ) (e : Bool → ℝ)
      (n₀ n₁ r : ℕ),
      ∃ (hX : Measurable X),
        Measurable A ∧ Measurable Y₀ ∧ Measurable Y₁ ∧ Measurable Yhat₁ ∧
        μ.real {ω | X ω = false} = 1 / 2 ∧ μ.real {ω | X ω = true} = 1 / 2 ∧
        μ.real {ω | A ω = true} = 1 / 2 ∧ μ.real {ω | A ω = false} = 1 / 2 ∧
        e false = 1 / 4 ∧ e true = 3 / 4 ∧
        (∀ x, 1 / 4 ≤ e x ∧ e x ≤ 3 / 4) ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ =ᵐ[μ] e ∘ X ∧
        IsUnconfounded A Y₀ Y₁ (MeasurableSpace.comap X inferInstance) hX.comap_le μ ∧
        CondIndep (MeasurableSpace.comap X inferInstance)
          (MeasurableSpace.comap A inferInstance)
          (MeasurableSpace.comap Yhat₁ inferInstance) hX.comap_le μ ∧
        Y₁ ≠ Yhat₁ ∧
        avgTreatmentEffect (fun b ↦ if b then Y₁ else Y₀) μ = 3 / 2 ∧
        n₀ = 2 ∧ n₁ = 1 ∧ r = 2 ∧ 0 < n₁ ∧ n₁ ≤ n₀ ∧ r = groupSize n₀ n₁ ∧ 0 < r := by
  let X : WitnessSpace → Bool := fun ω ↦ ω.1
  let A : WitnessSpace → Bool := fun ω ↦ ω.2.1
  let XZ : WitnessSpace → Bool × Bool := fun ω ↦ (ω.1, ω.2.2)
  let Y₀ : WitnessSpace → ℝ := fun ω ↦ if ω.1 then 1 else 0
  let Y₁ : WitnessSpace → ℝ := fun ω ↦ (if ω.1 then 2 else 1) + (if ω.2.2 then 1 else 0)
  let Yhat₁ : WitnessSpace → ℝ :=
    fun ω ↦ (if ω.1 then 2 else 1) + (if ω.2.2 then (1 / 2 : ℝ) else 0)
  let e : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
  have hX : Measurable X := Measurable.of_discrete
  have hA : Measurable A := Measurable.of_discrete
  have hXZ : Measurable XZ := Measurable.of_discrete
  have he_meas : Measurable e := Measurable.of_discrete
  have hpropX :
      propensityScore A (MeasurableSpace.comap X inferInstance) witnessMeasure =ᵐ[witnessMeasure]
        e ∘ X := by
    rw [propensityScore_def]
    refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hX
      Integrable.of_finite Integrable.of_finite
      (he_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable
      fun b ↦ ?_).symm
    have hmb : MeasurableSet (X ⁻¹' {b}) := MeasurableSet.of_discrete
    rw [← integral_indicator hmb, ← integral_indicator hmb, integral_witnessMeasure,
      integral_witnessMeasure]
    cases b <;> simp [X, A, e] <;> norm_num
  have hpropXZ :
      witnessMeasure[{ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap XZ inferInstance] =ᵐ[witnessMeasure] e ∘ X := by
    have heXZ : e ∘ X = (fun p : Bool × Bool ↦ e p.1) ∘ XZ := rfl
    have he_pair : Measurable (fun p : Bool × Bool ↦ e p.1) := Measurable.of_discrete
    refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hXZ
      Integrable.of_finite Integrable.of_finite
      (by
        rw [heXZ]
        exact (he_pair.comp
          (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable)
      fun p ↦ ?_).symm
    have hmp : MeasurableSet (XZ ⁻¹' {p}) := MeasurableSet.of_discrete
    rw [← integral_indicator hmp, ← integral_indicator hmp, integral_witnessMeasure,
      integral_witnessMeasure]
    rcases p with ⟨b₁, b₃⟩
    cases b₁ <;> cases b₃ <;> simp [XZ, X, A, e] <;> norm_num
  have hmX_le_mXZ :
      MeasurableSpace.comap X inferInstance ≤ MeasurableSpace.comap XZ inferInstance := by
    have hcomp : X = Prod.fst ∘ XZ := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hCI_XZ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap XZ inferInstance) hX.comap_le witnessMeasure := by
    refine condIndep_comap_bool_of_condExp_eq hA hX.comap_le hXZ.comap_le ?_
    rw [sup_eq_left.mpr hmX_le_mXZ]
    exact hpropXZ.trans (by rw [← propensityScore_def]; exact hpropX.symm)
  refine ⟨WitnessSpace, inferInstance, inferInstance, inferInstance, witnessMeasure, inferInstance,
    X, A, Y₀, Y₁, Yhat₁, e, 2, 1, 2, hX, hA, Measurable.of_discrete, Measurable.of_discrete,
    Measurable.of_discrete, ?_, ?_, ?_, ?_, rfl, rfl, ?_, hpropX, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, by omega, by omega, rfl, by omega⟩
  · rw [← integral_indicator_one MeasurableSet.of_discrete, integral_witnessMeasure]
    simp [X]; norm_num
  · rw [← integral_indicator_one MeasurableSet.of_discrete, integral_witnessMeasure]
    simp [X]; norm_num
  · rw [← integral_indicator_one MeasurableSet.of_discrete, integral_witnessMeasure]
    simp [A]; norm_num
  · rw [← integral_indicator_one MeasurableSet.of_discrete, integral_witnessMeasure]
    simp [A]; norm_num
  · intro b; cases b <;> simp [e] <;> norm_num
  · have hpair_le : MeasurableSpace.comap (fun ω ↦ (Y₀ ω, Y₁ ω)) inferInstance ≤
        MeasurableSpace.comap XZ inferInstance := by
      let g : Bool × Bool → ℝ × ℝ := fun p ↦
        (if p.1 then 1 else 0, (if p.1 then 2 else 1) + (if p.2 then 1 else 0))
      have hfac : (fun ω ↦ (Y₀ ω, Y₁ ω)) = g ∘ XZ := rfl
      rw [hfac, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
    exact isUnconfounded_iff.mpr (condIndep_of_condIndep_of_le_right hCI_XZ hpair_le)
  · have hyhat_le : MeasurableSpace.comap Yhat₁ inferInstance ≤
        MeasurableSpace.comap XZ inferInstance := by
      let g : Bool × Bool → ℝ :=
        fun p ↦ (if p.1 then 2 else 1) + (if p.2 then (1 / 2 : ℝ) else 0)
      have hfac : Yhat₁ = g ∘ XZ := rfl
      rw [hfac, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
    exact condIndep_of_condIndep_of_le_right hCI_XZ hyhat_le
  · intro hEq
    have hval := congrFun hEq (false, false, true)
    simp [Y₁, Yhat₁] at hval
  · rw [avgTreatmentEffect_def, integral_witnessMeasure]
    simp [Y₀, Y₁]; norm_num

/-! ### 2. Benchmark and application instantiations -/

/-- Synthetic-benchmark propensity function $e_{\mathrm{synth}}(b) = \frac{2}{5} b$ scaling a
Beta cumulative distribution value $b \in (0, 1]$. -/
noncomputable def eSynth (b : ℝ) : ℝ :=
  (2 / 5 : ℝ) * b

/-- Unapplied definitional expansion of `eSynth`. -/
theorem eSynth_def : eSynth = fun b : ℝ ↦ (2 / 5 : ℝ) * b := by rfl

/-- Pointwise evaluation of `eSynth`. -/
@[simp] theorem eSynth_apply (b : ℝ) : eSynth b = (2 / 5 : ℝ) * b := by rfl

/-- When $0 < b \le 1$, the synthetic propensity $e_{\mathrm{synth}}(b) = \frac{2}{5} b$ satisfies
strict overlap $0 < e_{\mathrm{synth}}(b) \le \frac{2}{5} < 1$. -/
theorem synthetic_propensity_overlap {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    0 < eSynth b ∧ eSynth b ≤ 2 / 5 ∧ eSynth b < 1 := by
  rw [eSynth_apply]
  exact ⟨by positivity, by linarith, by linarith⟩

/-- Nonlinear response curve $f(x) = 2 / (1 + \exp(-12(x - 1/2)))$ used in the synthetic
counterfactual data-generating process. -/
noncomputable def syntheticResponse (x : ℝ) : ℝ :=
  2 / (1 + Real.exp (-12 * (x - 1 / 2)))

/-- Unapplied definitional expansion of `syntheticResponse`. -/
theorem syntheticResponse_def :
    syntheticResponse = fun x : ℝ ↦ 2 / (1 + Real.exp (-12 * (x - 1 / 2))) := by rfl

/-- Pointwise evaluation of `syntheticResponse`. -/
@[simp] theorem syntheticResponse_apply (x : ℝ) :
    syntheticResponse x = 2 / (1 + Real.exp (-12 * (x - 1 / 2))) := by rfl

/-- For every real input $x$, `syntheticResponse x` lies strictly in $(0, 2)$. -/
theorem syntheticResponse_mem_Ioo (x : ℝ) :
    syntheticResponse x ∈ Set.Ioo (0 : ℝ) 2 := by
  rw [syntheticResponse_apply, Set.mem_Ioo]
  have hexp : 0 < Real.exp (-12 * (x - 1 / 2)) := Real.exp_pos _
  have hden : 1 < 1 + Real.exp (-12 * (x - 1 / 2)) := by linarith
  refine ⟨div_pos zero_lt_two (by linarith), ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Pointwise GESPI coverage domination: if `y` belongs to at least one of the three component
intervals $\Gamma_{\eta_1}(x)$, $\Gamma_{\eta_2}(x)$, or $\Gamma_{\eta_3}(x)$, then `y` belongs to
the GESPI aggregated interval $\Gamma_{\max(\eta_1, \eta_2, \eta_3)}(x)$. -/
theorem gespi_coverage_of_component {α : Type*} (qLo qHi : α → ℝ) (η₁ η₂ η₃ : ℝ) (x : α) {y : ℝ}
    (hy : y ∈ spcciInterval qLo qHi η₁ x ∨ y ∈ spcciInterval qLo qHi η₂ x ∨
      y ∈ spcciInterval qLo qHi η₃ x) :
    y ∈ spcciInterval qLo qHi (gespiWidening η₁ η₂ η₃) x :=
  spcciInterval_subset_gespiWidening qLo qHi η₁ η₂ η₃ x hy

/-- Expected miscoverage under `gespiWidening η₁ η₂ η₃` is bounded above by the minimum of the
three component expected miscoverage probabilities, guaranteeing worst-case guardrail control
regardless of synthetic-component quality. -/
theorem expectedMiscoverageLoss_gespiWidening_le {α Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → α} {Y₁ : Ω → ℝ} {qLo qHi : α → ℝ}
    (hint : ∀ η, Integrable (fun ω ↦ miscoverageLoss qLo qHi η (X ω) (Y₁ ω)) μ)
    (η₁ η₂ η₃ : ℝ) :
    expectedMiscoverageLoss μ X Y₁ qLo qHi (gespiWidening η₁ η₂ η₃) ≤
      min (expectedMiscoverageLoss μ X Y₁ qLo qHi η₁)
        (min (expectedMiscoverageLoss μ X Y₁ qLo qHi η₂)
          (expectedMiscoverageLoss μ X Y₁ qLo qHi η₃)) := by
  have hanti := expectedMiscoverageLoss_antitone hint
  refine le_min (hanti (le_max_left _ _)) (le_min ?_ ?_)
  · exact hanti ((le_max_left _ _).trans (le_max_right _ _))
  · exact hanti ((le_max_right _ _).trans (le_max_right _ _))

/-- Antisymmetry of counterfactual policy regret under policy negation: flipping the binary
decision $\pi(x) \mapsto \neg \pi(x)$ negates the regret. -/
theorem counterfactualRegret_antisymm {α : Type*} (π : α → Bool) (y₀ y₁ : ℝ) (x : α) :
    counterfactualRegret (fun x ↦ !π x) y₀ y₁ x = -counterfactualRegret π y₀ y₁ x := by
  cases h : π x <;> simp [counterfactualRegret_def, h]

/-- Representation of `counterfactualRegret` as the contrast between the realized outcome under
the complementary policy $\neg \pi \circ X$ and the realized outcome under $\pi \circ X$. -/
theorem counterfactualRegret_eq_realizedOutcome_sub {α Ω : Type*} (X : Ω → α) (π : α → Bool)
    (Y : Bool → Ω → ℝ) (ω : Ω) :
    counterfactualRegret π (Y false ω) (Y true ω) (X ω) =
      realizedOutcome (fun ω' ↦ !π (X ω')) Y ω - realizedOutcome (fun ω' ↦ π (X ω')) Y ω := by
  cases h : π (X ω) <;> simp [counterfactualRegret_def, realizedOutcome_apply, h]

/-! ### 3. Counterexamples for unguarded widening thresholds -/

private abbrev ErratumSpace : Type := Bool × Bool

private noncomputable def erratumWeight (ω : ErratumSpace) : ℝ≥0 :=
  match ω with
  | (false, false) => 94 / 100
  | (false, true) => 1 / 100
  | (true, false) => 1 / 100
  | (true, true) => 4 / 100

private noncomputable def erratumMeasure : Measure ErratumSpace :=
  weightedFiniteMeasure erratumWeight

private lemma sum_erratumWeight : (∑ ω : ErratumSpace, erratumWeight ω) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, erratumWeight]
  norm_num

private instance instIsProbabilityMeasureErratum : IsProbabilityMeasure erratumMeasure :=
  isProbabilityMeasure_weightedFiniteMeasure sum_erratumWeight

private lemma integral_erratumMeasure (f : ErratumSpace → ℝ) :
    ∫ ω, f ω ∂erratumMeasure =
      (94 / 100 : ℝ) * f (false, false) + (1 / 100 : ℝ) * f (false, true) +
        (1 / 100 : ℝ) * f (true, false) + (4 / 100 : ℝ) * f (true, true) := by
  rw [erratumMeasure, integral_weightedFiniteMeasure, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, erratumWeight]
  norm_num
  ring

private lemma hoeffdingRadius_one_one_quarter_le :
    hoeffdingRadius 1 1 (1 / 4) ≤ 9 / 10 := by
  rw [hoeffdingRadius_def, Nat.cast_one, one_mul]
  have hlog : (1 / (2 * (1 : ℝ))) * Real.log (1 / (1 / 4 : ℝ)) = Real.log 2 := by
    have h4 : (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    ring
  rw [hlog]
  have hlt : Real.log 2 ≤ (9 / 10 : ℝ) ^ 2 := by
    linarith [Real.log_two_lt_d9]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hlt⟩

/-- Counterexample showing that omitting the Hoeffding range constant $C$ from the approximate
widening threshold (`approxSpcciWideningRaw`) invalidates the high-probability coverage bound
even under exact importance weights ($\epsilon = \tilde{\epsilon} = 0$): there exists a
non-degenerate causal probability space $(Ω, \mu)$ satisfying strong ignorability, synthetic
conditional independence, strict propensity overlap $0 < e_{\min} \le e(x) \le e_{\max} < 1$,
and quantile ordering $q_{\mathrm{lo}} \le q_{\mathrm{hi}}$, such that under the product law
$P_{\mathrm{cal}} = \mu_1 \otimes \mu_0$ of $n_1 = 1$ treated calibration draw and $n_0 = 1$
control draw, both marginal coverage and control-arm conditional coverage reach $1 - \alpha$ with
outer probability strictly below $1 - \delta$. -/
theorem erratum_approxSpcciWideningRaw_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → Bool) (A : Ω → Bool) (Y₀ Y₁ Yhat₁ : Ω → ℝ) (qLo qHi e : Bool → ℝ)
      (eMin eMax αLevel δ : ℝ),
      ∃ (hX : Measurable X),
        let p₁ := μ.real {ω | A ω = true}
        let p₀ := μ.real {ω | A ω = false}
        let μ₁ : Measure Ω := (μ {ω | A ω = true})⁻¹ • μ.restrict {ω | A ω = true}
        let μ₀ : Measure Ω := (μ {ω | A ω = false})⁻¹ • μ.restrict {ω | A ω = false}
        let Pcal : Measure (Ω × Ω) := μ₁.prod μ₀
        let hr : 1 = groupSize 1 1 := rfl
        let ηRaw : Ω × Ω → ℝ := fun cal ↦
          approxSpcciWideningRaw hr (fun _ ↦ X cal.1) (fun _ ↦ Y₁ cal.1) (fun _ ↦ Yhat₁ cal.1)
            (fun _ ↦ X cal.2) (fun _ ↦ Yhat₁ cal.2) qLo qHi
            (fun _ ↦ treatedWeight p₁ e (X cal.1)) (fun _ ↦ controlWeight p₀ e (X cal.2))
            0 0 δ αLevel
        Measurable A ∧ Measurable Y₀ ∧ Measurable Y₁ ∧ Measurable Yhat₁ ∧
        IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure Pcal ∧
        0 < p₁ ∧ 0 < p₀ ∧
        0 < eMin ∧ eMax < 1 ∧ (∀ x, eMin ≤ e x ∧ e x ≤ eMax) ∧
        (∀ x, qLo x ≤ qHi x) ∧
        0 < αLevel ∧ αLevel < 1 ∧ 0 < δ ∧ δ < 1 ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ =ᵐ[μ] e ∘ X ∧
        IsUnconfounded A Y₀ Y₁ (MeasurableSpace.comap X inferInstance) hX.comap_le μ ∧
        CondIndep (MeasurableSpace.comap X inferInstance)
          (MeasurableSpace.comap A inferInstance)
          (MeasurableSpace.comap Yhat₁ inferInstance) hX.comap_le μ ∧
        Pcal.real {cal | 1 - αLevel ≤
          μ.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηRaw cal) (X ω)}} < 1 - δ ∧
        Pcal.real {cal | 1 - αLevel ≤
          μ₀.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηRaw cal) (X ω)}} < 1 - δ := by
  let X : ErratumSpace → Bool := Prod.fst
  let A : ErratumSpace → Bool := Prod.snd
  let Y₀ : ErratumSpace → ℝ := fun _ ↦ 0
  let Y₁ : ErratumSpace → ℝ := fun ω ↦ if ω.1 then 0 else 2
  let Yhat₁ : ErratumSpace → ℝ := fun _ ↦ 0
  let qLo : Bool → ℝ := fun _ ↦ 0
  let qHi : Bool → ℝ := fun _ ↦ 0
  let e : Bool → ℝ := fun b ↦ if b then 4 / 5 else 1 / 95
  have hX : Measurable X := measurable_fst
  have hA : Measurable A := measurable_snd
  have hμA1 : erratumMeasure {ω | A ω = true} = ((1 / 20 : ℝ≥0) : ℝ≥0∞) := by
    rw [erratumMeasure, weightedFiniteMeasure_apply erratumWeight MeasurableSet.of_discrete]
    congr 1
    rw [Fintype.sum_prod_type]
    simp [A, erratumWeight]
    norm_num
  have hμA0 : erratumMeasure {ω | A ω = false} = ((19 / 20 : ℝ≥0) : ℝ≥0∞) := by
    rw [erratumMeasure, weightedFiniteMeasure_apply erratumWeight MeasurableSet.of_discrete]
    congr 1
    rw [Fintype.sum_prod_type]
    simp [A, erratumWeight]
    norm_num
  let μ₁ : Measure ErratumSpace :=
    (erratumMeasure {ω | A ω = true})⁻¹ • erratumMeasure.restrict {ω | A ω = true}
  let μ₀ : Measure ErratumSpace :=
    (erratumMeasure {ω | A ω = false})⁻¹ • erratumMeasure.restrict {ω | A ω = false}
  have hprob₁ : IsProbabilityMeasure μ₁ := by
    constructor
    rw [smul_apply, Measure.restrict_apply_univ, hμA1, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.coe_ne_top)
  have hprob₀ : IsProbabilityMeasure μ₀ := by
    constructor
    rw [smul_apply, Measure.restrict_apply_univ, hμA0, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.coe_ne_top)
  let Pcal : Measure (ErratumSpace × ErratumSpace) := μ₁.prod μ₀
  have hprobP : IsProbabilityMeasure Pcal := inferInstance
  have he_meas : Measurable e := Measurable.of_discrete
  have hprop :
      propensityScore A (MeasurableSpace.comap X inferInstance) erratumMeasure =ᵐ[erratumMeasure]
        e ∘ X := by
    rw [propensityScore_def]
    refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hX
      Integrable.of_finite Integrable.of_finite
      (he_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable
      fun b ↦ ?_).symm
    have hmb : MeasurableSet (X ⁻¹' {b}) := MeasurableSet.of_discrete
    rw [← integral_indicator hmb, ← integral_indicator hmb, integral_erratumMeasure,
      integral_erratumMeasure]
    cases b <;> simp [X, A, e] <;> norm_num
  have hCI_self : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap X inferInstance) hX.comap_le erratumMeasure := by
    refine condIndep_comap_bool_of_condExp_eq hA hX.comap_le hX.comap_le ?_
    rw [sup_idem]
  have hUnc : IsUnconfounded A Y₀ Y₁ (MeasurableSpace.comap X inferInstance)
      hX.comap_le erratumMeasure := by
    have hle : MeasurableSpace.comap (fun ω ↦ (Y₀ ω, Y₁ ω)) inferInstance ≤
        MeasurableSpace.comap X inferInstance := by
      let g : Bool → ℝ × ℝ := fun b ↦ (0, if b then 0 else 2)
      have hfac : (fun ω ↦ (Y₀ ω, Y₁ ω)) = g ∘ X := rfl
      rw [hfac, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
    exact isUnconfounded_iff.mpr (condIndep_of_condIndep_of_le_right hCI_self hle)
  have hCI_yhat : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap Yhat₁ inferInstance) hX.comap_le erratumMeasure := by
    have hle : MeasurableSpace.comap Yhat₁ inferInstance ≤
        MeasurableSpace.comap X inferInstance := by
      have hfac : Yhat₁ = (fun _ : Bool ↦ (0 : ℝ)) ∘ X := rfl
      rw [hfac, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_const.comap_le
    exact condIndep_of_condIndep_of_le_right hCI_self hle
  let p₁ : ℝ := erratumMeasure.real {ω | A ω = true}
  let p₀ : ℝ := erratumMeasure.real {ω | A ω = false}
  let hr : 1 = groupSize 1 1 := rfl
  let ηRaw : ErratumSpace × ErratumSpace → ℝ := fun cal ↦
    approxSpcciWideningRaw hr (fun _ ↦ X cal.1) (fun _ ↦ Y₁ cal.1) (fun _ ↦ Yhat₁ cal.1)
      (fun _ ↦ X cal.2) (fun _ ↦ Yhat₁ cal.2) qLo qHi
      (fun _ ↦ treatedWeight p₁ e (X cal.1)) (fun _ ↦ controlWeight p₀ e (X cal.2))
      0 0 (1 / 4) (9 / 10)
  have hηRaw_zero : ∀ cal : ErratumSpace × ErratumSpace, X cal.1 = true → ηRaw cal = 0 := by
    intro cal hX1
    have hY1 : Y₁ cal.1 = 0 := by dsimp [Y₁, X] at hX1 ⊢; simp [hX1]
    have hmem0 : (0 : ℝ) ∈ {η : ℝ | 0 ≤ η ∧
        approxDebiasedLossEst hr (fun _ ↦ X cal.1) (fun _ ↦ Y₁ cal.1) (fun _ ↦ Yhat₁ cal.1)
          (fun _ ↦ X cal.2) (fun _ ↦ Yhat₁ cal.2) qLo qHi
          (fun _ ↦ treatedWeight p₁ e (X cal.1)) (fun _ ↦ controlWeight p₀ e (X cal.2)) η +
          0 + 0 + hoeffdingRadius 1 1 (1 / 4) ≤ 9 / 10} := by
      refine ⟨le_rfl, ?_⟩
      have h0in : ∀ b : Bool, (0 : ℝ) ∈ spcciInterval qLo qHi 0 b := by
        intro b; simp [qLo, qHi]
      have hloss0 : approxDebiasedLossEst hr (fun _ ↦ X cal.1) (fun _ ↦ Y₁ cal.1)
          (fun _ ↦ Yhat₁ cal.1) (fun _ ↦ X cal.2) (fun _ ↦ Yhat₁ cal.2) qLo qHi
          (fun _ ↦ treatedWeight p₁ e (X cal.1)) (fun _ ↦ controlWeight p₀ e (X cal.2)) 0 = 0 := by
        change debiasedLossEst hr (fun _ ↦ X cal.1) (fun _ ↦ Y₁ cal.1)
          (fun _ ↦ Yhat₁ cal.1) (fun _ ↦ X cal.2) (fun _ ↦ Yhat₁ cal.2) qLo qHi
          (fun _ ↦ treatedWeight p₁ e (X cal.1)) (fun _ ↦ controlWeight p₀ e (X cal.2)) 0 = 0
        simp [debiasedLossEst_def, groupDebiasedLoss_def, Yhat₁, hY1,
          miscoverageLoss_eq_zero_iff.mpr (h0in _)]
      rw [hloss0]
      linarith [hoeffdingRadius_one_one_quarter_le]
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem0)
      (le_csInf ⟨0, hmem0⟩ fun _ h ↦ h.1)
  have hcov_zero_μ :
      erratumMeasure.real {ω | Y₁ ω ∈ spcciInterval qLo qHi 0 (X ω)} = 1 / 20 := by
    have hset : {ω : ErratumSpace | Y₁ ω ∈ spcciInterval qLo qHi 0 (X ω)} =
        {ω | X ω = true} := by
      ext ⟨b₁, b₂⟩
      cases b₁ <;> simp [Y₁, X, qLo, qHi]
    rw [hset, ← integral_indicator_one MeasurableSet.of_discrete, integral_erratumMeasure]
    simp [X]
    norm_num
  have hcov_zero_μ₀ :
      μ₀.real {ω | Y₁ ω ∈ spcciInterval qLo qHi 0 (X ω)} = 1 / 95 := by
    have hset : {ω : ErratumSpace | Y₁ ω ∈ spcciInterval qLo qHi 0 (X ω)} =
        {ω | X ω = true} := by
      ext ⟨b₁, b₂⟩
      cases b₁ <;> simp [Y₁, X, qLo, qHi]
    rw [hset, measureReal_def]
    have hm : μ₀ {ω | X ω = true} = ((1 / 95 : ℝ≥0) : ℝ≥0∞) := by
      have hinter : {ω : ErratumSpace | X ω = true} ∩ {ω | A ω = false} = {(true, false)} := by
        ext ⟨b₁, b₂⟩
        cases b₁ <;> cases b₂ <;> simp [X, A]
      rw [smul_apply, Measure.restrict_apply MeasurableSet.of_discrete, hinter, hμA0,
        erratumMeasure, weightedFiniteMeasure_singleton, smul_eq_mul,
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
      congr 1
      simp [erratumWeight]
      norm_num
    rw [hm, ENNReal.coe_toReal]
    norm_num
  have hP_false : Pcal.real {cal : ErratumSpace × ErratumSpace | X cal.1 = false} = 1 / 5 := by
    have hprod : {cal : ErratumSpace × ErratumSpace | X cal.1 = false} =
        {ω : ErratumSpace | X ω = false} ×ˢ (Set.univ : Set ErratumSpace) := by
      ext ⟨ω₁, ω₂⟩; simp
    have hμ₁_false : μ₁ {ω | X ω = false} = ((1 / 5 : ℝ≥0) : ℝ≥0∞) := by
      have hinter : {ω : ErratumSpace | X ω = false} ∩ {ω | A ω = true} = {(false, true)} := by
        ext ⟨b₁, b₂⟩
        cases b₁ <;> cases b₂ <;> simp [X, A]
      rw [smul_apply, Measure.restrict_apply MeasurableSet.of_discrete, hinter, hμA1,
        erratumMeasure, weightedFiniteMeasure_singleton, smul_eq_mul,
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
      congr 1
      simp [erratumWeight]
      norm_num
    rw [measureReal_def, hprod, Measure.prod_prod, hμ₁_false, measure_univ, mul_one,
      ENNReal.coe_toReal]
    norm_num
  refine ⟨ErratumSpace, inferInstance, inferInstance, erratumMeasure, inferInstance,
    X, A, Y₀, Y₁, Yhat₁, qLo, qHi, e, 1 / 95, 4 / 5, 9 / 10, 1 / 4, hX,
    hA, measurable_const, Measurable.of_discrete, measurable_const,
    hprob₁, hprob₀, hprobP, ?_, ?_, by norm_num, by norm_num, ?_,
    fun _ ↦ le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    hprop, hUnc, hCI_yhat, ?_, ?_⟩
  · rw [measureReal_def, hμA1, ENNReal.coe_toReal]; norm_num
  · rw [measureReal_def, hμA0, ENNReal.coe_toReal]; norm_num
  · intro b; cases b <;> simp [e] <;> norm_num
  · have hsub : {cal : ErratumSpace × ErratumSpace |
        1 - (9 / 10 : ℝ) ≤
          erratumMeasure.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηRaw cal) (X ω)}} ⊆
        {cal | X cal.1 = false} := by
      intro cal hcov
      simp only [Set.mem_ofPred_eq] at hcov ⊢
      by_contra hnot
      have htrue : X cal.1 = true := by cases h : X cal.1 <;> simp_all
      rw [hηRaw_zero cal htrue, hcov_zero_μ] at hcov
      norm_num at hcov
    have hle : Pcal.real {cal | 1 - (9 / 10 : ℝ) ≤
        erratumMeasure.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηRaw cal) (X ω)}} ≤ 1 / 5 :=
      (measureReal_mono hsub).trans_eq hP_false
    linarith
  · have hsub : {cal : ErratumSpace × ErratumSpace |
        1 - (9 / 10 : ℝ) ≤
          μ₀.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηRaw cal) (X ω)}} ⊆
        {cal | X cal.1 = false} := by
      intro cal hcov
      simp only [Set.mem_ofPred_eq] at hcov ⊢
      by_contra hnot
      have htrue : X cal.1 = true := by cases h : X cal.1 <;> simp_all
      rw [hηRaw_zero cal htrue, hcov_zero_μ₀] at hcov
      norm_num at hcov
    have hle : Pcal.real {cal | 1 - (9 / 10 : ℝ) ≤
        μ₀.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηRaw cal) (X ω)}} ≤ 1 / 5 :=
      (measureReal_mono hsub).trans_eq hP_false
    linarith

/-- Explicit 1-sample counterexample proving that `η ↦ debiasedLossUCB ... η` is not antitone
in `η`, and that the raw threshold `spcciWideningRaw` strictly precedes the upward-closed
threshold `spcciWidening`: because the synthetic-label correction $-w_i \ell_\eta(X_i, \hat{Y}_i)$
enters with a negative sign, $\hat{L}^+_0 < \hat{L}^+_1$ when $\hat{Y}_1 = 1/2$ enters the
interval before the true outcome $Y_1 = 2$. -/
theorem erratum_debiasedLossUCB_not_antitone :
    let hr : 1 = groupSize 1 1 := rfl
    let X₁ : Fin 1 → Bool := fun _ ↦ false
    let Y₁ : Fin 1 → ℝ := fun _ ↦ 2
    let Yhat₁ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let X₀ : Fin 1 → Bool := fun _ ↦ false
    let Yhat₀ : Fin 1 → ℝ := fun _ ↦ 0
    let qLo : Bool → ℝ := fun _ ↦ 0
    let qHi : Bool → ℝ := fun _ ↦ 0
    let w₁ : Fin 1 → ℝ := fun _ ↦ 1
    let w₀ : Fin 1 → ℝ := fun _ ↦ 1
    let C : ℝ := hoeffdingRangeConst (1 / 2) (1 / 2)
    let δ : ℝ := 1 / 4
    let αLevel : ℝ := hoeffdingRadius C 1 δ + 1 / 2
    debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ 0 <
      debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ 1 ∧
    ¬ Antitone (debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ) ∧
    spcciWideningRaw hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel = 0 ∧
    spcciWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel = 2 := by
  intro hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel
  have heval : ∀ η : ℝ, debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η =
      miscoverageLoss qLo qHi η false 0 -
        (miscoverageLoss qLo qHi η false (1 / 2) - miscoverageLoss qLo qHi η false 2) := by
    intro η
    rw [debiasedLossEst_def]
    simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, groupDebiasedLoss_def,
      X₁, Y₁, Yhat₁, X₀, Yhat₀, w₁, w₀]
  have hest_zero : debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ 0 = 0 := by
    have hm₀ : miscoverageLoss qLo qHi 0 false 0 = 0 := by
      rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]; dsimp [qLo, qHi]; norm_num
    have hm_hat : miscoverageLoss qLo qHi 0 false (1 / 2) = 1 := by
      rw [miscoverageLoss_eq_one_iff, mem_spcciInterval_iff]; dsimp [qLo, qHi]; norm_num
    have hm_y : miscoverageLoss qLo qHi 0 false 2 = 1 := by
      rw [miscoverageLoss_eq_one_iff, mem_spcciInterval_iff]; dsimp [qLo, qHi]; norm_num
    rw [heval 0, hm₀, hm_hat, hm_y]; norm_num
  have hest_one : debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ 1 = 1 := by
    have hm₀ : miscoverageLoss qLo qHi 1 false 0 = 0 := by
      rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]; dsimp [qLo, qHi]; norm_num
    have hm_hat : miscoverageLoss qLo qHi 1 false (1 / 2) = 0 := by
      rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]; dsimp [qLo, qHi]; norm_num
    have hm_y : miscoverageLoss qLo qHi 1 false 2 = 1 := by
      rw [miscoverageLoss_eq_one_iff, mem_spcciInterval_iff]; dsimp [qLo, qHi]; norm_num
    rw [heval 1, hm₀, hm_hat, hm_y]; norm_num
  have hucb_lt : debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ 0 <
      debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ 1 := by
    rw [debiasedLossUCB_def, debiasedLossUCB_def, hest_zero, hest_one]
    linarith
  have hnot_anti : ¬ Antitone (debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ) := by
    intro hanti
    exact not_le_of_gt hucb_lt (hanti zero_le_one)
  have hraw : spcciWideningRaw hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel = 0 := by
    have hmem0 : (0 : ℝ) ∈ {η : ℝ | 0 ≤ η ∧
        debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ η ≤ αLevel} := by
      refine ⟨le_rfl, ?_⟩
      rw [debiasedLossUCB_def, hest_zero]
      dsimp [αLevel]
      linarith
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem0)
      (le_csInf ⟨0, hmem0⟩ fun _ h ↦ h.1)
  have hrep : spcciWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel = 2 := by
    have hmem2 : (2 : ℝ) ∈ {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η,
        debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ η' ≤ αLevel} := by
      refine ⟨by norm_num, fun η' hη' ↦ ?_⟩
      have hm₀ : miscoverageLoss qLo qHi η' false 0 = 0 := by
        rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]
        dsimp [qLo, qHi]; constructor <;> linarith
      have hm_hat : miscoverageLoss qLo qHi η' false (1 / 2) = 0 := by
        rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]
        dsimp [qLo, qHi]; constructor <;> linarith
      have hm_y : miscoverageLoss qLo qHi η' false 2 = 0 := by
        rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]
        dsimp [qLo, qHi]; constructor <;> linarith
      rw [debiasedLossUCB_def, heval η', hm₀, hm_hat, hm_y]
      dsimp [αLevel]
      linarith
    refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem2)
      (le_csInf ⟨2, hmem2⟩ fun η hη ↦ ?_)
    by_contra hlt
    push Not at hlt
    let η' : ℝ := max 1 ((η + 2) / 2)
    have hge : η' ≥ η := le_trans (by linarith) (le_max_right 1 ((η + 2) / 2))
    have h1le : 1 ≤ η' := le_max_left 1 ((η + 2) / 2)
    have hlt2 : η' < 2 := max_lt (by norm_num) (by linarith)
    have hm₀ : miscoverageLoss qLo qHi η' false 0 = 0 := by
      rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]
      dsimp [qLo, qHi]; constructor <;> linarith
    have hm_hat : miscoverageLoss qLo qHi η' false (1 / 2) = 0 := by
      rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]
      dsimp [qLo, qHi]; constructor <;> linarith
    have hm_y : miscoverageLoss qLo qHi η' false 2 = 1 := by
      rw [miscoverageLoss_eq_one_iff, mem_spcciInterval_iff]
      dsimp [qLo, qHi]; intro h; linarith [h.2]
    have hbad := hη.2 η' hge
    rw [debiasedLossUCB_def, heval η', hm₀, hm_hat, hm_y] at hbad
    dsimp [αLevel] at hbad
    linarith
  exact ⟨hucb_lt, hnot_anti, hraw, hrep⟩

end

end Papers.arxiv_2509_04112
