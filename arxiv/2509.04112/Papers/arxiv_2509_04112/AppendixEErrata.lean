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

public import Papers.arxiv_2509_04112.Efficiency

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Appendix E Counterexamples for SP-CCI++

This module provides formal standard-Lean-axioms counterexamples for the literal printed
statements in Appendix E, Eq. (30) of Farzaneh, Zecchin, and Simeone (`neurips_2026.tex`,
`arXiv:2509.04112v3`):

- `Papers.arxiv_2509_04112.spcciExpProcessLiteral`: literal Eq. (30) exponential process using the
  horizon index $k$ in place of the sequential step index $t$.
- `Papers.arxiv_2509_04112.erratum_spcciExpProcess_unscaled_not_testSupermartingale`: omitting the
  Hoeffding range scale $C^2$ in Appendix E, Eq. (30) (`C = 1`) breaks both
  `IsTestSupermartingale` and `IsEProcess` under $H_{0,\eta} : \alpha \le L_\eta$.
- `Papers.arxiv_2509_04112.erratum_spcciPPWidening_unscaled_counterexample`: omitting $C$ in the
  SP-CCI++ e-process invalidates Theorem E.1's high-probability marginal coverage guarantee.
- `Papers.arxiv_2509_04112.erratum_spcciExpProcessLiteral_not_testSupermartingale`: using the
  horizon index $i$ in the product factor of Eq. (30) instead of the sequential index $t$
  violates `IsTestSupermartingale` under $H_{0,\eta}$ even when $C$ is restored.

## Source correspondence

Compiled source `neurips_2026.tex` (`arXiv:2509.04112v3`) under standard Lean axioms:
- Appendix E, Eq. (30) (lines 820–824): `spcciExpProcessLiteral`,
  `erratum_spcciExpProcess_unscaled_not_testSupermartingale`,
  `erratum_spcciPPWidening_unscaled_counterexample`,
  `erratum_spcciExpProcessLiteral_not_testSupermartingale`.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_04112

public section

/-- Literal Eq. (30) exponential process from `neurips_2026.tex` (line 823), indexing the product
summand by the horizon index $k$ rather than the sequential step $t$ (with range scale $C$). -/
noncomputable def spcciExpProcessLiteral {α : Type*} {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)
    (C δ αLevel lam η : ℝ) (k : ℕ) : ℝ :=
  Real.exp (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (k : ℝ) *
    (if hk : 0 < k ∧ k - 1 < n₁ then
      αLevel - weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η ⟨k - 1, hk.2⟩
    else 0) -
    (Real.log (1 / δ) / (n₁ : ℝ)) * (k : ℝ))

/-- Definitional expansion of `spcciExpProcessLiteral`. -/
lemma spcciExpProcessLiteral_def {α : Type*} {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)
    (C δ αLevel lam η : ℝ) (k : ℕ) :
    spcciExpProcessLiteral hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η k =
      Real.exp (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (k : ℝ) *
        (if hk : 0 < k ∧ k - 1 < n₁ then
          αLevel -
            weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η ⟨k - 1, hk.2⟩
        else 0) -
        (Real.log (1 / δ) / (n₁ : ℝ)) * (k : ℝ)) := by rfl

/-! ### Internal finite weighted and product measure helpers -/

private noncomputable def weightedFiniteMeasureE {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (w : Ω → ℝ≥0) : Measure Ω :=
  ∑ ω : Ω, (w ω : ℝ≥0∞) • Measure.dirac ω

private lemma weightedFiniteMeasureE_apply {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (w : Ω → ℝ≥0) {s : Set Ω} (hs : MeasurableSet s) :
    weightedFiniteMeasureE w s = ↑(∑ ω : Ω, s.indicator w ω) := by
  classical
  rw [weightedFiniteMeasureE]
  change (∑ ω ∈ (Finset.univ : Finset Ω), (w ω : ℝ≥0∞) • Measure.dirac ω) s =
    ↑(∑ ω ∈ (Finset.univ : Finset Ω), s.indicator w ω)
  refine Finset.induction_on Finset.univ (by simp) fun a t hat ih ↦ ?_
  rw [Finset.sum_insert hat, Finset.sum_insert hat, ENNReal.coe_add]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, Measure.dirac_apply' a hs, smul_eq_mul, ih]
  by_cases ha : a ∈ s <;> simp [ha]

private lemma weightedFiniteMeasureE_singleton {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (w : Ω → ℝ≥0) (ω₀ : Ω) :
    weightedFiniteMeasureE w {ω₀} = (w ω₀ : ℝ≥0∞) := by
  classical
  rw [weightedFiniteMeasureE_apply w (measurableSet_singleton ω₀)]
  congr 1
  simp [Set.indicator_apply]

private instance instIsFiniteMeasureWeightedFiniteMeasureE {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] (w : Ω → ℝ≥0) : IsFiniteMeasure (weightedFiniteMeasureE w) := by
  constructor; rw [weightedFiniteMeasureE_apply w MeasurableSet.univ]; exact ENNReal.coe_lt_top

private lemma isProbabilityMeasure_weightedFiniteMeasureE {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] {w : Ω → ℝ≥0} (hw : ∑ ω : Ω, w ω = 1) :
    IsProbabilityMeasure (weightedFiniteMeasureE w) := by
  constructor; rw [weightedFiniteMeasureE_apply w MeasurableSet.univ]; simp [hw]

private lemma integral_weightedFiniteMeasureE {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (w : Ω → ℝ≥0) (f : Ω → ℝ) :
    ∫ ω, f ω ∂weightedFiniteMeasureE w = ∑ ω : Ω, (w ω : ℝ) * f ω := by
  rw [integral_fintype (f := f) Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [measureReal_def, weightedFiniteMeasureE_singleton, ENNReal.coe_toReal, smul_eq_mul]

private lemma measurableSet_comap_bool_casesE {Ω : Type*} (A : Ω → Bool) {s : Set Ω}
    (hs : MeasurableSet[MeasurableSpace.comap A inferInstance] s) :
    s = ∅ ∨ s = Set.univ ∨ s = {ω | A ω = true} ∨ s = {ω | A ω = false} := by
  rcases hs with ⟨t, _, rfl⟩
  by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
  · right; left; ext ω; cases h : A ω <;> simp [h, ht, hf]
  · right; right; left; ext ω; cases h : A ω <;> simp [h, ht, hf]
  · right; right; right; ext ω; cases h : A ω <;> simp [h, ht, hf]
  · left; ext ω; cases h : A ω <;> simp [h, ht, hf]

private lemma condIndep_comap_bool_of_condExp_eqE {Ω : Type*} {mC mM mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Bool}
    (hA : Measurable A) (hmC : mC ≤ mΩ) (hmM : mM ≤ mΩ)
    (hEq : μ[{ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) | mM ⊔ mC] =ᵐ[μ]
      μ[{ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) | mC]) :
    CondIndep mC (MeasurableSpace.comap A inferInstance) mM hmC μ := by
  refine CondIndep.symm (TauCeti.Probability.condIndep_of_indicator_condExp_eq
    hmM hmC hA.comap_le fun s hs ↦ ?_)
  rcases measurableSet_comap_bool_casesE A hs with rfl | rfl | rfl | rfl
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

private noncomputable def unifBoolE : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma unifBoolE_univ : unifBoolE Set.univ = 1 := by
  simp only [unifBoolE, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private instance instIsProbabilityMeasureUnifBoolE : IsProbabilityMeasure unifBoolE :=
  ⟨unifBoolE_univ⟩

private lemma unifBoolE_singleton (b : Bool) : unifBoolE {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [unifBoolE]

private lemma integral_unifBoolE (f : Bool → ℝ) :
    ∫ b, f b ∂unifBoolE = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  rw [integral_fintype (f := f) Integrable.of_finite, Fintype.sum_bool]
  simp only [measureReal_def, unifBoolE_singleton, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma condExp_fst_true_of_le_comap_snd {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν] {m : MeasurableSpace (Bool × β)}
    (hm : m ≤ MeasurableSpace.comap (Prod.snd : Bool × β → β) inferInstance) :
    (unifBoolE.prod ν)[{ω : Bool × β | ω.1 = true}.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[
      unifBoolE.prod ν] (fun _ ↦ (1 / 2 : ℝ)) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    (hm.trans measurable_snd.comap_le)
    ((integrable_const (1 : ℝ)).indicator (measurable_fst (MeasurableSet.singleton true)))
    (fun s _ _ ↦ integrableOn_const (measure_ne_top _ _))
    (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rcases hm s hs with ⟨t, ht, rfl⟩
  have hpre : (Prod.snd : Bool × β → β) ⁻¹' t = (Set.univ : Set Bool) ×ˢ t := by
    ext ⟨a, b⟩; simp
  have hint_eq : (Set.univ : Set Bool) ×ˢ t ∩ (Prod.fst : Bool × β → Bool) ⁻¹' {true} =
      ({true} : Set Bool) ×ˢ t := by
    ext ⟨a, b⟩; simp [and_comm]
  rw [hpre, setIntegral_const,
    setIntegral_indicator (measurable_fst (MeasurableSet.singleton true)), hint_eq,
    setIntegral_const]
  simp only [smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod, unifBoolE_univ,
    unifBoolE_singleton, one_mul, one_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  ring

private lemma condIndep_const_X_of_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace (Bool × β)] [MeasurableSpace γ]
    {ν : Measure β} [IsProbabilityMeasure ν] {X : Bool × β → α} (hX_const : ∃ c, ∀ ω, X ω = c)
    {Z : β → γ} (hZ : Measurable Z) :
    CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap (Prod.fst : Bool × β → Bool) inferInstance)
      (MeasurableSpace.comap (Z ∘ Prod.snd : Bool × β → γ) inferInstance)
      (by rcases hX_const with ⟨c, hc⟩
          have : X = fun _ ↦ c := funext hc
          rw [this]; exact measurable_const.comap_le)
      (unifBoolE.prod ν) := by
  rcases hX_const with ⟨c, hc⟩
  have hmX : MeasurableSpace.comap X inferInstance = ⊥ := by
    refine le_bot_iff.mp fun s ⟨t, _, hs⟩ ↦ ?_
    rw [← hs]
    by_cases hct : c ∈ t
    · have hEq : X ⁻¹' t = Set.univ := by ext ω; simp [hc ω, hct]
      rw [hEq]; exact @MeasurableSet.univ _ ⊥
    · have hEq : X ⁻¹' t = ∅ := by ext ω; simp [hc ω, hct]
      rw [hEq]; exact @MeasurableSet.empty _ ⊥
  have hmX_le : MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap (Prod.snd : Bool × β → β) inferInstance := by
    rw [hmX]; exact bot_le
  have hmZ : MeasurableSpace.comap (Z ∘ Prod.snd : Bool × β → γ) inferInstance ≤
      MeasurableSpace.comap (Prod.snd : Bool × β → β) inferInstance := by
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hZ.comap_le
  have hm_sup : MeasurableSpace.comap (Z ∘ Prod.snd : Bool × β → γ) inferInstance ⊔
      MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap (Prod.snd : Bool × β → β) inferInstance :=
    sup_le hmZ hmX_le
  exact condIndep_comap_bool_of_condExp_eqE measurable_fst
    (hmX_le.trans measurable_snd.comap_le) ((hZ.comp measurable_snd).comap_le)
    ((condExp_fst_true_of_le_comap_snd hm_sup).trans
      (condExp_fst_true_of_le_comap_snd hmX_le).symm)

private lemma iIndepFun_fin_oneE {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsProbabilityMeasure P] {β : Fin 1 → Type*} [∀ i, MeasurableSpace (β i)]
    (f : ∀ i : Fin 1, Ω' → β i) :
    iIndepFun f P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i₀, hi₀⟩
  · simp
  · have hS : S = {i₀} := by
      ext i; have hi : i = i₀ := Subsingleton.elim i i₀; subst hi; simp [hi₀]
    subst hS; simp

private lemma groupMember_eq_of_one {n r : ℕ} (hr : r = groupSize n n)
    (h1 : r = 1) (i : Fin n) (k : Fin r) : groupMember hr i k = i := by
  have hval : (groupMember hr i k).1 = r * i.1 + k.1 := rfl
  have hk0 : k.1 = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq k.isLt h1)
  exact Fin.ext (by rw [hval, hk0, add_zero, h1, one_mul])


/-! ### 1. Missing Hoeffding range scale C^2 in Appendix E, Eq. (30) -/

private abbrev ErratumSpaceE : Type := Bool × Bool

private noncomputable def erratumWeightE (ω : ErratumSpaceE) : ℝ≥0 :=
  match ω with
  | (false, false) => 94 / 100
  | (false, true) => 1 / 100
  | (true, false) => 1 / 100
  | (true, true) => 4 / 100

private noncomputable def erratumMeasureE : Measure ErratumSpaceE :=
  weightedFiniteMeasureE erratumWeightE

private lemma sum_erratumWeightE : (∑ ω : ErratumSpaceE, erratumWeightE ω) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, erratumWeightE]
  norm_num

private instance instIsProbabilityMeasureErratumE : IsProbabilityMeasure erratumMeasureE :=
  isProbabilityMeasure_weightedFiniteMeasureE sum_erratumWeightE

private lemma integral_erratumMeasureE (f : ErratumSpaceE → ℝ) :
    ∫ ω, f ω ∂erratumMeasureE =
      (94 / 100 : ℝ) * f (false, false) + (1 / 100 : ℝ) * f (false, true) +
        (1 / 100 : ℝ) * f (true, false) + (4 / 100 : ℝ) * f (true, true) := by
  rw [erratumMeasureE, integral_weightedFiniteMeasureE, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, erratumWeightE]
  norm_num; ring

private lemma hoeffdingRadius_one_one_quarter_leE :
    hoeffdingRadius 1 1 (1 / 4) ≤ 9 / 10 := by
  rw [hoeffdingRadius_def, Nat.cast_one, one_mul]
  have hlog : (1 / (2 * (1 : ℝ))) * Real.log (1 / (1 / 4 : ℝ)) = Real.log 2 := by
    have h4 : (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; push_cast; ring
  rw [hlog]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.log_two_lt_d9]⟩

private lemma erratumMeasureE_A_true :
    erratumMeasureE {ω : ErratumSpaceE | ω.2 = true} = ((1 / 20 : ℝ≥0) : ℝ≥0∞) := by
  rw [erratumMeasureE, weightedFiniteMeasureE_apply erratumWeightE MeasurableSet.of_discrete]
  congr 1; rw [Fintype.sum_prod_type]; simp [erratumWeightE]; norm_num

private lemma erratumMeasureE_A_false :
    erratumMeasureE {ω : ErratumSpaceE | ω.2 = false} = ((19 / 20 : ℝ≥0) : ℝ≥0∞) := by
  rw [erratumMeasureE, weightedFiniteMeasureE_apply erratumWeightE MeasurableSet.of_discrete]
  congr 1; rw [Fintype.sum_prod_type]; simp [erratumWeightE]; norm_num

private lemma erratumMeasureE_prop :
    propensityScore (Prod.snd : ErratumSpaceE → Bool)
        (MeasurableSpace.comap (Prod.fst : ErratumSpaceE → Bool) inferInstance) erratumMeasureE =ᵐ[
          erratumMeasureE]
      (fun b : Bool ↦ if b then (4 / 5 : ℝ) else 1 / 95) ∘ Prod.fst := by
  let e : Bool → ℝ := fun b ↦ if b then 4 / 5 else 1 / 95
  rw [propensityScore_def]
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq measurable_fst
    Integrable.of_finite Integrable.of_finite
    ((Measurable.of_discrete : Measurable e).comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable
    fun b ↦ ?_).symm
  have hmb : MeasurableSet ((Prod.fst : ErratumSpaceE → Bool) ⁻¹' {b}) := MeasurableSet.of_discrete
  rw [← integral_indicator hmb, ← integral_indicator hmb, integral_erratumMeasureE,
    integral_erratumMeasureE]
  cases b <;> simp [e] <;> norm_num

private lemma erratumMeasureE_unconfounded :
    IsUnconfounded (Prod.snd : ErratumSpaceE → Bool) (fun _ ↦ (0 : ℝ))
      (fun ω : ErratumSpaceE ↦ if ω.1 then (0 : ℝ) else 2)
      (MeasurableSpace.comap (Prod.fst : ErratumSpaceE → Bool) inferInstance)
      measurable_fst.comap_le erratumMeasureE := by
  have hCI_self : CondIndep (MeasurableSpace.comap (Prod.fst : ErratumSpaceE → Bool) inferInstance)
      (MeasurableSpace.comap (Prod.snd : ErratumSpaceE → Bool) inferInstance)
      (MeasurableSpace.comap (Prod.fst : ErratumSpaceE → Bool) inferInstance)
      measurable_fst.comap_le erratumMeasureE := by
    refine condIndep_comap_bool_of_condExp_eqE measurable_snd measurable_fst.comap_le
      measurable_fst.comap_le ?_; rw [sup_idem]
  have hle : MeasurableSpace.comap
      (fun ω : ErratumSpaceE ↦ ((0 : ℝ), if ω.1 then (0 : ℝ) else 2)) inferInstance ≤
      MeasurableSpace.comap (Prod.fst : ErratumSpaceE → Bool) inferInstance := by
    let g : Bool → ℝ × ℝ := fun b ↦ (0, if b then 0 else 2)
    have hfac : (fun ω : ErratumSpaceE ↦ ((0 : ℝ), if ω.1 then (0 : ℝ) else 2)) =
        g ∘ Prod.fst := rfl
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_discrete : Measurable g).comap_le
  exact isUnconfounded_iff.mpr (condIndep_of_condIndep_of_le_right hCI_self hle)

private lemma erratumMeasureE_ci_yhat :
    CondIndep (MeasurableSpace.comap (Prod.fst : ErratumSpaceE → Bool) inferInstance)
      (MeasurableSpace.comap (Prod.snd : ErratumSpaceE → Bool) inferInstance)
      (MeasurableSpace.comap (fun _ : ErratumSpaceE ↦ (0 : ℝ)) inferInstance)
      measurable_fst.comap_le erratumMeasureE := by
  have hCI_self : CondIndep (MeasurableSpace.comap (Prod.fst : ErratumSpaceE → Bool) inferInstance)
      (MeasurableSpace.comap (Prod.snd : ErratumSpaceE → Bool) inferInstance)
      (MeasurableSpace.comap (Prod.fst : ErratumSpaceE → Bool) inferInstance)
      measurable_fst.comap_le erratumMeasureE := by
    refine condIndep_comap_bool_of_condExp_eqE measurable_snd measurable_fst.comap_le
      measurable_fst.comap_le ?_; rw [sup_idem]
  have hle : MeasurableSpace.comap (fun _ : ErratumSpaceE ↦ (0 : ℝ)) inferInstance ≤
      MeasurableSpace.comap (Prod.fst : ErratumSpaceE → Bool) inferInstance := by
    have hfac : (fun _ : ErratumSpaceE ↦ (0 : ℝ)) = (fun _ : Bool ↦ (0 : ℝ)) ∘ Prod.fst := rfl
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_const.comap_le
  exact condIndep_of_condIndep_of_le_right hCI_self hle

/-- Counterexample showing that omitting the Hoeffding range scale $C^2$ in Appendix E, Eq. (30)
(setting $C = 1$ in `spcciExpProcess`) violates both `IsTestSupermartingale` and `IsEProcess` under
the null hypothesis $H_{0,\eta} : \alpha \le L_\eta$ on a genuine causal probability space. -/
theorem erratum_spcciExpProcess_unscaled_not_testSupermartingale :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (_ : IsProbabilityMeasure P)
      (X : Ω → Bool) (A : Ω → Bool) (Y₀ Y₁ Yhat₁ : Ω → ℝ) (qLo qHi e : Bool → ℝ)
      (eMin eMax αLevel δ : ℝ)
      (X₁ : Fin 1 → Ω' → Bool) (Y₁s Yhat₁s : Fin 1 → Ω' → ℝ)
      (X₀ : Fin 1 → Ω' → Bool) (Yhat₀s : Fin 1 → Ω' → ℝ),
      ∃ (hX : Measurable X) (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
        (hYhat₁s : ∀ i, Measurable (Yhat₁s i)) (hX₀ : ∀ j, Measurable (X₀ j))
        (hYhat₀s : ∀ j, Measurable (Yhat₀s j)),
        Measurable A ∧ Measurable Y₀ ∧ Measurable Y₁ ∧ Measurable Yhat₁ ∧
        0 < eMin ∧ eMax < 1 ∧ (∀ x, eMin ≤ e x ∧ e x ≤ eMax) ∧
        0 < αLevel ∧ αLevel < 1 ∧ 0 < δ ∧ δ < 1 ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ =ᵐ[μ] e ∘ X ∧
        IsUnconfounded A Y₀ Y₁ (MeasurableSpace.comap X inferInstance) hX.comap_le μ ∧
        CondIndep (MeasurableSpace.comap X inferInstance)
          (MeasurableSpace.comap A inferInstance)
          (MeasurableSpace.comap Yhat₁ inferInstance) hX.comap_le μ ∧
        (∀ i, Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
          Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true})) ∧
        (∀ j, Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
          Measure.map (fun ω ↦ (X ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = false})) ∧
        iIndepFun (calibrationGroup (rfl : 1 = groupSize 1 1) X₁ Y₁s Yhat₁s X₀ Yhat₀s) P ∧
        αLevel ≤ expectedMiscoverageLoss μ X Y₁ qLo qHi 0 ∧
        ¬ IsTestSupermartingale
          (fun k ω' ↦ spcciExpProcess (rfl : 1 = groupSize 1 1)
            (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
            (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
            (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
            (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
            1 δ αLevel 1 0 k)
          (calibrationGroupFiltration (rfl : 1 = groupSize 1 1)
            X₁ Y₁s Yhat₁s X₀ Yhat₀s hX₁ hY₁s hYhat₁s hX₀ hYhat₀s) P ∧
        ¬ IsEProcess
          (fun k ω' ↦ spcciExpProcess (rfl : 1 = groupSize 1 1)
            (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
            (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
            (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
            (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
            1 δ αLevel 1 0 k)
          (calibrationGroupFiltration (rfl : 1 = groupSize 1 1)
            X₁ Y₁s Yhat₁s X₀ Yhat₀s hX₁ hY₁s hYhat₁s hX₀ hYhat₀s) P := by
  let X : ErratumSpaceE → Bool := Prod.fst
  let A : ErratumSpaceE → Bool := Prod.snd
  let Y₀ : ErratumSpaceE → ℝ := fun _ ↦ 0
  let Y₁ : ErratumSpaceE → ℝ := fun ω ↦ if ω.1 then 0 else 2
  let Yhat₁ : ErratumSpaceE → ℝ := fun _ ↦ 0
  let qLo : Bool → ℝ := fun _ ↦ 0
  let qHi : Bool → ℝ := fun _ ↦ 0
  let e : Bool → ℝ := fun b ↦ if b then 4 / 5 else 1 / 95
  let μ₁ : Measure ErratumSpaceE :=
    (erratumMeasureE {ω | A ω = true})⁻¹ • erratumMeasureE.restrict {ω | A ω = true}
  let μ₀ : Measure ErratumSpaceE :=
    (erratumMeasureE {ω | A ω = false})⁻¹ • erratumMeasureE.restrict {ω | A ω = false}
  have hprob₁ : IsProbabilityMeasure μ₁ := by
    constructor; rw [smul_apply, Measure.restrict_apply_univ, erratumMeasureE_A_true, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) ENNReal.coe_ne_top
  have hprob₀ : IsProbabilityMeasure μ₀ := by
    constructor; rw [smul_apply, Measure.restrict_apply_univ, erratumMeasureE_A_false, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) ENNReal.coe_ne_top
  let Pcal : Measure (ErratumSpaceE × ErratumSpaceE) := μ₁.prod μ₀
  let hr : 1 = groupSize 1 1 := rfl
  let X₁ : Fin 1 → ErratumSpaceE × ErratumSpaceE → Bool := fun _ cal ↦ X cal.1
  let Y₁s : Fin 1 → ErratumSpaceE × ErratumSpaceE → ℝ := fun _ cal ↦ Y₁ cal.1
  let Yhat₁s : Fin 1 → ErratumSpaceE × ErratumSpaceE → ℝ := fun _ cal ↦ Yhat₁ cal.1
  let X₀ : Fin 1 → ErratumSpaceE × ErratumSpaceE → Bool := fun _ cal ↦ X cal.2
  let Yhat₀s : Fin 1 → ErratumSpaceE × ErratumSpaceE → ℝ := fun _ cal ↦ Yhat₁ cal.2
  have hY₁_meas : Measurable Y₁ := Measurable.of_discrete
  have hX₁ : ∀ i, Measurable (X₁ i) := fun _ ↦ measurable_fst.comp measurable_fst
  have hY₁s : ∀ i, Measurable (Y₁s i) := fun _ ↦ hY₁_meas.comp measurable_fst
  have hYhat₁s : ∀ i, Measurable (Yhat₁s i) := fun _ ↦ measurable_const
  have hX₀ : ∀ j, Measurable (X₀ j) := fun _ ↦ measurable_fst.comp measurable_snd
  have hYhat₀s : ∀ j, Measurable (Yhat₀s j) := fun _ ↦ measurable_const
  have hlaw₁ : ∀ i : Fin 1,
      Measure.map (fun cal ↦ (X₁ i cal, Y₁s i cal, Yhat₁s i cal)) Pcal =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
          (ProbabilityTheory.cond erratumMeasureE {ω | A ω = true}) := fun _ ↦ by
    rw [show (fun cal ↦ (X₁ 0 cal, Y₁s 0 cal, Yhat₁s 0 cal)) =
      (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_fst.prodMk (hY₁_meas.prodMk measurable_const)) measurable_fst]
    simp [Pcal, Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  have hlaw₀ : ∀ j : Fin 1,
      Measure.map (fun cal ↦ (X₀ j cal, Yhat₀s j cal)) Pcal =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond erratumMeasureE {ω | A ω = false}) := fun _ ↦ by
    rw [show (fun cal ↦ (X₀ 0 cal, Yhat₀s 0 cal)) =
      (fun ω ↦ (X ω, Yhat₁ ω)) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_fst.prodMk measurable_const) measurable_snd]
    simp [Pcal, Measure.map_snd_prod, measure_univ, one_smul]
    rfl
  have hL0 : expectedMiscoverageLoss erratumMeasureE X Y₁ qLo qHi 0 = 19 / 20 := by
    rw [expectedMiscoverageLoss_eq_measureReal MeasurableSet.of_discrete]
    have hset : {ω : ErratumSpaceE | Y₁ ω ∉ spcciInterval qLo qHi 0 (X ω)} =
        {ω | X ω = false} := by ext ⟨b₁, b₂⟩; cases b₁ <;> simp [Y₁, X, qLo, qHi]
    rw [hset, ← integral_indicator_one MeasurableSet.of_discrete, integral_erratumMeasureE]
    simp [X]; norm_num
  let p₁ : ℝ := erratumMeasureE.real {ω | A ω = true}
  let p₀ : ℝ := erratumMeasureE.real {ω | A ω = false}
  let M : ℕ → ErratumSpaceE × ErratumSpaceE → ℝ := fun k cal ↦
    spcciExpProcess hr (fun i' ↦ X₁ i' cal) (fun i' ↦ Y₁s i' cal)
      (fun i' ↦ Yhat₁s i' cal) (fun j' ↦ X₀ j' cal) (fun j' ↦ Yhat₀s j' cal) qLo qHi
      (fun i' ↦ treatedWeight p₁ e (X₁ i' cal)) (fun j' ↦ controlWeight p₀ e (X₀ j' cal))
      1 (1 / 4) (9 / 10) 1 0 k
  have hgt1 : 1 < ∫ cal, M 1 cal ∂Pcal := by
    let S : Set (ErratumSpaceE × ErratumSpaceE) := {cal | X cal.1 = true}
    have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
    have hP_true : Pcal.real S = 4 / 5 := by
      have hprod : S = {ω : ErratumSpaceE | X ω = true} ×ˢ (Set.univ : Set ErratumSpaceE) := by
        ext ⟨ω₁, ω₂⟩; simp [S]
      have hμ₁_true : μ₁ {ω | X ω = true} = ((4 / 5 : ℝ≥0) : ℝ≥0∞) := by
        have hinter : {ω : ErratumSpaceE | X ω = true} ∩ {ω | A ω = true} = {(true, true)} := by
          ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [X, A]
        rw [smul_apply, Measure.restrict_apply MeasurableSet.of_discrete, hinter,
          erratumMeasureE_A_true, erratumMeasureE, weightedFiniteMeasureE_singleton, smul_eq_mul,
          ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
        congr 1; simp [erratumWeightE]; norm_num
      rw [measureReal_def, hprod, Measure.prod_prod, hμ₁_true, measure_univ, mul_one,
        ENNReal.coe_toReal]
      norm_num
    let val : ℝ := Real.exp (Real.sqrt (8 * Real.log (1 / (1 / 4 : ℝ))) * (9 / 10) -
      Real.log (1 / (1 / 4 : ℝ)))
    have hM_on : ∀ cal ∈ S, M 1 cal = val := fun cal hcal ↦ by
      have hY1 : Y₁ cal.1 = 0 := by
        have hX1 : cal.1.1 = true := hcal
        dsimp only [Y₁]; rw [hX1]; rfl
      have h0in : ∀ b : Bool, (0 : ℝ) ∈ spcciInterval qLo qHi 0 b := fun b ↦ by simp [qLo, qHi]
      have hm0 : ∀ b : Bool, miscoverageLoss qLo qHi 0 b 0 = 0 := fun b ↦
        miscoverageLoss_eq_zero_iff.mpr (h0in b)
      have hw0 : weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' cal)
          (fun i' ↦ Y₁s i' cal) (fun i' ↦ Yhat₁s i' cal) (fun j' ↦ X₀ j' cal)
          (fun j' ↦ Yhat₀s j' cal) qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' cal))
          (fun j' ↦ controlWeight p₀ e (X₀ j' cal)) 1 0 0 = 0 := by
        rw [weightedGroupDebiasedLoss_def, Fin.sum_univ_one, groupMember_eq_of_one hr rfl 0 0]
        simp [X₁, Y₁s, Yhat₁s, X₀, Yhat₀s, Yhat₁, hY1, hm0]
      dsimp only [M, val]
      rw [spcciExpProcess_def, Finset.sum_range_one]
      have hpos : (0 : ℕ) < 1 := by norm_num
      simp only [hpos, ↓reduceDIte]
      rw [show (⟨0, hpos⟩ : Fin 1) = 0 from rfl, hw0]
      norm_num
    have hset_le : ∫ cal in S, M 1 cal ∂Pcal ≤ ∫ cal, M 1 cal ∂Pcal :=
      setIntegral_le_integral Integrable.of_finite
        (Eventually.of_forall fun cal ↦
          (spcciExpProcess_pos hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1).le)
    have hset_eq : ∫ cal in S, M 1 cal ∂Pcal = (4 / 5 : ℝ) * val := by
      rw [setIntegral_congr_fun hS_meas hM_on, setIntegral_const, smul_eq_mul, hP_true]
    have hlog4 : Real.log (1 / (1 / 4 : ℝ)) = 2 * Real.log 2 := by
      have h4 : (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; push_cast; ring
    have hlog_gt : (1.38 : ℝ) < Real.log (1 / (1 / 4 : ℝ)) := by
      rw [hlog4]; linarith [Real.log_two_gt_d9]
    have hlog_lt : Real.log (1 / (1 / 4 : ℝ)) < 1.4 := by
      rw [hlog4]; linarith [Real.log_two_lt_d9]
    have hsqrt_gt : (3 : ℝ) < Real.sqrt (8 * Real.log (1 / (1 / 4 : ℝ))) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    have hval_gt : (2.3 : ℝ) < val := by
      have h1 := Real.add_one_lt_exp (by linarith :
        Real.sqrt (8 * Real.log (1 / (1 / 4 : ℝ))) * (9 / 10) -
          Real.log (1 / (1 / 4 : ℝ)) ≠ 0)
      dsimp [val]; linarith
    linarith [hset_le, hset_eq, show (1 : ℝ) < (4 / 5 : ℝ) * val by linarith]
  refine ⟨ErratumSpaceE, inferInstance, inferInstance, erratumMeasureE, inferInstance,
    ErratumSpaceE × ErratumSpaceE, inferInstance, Pcal, inferInstance,
    X, A, Y₀, Y₁, Yhat₁, qLo, qHi, e, 1 / 95, 4 / 5, 9 / 10, 1 / 4,
    X₁, Y₁s, Yhat₁s, X₀, Yhat₀s, measurable_fst, hX₁, hY₁s, hYhat₁s, hX₀, hYhat₀s,
    measurable_snd, measurable_const, hY₁_meas, measurable_const,
    by norm_num, by norm_num, fun b ↦ by cases b <;> simp [e] <;> norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    erratumMeasureE_prop, erratumMeasureE_unconfounded, erratumMeasureE_ci_yhat,
    hlaw₁, hlaw₀, iIndepFun_fin_oneE _, by linarith, ?_, ?_⟩
  · intro htsm; exact absurd (htsm.integral_le_one 1) (not_le_of_gt hgt1)
  · intro hep; exact absurd (hep.isEVariable_apply 1).integral_le_one (not_le_of_gt hgt1)

/-- Counterexample showing that omitting the Hoeffding range factor $C$ in the SP-CCI++
exponential e-process (setting $C = 1$ in `spcciPPWidening`) invalidates Theorem E.1's
high-probability marginal coverage guarantee on a genuine causal probability space. -/
theorem erratum_spcciPPWidening_unscaled_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (_ : IsProbabilityMeasure P)
      (X : Ω → Bool) (A : Ω → Bool) (Y₀ Y₁ Yhat₁ : Ω → ℝ) (qLo qHi e : Bool → ℝ)
      (eMin eMax αLevel δ : ℝ)
      (X₁ : Fin 1 → Ω' → Bool) (Y₁s Yhat₁s : Fin 1 → Ω' → ℝ)
      (X₀ : Fin 1 → Ω' → Bool) (Yhat₀s : Fin 1 → Ω' → ℝ)
      (Λ : Finset ℝ) (prior : ℝ → ℝ),
      ∃ (hX : Measurable X),
        Measurable A ∧ Measurable Y₀ ∧ Measurable Y₁ ∧ Measurable Yhat₁ ∧
        Measurable (X₁ 0) ∧ Measurable (Y₁s 0) ∧ Measurable (Yhat₁s 0) ∧
        Measurable (X₀ 0) ∧ Measurable (Yhat₀s 0) ∧
        0 < eMin ∧ eMax < 1 ∧ (∀ x, eMin ≤ e x ∧ e x ≤ eMax) ∧
        0 < αLevel ∧ αLevel < 1 ∧ 0 < δ ∧ δ < 1 ∧
        (∀ lam ∈ Λ, lam ∈ Set.Icc (0 : ℝ) 1) ∧
        (0 : ℝ) ∈ Λ ∧ (∀ lam ∈ Λ, 0 ≤ prior lam) ∧ 0 < prior 0 ∧ ∑ lam ∈ Λ, prior lam = 1 ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ =ᵐ[μ] e ∘ X ∧
        IsUnconfounded A Y₀ Y₁ (MeasurableSpace.comap X inferInstance) hX.comap_le μ ∧
        CondIndep (MeasurableSpace.comap X inferInstance)
          (MeasurableSpace.comap A inferInstance)
          (MeasurableSpace.comap Yhat₁ inferInstance) hX.comap_le μ ∧
        (∀ i, Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
          Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true})) ∧
        (∀ j, Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
          Measure.map (fun ω ↦ (X ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = false})) ∧
        iIndepFun (calibrationGroup (rfl : 1 = groupSize 1 1) X₁ Y₁s Yhat₁s X₀ Yhat₀s) P ∧
        P.real {ω' | 1 - αLevel ≤
          μ.real {ω | Y₁ ω ∈ spcciInterval qLo qHi
            (spcciPPWidening (rfl : 1 = groupSize 1 1)
              (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
              (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
              (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
              (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
              Λ prior 1 δ αLevel) (X ω)}} < 1 - δ := by
  let X : ErratumSpaceE → Bool := Prod.fst
  let A : ErratumSpaceE → Bool := Prod.snd
  let Y₀ : ErratumSpaceE → ℝ := fun _ ↦ 0
  let Y₁ : ErratumSpaceE → ℝ := fun ω ↦ if ω.1 then 0 else 2
  let Yhat₁ : ErratumSpaceE → ℝ := fun _ ↦ 0
  let qLo : Bool → ℝ := fun _ ↦ 0
  let qHi : Bool → ℝ := fun _ ↦ 0
  let e : Bool → ℝ := fun b ↦ if b then 4 / 5 else 1 / 95
  let μ₁ : Measure ErratumSpaceE :=
    (erratumMeasureE {ω | A ω = true})⁻¹ • erratumMeasureE.restrict {ω | A ω = true}
  let μ₀ : Measure ErratumSpaceE :=
    (erratumMeasureE {ω | A ω = false})⁻¹ • erratumMeasureE.restrict {ω | A ω = false}
  have hprob₁ : IsProbabilityMeasure μ₁ := by
    constructor; rw [smul_apply, Measure.restrict_apply_univ, erratumMeasureE_A_true, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) ENNReal.coe_ne_top
  have hprob₀ : IsProbabilityMeasure μ₀ := by
    constructor; rw [smul_apply, Measure.restrict_apply_univ, erratumMeasureE_A_false, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) ENNReal.coe_ne_top
  let Pcal : Measure (ErratumSpaceE × ErratumSpaceE) := μ₁.prod μ₀
  let hr : 1 = groupSize 1 1 := rfl
  let X₁ : Fin 1 → ErratumSpaceE × ErratumSpaceE → Bool := fun _ cal ↦ X cal.1
  let Y₁s : Fin 1 → ErratumSpaceE × ErratumSpaceE → ℝ := fun _ cal ↦ Y₁ cal.1
  let Yhat₁s : Fin 1 → ErratumSpaceE × ErratumSpaceE → ℝ := fun _ cal ↦ Yhat₁ cal.1
  let X₀ : Fin 1 → ErratumSpaceE × ErratumSpaceE → Bool := fun _ cal ↦ X cal.2
  let Yhat₀s : Fin 1 → ErratumSpaceE × ErratumSpaceE → ℝ := fun _ cal ↦ Yhat₁ cal.2
  have hY₁_meas : Measurable Y₁ := Measurable.of_discrete
  have hlaw₁ : ∀ i : Fin 1,
      Measure.map (fun cal ↦ (X₁ i cal, Y₁s i cal, Yhat₁s i cal)) Pcal =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
          (ProbabilityTheory.cond erratumMeasureE {ω | A ω = true}) := fun _ ↦ by
    rw [show (fun cal ↦ (X₁ 0 cal, Y₁s 0 cal, Yhat₁s 0 cal)) =
      (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_fst.prodMk (hY₁_meas.prodMk measurable_const)) measurable_fst]
    simp [Pcal, Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  have hlaw₀ : ∀ j : Fin 1,
      Measure.map (fun cal ↦ (X₀ j cal, Yhat₀s j cal)) Pcal =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond erratumMeasureE {ω | A ω = false}) := fun _ ↦ by
    rw [show (fun cal ↦ (X₀ 0 cal, Yhat₀s 0 cal)) =
      (fun ω ↦ (X ω, Yhat₁ ω)) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_fst.prodMk measurable_const) measurable_snd]
    simp [Pcal, Measure.map_snd_prod, measure_univ, one_smul]
    rfl
  let Λ : Finset ℝ := {0, 1}
  let prior : ℝ → ℝ := fun _ ↦ 1 / 2
  have hΛ : ∀ lam ∈ Λ, lam ∈ Set.Icc (0 : ℝ) 1 := fun lam hlam ↦ by
    simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hlam
    rcases hlam with rfl | rfl <;> norm_num
  have hprior_sum : ∑ lam ∈ Λ, prior lam = 1 := by
    simp only [Λ, Finset.sum_pair zero_ne_one, prior]
    norm_num
  let p₁ : ℝ := erratumMeasureE.real {ω | A ω = true}
  let p₀ : ℝ := erratumMeasureE.real {ω | A ω = false}
  let ηPPRaw : ErratumSpaceE × ErratumSpaceE → ℝ := fun cal ↦
    spcciPPWidening hr (fun i' ↦ X₁ i' cal) (fun i' ↦ Y₁s i' cal)
      (fun i' ↦ Yhat₁s i' cal) (fun j' ↦ X₀ j' cal) (fun j' ↦ Yhat₀s j' cal) qLo qHi
      (fun i' ↦ treatedWeight p₁ e (X₁ i' cal)) (fun j' ↦ controlWeight p₀ e (X₀ j' cal))
      Λ prior 1 (1 / 4) (9 / 10)
  have hη_zero : ∀ cal : ErratumSpaceE × ErratumSpaceE, X cal.1 = true → ηPPRaw cal = 0 := by
    intro cal hX1
    have hY1 : Y₁ cal.1 = 0 := by
      dsimp only [Y₁]; dsimp only [X] at hX1; simp [hX1]
    have h0in : ∀ b : Bool, (0 : ℝ) ∈ spcciInterval qLo qHi 0 b := fun b ↦ by simp [qLo, qHi]
    have hmem0 : (0 : ℝ) ∈ {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η,
        1 / (1 / 4 : ℝ) ≤ spcciMixtureProcess hr
          (fun i' ↦ X₁ i' cal) (fun i' ↦ Y₁s i' cal) (fun i' ↦ Yhat₁s i' cal)
          (fun j' ↦ X₀ j' cal) (fun j' ↦ Yhat₀s j' cal) qLo qHi
          (fun i' ↦ treatedWeight p₁ e (X₁ i' cal)) (fun j' ↦ controlWeight p₀ e (X₀ j' cal))
          Λ prior 1 (1 / 4) (9 / 10) η' 1} := by
      refine ⟨le_rfl, fun η' hη' ↦ ?_⟩
      have hloss0 : ∀ lam : ℝ, weightedDebiasedLossEst hr
          (fun i' ↦ X₁ i' cal) (fun i' ↦ Y₁s i' cal) (fun i' ↦ Yhat₁s i' cal)
          (fun j' ↦ X₀ j' cal) (fun j' ↦ Yhat₀s j' cal) qLo qHi
          (fun i' ↦ treatedWeight p₁ e (X₁ i' cal)) (fun j' ↦ controlWeight p₀ e (X₀ j' cal))
          lam η' = 0 := fun lam ↦ by
        have hm1 : miscoverageLoss qLo qHi η' (X cal.1) 0 = 0 :=
          miscoverageLoss_eq_zero_iff.mpr (spcciInterval_mono qLo qHi _ hη' (h0in _))
        have hm2 : miscoverageLoss qLo qHi η' (X cal.2) 0 = 0 :=
          miscoverageLoss_eq_zero_iff.mpr (spcciInterval_mono qLo qHi _ hη' (h0in _))
        rw [weightedDebiasedLossEst_def]
        simp [weightedGroupDebiasedLoss_def, X₁, Y₁s, Yhat₁s, X₀, Yhat₀s, Yhat₁, hY1, hm1, hm2]
      have hexp_ge : ∀ lam : ℝ, 1 / (1 / 4 : ℝ) ≤ spcciExpProcess hr
          (fun i' ↦ X₁ i' cal) (fun i' ↦ Y₁s i' cal) (fun i' ↦ Yhat₁s i' cal)
          (fun j' ↦ X₀ j' cal) (fun j' ↦ Yhat₀s j' cal) qLo qHi
          (fun i' ↦ treatedWeight p₁ e (X₁ i' cal)) (fun j' ↦ controlWeight p₀ e (X₀ j' cal))
          1 (1 / 4) (9 / 10) lam η' 1 := fun lam ↦ by
        rw [spcciExpProcess_ge_one_div_iff hr _ _ _ _ _ _ _ _ _ one_pos one_pos (by norm_num)
          (by norm_num), hloss0 lam, zero_add]
        exact hoeffdingRadius_one_one_quarter_leE
      rw [spcciMixtureProcess_def]
      calc 1 / (1 / 4 : ℝ)
          = ∑ lam ∈ Λ, prior lam * (1 / (1 / 4 : ℝ)) := by
            rw [← Finset.sum_mul, hprior_sum, one_mul]
        _ ≤ ∑ lam ∈ Λ, prior lam * spcciExpProcess hr
              (fun i' ↦ X₁ i' cal) (fun i' ↦ Y₁s i' cal) (fun i' ↦ Yhat₁s i' cal)
              (fun j' ↦ X₀ j' cal) (fun j' ↦ Yhat₀s j' cal) qLo qHi
              (fun i' ↦ treatedWeight p₁ e (X₁ i' cal)) (fun j' ↦ controlWeight p₀ e (X₀ j' cal))
              1 (1 / 4) (9 / 10) lam η' 1 :=
            Finset.sum_le_sum fun lam _ ↦ mul_le_mul_of_nonneg_left (hexp_ge lam) (by norm_num)
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem0) (le_csInf ⟨0, hmem0⟩ fun _ h ↦ h.1)
  have hcov_zero_μ : erratumMeasureE.real {ω | Y₁ ω ∈ spcciInterval qLo qHi 0 (X ω)} = 1 / 20 := by
    have hset : {ω : ErratumSpaceE | Y₁ ω ∈ spcciInterval qLo qHi 0 (X ω)} = {ω | X ω = true} := by
      ext ⟨b₁, b₂⟩; cases b₁ <;> simp [Y₁, X, qLo, qHi]
    rw [hset, ← integral_indicator_one MeasurableSet.of_discrete, integral_erratumMeasureE]
    simp [X]; norm_num
  have hP_false : Pcal.real {cal : ErratumSpaceE × ErratumSpaceE | X cal.1 = false} = 1 / 5 := by
    have hprod : {cal : ErratumSpaceE × ErratumSpaceE | X cal.1 = false} =
        {ω : ErratumSpaceE | X ω = false} ×ˢ (Set.univ : Set ErratumSpaceE) := by
      ext ⟨ω₁, ω₂⟩; simp
    have hμ₁_false : μ₁ {ω | X ω = false} = ((1 / 5 : ℝ≥0) : ℝ≥0∞) := by
      have hinter : {ω : ErratumSpaceE | X ω = false} ∩ {ω | A ω = true} = {(false, true)} := by
        ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [X, A]
      rw [smul_apply, Measure.restrict_apply MeasurableSet.of_discrete, hinter,
        erratumMeasureE_A_true, erratumMeasureE, weightedFiniteMeasureE_singleton, smul_eq_mul,
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
      congr 1; simp [erratumWeightE]; norm_num
    rw [measureReal_def, hprod, Measure.prod_prod, hμ₁_false, measure_univ, mul_one,
      ENNReal.coe_toReal]
    norm_num
  refine ⟨ErratumSpaceE, inferInstance, inferInstance, erratumMeasureE, inferInstance,
    ErratumSpaceE × ErratumSpaceE, inferInstance, Pcal, inferInstance,
    X, A, Y₀, Y₁, Yhat₁, qLo, qHi, e, 1 / 95, 4 / 5, 9 / 10, 1 / 4,
    X₁, Y₁s, Yhat₁s, X₀, Yhat₀s, Λ, prior, measurable_fst,
    measurable_snd, measurable_const, hY₁_meas, measurable_const,
    measurable_fst.comp measurable_fst, hY₁_meas.comp measurable_fst, measurable_const,
    measurable_fst.comp measurable_snd, measurable_const,
    by norm_num, by norm_num, fun b ↦ by cases b <;> simp [e] <;> norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hΛ, by simp [Λ], fun _ _ ↦ by norm_num, by simp [prior], hprior_sum,
    erratumMeasureE_prop, erratumMeasureE_unconfounded, erratumMeasureE_ci_yhat,
    hlaw₁, hlaw₀, iIndepFun_fin_oneE _, ?_⟩
  have hsub : {cal : ErratumSpaceE × ErratumSpaceE |
      1 - (9 / 10 : ℝ) ≤
        erratumMeasureE.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηPPRaw cal) (X ω)}} ⊆
      {cal | X cal.1 = false} := by
    intro cal hcov; simp only [Set.mem_ofPred_eq] at hcov ⊢; by_contra hnot
    have htrue : X cal.1 = true := by revert hnot; cases X cal.1 <;> simp
    rw [hη_zero cal htrue, hcov_zero_μ] at hcov; norm_num at hcov
  have hle : Pcal.real {cal | 1 - (9 / 10 : ℝ) ≤
      erratumMeasureE.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηPPRaw cal) (X ω)}} ≤ 1 / 5 :=
    (measureReal_mono hsub).trans_eq hP_false
  linarith

private abbrev IndexTypoSpace : Type := Bool × Bool × Bool

private noncomputable def indexTypoMeasure : Measure IndexTypoSpace :=
  unifBoolE.prod (unifBoolE.prod unifBoolE)

private instance instIsProbabilityMeasureIndexTypo :
    IsProbabilityMeasure indexTypoMeasure := by
  dsimp only [indexTypoMeasure]; infer_instance

/-- Counterexample showing that the literal index $i$ in the product factor of Appendix E,
Eq. (30) (`spcciExpProcessLiteral`, instead of the sequential index $t$) violates
`IsTestSupermartingale` under $H_{0,\eta}$ even when the Hoeffding range scale $C$ is restored. -/
theorem erratum_spcciExpProcessLiteral_not_testSupermartingale :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (_ : IsProbabilityMeasure P)
      (X : Ω → Unit) (A : Ω → Bool) (Y₀ Y₁ Yhat₁ : Ω → ℝ) (qLo qHi e : Unit → ℝ)
      (eMin eMax αLevel δ : ℝ)
      (X₁ : Fin 2 → Ω' → Unit) (Y₁s Yhat₁s : Fin 2 → Ω' → ℝ)
      (X₀ : Fin 2 → Ω' → Unit) (Yhat₀s : Fin 2 → Ω' → ℝ),
      ∃ (hX : Measurable X) (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
        (hYhat₁s : ∀ i, Measurable (Yhat₁s i)) (hX₀ : ∀ j, Measurable (X₀ j))
        (hYhat₀s : ∀ j, Measurable (Yhat₀s j)),
        Measurable A ∧ Measurable Y₀ ∧ Measurable Y₁ ∧ Measurable Yhat₁ ∧
        0 < eMin ∧ eMax < 1 ∧ (∀ x, eMin ≤ e x ∧ e x ≤ eMax) ∧
        0 < αLevel ∧ αLevel < 1 ∧ 0 < δ ∧ δ < 1 ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ =ᵐ[μ] e ∘ X ∧
        IsUnconfounded A Y₀ Y₁ (MeasurableSpace.comap X inferInstance) hX.comap_le μ ∧
        CondIndep (MeasurableSpace.comap X inferInstance)
          (MeasurableSpace.comap A inferInstance)
          (MeasurableSpace.comap Yhat₁ inferInstance) hX.comap_le μ ∧
        (∀ i, Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
          Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true})) ∧
        (∀ j, Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
          Measure.map (fun ω ↦ (X ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = false})) ∧
        iIndepFun (calibrationGroup (rfl : 1 = groupSize 2 2) X₁ Y₁s Yhat₁s X₀ Yhat₀s) P ∧
        αLevel ≤ expectedMiscoverageLoss μ X Y₁ qLo qHi 0 ∧
        ¬ IsTestSupermartingale
          (fun k ω' ↦ spcciExpProcessLiteral (rfl : 1 = groupSize 2 2)
            (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
            (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
            (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
            (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω'))
            (hoeffdingRangeConst eMin eMax) δ αLevel 1 0 k)
          (calibrationGroupFiltration (rfl : 1 = groupSize 2 2)
            X₁ Y₁s Yhat₁s X₀ Yhat₀s hX₁ hY₁s hYhat₁s hX₀ hYhat₀s) P := by
  let X : IndexTypoSpace → Unit := fun _ ↦ ()
  let A : IndexTypoSpace → Bool := Prod.fst
  let Y₀ : IndexTypoSpace → ℝ := fun _ ↦ 0
  let Y₁ : IndexTypoSpace → ℝ := fun ω ↦ if ω.2.1 then 2 else 0
  let Yhat₁ : IndexTypoSpace → ℝ := fun ω ↦ if ω.2.2 then 2 else 0
  let qLo : Unit → ℝ := fun _ ↦ 0
  let qHi : Unit → ℝ := fun _ ↦ 0
  let e : Unit → ℝ := fun _ ↦ 1 / 2
  have hX : Measurable X := measurable_const
  have hA : Measurable A := measurable_fst
  have hY₁_meas : Measurable Y₁ := Measurable.of_discrete
  have hYhat₁_meas : Measurable Yhat₁ := Measurable.of_discrete
  have hμA1 : indexTypoMeasure {ω | A ω = true} = (1 / 2 : ℝ≥0∞) := by
    have hset : {ω : IndexTypoSpace | A ω = true} = {true} ×ˢ (Set.univ : Set (Bool × Bool)) := by
      ext ⟨a, b, c⟩; simp [A]
    rw [indexTypoMeasure, hset, Measure.prod_prod, unifBoolE_singleton true, measure_univ, mul_one]
  have hμA0 : indexTypoMeasure {ω | A ω = false} = (1 / 2 : ℝ≥0∞) := by
    have hset : {ω : IndexTypoSpace | A ω = false} = {false} ×ˢ (Set.univ : Set (Bool × Bool)) := by
      ext ⟨a, b, c⟩; simp [A]
    rw [indexTypoMeasure, hset, Measure.prod_prod, unifBoolE_singleton false, measure_univ, mul_one]
  let μ₁ : Measure IndexTypoSpace :=
    (indexTypoMeasure {ω | A ω = true})⁻¹ • indexTypoMeasure.restrict {ω | A ω = true}
  let μ₀ : Measure IndexTypoSpace :=
    (indexTypoMeasure {ω | A ω = false})⁻¹ • indexTypoMeasure.restrict {ω | A ω = false}
  have hprob₁ : IsProbabilityMeasure μ₁ := by
    constructor; rw [smul_apply, Measure.restrict_apply_univ, hμA1, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  have hprob₀ : IsProbabilityMeasure μ₀ := by
    constructor; rw [smul_apply, Measure.restrict_apply_univ, hμA0, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  let Pidx : Measure (Fin 2 → IndexTypoSpace × IndexTypoSpace) := Measure.pi (fun _ ↦ μ₁.prod μ₀)
  have hprop : propensityScore A (MeasurableSpace.comap X inferInstance)
      indexTypoMeasure =ᵐ[indexTypoMeasure] e ∘ X := by
    have hmX : MeasurableSpace.comap X inferInstance = ⊥ := by
      refine le_bot_iff.mp fun s ⟨t, _, hs⟩ ↦ ?_
      rw [← hs]; by_cases h : () ∈ t
      · rw [show X ⁻¹' t = Set.univ from by ext; simp [X, h]]; exact @MeasurableSet.univ _ ⊥
      · rw [show X ⁻¹' t = ∅ from by ext; simp [X, h]]; exact @MeasurableSet.empty _ ⊥
    have hmX_le : MeasurableSpace.comap X inferInstance ≤
        MeasurableSpace.comap (Prod.snd : Bool × Bool × Bool → Bool × Bool) inferInstance := by
      rw [hmX]; exact bot_le
    rw [propensityScore_def]
    exact (condExp_fst_true_of_le_comap_snd hmX_le).trans
      (Eventually.of_forall fun _ ↦ by simp [e])
  have hUnc : IsUnconfounded A Y₀ Y₁ (MeasurableSpace.comap X inferInstance)
      hX.comap_le indexTypoMeasure := by
    refine isUnconfounded_iff.mpr ?_
    let Z : Bool × Bool → ℝ × ℝ := fun bc ↦ (0, if bc.1 then 2 else 0)
    have hZ : Measurable Z := measurable_const.prodMk Measurable.of_discrete
    exact condIndep_const_X_of_prod ⟨(), fun _ ↦ rfl⟩ hZ
  have hCI_yhat : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap Yhat₁ inferInstance) hX.comap_le indexTypoMeasure := by
    let Z : Bool × Bool → ℝ := fun bc ↦ if bc.2 then 2 else 0
    have hZ : Measurable Z := Measurable.of_discrete
    exact condIndep_const_X_of_prod ⟨(), fun _ ↦ rfl⟩ hZ
  let hr : 1 = groupSize 2 2 := rfl
  let X₁ : Fin 2 → (Fin 2 → IndexTypoSpace × IndexTypoSpace) → Unit := fun _ _ ↦ ()
  let Y₁s : Fin 2 → (Fin 2 → IndexTypoSpace × IndexTypoSpace) → ℝ := fun i ω' ↦ Y₁ (ω' i).1
  let Yhat₁s : Fin 2 → (Fin 2 → IndexTypoSpace × IndexTypoSpace) → ℝ :=
    fun i ω' ↦ Yhat₁ (ω' i).1
  let X₀ : Fin 2 → (Fin 2 → IndexTypoSpace × IndexTypoSpace) → Unit := fun _ _ ↦ ()
  let Yhat₀s : Fin 2 → (Fin 2 → IndexTypoSpace × IndexTypoSpace) → ℝ :=
    fun j ω' ↦ Yhat₁ (ω' j).2
  have hX₁ : ∀ i, Measurable (X₁ i) := fun _ ↦ measurable_const
  have hY₁s : ∀ i, Measurable (Y₁s i) := fun i ↦
    (hY₁_meas.comp measurable_fst).comp (measurable_pi_apply i)
  have hYhat₁s : ∀ i, Measurable (Yhat₁s i) := fun i ↦
    (hYhat₁_meas.comp measurable_fst).comp (measurable_pi_apply i)
  have hX₀ : ∀ j, Measurable (X₀ j) := fun _ ↦ measurable_const
  have hYhat₀s : ∀ j, Measurable (Yhat₀s j) := fun j ↦
    (hYhat₁_meas.comp measurable_snd).comp (measurable_pi_apply j)
  have heval_map : ∀ i : Fin 2, Measure.map (fun ω' : Fin 2 → IndexTypoSpace × IndexTypoSpace ↦
      ω' i) Pidx = μ₁.prod μ₀ := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ₁.prod μ₀) i).map_eq
  have hlaw₁ : ∀ i : Fin 2,
      Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) Pidx =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
          (ProbabilityTheory.cond indexTypoMeasure {ω | A ω = true}) := fun i ↦ by
    have hcomp : (fun ω' : Fin 2 → IndexTypoSpace × IndexTypoSpace ↦
        (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) =
        ((fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) ∘ Prod.fst) ∘ (fun ω' ↦ ω' i) := rfl
    rw [hcomp, ← Measure.map_map ((hX.prodMk (hY₁_meas.prodMk hYhat₁_meas)).comp measurable_fst)
      (measurable_pi_apply i), heval_map i]
    have hfst : Measure.map ((fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) ∘ Prod.fst) (μ₁.prod μ₀) =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (Measure.map Prod.fst (μ₁.prod μ₀)) := by
      rw [Measure.map_map (hX.prodMk (hY₁_meas.prodMk hYhat₁_meas)) measurable_fst]
    rw [hfst, Measure.map_fst_prod]; simp only [measure_univ, one_smul]; rfl
  have hlaw₀ : ∀ j : Fin 2,
      Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) Pidx =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond indexTypoMeasure {ω | A ω = false}) := fun j ↦ by
    have hcomp : (fun ω' : Fin 2 → IndexTypoSpace × IndexTypoSpace ↦ (X₀ j ω', Yhat₀s j ω')) =
        ((fun ω ↦ (X ω, Yhat₁ ω)) ∘ Prod.snd) ∘ (fun ω' ↦ ω' j) := rfl
    rw [hcomp, ← Measure.map_map ((hX.prodMk hYhat₁_meas).comp measurable_snd)
      (measurable_pi_apply j), heval_map j]
    have hsnd : Measure.map ((fun ω ↦ (X ω, Yhat₁ ω)) ∘ Prod.snd) (μ₁.prod μ₀) =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω)) (Measure.map Prod.snd (μ₁.prod μ₀)) := by
      rw [Measure.map_map (hX.prodMk hYhat₁_meas) measurable_snd]
    rw [hsnd, Measure.map_snd_prod]; simp only [measure_univ, one_smul]; rfl
  have hind : iIndepFun (calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s) Pidx := by
    have hpi : iIndepFun (fun i (ω' : Fin 2 → IndexTypoSpace × IndexTypoSpace) ↦ ω' i) Pidx :=
      iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    let g : (IndexTypoSpace × IndexTypoSpace) → (Unit × ℝ × ℝ) × (Fin 1 → Unit × ℝ) :=
      fun p ↦ ((X p.1, Y₁ p.1, Yhat₁ p.1), fun _ ↦ (X p.2, Yhat₁ p.2))
    have hg : Measurable g :=
      (hX.prodMk (hY₁_meas.prodMk hYhat₁_meas)).comp measurable_fst |>.prodMk
        (Measurable.of_eval fun _ ↦ (hX.prodMk hYhat₁_meas).comp measurable_snd)
    have hgm : ∀ (i : Fin 2) (k : Fin 1), groupMember hr i k = i := fun i k ↦
      groupMember_eq_of_one hr rfl i k
    have hcg : calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s = fun i ω' ↦ g (ω' i) := by
      funext i ω'
      simp only [calibrationGroup_def, g, X₁, Y₁s, Yhat₁s, X₀, Yhat₀s, hgm]
    exact hcg ▸ hpi.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hL0 : expectedMiscoverageLoss indexTypoMeasure X Y₁ qLo qHi 0 = 1 / 2 := by
    rw [expectedMiscoverageLoss_eq_measureReal MeasurableSet.of_discrete]
    have hset : {ω : IndexTypoSpace | Y₁ ω ∉ spcciInterval qLo qHi 0 (X ω)} =
        (Set.univ : Set Bool) ×ˢ ({true} ×ˢ (Set.univ : Set Bool)) := by
      ext ⟨a, b, c⟩; cases b <;> simp [Y₁, X, qLo, qHi]
    rw [hset, measureReal_def, indexTypoMeasure, Measure.prod_prod, Measure.prod_prod,
      measure_univ, unifBoolE_singleton true]
    norm_num
  let p₁ : ℝ := indexTypoMeasure.real {ω | A ω = true}
  let p₀ : ℝ := indexTypoMeasure.real {ω | A ω = false}
  have hp₁ : p₁ = 1 / 2 := by
    dsimp only [p₁]; rw [measureReal_def, hμA1]; simp
  have hp₀ : p₀ = 1 / 2 := by
    dsimp only [p₀]; rw [measureReal_def, hμA0]; simp
  let C : ℝ := hoeffdingRangeConst (1 / 2) (1 / 2)
  have hC_eq : C = 6 := by simp [C, hoeffdingRangeConst_def]; norm_num
  let M : ℕ → (Fin 2 → IndexTypoSpace × IndexTypoSpace) → ℝ := fun k ω' ↦
    spcciExpProcessLiteral hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
      C (3 / 4) (1 / 2) 1 0 k
  let ℱ := calibrationGroupFiltration hr X₁ Y₁s Yhat₁s X₀ Yhat₀s
    hX₁ hY₁s hYhat₁s hX₀ hYhat₀s
  refine ⟨IndexTypoSpace, inferInstance, inferInstance, indexTypoMeasure, inferInstance,
    Fin 2 → IndexTypoSpace × IndexTypoSpace, inferInstance, Pidx, inferInstance,
    X, A, Y₀, Y₁, Yhat₁, qLo, qHi, e, 1 / 2, 1 / 2, 1 / 2, 3 / 4,
    X₁, Y₁s, Yhat₁s, X₀, Yhat₀s, hX, hX₁, hY₁s, hYhat₁s, hX₀, hYhat₀s,
    hA, measurable_const, hY₁_meas, hYhat₁_meas,
    by norm_num, by norm_num, fun _ ↦ by simp [e],
    by norm_num, by norm_num, by norm_num, by norm_num,
    hprop, hUnc, hCI_yhat, hlaw₁, hlaw₀, hind, by linarith, ?_⟩
  intro htsm
  let s : Set (Fin 2 → IndexTypoSpace × IndexTypoSpace) :=
    {ω' | Y₁s 0 ω' = 2 ∧ Yhat₁s 0 ω' = 0 ∧ Yhat₀s 0 ω' = 2}
  have hs_meas : MeasurableSet[ℱ 1] s := by
    have hs_eq : s = (calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s 0) ⁻¹'
        {u | u.1.2.1 = 2 ∧ u.1.2.2 = 0 ∧ (u.2 0).2 = 2} := by
      ext ω'
      rw [Set.mem_preimage, calibrationGroup_def]
      simp_rw [groupMember_eq_of_one hr rfl 0]
      simp [s, Y₁s, Yhat₁s, Yhat₀s]
    have hms : MeasurableSet
        ({u : (Unit × ℝ × ℝ) × (Fin 1 → Unit × ℝ) | u.1.2.1 = 2 ∧ u.1.2.2 = 0 ∧ (u.2 0).2 = 2}) :=
      (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_fst))
        measurable_const).inter
      ((measurableSet_eq_fun (measurable_snd.comp (measurable_snd.comp measurable_fst))
        measurable_const).inter
      (measurableSet_eq_fun (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))
        measurable_const))
    have hle : MeasurableSpace.comap (calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s 0) inferInstance ≤
        ℱ 1 := by
      dsimp [ℱ]
      rw [calibrationGroupFiltration_apply]
      exact le_iSup₂_of_le (0 : Fin 2) (by norm_num : ((0 : Fin 2) : ℕ) < 1) le_rfl
    rw [hs_eq]
    exact hle _ ⟨_, hms, rfl⟩
  have hsuper := htsm.supermartingale.setIntegral_le (i := 1) (j := 2) (by norm_num) hs_meas
  let tTilt : ℝ := Real.sqrt (8 * Real.log (1 / (3 / 4 : ℝ)) / ((2 : ℝ) * C ^ 2))
  have hloss_eval : ∀ (i : Fin 2) ω',
      weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω')
        (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω')
        (fun j' ↦ Yhat₀s j' ω') qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω'))
        (fun j' ↦ controlWeight p₀ e (X₀ j' ω')) 1 0 i =
      miscoverageLoss qLo qHi 0 () (Yhat₀s i ω') -
        (miscoverageLoss qLo qHi 0 () (Yhat₁s i ω') -
          miscoverageLoss qLo qHi 0 () (Y₁s i ω')) := fun i ω' ↦ by
    have hw1 : treatedWeight p₁ e (X₁ i ω') = 1 := by
      simp [treatedWeight_def, hp₁, e]
    have hw0 : controlWeight p₀ e (X₀ (groupMember hr i 0) ω') = 1 := by
      simp [controlWeight_def, hp₀, e]; norm_num
    have hgm0 : groupMember hr i 0 = i := groupMember_eq_of_one hr rfl i 0
    rw [weightedGroupDebiasedLoss_def, Fin.sum_univ_one]
    simp [hw1, hw0, hgm0]
  have hM1_on : ∀ ω' ∈ s, M 1 ω' =
      Real.exp (-(3 / 2 : ℝ) * tTilt - Real.log (1 / (3 / 4 : ℝ)) / 2) := fun ω' hω' ↦ by
    have hl0 : weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω')
        (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω')
        (fun j' ↦ Yhat₀s j' ω') qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω'))
        (fun j' ↦ controlWeight p₀ e (X₀ j' ω')) 1 0 0 = 2 := by
      rw [hloss_eval 0 ω']
      have h1 : miscoverageLoss qLo qHi 0 () (Yhat₀s 0 ω') = 1 := by
        rw [miscoverageLoss_eq_one_iff, mem_spcciInterval_iff, hω'.2.2]; simp [qHi]
      have h2 : miscoverageLoss qLo qHi 0 () (Yhat₁s 0 ω') = 0 := by
        rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff, hω'.2.1]; simp [qLo, qHi]
      have h3 : miscoverageLoss qLo qHi 0 () (Y₁s 0 ω') = 1 := by
        rw [miscoverageLoss_eq_one_iff, mem_spcciInterval_iff, hω'.1]; simp [qHi]
      rw [h1, h2, h3]; norm_num
    dsimp only [M, spcciExpProcessLiteral]
    split_ifs; swap; · omega
    have hidx0 : (⟨1 - 1, (by norm_num : 1 - 1 < 2)⟩ : Fin 2) = 0 := rfl
    rw [hidx0, hl0]
    congr 1; dsimp [tTilt]; push_cast; ring
  have hPs : Pidx.real s = 1 / 8 := by
    have hpre : s = (fun ω' : Fin 2 → IndexTypoSpace × IndexTypoSpace ↦ ω' 0) ⁻¹'
        {p | Y₁ p.1 = 2 ∧ Yhat₁ p.1 = 0 ∧ Yhat₁ p.2 = 2} := rfl
    rw [hpre, measureReal_def,
      ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, heval_map 0]
    have hprod : {p : IndexTypoSpace × IndexTypoSpace |
        Y₁ p.1 = 2 ∧ Yhat₁ p.1 = 0 ∧ Yhat₁ p.2 = 2} =
        {ω : IndexTypoSpace | Y₁ ω = 2 ∧ Yhat₁ ω = 0} ×ˢ {ω : IndexTypoSpace | Yhat₁ ω = 2} := by
      ext p; simp [and_assoc]
    rw [hprod, Measure.prod_prod]
    have h1 : μ₁ {ω | Y₁ ω = 2 ∧ Yhat₁ ω = 0} = (1 / 4 : ℝ≥0∞) := by
      have hinter : {ω : IndexTypoSpace | Y₁ ω = 2 ∧ Yhat₁ ω = 0} ∩ {ω | A ω = true} =
          {true} ×ˢ ({true} ×ˢ {false}) := by
        ext ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [A, Y₁, Yhat₁]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.of_discrete, hinter, hμA1,
        indexTypoMeasure, Measure.prod_prod, Measure.prod_prod,
        unifBoolE_singleton true, unifBoolE_singleton false,
        ← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top]) (by simp)]
      simp; norm_num
    have h2 : μ₀ {ω | Yhat₁ ω = 2} = (1 / 2 : ℝ≥0∞) := by
      have hinter : {ω : IndexTypoSpace | Yhat₁ ω = 2} ∩ {ω | A ω = false} =
          {false} ×ˢ ((Set.univ : Set Bool) ×ˢ {true}) := by
        ext ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [A, Yhat₁]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.of_discrete, hinter, hμA0,
        indexTypoMeasure, Measure.prod_prod, Measure.prod_prod,
        unifBoolE_singleton false, unifBoolE_singleton true, measure_univ,
        ← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top]) (by simp)]
      simp
    rw [h1, h2]; norm_num
  have hM2_indep : IndepFun (s.indicator (fun _ ↦ (1 : ℝ))) (M 2) Pidx := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hind01 := hind.indepFun h01
    let f1 : (Unit × ℝ × ℝ) × (Fin 1 → Unit × ℝ) → ℝ :=
      fun u ↦ if u.1.2.1 = 2 ∧ u.1.2.2 = 0 ∧ (u.2 0).2 = 2 then 1 else 0
    let f2 : (Unit × ℝ × ℝ) × (Fin 1 → Unit × ℝ) → ℝ := fun u ↦
      Real.exp (2 * tTilt * (1 / 2 -
        (miscoverageLoss qLo qHi 0 () (u.2 0).2 -
          (miscoverageLoss qLo qHi 0 () u.1.2.2 - miscoverageLoss qLo qHi 0 () u.1.2.1))) -
        Real.log (1 / (3 / 4 : ℝ)))
    have hf1 : Measurable f1 := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_fst))
        measurable_const).inter
        ((measurableSet_eq_fun (measurable_snd.comp (measurable_snd.comp measurable_fst))
          measurable_const).inter
        (measurableSet_eq_fun (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))
          measurable_const))
    have hf2 : Measurable f2 := by
      have hm_loss : ∀ g : (Unit × ℝ × ℝ) × (Fin 1 → Unit × ℝ) → ℝ, Measurable g →
          Measurable (fun u ↦ miscoverageLoss qLo qHi 0 () (g u)) := fun g hg ↦
        (measurable_miscoverageLoss measurable_const measurable_const 0).comp
          (measurable_const.prodMk hg)
      refine Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_const.sub ?_)).sub measurable_const)
      exact (hm_loss _ (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))).sub
        ((hm_loss _ (measurable_snd.comp (measurable_snd.comp measurable_fst))).sub
          (hm_loss _ (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    have hcomp1 : s.indicator (fun _ ↦ (1 : ℝ)) =
        f1 ∘ calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s 0 := by
      ext ω'
      rw [Function.comp_apply, calibrationGroup_def]
      simp_rw [groupMember_eq_of_one hr rfl 0]
      simp [f1, s, Set.indicator_apply, Y₁s, Yhat₁s, Yhat₀s]
    have hcomp2 : M 2 =
        f2 ∘ calibrationGroup hr X₁ Y₁s Yhat₁s X₀ Yhat₀s 1 := by
      ext ω'
      dsimp only [M, spcciExpProcessLiteral, f2, Function.comp_apply]
      split_ifs; swap; · omega
      rw [show (⟨2 - 1, (by norm_num : 2 - 1 < 2)⟩ : Fin 2) = 1 from rfl, hloss_eval 1 ω']
      have hgm1 : groupMember hr 1 0 = 1 := groupMember_eq_of_one hr rfl 1 0
      congr 1
      simp only [calibrationGroup_def, hgm1, Y₁s, Yhat₁s, Yhat₀s, tTilt]
      push_cast; ring
    rw [hcomp1, hcomp2]
    exact hind01.comp hf1 hf2
  have hM2_int_ge : (3 / 4 : ℝ) ≤ ∫ ω', M 2 ω' ∂Pidx := by
    let g2 : IndexTypoSpace × IndexTypoSpace → ℝ := fun p ↦
      Real.exp (2 * tTilt * (1 / 2 -
        (miscoverageLoss qLo qHi 0 () (Yhat₁ p.2) -
          (miscoverageLoss qLo qHi 0 () (Yhat₁ p.1) -
            miscoverageLoss qLo qHi 0 () (Y₁ p.1)))))
    have hM2_eq : ∀ ω', M 2 ω' = (3 / 4 : ℝ) * g2 (ω' 1) := fun ω' ↦ by
      dsimp only [M, spcciExpProcessLiteral, g2]
      split_ifs; swap; · omega
      rw [show (⟨2 - 1, (by norm_num : 2 - 1 < 2)⟩ : Fin 2) = 1 from rfl, hloss_eval 1 ω',
        Real.exp_sub]
      push_cast
      have he1 : (Real.sqrt (8 * Real.log (1 / (3 / 4 : ℝ)) / (2 * C ^ 2)) * 2 *
          (1 / 2 - (miscoverageLoss qLo qHi 0 () (Yhat₀s 1 ω') -
            (miscoverageLoss qLo qHi 0 () (Yhat₁s 1 ω') -
              miscoverageLoss qLo qHi 0 () (Y₁s 1 ω'))))) =
          2 * tTilt * (1 / 2 - (miscoverageLoss qLo qHi 0 () (Yhat₁ (ω' 1).2) -
            (miscoverageLoss qLo qHi 0 () (Yhat₁ (ω' 1).1) -
              miscoverageLoss qLo qHi 0 () (Y₁ (ω' 1).1)))) := by
        dsimp [tTilt, Yhat₀s, Yhat₁s, Y₁s]; ring
      have he2 : Real.log (1 / (3 / 4 : ℝ)) / 2 * 2 = Real.log (1 / (3 / 4 : ℝ)) := by ring
      rw [he1, he2, Real.exp_log (by norm_num)]
      ring
    have hg2_meas : Measurable g2 := Measurable.of_discrete
    have hmap_int : ∫ ω', g2 (ω' 1) ∂Pidx = ∫ p, g2 p ∂(μ₁.prod μ₀) := by
      rw [← integral_map (measurable_pi_apply 1).aemeasurable hg2_meas.aestronglyMeasurable,
        heval_map 1]
    have hg2_symm : (1 : ℝ) ≤ ∫ p, g2 p ∂(μ₁.prod μ₀) := by
      have hg2_prod : ∫ p, g2 p ∂(μ₁.prod μ₀) = ∫ p₁, ∫ p₂, g2 (p₁, p₂) ∂μ₀ ∂μ₁ :=
        integral_prod g2 Integrable.of_finite
      have hidx_pt : ∀ a b c : Bool, indexTypoMeasure {(a, b, c)} = (1 / 8 : ℝ≥0∞) :=
        fun a b c ↦ by
          have hs : ({(a, b, c)} : Set IndexTypoSpace) = {a} ×ˢ ({b} ×ˢ {c}) := by
            ext ⟨x, y, z⟩; simp [Prod.ext_iff]
          rw [hs, indexTypoMeasure, Measure.prod_prod, Measure.prod_prod,
            unifBoolE_singleton a, unifBoolE_singleton b, unifBoolE_singleton c,
            ← ENNReal.toReal_eq_toReal_iff'
              (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (by simp))) (by simp)]
          simp; norm_num
      have hμ₁_pt : ∀ a b c : Bool, μ₁ {(a, b, c)} = if a then (1 / 4 : ℝ≥0∞) else 0 :=
        fun a b c ↦ by
          rw [smul_apply, Measure.restrict_apply MeasurableSet.of_discrete, smul_eq_mul]
          cases a
          · have : ({(false, b, c)} : Set IndexTypoSpace) ∩ {ω | A ω = true} = ∅ := by
              ext ⟨x, y, z⟩; simp [A]
            simp [this]
          · have : ({(true, b, c)} : Set IndexTypoSpace) ∩ {ω | A ω = true} = {(true, b, c)} := by
              ext ⟨x, y, z⟩; simp [A]
            rw [this, hμA1, hidx_pt]
            simp only [one_div, ↓reduceIte]
            rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp),
              ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
      have hμ₀_pt : ∀ a b c : Bool, μ₀ {(a, b, c)} = if a then 0 else (1 / 4 : ℝ≥0∞) :=
        fun a b c ↦ by
          rw [smul_apply, Measure.restrict_apply MeasurableSet.of_discrete, smul_eq_mul]
          cases a
          · have : ({(false, b, c)} : Set IndexTypoSpace) ∩ {ω | A ω = false} =
                {(false, b, c)} := by
              ext ⟨x, y, z⟩; simp [A]
            rw [this, hμA0, hidx_pt]
            simp only [one_div, Bool.false_eq_true, ↓reduceIte]
            rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp),
              ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
          · have : ({(true, b, c)} : Set IndexTypoSpace) ∩ {ω | A ω = false} = ∅ := by
              ext ⟨x, y, z⟩; simp [A]
            simp [this]
      have hμ₁_eval : ∀ f : IndexTypoSpace → ℝ, ∫ ω, f ω ∂μ₁ =
          (1 / 4 : ℝ) * (f (true, false, false) + f (true, false, true) +
            f (true, true, false) + f (true, true, true)) := fun f ↦ by
        rw [integral_fintype (f := f) Integrable.of_finite]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, measureReal_def, hμ₁_pt]
        norm_num; ring
      have hμ₀_eval : ∀ f : IndexTypoSpace → ℝ, ∫ ω, f ω ∂μ₀ =
          (1 / 4 : ℝ) * (f (false, false, false) + f (false, false, true) +
            f (false, true, false) + f (false, true, true)) := fun f ↦ by
        rw [integral_fintype (f := f) Integrable.of_finite]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, measureReal_def, hμ₀_pt]
        norm_num; ring
      rw [hg2_prod]
      simp only [hμ₁_eval, hμ₀_eval]
      have hm0 : miscoverageLoss qLo qHi 0 () 0 = 0 := by
        rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]; simp [qLo, qHi]
      have hm2 : miscoverageLoss qLo qHi 0 () 2 = 1 := by
        rw [miscoverageLoss_eq_one_iff, mem_spcciInterval_iff]; simp [qHi]
      simp only [g2, Y₁, Yhat₁, ↓reduceIte, Bool.false_eq_true]
      rw [hm0, hm2]
      have he3 : (2 : ℝ) * tTilt * (1 / 2 - (1 - (0 - 1))) = -(3 * tTilt) := by ring
      have he1p : (2 : ℝ) * tTilt * (1 / 2 - (0 - (0 - 0))) = tTilt := by ring
      have he1m : (2 : ℝ) * tTilt * (1 / 2 - (1 - (0 - 0))) = -tTilt := by ring
      have he1m2 : (2 : ℝ) * tTilt * (1 / 2 - (0 - (1 - 0))) = 3 * tTilt := by ring
      have he0 : (2 : ℝ) * tTilt * (1 / 2 - (0 - (1 - 1))) = tTilt := by ring
      have he0b : (2 : ℝ) * tTilt * (1 / 2 - (1 - (1 - 1))) = -tTilt := by ring
      have he0c : (2 : ℝ) * tTilt * (1 / 2 - (0 - (0 - 1))) = -tTilt := by ring
      have he0d : (2 : ℝ) * tTilt * (1 / 2 - (1 - (1 - 0))) = tTilt := by ring
      rw [he3, he1p, he1m, he1m2, he0, he0b, he0c, he0d]
      have hpair : ∀ x : ℝ, (2 : ℝ) ≤ Real.exp x + Real.exp (-x) := fun x ↦ by
        linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]
      have h1 := hpair (3 * tTilt)
      have h2 := hpair tTilt
      linarith
    calc (3 / 4 : ℝ) = (3 / 4 : ℝ) * 1 := by ring
      _ ≤ (3 / 4 : ℝ) * ∫ p, g2 p ∂(μ₁.prod μ₀) := by linarith
      _ = ∫ ω', M 2 ω' ∂Pidx := by simp_rw [hM2_eq, integral_const_mul, hmap_int]
  have hs_amb : MeasurableSet s := ℱ.le 1 s hs_meas
  have hLHS : ∫ ω' in s, M 2 ω' ∂Pidx = Pidx.real s * ∫ ω', M 2 ω' ∂Pidx := by
    rw [← integral_indicator hs_amb]
    have hmul : s.indicator (M 2) = (s.indicator (fun _ ↦ (1 : ℝ))) * M 2 := by
      ext ω'; by_cases h : ω' ∈ s <;> simp [h]
    rw [hmul, IndepFun.integral_mul_eq_mul_integral hM2_indep
      (Integrable.of_finite.indicator hs_amb).aestronglyMeasurable
      Integrable.of_finite.aestronglyMeasurable,
      integral_indicator hs_amb, setIntegral_const, smul_eq_mul, mul_one]
  have hRHS : ∫ ω' in s, M 1 ω' ∂Pidx =
      Pidx.real s * Real.exp (-(3 / 2 : ℝ) * tTilt - Real.log (1 / (3 / 4 : ℝ)) / 2) := by
    rw [setIntegral_congr_fun hs_amb hM1_on, setIntegral_const, smul_eq_mul]
  have hgap : Real.exp (-(3 / 2 : ℝ) * tTilt - Real.log (1 / (3 / 4 : ℝ)) / 2) < 3 / 4 := by
    have hpow : (Real.exp 1 : ℝ) < (4 / 3 : ℝ) ^ (4 : ℕ) := by
      have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      norm_num at hexp1 ⊢; linarith
    have hlog43 : (1 / 4 : ℝ) < Real.log (1 / (3 / 4 : ℝ)) := by
      have h1 : (1 : ℝ) < ((4 : ℕ) : ℝ) * Real.log (4 / 3) := by
        rw [← Real.log_pow, ← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hpow
      rw [show (1 / (3 / 4 : ℝ)) = 4 / 3 by norm_num]; norm_num at h1; linarith
    have h3t : (1 / 2 : ℝ) < 3 * tTilt := by
      have heq : 3 * tTilt = Real.sqrt (Real.log (1 / (3 / 4 : ℝ))) := by
        dsimp [tTilt]; rw [hC_eq]
        rw [show 8 * Real.log (1 / (3 / 4 : ℝ)) / (2 * 6 ^ 2) =
          Real.log (1 / (3 / 4 : ℝ)) / 9 by ring]
        rw [Real.sqrt_div (Real.log_nonneg (by norm_num)),
          show Real.sqrt (9 : ℝ) = 3 from by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      rw [heq]; exact Real.lt_sqrt_of_sq_lt (by linarith)
    have hexp3t : (4 / 3 : ℝ) < Real.exp (3 * tTilt) := by
      have h1 := Real.add_one_lt_exp (by linarith : (3 * tTilt) ≠ 0)
      linarith
    have hexp3t2 : Real.sqrt (4 / 3 : ℝ) < Real.exp ((3 / 2 : ℝ) * tTilt) := by
      rw [← Real.sqrt_sq (Real.exp_pos ((3 / 2 : ℝ) * tTilt)).le, ← Real.exp_nat_mul]
      exact Real.sqrt_lt_sqrt (by norm_num) (by
        have h2eq : ((2 : ℕ) : ℝ) * ((3 / 2 : ℝ) * tTilt) = 3 * tTilt := by push_cast; ring
        rw [h2eq]; exact hexp3t)
    have hsq : Real.exp (Real.log (1 / (3 / 4 : ℝ)) / 2) = Real.sqrt (4 / 3 : ℝ) := by
      rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
      have hmul2 : ((2 : ℕ) : ℝ) * (Real.log (1 / (3 / 4 : ℝ)) / 2) = Real.log (4 / 3) := by
        rw [show (1 / (3 / 4 : ℝ)) = 4 / 3 by norm_num]; push_cast; ring
      rw [hmul2, Real.exp_log (by norm_num)]
    rw [Real.exp_sub, show -(3 / 2 : ℝ) * tTilt = -((3 / 2 : ℝ) * tTilt) by ring, Real.exp_neg, hsq]
    have hinv : (Real.exp ((3 / 2 : ℝ) * tTilt))⁻¹ < (Real.sqrt (4 / 3 : ℝ))⁻¹ :=
      inv_strictAnti₀ (Real.sqrt_pos.mpr (by norm_num)) hexp3t2
    have hprod : (Real.sqrt (4 / 3 : ℝ))⁻¹ / Real.sqrt (4 / 3 : ℝ) = 3 / 4 := by
      rw [div_eq_mul_inv, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hdiv : (Real.exp ((3 / 2 : ℝ) * tTilt))⁻¹ / Real.sqrt (4 / 3 : ℝ) <
        (Real.sqrt (4 / 3 : ℝ))⁻¹ / Real.sqrt (4 / 3 : ℝ) :=
      div_lt_div_of_pos_right hinv (Real.sqrt_pos.mpr (by norm_num))
    exact hdiv.trans_eq hprod
  have h1 : Pidx.real s * Real.exp (-(3 / 2 : ℝ) * tTilt - Real.log (1 / (3 / 4 : ℝ)) / 2) <
      Pidx.real s * (3 / 4 : ℝ) := by rw [hPs]; linarith
  have h2 : Pidx.real s * (3 / 4 : ℝ) ≤ ∫ ω' in s, M 2 ω' ∂Pidx := by
    rw [hLHS]; exact mul_le_mul_of_nonneg_left hM2_int_ge measureReal_nonneg
  linarith [hsuper, hRHS, h1, h2]

end

end Papers.arxiv_2509_04112
