module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hartman, Vidhata Jayaraman, Moulik
   Choraria, Akhil Bhimaraju, Lav R. Varshney, "Skip-It? Theoretical Conditions for Layer
   Skipping in Vision-Language Models", arXiv:2509.25584 (v1), https://arxiv.org/abs/2509.25584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.CompProd

import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Markov-Chain KL Divergence Identity and Pointwise Pinsker Conditional Expectation Bound

Formalization of the Markov-chain relative-entropy identity, its
Bayes–Markov kernel chain-rule counterpart against a reference measure, discrete conditional
expectation fiber representations, and the pointwise Pinsker–total-variation conditional
expectation bound used in Theorem 5 (`example_paper.tex:239–242,789–815`) of Hartman, Jayaraman,
Choraria, Bhimaraju, and Varshney, "Skip-It? Theoretical Conditions for Layer Skipping in
Vision-Language Models" (`arXiv:2509.25584v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_25584.condProbLaw`,
  `Papers.arxiv_2509_25584.condExp_discrete_ae_eq`: conditional probability measure
  `P_{U | V = y}` and discrete fiber representation of `P[Z | comap X]`.
- `Papers.arxiv_2509_25584.expectedCondKL`: expected conditional relative entropy
  `E_{(X, Y)}[D(p_{Z | X} ‖ p_{Z | Y})]` for finite-alphabet random variables.
- `Papers.arxiv_2509_25584.expectedCondKL_eq_condMutualInfoRVReal`,
  `Papers.arxiv_2509_25584.integral_klDiv_kernel_eq_condMutualInfo`: discrete and Markov-kernel
  forms equating expected conditional relative entropy to conditional mutual information
  `I(Z; X | Y)` along a Markov chain `Y - X - Z`.
- `Papers.arxiv_2509_25584.lintegral_klDiv_bayes_markov_eq_add`,
  `Papers.arxiv_2509_25584.lintegral_klDiv_bayes_markov_joint`: fiberwise and integrated
  Bayes–Markov relative-entropy decompositions against a reference probability measure `u`.
- `Papers.arxiv_2509_25584.norm_integral_sub_integral_sq_le_two_mul_toReal_klDiv`: pointwise
  Pinsker–total-variation bound `‖E_μ[Z] - E_ν[Z]‖² ≤ 2 B² D(μ ‖ ν)` for probability measures
  supported in the closed `B`-ball of a real Hilbert space.

## Source correspondence

- Lemma 4 (`example_paper.tex:658–671`) in `arXiv:2509.25584v1`:
  `expectedCondKL_eq_condMutualInfoRVReal`, `integral_klDiv_kernel_eq_condMutualInfo`,
  `lintegral_klDiv_bayes_markov_eq_add`, `lintegral_klDiv_bayes_markov_joint`.
- Theorem 5 (`example_paper.tex:789–815`, pointwise conditional expectation step, Eqs. (27)–(31))
  in `arXiv:2509.25584v1`: `condExp_discrete_ae_eq`,
  `norm_integral_sub_integral_sq_le_two_mul_toReal_klDiv`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2509_25584

/-! ### Conditional probability laws and Markov-chain KL identity -/

section ConditionalKLAndMarkov

/-- Conditional probability measure `P_{U | V = y}`, normalized on the fiber `V ⁻¹' {y}` when
`P (V ⁻¹' {y}) ≠ 0` and guarded to `0` on null fibers. -/
@[nolint defsWithUnderscore]
noncomputable def condProbLaw {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) (y : β) : Measure α := by
  classical
  exact if P (V ⁻¹' {y}) ≠ 0 then
    (P (V ⁻¹' {y}))⁻¹ • ((P.restrict (V ⁻¹' {y})).map U)
  else 0

/-- Definitional unfolding of `condProbLaw`. -/
theorem condProbLaw_def {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) (y : β) :
    condProbLaw U V P y = (by
      classical
      exact if P (V ⁻¹' {y}) ≠ 0 then
        (P (V ⁻¹' {y}))⁻¹ • ((P.restrict (V ⁻¹' {y})).map U)
      else 0) := by
  rfl

/-- On a positive-measure fiber `P (V ⁻¹' {y}) ≠ 0`, `condProbLaw` equals the normalized restricted
pushforward `(P (V ⁻¹' {y}))⁻¹ • ((P.restrict (V ⁻¹' {y})).map U)`. -/
@[simp, grind =]
theorem condProbLaw_of_ne_zero {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) {y : β} (hy : P (V ⁻¹' {y}) ≠ 0) :
    condProbLaw U V P y = (P (V ⁻¹' {y}))⁻¹ • ((P.restrict (V ⁻¹' {y})).map U) := by
  classical
  simp [condProbLaw, hy]

/-- On a null fiber `P (V ⁻¹' {y}) = 0`, `condProbLaw` evaluates to the zero measure. -/
@[simp, grind =]
theorem condProbLaw_of_eq_zero {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) {y : β} (hy : P (V ⁻¹' {y}) = 0) :
    condProbLaw U V P y = 0 := by
  classical
  simp [condProbLaw, hy]

/-- For a measurable random variable `U` under a finite measure `P`, `condProbLaw U V P y` is a
probability measure whenever `P (V ⁻¹' {y}) ≠ 0`. -/
theorem isProbabilityMeasure_condProbLaw {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : Measurable U) {y : β} (hy : P (V ⁻¹' {y}) ≠ 0) :
    IsProbabilityMeasure (condProbLaw U V P y) := by
  rw [condProbLaw_of_ne_zero U V P hy]
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.map_apply hU MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hy (measure_ne_top P _)]

/-- Real singleton mass of `condProbLaw U V P y` on a non-null fiber `P (V ⁻¹' {y}) ≠ 0`. -/
theorem condProbLaw_real_singleton {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω}
    (hU : Measurable U) {y : β} (hy : P (V ⁻¹' {y}) ≠ 0) (z : α) :
    (condProbLaw U V P y).real {z} =
      P.real (U ⁻¹' {z} ∩ V ⁻¹' {y}) / P.real (V ⁻¹' {y}) := by
  rw [condProbLaw_of_ne_zero U V P hy, Measure.real, smul_apply, smul_eq_mul,
    Measure.map_apply hU (measurableSet_singleton z),
    Measure.restrict_apply (hU (measurableSet_singleton z)),
    ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real, Measure.real, div_eq_mul_inv, mul_comm]

/-- Along a discrete Markov chain `Y - X - Z` (`condMutualInfoRVReal Z Y X P = 0`), whenever
`(X = x, Y = y)` has positive probability, `P_{Z | X = x}` is absolutely continuous with respect to
`P_{Z | Y = y}`. -/
theorem condProbLaw_ac_of_markov {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → β} {Y : Ω → γ} {Z : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hmarkov : condMutualInfoRVReal Z Y X P = 0)
    {x : β} {y : γ} (hxy_pos : 0 < P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y})) :
    condProbLaw Z X P x ≪ condProbLaw Z Y P y := by
  have hx_pos : 0 < P.real (X ⁻¹' {x}) :=
    lt_of_lt_of_le hxy_pos (measureReal_mono Set.inter_subset_left)
  have hy_pos : 0 < P.real (Y ⁻¹' {y}) :=
    lt_of_lt_of_le hxy_pos (measureReal_mono Set.inter_subset_right)
  have hx_ne : P (X ⁻¹' {x}) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hx_pos
  have hy_ne : P (Y ⁻¹' {y}) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hy_pos
  have _ := isProbabilityMeasure_condProbLaw hZ hx_ne
  have _ := isProbabilityMeasure_condProbLaw hZ hy_ne
  have hmk := (condMutualInfoRVReal_eq_zero_iff hZ.aemeasurable hY.aemeasurable hX.aemeasurable).1
    hmarkov
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hzs0 : (condProbLaw Z Y P y) {z} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hz)) hs0
  have hzs_real : (condProbLaw Z Y P y).real {z} = 0 := by simp [Measure.real, hzs0]
  rw [condProbLaw_real_singleton hZ hy_ne z, div_eq_zero_iff] at hzs_real
  have hzy0 : P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) = 0 := hzs_real.resolve_right hy_pos.ne'
  have hzyx0 : P.real (Z ⁻¹' {z} ∩ (Y ⁻¹' {y} ∩ X ⁻¹' {x})) = 0 :=
    le_antisymm ((measureReal_mono (Set.inter_subset_inter_right _
      Set.inter_subset_left)).trans_eq hzy0) measureReal_nonneg
  have hprod0 := hmk z y x
  rw [hzyx0, zero_mul, zero_eq_mul, Set.inter_comm (Y ⁻¹' {y})] at hprod0
  have hzx0 : P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) = 0 := hprod0.resolve_right hxy_pos.ne'
  have hzx_real : (condProbLaw Z X P x).real {z} = 0 := by
    rw [condProbLaw_real_singleton hZ hx_ne z, hzx0, zero_div]
  exact ((ENNReal.toReal_eq_zero_iff _).1 hzx_real).resolve_right (measure_ne_top _ _)

/-- Pushforward of `condProbLaw` along an embedding `φ` preserves almost-sure norm bounds and
identifies its Bochner expectation with the normalized fiber integral. -/
theorem condProbLaw_map_bdd_and_integral {Ω γ δ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] [Finite γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {V : Ω → δ} {Z_disc : Ω → γ}
    (hZ : Measurable Z_disc) (φ : γ → E) {B : ℝ}
    (hZ_bdd : ∀ᵐ ω ∂P, ‖φ (Z_disc ω)‖ ≤ B) {v : δ} (hnv : P (V ⁻¹' {v}) ≠ 0) :
    (∀ᵐ z ∂((condProbLaw Z_disc V P v).map φ), ‖z‖ ≤ B) ∧
      ∫ z, z ∂((condProbLaw Z_disc V P v).map φ) =
        (P.real (V ⁻¹' {v}))⁻¹ • ∫ ω' in V ⁻¹' {v}, φ (Z_disc ω') ∂P := by
  have hφ : Measurable φ := Measurable.of_discrete
  have hs : MeasurableSet {z : E | ‖z‖ ≤ B} := measurableSet_le measurable_norm measurable_const
  refine ⟨?_, ?_⟩
  · rw [ae_map_iff hφ.aemeasurable hs, condProbLaw_of_ne_zero Z_disc V P hnv,
      ae_iff, smul_apply, smul_eq_mul, Measure.map_apply hZ MeasurableSet.of_discrete]
    have h0 : (P.restrict (V ⁻¹' {v})) (Z_disc ⁻¹' {a : γ | ¬‖φ a‖ ≤ B}) = 0 :=
      measure_mono_null (fun _ h ↦ h) (ae_restrict_of_ae hZ_bdd)
    rw [h0, mul_zero]
  · rw [integral_map (f := fun z : E ↦ z) hφ.aemeasurable aestronglyMeasurable_id,
      condProbLaw_of_ne_zero Z_disc V P hnv, integral_smul_measure, ENNReal.toReal_inv,
      Measure.real, integral_map hZ.aemeasurable hφ.aestronglyMeasurable]

/-- Almost-everywhere fiberwise representation of conditional expectation `P[Z | comap X]` with
respect to a finite-alphabet random variable `X`. -/
theorem condExp_discrete_ae_eq {Ω α E : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : Measurable X) {Z : Ω → E} (hZ : Integrable Z P) :
    P[Z | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ (P.real (X ⁻¹' {X ω}))⁻¹ • ∫ ω' in X ⁻¹' {X ω}, Z ω' ∂P := by
  classical
  cases nonempty_fintype α
  let c : α → E := fun x ↦ (P.real (X ⁻¹' {x}))⁻¹ • ∫ ω' in X ⁻¹' {x}, Z ω' ∂P
  let g : Ω → E := ∑ x : α, (X ⁻¹' {x}).indicator (fun _ : Ω ↦ c x)
  have hg_eq : g = fun ω ↦ c (X ω) := by
    ext ω
    simp [g, Finset.sum_apply, Set.indicator_apply]
  have hg_int : Integrable g P :=
    Finset.sum_induction _ (fun f ↦ Integrable f P) (fun _ _ ↦ Integrable.add)
      (integrable_zero Ω E P) fun x _ ↦
        (integrable_const (c x)).indicator (hX (measurableSet_singleton x))
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] g :=
    Finset.stronglyMeasurable_sum Finset.univ fun x _ ↦
      (stronglyMeasurable_const (b := c x)).indicator
        ((comap_measurable X) (measurableSet_singleton x))
  rw [← hg_eq]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hZ
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rcases hs with ⟨t, _, rfl⟩
  let tf : Finset α := t.toFinite.toFinset
  have ht_eq : X ⁻¹' t = ⋃ x ∈ tf, X ⁻¹' {x} := by ext ω; simp [tf]
  have hdisj : Set.PairwiseDisjoint (tf : Set α) (fun x : α ↦ X ⁻¹' {x}) := by
    intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hmeas_fib : ∀ x ∈ tf, MeasurableSet (X ⁻¹' {x}) := fun x _ ↦
    hX (measurableSet_singleton x)
  rw [ht_eq, integral_biUnion_finset tf hmeas_fib hdisj (fun _ _ ↦ hZ.integrableOn),
    integral_biUnion_finset tf hmeas_fib hdisj (fun _ _ ↦ hg_int.integrableOn)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcongr : Set.EqOn g (fun _ ↦ c x) (X ⁻¹' {x}) := fun ω hω ↦ by
    have hx : X ω = x := hω
    simp [hg_eq, hx]
  rw [setIntegral_congr_fun (hX (measurableSet_singleton x)) hcongr, setIntegral_const]
  dsimp only [c]
  rw [smul_smul]
  by_cases hx0 : P.real (X ⁻¹' {x}) = 0
  · have hnull : P (X ⁻¹' {x}) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 hx0).resolve_right (measure_ne_top P _)
    simp [hx0, Measure.restrict_eq_zero.2 hnull]
  · rw [mul_inv_cancel₀ hx0, one_smul]

/-- Under any finite measure `P`, the joint fiber `X ⁻¹' {X ω} ∩ Y ⁻¹' {Y ω}` of two finite-alphabet
measurable maps has strictly positive real measure for `P`-almost every `ω`. -/
theorem ae_pos_inter_fibers {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) :
    ∀ᵐ ω ∂P, 0 < P.real (X ⁻¹' {X ω} ∩ Y ⁻¹' {Y ω}) := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [ae_iff]
  have hsub : {ω | ¬ 0 < P.real (X ⁻¹' {X ω} ∩ Y ⁻¹' {Y ω})} =
      ⋃ p ∈ Finset.univ.filter (fun p : α × β ↦ P.real (X ⁻¹' {p.1} ∩ Y ⁻¹' {p.2}) = 0),
        (X ⁻¹' {p.1} ∩ Y ⁻¹' {p.2}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_lt, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, exists_prop,
      Prod.exists]
    exact ⟨fun h ↦ ⟨X ω, Y ω, le_antisymm h measureReal_nonneg, rfl, rfl⟩,
      fun ⟨_, _, h0, rfl, rfl⟩ ↦ h0.le⟩
  rw [hsub, measure_biUnion_finset]
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    exact ((ENNReal.toReal_eq_zero_iff _).1 (Finset.mem_filter.1 hp).2).resolve_right
      (measure_ne_top P _)
  · intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  · intro p _
    exact (hX (measurableSet_singleton p.1)).inter (hY (measurableSet_singleton p.2))

/-- Expected conditional relative entropy `E_{(X, Y)}[D(p_{Z | X} ‖ p_{Z | Y})]` for finite-alphabet
random variables `X, Y, Z`. -/
@[nolint defsWithUnderscore]
noncomputable def expectedCondKL {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype β] [Fintype γ] [MeasurableSpace α]
    (X : Ω → β) (Y : Ω → γ) (Z : Ω → α) (P : Measure Ω) : ℝ :=
  ∑ x : β, ∑ y : γ, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) *
    (klDiv (condProbLaw Z X P x) (condProbLaw Z Y P y)).toReal

/-- Definitional unfolding of `expectedCondKL`. -/
theorem expectedCondKL_def {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype β] [Fintype γ] [MeasurableSpace α]
    (X : Ω → β) (Y : Ω → γ) (Z : Ω → α) (P : Measure Ω) :
    expectedCondKL X Y Z P =
      ∑ x : β, ∑ y : γ, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) *
        (klDiv (condProbLaw Z X P x) (condProbLaw Z Y P y)).toReal := by
  rfl

/-- If `Y - X - Z` is a discrete Markov chain (`condMutualInfoRVReal Z Y X P = 0`), then the
expected conditional relative entropy `E_{(X, Y)}[D(p_{Z | X} ‖ p_{Z | Y})]` equals the conditional
mutual information `I(Z; X | Y)`. -/
theorem expectedCondKL_eq_condMutualInfoRVReal {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → β} {Y : Ω → γ} {Z : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hmarkov : condMutualInfoRVReal Z Y X P = 0) :
    expectedCondKL X Y Z P = condMutualInfoRVReal Z X Y P := by
  have hmk := (condMutualInfoRVReal_eq_zero_iff hZ.aemeasurable hY.aemeasurable hX.aemeasurable).1
    hmarkov
  have hterm : ∀ (x : β) (y : γ),
      P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) *
        (klDiv (condProbLaw Z X P x) (condProbLaw Z Y P y)).toReal =
      ∑ z : α,
        (P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) *
          Real.log (P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x})) -
         P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) *
          Real.log (P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) / P.real (Y ⁻¹' {y}))) := by
    intro x y
    by_cases hxy0 : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0
    · rw [hxy0, zero_mul]
      symm
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hz0 : P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hxy0) measureReal_nonneg
      simp [hz0]
    · have hxy_pos : 0 < P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hxy0)
      have hx_pos : 0 < P.real (X ⁻¹' {x}) :=
        lt_of_lt_of_le hxy_pos (measureReal_mono Set.inter_subset_left)
      have hy_pos : 0 < P.real (Y ⁻¹' {y}) :=
        lt_of_lt_of_le hxy_pos (measureReal_mono Set.inter_subset_right)
      have hx_ne : P (X ⁻¹' {x}) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hx_pos
      have hy_ne : P (Y ⁻¹' {y}) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hy_pos
      have _ := isProbabilityMeasure_condProbLaw hZ hx_ne
      have _ := isProbabilityMeasure_condProbLaw hZ hy_ne
      have hac := condProbLaw_ac_of_markov hX hY hZ hmarkov hxy_pos
      rw [toReal_klDiv_of_measure_eq hac (by simp),
        integral_fintype Integrable.of_finite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [smul_eq_mul]
      have hsing_x := condProbLaw_real_singleton hZ hx_ne z
      have hsing_y := condProbLaw_real_singleton hZ hy_ne z
      by_cases hzx0 : P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) = 0
      · have hzyx0 : P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) = 0 :=
          le_antisymm ((measureReal_mono (Set.inter_subset_inter_right _
            Set.inter_subset_left)).trans_eq hzx0) measureReal_nonneg
        simp [hsing_x, hzx0, hzyx0]
      · have hzx_pos : 0 < P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hzx0)
        have hzyx_prod : P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) * P.real (X ⁻¹' {x}) =
            P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) * P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
          have h1 := hmk z y x
          rw [Set.inter_comm (Y ⁻¹' {y}) (X ⁻¹' {x})] at h1
          exact h1
        have hzyx_pos : 0 < P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) := by
          have hpos_prod :
              0 < P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) * P.real (X ⁻¹' {x}) := by
            rw [hzyx_prod]
            exact mul_pos hzx_pos hxy_pos
          exact pos_of_mul_pos_left hpos_prod hx_pos.le
        have hzy_pos : 0 < P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) :=
          lt_of_lt_of_le hzyx_pos (measureReal_mono (Set.inter_subset_inter_right _
            Set.inter_subset_right))
        have hqy_ne : (condProbLaw Z Y P y) {z} ≠ 0 := fun h0 ↦ by
          have hr : (condProbLaw Z Y P y).real {z} = 0 := by simp [Measure.real, h0]
          rw [hsing_y] at hr
          exact (div_pos hzy_pos hy_pos).ne' hr
        rw [Measure.llr_eq_log_real_div_real_singleton _ _ z hqy_ne (measure_ne_top _ _),
          hsing_x, hsing_y, Real.log_div (div_pos hzx_pos hx_pos).ne' (div_pos hzy_pos hy_pos).ne']
        have hratio : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) *
            (P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x})) =
            P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) := by
          have hx_ne' : P.real (X ⁻¹' {x}) ≠ 0 := hx_pos.ne'
          field_simp [hx_ne']
          linarith [hzyx_prod]
        calc P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) *
              ((P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x})) *
                (Real.log (P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x})) -
                  Real.log (P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) / P.real (Y ⁻¹' {y}))))
            = (P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) *
                (P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x}))) *
              (Real.log (P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x})) -
                Real.log (P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) / P.real (Y ⁻¹' {y}))) := by ring
          _ = P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) *
              (Real.log (P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x})) -
                Real.log (P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) / P.real (Y ⁻¹' {y}))) := by rw [hratio]
          _ = P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) *
                Real.log (P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x})) -
              P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) *
                Real.log (P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) / P.real (Y ⁻¹' {y})) := by ring
  have hpart_x : ∀ (x : β) (z : α),
      (∑ y : γ, P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y}))) =
        P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) := fun x z ↦ by
    have hunion : Z ⁻¹' {z} ∩ X ⁻¹' {x} =
        ⋃ y : γ, Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
      ext ω
      simp
    rw [hunion, measureReal_iUnion_fintype]
    · intro y₁ y₂ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
    · intro y
      exact (hZ (measurableSet_singleton z)).inter
        ((hX (measurableSet_singleton x)).inter (hY (measurableSet_singleton y)))
  have hpart_y : ∀ (y : γ) (z : α),
      (∑ x : β, P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y}))) =
        P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) := fun y z ↦ by
    have hunion : Z ⁻¹' {z} ∩ Y ⁻¹' {y} =
        ⋃ x : β, Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
      ext ω
      simp
    rw [hunion, measureReal_iUnion_fintype]
    · intro x₁ x₂ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)
    · intro x
      exact (hZ (measurableSet_singleton z)).inter
        ((hX (measurableSet_singleton x)).inter (hY (measurableSet_singleton y)))
  have hcond_x : condEntropyRVReal Z X P =
      -(∑ x : β, ∑ z : α, P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) *
        Real.log (P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x}))) := by
    rw [condEntropyRVReal_def, condEntropyReal_def, Measure.snd_map_prodMk hZ hX,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hzx : (P.map fun ω ↦ (Z ω, X ω)).real {(z, x)} = P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) := by
      rw [Measure.real, Measure.map_apply (hZ.prodMk hX) (measurableSet_singleton _),
        ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]
    have hx : (P.map X).real {x} = P.real (X ⁻¹' {x}) := by
      rw [Measure.real, Measure.map_apply hX (measurableSet_singleton x), Measure.real]
    rw [hzx, hx]
    by_cases h0 : P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) = 0
    · simp [h0]
    · have hpos : 0 < P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      have hx_ne : P.real (X ⁻¹' {x}) ≠ 0 :=
        (lt_of_lt_of_le hpos (measureReal_mono Set.inter_subset_right)).ne'
      rw [Real.log_div hx_ne h0, Real.log_div h0 hx_ne]
      ring
  have hcond_y : condEntropyRVReal Z Y P =
      -(∑ y : γ, ∑ z : α, P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) *
        Real.log (P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) / P.real (Y ⁻¹' {y}))) := by
    rw [condEntropyRVReal_def, condEntropyReal_def, Measure.snd_map_prodMk hZ hY,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hzy : (P.map fun ω ↦ (Z ω, Y ω)).real {(z, y)} = P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) := by
      rw [Measure.real, Measure.map_apply (hZ.prodMk hY) (measurableSet_singleton _),
        ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]
    have hy : (P.map Y).real {y} = P.real (Y ⁻¹' {y}) := by
      rw [Measure.real, Measure.map_apply hY (measurableSet_singleton y), Measure.real]
    rw [hzy, hy]
    by_cases h0 : P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) = 0
    · simp [h0]
    · have hpos : 0 < P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      have hy_ne : P.real (Y ⁻¹' {y}) ≠ 0 :=
        (lt_of_lt_of_le hpos (measureReal_mono Set.inter_subset_right)).ne'
      rw [Real.log_div hy_ne h0, Real.log_div h0 hy_ne]
      ring
  have hsum1 : (∑ x : β, ∑ y : γ, ∑ z : α,
      P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) *
        Real.log (P.real (Z ⁻¹' {z} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x}))) =
      -condEntropyRVReal Z X P := by
    rw [hcond_x, neg_neg]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul, hpart_x x z]
  have hsum2 : (∑ x : β, ∑ y : γ, ∑ z : α,
      P.real (Z ⁻¹' {z} ∩ (X ⁻¹' {x} ∩ Y ⁻¹' {y})) *
        Real.log (P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) / P.real (Y ⁻¹' {y}))) =
      -condEntropyRVReal Z Y P := by
    rw [hcond_y, neg_neg, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul, hpart_y y z]
  have hchain_yx : condEntropyRVReal Z (fun ω ↦ (Y ω, X ω)) P = condEntropyRVReal Z X P := by
    have h1 := condMutualInfoRVReal_eq_cond_sub (P := P)
      hZ.aemeasurable hY.aemeasurable hX.aemeasurable
    rw [hmarkov] at h1
    linarith
  have hchain_xy : condEntropyRVReal Z (fun ω ↦ (X ω, Y ω)) P = condEntropyRVReal Z X P := by
    have hswap : condEntropyRVReal Z (fun ω ↦ (X ω, Y ω)) P =
        condEntropyRVReal Z (fun ω ↦ (Y ω, X ω)) P := by
      change condEntropyRVReal Z (MeasurableEquiv.prodComm ∘ fun ω ↦ (Y ω, X ω)) P = _
      exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hZ.aemeasurable
        (hY.prodMk hX).aemeasurable
    rw [hswap, hchain_yx]
  rw [expectedCondKL_def]
  simp_rw [hterm, Finset.sum_sub_distrib, hsum1, hsum2,
    condMutualInfoRVReal_eq_cond_sub hZ.aemeasurable hX.aemeasurable hY.aemeasurable, hchain_xy]
  ring

/-- General Markov-kernel form of the conditional relative-entropy identity: if `κZX` and `κZY`
are conditional probability kernels for `Z | X` and `Z | Y` and `Y - X - Z` is a Markov chain
(`κZXY (X ω, Y ω) = κZX (X ω)` almost surely), then
`∫ ω, (klDiv (κZX (X ω)) (κZY (Y ω))).toReal ∂P` equals
`∫ ω, (klDiv (κZXY (X ω, Y ω)) (κZY (Y ω))).toReal ∂P`. -/
theorem integral_klDiv_kernel_eq_condMutualInfo {Ω 𝓧 𝓨 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {P : Measure Ω} (X : Ω → 𝓧) (Y : Ω → 𝓨)
    (κZX : Kernel 𝓧 𝓩) (κZY : Kernel 𝓨 𝓩) (κZXY : Kernel (𝓧 × 𝓨) 𝓩)
    (hmarkov : ∀ᵐ ω ∂P, κZXY (X ω, Y ω) = κZX (X ω)) :
    ∫ ω, (klDiv (κZX (X ω)) (κZY (Y ω))).toReal ∂P =
      ∫ ω, (klDiv (κZXY (X ω, Y ω)) (κZY (Y ω))).toReal ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [hmarkov] with ω hω
  rw [hω]

/-- Fiberwise Bayes–Markov relative-entropy identity: when a forward conditional coupling
`μX ⊗ₘ κCurr` on `𝓧₂ × 𝓩` equals the coordinate swap `(μZ ⊗ₘ ηXZ).map Prod.swap` of a backward
conditional coupling on `𝓩 × 𝓧₂`, relative entropy against any reference probability measure `u`
on `𝓧₂` satisfies
`∫⁻ z, klDiv (ηXZ z) u ∂μZ = (∫⁻ x, klDiv (κCurr x) μZ ∂μX) + klDiv μX u`. -/
theorem lintegral_klDiv_bayes_markov_eq_add {𝓧₂ 𝓩 : Type*}
    [MeasurableSpace 𝓧₂] [MeasurableSpace.CountablyGenerated 𝓧₂]
    [MeasurableSpace 𝓩] [MeasurableSpace.CountablyGenerated 𝓩]
    (μX u : Measure 𝓧₂) [IsProbabilityMeasure μX] [IsProbabilityMeasure u]
    (μZ : Measure 𝓩) [IsProbabilityMeasure μZ]
    (κCurr : Kernel 𝓧₂ 𝓩) [IsMarkovKernel κCurr]
    (ηXZ : Kernel 𝓩 𝓧₂) [IsMarkovKernel ηXZ]
    (hbayes : (μZ ⊗ₘ ηXZ).map Prod.swap = μX ⊗ₘ κCurr) :
    ∫⁻ z, klDiv (ηXZ z) u ∂μZ =
      (∫⁻ x, klDiv (κCurr x) μZ ∂μX) + klDiv μX u := by
  let σ : Measure (𝓩 × 𝓧₂) := μZ ⊗ₘ ηXZ
  let ρ : Measure (𝓧₂ × 𝓩) := μX ⊗ₘ κCurr
  have hσ_fst : σ.fst = μZ := Measure.fst_compProd μZ ηXZ
  have hρ_fst : ρ.fst = μX := Measure.fst_compProd μX κCurr
  have hσ_snd : σ.snd = μX := by
    have h1 : (σ.map Prod.swap).fst = σ.snd := Measure.fst_map_swap
    rw [← h1, hbayes]
    exact hρ_fst
  have hρ_snd : ρ.snd = μZ := by
    have h1 : (σ.map Prod.swap).snd = σ.fst := Measure.snd_map_swap
    change (μX ⊗ₘ κCurr).snd = μZ
    rw [← hbayes, h1, hσ_fst]
  have hmi_ρ : mutualInfo ρ = ∫⁻ x, klDiv (κCurr x) μZ ∂μX := by
    rw [mutualInfo_def, hρ_fst, hρ_snd, ← Measure.compProd_const]
    exact TauCeti.klDiv_compProd_right
  have hmi_eq : mutualInfo σ = ∫⁻ x, klDiv (κCurr x) μZ ∂μX := by
    rw [← mutualInfo_swap σ, hbayes, hmi_ρ]
  calc ∫⁻ z, klDiv (ηXZ z) u ∂μZ
      = klDiv σ (μZ ⊗ₘ Kernel.const 𝓩 u) := by
        symm
        exact TauCeti.klDiv_compProd_right
    _ = klDiv σ (σ.fst.prod u) := by
        rw [Measure.compProd_const, hσ_fst]
    _ = mutualInfo σ + klDiv σ.snd u := klDiv_fst_prod_eq_mutualInfo_add σ u
    _ = (∫⁻ x, klDiv (κCurr x) μZ ∂μX) + klDiv μX u := by
        rw [hmi_eq, hσ_snd]

/-- Integrated Bayes–Markov relative-entropy decomposition along a Markov chain `Xprev - Xcurr - Z`
against any reference probability measure `u` on `𝓧₂`. -/
theorem lintegral_klDiv_bayes_markov_joint {Ω 𝓧₁ 𝓧₂ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓧₁]
    [MeasurableSpace 𝓧₂] [MeasurableSpace.CountablyGenerated 𝓧₂]
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (u : Measure 𝓧₂) [IsProbabilityMeasure u]
    {Xprev : Ω → 𝓧₁} {Xcurr : Ω → 𝓧₂} {Z : Ω → E}
    (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr) (hZ : Measurable Z)
    (κCurr : Kernel 𝓧₂ E) [IsMarkovKernel κCurr]
    (κPrev : Kernel 𝓧₁ E) [IsMarkovKernel κPrev]
    (ηXY : Kernel 𝓧₁ 𝓧₂) [IsMarkovKernel ηXY]
    (ηXZY : Kernel (E × 𝓧₁) 𝓧₂) [IsMarkovKernel ηXZY]
    (hXY_law : P.map (fun ω ↦ (Xprev ω, Xcurr ω)) = (P.map Xprev) ⊗ₘ ηXY)
    (hXZ_law : P.map (fun ω ↦ (Xprev ω, Z ω)) = (P.map Xprev) ⊗ₘ κPrev)
    (hbayes : ∀ᵐ y ∂(P.map Xprev),
      ((κPrev y) ⊗ₘ (ηXZY.comap (fun z ↦ (z, y))
        (measurable_id.prodMk measurable_const))).map Prod.swap = (ηXY y) ⊗ₘ κCurr) :
    ∫⁻ ω, klDiv (ηXZY (Z ω, Xprev ω)) u ∂P =
      (∫⁻ ω, klDiv (κCurr (Xcurr ω)) (κPrev (Xprev ω)) ∂P) +
        ∫⁻ ω, klDiv (ηXY (Xprev ω)) u ∂P := by
  have _ : IsProbabilityMeasure (P.map Xprev) :=
    (Measure.isProbabilityMeasure_map_iff hXprev.aemeasurable).2 inferInstance
  have hk1 : Measurable fun p : 𝓧₁ × 𝓧₂ ↦ klDiv (κCurr p.2) (κPrev p.1) :=
    Kernel.measurable_klDiv (κCurr.comap Prod.snd measurable_snd)
      (κPrev.comap Prod.fst measurable_fst)
  have hk2 : Measurable fun y : 𝓧₁ ↦ klDiv (ηXY y) u :=
    Kernel.measurable_klDiv ηXY (Kernel.const 𝓧₁ u)
  have hk3 : Measurable fun p : 𝓧₁ × E ↦ klDiv (ηXZY (p.2, p.1)) u :=
    (Kernel.measurable_klDiv ηXZY (Kernel.const (E × 𝓧₁) u)).comp measurable_swap
  have hl_XZY : ∫⁻ ω, klDiv (ηXZY (Z ω, Xprev ω)) u ∂P =
      ∫⁻ y, ∫⁻ z, klDiv (ηXZY (z, y)) u ∂(κPrev y) ∂(P.map Xprev) := by
    rw [← lintegral_map hk3 (hXprev.prodMk hZ), hXZ_law, Measure.lintegral_compProd hk3]
  have hl_Z : ∫⁻ ω, klDiv (κCurr (Xcurr ω)) (κPrev (Xprev ω)) ∂P =
      ∫⁻ y, ∫⁻ x, klDiv (κCurr x) (κPrev y) ∂(ηXY y) ∂(P.map Xprev) := by
    rw [← lintegral_map hk1 (hXprev.prodMk hXcurr), hXY_law, Measure.lintegral_compProd hk1]
  have hl_XY : ∫⁻ ω, klDiv (ηXY (Xprev ω)) u ∂P = ∫⁻ y, klDiv (ηXY y) u ∂(P.map Xprev) :=
    (lintegral_map hk2 hXprev).symm
  rw [hl_XZY, hl_Z, hl_XY, ← lintegral_add_right _ hk2]
  refine lintegral_congr_ae ?_
  filter_upwards [hbayes] with y hy
  exact lintegral_klDiv_bayes_markov_eq_add (ηXY y) u (κPrev y) κCurr
    (ηXZY.comap (fun z ↦ (z, y)) (measurable_id.prodMk measurable_const)) hy

end ConditionalKLAndMarkov

/-! ### Pointwise Pinsker–Total-Variation Conditional Expectation Bound -/

section PointwisePinskerBound

/-- Pointwise Pinsker–total-variation bound on conditional expectations: if `μ, ν` are probability
measures on a real normed space `E` supported in the closed `B`-ball with `klDiv μ ν ≠ ∞`, then
`‖∫ z, z ∂μ - ∫ z, z ∂ν‖² ≤ 2 B² (klDiv μ ν).toReal`. -/
theorem norm_integral_sub_integral_sq_le_two_mul_toReal_klDiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ} (hμ_bdd : ∀ᵐ z ∂μ, ‖z‖ ≤ B) (hν_bdd : ∀ᵐ z ∂ν, ‖z‖ ≤ B)
    (hfin : klDiv μ ν ≠ ∞) :
    ‖∫ z, z ∂μ - ∫ z, z ∂ν‖ ^ 2 ≤ 2 * B ^ 2 * (klDiv μ ν).toReal := by
  obtain ⟨hμν, _⟩ := klDiv_ne_top_iff.1 hfin
  have hμ_int : Integrable (fun z : E ↦ z) μ :=
    Integrable.of_bound aestronglyMeasurable_id B hμ_bdd
  have hν_int : Integrable (fun z : E ↦ z) ν :=
    Integrable.of_bound aestronglyMeasurable_id B hν_bdd
  have hrn_int : Integrable (fun z : E ↦ (μ.rnDeriv ν z).toReal • z) ν :=
    (integrable_rnDeriv_smul_iff hμν).2 hμ_int
  have hdiff_eq : ∫ z, z ∂μ - ∫ z, z ∂ν =
      ∫ z, ((μ.rnDeriv ν z).toReal - 1) • z ∂ν := by
    rw [← integral_rnDeriv_smul hμν, ← integral_sub hrn_int hν_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [sub_smul]
  have htv_eq : tvDist μ ν = ∫ z, |1 - (μ.rnDeriv ν z).toReal| ∂ν :=
    tvDist_eq_integral_abs_rnDeriv_of_ac hμν
  have hnorm_le : ‖∫ z, z ∂μ - ∫ z, z ∂ν‖ ≤ B * tvDist μ ν := by
    rw [hdiff_eq, htv_eq, ← integral_const_mul]
    calc ‖∫ z, ((μ.rnDeriv ν z).toReal - 1) • z ∂ν‖
        ≤ ∫ z, ‖((μ.rnDeriv ν z).toReal - 1) • z‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ z, B * |1 - (μ.rnDeriv ν z).toReal| ∂ν := by
          refine integral_mono_ae ((hrn_int.sub hν_int).norm.congr
            (Filter.Eventually.of_forall fun z ↦ by simp [sub_smul])) ?_ ?_
          · exact (((integrable_const (1 : ℝ)).sub
              (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν))).abs.const_mul B).congr
              (Filter.Eventually.of_forall fun z ↦ rfl)
          · filter_upwards [hν_bdd] with z hz
            rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, mul_comm]
            exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have hpinsker_enn : (etvDist μ ν) ^ 2 ≤ 2 * klDiv μ ν :=
    TauCeti.etvDist_sq_le_two_mul_klDiv
  have htv_toReal : (etvDist μ ν).toReal = tvDist μ ν := by
    rw [← ofReal_tvDist μ ν, ENNReal.toReal_ofReal tvDist_nonneg]
  have hpinsker : tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) hpinsker_enn
    rw [ENNReal.toReal_pow, htv_toReal, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h1
    exact h1
  calc ‖∫ z, z ∂μ - ∫ z, z ∂ν‖ ^ 2
      ≤ (B * tvDist μ ν) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = B ^ 2 * tvDist μ ν ^ 2 := by ring
    _ ≤ B ^ 2 * (2 * (klDiv μ ν).toReal) := mul_le_mul_of_nonneg_left hpinsker (sq_nonneg B)
    _ = 2 * B ^ 2 * (klDiv μ ν).toReal := by ring

end PointwisePinskerBound

end Papers.arxiv_2509_25584
