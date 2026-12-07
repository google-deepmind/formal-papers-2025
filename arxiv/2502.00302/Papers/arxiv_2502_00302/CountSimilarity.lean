module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Aaron Sandel, David Wipf, Mihai
   Cucuringu, John Mitani, Gesine Reinert, "Learning to Fuse Temporal Proximity Networks: A Case
   Study in Chimpanzee Social Interactions", arXiv:2502.00302 (v3),
   https://arxiv.org/abs/2502.00302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Count Similarity and the Poisson–Binomial Distribution

This module formalizes Section 6.1 and Appendix B.1 of He, Sandel, Wipf, Cucuringu, Mitani, and
Reinert, *Learning to Fuse Temporal Proximity Networks: A Case Study in Chimpanzee Social
Interactions* (`arXiv:2502.00302v3`), under standard Lean axioms.

Given a finite sequence of mutually independent Bernoulli trials `B : Fin T → Ω → ℕ` with success
probabilities `p : Fin T → unitInterval`, the partial count `countSuccesses B t` records the
number of successes in the first `t` steps (`{0, ..., t - 1}` in `0`-based indexing, corresponding
to `{1, ..., t}` in `1`-based indexing).

## Main declarations

* `countSuccesses`: cumulative number of successes in the first `t` trials.
* `countSuccesses_zero`, `countSuccesses_succ`, `countSuccesses_full`: base, step, and full-horizon
  identities for `countSuccesses`.
* `countSuccesses_aemeasurable`, `countSuccesses_ae_le`: almost-everywhere measurability and the
  almost-sure upper bound `countSuccesses B t ω ≤ t`.
* `indepFun_countSuccesses_eval`: independence of `countSuccesses B t` from the `(t + 1)`-st trial
  `B ⟨t, ht⟩`.
* `hasLaw_countSuccesses`, `hasLaw_countSuccesses_full`: identification of the law of
  `countSuccesses B t` with `TauCeti.Probability.poissonBinomialMeasure`.
* `countSuccesses_prob_zero`, `countSuccesses_prob_self`, `countSuccesses_prob_succ`,
  `countSuccesses_prob_eq_zero_of_lt`: exact boundary masses, recurrence, and out-of-range
  vanishing of the Poisson–binomial probability mass function.
* `sum_countSuccesses_prob_eq_one`: total probability mass identity over `0 ≤ L ≤ t`.
* `countSuccesses_nonvacuity`: explicit non-vacuity witness on a heterogeneous `3`-step Bernoulli
  product space.

## Source correspondence

* Section 6.1 (Count Similarity): `countSuccesses`, `hasLaw_countSuccesses`,
  `hasLaw_countSuccesses_full`.
* Appendix B.1 (Theorem on count similarity): `countSuccesses_prob_zero`,
  `countSuccesses_prob_self`, `countSuccesses_prob_succ`, `countSuccesses_prob_eq_zero_of_lt`,
  `sum_countSuccesses_prob_eq_one`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2502_00302

/-! ### Cumulative success counts and elementary properties -/

/-- The cumulative number of successes in the first `t` trials (indices `s : Fin T` with
`(s : ℕ) < t`) for a sequence of trials `B : Fin T → Ω → ℕ`. -/
def countSuccesses {Ω : Type*} {T : ℕ} (B : Fin T → Ω → ℕ) (t : ℕ) (ω : Ω) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t), B s ω

/-- Before the first trial (`t = 0`), the cumulative success count is zero. -/
@[simp]
theorem countSuccesses_zero {Ω : Type*} {T : ℕ} (B : Fin T → Ω → ℕ) (ω : Ω) :
    countSuccesses B 0 ω = 0 := by
  simp [countSuccesses]

/-- Advancing from `t` to `t + 1` trials (when `t < T`) adds the `(t + 1)`-st trial `B ⟨t, ht⟩`
to the cumulative success count. -/
theorem countSuccesses_succ {Ω : Type*} {T : ℕ} (B : Fin T → Ω → ℕ) {t : ℕ} (ht : t < T)
    (ω : Ω) :
    countSuccesses B (t + 1) ω = countSuccesses B t ω + B ⟨t, ht⟩ ω := by
  unfold countSuccesses
  have hfilt :
      Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t + 1) =
        insert ⟨t, ht⟩ (Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), Nat.add_comm]

/-- Over all `T` trials, the cumulative success count equals the sum of all `T` trials. -/
@[simp]
theorem countSuccesses_full {Ω : Type*} {T : ℕ} (B : Fin T → Ω → ℕ) (ω : Ω) :
    countSuccesses B T ω = ∑ s : Fin T, B s ω := by
  have hfilt : Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < T) = Finset.univ := by
    ext s
    simp
  simp [countSuccesses]

/-- If each trial `B s` is almost-everywhere measurable, then `countSuccesses B t` is
almost-everywhere measurable. -/
theorem countSuccesses_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {B : Fin T → Ω → ℕ} (hB_meas : ∀ s : Fin T, AEMeasurable (B s) P) (t : ℕ) :
    AEMeasurable (countSuccesses B t) P := by
  unfold countSuccesses
  exact Finset.aemeasurable_fun_sum _ fun s _ ↦ hB_meas s

private lemma card_filter_lt_eq {T t : ℕ} (ht : t ≤ T) :
    (Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t)).card = t := by
  symm
  calc
    t = Fintype.card (Fin t) := (Fintype.card_fin t).symm
    _ = (Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t)).card := by
      refine Finset.card_bij
        (fun (b : Fin t) _ ↦ (⟨b.1, Nat.lt_of_lt_of_le b.2 ht⟩ : Fin T))
        (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun s hs ↦ ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma ae_zero_or_one_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {q : unitInterval} (hX : HasLaw X Ber((1 : ℕ), 0, q) P) :
    ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1 := by
  rw [ae_iff]
  have hset : {ω | ¬(X ω = 0 ∨ X ω = 1)} = X ⁻¹' ({0, 1} : Set ℕ)ᶜ := by
    ext ω
    simp
  rw [hset, ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.of_discrete,
    hX.map_eq]
  exact bernoulliMeasure_apply_of_notMem_of_notMem q MeasurableSet.of_discrete
    (by simp) (by simp)

/-- For `t ≤ T`, the cumulative success count `countSuccesses B t` is almost surely at most `t`. -/
theorem countSuccesses_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {B : Fin T → Ω → ℕ} {p : Fin T → unitInterval}
    (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P) {t : ℕ} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, countSuccesses B t ω ≤ t := by
  filter_upwards [ae_all_iff.mpr fun s ↦ ae_zero_or_one_of_hasLaw (hB s)] with ω hω
  unfold countSuccesses
  calc
    ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t), B s ω ≤
        ∑ _s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t), 1 := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rcases hω s with h0 | h1 <;> omega
    _ = (Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t)).card := by simp
    _ = t := card_filter_lt_eq ht

/-- For `t < T`, the cumulative success count `countSuccesses B t` of the first `t` trials is
independent of the next trial `B ⟨t, ht⟩`. -/
theorem indepFun_countSuccesses_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {B : Fin T → Ω → ℕ} (hindep : iIndepFun B P)
    (hB_meas : ∀ s : Fin T, AEMeasurable (B s) P) {t : ℕ} (ht : t < T) :
    IndepFun (countSuccesses B t) (B ⟨t, ht⟩) P := by
  let S : Finset (Fin T) := Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t)
  have hind := hindep.indepFun_finset₀ S {⟨t, ht⟩}
    (Finset.disjoint_singleton_right.mpr (by simp [S])) hB_meas
  let f : (S → ℕ) → ℕ := fun x ↦ ∑ s : S, x s
  let g : (({⟨t, ht⟩} : Finset (Fin T)) → ℕ) → ℕ :=
    fun y ↦ y ⟨⟨t, ht⟩, Finset.mem_singleton_self _⟩
  have hcomp := hind.comp (Measurable.of_discrete (f := f)) (Measurable.of_discrete (f := g))
  have hf : f ∘ (fun ω (s : S) ↦ B s.1 ω) = countSuccesses B t := by
    funext ω
    simp only [Function.comp_apply, f, countSuccesses]
    exact (Finset.sum_subtype S (fun _ ↦ by simp) (fun s ↦ B s ω)).symm
  have hg : g ∘ (fun ω (s : ({⟨t, ht⟩} : Finset (Fin T))) ↦ B s.1 ω) = B ⟨t, ht⟩ := rfl
  rwa [hf, hg] at hcomp

/-! ### Poisson–Binomial law identification -/

/-- The cumulative success count `countSuccesses B t` follows the Poisson–binomial law with
success probabilities `(p s.1)` indexed by `{s : Fin T // (s : ℕ) < t}`. -/
theorem hasLaw_countSuccesses {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {B : Fin T → Ω → ℕ} {p : Fin T → unitInterval}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    (t : ℕ) :
    HasLaw (countSuccesses B t)
      (poissonBinomialMeasure (fun s : {s : Fin T // (s : ℕ) < t} ↦ p s.1)) P := by
  have hindep_sub : iIndepFun (fun s : {s : Fin T // (s : ℕ) < t} ↦ B s.1) P :=
    hindep.precomp Subtype.val_injective
  have hlaw := hindep_sub.hasLaw_sum_poissonBinomialMeasure (fun s ↦ hB s.1)
  have heq : (fun ω ↦ ∑ s : {s : Fin T // (s : ℕ) < t}, B s.1 ω) = countSuccesses B t := by
    funext ω
    unfold countSuccesses
    exact (Finset.sum_subtype (Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t))
      (fun _ ↦ by simp) (fun s ↦ B s ω)).symm
  rwa [heq] at hlaw

/-- Over all `T` trials, `countSuccesses B T` follows the Poisson–binomial law
`poissonBinomialMeasure p`. -/
theorem hasLaw_countSuccesses_full {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {B : Fin T → Ω → ℕ} {p : Fin T → unitInterval}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P) :
    HasLaw (countSuccesses B T) (poissonBinomialMeasure p) P := by
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hB
  have heq : (fun ω ↦ ∑ s : Fin T, B s ω) = countSuccesses B T := by
    funext ω
    exact (countSuccesses_full B ω).symm
  rwa [heq] at hlaw

/-! ### Exact probability mass formulas and recurrence -/

private lemma measureReal_countSuccesses_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} {B : Fin T → Ω → ℕ} {p : Fin T → unitInterval}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    (t L : ℕ) :
    P.real {ω | countSuccesses B t ω = L} =
      (poissonBinomialMeasure (fun s : {s : Fin T // (s : ℕ) < t} ↦ p s.1)).real {L} := by
  have hlaw := hasLaw_countSuccesses hindep hB t
  have hpre : {ω | countSuccesses B t ω = L} = countSuccesses B t ⁻¹' {L} := rfl
  rw [hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable MeasurableSet.of_discrete, hlaw.map_eq]

/-- The probability of zero successes in the first `t` trials is the product of the failure
probabilities `1 - p s` over all `s < t`. -/
theorem countSuccesses_prob_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {B : Fin T → Ω → ℕ} {p : Fin T → unitInterval}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    (t : ℕ) :
    P.real {ω | countSuccesses B t ω = 0} =
      ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t), (1 - (p s : ℝ)) := by
  classical
  rw [measureReal_countSuccesses_eq hindep hB t 0, poissonBinomialMeasure_real_singleton]
  simp only [Finset.powersetCard_zero, Finset.sum_singleton, poissonBinomialWeight_def,
    Finset.prod_empty, Finset.compl_empty, one_mul, NNReal.coe_prod, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq]
  exact (Finset.prod_subtype (Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t))
    (fun _ ↦ by simp) (fun s ↦ 1 - (p s : ℝ))).symm

/-- For `t ≤ T`, the probability of `t` successes in the first `t` trials is the product of the
success probabilities `p s` over all `s < t`. -/
theorem countSuccesses_prob_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {B : Fin T → Ω → ℕ} {p : Fin T → unitInterval}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    {t : ℕ} (ht : t ≤ T) :
    P.real {ω | countSuccesses B t ω = t} =
      ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t), (p s : ℝ) := by
  classical
  have hpow :
      (Finset.univ : Finset {s : Fin T // (s : ℕ) < t}).powersetCard t = {Finset.univ} := by
    have hu : (Finset.univ : Finset {s : Fin T // (s : ℕ) < t}).card = t := by
      rw [Finset.card_univ, Fintype.card_subtype]
      exact card_filter_lt_eq ht
    calc
      (Finset.univ : Finset {s : Fin T // (s : ℕ) < t}).powersetCard t
          = (Finset.univ : Finset {s : Fin T // (s : ℕ) < t}).powersetCard
              (Finset.univ : Finset {s : Fin T // (s : ℕ) < t}).card := by rw [hu]
      _ = {Finset.univ} := Finset.powersetCard_self _
  rw [measureReal_countSuccesses_eq hindep hB t t, poissonBinomialMeasure_real_singleton, hpow]
  simp only [Finset.sum_singleton, poissonBinomialWeight_def, Finset.compl_univ,
    Finset.prod_empty, mul_one, NNReal.coe_prod, unitInterval.coe_toNNReal]
  exact (Finset.prod_subtype (Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t))
    (fun _ ↦ by simp) (fun s ↦ (p s : ℝ))).symm

private lemma measureReal_bernoulli_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {q : unitInterval} (hX : HasLaw X Ber((1 : ℕ), 0, q) P) :
    P.real {ω | X ω = 1} = (q : ℝ) := by
  have hpre : {ω | X ω = 1} = X ⁻¹' {1} := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.of_discrete, hX.map_eq]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem q MeasurableSet.of_discrete
    (by simp) (by simp)

private lemma measureReal_bernoulli_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {q : unitInterval} (hX : HasLaw X Ber((1 : ℕ), 0, q) P) :
    P.real {ω | X ω = 0} = 1 - (q : ℝ) := by
  have hpre : {ω | X ω = 0} = X ⁻¹' {0} := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.of_discrete, hX.map_eq]
  exact bernoulliMeasure_real_apply_of_notMem_of_mem q MeasurableSet.of_discrete
    (by simp) (by simp)

/-- For `2 ≤ t ≤ T` and `1 ≤ L`, the probability of observing `L` successes in the first
`t` trials satisfies the one-step Poisson–binomial recurrence. -/
theorem countSuccesses_prob_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {B : Fin T → Ω → ℕ} {p : Fin T → unitInterval}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    {t L : ℕ} (ht2 : 2 ≤ t) (ht : t ≤ T) (hL1 : 1 ≤ L) :
    P.real {ω | countSuccesses B t ω = L} =
      (p ⟨t - 1, by omega⟩ : ℝ) * P.real {ω | countSuccesses B (t - 1) ω = L - 1} +
        (1 - (p ⟨t - 1, by omega⟩ : ℝ)) * P.real {ω | countSuccesses B (t - 1) ω = L} := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let idx : Fin T := ⟨t - 1, by omega⟩
  let E₁ : Set Ω := {ω | countSuccesses B (t - 1) ω = L - 1 ∧ B idx ω = 1}
  let E₀ : Set Ω := {ω | countSuccesses B (t - 1) ω = L ∧ B idx ω = 0}
  have hae_eq : {ω | countSuccesses B t ω = L} =ᵐ[P] (E₁ ∪ E₀ : Set Ω) := by
    filter_upwards [ae_zero_or_one_of_hasLaw (hB idx)] with ω hω
    have hsucc : countSuccesses B t ω = countSuccesses B (t - 1) ω + B idx ω := by
      have ht_eq : (t - 1) + 1 = t := by omega
      simpa only [ht_eq] using countSuccesses_succ B (t := t - 1) (by omega) ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, E₁, E₀, hsucc]
    rcases hω with h0 | h1
    · simp only [h0, add_zero, zero_ne_one, and_false, and_true, false_or]
    · simp only [h1, one_ne_zero, and_false, and_true, or_false]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have hdisj : Disjoint E₁ E₀ := by
    rw [Set.disjoint_left]
    intro ω h₁ h₀
    have : (1 : ℕ) = 0 := h₁.2.symm.trans h₀.2
    omega
  have hC_meas : AEMeasurable (countSuccesses B (t - 1)) P :=
    countSuccesses_aemeasurable (fun s ↦ (hB s).aemeasurable) (t - 1)
  have hE₀_meas : NullMeasurableSet E₀ P :=
    (hC_meas.nullMeasurable (MeasurableSet.of_discrete : MeasurableSet ({L} : Set ℕ))).inter
      ((hB idx).aemeasurable.nullMeasurable
        (MeasurableSet.of_discrete : MeasurableSet ({0} : Set ℕ)))
  have hind : IndepFun (countSuccesses B (t - 1)) (B idx) P :=
    indepFun_countSuccesses_eval hindep (fun s ↦ (hB s).aemeasurable) (t := t - 1) (by omega)
  have hE₁_eq : E₁ = (countSuccesses B (t - 1)) ⁻¹' {L - 1} ∩ (B idx) ⁻¹' {1} := rfl
  have hE₀_eq : E₀ = (countSuccesses B (t - 1)) ⁻¹' {L} ∩ (B idx) ⁻¹' {0} := rfl
  have hE₁_prob : P.real E₁ =
      P.real {ω | countSuccesses B (t - 1) ω = L - 1} * P.real {ω | B idx ω = 1} := by
    rw [hE₁_eq, measureReal_def,
      hind.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete MeasurableSet.of_discrete,
      ENNReal.toReal_mul]
    rfl
  have hE₀_prob : P.real E₀ =
      P.real {ω | countSuccesses B (t - 1) ω = L} * P.real {ω | B idx ω = 0} := by
    rw [hE₀_eq, measureReal_def,
      hind.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete MeasurableSet.of_discrete,
      ENNReal.toReal_mul]
    rfl
  have hunion : P.real (E₁ ∪ E₀) = P.real E₁ + P.real E₀ := by
    rw [measureReal_def, measure_union₀ hE₀_meas hdisj.aedisjoint,
      ENNReal.toReal_add (measure_ne_top P E₁) (measure_ne_top P E₀)]
    rfl
  rw [measureReal_congr hae_eq, hunion, hE₁_prob, hE₀_prob,
    measureReal_bernoulli_one (hB idx), measureReal_bernoulli_zero (hB idx)]
  ring

/-- For `t ≤ T` and `L ≥ t + 1`, the probability of observing `L` successes in the first `t`
trials is zero. -/
theorem countSuccesses_prob_eq_zero_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {B : Fin T → Ω → ℕ} {p : Fin T → unitInterval}
    (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    {t L : ℕ} (ht : t ≤ T) (hL : t + 1 ≤ L) :
    P.real {ω | countSuccesses B t ω = L} = 0 := by
  have hnull : P {ω | countSuccesses B t ω = L} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (countSuccesses_ae_le hB ht))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    omega
  simp [measureReal_def, hnull]

/-- For `t ≤ T`, the probabilities of observing `L ∈ {0, ..., t}` successes in the first `t`
trials sum to `1`. -/
theorem sum_countSuccesses_prob_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {B : Fin T → Ω → ℕ} {p : Fin T → unitInterval}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    {t : ℕ} (ht : t ≤ T) :
    ∑ L ∈ Finset.range (t + 1), P.real {ω | countSuccesses B t ω = L} = 1 := by
  classical
  have hcard : Fintype.card {s : Fin T // (s : ℕ) < t} = t := by
    rw [Fintype.card_subtype]
    exact card_filter_lt_eq ht
  have hunion : (⋃ L ∈ Finset.range (t + 1), ({L} : Set ℕ)) = Set.Iic t := by
    ext x
    simp
  simp_rw [measureReal_countSuccesses_eq hindep hB t, measureReal_def]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
    ← measure_biUnion_finset (fun L₁ _ L₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete), hunion, ← hcard]
  convert congr_arg ENNReal.toReal
    (poissonBinomialMeasure_Iic_card (fun s : {s : Fin T // (s : ℕ) < t} ↦ p s.1))
  simp

/-! ### Intended-domain non-vacuity witness -/

/-- Intended-domain non-vacuity witness: three independent heterogeneous Bernoulli trials on
`Fin 3 → ℕ` with success probabilities `1 / 2`, `1 / 3`, and `1 / 4` satisfy the mutual
independence and Bernoulli-law hypotheses and yield exact Poisson–binomial probabilities
`1 / 4`, `11 / 24`, `1 / 4`, and `1 / 24` at `t = 3`. -/
theorem countSuccesses_nonvacuity :
    let p : Fin 3 → unitInterval :=
      ![⟨1 / 2, by norm_num⟩, ⟨1 / 3, by norm_num⟩, ⟨1 / 4, by norm_num⟩]
    let P : Measure (Fin 3 → ℕ) := Measure.pi (fun i : Fin 3 ↦ Ber((1 : ℕ), 0, p i))
    let B : Fin 3 → (Fin 3 → ℕ) → ℕ := fun i ω ↦ ω i
    iIndepFun B P ∧ (∀ i : Fin 3, HasLaw (B i) Ber((1 : ℕ), 0, p i) P) ∧
      P.real {ω | countSuccesses B 3 ω = 0} = 1 / 4 ∧
      P.real {ω | countSuccesses B 3 ω = 1} = 11 / 24 ∧
      P.real {ω | countSuccesses B 3 ω = 2} = 1 / 4 ∧
      P.real {ω | countSuccesses B 3 ω = 3} = 1 / 24 := by
  intro p P B
  have hindep : iIndepFun B P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  have hB : ∀ i : Fin 3, HasLaw (B i) Ber((1 : ℕ), 0, p i) P :=
    fun i ↦ (measurePreserving_eval (fun j : Fin 3 ↦ Ber((1 : ℕ), 0, p j)) i).hasLaw
  have h20 : P.real {ω | countSuccesses B 2 ω = 0} = 1 / 3 := by
    rw [countSuccesses_prob_zero hindep hB 2]
    have hfilt : Finset.univ.filter (fun s : Fin 3 ↦ (s : ℕ) < 2) = {0, 1} := by decide
    rw [hfilt, Finset.prod_pair (by decide)]
    norm_num [p]
  have h22 : P.real {ω | countSuccesses B 2 ω = 2} = 1 / 6 := by
    rw [countSuccesses_prob_self hindep hB (by decide)]
    have hfilt : Finset.univ.filter (fun s : Fin 3 ↦ (s : ℕ) < 2) = {0, 1} := by decide
    rw [hfilt, Finset.prod_pair (by decide)]
    norm_num [p]
  have h21 : P.real {ω | countSuccesses B 2 ω = 1} = 1 / 2 := by
    rw [countSuccesses_prob_succ hindep hB (by decide) (by decide) (by decide)]
    have h10 : P.real {ω | countSuccesses B 1 ω = 0} = 1 / 2 := by
      rw [countSuccesses_prob_zero hindep hB 1]
      have hfilt : Finset.univ.filter (fun s : Fin 3 ↦ (s : ℕ) < 1) = {0} := by decide
      rw [hfilt, Finset.prod_singleton]
      norm_num [p]
    have h11 : P.real {ω | countSuccesses B 1 ω = 1} = 1 / 2 := by
      rw [countSuccesses_prob_self hindep hB (by decide)]
      have hfilt : Finset.univ.filter (fun s : Fin 3 ↦ (s : ℕ) < 1) = {0} := by decide
      rw [hfilt, Finset.prod_singleton]
      norm_num [p]
    rw [h10, h11]
    norm_num [p]
  refine ⟨hindep, hB, ?_, ?_, ?_, ?_⟩
  · rw [countSuccesses_prob_zero hindep hB 3]
    have hfilt : Finset.univ.filter (fun s : Fin 3 ↦ (s : ℕ) < 3) = Finset.univ := by decide
    rw [hfilt, Fin.prod_univ_three]
    norm_num [p]
  · rw [countSuccesses_prob_succ hindep hB (by decide) (by decide) (by decide), h20, h21]
    norm_num [p]
  · rw [countSuccesses_prob_succ hindep hB (by decide) (by decide) (by decide), h21, h22]
    norm_num [p]
  · rw [countSuccesses_prob_self hindep hB (by decide)]
    have hfilt : Finset.univ.filter (fun s : Fin 3 ↦ (s : ℕ) < 3) = Finset.univ := by decide
    rw [hfilt, Fin.prod_univ_three]
    norm_num [p]

end Papers.arxiv_2502_00302
