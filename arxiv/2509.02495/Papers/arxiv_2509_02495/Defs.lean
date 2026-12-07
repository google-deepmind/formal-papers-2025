module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Mierzewski, "Probabilistically
   stable revision and comparative probability: a representation theorem and applications",
   arXiv:2509.02495 (v1), https://arxiv.org/abs/2509.02495. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# Probabilistic Stability, Leitgeb's $\tau$-Rule, and Belief Revision Policies

This module formalizes Section 2 of Krzysztof Mierzewski, *Probabilistically stable revision and
comparative probability: a representation theorem and applications* (`arXiv:2509.02495v1`),
covering finite-state event probability and Bayesian conditioning, acceptance rules, Leitgeb's
probabilistic stability and $\tau$-rule, belief revision policies tracking Bayesian conditioning,
probabilistically stable revision operators, and induced non-monotonic consequence relations.

## Main declarations

- `Papers.arxiv_2509_02495.IsRegularProbDist`, `Papers.arxiv_2509_02495.eventProb`,
  `Papers.arxiv_2509_02495.condEventProb`, `Papers.arxiv_2509_02495.condProbDist`: regular
  finite probability distributions, event probabilities, conditional event probabilities, and
  Bayesian conditional probability distributions.
- `Papers.arxiv_2509_02495.AcceptanceRule`, `Papers.arxiv_2509_02495.Accepts`,
  `Papers.arxiv_2509_02495.IsProbStable`, `Papers.arxiv_2509_02495.tauRule`,
  `Papers.arxiv_2509_02495.tauBeliefSet`: acceptance rules, $(\mu, t)$-stability, fixed-odds atom
  characterizations, nestedness of stable sets, and Leitgeb's $\tau$-rule.
- `Papers.arxiv_2509_02495.TracksBayesianConditioning`,
  `Papers.arxiv_2509_02495.inducedRevisionPlan`,
  `Papers.arxiv_2509_02495.inducedRevisionPolicy`,
  `Papers.arxiv_2509_02495.stableRevisionOp`, `Papers.arxiv_2509_02495.tauConseq`: tracking
  Bayesian conditioning, acceptance-induced revision plans/policies, probabilistically stable
  revision operators, and their induced non-monotonic consequence relation.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.02495v1`):

- Section 2 (`main.tex:120-158`), Definitions 1--3:
  `AcceptanceRule`, `Accepts`, `IsProbStable`, `isProbStable_iff_forall_mem_gt`,
  `isProbStable_iff_of_isProbDist`, `isProbStable_subset_or_subset`, `IsProbStable.inter`,
  `tauRule`, `tauBeliefSet`, `isProbStable_tauRule`, `tauRule_subset_of_isProbStable`,
  `tauRule_eq_iff`, `mem_tauBeliefSet_iff_exists_isProbStable`, `sInter_tauBeliefSet`.
- Section 2.1--2.2 (`main.tex:159-226`), Definitions 4--6:
  `TracksBayesianConditioning`, `inducedRevisionPlan`, `inducedRevisionPolicy`,
  `tracksBayesianConditioning_inducedRevisionPolicy`, `stableRevisionOp`, `tauConseq`,
  `stableRevisionOp_eq_tauRule_condProbDist`, `stableRevisionOp_of_eventProb_le_zero`,
  `stableRevisionOp_univ`, `tauConseq_iff_eq_zero_or_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02495

open ProbabilityTheory
open scoped BigOperators

variable {Ω : Type*}

/-! ### Finite-State Event Probability and Bayesian Conditioning -/

/-- A probability distribution on a finite state space is regular if every state has strictly
positive probability mass. -/
@[expose] def IsRegularProbDist [Fintype Ω] (μ : Ω → ℝ) : Prop :=
  IsProbDist μ ∧ ∀ ω, 0 < μ ω

lemma isRegularProbDist_def [Fintype Ω] (μ : Ω → ℝ) :
    IsRegularProbDist μ = (IsProbDist μ ∧ ∀ ω, 0 < μ ω) :=
  rfl

lemma isRegularProbDist_iff [Fintype Ω] {μ : Ω → ℝ} :
    IsRegularProbDist μ ↔ IsProbDist μ ∧ ∀ ω, 0 < μ ω :=
  Iff.rfl

/-- Every regular probability distribution is a probability distribution. -/
lemma IsRegularProbDist.isProbDist [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) :
    IsProbDist μ :=
  hμ.1

/-- Every state has strictly positive mass under a regular probability distribution. -/
lemma IsRegularProbDist.pos [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) (ω : Ω) :
    0 < μ ω :=
  hμ.2 ω

/-- Every state has nonnegative mass under a regular probability distribution. -/
lemma IsRegularProbDist.nonneg [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) (ω : Ω) :
    0 ≤ μ ω :=
  hμ.1.nonneg ω

/-- The masses of a regular probability distribution sum to $1$. -/
lemma IsRegularProbDist.sum_eq_one [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) :
    ∑ ω, μ ω = 1 :=
  hμ.1.sum_eq_one

/-- Any finite state space admitting a regular probability distribution is nonempty. -/
lemma IsRegularProbDist.nonempty [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) :
    Nonempty Ω :=
  hμ.1.nonempty

/-- The probability of an event $A \subseteq \Omega$ under a weight function
$\mu : \Omega \to \mathbb{R}$, defined as $\sum_{\omega \in A} \mu(\omega)$. -/
noncomputable def eventProb [Fintype Ω] (μ : Ω → ℝ) (A : Set Ω) : ℝ := by
  classical exact ∑ ω : Ω, if ω ∈ A then μ ω else 0

lemma eventProb_def [Fintype Ω] (μ : Ω → ℝ) (A : Set Ω) [DecidablePred (· ∈ A)] :
    eventProb μ A = ∑ ω : Ω, if ω ∈ A then μ ω else 0 := by
  unfold eventProb
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs <;> rfl

@[simp]
lemma eventProb_empty [Fintype Ω] (μ : Ω → ℝ) :
    eventProb μ ∅ = 0 := by
  unfold eventProb
  classical simp

lemma eventProb_univ_eq_sum [Fintype Ω] (μ : Ω → ℝ) :
    eventProb μ Set.univ = ∑ ω : Ω, μ ω := by
  unfold eventProb
  classical simp

lemma eventProb_univ [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) :
    eventProb μ Set.univ = 1 := by
  rw [eventProb_univ_eq_sum, hμ.sum_eq_one]

@[simp]
lemma eventProb_singleton [Fintype Ω] (μ : Ω → ℝ) (ω : Ω) :
    eventProb μ {ω} = μ ω := by
  unfold eventProb
  classical simp

lemma eventProb_smul [Fintype Ω] (c : ℝ) (μ : Ω → ℝ) (A : Set Ω) :
    eventProb (fun ω ↦ c * μ ω) A = c * eventProb μ A := by
  unfold eventProb
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs <;> ring

lemma eventProb_div_const [Fintype Ω] (μ : Ω → ℝ) (c : ℝ) (A : Set Ω) :
    eventProb (fun ω ↦ μ ω / c) A = eventProb μ A / c := by
  unfold eventProb
  classical
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs <;> simp

lemma eventProb_add_distrib [Fintype Ω] (μ ν : Ω → ℝ) (A : Set Ω) :
    eventProb (fun ω ↦ μ ω + ν ω) A = eventProb μ A + eventProb ν A := by
  unfold eventProb
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs <;> ring

/-- If $\mu$ is pointwise nonnegative, every event has nonnegative probability. -/
lemma eventProb_nonneg [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Set Ω) :
    0 ≤ eventProb μ A := by
  unfold eventProb
  classical
  refine Finset.sum_nonneg fun ω _ ↦ ?_
  split_ifs
  · exact hμ ω
  · exact le_rfl

/-- Event probability is monotone with respect to set inclusion when $\mu$ is nonnegative. -/
lemma eventProb_mono [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {A B : Set Ω} (hAB : A ⊆ B) :
    eventProb μ A ≤ eventProb μ B := by
  unfold eventProb
  classical
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hA : ω ∈ A
  · simp [hA, hAB hA]
  · by_cases hB : ω ∈ B
    · simp [hA, hB, hμ ω]
    · simp [hA, hB]

/-- Under a strictly positive weight function, event probability is strictly monotone with respect
to strict set inclusion. -/
lemma eventProb_strictMono [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) {A B : Set Ω}
    (hAB : A ⊂ B) : eventProb μ A < eventProb μ B := by
  unfold eventProb
  classical
  obtain ⟨hsub, ω₀, hω₀B, hω₀A⟩ := Set.ssubset_iff_exists.mp hAB
  refine Finset.sum_lt_sum (fun ω _ ↦ ?_) ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
  · by_cases hA : ω ∈ A
    · simp [hA, hsub hA]
    · simp only [hA, ↓reduceIte]
      split_ifs
      · exact (hμ ω).le
      · exact le_rfl
  · simp [hω₀A, hω₀B, hμ ω₀]

/-- The mass of any state $\omega \in A$ is at most the probability of $A$. -/
lemma single_le_eventProb [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {A : Set Ω} {ω : Ω}
    (hω : ω ∈ A) : μ ω ≤ eventProb μ A := by
  simpa using eventProb_mono hμ (Set.singleton_subset_iff.mpr hω)

/-- Event probability is additive across disjoint events. -/
lemma eventProb_union_disjoint [Fintype Ω] (μ : Ω → ℝ) {A B : Set Ω} (hAB : Disjoint A B) :
    eventProb μ (A ∪ B) = eventProb μ A + eventProb μ B := by
  unfold eventProb
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hnot : ¬ (ω ∈ A ∧ ω ∈ B) := fun ⟨hA, hB⟩ ↦ Set.disjoint_left.mp hAB hA hB
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp_all

/-- Finite subadditivity of `eventProb` over an indexed family when $\mu$ is nonnegative. -/
lemma eventProb_iUnion_le [Fintype Ω] {ι : Type*} [Fintype ι] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (X : ι → Set Ω) :
    eventProb μ (⋃ i, X i) ≤ ∑ i : ι, eventProb μ (X i) := by
  unfold eventProb
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hω : ω ∈ ⋃ i, X i
  · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hω
    simp only [hω, ↓reduceIte]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ ?_) (Finset.mem_univ i₀))
    · simp [hi₀]
    · split_ifs
      · exact hμ ω
      · exact le_rfl
  · simp only [hω, ↓reduceIte]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact hμ ω
    · exact le_rfl

lemma eventProb_inter_add_diff [Fintype Ω] (μ : Ω → ℝ) (A B : Set Ω) :
    eventProb μ (A ∩ B) + eventProb μ (A \ B) = eventProb μ A := by
  rw [← eventProb_union_disjoint μ disjoint_inf_sdiff, Set.inter_union_sdiff]

lemma eventProb_diff [Fintype Ω] (μ : Ω → ℝ) {A B : Set Ω} (hBA : B ⊆ A) :
    eventProb μ (A \ B) = eventProb μ A - eventProb μ B := by
  have h := eventProb_inter_add_diff μ A B
  rw [Set.inter_eq_self_of_subset_right hBA] at h
  linarith

lemma eventProb_compl [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Set Ω) :
    eventProb μ Aᶜ = 1 - eventProb μ A := by
  have h := eventProb_diff μ (Set.subset_univ A)
  rw [← Set.compl_eq_univ_sdiff, eventProb_univ hμ] at h
  exact h

lemma eventProb_insert [Fintype Ω] (μ : Ω → ℝ) {A : Set Ω} {ω : Ω} (hω : ω ∉ A) :
    eventProb μ (insert ω A) = μ ω + eventProb μ A := by
  have hdisj : Disjoint ({ω} : Set Ω) A := Set.disjoint_singleton_left.mpr hω
  rw [← Set.singleton_union, eventProb_union_disjoint μ hdisj, eventProb_singleton]

lemma eventProb_union_singleton [Fintype Ω] (μ : Ω → ℝ) {A : Set Ω} {ω : Ω} (hω : ω ∉ A) :
    eventProb μ (A ∪ {ω}) = eventProb μ A + μ ω := by
  rw [Set.union_singleton, eventProb_insert μ hω, add_comm]

lemma eventProb_pair [Fintype Ω] (μ : Ω → ℝ) {x y : Ω} (hxy : x ≠ y) :
    eventProb μ {x, y} = μ x + μ y := by
  rw [eventProb_insert μ (Set.mem_singleton_iff.not.mpr hxy), eventProb_singleton]

/-- For a nonnegative weight function, an event has zero probability if and only if every state in
the event has zero weight. -/
lemma eventProb_eq_zero_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Set Ω) :
    eventProb μ A = 0 ↔ ∀ ω ∈ A, μ ω = 0 := by
  unfold eventProb
  classical
  have hnn : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ (if ω ∈ A then μ ω else 0) := by
    intro ω _
    split_ifs
    · exact hμ ω
    · exact le_rfl
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  simp

/-- For a nonnegative weight function, an event has strictly positive probability if and only if it
contains at least one state of strictly positive weight. -/
lemma eventProb_pos_iff_exists_pos [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Set Ω) :
    0 < eventProb μ A ↔ ∃ ω ∈ A, 0 < μ ω := by
  have hle : 0 ≤ eventProb μ A := eventProb_nonneg hμ A
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_comm, Ne, eventProb_eq_zero_iff hμ]
  push Not
  exact ⟨fun ⟨ω, hωA, hne⟩ ↦ ⟨ω, hωA, lt_of_le_of_ne (hμ ω) (Ne.symm hne)⟩,
    fun ⟨ω, hωA, hpos⟩ ↦ ⟨ω, hωA, ne_of_gt hpos⟩⟩

lemma eventProb_pos_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) (A : Set Ω) :
    0 < eventProb μ A ↔ A.Nonempty := by
  rw [eventProb_pos_iff_exists_pos hμ.nonneg]
  exact ⟨fun ⟨ω, hω, _⟩ ↦ ⟨ω, hω⟩, fun ⟨ω, hω⟩ ↦ ⟨ω, hω, hμ.pos ω⟩⟩

/-- Conditional probability $\mu(A \mid B) = \mu(A \cap B) / \mu(B)$ of event $A$ given event
$B$. -/
@[expose] noncomputable def condEventProb [Fintype Ω] (μ : Ω → ℝ) (A B : Set Ω) : ℝ :=
  eventProb μ (A ∩ B) / eventProb μ B

lemma condEventProb_def [Fintype Ω] (μ : Ω → ℝ) (A B : Set Ω) :
    condEventProb μ A B = eventProb μ (A ∩ B) / eventProb μ B :=
  rfl

/-- The conditional probability distribution $\mu_B$ obtained by Bayesian conditioning of $\mu$ on
$B$, assigning $\mu(\omega) / \mu(B)$ to states $\omega \in B$ and $0$ outside $B$. -/
noncomputable def condProbDist [Fintype Ω] (μ : Ω → ℝ) (B : Set Ω) (ω : Ω) : ℝ := by
  classical exact if ω ∈ B then μ ω / eventProb μ B else 0

lemma condProbDist_def [Fintype Ω] (μ : Ω → ℝ) (B : Set Ω) (ω : Ω) [Decidable (ω ∈ B)] :
    condProbDist μ B ω = if ω ∈ B then μ ω / eventProb μ B else 0 := by
  unfold condProbDist
  split_ifs <;> rfl

lemma condProbDist_of_mem [Fintype Ω] (μ : Ω → ℝ) {B : Set Ω} {ω : Ω} (hω : ω ∈ B) :
    condProbDist μ B ω = μ ω / eventProb μ B := by
  unfold condProbDist
  classical simp [hω]

lemma condProbDist_of_not_mem [Fintype Ω] (μ : Ω → ℝ) {B : Set Ω} {ω : Ω} (hω : ω ∉ B) :
    condProbDist μ B ω = 0 := by
  unfold condProbDist
  classical simp [hω]

@[simp]
lemma eventProb_condProbDist [Fintype Ω] (μ : Ω → ℝ) (A B : Set Ω) :
    eventProb (condProbDist μ B) A = condEventProb μ A B := by
  classical
  simp only [condEventProb_def, eventProb_def, condProbDist_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

lemma condEventProb_condProbDist [Fintype Ω] (μ : Ω → ℝ) (X A Y : Set Ω)
    (hA : 0 < eventProb μ A) :
    condEventProb (condProbDist μ A) X Y = condEventProb μ (X ∩ A) (Y ∩ A) := by
  rw [condEventProb_def, eventProb_condProbDist, eventProb_condProbDist, condEventProb_def,
    condEventProb_def, condEventProb_def]
  have h1 : (X ∩ Y) ∩ A = (X ∩ A) ∩ (Y ∩ A) := by
    ext ω
    simp only [Set.mem_inter_iff]
    tauto
  rw [h1, div_div_div_cancel_right₀ hA.ne']

/-- Conditioning a probability distribution $\mu$ on an event $B$ of strictly positive probability
yields a probability distribution. -/
lemma isProbDist_condProbDist [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {B : Set Ω}
    (hB : 0 < eventProb μ B) : IsProbDist (condProbDist μ B) := by
  rw [isProbDist_iff]
  refine ⟨fun ω ↦ ?_, ?_⟩
  · unfold condProbDist
    classical
    split_ifs
    · exact div_nonneg (hμ.nonneg ω) hB.le
    · exact le_rfl
  · rw [← eventProb_univ_eq_sum, eventProb_condProbDist, condEventProb_def, Set.univ_inter,
      div_self hB.ne']

lemma condProbDist_univ [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) :
    condProbDist μ Set.univ = μ := by
  ext ω
  rw [condProbDist_of_mem μ (Set.mem_univ ω), eventProb_univ hμ, div_one]

/-! ### Section 2: Acceptance Rules, Probabilistic Stability, and Leitgeb's $\tau$-Rule -/

/-- An acceptance rule on a state space $\Omega$ maps each credence function
$\mu : \Omega \to \mathbb{R}$ to the logically strongest accepted proposition
$\alpha(\mu) \subseteq \Omega$. -/
abbrev AcceptanceRule (Ω : Type*) := (Ω → ℝ) → Set Ω

/-- Under an acceptance rule $\alpha$, an agent with credences $\mu$ accepts a proposition
$X \subseteq \Omega$ if and only if $\alpha(\mu) \subseteq X$. -/
@[expose] def Accepts (α : AcceptanceRule Ω) (μ : Ω → ℝ) (X : Set Ω) : Prop :=
  α μ ⊆ X

lemma accepts_def (α : AcceptanceRule Ω) (μ : Ω → ℝ) (X : Set Ω) :
    Accepts α μ X = (α μ ⊆ X) :=
  rfl

@[simp]
lemma accepts_iff (α : AcceptanceRule Ω) (μ : Ω → ℝ) (X : Set Ω) :
    Accepts α μ X ↔ α μ ⊆ X :=
  Iff.rfl

lemma accepts_self (α : AcceptanceRule Ω) (μ : Ω → ℝ) : Accepts α μ (α μ) :=
  Set.Subset.rfl

lemma accepts_univ (α : AcceptanceRule Ω) (μ : Ω → ℝ) : Accepts α μ Set.univ :=
  Set.subset_univ _

lemma Accepts.mono {α : AcceptanceRule Ω} {μ : Ω → ℝ} {X Y : Set Ω}
    (hX : Accepts α μ X) (hXY : X ⊆ Y) : Accepts α μ Y :=
  hX.trans hXY

lemma accepts_inter_iff (α : AcceptanceRule Ω) (μ : Ω → ℝ) (X Y : Set Ω) :
    Accepts α μ (X ∩ Y) ↔ Accepts α μ X ∧ Accepts α μ Y :=
  Set.subset_inter_iff

/-- A nonempty event $X \subseteq \Omega$ is $(\mu, t)$-stable if for every event
$E \subseteq \Omega$ with $X \cap E \neq \emptyset$ and $\mu(E) > 0$, the conditional probability
$\mu(X \mid E)$ exceeds $t$. -/
@[expose] def IsProbStable [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (X : Set Ω) : Prop :=
  X.Nonempty ∧ ∀ E : Set Ω, (X ∩ E).Nonempty → 0 < eventProb μ E → t < condEventProb μ X E

lemma isProbStable_def [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (X : Set Ω) :
    IsProbStable μ t X =
      (X.Nonempty ∧ ∀ E : Set Ω, (X ∩ E).Nonempty → 0 < eventProb μ E → t < condEventProb μ X E) :=
  rfl

lemma isProbStable_iff [Fintype Ω] {μ : Ω → ℝ} {t : ℝ} {X : Set Ω} :
    IsProbStable μ t X ↔
      X.Nonempty ∧ ∀ E : Set Ω, (X ∩ E).Nonempty → 0 < eventProb μ E → t < condEventProb μ X E :=
  Iff.rfl

lemma IsProbStable.nonempty [Fintype Ω] {μ : Ω → ℝ} {t : ℝ} {X : Set Ω}
    (hX : IsProbStable μ t X) : X.Nonempty :=
  hX.1

lemma IsProbStable.condEventProb_gt [Fintype Ω] {μ : Ω → ℝ} {t : ℝ} {X E : Set Ω}
    (hX : IsProbStable μ t X) (hXE : (X ∩ E).Nonempty) (hE : 0 < eventProb μ E) :
    t < condEventProb μ X E :=
  hX.2 E hXE hE

/-- The full sample space $\Omega$ is $(\mu, t)$-stable for any probability distribution $\mu$ and
threshold $t < 1$. -/
lemma isProbStable_univ [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht1 : t < 1) :
    IsProbStable μ t Set.univ := by
  rcases hμ.exists_pos with ⟨ω₀, _⟩
  refine ⟨⟨ω₀, Set.mem_univ ω₀⟩, fun E _ hE ↦ ?_⟩
  rw [condEventProb_def, Set.univ_inter, div_self hE.ne']
  exact ht1

/-- If every element $\omega \in X$ of a nonempty set $X$ satisfies
$\frac{t}{1 - t} \mu(X^c) < \mu(\omega)$, then $X$ is $(\mu, t)$-stable. -/
lemma isProbStable_of_forall_mem_gt [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) {X : Set Ω} (hX : X.Nonempty)
    (h : ∀ ω ∈ X, (t / (1 - t)) * eventProb μ Xᶜ < μ ω) :
    IsProbStable μ t X := by
  refine ⟨hX, fun E ⟨ω, hωX, hωE⟩ hE ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hω : (t / (1 - t)) * eventProb μ Xᶜ < μ ω := h ω hωX
  have hle_inter : μ ω ≤ eventProb μ (X ∩ E) :=
    single_le_eventProb hμ.nonneg ⟨hωX, hωE⟩
  have hle_diff : eventProb μ (E \ X) ≤ eventProb μ Xᶜ :=
    eventProb_mono hμ.nonneg fun x hx ↦ hx.2
  have hmul : (t / (1 - t)) * eventProb μ (E \ X) < eventProb μ (X ∩ E) := by
    have hcoeff : 0 ≤ t / (1 - t) := div_nonneg ht0 h1t.le
    have h1 : (t / (1 - t)) * eventProb μ (E \ X) ≤ (t / (1 - t)) * eventProb μ Xᶜ :=
      mul_le_mul_of_nonneg_left hle_diff hcoeff
    linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ h1t] at hmul
  have hsum : eventProb μ (X ∩ E) + eventProb μ (E \ X) = eventProb μ E := by
    rw [Set.inter_comm, eventProb_inter_add_diff]
  rw [condEventProb_def, lt_div_iff₀ hE]
  nlinarith

lemma mul_add_lt_of_isProbStable [Fintype Ω] {μ : Ω → ℝ} {t : ℝ} {X : Set Ω}
    (hX : IsProbStable μ t X) {ω : Ω} (hω : ω ∈ X) (hpos : 0 < μ ω + eventProb μ Xᶜ) :
    t * (μ ω + eventProb μ Xᶜ) < μ ω := by
  have hnot : ω ∉ Xᶜ := fun hc ↦ hc hω
  have hE_eq : eventProb μ (insert ω Xᶜ) = μ ω + eventProb μ Xᶜ := eventProb_insert μ hnot
  have hXE_eq : X ∩ insert ω Xᶜ = {ω} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hxX, hx⟩ ↦ hx.resolve_right (not_not.mpr hxX),
      fun hx ↦ ⟨hx ▸ hω, Or.inl hx⟩⟩
  have hXE_ne : (X ∩ insert ω Xᶜ).Nonempty := by
    rw [hXE_eq]
    exact Set.singleton_nonempty ω
  have hlt := hX.2 (insert ω Xᶜ) hXE_ne (by linarith)
  rw [condEventProb_def, hXE_eq, eventProb_singleton, hE_eq, lt_div_iff₀ hpos] at hlt
  exact hlt

lemma div_mul_lt_of_isProbStable [Fintype Ω] {μ : Ω → ℝ} {t : ℝ} (ht1 : t < 1) {X : Set Ω}
    (hX : IsProbStable μ t X) {ω : Ω} (hω : ω ∈ X) (hpos : 0 < μ ω + eventProb μ Xᶜ) :
    (t / (1 - t)) * eventProb μ Xᶜ < μ ω := by
  have hlt := mul_add_lt_of_isProbStable hX hω hpos
  rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.mpr ht1)]
  linarith

/-- Atom characterization of probabilistic stability for a regular probability distribution:
$X$ is $(\mu, t)$-stable if and only if $X$ is nonempty and every $\omega \in X$ satisfies
$\frac{t}{1 - t} \mu(X^c) < \mu(\omega)$. -/
lemma isProbStable_iff_forall_mem_gt [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (X : Set Ω) :
    IsProbStable μ t X ↔ X.Nonempty ∧ ∀ ω ∈ X, (t / (1 - t)) * eventProb μ Xᶜ < μ ω := by
  refine ⟨fun hX ↦ ⟨hX.1, fun ω hω ↦ ?_⟩, fun ⟨hX, h⟩ ↦
    isProbStable_of_forall_mem_gt hμ.isProbDist ht0 ht1 hX h⟩
  have hpos : 0 < μ ω + eventProb μ Xᶜ :=
    add_pos_of_pos_of_nonneg (hμ.pos ω) (eventProb_nonneg hμ.nonneg Xᶜ)
  exact div_mul_lt_of_isProbStable ht1 hX hω hpos

/-- Equivalent atom characterization of probabilistic stability in terms of
$t (\mu(\omega) + \mu(X^c)) < \mu(\omega)$. -/
lemma isProbStable_iff_forall_mem_mul_add_lt [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (X : Set Ω) :
    IsProbStable μ t X ↔ X.Nonempty ∧ ∀ ω ∈ X, t * (μ ω + eventProb μ Xᶜ) < μ ω := by
  rw [isProbStable_iff_forall_mem_gt hμ ht0 ht1]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  refine and_congr_right fun _ ↦ forall₂_congr fun ω _ ↦ ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ h1t]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- General characterization of $(\mu, t)$-stability for any probability distribution $\mu$:
a nonempty set $X$ is $(\mu, t)$-stable if and only if either $\mu(X^c) = 0$ or every
$\omega \in X$ satisfies $\frac{t}{1 - t} \mu(X^c) < \mu(\omega)$. -/
lemma isProbStable_iff_of_isProbDist [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (X : Set Ω) :
    IsProbStable μ t X ↔
      X.Nonempty ∧ (eventProb μ Xᶜ = 0 ∨ ∀ ω ∈ X, (t / (1 - t)) * eventProb μ Xᶜ < μ ω) := by
  refine ⟨fun hX ↦ ⟨hX.1, ?_⟩, fun ⟨hX, h⟩ ↦ ?_⟩
  · rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg Xᶜ) with hzero | hpos
    · exact Or.inl hzero.symm
    · refine Or.inr fun ω hω ↦ div_mul_lt_of_isProbStable ht1 hX hω ?_
      linarith [hμ.nonneg ω]
  · rcases h with hzero | hgt
    · refine ⟨hX, fun E _ hE ↦ ?_⟩
      have hdiff : eventProb μ (E \ X) = 0 :=
        le_antisymm (hzero ▸ eventProb_mono hμ.nonneg fun x hx ↦ hx.2)
          (eventProb_nonneg hμ.nonneg (E \ X))
      have hinter : eventProb μ (X ∩ E) = eventProb μ E := by
        have hsum := eventProb_inter_add_diff μ E X
        rw [Set.inter_comm] at hsum
        linarith
      rw [condEventProb_def, hinter, div_self hE.ne']
      exact ht1
    · exact isProbStable_of_forall_mem_gt hμ ht0 ht1 hX hgt

/-- Any two sets satisfying the fixed-odds atom stability inequality for threshold $t \in [1/2, 1)$
are nested under inclusion. -/
lemma subset_or_subset_of_forall_mem_gt [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {A B : Set Ω}
    (hA : ∀ ω ∈ A, (t / (1 - t)) * eventProb μ Aᶜ < μ ω)
    (hB : ∀ ω ∈ B, (t / (1 - t)) * eventProb μ Bᶜ < μ ω) :
    A ⊆ B ∨ B ⊆ A := by
  by_contra! h
  rcases Set.not_subset.mp h.1 with ⟨a, haA, haB⟩
  rcases Set.not_subset.mp h.2 with ⟨b, hbB, hbA⟩
  have h1 : 1 ≤ t / (1 - t) := by
    rw [le_div_iff₀ (sub_pos.mpr ht1)]
    linarith
  have ha : μ b < μ a := by
    have hle : μ b ≤ eventProb μ Aᶜ := single_le_eventProb hμ.nonneg hbA
    have hmul : 1 * μ b ≤ (t / (1 - t)) * eventProb μ Aᶜ :=
      mul_le_mul h1 hle (hμ.nonneg b) (by linarith)
    linarith [hA a haA]
  have hb : μ a < μ b := by
    have hle : μ a ≤ eventProb μ Bᶜ := single_le_eventProb hμ.nonneg haB
    have hmul : 1 * μ a ≤ (t / (1 - t)) * eventProb μ Bᶜ :=
      mul_le_mul h1 hle (hμ.nonneg a) (by linarith)
    linarith [hB b hbB]
  linarith

/-- Under a regular probability distribution and threshold $t \in [1/2, 1)$, any two
$(\mu, t)$-stable sets are nested under set inclusion. -/
lemma isProbStable_subset_or_subset [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {A B : Set Ω}
    (hA : IsProbStable μ t A) (hB : IsProbStable μ t B) :
    A ⊆ B ∨ B ⊆ A := by
  have h0 : 0 ≤ t := by linarith
  exact subset_or_subset_of_forall_mem_gt hμ.isProbDist ht0 ht1
    ((isProbStable_iff_forall_mem_gt hμ h0 ht1 A).mp hA).2
    ((isProbStable_iff_forall_mem_gt hμ h0 ht1 B).mp hB).2

/-- Under a regular probability distribution and threshold $t \in [1/2, 1)$, the intersection of
any two $(\mu, t)$-stable sets is $(\mu, t)$-stable. -/
lemma IsProbStable.inter [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {A B : Set Ω}
    (hA : IsProbStable μ t A) (hB : IsProbStable μ t B) :
    IsProbStable μ t (A ∩ B) := by
  rcases isProbStable_subset_or_subset hμ ht0 ht1 hA hB with hAB | hBA
  · rwa [Set.inter_eq_self_of_subset_left hAB]
  · rwa [Set.inter_eq_self_of_subset_right hBA]

/-- Leitgeb's stability acceptance rule $\tau_t(\mu)$, defined as the intersection of all
$(\mu, t)$-stable events. -/
@[expose] noncomputable def tauRule [Fintype Ω] (t : ℝ) (μ : Ω → ℝ) : Set Ω :=
  ⋂₀ {S : Set Ω | IsProbStable μ t S}

lemma tauRule_def [Fintype Ω] (t : ℝ) (μ : Ω → ℝ) :
    tauRule t μ = ⋂₀ {S : Set Ω | IsProbStable μ t S} :=
  rfl

/-- The belief set $B_\tau(\mu)$ generated by Leitgeb's $\tau$-rule for threshold $t$. -/
@[expose] def tauBeliefSet [Fintype Ω] (t : ℝ) (μ : Ω → ℝ) : Set (Set Ω) :=
  {X : Set Ω | tauRule t μ ⊆ X}

lemma tauBeliefSet_def [Fintype Ω] (t : ℝ) (μ : Ω → ℝ) :
    tauBeliefSet t μ = {X : Set Ω | tauRule t μ ⊆ X} :=
  rfl

@[simp]
lemma mem_tauBeliefSet_iff [Fintype Ω] (t : ℝ) (μ : Ω → ℝ) (X : Set Ω) :
    X ∈ tauBeliefSet t μ ↔ tauRule t μ ⊆ X :=
  Iff.rfl

/-- The intersection of all propositions in $B_\tau(\mu)$ recovers $\tau_t(\mu)$. -/
@[simp]
lemma sInter_tauBeliefSet [Fintype Ω] (t : ℝ) (μ : Ω → ℝ) :
    ⋂₀ (tauBeliefSet t μ) = tauRule t μ := by
  refine Set.Subset.antisymm (Set.sInter_subset_of_mem Set.Subset.rfl) ?_
  exact Set.subset_sInter fun X hX ↦ hX

/-- The strongest stable set $\tau_t(\mu)$ is contained in every $(\mu, t)$-stable event. -/
lemma tauRule_subset_of_isProbStable [Fintype Ω] {μ : Ω → ℝ} {t : ℝ} {S : Set Ω}
    (hS : IsProbStable μ t S) : tauRule t μ ⊆ S :=
  Set.sInter_subset_of_mem hS

private lemma exists_min_of_directed {s : Finset (Set Ω)} (hs : s.Nonempty)
    (hdir : ∀ A ∈ s, ∀ B ∈ s, A ⊆ B ∨ B ⊆ A) :
    ∃ M ∈ s, ∀ A ∈ s, M ⊆ A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert B s hBs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨B, Finset.mem_singleton_self B, fun A hA ↦ by
        rcases Finset.mem_singleton.mp hA with rfl
        exact Set.Subset.rfl⟩
    · obtain ⟨M, hMs, hMle⟩ := ih hsne (fun A hA C hC ↦
        hdir A (Finset.mem_insert_of_mem hA) C (Finset.mem_insert_of_mem hC))
      rcases hdir B (Finset.mem_insert_self B s) M (Finset.mem_insert_of_mem hMs) with hBM | hMB
      · refine ⟨B, Finset.mem_insert_self B s, fun A hA ↦ ?_⟩
        rcases Finset.mem_insert.mp hA with rfl | hAs
        · exact Set.Subset.rfl
        · exact hBM.trans (hMle A hAs)
      · refine ⟨M, Finset.mem_insert_of_mem hMs, fun A hA ↦ ?_⟩
        rcases Finset.mem_insert.mp hA with rfl | hAs
        · exact hMB
        · exact hMle A hAs

private lemma exists_min_atom_stable [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    ∃ M : Set Ω,
      (M.Nonempty ∧ ∀ ω ∈ M, (t / (1 - t)) * eventProb μ Mᶜ < μ ω) ∧
      (∀ S : Set Ω, IsProbStable μ t S → M ⊆ S) := by
  classical
  let P : Set Ω → Prop := fun S ↦ S.Nonempty ∧ ∀ ω ∈ S, (t / (1 - t)) * eventProb μ Sᶜ < μ ω
  let s : Finset (Set Ω) := Finset.univ.filter P
  let supp : Set Ω := {ω : Ω | 0 < μ ω}
  have hsupp_ne : supp.Nonempty := hμ.exists_pos
  have hsupp_compl : eventProb μ suppᶜ = 0 := by
    rw [eventProb_eq_zero_iff hμ.nonneg]
    intro ω hω
    exact le_antisymm (not_lt.mp hω) (hμ.nonneg ω)
  have hsupp_P : P supp := by
    refine ⟨hsupp_ne, fun ω hω ↦ ?_⟩
    rw [hsupp_compl, mul_zero]
    exact hω
  have hs_ne : s.Nonempty := ⟨supp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp_P⟩⟩
  have hdir : ∀ A ∈ s, ∀ B ∈ s, A ⊆ B ∨ B ⊆ A := fun A hA B hB ↦
    subset_or_subset_of_forall_mem_gt hμ ht0 ht1
      (Finset.mem_filter.mp hA).2.2 (Finset.mem_filter.mp hB).2.2
  obtain ⟨M, hMs, hMmin⟩ := exists_min_of_directed hs_ne hdir
  have hMP : P M := (Finset.mem_filter.mp hMs).2
  refine ⟨M, hMP, fun S hS ↦ ?_⟩
  have h0 : 0 ≤ t := by linarith
  rcases (isProbStable_iff_of_isProbDist hμ h0 ht1 S).mp hS with ⟨hSne, hzero | hSgt⟩
  · have hM_sub_supp : M ⊆ supp :=
      hMmin supp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp_P⟩)
    have hsupp_sub_S : supp ⊆ S := by
      intro ω hω
      by_contra hnot
      have hzero_ω : μ ω = 0 := (eventProb_eq_zero_iff hμ.nonneg Sᶜ).mp hzero ω hnot
      linarith [show 0 < μ ω from hω]
    exact hM_sub_supp.trans hsupp_sub_S
  · exact hMmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hSne, hSgt⟩⟩)

/-- For any probability distribution $\mu$ and threshold $t \in [1/2, 1)$, the strongest stable set
$\tau_t(\mu)$ is nonempty and satisfies the fixed-odds atom stability inequality. -/
lemma tauRule_nonempty_and_forall_mem_gt [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    (tauRule t μ).Nonempty ∧
      ∀ ω ∈ tauRule t μ, (t / (1 - t)) * eventProb μ (tauRule t μ)ᶜ < μ ω := by
  obtain ⟨M, hMP, hMmin⟩ := exists_min_atom_stable hμ ht0 ht1
  have h0 : 0 ≤ t := by linarith
  have hM_stable : IsProbStable μ t M := isProbStable_of_forall_mem_gt hμ h0 ht1 hMP.1 hMP.2
  have h_eq : tauRule t μ = M :=
    Set.Subset.antisymm (tauRule_subset_of_isProbStable hM_stable)
      (Set.subset_sInter fun S hS ↦ hMmin S hS)
  rwa [h_eq]

/-- Every state in $\tau_t(\mu)$ has strictly positive probability mass. -/
lemma pos_of_mem_tauRule [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {ω : Ω} (hω : ω ∈ tauRule t μ) :
    0 < μ ω := by
  obtain ⟨_, hgt⟩ := tauRule_nonempty_and_forall_mem_gt hμ ht0 ht1
  have hnonneg : 0 ≤ (t / (1 - t)) * eventProb μ (tauRule t μ)ᶜ :=
    mul_nonneg (div_nonneg (by linarith) (sub_pos.mpr ht1).le)
      (eventProb_nonneg hμ.nonneg _)
  linarith [hgt ω hω]

/-- For any probability distribution $\mu$ and threshold $t \in [1/2, 1)$, $\tau_t(\mu)$ is itself
$(\mu, t)$-stable. -/
lemma isProbStable_tauRule [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    IsProbStable μ t (tauRule t μ) := by
  have h0 : 0 ≤ t := by linarith
  obtain ⟨hne, hgt⟩ := tauRule_nonempty_and_forall_mem_gt hμ ht0 ht1
  exact isProbStable_of_forall_mem_gt hμ h0 ht1 hne hgt

/-- Characterization of $\tau_t(\mu)$ by the fixed-odds atom inequality and minimality among
nonempty proper subsets. -/
lemma tauRule_eq_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (B : Set Ω) :
    tauRule t μ = B ↔
      B.Nonempty ∧
      (∀ ω ∈ B, (t / (1 - t)) * eventProb μ Bᶜ < μ ω) ∧
      (∀ X ⊂ B, X.Nonempty → ∃ ω ∈ X, μ ω ≤ (t / (1 - t)) * eventProb μ Xᶜ) := by
  have h0 : 0 ≤ t := by linarith
  refine ⟨?_, ?_⟩
  · rintro rfl
    obtain ⟨hne, hgt⟩ := tauRule_nonempty_and_forall_mem_gt hμ ht0 ht1
    refine ⟨hne, hgt, fun X hX hXne ↦ ?_⟩
    by_contra! hall
    have hX_stable : IsProbStable μ t X := isProbStable_of_forall_mem_gt hμ h0 ht1 hXne hall
    exact hX.not_subset (tauRule_subset_of_isProbStable hX_stable)
  · rintro ⟨hBne, hBgt, hBmin⟩
    have hB_stable : IsProbStable μ t B := isProbStable_of_forall_mem_gt hμ h0 ht1 hBne hBgt
    have hsub : tauRule t μ ⊆ B := tauRule_subset_of_isProbStable hB_stable
    by_contra hne
    have hssub : tauRule t μ ⊂ B := ssubset_of_subset_of_ne hsub hne
    obtain ⟨htau_ne, htau_gt⟩ := tauRule_nonempty_and_forall_mem_gt hμ ht0 ht1
    obtain ⟨ω, hω, hle⟩ := hBmin (tauRule t μ) hssub htau_ne
    linarith [htau_gt ω hω]

/-- A proposition $X$ belongs to the $\tau$-generated belief set $B_\tau(\mu)$ if and only if $X$
is entailed by some $(\mu, t)$-stable proposition $A$. -/
lemma mem_tauBeliefSet_iff_exists_isProbStable [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (X : Set Ω) :
    X ∈ tauBeliefSet t μ ↔ ∃ A : Set Ω, IsProbStable μ t A ∧ A ⊆ X := by
  refine ⟨fun hX ↦ ⟨tauRule t μ, isProbStable_tauRule hμ ht0 ht1, hX⟩, ?_⟩
  rintro ⟨A, hA, hAX⟩
  exact (tauRule_subset_of_isProbStable hA).trans hAX

/-! ### Section 2.1--2.2: Tracking Conditioning and Probabilistically Stable Revision -/

/-- A belief revision policy $F$ based on an acceptance rule $\alpha$ tracks Bayesian conditioning
if $F(\mu, E) = \alpha(\mu_E)$ for every probability distribution $\mu$ and every event $E$ with
$\mu(E) > 0$. -/
@[expose] def TracksBayesianConditioning [Fintype Ω] (α : AcceptanceRule Ω)
    (F : (Ω → ℝ) → Set Ω → Set Ω) : Prop :=
  ∀ (μ : Ω → ℝ) (E : Set Ω), IsProbDist μ → 0 < eventProb μ E → F μ E = α (condProbDist μ E)

lemma tracksBayesianConditioning_def [Fintype Ω] (α : AcceptanceRule Ω)
    (F : (Ω → ℝ) → Set Ω → Set Ω) :
    TracksBayesianConditioning α F =
      (∀ (μ : Ω → ℝ) (E : Set Ω), IsProbDist μ → 0 < eventProb μ E →
        F μ E = α (condProbDist μ E)) :=
  rfl

/-- The $\alpha$-induced belief revision plan $r^\alpha_\mu$ generated by $\mu$, mapping each
positive-probability event $E$ to $\alpha(\mu_E)$ and nonpositive-probability events to
$\emptyset$. -/
@[expose] noncomputable def inducedRevisionPlan [Fintype Ω] (α : AcceptanceRule Ω) (μ : Ω → ℝ)
    (E : Set Ω) : Set Ω := by
  classical exact if 0 < eventProb μ E then α (condProbDist μ E) else ∅

lemma inducedRevisionPlan_def [Fintype Ω] (α : AcceptanceRule Ω) (μ : Ω → ℝ) (E : Set Ω)
    [Decidable (0 < eventProb μ E)] :
    inducedRevisionPlan α μ E = if 0 < eventProb μ E then α (condProbDist μ E) else ∅ := by
  unfold inducedRevisionPlan
  split_ifs <;> rfl

lemma inducedRevisionPlan_of_pos [Fintype Ω] (α : AcceptanceRule Ω) {μ : Ω → ℝ} {E : Set Ω}
    (hE : 0 < eventProb μ E) :
    inducedRevisionPlan α μ E = α (condProbDist μ E) := by
  unfold inducedRevisionPlan
  classical simp [hE]

lemma inducedRevisionPlan_of_le_zero [Fintype Ω] (α : AcceptanceRule Ω) {μ : Ω → ℝ} {E : Set Ω}
    (hE : eventProb μ E ≤ 0) :
    inducedRevisionPlan α μ E = ∅ := by
  unfold inducedRevisionPlan
  have hnot : ¬ (0 < eventProb μ E) := not_lt.mpr hE
  classical simp [hnot]

/-- The $\alpha$-induced belief revision policy $r^\alpha(\mu, E) = r^\alpha_\mu(E)$. -/
@[expose] noncomputable def inducedRevisionPolicy [Fintype Ω] (α : AcceptanceRule Ω) :
    (Ω → ℝ) → Set Ω → Set Ω :=
  inducedRevisionPlan α

lemma inducedRevisionPolicy_def [Fintype Ω] (α : AcceptanceRule Ω) :
    inducedRevisionPolicy α = inducedRevisionPlan α :=
  rfl

@[simp]
lemma inducedRevisionPolicy_apply [Fintype Ω] (α : AcceptanceRule Ω) (μ : Ω → ℝ) (E : Set Ω) :
    inducedRevisionPolicy α μ E = inducedRevisionPlan α μ E :=
  rfl

/-- For any acceptance rule $\alpha$, the $\alpha$-induced belief revision policy tracks Bayesian
conditioning. -/
theorem tracksBayesianConditioning_inducedRevisionPolicy [Fintype Ω] (α : AcceptanceRule Ω) :
    TracksBayesianConditioning α (inducedRevisionPolicy α) := by
  intro μ E _ hE
  exact inducedRevisionPlan_of_pos α hE

/-- The probabilistically stable revision operator $\sigma_{\mu, t}$ generated by $\mu$ and
threshold $t$, sending $E$ to $\tau_t(\mu_E)$ when $\mu(E) > 0$ and to $\emptyset$ otherwise. -/
@[expose] noncomputable def stableRevisionOp [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (E : Set Ω) : Set Ω :=
  inducedRevisionPlan (tauRule t) μ E

lemma stableRevisionOp_def [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (E : Set Ω) :
    stableRevisionOp μ t E = inducedRevisionPlan (tauRule t) μ E :=
  rfl

/-- On any event $E$ with $\mu(E) > 0$, $\sigma_{\mu, t}(E) = \tau_t(\mu_E)$. -/
lemma stableRevisionOp_eq_tauRule_condProbDist [Fintype Ω] {μ : Ω → ℝ} (t : ℝ) {E : Set Ω}
    (hE : 0 < eventProb μ E) :
    stableRevisionOp μ t E = tauRule t (condProbDist μ E) :=
  inducedRevisionPlan_of_pos (tauRule t) hE

/-- On any event $E$ with $\mu(E) \le 0$, $\sigma_{\mu, t}(E) = \emptyset$. -/
lemma stableRevisionOp_of_eventProb_le_zero [Fintype Ω] {μ : Ω → ℝ} (t : ℝ) {E : Set Ω}
    (hE : eventProb μ E ≤ 0) :
    stableRevisionOp μ t E = ∅ :=
  inducedRevisionPlan_of_le_zero (tauRule t) hE

@[simp]
lemma stableRevisionOp_empty [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) :
    stableRevisionOp μ t ∅ = ∅ :=
  stableRevisionOp_of_eventProb_le_zero t (by simp)

/-- Conditioning on the full sample space $\Omega$ under a probability distribution $\mu$ recovers
the unconditional strongest stable set $\tau_t(\mu)$. -/
lemma stableRevisionOp_univ [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) (t : ℝ) :
    stableRevisionOp μ t Set.univ = tauRule t μ := by
  have hpos : 0 < eventProb μ Set.univ := by
    rw [eventProb_univ hμ]
    exact zero_lt_one
  rw [stableRevisionOp_eq_tauRule_condProbDist t hpos, condProbDist_univ hμ]

/-- Every state selected by $\sigma_{\mu, t}(E)$ belongs to $E$ and has strictly positive prior
mass. -/
lemma mem_and_pos_of_mem_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {E : Set Ω} {ω : Ω} (hω : ω ∈ stableRevisionOp μ t E) :
    ω ∈ E ∧ 0 < μ ω := by
  rcases le_or_gt (eventProb μ E) 0 with hle | hpos
  · rw [stableRevisionOp_of_eventProb_le_zero t hle] at hω
    exact False.elim hω
  · rw [stableRevisionOp_eq_tauRule_condProbDist t hpos] at hω
    have hpos_cond : 0 < condProbDist μ E ω :=
      pos_of_mem_tauRule (isProbDist_condProbDist hμ hpos) ht0 ht1 hω
    have hmem : ω ∈ E := by
      by_contra hnot
      rw [condProbDist_of_not_mem μ hnot] at hpos_cond
      exact lt_irrefl 0 hpos_cond
    rw [condProbDist_of_mem μ hmem, div_pos_iff_of_pos_right hpos] at hpos_cond
    exact ⟨hmem, hpos_cond⟩

/-- For any probability distribution $\mu$ and threshold $t \in [1/2, 1)$,
$\sigma_{\mu, t}(E) \subseteq E$ holds for every event $E$. -/
lemma stableRevisionOp_subset [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (E : Set Ω) :
    stableRevisionOp μ t E ⊆ E :=
  fun _ hω ↦ (mem_and_pos_of_mem_stableRevisionOp hμ ht0 ht1 hω).1

/-- For any probability distribution $\mu$ and threshold $t \in [1/2, 1)$, $\sigma_{\mu, t}(E)$ is
nonempty if and only if $\mu(E) > 0$. -/
lemma stableRevisionOp_nonempty_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (E : Set Ω) :
    (stableRevisionOp μ t E).Nonempty ↔ 0 < eventProb μ E := by
  refine ⟨fun ⟨ω, hω⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨hωE, hμω⟩ := mem_and_pos_of_mem_stableRevisionOp hμ ht0 ht1 hω
    exact lt_of_lt_of_le hμω (single_le_eventProb hμ.nonneg hωE)
  · rw [stableRevisionOp_eq_tauRule_condProbDist t hpos]
    exact (tauRule_nonempty_and_forall_mem_gt (isProbDist_condProbDist hμ hpos) ht0 ht1).1

/-- For any probability distribution $\mu$ and threshold $t \in [1/2, 1)$,
$\sigma_{\mu, t}(E) = \emptyset$ if and only if $\mu(E) = 0$. -/
lemma stableRevisionOp_eq_empty_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (E : Set Ω) :
    stableRevisionOp μ t E = ∅ ↔ eventProb μ E = 0 := by
  rw [← Set.not_nonempty_iff_eq_empty, stableRevisionOp_nonempty_iff hμ ht0 ht1, not_lt]
  exact ⟨fun h ↦ le_antisymm h (eventProb_nonneg hμ.nonneg E), fun h ↦ h.le⟩

/-- The non-monotonic consequence relation $A \mathrel{\mid\!\sim_{\mu, t}} B$ induced by the
probabilistically stable revision operator $\sigma_{\mu, t}$. -/
@[expose] def tauConseq [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (A B : Set Ω) : Prop :=
  stableRevisionOp μ t A ⊆ B

lemma tauConseq_def [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (A B : Set Ω) :
    tauConseq μ t A B = (stableRevisionOp μ t A ⊆ B) :=
  rfl

@[simp]
lemma tauConseq_iff [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (A B : Set Ω) :
    tauConseq μ t A B ↔ stableRevisionOp μ t A ⊆ B :=
  Iff.rfl

/-- Semantic Ramsey-test characterization of $A \mathrel{\mid\!\sim_{\mu, t}} B$: either
$\mu(A) = 0$ or $\tau_t(\mu_A) \subseteq B$. -/
lemma tauConseq_iff_eq_zero_or_subset [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) (t : ℝ)
    (A B : Set Ω) :
    tauConseq μ t A B ↔ eventProb μ A = 0 ∨ tauRule t (condProbDist μ A) ⊆ B := by
  rw [tauConseq_iff]
  rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg A) with hzero | hpos
  · simp [stableRevisionOp_of_eventProb_le_zero t hzero.symm.le, hzero.symm]
  · simp [stableRevisionOp_eq_tauRule_condProbDist t hpos, hpos.ne']

end Papers.arxiv_2509_02495
