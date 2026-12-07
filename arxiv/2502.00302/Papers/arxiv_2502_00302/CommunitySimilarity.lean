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

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2502_00302.CountSimilarity
public import Papers.arxiv_2502_00302.DurationSimilarity

/-!
# Same-Community Probability and Temporal Partition Similarity

This module formalizes Section 6.2 and Appendix B.3 (`\label{prop:prob_same_community_each_time}`)
of He, Sandel, Wipf, Cucuringu, Mitani, and Reinert, *Learning to Fuse Temporal Proximity Networks:
A Case Study in Chimpanzee Social Interactions* (`arXiv:2502.00302v3`), under standard Lean axioms.

Given a finite set `s : Finset V` of co-existing nodes at time step `t` partitioned into
communities `P : Finpartition s`, a uniform random permutation of `s` induces a Bernoulli indicator
for two distinct nodes `i ≠ j` sharing a community, with success probability
`∑ C ∈ P.parts, (|C| * (|C| - 1)) / (|s| * (|s| - 1))`. Combining this per-step law with the
Poisson–binomial and longest-run results yields the significance distributions for count similarity
and duration similarity across a sequence of community partitions.

## Main declarations

* `sameCommunityProb`, `sameCommunityProb_nonneg`, `sameCommunityProb_le_one`,
  `sameCommunityProbUnit`: the same-community probability `p_{i,j}^t ∈ [0, 1]` for a finite
  partition `P : Finpartition s`.
* `sameCommunityIndicator`, `hasLaw_sameCommunityIndicator`: exact Bernoulli law of the
  same-community indicator for distinct nodes under uniform random partition assignment.
* `countSimilarity_hasLaw_of_partitions`, `durationSimilarity_recurrence_of_partitions`:
  end-to-end application of the count and duration similarity recurrences to temporal sequences of
  community partitions.
* `communitySimilarity_nonvacuity_example`: concrete verification on a four-node network split
  into two equal communities of size two (`p_{i,j}^t = 1 / 3`).

## Source correspondence

* Section 6.2 (Node Similarity via Community Identities): `countSimilarity_hasLaw_of_partitions`,
  `durationSimilarity_recurrence_of_partitions`.
* Appendix B.3 (`\label{prop:prob_same_community_each_time}`): `sameCommunityProb`,
  `sameCommunityProb_nonneg`, `sameCommunityProb_le_one`, `sameCommunityProbUnit`,
  `sameCommunityIndicator`, `hasLaw_sameCommunityIndicator`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_00302

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

/-! ### Same-Community Probability for a Finite Partition -/

/-- The probability `p_{i,j}^t = ∑ C ∈ P.parts, (|C| (|C| - 1)) / (|s| (|s| - 1))` that two
distinct nodes in `s` belong to the same community under a uniform random assignment of the `|s|`
nodes to the community slots of `P : Finpartition s`. -/
def sameCommunityProb {V : Type*} [DecidableEq V] (s : Finset V) (P : Finpartition s) : ℝ :=
  ∑ C ∈ P.parts, ((C.card : ℝ) * ((C.card : ℝ) - 1)) / ((s.card : ℝ) * ((s.card : ℝ) - 1))

/-- Unfolding formula for `sameCommunityProb`. -/
lemma sameCommunityProb_def {V : Type*} [DecidableEq V] (s : Finset V) (P : Finpartition s) :
    sameCommunityProb s P =
      ∑ C ∈ P.parts, ((C.card : ℝ) * ((C.card : ℝ) - 1)) / ((s.card : ℝ) * ((s.card : ℝ) - 1)) :=
  rfl

/-- The same-community probability `sameCommunityProb s P` is always nonnegative. -/
theorem sameCommunityProb_nonneg {V : Type*} [DecidableEq V] (s : Finset V) (P : Finpartition s) :
    0 ≤ sameCommunityProb s P := by
  rw [sameCommunityProb_def]
  refine Finset.sum_nonneg fun C hC ↦ ?_
  have hC1 : (1 : ℝ) ≤ (C.card : ℝ) := by
    exact_mod_cast (P.nonempty_of_mem_parts hC).card_pos
  have hnum : 0 ≤ (C.card : ℝ) * ((C.card : ℝ) - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hC1)
  have hden : 0 ≤ (s.card : ℝ) * ((s.card : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos s.card with hs0 | hs1
    · simp [hs0]
    · have hs1' : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs1
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hs1')
  exact div_nonneg hnum hden

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, (f i) ^ 2 ≤ (∑ i ∈ S, f i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a S)
    have hS0 : 0 ≤ ∑ i ∈ S, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- The same-community probability `sameCommunityProb s P` is at most `1`. -/
theorem sameCommunityProb_le_one {V : Type*} [DecidableEq V] (s : Finset V) (P : Finpartition s) :
    sameCommunityProb s P ≤ 1 := by
  by_cases hs2 : 2 ≤ s.card
  · have hs_gt1 : (1 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs2
    have hden : 0 < (s.card : ℝ) * ((s.card : ℝ) - 1) :=
      mul_pos (by linarith) (by linarith)
    rw [sameCommunityProb_def, ← Finset.sum_div, div_le_one hden]
    have hsum_card : ∑ C ∈ P.parts, (C.card : ℝ) = (s.card : ℝ) := by
      exact_mod_cast P.sum_card_parts
    have hsq : ∑ C ∈ P.parts, (C.card : ℝ) ^ 2 ≤ (∑ C ∈ P.parts, (C.card : ℝ)) ^ 2 :=
      sum_sq_le_sq_sum_nonneg P.parts (fun C ↦ (C.card : ℝ)) fun C _ ↦ Nat.cast_nonneg _
    have hexp :
        ∑ C ∈ P.parts, (C.card : ℝ) * ((C.card : ℝ) - 1) =
          (∑ C ∈ P.parts, (C.card : ℝ) ^ 2) - ∑ C ∈ P.parts, (C.card : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      ring
    rw [hexp, hsum_card] at *
    nlinarith
  · have hs_lt2 : s.card = 0 ∨ s.card = 1 := by omega
    rw [sameCommunityProb_def]
    rcases hs_lt2 with hs0 | hs1
    · simp [hs0]
    · simp [hs1]

/-- The same-community probability packaged as an element of `unitInterval`. -/
def sameCommunityProbUnit {V : Type*} [DecidableEq V] (s : Finset V) (P : Finpartition s) : I :=
  ⟨sameCommunityProb s P, ⟨sameCommunityProb_nonneg s P, sameCommunityProb_le_one s P⟩⟩

@[simp]
theorem coe_sameCommunityProbUnit {V : Type*} [DecidableEq V] (s : Finset V) (P : Finpartition s) :
    (sameCommunityProbUnit s P : ℝ) = sameCommunityProb s P :=
  rfl

/-! ### Exact Bernoulli Law Under Uniform Partition Assignment -/

/-- The binary indicator (`1` if `π i` and `π j` lie in the same part of `P`, `0` otherwise)
under a permutation `π : Equiv.Perm s` of the active node set `s`. -/
def sameCommunityIndicator {V : Type*} [DecidableEq V] {s : Finset V} (P : Finpartition s)
    (i j : s) (π : Equiv.Perm s) : ℕ :=
  if P.part (π i).1 = P.part (π j).1 then 1 else 0

private def distinctPairSwap {α : Type*} [DecidableEq α] (a₁ b₁ a₂ b₂ : α) : Equiv.Perm α :=
  let τ₁ := Equiv.swap a₁ a₂
  let τ₂ := Equiv.swap (τ₁ b₁) b₂
  τ₂ * τ₁

private lemma distinctPairSwap_apply_left {α : Type*} [DecidableEq α] {a₁ b₁ a₂ b₂ : α}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    distinctPairSwap a₁ b₁ a₂ b₂ a₁ = a₂ := by
  dsimp only [distinctPairSwap, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Equiv.swap_apply_left]
  have hne1 : a₂ ≠ Equiv.swap a₁ a₂ b₁ := by
    intro heq
    have h1' : Equiv.swap a₁ a₂ a₁ = Equiv.swap a₁ a₂ b₁ :=
      (Equiv.swap_apply_left a₁ a₂).trans heq
    exact h₁ ((Equiv.swap a₁ a₂).injective h1')
  exact Equiv.swap_apply_of_ne_of_ne hne1 h₂

private lemma distinctPairSwap_apply_right {α : Type*} [DecidableEq α] (a₁ b₁ a₂ b₂ : α) :
    distinctPairSwap a₁ b₁ a₂ b₂ b₁ = b₂ := by
  dsimp only [distinctPairSwap, Equiv.Perm.coe_mul, Function.comp_apply]
  exact Equiv.swap_apply_left _ _

private lemma card_perm_pair_eq {α : Type*} [Fintype α] [DecidableEq α] {i j : α} (hij : i ≠ j)
    {a b : α} (hab : a ≠ b) :
    (Finset.univ.filter (fun π : Equiv.Perm α ↦ π i = a ∧ π j = b)).card =
      (Finset.univ.filter (fun π : Equiv.Perm α ↦ π i = i ∧ π j = j)).card := by
  let τ := distinctPairSwap i j a b
  refine Finset.card_bij
    (fun π _ ↦ τ.symm * π)
    (fun π hπ ↦ ?_)
    (fun π₁ _ π₂ _ h ↦ mul_left_cancel h)
    (fun m hm ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hπ.1, hπ.2]
    exact ⟨(Equiv.symm_apply_eq τ).mpr (distinctPairSwap_apply_left hij hab).symm,
      (Equiv.symm_apply_eq τ).mpr (distinctPairSwap_apply_right i j a b).symm⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    refine ⟨τ * m, ⟨?_, ?_⟩, inv_mul_cancel_left τ m⟩
    · rw [Equiv.Perm.mul_apply, hm.1]
      exact distinctPairSwap_apply_left hij hab
    · rw [Equiv.Perm.mul_apply, hm.2]
      exact distinctPairSwap_apply_right i j a b

private lemma card_distinct_pairs {α : Type*} [Fintype α] [DecidableEq α] :
    (Finset.univ.filter (fun p : α × α ↦ p.1 ≠ p.2)).card =
      Fintype.card α * (Fintype.card α - 1) := by
  have hdiag : (Finset.univ.filter (fun p : α × α ↦ p.1 = p.2)).card = Fintype.card α := by
    refine Finset.card_bij
      (fun p _ ↦ p.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        ext
        · exact h
        · exact hp₁.symm.trans (h.trans hp₂))
      (fun a _ ↦ ⟨(a, a), by simp, rfl⟩)
  have hsum := Finset.card_filter_add_card_filter_not (fun p : α × α ↦ p.1 = p.2)
    (s := (Finset.univ : Finset (α × α)))
  rw [hdiag, Finset.card_univ, Fintype.card_prod] at hsum
  rw [Nat.mul_sub_left_distrib, mul_one]
  exact Nat.eq_sub_of_add_eq' hsum

private lemma card_same_part_distinct_pairs {V : Type*} [DecidableEq V] {s : Finset V}
    (P : Finpartition s) :
    (Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2 ∧ P.part p.1.1 = P.part p.2.1)).card =
      ∑ C ∈ P.parts, C.card * (C.card - 1) := by
  classical
  have hbi :
      Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2 ∧ P.part p.1.1 = P.part p.2.1) =
        P.parts.biUnion (fun C ↦
          Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2 ∧ p.1.1 ∈ C ∧ p.2.1 ∈ C)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hab, hpart⟩
      refine ⟨P.part a.1, P.part_mem.2 a.2, hab, P.mem_part a.2, ?_⟩
      rw [hpart]
      exact P.mem_part b.2
    · rintro ⟨C, hC, hab, haC, hbC⟩
      exact ⟨hab, (P.part_eq_of_mem hC haC).trans (P.part_eq_of_mem hC hbC).symm⟩
  have hdisj :
      (P.parts : Set (Finset V)).PairwiseDisjoint (fun C ↦
        Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2 ∧ p.1.1 ∈ C ∧ p.2.1 ∈ C)) := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hC₁ hC₂ hne) hp₁.2.1 hp₂.2.1
  rw [hbi, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hcardC :
      (Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2 ∧ p.1.1 ∈ C ∧ p.2.1 ∈ C)).card =
        (Finset.univ.filter (fun q : C × C ↦ q.1 ≠ q.2)).card := by
    refine Finset.card_bij
      (fun p hp ↦
        let hp' := (Finset.mem_filter.mp hp).2
        (⟨⟨p.1.1, hp'.2.1⟩, ⟨p.2.1, hp'.2.2⟩⟩ : C × C))
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro h
      apply hp.1
      exact Subtype.ext (Subtype.mk.inj h)
    · have h1 := congrArg (Subtype.val ∘ Prod.fst) h
      have h2 := congrArg (Subtype.val ∘ Prod.snd) h
      dsimp only [Function.comp_apply] at h1 h2
      ext <;> simp [h1, h2]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hsub := P.le hC
      refine ⟨(⟨q.1.1, hsub q.1.2⟩, ⟨q.2.1, hsub q.2.2⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, q.1.2, q.2.2]
        refine ⟨fun h ↦ hq ?_, trivial⟩
        exact Subtype.ext (Subtype.mk.inj h)
      · ext <;> rfl
  rw [hcardC, card_distinct_pairs, Fintype.card_coe]

/-- Under a uniform random permutation of `s`, the indicator that two distinct nodes `i ≠ j` share
a community in `P : Finpartition s` follows the Bernoulli distribution with success probability
`sameCommunityProbUnit s P`. -/
theorem hasLaw_sameCommunityIndicator {V : Type*} [DecidableEq V] {s : Finset V}
    {mPerm : MeasurableSpace (Equiv.Perm s)} (hdisc : ∀ S : Set (Equiv.Perm s), MeasurableSet S)
    (P : Finpartition s) (hs : 2 ≤ s.card) {i j : s} (hij : i ≠ j) :
    HasLaw (sameCommunityIndicator P i j)
      Ber((1 : ℕ), 0, sameCommunityProbUnit s P)
      (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm s))) := by
  let μ : Measure (Equiv.Perm s) :=
    Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm s))
  have : MeasurableSingletonClass (Equiv.Perm s) := ⟨fun _ ↦ hdisc _⟩
  have hmeas : Measurable (sameCommunityIndicator P i j) := fun S _ ↦ hdisc _
  refine ⟨hmeas.aemeasurable, ?_⟩
  let stabCard : ℕ :=
    (Finset.univ.filter (fun π : Equiv.Perm s ↦ π i = i ∧ π j = j)).card
  have hstab_pos : 0 < stabCard :=
    Finset.card_pos.mpr ⟨Equiv.refl s, by simp⟩
  have htotal :
      Fintype.card (Equiv.Perm s) = (s.card * (s.card - 1)) * stabCard := by
    have huniv :
        (Finset.univ : Finset (Equiv.Perm s)) =
          (Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2)).biUnion
            (fun p ↦ Finset.univ.filter (fun π : Equiv.Perm s ↦ π i = p.1 ∧ π j = p.2)) := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨(π i, π j), fun h ↦ hij (π.injective h), rfl, rfl⟩
    have hdisj :
        ((Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2) : Finset (s × s)) :
          Set (s × s)).PairwiseDisjoint
          (fun p ↦ Finset.univ.filter (fun π : Equiv.Perm s ↦ π i = p.1 ∧ π j = p.2)) := by
      intro p₁ _ p₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro π hπ₁ hπ₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
      apply hne
      ext <;> simp [← hπ₁.1, ← hπ₂.1, ← hπ₁.2, ← hπ₂.2]
    calc
      Fintype.card (Equiv.Perm s) =
          ((Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2)).biUnion
            (fun p ↦ Finset.univ.filter (fun π : Equiv.Perm s ↦ π i = p.1 ∧ π j = p.2))).card := by
        rw [← huniv, Finset.card_univ]
      _ = ∑ p ∈ Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2),
            (Finset.univ.filter (fun π : Equiv.Perm s ↦ π i = p.1 ∧ π j = p.2)).card :=
        Finset.card_biUnion hdisj
      _ = ∑ _p ∈ Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2), stabCard := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        exact card_perm_pair_eq hij (Finset.mem_filter.mp hp).2
      _ = (Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2)).card * stabCard := by simp
      _ = (s.card * (s.card - 1)) * stabCard := by
        rw [card_distinct_pairs, Fintype.card_coe]
  have hsame :
      (Finset.univ.filter (fun π : Equiv.Perm s ↦ P.part (π i).1 = P.part (π j).1)).card =
        (∑ C ∈ P.parts, C.card * (C.card - 1)) * stabCard := by
    let D := Finset.univ.filter (fun p : s × s ↦ p.1 ≠ p.2 ∧ P.part p.1.1 = P.part p.2.1)
    have hbi :
        Finset.univ.filter (fun π : Equiv.Perm s ↦ P.part (π i).1 = P.part (π j).1) =
          D.biUnion
            (fun p ↦ Finset.univ.filter (fun π : Equiv.Perm s ↦ π i = p.1 ∧ π j = p.2)) := by
      ext π
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hpart
        exact ⟨(π i, π j), ⟨fun h ↦ hij (π.injective h), hpart⟩, rfl, rfl⟩
      · rintro ⟨p, ⟨_, hpart⟩, hp1, hp2⟩
        rw [hp1, hp2]
        exact hpart
    have hdisj :
        (D : Set (s × s)).PairwiseDisjoint
          (fun p ↦ Finset.univ.filter (fun π : Equiv.Perm s ↦ π i = p.1 ∧ π j = p.2)) := by
      intro p₁ _ p₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro π hπ₁ hπ₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
      apply hne
      ext <;> simp [← hπ₁.1, ← hπ₂.1, ← hπ₁.2, ← hπ₂.2]
    calc
      (Finset.univ.filter (fun π : Equiv.Perm s ↦ P.part (π i).1 = P.part (π j).1)).card
          = ∑ p ∈ D,
              (Finset.univ.filter (fun π : Equiv.Perm s ↦ π i = p.1 ∧ π j = p.2)).card := by
        rw [hbi, Finset.card_biUnion hdisj]
      _ = ∑ _p ∈ D, stabCard := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        exact card_perm_pair_eq hij (Finset.mem_filter.mp hp).2.1
      _ = D.card * stabCard := by simp
      _ = (∑ C ∈ P.parts, C.card * (C.card - 1)) * stabCard := by
        rw [card_same_part_distinct_pairs P]
  have hreal_one : μ.real {π | sameCommunityIndicator P i j π = 1} = sameCommunityProb s P := by
    have hset :
        {π : Equiv.Perm s | sameCommunityIndicator P i j π = 1} =
          ↑(Finset.univ.filter (fun π : Equiv.Perm s ↦ P.part (π i).1 = P.part (π j).1)) := by
      ext π
      simp [sameCommunityIndicator]
    rw [hset, measureReal_def, Measure.uniformOfFinset_apply]
    simp only [Finset.mem_coe, Finset.filter_univ_mem, Finset.card_univ, ENNReal.toReal_div,
      ENNReal.toReal_natCast, hsame, htotal]
    have hstab_ne : (stabCard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hstab_pos.ne'
    have hs_gt1 : (1 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs
    have hden_ne : (s.card : ℝ) * ((s.card : ℝ) - 1) ≠ 0 :=
      mul_ne_zero (by linarith) (by linarith)
    have hsub_cast : ((s.card - 1 : ℕ) : ℝ) = (s.card : ℝ) - 1 :=
      (Nat.cast_sub (le_of_lt hs)).trans (by simp)
    have hnum_cast :
        ((∑ C ∈ P.parts, C.card * (C.card - 1) : ℕ) : ℝ) =
          ∑ C ∈ P.parts, (C.card : ℝ) * ((C.card : ℝ) - 1) := by
      push_cast
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hC_sub : ((C.card - 1 : ℕ) : ℝ) = (C.card : ℝ) - 1 :=
        (Nat.cast_sub (P.nonempty_of_mem_parts hC).card_pos).trans (by simp)
      rw [hC_sub]
    rw [sameCommunityProb_def, ← Finset.sum_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      hnum_cast, hsub_cast, div_eq_div_iff (mul_ne_zero hden_ne hstab_ne) hden_ne]
    ring
  have hprob_μ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
    exact ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top _)
  have hmap_one : μ.map (sameCommunityIndicator P i j) {1} =
      unitInterval.toNNReal (sameCommunityProbUnit s P) := by
    rw [Measure.map_apply hmeas MeasurableSet.of_discrete]
    have hpre : sameCommunityIndicator P i j ⁻¹' {1} =
        {π | sameCommunityIndicator P i j π = 1} := rfl
    rw [hpre]
    have hfin : μ {π | sameCommunityIndicator P i j π = 1} ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hreal_one]
    exact (ENNReal.ofReal_eq_coe_nnreal (sameCommunityProb_nonneg s P)).trans rfl
  refine eq_bernoulliMeasure (fun S hS h1 h0 ↦ ?_) (fun S hS h1 hn0 ↦ ?_)
    (fun S hS hn1 h0 ↦ ?_) (fun S hS hn1 hn0 ↦ ?_)
  · have huniv : ∀ π, sameCommunityIndicator P i j π ∈ S := by
      intro π
      dsimp only [sameCommunityIndicator]
      split_ifs <;> assumption
    rw [Measure.map_apply hmeas hS,
      Set.preimage_eq_univ_iff.mpr (Set.range_subset_iff.mpr huniv), measure_univ]
  · have hpre : sameCommunityIndicator P i j ⁻¹' S =
        sameCommunityIndicator P i j ⁻¹' {1} := by
      ext π
      simp only [Set.mem_preimage, Set.mem_singleton_iff, sameCommunityIndicator]
      split_ifs with h
      · simp [h1]
      · simp [hn0]
    rw [Measure.map_apply hmeas hS, hpre, ← Measure.map_apply hmeas MeasurableSet.of_discrete]
    exact hmap_one
  · have hcomp : (sameCommunityIndicator P i j ⁻¹' S)ᶜ =
        sameCommunityIndicator P i j ⁻¹' {1} := by
      ext π
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, sameCommunityIndicator]
      split_ifs with h
      · simp [hn1]
      · simp [h0]
    have h1_eq : μ (sameCommunityIndicator P i j ⁻¹' {1}) =
        unitInterval.toNNReal (sameCommunityProbUnit s P) := by
      simpa [Measure.map_apply hmeas MeasurableSet.of_discrete] using hmap_one
    have hsum_c :
        μ (sameCommunityIndicator P i j ⁻¹' S) +
          (unitInterval.toNNReal (sameCommunityProbUnit s P) : ℝ≥0∞) = 1 := by
      calc
        μ (sameCommunityIndicator P i j ⁻¹' S) +
            (unitInterval.toNNReal (sameCommunityProbUnit s P) : ℝ≥0∞) =
            μ (sameCommunityIndicator P i j ⁻¹' S) + μ (sameCommunityIndicator P i j ⁻¹' S)ᶜ := by
          rw [hcomp, h1_eq]
        _ = 1 := by rw [measure_add_measure_compl (hmeas hS), measure_univ]
    have hle1 : unitInterval.toNNReal (sameCommunityProbUnit s P) ≤ 1 := by
      exact_mod_cast (sameCommunityProbUnit s P).2.2
    rw [Measure.map_apply hmeas hS, ENNReal.eq_sub_of_add_eq (by simp) hsum_c,
      ← ENNReal.coe_one, ← ENNReal.coe_sub]
    congr 1
    ext
    rw [NNReal.coe_sub hle1, NNReal.coe_one, unitInterval.coe_toNNReal]
    rfl
  · have hemp : sameCommunityIndicator P i j ⁻¹' S = ∅ := by
      ext π
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, sameCommunityIndicator]
      split_ifs <;> assumption
    rw [Measure.map_apply hmeas hS, hemp, measure_empty]

/-! ### End-to-End Temporal Partition Similarity Applications -/

/-- For a temporal sequence of co-existing active node sets `s t` and community partitions
`P_part t : Finpartition (s t)`, if the same-community indicators `B t` are mutually independent
across time steps with Bernoulli laws given by `sameCommunityProbUnit (s t) (P_part t)`, then the
count similarity `countSuccesses B T` has the Poisson–binomial distribution with those success
probabilities. -/
theorem countSimilarity_hasLaw_of_partitions {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ} (s : Fin T → Finset V) (P_part : ∀ t : Fin T, Finpartition (s t))
    {B : Fin T → Ω → ℕ} (hindep : iIndepFun B P)
    (hB : ∀ t : Fin T, HasLaw (B t) Ber((1 : ℕ), 0, sameCommunityProbUnit (s t) (P_part t)) P) :
    HasLaw (countSuccesses B T)
      (poissonBinomialMeasure (fun t : Fin T ↦ sameCommunityProbUnit (s t) (P_part t))) P :=
  hasLaw_countSuccesses_full hindep hB

/-- Under the same temporal partition model (`4 ≤ T`), the duration similarity `longestRun B t`
satisfies the exact three-part recurrence with per-step success probabilities
`sameCommunityProb (s k) (P_part k)`. -/
theorem durationSimilarity_recurrence_of_partitions {V Ω : Type*} [DecidableEq V]
    [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ} (s : Fin T → Finset V)
    (P_part : ∀ t : Fin T, Finpartition (s t)) {B : Fin T → Ω → ℕ} (hindep : iIndepFun B P)
    (hB : ∀ t : Fin T, HasLaw (B t) Ber((1 : ℕ), 0, sameCommunityProbUnit (s t) (P_part t)) P)
    {t L : ℕ} (ht4 : 4 ≤ t) (ht : t ≤ T) (hL2 : 2 ≤ L) (hL : L ≤ t - 2) :
    P.real {ω | longestRun B t ω = L} =
      (∑ l ∈ Finset.range (L + 1), P.real {ω | longestRun B (t - L - 1) ω = l}) *
        (1 - sameCommunityProb (s ⟨t - L - 1, by omega⟩) (P_part ⟨t - L - 1, by omega⟩)) *
        (∏ k ∈ (Finset.Ico (t - L) t).attach,
          sameCommunityProb (s ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩)
            (P_part ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩)) +
      (∑ r ∈ (Finset.Ico (t - L + 1) t).attach,
        (1 - sameCommunityProb (s ⟨r.1 - 1, by have := Finset.mem_Ico.mp r.2; omega⟩)
          (P_part ⟨r.1 - 1, by have := Finset.mem_Ico.mp r.2; omega⟩)) *
          (∏ k ∈ (Finset.Ico r.1 t).attach,
            sameCommunityProb (s ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩)
              (P_part ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩)) *
          P.real {ω | longestRun B (r.1 - 1) ω = L}) +
      (1 - sameCommunityProb (s ⟨t - 1, by omega⟩) (P_part ⟨t - 1, by omega⟩)) *
        P.real {ω | longestRun B (t - 1) ω = L} :=
  longestRun_prob_recurrence hindep hB ht4 ht hL2 hL

/-! ### Non-Vacuity Verification on a Four-Node Two-Community Partition -/

/-- Intended-domain verification on `V = Fin 4` partitioned into `{0, 1}` and `{2, 3}`:
`sameCommunityProb` evaluates to `(2 * 1 + 2 * 1) / (4 * 3) = 1 / 3` and the uniform-permutation
indicator has law `Ber(1, 0, 1 / 3)`. -/
theorem communitySimilarity_nonvacuity_example :
    let s : Finset (Fin 4) := Finset.univ
    let parts : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
    let P : Finpartition s :=
      { parts := parts
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro a ha b hb hab
          simp only [parts, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · decide
          · decide
          · exact absurd rfl hab
        sup_parts := by decide
        bot_notMem := by decide }
    sameCommunityProb s P = 1 / 3 ∧
      @HasLaw (Equiv.Perm s) ℕ ⊤ _
        (sameCommunityIndicator P ⟨0, Finset.mem_univ _⟩ ⟨1, Finset.mem_univ _⟩)
        Ber((1 : ℕ), 0, sameCommunityProbUnit s P)
        (@Measure.uniformOfFinset (Equiv.Perm s) ⊤ (Finset.univ : Finset (Equiv.Perm s))) := by
  intro s parts P
  refine ⟨?_, hasLaw_sameCommunityIndicator (mPerm := ⊤) (fun _ ↦ trivial) P (by decide)
    (by decide)⟩
  rw [sameCommunityProb_def]
  have hne : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} := by decide
  have hcards : ({0, 1} : Finset (Fin 4)).card = 2 ∧ ({2, 3} : Finset (Fin 4)).card = 2 := by
    decide
  have hscard : s.card = 4 := by decide
  simp only [P, parts, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
    hcards.1, hcards.2, hscard]
  norm_num

end Papers.arxiv_2502_00302
