module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Reza Rastegar, "Growing Avoiders from the Right: An Operator-Theoretic Approach",
   arXiv:2511.06118, https://arxiv.org/abs/2511.06118v4. Original paper copyright (c) 2025 Reza
   Rastegar, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2511_06118.RightInsertion
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Order

/-!
# Frontiers and State Space for Classical Pattern Avoidance

This module formalizes Definitions `def:frontier-v` and `def:state-space-v` together with Lemmas
`lem:frontier-finite-sound`, `lem:frontier-intervals`, `lem:legal-preserves-Av`, and
`lem:frontier-monotone` from Sections 2.2–2.3 of `arXiv:2511.06118`.

## Main declarations

- `Papers.arxiv_2511_06118.IsPartialOccurrence`: `(k - 1)`-partial occurrence of `v` in `π`.
- `Papers.arxiv_2511_06118.forbiddenRanks`, `Papers.arxiv_2511_06118.frontier`,
  `Papers.arxiv_2511_06118.allForbiddenRanks`, `Papers.arxiv_2511_06118.legalRanks`:
  forbidden rank sets, the pruned frontier `𝓕_v(π)`, total forbidden ranks, and legal ranks
  (`def:frontier-v`).
- `Papers.arxiv_2511_06118.card_frontier_le`,
  `Papers.arxiv_2511_06118.mem_legalRanks_iff_avoidsPattern_rightInsert`,
  `Papers.arxiv_2511_06118.avoidsPattern_rightInsert_of_notMem_allForbiddenRanks`:
  finiteness bound `|𝓕_v(π)| ≤ n.choose (k - 1)` and avoidance soundness
  (`lem:frontier-finite-sound`).
- `Papers.arxiv_2511_06118.forbiddenRanks_nonempty`,
  `Papers.arxiv_2511_06118.forbiddenRanks_eq_Icc`,
  `Papers.arxiv_2511_06118.forbiddenRanks_eq_empty_or_Icc`: nonemptiness and contiguous interval
  structure of forbidden rank sets (`lem:frontier-intervals`).
- `Papers.arxiv_2511_06118.AvoidanceState`: the state space `X_v` of `v`-avoiding
  permutations with length, frontier size, admissible ranks, and legal step transition
  (`def:state-space-v`, `lem:legal-preserves-Av`), equipped with `Countable`, `DecidableEq`, and
  finite length-bounded sublevel sets.
- `Papers.arxiv_2511_06118.frontier_monotone_of_rightInsert`,
  `Papers.arxiv_2511_06118.AvoidanceState.frontierSize_le_step`: monotonicity of the frontier
  and its cardinality under legal right insertions (`lem:frontier-monotone`).

## Source correspondence

- `main6_fixed_continuity_issue.tex`:
  - `def:frontier-v`: `IsPartialOccurrence`, `forbiddenRanks`, `frontier`, `allForbiddenRanks`,
    `legalRanks`.
  - `lem:frontier-finite-sound`: `card_frontier_le`, `mem_legalRanks_iff_avoidsPattern_rightInsert`,
    `avoidsPattern_rightInsert_of_notMem_allForbiddenRanks`.
  - `lem:frontier-intervals`: `forbiddenRanks_nonempty`, `forbiddenRanks_eq_Icc`,
    `forbiddenRanks_eq_empty_or_Icc`.
  - `def:state-space-v`, `lem:legal-preserves-Av`: `AvoidanceState`, `AvoidanceState.step`,
    `AvoidanceState.card_admissibleRanks_le`.
  - `lem:frontier-monotone`: `forbiddenRanks_liftPartialEmb`, `frontier_monotone_of_rightInsert`,
    `AvoidanceState.frontierSize_le_step`.
-/

@[expose] public section

namespace Papers.arxiv_2511_06118

open Equiv (Perm)

section FrontierDefs

/-- Prefix index `i : Fin (v.size - 1)` embedded into `Fin v.size`. -/
def prefixIdx (v : PatternPerm) (i : Fin (v.size - 1)) : Fin v.size :=
  ⟨i.val, Nat.lt_trans i.isLt (Nat.sub_lt v.size_pos zero_lt_one)⟩

/-- Final index `v.size - 1` inside `Fin v.size`. -/
def lastIdx (v : PatternPerm) : Fin v.size :=
  ⟨v.size - 1, Nat.sub_lt v.size_pos zero_lt_one⟩

@[simp] theorem prefixIdx_val (v : PatternPerm) (i : Fin (v.size - 1)) :
    (prefixIdx v i).val = i.val := rfl

@[simp] theorem lastIdx_val (v : PatternPerm) :
    (lastIdx v).val = v.size - 1 := rfl

theorem prefixIdx_lt_lastIdx (v : PatternPerm) (i : Fin (v.size - 1)) :
    prefixIdx v i < lastIdx v := i.isLt

/-- Extend a `(k - 1)`-tuple `p : Fin (v.size - 1) ↪o Fin n` by appending `Fin.last n` at
`lastIdx v`. -/
def extendPartialEmb (v : PatternPerm) {n : ℕ} (p : Fin (v.size - 1) ↪o Fin n) :
    Fin v.size ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ if hj : j.val < v.size - 1 then (p ⟨j.val, hj⟩).castSucc else Fin.last n)
    (fun a b hab ↦ by
      have ha_lt : a.val < v.size - 1 := by
        have := b.isLt; change a.val < b.val at hab; omega
      simp only [ha_lt, ↓reduceDIte]
      split_ifs with hb_lt
      · exact Fin.castSucc_lt_castSucc_iff.mpr (p.strictMono (by exact hab))
      · exact Fin.castSucc_lt_last _)

theorem extendPartialEmb_apply (v : PatternPerm) {n : ℕ}
    (p : Fin (v.size - 1) ↪o Fin n) (j : Fin v.size) :
    extendPartialEmb v p j =
      if hj : j.val < v.size - 1 then (p ⟨j.val, hj⟩).castSucc else Fin.last n := rfl

@[simp] theorem extendPartialEmb_prefixIdx (v : PatternPerm) {n : ℕ}
    (p : Fin (v.size - 1) ↪o Fin n) (i : Fin (v.size - 1)) :
    extendPartialEmb v p (prefixIdx v i) = (p i).castSucc := by
  rw [extendPartialEmb_apply]
  simp [prefixIdx]

@[simp] theorem extendPartialEmb_lastIdx (v : PatternPerm) {n : ℕ}
    (p : Fin (v.size - 1) ↪o Fin n) :
    extendPartialEmb v p (lastIdx v) = Fin.last n := by
  rw [extendPartialEmb_apply]
  simp [lastIdx]

/-- A `(k - 1)`-partial occurrence of `v` in `π : Perm (Fin n)` (`def:frontier-v`): a strictly
increasing `(v.size - 1)`-tuple `p` of indices in `Fin n` along which `π` is order-isomorphic to
the prefix `(v_0, …, v_{k-2})`. -/
def IsPartialOccurrence (v : PatternPerm) {n : ℕ} (π : Perm (Fin n))
    (p : Fin (v.size - 1) ↪o Fin n) : Prop :=
  IsOrderIsomorphic (fun i ↦ π (p i)) (fun i ↦ v.perm (prefixIdx v i))

theorem isPartialOccurrence_def (v : PatternPerm) {n : ℕ} (π : Perm (Fin n))
    (p : Fin (v.size - 1) ↪o Fin n) :
    IsPartialOccurrence v π p ↔
      IsOrderIsomorphic (fun i ↦ π (p i)) (fun i ↦ v.perm (prefixIdx v i)) := Iff.rfl

/-- Forbidden rank set `J_π(p) ⊆ Fin (n + 1)` (`def:frontier-v`): ranks `r` whose right insertion
completes `(p, Fin.last n)` into a full occurrence of `v`. -/
noncomputable def forbiddenRanks (v : PatternPerm) {n : ℕ} (π : Perm (Fin n))
    (p : Fin (v.size - 1) ↪o Fin n) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun r ↦
    IsOrderIsomorphic (fun j ↦ rightInsert π r (extendPartialEmb v p j)) v.perm

@[simp] theorem mem_forbiddenRanks_iff (v : PatternPerm) {n : ℕ} (π : Perm (Fin n))
    (p : Fin (v.size - 1) ↪o Fin n) (r : Fin (n + 1)) :
    r ∈ forbiddenRanks v π p ↔
      IsOrderIsomorphic (fun j ↦ rightInsert π r (extendPartialEmb v p j)) v.perm := by
  classical
  simp [forbiddenRanks]

/-- The pruned frontier `𝓕_v(π)` (`def:frontier-v`): `(k - 1)`-partial occurrences of `v` in `π`
whose forbidden rank set is nonempty. -/
noncomputable def frontier (v : PatternPerm) {n : ℕ} (π : Perm (Fin n)) :
    Finset (Fin (v.size - 1) ↪o Fin n) := by
  classical
  exact Finset.univ.filter fun p ↦ IsPartialOccurrence v π p ∧ (forbiddenRanks v π p).Nonempty

@[simp] theorem mem_frontier_iff (v : PatternPerm) {n : ℕ} (π : Perm (Fin n))
    (p : Fin (v.size - 1) ↪o Fin n) :
    p ∈ frontier v π ↔ IsPartialOccurrence v π p ∧ (forbiddenRanks v π p).Nonempty := by
  classical
  simp [frontier]

/-- Union `Forb_v(π)` of forbidden rank sets over all frontier partial occurrences. -/
noncomputable def allForbiddenRanks (v : PatternPerm) {n : ℕ} (π : Perm (Fin n)) :
    Finset (Fin (n + 1)) :=
  (frontier v π).biUnion (forbiddenRanks v π)

/-- Frontier-legal ranks `A_v(π) = Fin (n + 1) \ Forb_v(π)` (`def:frontier-v`). -/
noncomputable def legalRanks (v : PatternPerm) {n : ℕ} (π : Perm (Fin n)) :
    Finset (Fin (n + 1)) :=
  Finset.univ \ allForbiddenRanks v π

@[simp] theorem mem_legalRanks_iff (v : PatternPerm) {n : ℕ} (π : Perm (Fin n))
    (r : Fin (n + 1)) :
    r ∈ legalRanks v π ↔ r ∉ allForbiddenRanks v π := by
  simp [legalRanks]

end FrontierDefs

section FrontierSoundness

private def embToFinset {k n : ℕ} (p : Fin k ↪o Fin n) : Finset (Fin n) :=
  Finset.univ.image p

private lemma embToFinset_mem_powersetCard {k n : ℕ} (p : Fin k ↪o Fin n) :
    embToFinset p ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [embToFinset, Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin]

private lemma embToFinset_injective {k n : ℕ} :
    Function.Injective (embToFinset (k := k) (n := n)) := by
  intro p q hpq
  have hval : ∀ m : ℕ, ∀ (hm : m < k), p ⟨m, hm⟩ = q ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      have hp_mem : p ⟨m, hm⟩ ∈ embToFinset q := by
        rw [← hpq]; exact Finset.mem_image_of_mem p (Finset.mem_univ _)
      rcases Finset.mem_image.mp hp_mem with ⟨j, _, hj_eq⟩
      have hq_mem : q ⟨m, hm⟩ ∈ embToFinset p := by
        rw [hpq]; exact Finset.mem_image_of_mem q (Finset.mem_univ _)
      rcases Finset.mem_image.mp hq_mem with ⟨l, _, hl_eq⟩
      have hj_ge : m ≤ j.val := by
        by_contra hlt
        push Not at hlt
        have heq_j : p j = q j := ih j.val hlt j.isLt
        have hlt_p : p j < p ⟨m, hm⟩ := p.strictMono hlt
        rw [heq_j, hj_eq] at hlt_p
        exact lt_irrefl _ hlt_p
      have hl_ge : m ≤ l.val := by
        by_contra hlt
        push Not at hlt
        have heq_l : p l = q l := ih l.val hlt l.isLt
        have hlt_q : q l < q ⟨m, hm⟩ := q.strictMono hlt
        rw [heq_l] at hl_eq
        rw [hl_eq] at hlt_q
        exact lt_irrefl _ hlt_q
      have hle1 : q ⟨m, hm⟩ ≤ p ⟨m, hm⟩ := by
        rw [← hj_eq]; exact q.monotone hj_ge
      have hle2 : p ⟨m, hm⟩ ≤ q ⟨m, hm⟩ := by
        rw [← hl_eq]; exact p.monotone hl_ge
      exact le_antisymm hle2 hle1
  ext i
  exact congrArg Fin.val (hval i.val i.isLt)

/-- **Lemma `lem:frontier-finite-sound` (1)**: the frontier `𝓕_v(π)` has cardinality at most
`n.choose (v.size - 1)` (and is finite as a `Finset`). -/
theorem card_frontier_le (v : PatternPerm) {n : ℕ} (π : Perm (Fin n)) :
    (frontier v π).card ≤ n.choose (v.size - 1) := by
  calc
    (frontier v π).card
      ≤ ((Finset.univ : Finset (Fin n)).powersetCard (v.size - 1)).card :=
        Finset.card_le_card_of_injOn embToFinset
          (fun p _ ↦ embToFinset_mem_powersetCard p)
          (fun _ _ _ _ h ↦ embToFinset_injective h)
    _ = n.choose (v.size - 1) := by simp

/-- **Lemma `lem:frontier-finite-sound` (2)** (biconditional form): for `π` avoiding `v`, a rank
`r : Fin (n + 1)` is frontier-legal iff `rightInsert π r` avoids `v`. -/
theorem mem_legalRanks_iff_avoidsPattern_rightInsert {v : PatternPerm} {n : ℕ}
    {π : Perm (Fin n)} (hπ : π.AvoidsPattern v) (r : Fin (n + 1)) :
    r ∈ legalRanks v π ↔ (rightInsert π r).AvoidsPattern v := by
  rw [mem_legalRanks_iff, Equiv.Perm.avoidsPattern_iff, not_iff_not, allForbiddenRanks,
    Finset.mem_biUnion, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨p, _, hr⟩
    exact ⟨extendPartialEmb v p, (mem_forbiddenRanks_iff v π p r).mp hr⟩
  · rintro ⟨e, hiso⟩
    by_cases hlast : e (lastIdx v) = Fin.last n
    · have hlt_last : ∀ i : Fin (v.size - 1), (e (prefixIdx v i)).val < n := by
        intro i
        have hlt : e (prefixIdx v i) < e (lastIdx v) := e.strictMono (prefixIdx_lt_lastIdx v i)
        rw [hlast] at hlt
        exact hlt
      let p : Fin (v.size - 1) ↪o Fin n :=
        OrderEmbedding.ofStrictMono
          (fun i ↦ ⟨(e (prefixIdx v i)).val, hlt_last i⟩)
          (fun i j hij ↦ e.strictMono (show prefixIdx v i < prefixIdx v j from hij))
      have hp_cast : ∀ i : Fin (v.size - 1), (p i).castSucc = e (prefixIdx v i) := by
        intro i; ext; rfl
      have hpart : IsPartialOccurrence v π p := by
        intro i j
        have h1 := hiso (prefixIdx v i) (prefixIdx v j)
        change rightInsert π r (e (prefixIdx v i)) < rightInsert π r (e (prefixIdx v j)) ↔
          v.perm (prefixIdx v i) < v.perm (prefixIdx v j) at h1
        rw [← hp_cast i, ← hp_cast j, rightInsert_lt_rightInsert_iff] at h1
        exact h1
      have hforb : r ∈ forbiddenRanks v π p := by
        rw [mem_forbiddenRanks_iff]
        have hext_eq : extendPartialEmb v p = e := by
          ext j
          rw [extendPartialEmb_apply]
          split_ifs with hj
          · exact congrArg Fin.val (hp_cast ⟨j.val, hj⟩)
          · have hjeq : j = lastIdx v := by ext; have := j.isLt; simp [lastIdx]; omega
            subst hjeq
            simp [hlast]
        rw [hext_eq]
        exact hiso
      exact ⟨p, (mem_frontier_iff v π p).mpr ⟨hpart, ⟨r, hforb⟩⟩, hforb⟩
    · exfalso
      apply hπ
      rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
      have hlt_n : ∀ j : Fin v.size, (e j).val < n := by
        intro j
        have hle : e j ≤ e (lastIdx v) := e.monotone (by
          change j.val ≤ v.size - 1; have := j.isLt; omega)
        have hne : e (lastIdx v) ≠ Fin.last n := hlast
        have hlt : (e (lastIdx v)).val < n := by
          have := (e (lastIdx v)).isLt
          have hval_ne : (e (lastIdx v)).val ≠ n := fun h ↦ hne (Fin.ext h)
          omega
        exact lt_of_le_of_lt hle hlt
      let q : Fin v.size ↪o Fin n :=
        OrderEmbedding.ofStrictMono
          (fun j ↦ ⟨(e j).val, hlt_n j⟩)
          (fun a b hab ↦ e.strictMono hab)
      refine ⟨q, fun a b ↦ ?_⟩
      have hq_cast : ∀ j : Fin v.size, (q j).castSucc = e j := fun j ↦ Fin.ext rfl
      have h1 := hiso a b
      change rightInsert π r (e a) < rightInsert π r (e b) ↔ v.perm a < v.perm b at h1
      rw [← hq_cast a, ← hq_cast b, rightInsert_lt_rightInsert_iff] at h1
      exact h1

/-- **Lemma `lem:frontier-finite-sound` (2)** (direct implication form): if `π` avoids `v` and
`r ∉ allForbiddenRanks v π`, then `rightInsert π r` avoids `v`. -/
theorem avoidsPattern_rightInsert_of_notMem_allForbiddenRanks {v : PatternPerm} {n : ℕ}
    {π : Perm (Fin n)} (hπ : π.AvoidsPattern v) {r : Fin (n + 1)}
    (hr : r ∉ allForbiddenRanks v π) :
    (rightInsert π r).AvoidsPattern v :=
  (mem_legalRanks_iff_avoidsPattern_rightInsert hπ r).mp ((mem_legalRanks_iff v π r).mpr hr)

end FrontierSoundness

section ForbiddenIntervals

/-- Single-sided rank-interval predicate characterizing `forbiddenRanks v π p` when `p` is a
`(k - 1)`-partial occurrence (`lem:frontier-intervals`). -/
def IsForbiddenRankIntervalPred (v : PatternPerm) {n : ℕ} (π : Perm (Fin n))
    (p : Fin (v.size - 1) ↪o Fin n) (r : Fin (n + 1)) : Prop :=
  ∀ l : Fin (v.size - 1),
    (v.perm (prefixIdx v l) < v.perm (lastIdx v) → (π (p l)).val < r.val) ∧
      (v.perm (lastIdx v) < v.perm (prefixIdx v l) → r.val ≤ (π (p l)).val)

private lemma decompose_fin_size (v : PatternPerm) (j : Fin v.size) :
    (∃ l : Fin (v.size - 1), j = prefixIdx v l) ∨ j = lastIdx v := by
  by_cases hj : j.val < v.size - 1
  · exact Or.inl ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  · refine Or.inr (Fin.ext ?_)
    have := j.isLt
    simp only [lastIdx_val]
    omega

/-- Characterization of `forbiddenRanks v π p` by single-sided bounds against `(π (p l)).val`. -/
theorem mem_forbiddenRanks_iff_pred {v : PatternPerm} {n : ℕ} {π : Perm (Fin n)}
    {p : Fin (v.size - 1) ↪o Fin n} (hp : IsPartialOccurrence v π p) (r : Fin (n + 1)) :
    r ∈ forbiddenRanks v π p ↔ IsForbiddenRankIntervalPred v π p r := by
  rw [mem_forbiddenRanks_iff]
  constructor
  · intro hiso l
    constructor
    · intro hlt
      have h1 := (hiso (prefixIdx v l) (lastIdx v)).mpr hlt
      change rightInsert π r (extendPartialEmb v p (prefixIdx v l)) <
        rightInsert π r (extendPartialEmb v p (lastIdx v)) at h1
      rwa [extendPartialEmb_prefixIdx, extendPartialEmb_lastIdx, rightInsert_lt_last_iff] at h1
    · intro hlt
      have h1 := (hiso (lastIdx v) (prefixIdx v l)).mpr hlt
      change rightInsert π r (extendPartialEmb v p (lastIdx v)) <
        rightInsert π r (extendPartialEmb v p (prefixIdx v l)) at h1
      rwa [extendPartialEmb_prefixIdx, extendPartialEmb_lastIdx, last_lt_rightInsert_iff] at h1
  · intro hpred a b
    rcases decompose_fin_size v a with ⟨i, rfl⟩ | rfl <;>
      rcases decompose_fin_size v b with ⟨j, rfl⟩ | rfl
    · change rightInsert π r (extendPartialEmb v p (prefixIdx v i)) <
        rightInsert π r (extendPartialEmb v p (prefixIdx v j)) ↔ _
      rw [extendPartialEmb_prefixIdx, extendPartialEmb_prefixIdx, rightInsert_lt_rightInsert_iff]
      exact hp i j
    · change rightInsert π r (extendPartialEmb v p (prefixIdx v i)) <
        rightInsert π r (extendPartialEmb v p (lastIdx v)) ↔ _
      rw [extendPartialEmb_prefixIdx, extendPartialEmb_lastIdx, rightInsert_lt_last_iff]
      refine ⟨fun hlt ↦ ?_, (hpred i).1⟩
      by_contra hnot
      have hne : v.perm (prefixIdx v i) ≠ v.perm (lastIdx v) := by
        intro heq
        have hlt' := prefixIdx_lt_lastIdx v i
        rw [v.perm.injective heq] at hlt'
        exact lt_irrefl _ hlt'
      have hlt_opp : v.perm (lastIdx v) < v.perm (prefixIdx v i) :=
        lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
      have := (hpred i).2 hlt_opp
      omega
    · change rightInsert π r (extendPartialEmb v p (lastIdx v)) <
        rightInsert π r (extendPartialEmb v p (prefixIdx v j)) ↔ _
      rw [extendPartialEmb_lastIdx, extendPartialEmb_prefixIdx, last_lt_rightInsert_iff]
      refine ⟨fun hle ↦ ?_, (hpred j).2⟩
      by_contra hnot
      have hne : v.perm (lastIdx v) ≠ v.perm (prefixIdx v j) := by
        intro heq
        have hlt' := prefixIdx_lt_lastIdx v j
        rw [v.perm.injective heq] at hlt'
        exact lt_irrefl _ hlt'
      have hlt_opp : v.perm (prefixIdx v j) < v.perm (lastIdx v) :=
        lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
      have := (hpred j).1 hlt_opp
      omega
    · simp

/-- For every `(k - 1)`-partial occurrence `p` of `v` in `π`, the forbidden rank set
`forbiddenRanks v π p` is nonempty. -/
theorem forbiddenRanks_nonempty {v : PatternPerm} {n : ℕ} {π : Perm (Fin n)}
    {p : Fin (v.size - 1) ↪o Fin n} (hp : IsPartialOccurrence v π p) :
    (forbiddenRanks v π p).Nonempty := by
  let lower : Finset (Fin (v.size - 1)) :=
    Finset.univ.filter fun l ↦ v.perm (prefixIdx v l) < v.perm (lastIdx v)
  let a : ℕ := lower.sup fun l ↦ (π (p l)).val + 1
  have ha : a ≤ n := Finset.sup_le fun l _ ↦ Nat.succ_le_of_lt (π (p l)).isLt
  refine ⟨⟨a, Nat.lt_succ_of_le ha⟩, (mem_forbiddenRanks_iff_pred hp _).mpr fun l ↦ ⟨?_, ?_⟩⟩
  · intro hlt
    have hl : l ∈ lower := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩
    have hle : (π (p l)).val + 1 ≤ a := Finset.le_sup (f := fun l ↦ (π (p l)).val + 1) hl
    exact Nat.lt_of_succ_le hle
  · intro hlt
    change lower.sup (fun l' ↦ (π (p l')).val + 1) ≤ (π (p l)).val
    refine Finset.sup_le fun l' hl' ↦ ?_
    have hlt' : v.perm (prefixIdx v l') < v.perm (lastIdx v) := (Finset.mem_filter.mp hl').2
    have hπlt : π (p l') < π (p l) := (hp l' l).mpr (lt_trans hlt' hlt)
    exact Nat.succ_le_of_lt hπlt

/-- **Lemma `lem:frontier-intervals`**: on every `(k - 1)`-partial occurrence `p` of `v` in `π`,
the forbidden rank set `forbiddenRanks v π p` is a contiguous order interval `Finset.Icc a b` in
`Fin (n + 1)` with `a ≤ b`. -/
theorem forbiddenRanks_eq_Icc {v : PatternPerm} {n : ℕ} {π : Perm (Fin n)}
    {p : Fin (v.size - 1) ↪o Fin n} (hp : IsPartialOccurrence v π p) :
    ∃ a b : Fin (n + 1), a ≤ b ∧ forbiddenRanks v π p = Finset.Icc a b := by
  have hne : (forbiddenRanks v π p).Nonempty := forbiddenRanks_nonempty hp
  refine ⟨(forbiddenRanks v π p).min' hne, (forbiddenRanks v π p).max' hne,
    Finset.min'_le _ _ (Finset.max'_mem _ hne), ?_⟩
  have hmin_mem : (forbiddenRanks v π p).min' hne ∈ forbiddenRanks v π p := Finset.min'_mem _ hne
  have hmax_mem : (forbiddenRanks v π p).max' hne ∈ forbiddenRanks v π p := Finset.max'_mem _ hne
  rw [mem_forbiddenRanks_iff_pred hp] at hmin_mem hmax_mem
  ext r
  simp only [Finset.mem_Icc]
  constructor
  · intro hr
    exact ⟨Finset.min'_le _ _ hr, Finset.le_max' _ _ hr⟩
  · rintro ⟨hmin, hmax⟩
    rw [mem_forbiddenRanks_iff_pred hp]
    intro l
    exact ⟨fun hlt ↦ lt_of_lt_of_le ((hmin_mem l).1 hlt) hmin,
      fun hlt ↦ le_trans hmax ((hmax_mem l).2 hlt)⟩

/-- Empty-or-interval form for `forbiddenRanks v π p` (`lem:frontier-intervals`), retained as a
corollary of `forbiddenRanks_eq_Icc`. -/
theorem forbiddenRanks_eq_empty_or_Icc {v : PatternPerm} {n : ℕ} {π : Perm (Fin n)}
    {p : Fin (v.size - 1) ↪o Fin n} (hp : IsPartialOccurrence v π p) :
    forbiddenRanks v π p = ∅ ∨
      ∃ a b : Fin (n + 1), a ≤ b ∧ forbiddenRanks v π p = Finset.Icc a b :=
  Or.inr (forbiddenRanks_eq_Icc hp)

end ForbiddenIntervals

section StateSpace

/-- The state space `X_v` of `v`-avoiding permutations (`def:state-space-v`), carrying the
permutation length, permutation, and avoidance proof (together with its induced frontier
`x.frontier`, frontier size `x.frontierSize`, and admissible ranks `x.admissibleRanks`). -/
@[ext]
structure AvoidanceState (v : PatternPerm) where
  /-- Length `s(x)` of the permutation. -/
  length : ℕ
  /-- The underlying `v`-avoiding permutation. -/
  perm : Perm (Fin length)
  /-- Proof that `perm` avoids `v`. -/
  avoids : perm.AvoidsPattern v

namespace AvoidanceState

/-- The empty state `x_∅` of length `0` (`def:state-space-v`). -/
def empty (v : PatternPerm) : AvoidanceState v where
  length := 0
  perm := 1
  avoids := by
    rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    rintro ⟨e, _⟩
    exact Fin.elim0 (e ⟨0, v.size_pos⟩)

/-- The frontier `𝓕_v(π)` attached to state `x`. -/
noncomputable def frontier {v : PatternPerm} (x : AvoidanceState v) :
    Finset (Fin (v.size - 1) ↪o Fin x.length) :=
  Papers.arxiv_2511_06118.frontier v x.perm

/-- Frontier size `m(x) = |𝓕_v(π)|` (`def:state-space-v`). -/
noncomputable def frontierSize {v : PatternPerm} (x : AvoidanceState v) : ℕ :=
  x.frontier.card

/-- Admissible right-insertion ranks `A_v(x)` (`def:state-space-v`). -/
noncomputable def admissibleRanks {v : PatternPerm} (x : AvoidanceState v) :
    Finset (Fin (x.length + 1)) :=
  legalRanks v x.perm

/-- Branching bound `|A_v(x)| ≤ s(x) + 1` (`def:state-space-v`). -/
theorem card_admissibleRanks_le {v : PatternPerm} (x : AvoidanceState v) :
    x.admissibleRanks.card ≤ x.length + 1 := by
  calc
    x.admissibleRanks.card ≤ (Finset.univ : Finset (Fin (x.length + 1))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = x.length + 1 := Finset.card_fin _

/-- **Lemma `lem:legal-preserves-Av`**: right-inserting a legal rank `r ∈ A_v(x)` produces a
`v`-avoiding permutation. -/
theorem avoids_rightInsert_of_mem_admissibleRanks {v : PatternPerm} (x : AvoidanceState v)
    {r : Fin (x.length + 1)} (hr : r ∈ x.admissibleRanks) :
    (rightInsert x.perm r).AvoidsPattern v :=
  (mem_legalRanks_iff_avoidsPattern_rightInsert x.avoids r).mp hr

/-- Legal transition map `Φ_v(x, r)` on `X_v` (`def:state-space-v`, `lem:legal-preserves-Av`). -/
def step {v : PatternPerm} (x : AvoidanceState v) (r : Fin (x.length + 1))
    (hr : r ∈ x.admissibleRanks) : AvoidanceState v where
  length := x.length + 1
  perm := rightInsert x.perm r
  avoids := x.avoids_rightInsert_of_mem_admissibleRanks hr

@[simp] theorem length_step {v : PatternPerm} (x : AvoidanceState v) (r : Fin (x.length + 1))
    (hr : r ∈ x.admissibleRanks) :
    (x.step r hr).length = x.length + 1 := rfl

@[simp] theorem perm_step {v : PatternPerm} (x : AvoidanceState v) (r : Fin (x.length + 1))
    (hr : r ∈ x.admissibleRanks) :
    (x.step r hr).perm = rightInsert x.perm r := rfl

/-- Canonical injection from `AvoidanceState v` into `Σ n : ℕ, Perm (Fin n)`. -/
def toSigma {v : PatternPerm} (x : AvoidanceState v) : Σ n : ℕ, Perm (Fin n) :=
  ⟨x.length, x.perm⟩

theorem toSigma_injective (v : PatternPerm) : Function.Injective (toSigma (v := v)) := by
  intro x y h
  cases x with
  | mk lx px ax =>
    cases y with
    | mk ly py ay =>
      simp only [toSigma, Sigma.mk.injEq] at h
      rcases h with ⟨rfl, hpy⟩
      have hp : px = py := eq_of_heq hpy
      subst hp
      rfl

instance instDecidableEq (v : PatternPerm) : DecidableEq (AvoidanceState v) :=
  Function.Injective.decidableEq (toSigma_injective v)

instance instCountable (v : PatternPerm) : Countable (AvoidanceState v) :=
  Function.Injective.countable (toSigma_injective v)

/-- **Width finiteness (RV1) for `AvoidanceState v`**: for every `C : ℕ`, there are only finitely
many states `x : AvoidanceState v` with `x.length ≤ C`. -/
theorem finite_length_le (v : PatternPerm) (C : ℕ) :
    {x : AvoidanceState v | x.length ≤ C}.Finite := by
  let emb : {x : AvoidanceState v | x.length ≤ C} → Σ n : Fin (C + 1), Perm (Fin n.val) :=
    fun x ↦ ⟨⟨x.1.length, Nat.lt_succ_of_le x.2⟩, x.1.perm⟩
  have hinj : Function.Injective emb := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    simp only [emb, Sigma.mk.injEq, Fin.mk.injEq] at h
    rcases h with ⟨hl, hp⟩
    exact Subtype.ext (toSigma_injective v (Sigma.ext hl hp))
  exact Finite.of_injective emb hinj

end AvoidanceState

end StateSpace

section FrontierMonotonicity

private lemma succAbove_val_lt_iff {n : ℕ} (r q : Fin (n + 1)) (x : Fin n) :
    (r.succAbove x).val < (r.castSucc.succAbove q).val ↔ x.val < q.val := by
  rw [succAbove_val_eq, succAbove_val_eq]
  change (if x.val < r.val then x.val else x.val + 1) <
      (if q.val < r.val then q.val else q.val + 1) ↔ x.val < q.val
  split_ifs <;> omega

private lemma succAbove_val_le_iff {n : ℕ} (r q : Fin (n + 1)) (x : Fin n) :
    (r.castSucc.succAbove q).val ≤ (r.succAbove x).val ↔ q.val ≤ x.val := by
  rw [succAbove_val_eq, succAbove_val_eq]
  change (if q.val < r.val then q.val else q.val + 1) ≤
      (if x.val < r.val then x.val else x.val + 1) ↔ q.val ≤ x.val
  split_ifs <;> omega

/-- Lift a `(k - 1)`-tuple of indices `Fin (v.size - 1) ↪o Fin n` into `Fin (n + 1)` along
`Fin.castLEOrderEmb`. -/
def liftPartialEmb {m n : ℕ} (p : Fin m ↪o Fin n) : Fin m ↪o Fin (n + 1) :=
  p.trans (Fin.castLEOrderEmb (Nat.le_succ n))

theorem liftPartialEmb_injective {m n : ℕ} :
    Function.Injective (liftPartialEmb (m := m) (n := n)) := by
  intro p q hpq
  ext i
  exact congrArg Fin.val
    (Fin.castSucc_injective n (congrArg (fun e : Fin m ↪o Fin (n + 1) ↦ e i) hpq))

/-- **Lemma `lem:frontier-monotone` (1)**: right insertion preserves `(k - 1)`-partial occurrences.
-/
theorem isPartialOccurrence_rightInsert_iff (v : PatternPerm) {n : ℕ} (π : Perm (Fin n))
    (r : Fin (n + 1)) (p : Fin (v.size - 1) ↪o Fin n) :
    IsPartialOccurrence v (rightInsert π r) (liftPartialEmb p) ↔
      IsPartialOccurrence v π p := by
  constructor <;> intro h i j
  · have h1 := h i j
    change rightInsert π r (p i).castSucc < rightInsert π r (p j).castSucc ↔ _ at h1
    rwa [rightInsert_lt_rightInsert_iff] at h1
  · change rightInsert π r (p i).castSucc < rightInsert π r (p j).castSucc ↔ _
    rw [rightInsert_lt_rightInsert_iff]
    exact h i j

/-- **Lemma `lem:frontier-monotone` (2)**: on a `v`-avoiding permutation `π`, the forbidden rank
set after right-inserting `r` is the image of `forbiddenRanks v π p` under the rank-bumping map
`φ_r = r.castSucc.succAbove : Fin (n + 1) → Fin (n + 2)`. -/
theorem forbiddenRanks_liftPartialEmb {v : PatternPerm} {n : ℕ} {π : Perm (Fin n)}
    {r : Fin (n + 1)} (hπ' : (rightInsert π r).AvoidsPattern v)
    {p : Fin (v.size - 1) ↪o Fin n} (hp : IsPartialOccurrence v π p) :
    forbiddenRanks v (rightInsert π r) (liftPartialEmb p) =
      (forbiddenRanks v π p).image r.castSucc.succAbove := by
  have hp' : IsPartialOccurrence v (rightInsert π r) (liftPartialEmb p) :=
    (isPartialOccurrence_rightInsert_iff v π r p).mpr hp
  ext s
  rw [Finset.mem_image, mem_forbiddenRanks_iff_pred hp']
  constructor
  · intro hs
    have hs_ne_r : s ≠ r.castSucc := by
      intro hsr
      subst hsr
      have hr_pred : IsForbiddenRankIntervalPred v π p r := by
        intro l
        have h1 := hs l
        change (v.perm (prefixIdx v l) < v.perm (lastIdx v) →
            (rightInsert π r (p l).castSucc).val < r.val) ∧
          (v.perm (lastIdx v) < v.perm (prefixIdx v l) →
            r.val ≤ (rightInsert π r (p l).castSucc).val) at h1
        rw [rightInsert_castSucc, succAbove_val_eq] at h1
        change (v.perm (prefixIdx v l) < v.perm (lastIdx v) →
            (if (π (p l)).val < r.val then (π (p l)).val else (π (p l)).val + 1) < r.val) ∧
          (v.perm (lastIdx v) < v.perm (prefixIdx v l) →
            r.val ≤ (if (π (p l)).val < r.val then (π (p l)).val else (π (p l)).val + 1)) at h1
        exact ⟨fun hlt ↦ by have := h1.1 hlt; split_ifs at this <;> omega,
          fun hlt ↦ by have := h1.2 hlt; split_ifs at this <;> omega⟩
      have hr_forb : r ∈ forbiddenRanks v π p := (mem_forbiddenRanks_iff_pred hp r).mpr hr_pred
      have hπ_av : π.AvoidsPattern v := avoidsPattern_of_rightInsert hπ'
      have h_not_legal : r ∉ legalRanks v π := by
        rw [mem_legalRanks_iff, not_not, allForbiddenRanks, Finset.mem_biUnion]
        exact ⟨p, (mem_frontier_iff v π p).mpr ⟨hp, ⟨r, hr_forb⟩⟩, hr_forb⟩
      exact h_not_legal ((mem_legalRanks_iff_avoidsPattern_rightInsert hπ_av r).mpr hπ')
    let q : Fin (n + 1) := (succAboveSubtypeEquiv r.castSucc).symm ⟨s, hs_ne_r⟩
    have hqs : r.castSucc.succAbove q = s :=
      congrArg Subtype.val ((succAboveSubtypeEquiv r.castSucc).apply_symm_apply ⟨s, hs_ne_r⟩)
    refine ⟨q, ?_, hqs⟩
    rw [mem_forbiddenRanks_iff_pred hp]
    intro l
    have h1 := hs l
    change (v.perm (prefixIdx v l) < v.perm (lastIdx v) →
        (rightInsert π r (p l).castSucc).val < s.val) ∧
      (v.perm (lastIdx v) < v.perm (prefixIdx v l) →
        s.val ≤ (rightInsert π r (p l).castSucc).val) at h1
    rw [rightInsert_castSucc, ← hqs] at h1
    exact ⟨fun hlt ↦ (succAbove_val_lt_iff r q (π (p l))).mp (h1.1 hlt),
      fun hlt ↦ (succAbove_val_le_iff r q (π (p l))).mp (h1.2 hlt)⟩
  · rintro ⟨q, hq, rfl⟩
    rw [mem_forbiddenRanks_iff_pred hp] at hq
    intro l
    change (v.perm (prefixIdx v l) < v.perm (lastIdx v) →
        (rightInsert π r (p l).castSucc).val < (r.castSucc.succAbove q).val) ∧
      (v.perm (lastIdx v) < v.perm (prefixIdx v l) →
        (r.castSucc.succAbove q).val ≤ (rightInsert π r (p l).castSucc).val)
    rw [rightInsert_castSucc]
    exact ⟨fun hlt ↦ (succAbove_val_lt_iff r q (π (p l))).mpr ((hq l).1 hlt),
      fun hlt ↦ (succAbove_val_le_iff r q (π (p l))).mpr ((hq l).2 hlt)⟩

/-- **Lemma `lem:frontier-monotone`**: right insertion embeds `frontier v π` injectively into
`frontier v (rightInsert π r)` whenever `rightInsert π r` avoids `v`. -/
theorem frontier_monotone_of_rightInsert {v : PatternPerm} {n : ℕ} {π : Perm (Fin n)}
    {r : Fin (n + 1)} (hπ' : (rightInsert π r).AvoidsPattern v)
    {p : Fin (v.size - 1) ↪o Fin n} (hp : p ∈ frontier v π) :
    liftPartialEmb p ∈ frontier v (rightInsert π r) := by
  rw [mem_frontier_iff] at hp ⊢
  refine ⟨(isPartialOccurrence_rightInsert_iff v π r p).mpr hp.1, ?_⟩
  rw [forbiddenRanks_liftPartialEmb hπ' hp.1]
  exact hp.2.image _

/-- Frontier size is monotone along legal right-insertion steps (`lem:frontier-monotone`). -/
theorem AvoidanceState.frontierSize_le_step {v : PatternPerm} (x : AvoidanceState v)
    (r : Fin (x.length + 1)) (hr : r ∈ x.admissibleRanks) :
    x.frontierSize ≤ (x.step r hr).frontierSize := by
  refine Finset.card_le_card_of_injOn liftPartialEmb
    (fun p hp ↦
      frontier_monotone_of_rightInsert (x.avoids_rightInsert_of_mem_admissibleRanks hr) hp)
    (fun _ _ _ _ h ↦ liftPartialEmb_injective h)

end FrontierMonotonicity

section Witnesses

/-- Concrete non-degenerate witness for `231`-avoidance on `Fin 2`: `π = 12` avoids `231`,
has nonempty frontier (witnessed by `RelEmbedding.refl (· ≤ ·)` with forbidden rank `0`),
and has nonempty legal ranks (witnessed by rank `2`). -/
theorem frontier_witness_perm231 :
    let π : Perm (Fin 2) := PatternPerm.perm12.perm
    π.AvoidsPattern PatternPerm.perm231 ∧
      0 < (frontier PatternPerm.perm231 π).card ∧
      0 < (legalRanks PatternPerm.perm231 π).card := by
  intro π
  have hπ : π.AvoidsPattern PatternPerm.perm231 :=
    Equiv.Perm.avoidsPattern_of_lt π (by decide)
  let p : Fin (PatternPerm.perm231.size - 1) ↪o Fin 2 := RelEmbedding.refl (· ≤ ·)
  have hp : IsPartialOccurrence PatternPerm.perm231 π p := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hr0 : (⟨0, by omega⟩ : Fin 3) ∈ forbiddenRanks PatternPerm.perm231 π p := by
    rw [mem_forbiddenRanks_iff_pred hp]
    intro l
    fin_cases l <;> decide
  have hp_frontier : p ∈ frontier PatternPerm.perm231 π :=
    (mem_frontier_iff PatternPerm.perm231 π p).mpr ⟨hp, ⟨⟨0, by omega⟩, hr0⟩⟩
  have hr2 : (⟨2, by omega⟩ : Fin 3) ∈ legalRanks PatternPerm.perm231 π := by
    rw [mem_legalRanks_iff]
    intro hmem
    obtain ⟨q, hq_front, hq_forb⟩ := Finset.mem_biUnion.mp hmem
    have hq_part : IsPartialOccurrence PatternPerm.perm231 π q :=
      ((mem_frontier_iff PatternPerm.perm231 π q).mp hq_front).1
    have hq_pred := (mem_forbiddenRanks_iff_pred hq_part ⟨2, by omega⟩).mp hq_forb
    have hle : 2 ≤ (π (q ⟨0, by decide⟩)).val :=
      (hq_pred ⟨0, by decide⟩).2 (by decide)
    have hlt : (π (q ⟨0, by decide⟩)).val < 2 := (π (q ⟨0, by decide⟩)).isLt
    omega
  exact ⟨hπ, Finset.card_pos.mpr ⟨p, hp_frontier⟩, Finset.card_pos.mpr ⟨⟨2, by omega⟩, hr2⟩⟩

/-- Concrete interval witness for `forbiddenRanks_eq_Icc`: for `v = 231`, `π = 12`, and
`p = id`, `forbiddenRanks v π p` equals the order interval `Finset.Icc 0 0` in `Fin 3`. -/
theorem forbiddenRanks_witness_perm231 :
    let π : Perm (Fin 2) := PatternPerm.perm12.perm
    let p : Fin (PatternPerm.perm231.size - 1) ↪o Fin 2 := RelEmbedding.refl (· ≤ ·)
    forbiddenRanks PatternPerm.perm231 π p = Finset.Icc ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  intro π p
  have hp : IsPartialOccurrence PatternPerm.perm231 π p := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  ext r
  rw [mem_forbiddenRanks_iff_pred hp, Finset.mem_Icc]
  fin_cases r <;> constructor <;> intro h
  · exact ⟨le_rfl, le_rfl⟩
  · intro l; fin_cases l <;> decide
  · have h0 := (h ⟨0, by decide⟩).2 (by decide)
    revert h0; decide
  · exfalso; revert h; decide
  · have h0 := (h ⟨0, by decide⟩).2 (by decide)
    revert h0; decide
  · exfalso; revert h; decide

/-- Concrete multi-element interval witness for `forbiddenRanks_eq_Icc`: for `v = 231`, `π = 123`,
and `p : i ↦ i + 1`, `forbiddenRanks v π p` equals `Finset.Icc 0 1` in `Fin 4`. -/
theorem forbiddenRanks_witness_perm231_nonSingleton :
    let π : Perm (Fin 3) := PatternPerm.perm123.perm
    let p : Fin (PatternPerm.perm231.size - 1) ↪o Fin 3 :=
      OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨i.val + 1, by
          have hi := i.isLt
          simp only [PatternPerm.size_perm231] at hi
          omega⟩)
        (fun _ _ h ↦ Nat.succ_lt_succ h)
    forbiddenRanks PatternPerm.perm231 π p = Finset.Icc ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  intro π p
  have hp : IsPartialOccurrence PatternPerm.perm231 π p := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  ext r
  rw [mem_forbiddenRanks_iff_pred hp, Finset.mem_Icc]
  fin_cases r <;> constructor <;> intro h
  · decide
  · intro l; fin_cases l <;> decide
  · decide
  · intro l; fin_cases l <;> decide
  · have h0 := (h ⟨0, by decide⟩).2 (by decide)
    revert h0; decide
  · exfalso; revert h; decide
  · have h0 := (h ⟨0, by decide⟩).2 (by decide)
    revert h0; decide
  · exfalso; revert h; decide

/-- Concrete non-degenerate witness for `AvoidanceState.step`: stepping from the `231`-avoiding
state `x` of length `2` (`π = 12`) along admissible rank `2` yields a `231`-avoiding state of
length `3` with positive frontier size. -/
theorem avoidanceState_step_witness_perm231 :
    let hπ : (PatternPerm.perm12.perm : Perm (Fin 2)).AvoidsPattern PatternPerm.perm231 :=
      Equiv.Perm.avoidsPattern_of_lt _ (by decide)
    let x : AvoidanceState PatternPerm.perm231 := ⟨2, PatternPerm.perm12.perm, hπ⟩
    ∃ hr : (⟨2, by decide⟩ : Fin (x.length + 1)) ∈ x.admissibleRanks,
      (x.step ⟨2, by decide⟩ hr).length = 3 ∧
        0 < (x.step ⟨2, by decide⟩ hr).frontierSize := by
  intro hπ x
  have hfront : 0 < x.frontierSize := (frontier_witness_perm231).2.1
  have hr : (⟨2, by decide⟩ : Fin (x.length + 1)) ∈ x.admissibleRanks := by
    suffices h : (⟨2, by decide⟩ : Fin (PatternPerm.perm12.size + 1)) ∈
        legalRanks PatternPerm.perm231 PatternPerm.perm12.perm from h
    rw [mem_legalRanks_iff]
    intro hmem
    obtain ⟨q, hq_front, hq_forb⟩ := Finset.mem_biUnion.mp hmem
    have hq_part : IsPartialOccurrence PatternPerm.perm231 PatternPerm.perm12.perm q :=
      ((mem_frontier_iff PatternPerm.perm231 PatternPerm.perm12.perm q).mp hq_front).1
    have hq_pred := (mem_forbiddenRanks_iff_pred hq_part ⟨2, by decide⟩).mp hq_forb
    have hle : 2 ≤ (PatternPerm.perm12.perm (q ⟨0, by decide⟩)).val :=
      (hq_pred ⟨0, by decide⟩).2 (by decide)
    have hlt : (PatternPerm.perm12.perm (q ⟨0, by decide⟩)).val < 2 :=
      (PatternPerm.perm12.perm (q ⟨0, by decide⟩)).isLt
    omega
  refine ⟨hr, rfl, lt_of_lt_of_le hfront (x.frontierSize_le_step ⟨2, by decide⟩ hr)⟩

end Witnesses

end Papers.arxiv_2511_06118
