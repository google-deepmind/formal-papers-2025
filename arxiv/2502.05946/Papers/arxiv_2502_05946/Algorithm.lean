module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Buslov, "Algorithm for Constructing
   Related Spanning Directed Forests of Minimum Weight", arXiv:2502.05946 (v2),
   https://arxiv.org/abs/2502.05946v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2502_05946.ChuLiuEdmonds
public import Papers.arxiv_2502_05946.RelatedForests

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm for Constructing Related Spanning Directed Forests of Minimum Weight

Formalizes the stateful algorithm, full correctness and early-termination theorems, Chu–Liu–Edmonds
call bound, cubic dense-graph operation-count bounds, and explicit `Fin 4` benchmark for Vasily
Buslov's *Algorithm for Constructing Related Spanning Directed Forests of Minimum Weight*
(`arXiv:2502.05946v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_05946.rootTreeMin`, `Papers.arxiv_2502_05946.rootForestMin`,
  `Papers.arxiv_2502_05946.rootOutForestMin`,
  `Papers.arxiv_2502_05946.rootTreeMin_eq_rootForestMin_of_mem_minSpanningForests`
- `Papers.arxiv_2502_05946.singleArcDigraph`,
  `Papers.arxiv_2502_05946.outForestMin_singleton_eq`, `Papers.arxiv_2502_05946.BuslovState`,
  `Papers.arxiv_2502_05946.BuslovState.Valid`, `Papers.arxiv_2502_05946.buslovStep1`,
  `Papers.arxiv_2502_05946.buslovRecurrentStep`, `Papers.arxiv_2502_05946.runBuslovAlgorithm`
- `Papers.arxiv_2502_05946.buslovStep1_none_iff`,
  `Papers.arxiv_2502_05946.buslovStep1_some_valid`,
  `Papers.arxiv_2502_05946.buslovRecurrentStep_none_spec`,
  `Papers.arxiv_2502_05946.buslovRecurrentStep_some_valid`,
  `Papers.arxiv_2502_05946.runBuslovAlgorithm_correct`,
  `Papers.arxiv_2502_05946.runBuslovAlgorithm_of_spanningTree`,
  `Papers.arxiv_2502_05946.cleCallCount`, `Papers.arxiv_2502_05946.cleCallCount_le`
- `Papers.arxiv_2502_05946.card_treeFinset_le_step`,
  `Papers.arxiv_2502_05946.card_contracted_le_step_succ`,
  `Papers.arxiv_2502_05946.length_deltaList_le_k`,
  `Papers.arxiv_2502_05946.ncard_inducedComponent_le_step`,
  `Papers.arxiv_2502_05946.step1WorkBound`, `Papers.arxiv_2502_05946.recurrentStepWorkBound`,
  `Papers.arxiv_2502_05946.totalWorkBound`, `Papers.arxiv_2502_05946.traceWork`,
  `Papers.arxiv_2502_05946.traceWork_le_totalWorkBound`,
  `Papers.arxiv_2502_05946.totalWorkBound_le_four_mul_cube`,
  `Papers.arxiv_2502_05946.traceWork_le_cubic`
- `Papers.arxiv_2502_05946.benchDigraph`, `Papers.arxiv_2502_05946.benchWeight`,
  `Papers.arxiv_2502_05946.benchForestF_mem_minSpanningForests`,
  `Papers.arxiv_2502_05946.benchForestG_pseudoDescendant_not_descendant`,
  `Papers.arxiv_2502_05946.benchForestG_surgical_descendant`,
  `Papers.arxiv_2502_05946.benchDigraph_runBuslovAlgorithm`

## Source correspondence

- Section 5.1 (lines 550–559): `rootTreeMin`, `rootForestMin`, `rootOutForestMin`,
  `rootTreeMin_eq_rootForestMin_of_mem_minSpanningForests`.
- Section 5.2 (lines 560–625): `singleArcDigraph`, `outForestMin_singleton_eq`, `BuslovState`,
  `BuslovState.Valid`, `buslovStep1`, `buslovRecurrentStep`, `runBuslovAlgorithm`,
  `runBuslovAlgorithm_correct`, `runBuslovAlgorithm_of_spanningTree`.
- Section 5.3 (lines 627–650): `card_treeFinset_le_step`, `card_contracted_le_step_succ`,
  `length_deltaList_le_k`, `ncard_inducedComponent_le_step`, `step1WorkBound`,
  `recurrentStepWorkBound`, `totalWorkBound`, `traceWork`, `traceWork_le_totalWorkBound`,
  `totalWorkBound_le_four_mul_cube`, `traceWork_le_cubic`.
- Section 5.4 (lines 652–656): `cleCallCount`, `cleCallCount_le`, `cleCallCount_eq_of_spanningTree`.
- Figures 1–3 & Sections 3.2–5.2 benchmark: `benchDigraph`, `benchWeight`,
  `benchForestF_mem_minSpanningForests`, `benchForestG_pseudoDescendant_not_descendant`,
  `benchForestG_surgical_descendant`, `benchDigraph_runBuslovAlgorithm`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2502_05946

section RootIndexedNotation
variable {α : Type*}

/-- Tree-like minimum weight `treeMin V v (treeVerts F q)` on the component of `q` in `F`. -/
noncomputable def rootTreeMin [Finite α] (V F : Digraph α) (v : α → α → ℝ) (q : α) : WithTop ℝ :=
  treeMin V v (treeVerts F q)
lemma rootTreeMin_def [Finite α] (V F : Digraph α) (v : α → α → ℝ) (q : α) :
    rootTreeMin V F v q = treeMin V v (treeVerts F q) := rfl

/-- Single-root forest-like minimum weight `forestMin V v (treeVerts F q)` on the component of `q`
in `F`. -/
noncomputable def rootForestMin [Finite α] (V F : Digraph α) (v : α → α → ℝ) (q : α) : WithTop ℝ :=
  forestMin V v (treeVerts F q)
lemma rootForestMin_def [Finite α] (V F : Digraph α) (v : α → α → ℝ) (q : α) :
    rootForestMin V F v q = forestMin V v (treeVerts F q) := rfl

/-- Rootless outgoing forest-like minimum weight `outForestMin V v (treeVerts F q)` on the component
of `q` in `F`. -/
noncomputable def rootOutForestMin [Finite α] (V F : Digraph α) (v : α → α → ℝ) (q : α) :
    WithTop ℝ := outForestMin V v (treeVerts F q)
lemma rootOutForestMin_def [Finite α] (V F : Digraph α) (v : α → α → ℝ) (q : α) :
    rootOutForestMin V F v q = outForestMin V v (treeVerts F q) := rfl

/-- For `F ∈ minSpanningForests V v k` and `q ∈ inRoots F`, `rootTreeMin` and `rootForestMin` equal
`(subsetWeight v F (treeVerts F q) : WithTop ℝ)`. -/
theorem rootTreeMin_eq_rootForestMin_of_mem_minSpanningForests [Fintype α] {V F : Digraph α}
    {v : α → α → ℝ} {k : ℕ} {q : α} (hF : F ∈ minSpanningForests V v k) (hq : q ∈ inRoots F) :
    rootTreeMin V F v q = rootForestMin V F v q ∧
      rootForestMin V F v q = (subsetWeight v F (treeVerts F q) : WithTop ℝ) := by
  rw [rootTreeMin_def, rootForestMin_def]
  have hfm := forestMin_eq_subsetWeight_of_mem_minSpanningForests hF hq
  exact ⟨(treeMin_eq_subsetWeight_of_mem_minSpanningForests hF hq).trans hfm.symm, hfm⟩

/-- For `F ∈ minSpanningForests V v k` and `q ∈ inRoots F`, `rootIncrement V F v q` equals
`subReal (rootOutForestMin V F v q)` applied to `(rootForestMin V F v q).untopD 0`. -/
theorem rootIncrement_eq_subReal_rootForestMin [Fintype α] {V F : Digraph α} {v : α → α → ℝ}
    {k : ℕ} {q : α} (hF : F ∈ minSpanningForests V v k) (hq : q ∈ inRoots F) :
    rootIncrement V F v q =
      subReal (rootOutForestMin V F v q) ((rootForestMin V F v q).untopD 0) :=
  rootIncrement_eq_subReal_forestMin_of_mem_minSpanningForests hF hq

end RootIndexedNotation

section BuslovAlgorithm
variable {α : Type*}

private lemma classDite_pos {γ : Sort*} {P : Prop} {t : P → γ} {e : ¬ P → γ} (h : P) :
    @dite γ P (Classical.propDecidable P) t e = t h := by
  cases Classical.propDecidable P with | isFalse hn => exact (hn h).elim | isTrue _ => rfl

private lemma classDite_neg {γ : Sort*} {P : Prop} {t : P → γ} {e : ¬ P → γ} (h : ¬ P) :
    @dite γ P (Classical.propDecidable P) t e = e h := by
  cases Classical.propDecidable P with | isFalse _ => rfl | isTrue hp => exact (h hp).elim

private lemma classIte_pos {γ : Sort*} {P : Prop} {t e : γ} (h : P) :
    @ite γ P (Classical.propDecidable P) t e = t := classDite_pos h

private lemma classIte_neg {γ : Sort*} {P : Prop} {t e : γ} (h : ¬ P) :
    @ite γ P (Classical.propDecidable P) t e = e := classDite_neg h

private lemma classDecide_eq_true_iff {P : Prop} :
    @decide P (Classical.propDecidable P) = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)

/-- Spanning digraph on `α` whose sole directed arc is `(q, p)`. -/
def singleArcDigraph (q p : α) : Digraph α where Adj a b := a = q ∧ b = p
lemma singleArcDigraph_def (q p : α) : singleArcDigraph q p = ⟨fun a b ↦ a = q ∧ b = p⟩ := rfl
@[simp, grind =] theorem singleArcDigraph_adj (q p a b : α) :
    (singleArcDigraph q p).Adj a b ↔ a = q ∧ b = p := .rfl

/-- Whenever `p ≠ q`, `singleArcDigraph q p` is an entering forest. -/
theorem isInForest_singleArcDigraph {q p : α} (hne : p ≠ q) :
    IsInForest (singleArcDigraph q p) := by
  refine isInForest_iff.mpr ⟨fun x hxx ↦ ?_, fun _ _ _ h₁ h₂ ↦ h₁.2.trans h₂.2.symm⟩
  have hstep : ∀ {a b : α}, TransGen (singleArcDigraph q p).Adj a b → a = q ∧ b = p := by
    intro a b ht; induction ht with
    | single h => exact h
    | tail _ h ih => exact (hne (ih.2.symm.trans h.1)).elim
  obtain ⟨rfl, hp⟩ := hstep hxx; exact hne hp.symm

/-- Any non-loop arc `(q, p)` of `V` (`p ≠ q`) yields a single-arc spanning entering forest
`singleArcDigraph q p ∈ forestsNoRootIn V {q}` supported on `{q}` with weight `v q p`. -/
theorem singleArcDigraph_mem_forestsNoRootIn [Finite α] {V : Digraph α} (v : α → α → ℝ)
    {q p : α} (hne : p ≠ q) (hadj : V.Adj q p) :
    singleArcDigraph q p ∈ forestsNoRootIn V {q} ∧
      (∀ a ∉ ({q} : Set α), ∀ b : α, ¬ (singleArcDigraph q p).Adj a b) ∧
      subsetWeight v (singleArcDigraph q p) {q} = v q p ∧
      digraphWeight v (singleArcDigraph q p) = v q p := by
  let H := singleArcDigraph q p
  have hHV : H ≤ V := by rintro a b ⟨rfl, rfl⟩; exact hadj
  have hH_in : IsInForest H := isInForest_singleArcDigraph hne
  have hdisj : Disjoint (inRootSet H) {q} :=
    Set.disjoint_singleton_right.mpr fun hroot ↦ mem_inRootSet_iff.mp hroot p ⟨rfl, rfl⟩
  have hsupp : ∀ a ∉ ({q} : Set α), ∀ b : α, ¬ H.Adj a b :=
    fun a ha _ ⟨haq, _⟩ ↦ ha (Set.mem_singleton_iff.mpr haq)
  have hw_q : subsetWeight v H {q} = v q p := hH_in.subsetWeight_singleton_of_adj v ⟨rfl, rfl⟩
  have hw_compl : subsetWeight v H ({q} : Set α)ᶜ = 0 := by
    rw [subsetWeight_congr v (G₂ := ⊥) (fun a ha b ↦ ⟨fun h ↦ (hsupp a ha b h).elim, False.elim⟩),
      subsetWeight_bot]
  exact ⟨mem_forestsNoRootIn_iff.mpr ⟨hHV, hH_in, hdisj⟩, hsupp, hw_q,
    by rw [← subsetWeight_add_compl v H {q}, hw_q, hw_compl, add_zero]⟩

/-- For any vertex `q : α`, `outForestMin V v {q}` equals the infimum of `(v q p : WithTop ℝ)` over
non-loop outgoing neighbors `p ≠ q` of `q` in `V`, attained by `singleArcDigraph q p`. -/
theorem outForestMin_singleton_eq [Finite α] (V : Digraph α) (v : α → α → ℝ) (q : α) :
    outForestMin V v {q} =
      setInfWithTop (Set.toFinite {p : α | p ≠ q ∧ V.Adj q p}) (fun p ↦ (v q p : WithTop ℝ)) ∧
    ∀ p : α, p ≠ q → V.Adj q p →
      singleArcDigraph q p ∈ forestsNoRootIn V {q} ∧
      (∀ a ∉ ({q} : Set α), ∀ b : α, ¬ (singleArcDigraph q p).Adj a b) ∧
      subsetWeight v (singleArcDigraph q p) {q} = v q p := by
  refine ⟨le_antisymm ?_ ?_, fun p hne hadj ↦ ?_⟩
  · rw [le_setInfWithTop_iff]; rintro p ⟨hne, hadj⟩
    obtain ⟨hmem, -, hw, -⟩ := singleArcDigraph_mem_forestsNoRootIn v hne hadj
    exact hw ▸ outForestMin_le_of_mem v hmem
  · rw [le_outForestMin_iff]; intro F hF
    obtain ⟨hFV, hF_in, hdisj⟩ := mem_forestsNoRootIn_iff.mp hF
    have hnot_sink : ¬ F.IsSink q := fun hs ↦
      Set.disjoint_right.mp hdisj (Set.mem_singleton q) (mem_inRootSet_iff.mpr hs)
    rw [Digraph.isSink_iff] at hnot_sink; push Not at hnot_sink; obtain ⟨p, hqp⟩ := hnot_sink
    rw [hF_in.subsetWeight_singleton_of_adj v hqp]
    exact setInfWithTop_le_of_mem (Set.toFinite {p : α | p ≠ q ∧ V.Adj q p})
      (fun p ↦ (v q p : WithTop ℝ)) ⟨(hF_in.isLoopless.ne_of_adj hqp).symm, hFV hqp⟩
  · obtain ⟨hmem, hsupp, hw, -⟩ := singleArcDigraph_mem_forestsNoRootIn v hne hadj
    exact ⟨hmem, hsupp, hw⟩

/-- Selects a non-loop outgoing neighbor `p ≠ q` of `q` in `V` attaining `outForestMin V v {q}`, or
`none` when no non-loop outgoing arc leaves `q` in `V`. -/
noncomputable def minOutArcChoice [Finite α] (V : Digraph α) (v : α → α → ℝ) (q : α) :
    Option α :=
  @dite _ (∃ p : α, p ≠ q ∧ V.Adj q p ∧ (v q p : WithTop ℝ) = outForestMin V v {q})
    (Classical.propDecidable _) (fun h ↦ some (Classical.choose h)) (fun _ ↦ none)
lemma minOutArcChoice_def [Finite α] (V : Digraph α) (v : α → α → ℝ) (q : α) :
    minOutArcChoice V v q =
      @dite _ (∃ p : α, p ≠ q ∧ V.Adj q p ∧ (v q p : WithTop ℝ) = outForestMin V v {q})
        (Classical.propDecidable _) (fun h ↦ some (Classical.choose h)) (fun _ ↦ none) := rfl

private lemma minOutArcChoice_eq_none_iff [Finite α] {V : Digraph α} {v : α → α → ℝ} {q : α} :
    minOutArcChoice V v q = none ↔ outForestMin V v {q} = ⊤ := by
  rw [minOutArcChoice_def]
  by_cases hex : ∃ p : α, p ≠ q ∧ V.Adj q p ∧ (v q p : WithTop ℝ) = outForestMin V v {q}
  · rw [classDite_pos hex]; obtain ⟨_, _, _, hmin⟩ := hex
    exact ⟨fun h ↦ (Option.some_ne_none _ h).elim,
      fun htop ↦ (WithTop.coe_ne_top (hmin.trans htop)).elim⟩
  · rw [classDite_neg hex]; refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩; by_contra hne_top
    have hlt : outForestMin V v {q} < ⊤ := lt_top_iff_ne_top.mpr hne_top
    rw [(outForestMin_singleton_eq V v q).1] at hlt
    obtain ⟨p, ⟨hp_ne, hadj⟩, hmin⟩ := exists_mem_eq_setInfWithTop_of_lt_top
      (Set.toFinite {p : α | p ≠ q ∧ V.Adj q p}) (fun p ↦ (v q p : WithTop ℝ)) hlt
    exact hex ⟨p, hp_ne, hadj, hmin.trans (outForestMin_singleton_eq V v q).1.symm⟩

private lemma minOutArcChoice_eq_some_spec [Finite α] {V : Digraph α} {v : α → α → ℝ} {q p : α}
    (h : minOutArcChoice V v q = some p) :
    p ≠ q ∧ V.Adj q p ∧ (v q p : WithTop ℝ) = outForestMin V v {q} := by
  rw [minOutArcChoice_def] at h
  by_cases hex : ∃ p' : α, p' ≠ q ∧ V.Adj q p' ∧ (v q p' : WithTop ℝ) = outForestMin V v {q}
  · rw [classDite_pos hex] at h; injection h with hp_eq; exact hp_eq ▸ Classical.choose_spec hex
  · rw [classDite_neg hex] at h; exact (Option.some_ne_none p h.symm).elim

/-- Ascending insertion sort on `List (α × ℝ)` by second coordinate. -/
noncomputable def deltaSort (l : List (α × ℝ)) : List (α × ℝ) :=
  @List.insertionSort (α × ℝ) (fun a b ↦ a.2 ≤ b.2) (Classical.decRel _) l

/-- Ascending ordered insertion into `List (α × ℝ)` by second coordinate. -/
noncomputable def deltaInsert (x : α × ℝ) (l : List (α × ℝ)) : List (α × ℝ) :=
  @List.orderedInsert (α × ℝ) (fun a b ↦ a.2 ≤ b.2) (Classical.decRel _) x l

private lemma deltaSort_perm (l : List (α × ℝ)) : (deltaSort l).Perm l :=
  @List.perm_insertionSort (α × ℝ) (fun a b ↦ a.2 ≤ b.2) (Classical.decRel _) l
private lemma mem_deltaSort {x : α × ℝ} {l : List (α × ℝ)} : x ∈ deltaSort l ↔ x ∈ l :=
  (deltaSort_perm l).mem_iff
private lemma pairwise_deltaSort (l : List (α × ℝ)) :
    (deltaSort l).Pairwise (fun a b ↦ a.2 ≤ b.2) :=
  @List.pairwise_insertionSort (α × ℝ) (fun a b ↦ a.2 ≤ b.2) (Classical.decRel _)
    ⟨fun a b ↦ le_total a.2 b.2⟩ ⟨fun _ _ _ ↦ le_trans⟩ l
private lemma deltaInsert_perm (x : α × ℝ) (l : List (α × ℝ)) : (deltaInsert x l).Perm (x :: l) :=
  @List.perm_orderedInsert (α × ℝ) (fun a b ↦ a.2 ≤ b.2) (Classical.decRel _) x l
private lemma mem_deltaInsert {a x : α × ℝ} {l : List (α × ℝ)} :
    a ∈ deltaInsert x l ↔ a = x ∨ a ∈ l :=
  @List.mem_orderedInsert (α × ℝ) (fun a b ↦ a.2 ≤ b.2) (Classical.decRel _) a x l
private lemma pairwise_deltaInsert (x : α × ℝ) {l : List (α × ℝ)}
    (hl : l.Pairwise (fun a b ↦ a.2 ≤ b.2)) : (deltaInsert x l).Pairwise (fun a b ↦ a.2 ≤ b.2) :=
  @List.Pairwise.orderedInsert (α × ℝ) (fun a b ↦ a.2 ≤ b.2) (Classical.decRel _)
    ⟨fun a b ↦ le_total a.2 b.2⟩ ⟨fun _ _ _ ↦ le_trans⟩ x l hl

/-- Algorithm state carrying the minimal forest `forest` under study, `focusRoot` awaiting outgoing
evaluation, component weights `muBullet`, cached rootless-on-tree forests `cachedForest`, finite
outgoing minima `upsilonList`, and ascending-sorted finite increments `deltaList`. -/
@[ext] structure BuslovState (α : Type*) where
  /-- Current minimal spanning entering forest under study. -/
  forest : Digraph α
  /-- Root vertex label currently awaiting outgoing-minimum evaluation. -/
  focusRoot : α
  /-- Known component-tree weights indexed by root vertices. -/
  muBullet : α → ℝ
  /-- Stored rootless-on-tree spanning entering forests indexed by root vertices. -/
  cachedForest : α → Digraph α
  /-- List of finite outgoing forest-like minima `(p, μ^\circ_p)` on unexamined roots. -/
  upsilonList : List (α × ℝ)
  /-- Ascending-sorted list of finite root-elimination weight increments. -/
  deltaList : List (α × ℝ)

/-- State invariant for `BuslovState` at parameter `k` (`s.forest` has `k + 1` trees). -/
def BuslovState.Valid [Fintype α] (V : Digraph α) (v : α → α → ℝ) (k : ℕ)
    (s : BuslovState α) : Prop :=
  s.forest ∈ minSpanningForests V v (k + 1) ∧ s.focusRoot ∈ inRoots s.forest ∧
    (∀ q ∈ inRoots s.forest, s.muBullet q = subsetWeight v s.forest (treeVerts s.forest q)) ∧
    s.deltaList.Pairwise (fun a b ↦ a.2 ≤ b.2) ∧ (s.upsilonList.map Prod.fst).Nodup ∧
    (s.deltaList.map Prod.fst).Nodup ∧
    (∀ e : α × ℝ, e ∈ s.upsilonList ↔ e.1 ∈ inRoots s.forest ∧ e.1 ≠ s.focusRoot ∧
      (e.2 : WithTop ℝ) = outForestMin V v (treeVerts s.forest e.1)) ∧
    (∀ d : α × ℝ, d ∈ s.deltaList ↔ d.1 ∈ inRoots s.forest ∧ d.1 ≠ s.focusRoot ∧
      (d.2 : WithTop ℝ) = rootIncrement V s.forest v d.1) ∧
    (∀ e ∈ s.upsilonList, s.cachedForest e.1 ∈ forestsNoRootIn V (treeVerts s.forest e.1) ∧
      (∀ z ∉ treeVerts s.forest e.1, ∀ p : α, ¬ (s.cachedForest e.1).Adj z p) ∧
      subsetWeight v (s.cachedForest e.1) (treeVerts s.forest e.1) = e.2 ∧
      (e.2 : WithTop ℝ) = outForestMin V v (treeVerts s.forest e.1))
lemma BuslovState.valid_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) (k : ℕ)
    (s : BuslovState α) :
    BuslovState.Valid V v k s =
      (s.forest ∈ minSpanningForests V v (k + 1) ∧ s.focusRoot ∈ inRoots s.forest ∧
        (∀ q ∈ inRoots s.forest, s.muBullet q = subsetWeight v s.forest (treeVerts s.forest q)) ∧
        s.deltaList.Pairwise (fun a b ↦ a.2 ≤ b.2) ∧ (s.upsilonList.map Prod.fst).Nodup ∧
        (s.deltaList.map Prod.fst).Nodup ∧
        (∀ e : α × ℝ, e ∈ s.upsilonList ↔ e.1 ∈ inRoots s.forest ∧ e.1 ≠ s.focusRoot ∧
          (e.2 : WithTop ℝ) = outForestMin V v (treeVerts s.forest e.1)) ∧
        (∀ d : α × ℝ, d ∈ s.deltaList ↔ d.1 ∈ inRoots s.forest ∧ d.1 ≠ s.focusRoot ∧
          (d.2 : WithTop ℝ) = rootIncrement V s.forest v d.1) ∧
        (∀ e ∈ s.upsilonList, s.cachedForest e.1 ∈ forestsNoRootIn V (treeVerts s.forest e.1) ∧
          (∀ z ∉ treeVerts s.forest e.1, ∀ p : α, ¬ (s.cachedForest e.1).Adj z p) ∧
          subsetWeight v (s.cachedForest e.1) (treeVerts s.forest e.1) = e.2 ∧
          (e.2 : WithTop ℝ) = outForestMin V v (treeVerts s.forest e.1))) := rfl
@[grind =] theorem BuslovState.valid_iff [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {s : BuslovState α} :
    BuslovState.Valid V v k s ↔
      s.forest ∈ minSpanningForests V v (k + 1) ∧ s.focusRoot ∈ inRoots s.forest ∧
        (∀ q ∈ inRoots s.forest, s.muBullet q = subsetWeight v s.forest (treeVerts s.forest q)) ∧
        s.deltaList.Pairwise (fun a b ↦ a.2 ≤ b.2) ∧ (s.upsilonList.map Prod.fst).Nodup ∧
        (s.deltaList.map Prod.fst).Nodup ∧
        (∀ e : α × ℝ, e ∈ s.upsilonList ↔ e.1 ∈ inRoots s.forest ∧ e.1 ≠ s.focusRoot ∧
          (e.2 : WithTop ℝ) = outForestMin V v (treeVerts s.forest e.1)) ∧
        (∀ d : α × ℝ, d ∈ s.deltaList ↔ d.1 ∈ inRoots s.forest ∧ d.1 ≠ s.focusRoot ∧
          (d.2 : WithTop ℝ) = rootIncrement V s.forest v d.1) ∧
        (∀ e ∈ s.upsilonList, s.cachedForest e.1 ∈ forestsNoRootIn V (treeVerts s.forest e.1) ∧
          (∀ z ∉ treeVerts s.forest e.1, ∀ p : α, ¬ (s.cachedForest e.1).Adj z p) ∧
          subsetWeight v (s.cachedForest e.1) (treeVerts s.forest e.1) = e.2 ∧
          (e.2 : WithTop ℝ) = outForestMin V v (treeVerts s.forest e.1)) := .rfl

/-- Initial single-arc forest map `H^q` constructed from minimum non-loop outgoing arcs in `V`. -/
noncomputable def step1Cached [Finite α] (V : Digraph α) (v : α → α → ℝ) (q : α) : Digraph α :=
  match minOutArcChoice V v q with | none => ⊥ | some p => singleArcDigraph q p

/-- Initial list of finite single-vertex outgoing minima `(q, μ^\circ_q)`. -/
noncomputable def step1Upsilon [Fintype α] (V : Digraph α) (v : α → α → ℝ) : List (α × ℝ) :=
  (Finset.univ : Finset α).toList.filterMap fun q ↦
    (minOutArcChoice V v q).map fun p ↦ (q, v q p)

/-- Initial phase of the Buslov algorithm starting from the empty forest `⊥`. -/
noncomputable def buslovStep1 [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    Option (BuslovState α) :=
  let upsilon₀ := step1Upsilon V v; let delta₀ := deltaSort upsilon₀
  match delta₀ with
  | [] => none
  | (y, muY) :: _ =>
    let x : α := (minOutArcChoice V v y).getD y
    let keepPred : α × ℝ → Bool := fun e ↦ @decide (e.1 ≠ y ∧ e.1 ≠ x) (Classical.propDecidable _)
    some (BuslovState.mk (arcReplace ⊥ (step1Cached V v y) {y}) x
      (fun q ↦ @ite _ (q = x) (Classical.propDecidable _) (0 + muY) 0)
      (step1Cached V v) (upsilon₀.filter keepPred) (delta₀.filter keepPred))
lemma buslovStep1_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    buslovStep1 V v =
      (let upsilon₀ := step1Upsilon V v; let delta₀ := deltaSort upsilon₀
       match delta₀ with
       | [] => none
       | (y, muY) :: _ =>
         let x : α := (minOutArcChoice V v y).getD y
         let keepPred : α × ℝ → Bool :=
           fun e ↦ @decide (e.1 ≠ y ∧ e.1 ≠ x) (Classical.propDecidable _)
         some (BuslovState.mk (arcReplace ⊥ (step1Cached V v y) {y}) x
           (fun q ↦ @ite _ (q = x) (Classical.propDecidable _) (0 + muY) 0)
           (step1Cached V v) (upsilon₀.filter keepPred) (delta₀.filter keepPred))) := rfl

/-- Updates `(upsilonList, deltaList, cachedForest)` by invoking `computeOutForestMin` once. -/
noncomputable def buslovPostCle [Fintype α] (V : Digraph α) (v : α → α → ℝ)
    (s : BuslovState α) : List (α × ℝ) × List (α × ℝ) × (α → Digraph α) :=
  match computeOutForestMin V v (treeVerts s.forest s.focusRoot) with
  | none => (s.upsilonList, s.deltaList, s.cachedForest)
  | some (Hx, muCircX) =>
    ((s.focusRoot, muCircX) :: s.upsilonList,
     deltaInsert (s.focusRoot, muCircX - s.muBullet s.focusRoot) s.deltaList,
     fun q ↦ @ite _ (q = s.focusRoot) (Classical.propDecidable _) Hx (s.cachedForest q))
lemma buslovPostCle_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) (s : BuslovState α) :
    buslovPostCle V v s =
      match computeOutForestMin V v (treeVerts s.forest s.focusRoot) with
      | none => (s.upsilonList, s.deltaList, s.cachedForest)
      | some (Hx, muCircX) =>
        ((s.focusRoot, muCircX) :: s.upsilonList,
         deltaInsert (s.focusRoot, muCircX - s.muBullet s.focusRoot) s.deltaList,
         fun q ↦ @ite _ (q = s.focusRoot) (Classical.propDecidable _) Hx (s.cachedForest q)) := rfl

/-- Absorbing root in `inRoots F` containing the head of the unique exit arc of `H` from `D`. -/
noncomputable def buslovAbsorbingRoot [Fintype α] (F H : Digraph α) (y fallback : α) : α :=
  let Y := treeVerts F y; let D := inducedComponentOf H Y y
  @dite _ (∃ e : α × α, H.Adj e.1 e.2 ∧ e.1 ∈ D ∧ e.2 ∉ Y) (Classical.propDecidable _)
    (fun hex ↦ @dite _ (∃ r : α, r ∈ inRoots F ∧ (Classical.choose hex).2 ∈ treeVerts F r)
      (Classical.propDecidable _) (fun hr ↦ Classical.choose hr) (fun _ ↦ fallback))
    (fun _ ↦ fallback)

/-- Recurrent step of the Buslov algorithm: invokes `computeOutForestMin` once via `buslovPostCle`
and performs the surgical arc replacement on the minimum-increment root `y`. -/
noncomputable def buslovRecurrentStep [Fintype α] (V : Digraph α) (v : α → α → ℝ)
    (s : BuslovState α) : Option (BuslovState α) :=
  let post := buslovPostCle V v s
  match post.2.1 with
  | [] => none
  | (y, _) :: _ =>
    let H := post.2.2 y; let Y := treeVerts s.forest y
    let xNew := buslovAbsorbingRoot s.forest H y s.focusRoot
    let keepPred : α × ℝ → Bool :=
      fun e ↦ @decide (e.1 ≠ y ∧ e.1 ≠ xNew) (Classical.propDecidable _)
    some (BuslovState.mk (arcReplace s.forest H (inducedComponentOf H Y y)) xNew
      (fun q ↦ @ite _ (q = xNew) (Classical.propDecidable _)
        (s.muBullet xNew + subsetWeight v H Y) (s.muBullet q))
      post.2.2 (post.1.filter keepPred) (post.2.1.filter keepPred))
lemma buslovRecurrentStep_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) (s : BuslovState α) :
    buslovRecurrentStep V v s =
      (let post := buslovPostCle V v s
       match post.2.1 with
       | [] => none
       | (y, _) :: _ =>
         let H := post.2.2 y; let Y := treeVerts s.forest y
         let xNew := buslovAbsorbingRoot s.forest H y s.focusRoot
         let keepPred : α × ℝ → Bool :=
           fun e ↦ @decide (e.1 ≠ y ∧ e.1 ≠ xNew) (Classical.propDecidable _)
         some (BuslovState.mk (arcReplace s.forest H (inducedComponentOf H Y y)) xNew
           (fun q ↦ @ite _ (q = xNew) (Classical.propDecidable _)
             (s.muBullet xNew + subsetWeight v H Y) (s.muBullet q))
           post.2.2 (post.1.filter keepPred) (post.2.1.filter keepPred))) := rfl

/-- Iterates `buslovRecurrentStep V v` for at most `m` steps starting from `s`. -/
noncomputable def buslovRecurrentLoop [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    ℕ → BuslovState α → List (Digraph α)
  | 0, _ => []
  | m + 1, s => match buslovRecurrentStep V v s with
    | none => [] | some s' => s'.forest :: buslovRecurrentLoop V v m s'
@[simp] theorem buslovRecurrentLoop_zero [Fintype α] (V : Digraph α) (v : α → α → ℝ)
    (s : BuslovState α) : buslovRecurrentLoop V v 0 s = [] := rfl
@[simp] theorem buslovRecurrentLoop_succ [Fintype α] (V : Digraph α) (v : α → α → ℝ) (m : ℕ)
    (s : BuslovState α) :
    buslovRecurrentLoop V v (m + 1) s = match buslovRecurrentStep V v s with
      | none => [] | some s' => s'.forest :: buslovRecurrentLoop V v m s' := rfl

/-- Executes the full Buslov algorithm on `(V, v)` starting from the empty `N`-tree forest `⊥`. -/
noncomputable def runBuslovAlgorithm [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    List (Digraph α) :=
  match buslovStep1 V v with
  | none => [⊥]
  | some s₁ => ⊥ :: s₁.forest :: buslovRecurrentLoop V v (Fintype.card α - 2) s₁
lemma runBuslovAlgorithm_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    runBuslovAlgorithm V v =
      match buslovStep1 V v with
      | none => [⊥]
      | some s₁ => ⊥ :: s₁.forest :: buslovRecurrentLoop V v (Fintype.card α - 2) s₁ := rfl

/-- `runBuslovAlgorithm V v` is always nonempty (starting with `⊥`). -/
theorem runBuslovAlgorithm_ne_nil [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    runBuslovAlgorithm V v ≠ [] := by
  rw [runBuslovAlgorithm_def]; cases buslovStep1 V v <;> simp

private lemma treeVerts_bot_eq_singleton (q : α) : treeVerts (⊥ : Digraph α) q = {q} := by
  ext z; rw [mem_treeVerts_iff, Digraph.toWCC_eq_iff_reachable, Set.mem_singleton_iff]
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ .rfl⟩
  cases p with | nil => rfl | cons hadj _ => rcases hadj.2 with h | h <;> exact h.elim

private lemma inducedComponentOf_singleton {H : Digraph α} (q : α) :
    inducedComponentOf H {q} q = {q} :=
  Set.Subset.antisymm (inducedComponentOf_subset H {q} q)
    (Set.singleton_subset_iff.mpr (self_mem_inducedComponentOf (Set.mem_singleton q)))

private lemma nodup_fst_step1Upsilon [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    ((step1Upsilon V v).map Prod.fst).Nodup := by
  have hsub : ∀ l : List α, List.Sublist
      ((l.filterMap fun q ↦ (minOutArcChoice V v q).map fun p ↦ (q, v q p)).map Prod.fst) l := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filterMap_cons]
      cases minOutArcChoice V v a with
      | none => exact ih.cons a
      | some p => simpa using ih.cons_cons a
  exact (hsub _).nodup (Finset.nodup_toList _)

private lemma nodup_map_fst_filter {l : List (α × ℝ)} (hnodup : (l.map Prod.fst).Nodup)
    (p : α × ℝ → Bool) : ((l.filter p).map Prod.fst).Nodup :=
  ((List.filter_sublist).map Prod.fst).nodup hnodup

/-- `buslovStep1 V v = none` if and only if no spanning entering forest with fewer than
`Fintype.card α` trees exists in `V`. -/
theorem buslovStep1_none_iff [Fintype α] {V : Digraph α} {v : α → α → ℝ} :
    buslovStep1 V v = none ↔ ∀ m < Fintype.card α, spanningForests V m = ∅ := by
  have hperm := deltaSort_perm (step1Upsilon V v)
  have hstep_none : buslovStep1 V v = none ↔ step1Upsilon V v = [] := by
    rw [buslovStep1_def]; dsimp only
    cases hδ : deltaSort (step1Upsilon V v) with
    | nil => rw [hδ] at hperm; exact ⟨fun _ ↦ hperm.nil_eq.symm, fun _ ↦ rfl⟩
    | cons head _ =>
      rcases head with ⟨y, muY⟩
      refine ⟨fun h ↦ (Option.some_ne_none _ h).elim, fun hu_nil ↦ ?_⟩
      rw [hu_nil] at hperm hδ; have hnil := hperm.symm.nil_eq; rw [← hnil] at hδ; nomatch hδ
  rw [hstep_none, List.eq_nil_iff_forall_not_mem]
  have hall_choice : (∀ e : α × ℝ, e ∉ step1Upsilon V v) ↔
      ∀ q : α, minOutArcChoice V v q = none := by
    simp only [step1Upsilon, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and]
    refine ⟨fun hall q ↦ ?_, fun hnone ⟨q, r⟩ ⟨q', hopt⟩ ↦ ?_⟩
    · cases hq : minOutArcChoice V v q with
      | none => rfl
      | some p => exact (hall (q, v q p) ⟨q, by simp [hq]⟩).elim
    · rw [hnone q'] at hopt; simp at hopt
  rw [hall_choice]; simp only [minOutArcChoice_eq_none_iff]
  refine ⟨fun hall m hm ↦ ?_, fun hemp q ↦ ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]; intro F hF
    obtain ⟨hFV, hF_in, hcard⟩ := mem_spanningForests_iff.mp hF
    have hF_bot : F = ⊥ := by
      ext a b; simp only [Digraph.bot_adj, iff_false]; intro hab
      obtain ⟨hmem, -, hw, -⟩ :=
        singleArcDigraph_mem_forestsNoRootIn v (hF_in.isLoopless.ne_of_adj hab).symm (hFV hab)
      have hle := outForestMin_le_of_mem v hmem
      rw [hall a, hw, top_le_iff] at hle; exact WithTop.coe_ne_top hle
    subst hF_bot; rw [inRoots_bot, Finset.card_univ] at hcard; omega
  · by_contra hne_top
    have hlt : outForestMin V v {q} < ⊤ := lt_top_iff_ne_top.mpr hne_top
    rw [(outForestMin_singleton_eq V v q).1] at hlt
    obtain ⟨p, ⟨hp_ne, hadj⟩, -⟩ := exists_mem_eq_setInfWithTop_of_lt_top
      (Set.toFinite {p : α | p ≠ q ∧ V.Adj q p}) (fun p ↦ (v q p : WithTop ℝ)) hlt
    have hcard_ge_two : 2 ≤ Fintype.card α := by
      classical
      have := Finset.card_le_card (Finset.subset_univ ({p, q} : Finset α))
      rwa [Finset.card_pair hp_ne, Finset.card_univ] at this
    obtain ⟨hmem, -, -, -⟩ := singleArcDigraph_mem_forestsNoRootIn v hp_ne hadj
    have hbot_span : (⊥ : Digraph α) ∈ spanningForests V ((Fintype.card α - 1) + 1) := by
      have hN : (Fintype.card α - 1) + 1 = Fintype.card α := by omega
      rw [hN, spanningForests_card_univ]; exact Set.mem_singleton ⊥
    have hq_root : q ∈ inRoots (⊥ : Digraph α) := by rw [inRoots_bot]; exact Finset.mem_univ q
    have hH_mem : singleArcDigraph q p ∈ forestsNoRootIn V (treeVerts (⊥ : Digraph α) q) := by
      rwa [treeVerts_bot_eq_singleton]
    have hspan := arcReplace_treeVerts_mem_spanningForests_of_noRoot hbot_span hq_root hH_mem
    rw [hemp (Fintype.card α - 1) (by omega)] at hspan; exact hspan

private def FullListsValid [Fintype α] (V F : Digraph α) (v : α → α → ℝ)
    (upsilon' delta' : List (α × ℝ)) (cached' : α → Digraph α) : Prop :=
  delta'.Pairwise (fun a b ↦ a.2 ≤ b.2) ∧
    (upsilon'.map Prod.fst).Nodup ∧ (delta'.map Prod.fst).Nodup ∧
    (∀ e : α × ℝ, e ∈ upsilon' ↔
      e.1 ∈ inRoots F ∧ (e.2 : WithTop ℝ) = outForestMin V v (treeVerts F e.1)) ∧
    (∀ d : α × ℝ, d ∈ delta' ↔ d.1 ∈ inRoots F ∧ (d.2 : WithTop ℝ) = rootIncrement V F v d.1) ∧
    (∀ e ∈ upsilon', cached' e.1 ∈ forestsNoRootIn V (treeVerts F e.1) ∧
      (∀ z ∉ treeVerts F e.1, ∀ p : α, ¬ (cached' e.1).Adj z p) ∧
      subsetWeight v (cached' e.1) (treeVerts F e.1) = e.2 ∧
      (e.2 : WithTop ℝ) = outForestMin V v (treeVerts F e.1))

private lemma valid_of_fullLists [Fintype α] {V F : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {muBullet : α → ℝ} {upsilon' delta' : List (α × ℝ)} {cached' : α → Digraph α}
    {y : α} {incY : ℝ} {tail : List (α × ℝ)}
    (hF_min : F ∈ minSpanningForests V v ((k + 1) + 1))
    (hMuBullet : ∀ q ∈ inRoots F, muBullet q = subsetWeight v F (treeVerts F q))
    (hFull : FullListsValid V F v upsilon' delta' cached')
    (hDeltaCons : delta' = (y, incY) :: tail) {xNew : α} (hxNew_in : xNew ∈ inRoots F)
    {w u : α} (hwu : (cached' y).Adj w u)
    (hwD : w ∈ inducedComponentOf (cached' y) (treeVerts F y) y)
    (hu_notY : u ∉ treeVerts F y) (huX : u ∈ treeVerts F xNew) :
    let H := cached' y; let Y := treeVerts F y
    let keepPred : α × ℝ → Bool :=
      fun e ↦ @decide (e.1 ≠ y ∧ e.1 ≠ xNew) (Classical.propDecidable _)
    let sNew : BuslovState α := BuslovState.mk (arcReplace F H (inducedComponentOf H Y y)) xNew
      (fun q ↦ @ite _ (q = xNew) (Classical.propDecidable _)
        (muBullet xNew + subsetWeight v H Y) (muBullet q))
      cached' (upsilon'.filter keepPred) (delta'.filter keepPred)
    BuslovState.Valid V v k sNew ∧
      IsDescendantVia V F (arcReplace F H (inducedComponentOf H Y y)) y := by
  intro H Y keepPred sNew
  let FNew := arcReplace F H (inducedComponentOf H Y y)
  obtain ⟨hDeltaSorted, hUpsilonNodup, hDeltaNodup, hUpsilonMem, hDeltaMem, hCached⟩ := hFull
  obtain ⟨hy_in, hincY_eq⟩ := (hDeltaMem (y, incY)).mp (hDeltaCons ▸ List.mem_cons_self)
  have hy_min : rootIncrement V F v y = (inRoots F).inf (rootIncrement V F v) := by
    refine le_antisymm ?_ (Finset.inf_le hy_in); rw [Finset.le_inf_iff]; intro q hq
    rcases eq_top_or_lt_top (rootIncrement V F v q) with htop | hlt
    · rw [htop]; exact le_top
    · obtain ⟨incQ, hincQ⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
      have hq_mem : (q, incQ) ∈ delta' := (hDeltaMem (q, incQ)).mpr ⟨hq, hincQ⟩
      rw [hDeltaCons] at hq_mem hDeltaSorted
      rcases List.mem_cons.mp hq_mem with hpair | htail
      · injection hpair with hqy _; subst hqy; exact le_rfl
      · have hle : incY ≤ incQ := (List.pairwise_cons.mp hDeltaSorted).1 (q, incQ) htail
        rw [← hincY_eq, ← hincQ, WithTop.coe_le_coe]; exact hle
  have houtY_lt : outForestMin V v Y < ⊤ := by
    have hinc_lt : rootIncrement V F v y < ⊤ := hincY_eq ▸ WithTop.coe_lt_top incY
    rwa [rootIncrement_def, subReal_lt_top_iff] at hinc_lt
  obtain ⟨muY, hmuY_eq⟩ := WithTop.ne_top_iff_exists.mp houtY_lt.ne
  obtain ⟨hH_noRoot, _, hH_wt, hH_min'⟩ := hCached (y, muY) ((hUpsilonMem _).mpr ⟨hy_in, hmuY_eq⟩)
  have hH_min : (subsetWeight v H Y : WithTop ℝ) = outForestMin V v Y := by rw [hH_wt, hH_min']
  obtain ⟨hFNew_min, hFNew_desc, -⟩ :=
    theorem_two_bypass_pseudoDescendants hF_min hy_in hy_min hH_noRoot hH_min
  obtain ⟨hxNew_R, _, hRx_eq, hsub_wt, -⟩ :=
    forestMin_absorbing_tree_eq hF_min hy_in hy_min hH_noRoot hH_min hwu hwD hu_notY hxNew_in huX
  have hroots_eq :=
    (mem_pseudoDescendants_iff.mp (isDescendantVia_iff.mp hFNew_desc).1).choose_spec.2.2.2.1
  have hmem_FNew_iff : ∀ q : α, q ∈ inRoots FNew ∧ q ≠ xNew ↔
      q ∈ inRoots F ∧ q ≠ y ∧ q ≠ xNew := fun q ↦ by
    rw [mem_inRoots_iff, ← mem_inRootSet_iff, hroots_eq, Set.mem_sdiff, Set.mem_singleton_iff,
      mem_inRootSet_iff, ← mem_inRoots_iff]; tauto
  have hother_tree : ∀ q ∈ inRoots FNew, q ≠ xNew → treeVerts FNew q = treeVerts F q ∧
      subsetWeight v FNew (treeVerts FNew q) = subsetWeight v F (treeVerts F q) := by
    intro q hq hqx
    obtain ⟨htree_q, hadj_q⟩ :=
      treeVerts_and_adj_eq_of_ne_absorbingRoot hFNew_desc hxNew_R hRx_eq hq hqx
    have hcongr := subsetWeight_congr v hadj_q
    exact ⟨htree_q, by rw [hcongr, htree_q]⟩
  refine ⟨BuslovState.valid_iff.mpr ⟨hFNew_min, hxNew_R, ?_, hDeltaSorted.filter keepPred,
    nodup_map_fst_filter hUpsilonNodup keepPred, nodup_map_fst_filter hDeltaNodup keepPred,
    ?_, ?_, ?_⟩, hFNew_desc⟩
  · intro q hq; by_cases hqx : q = xNew
    · subst hqx; change @ite _ (q = q) (Classical.propDecidable _) _ _ = _
      rw [classIte_pos rfl, hMuBullet q hxNew_in, hsub_wt]
    · change @ite _ (q = xNew) (Classical.propDecidable _) _ _ = _
      rw [classIte_neg hqx, (hother_tree q hq hqx).2]
      exact hMuBullet q ((hmem_FNew_iff q).mp ⟨hq, hqx⟩).1
  · intro e; simp only [sNew, List.mem_filter, keepPred, classDecide_eq_true_iff, hUpsilonMem]
    refine ⟨fun ⟨⟨heF, he_out⟩, hey, hex⟩ ↦ ?_, fun ⟨heR, hex, he_out⟩ ↦ ?_⟩
    · have heR := ((hmem_FNew_iff e.1).mpr ⟨heF, hey, hex⟩).1
      rw [(hother_tree e.1 heR hex).1]; exact ⟨heR, hex, he_out⟩
    · obtain ⟨heF, hey, _⟩ := (hmem_FNew_iff e.1).mp ⟨heR, hex⟩
      rw [← (hother_tree e.1 heR hex).1]; exact ⟨⟨heF, he_out⟩, hey, hex⟩
  · intro d; simp only [sNew, List.mem_filter, keepPred, classDecide_eq_true_iff, hDeltaMem]
    refine ⟨fun ⟨⟨hdF, hd_inc⟩, hdy, hdx⟩ ↦ ?_, fun ⟨hdR, hdx, hd_inc⟩ ↦ ?_⟩
    · have hdR := ((hmem_FNew_iff d.1).mpr ⟨hdF, hdy, hdx⟩).1
      obtain ⟨htree_d, hwt_d⟩ := hother_tree d.1 hdR hdx
      exact ⟨hdR, hdx, by rw [rootIncrement_def, hwt_d, htree_d, ← rootIncrement_def]; exact hd_inc⟩
    · obtain ⟨hdF, hdy, _⟩ := (hmem_FNew_iff d.1).mp ⟨hdR, hdx⟩
      obtain ⟨htree_d, hwt_d⟩ := hother_tree d.1 hdR hdx
      refine ⟨⟨hdF, ?_⟩, hdy, hdx⟩
      rw [rootIncrement_def, ← hwt_d, ← htree_d, ← rootIncrement_def]; exact hd_inc
  · intro e he_filt; obtain ⟨he_ups, he_keep⟩ := List.mem_filter.mp he_filt
    obtain ⟨hey, hex⟩ := classDecide_eq_true_iff.mp he_keep
    have heR := ((hmem_FNew_iff e.1).mpr ⟨((hUpsilonMem e).mp he_ups).1, hey, hex⟩).1
    rw [(hother_tree e.1 heR hex).1]; exact hCached e he_ups

/-- Whenever `buslovStep1 V v = some s₁`, `2 ≤ Fintype.card α`, `s₁` satisfies
`BuslovState.Valid V v (Fintype.card α - 2) s₁`, and `s₁.forest` is a descendant of `⊥`. -/
theorem buslovStep1_some_valid [Fintype α] {V : Digraph α} {v : α → α → ℝ} {s₁ : BuslovState α}
    (hsome : buslovStep1 V v = some s₁) :
    2 ≤ Fintype.card α ∧ BuslovState.Valid V v (Fintype.card α - 2) s₁ ∧
      IsDescendant V ⊥ s₁.forest := by
  let upsilon₀ := step1Upsilon V v; let delta₀ := deltaSort upsilon₀
  rw [buslovStep1_def] at hsome; dsimp only at hsome
  cases hδ : deltaSort (step1Upsilon V v) with
  | nil => rw [hδ] at hsome; exact (Option.some_ne_none s₁ hsome.symm).elim
  | cons head tail =>
    rcases head with ⟨y, muY⟩; rw [hδ] at hsome; injection hsome with hs₁_eq
    have hups_mem : ∀ e : α × ℝ, e ∈ upsilon₀ ↔ e.1 ∈ inRoots (⊥ : Digraph α) ∧
        (e.2 : WithTop ℝ) = outForestMin V v (treeVerts (⊥ : Digraph α) e.1) := by
      intro ⟨q, r⟩; rw [inRoots_bot, treeVerts_bot_eq_singleton]
      simp only [Finset.mem_univ, true_and, upsilon₀, step1Upsilon, List.mem_filterMap,
        Finset.mem_toList]
      refine ⟨?_, ?_⟩
      · rintro ⟨q', hmap⟩
        cases hchoice : minOutArcChoice V v q' with
        | none => rw [hchoice] at hmap; simp at hmap
        | some p =>
          rw [hchoice, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
          obtain ⟨rfl, rfl⟩ := hmap; exact (minOutArcChoice_eq_some_spec hchoice).2.2
      · intro hr_eq
        have hne_top : outForestMin V v {q} ≠ ⊤ := fun htop ↦ WithTop.coe_ne_top (hr_eq.trans htop)
        cases hchoice : minOutArcChoice V v q with
        | none => exact (hne_top (minOutArcChoice_eq_none_iff.mp hchoice)).elim
        | some p =>
          have hsp := (minOutArcChoice_eq_some_spec hchoice).2.2
          exact ⟨q, by simp [hchoice, WithTop.coe_inj.mp (hsp.trans hr_eq.symm)]⟩
    have hdelta_mem : ∀ d : α × ℝ, d ∈ delta₀ ↔ d.1 ∈ inRoots (⊥ : Digraph α) ∧
        (d.2 : WithTop ℝ) = rootIncrement V (⊥ : Digraph α) v d.1 := fun d ↦ by
      rw [mem_deltaSort, hups_mem, rootIncrement_def, subsetWeight_bot, subReal_zero]
    have hcached_spec : ∀ e ∈ upsilon₀,
        step1Cached V v e.1 ∈ forestsNoRootIn V (treeVerts (⊥ : Digraph α) e.1) ∧
          (∀ z ∉ treeVerts (⊥ : Digraph α) e.1, ∀ p : α, ¬ (step1Cached V v e.1).Adj z p) ∧
          subsetWeight v (step1Cached V v e.1) (treeVerts (⊥ : Digraph α) e.1) = e.2 ∧
          (e.2 : WithTop ℝ) = outForestMin V v (treeVerts (⊥ : Digraph α) e.1) := by
      rintro ⟨q, r⟩ he; have hout_eq := ((hups_mem (q, r)).mp he).2
      rw [treeVerts_bot_eq_singleton] at hout_eq ⊢
      cases hchoice : minOutArcChoice V v q with
      | none =>
        exact (WithTop.coe_ne_top (hout_eq.trans (minOutArcChoice_eq_none_iff.mp hchoice))).elim
      | some p =>
        obtain ⟨hp_ne, hadj, hp_min⟩ := minOutArcChoice_eq_some_spec hchoice
        have hrp : v q p = r := WithTop.coe_inj.mp (hp_min.trans hout_eq.symm)
        obtain ⟨hmem, hsupp, hw, -⟩ := singleArcDigraph_mem_forestsNoRootIn v hp_ne hadj
        have hcached_eq : step1Cached V v q = singleArcDigraph q p := by simp [step1Cached, hchoice]
        rw [hcached_eq, hw, hrp]; exact ⟨hmem, hsupp, rfl, hout_eq⟩
    have hy_mem_d : (y, muY) ∈ delta₀ := by
      change (y, muY) ∈ deltaSort (step1Upsilon V v); rw [hδ]; exact List.mem_cons_self
    have hy_inc := ((hdelta_mem (y, muY)).mp hy_mem_d).2
    rw [rootIncrement_def, subsetWeight_bot, subReal_zero, treeVerts_bot_eq_singleton] at hy_inc
    cases hchoice_y : minOutArcChoice V v y with
    | none =>
      exact (WithTop.coe_ne_top (hy_inc.trans (minOutArcChoice_eq_none_iff.mp hchoice_y))).elim
    | some x =>
      obtain ⟨hxy, hadj_yx, hvyx⟩ := minOutArcChoice_eq_some_spec hchoice_y
      have hmuY_eq : muY = v y x := WithTop.coe_inj.mp (hy_inc.trans hvyx.symm)
      have hN_ge_two : 2 ≤ Fintype.card α := by
        classical
        have := Finset.card_le_card (Finset.subset_univ ({x, y} : Finset α))
        rwa [Finset.card_pair hxy, Finset.card_univ] at this
      have hbot_min : (⊥ : Digraph α) ∈
          minSpanningForests V v (((Fintype.card α - 2) + 1) + 1) := by
        have hN : ((Fintype.card α - 2) + 1) + 1 = Fintype.card α := by omega
        rw [hN, minSpanningForests_card_univ]; exact Set.mem_singleton ⊥
      have hups_nodup := nodup_fst_step1Upsilon V v
      have hfull : FullListsValid V (⊥ : Digraph α) v upsilon₀ delta₀ (step1Cached V v) :=
        ⟨pairwise_deltaSort upsilon₀, hups_nodup,
          ((deltaSort_perm upsilon₀).map Prod.fst).nodup_iff.mpr hups_nodup,
          hups_mem, hdelta_mem, hcached_spec⟩
      have hcached_y : step1Cached V v y = singleArcDigraph y x := by simp [step1Cached, hchoice_y]
      have hwu : (step1Cached V v y).Adj y x := by rw [hcached_y]; exact ⟨rfl, rfl⟩
      have hu_notY : x ∉ treeVerts (⊥ : Digraph α) y := by
        rw [treeVerts_bot_eq_singleton, Set.mem_singleton_iff]; exact hxy
      have hx_in : x ∈ inRoots (⊥ : Digraph α) := by rw [inRoots_bot]; exact Finset.mem_univ x
      obtain ⟨hvalid, hdesc⟩ := valid_of_fullLists hbot_min
        (fun _ _ ↦ (subsetWeight_bot v _).symm) hfull hδ hx_in hwu
        (self_mem_inducedComponentOf (self_mem_treeVerts _ y)) hu_notY (self_mem_treeVerts _ x)
      have hind_eq : inducedComponentOf (step1Cached V v y) (treeVerts (⊥ : Digraph α) y) y = {y} :=
        by rw [treeVerts_bot_eq_singleton, inducedComponentOf_singleton]
      have hwt_hy : subsetWeight v (step1Cached V v y) (treeVerts (⊥ : Digraph α) y) = muY := by
        rw [treeVerts_bot_eq_singleton, hcached_y,
          (singleArcDigraph_mem_forestsNoRootIn v hxy hadj_yx).2.2.1, hmuY_eq]
      rw [← hδ, ← hind_eq, ← hwt_hy, hchoice_y, Option.getD_some] at hs₁_eq
      rw [← hs₁_eq]; exact ⟨hN_ge_two, hvalid, hdesc.isDescendant⟩

private lemma buslovPostCle_spec [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {s : BuslovState α} (hs : BuslovState.Valid V v k s) :
    let post := buslovPostCle V v s
    FullListsValid V s.forest v post.1 post.2.1 post.2.2 := by
  obtain ⟨_, hfocus, hmu, hsorted, hups_nodup, hdel_nodup, hups_mem, hdel_mem, hcached⟩ :=
    BuslovState.valid_iff.mp hs
  dsimp only; rw [buslovPostCle_def]
  cases hcle : computeOutForestMin V v (treeVerts s.forest s.focusRoot) with
  | none =>
    dsimp only; have htop := computeOutForestMin_eq_none_iff.mp hcle
    have hinc_top : rootIncrement V s.forest v s.focusRoot = ⊤ := by
      rw [rootIncrement_def, htop, subReal_top]
    refine ⟨hsorted, hups_nodup, hdel_nodup, fun e ↦ ?_, fun d ↦ ?_, hcached⟩
    · rw [hups_mem]; refine ⟨fun ⟨h₁, _, h₃⟩ ↦ ⟨h₁, h₃⟩, fun ⟨h₁, h₃⟩ ↦ ⟨h₁, fun heq ↦ ?_, h₃⟩⟩
      rw [heq, htop] at h₃; exact WithTop.coe_ne_top h₃
    · rw [hdel_mem]; refine ⟨fun ⟨h₁, _, h₃⟩ ↦ ⟨h₁, h₃⟩, fun ⟨h₁, h₃⟩ ↦ ⟨h₁, fun heq ↦ ?_, h₃⟩⟩
      rw [heq, hinc_top] at h₃; exact WithTop.coe_ne_top h₃
  | some pair =>
    rcases pair with ⟨Hx, muCircX⟩; dsimp only
    obtain ⟨hHx_mem, hHx_supp, hHx_wt, _, hmuX_eq⟩ := computeOutForestMin_eq_some_spec hcle
    have hfocus_not_ups : s.focusRoot ∉ s.upsilonList.map Prod.fst := fun hmem ↦ by
      obtain ⟨e, he, hfst⟩ := List.mem_map.mp hmem; exact ((hups_mem e).mp he).2.1 hfst
    have hfocus_not_del : s.focusRoot ∉ s.deltaList.map Prod.fst := fun hmem ↦ by
      obtain ⟨d, hd, hfst⟩ := List.mem_map.mp hmem; exact ((hdel_mem d).mp hd).2.1 hfst
    have hdel'_nodup := ((deltaInsert_perm
      (s.focusRoot, muCircX - s.muBullet s.focusRoot) s.deltaList).map Prod.fst).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨hfocus_not_del, hdel_nodup⟩)
    have hinc_focus : ((muCircX - s.muBullet s.focusRoot : ℝ) : WithTop ℝ) =
        rootIncrement V s.forest v s.focusRoot := by
      rw [rootIncrement_def, ← hmuX_eq, hmu s.focusRoot hfocus, subReal_coe]
    refine ⟨pairwise_deltaInsert _ hsorted,
      by simpa using List.nodup_cons.mpr ⟨hfocus_not_ups, hups_nodup⟩,
      hdel'_nodup, fun e ↦ ?_, fun d ↦ ?_, fun e he ↦ ?_⟩
    · rw [List.mem_cons, hups_mem]; refine ⟨?_, fun ⟨he_in, he_out⟩ ↦ ?_⟩
      · rintro (rfl | ⟨he_in, _, he_out⟩); exacts [⟨hfocus, hmuX_eq⟩, ⟨he_in, he_out⟩]
      · by_cases heq : e.1 = s.focusRoot
        · rcases e with ⟨q, r⟩; dsimp only at heq he_out; subst heq
          exact .inl (Prod.ext rfl (WithTop.coe_inj.mp (he_out.trans hmuX_eq.symm)))
        · exact .inr ⟨he_in, heq, he_out⟩
    · rw [mem_deltaInsert, hdel_mem]; refine ⟨?_, fun ⟨hd_in, hd_inc⟩ ↦ ?_⟩
      · rintro (rfl | ⟨hd_in, _, hd_inc⟩); exacts [⟨hfocus, hinc_focus⟩, ⟨hd_in, hd_inc⟩]
      · by_cases heq : d.1 = s.focusRoot
        · rcases d with ⟨q, r⟩; dsimp only at heq hd_inc; subst heq
          exact .inl (Prod.ext rfl (WithTop.coe_inj.mp (hd_inc.trans hinc_focus.symm)))
        · exact .inr ⟨hd_in, heq, hd_inc⟩
    · dsimp only
      rcases List.mem_cons.mp he with rfl | he_tail
      · rw [classIte_pos rfl]; exact ⟨hHx_mem, hHx_supp, hHx_wt, hmuX_eq⟩
      · rw [classIte_neg ((hups_mem e).mp he_tail).2.1]; exact hcached e he_tail

/-- Early-termination soundness: if `BuslovState.Valid V v k s` holds and
`buslovRecurrentStep V v s = none`, then `spanningForests V m = ∅` for all `m ≤ k`. -/
theorem buslovRecurrentStep_none_spec [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {s : BuslovState α} (hs : BuslovState.Valid V v k s)
    (hnone : buslovRecurrentStep V v s = none) :
    ∀ m ≤ k, spanningForests V m = ∅ := by
  obtain ⟨_, _, _, _, hdel_mem, _⟩ := buslovPostCle_spec hs
  have hF_span := (mem_minSpanningForests_iff.mp (BuslovState.valid_iff.mp hs).1).1
  rw [spanningForests_le_eq_empty_iff hF_span,
    spanningForests_eq_empty_iff_forall_outForestMin_eq_top v hF_span]
  intro q hq; by_contra hne_top
  have hinc_lt : rootIncrement V s.forest v q < ⊤ := by
    rw [rootIncrement_def, subReal_lt_top_iff]; exact lt_top_iff_ne_top.mpr hne_top
  obtain ⟨incQ, hincQ⟩ := WithTop.ne_top_iff_exists.mp hinc_lt.ne
  have hmem_del : (q, incQ) ∈ (buslovPostCle V v s).2.1 := (hdel_mem (q, incQ)).mpr ⟨hq, hincQ⟩
  rw [buslovRecurrentStep_def] at hnone; dsimp only at hnone
  cases hδ : (buslovPostCle V v s).2.1 with
  | nil => rw [hδ] at hmem_del; exact List.not_mem_nil hmem_del
  | cons head _ =>
    rcases head with ⟨y, incY⟩; rw [hδ] at hnone; dsimp only at hnone
    exact (Option.some_ne_none _ hnone).elim

/-- Recurrent step soundness: if `BuslovState.Valid V v k s` holds and
`buslovRecurrentStep V v s = some s'`, then `1 ≤ k`, `BuslovState.Valid V v (k - 1) s'`,
`s'.forest ∈ minSpanningForests V v k`, and `IsDescendant V s.forest s'.forest`. -/
theorem buslovRecurrentStep_some_valid [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {s s' : BuslovState α} (hs : BuslovState.Valid V v k s)
    (hsome : buslovRecurrentStep V v s = some s') :
    1 ≤ k ∧ BuslovState.Valid V v (k - 1) s' ∧ s'.forest ∈ minSpanningForests V v k ∧
      IsDescendant V s.forest s'.forest := by
  have hfull := buslovPostCle_spec hs
  obtain ⟨-, -, -, hups_mem, hdel_mem, hcached⟩ := buslovPostCle_spec hs
  obtain ⟨hF_min, _, hmu, -⟩ := BuslovState.valid_iff.mp hs
  have hF_in := (mem_spanningForests_iff.mp (mem_minSpanningForests_iff.mp hF_min).1).2.1
  rw [buslovRecurrentStep_def] at hsome; dsimp only at hsome
  cases hδ : (buslovPostCle V v s).2.1 with
  | nil => rw [hδ] at hsome; exact (Option.some_ne_none s' hsome.symm).elim
  | cons head tail =>
    rcases head with ⟨y, incY⟩; rw [hδ] at hsome; dsimp only at hsome
    obtain ⟨hy_in, hincY_eq⟩ := (hdel_mem (y, incY)).mp (hδ ▸ List.mem_cons_self)
    have houtY_lt : outForestMin V v (treeVerts s.forest y) < ⊤ := by
      have hlt : rootIncrement V s.forest v y < ⊤ := hincY_eq ▸ WithTop.coe_lt_top incY
      rwa [rootIncrement_def, subReal_lt_top_iff] at hlt
    obtain ⟨muY, hmuY_eq⟩ := WithTop.ne_top_iff_exists.mp houtY_lt.ne
    obtain ⟨hH_noRoot, hH_supp, _, _⟩ := hcached (y, muY) ((hups_mem _).mpr ⟨hy_in, hmuY_eq⟩)
    let H := (buslovPostCle V v s).2.2 y; let Y := treeVerts s.forest y
    let D := inducedComponentOf H Y y
    obtain ⟨⟨e₀, he₀, _⟩, -⟩ := existsUnique_exitArc_and_deleteEdge_component hH_noRoot
      (self_mem_treeVerts s.forest y) hH_supp
    have hex_arc : ∃ e : α × α, H.Adj e.1 e.2 ∧ e.1 ∈ D ∧ e.2 ∉ Y := ⟨e₀, he₀⟩
    let u := (Classical.choose hex_arc).2
    obtain ⟨hwu, hwD, hu_notY⟩ := Classical.choose_spec hex_arc
    have hex_root : ∃ r : α, r ∈ inRoots s.forest ∧ u ∈ treeVerts s.forest r := by
      obtain ⟨r, ⟨hr_set, hur⟩, -⟩ := hF_in.existsUnique_root_reflTransGen u
      exact ⟨r, mem_inRoots_iff.mpr (mem_inRootSet_iff.mp hr_set),
        (hF_in.mem_treeVerts_iff_reflTransGen hr_set).mpr hur⟩
    let xNew := Classical.choose hex_root; obtain ⟨hxNew_in, huX⟩ := Classical.choose_spec hex_root
    have hxNew_eq : buslovAbsorbingRoot s.forest H y s.focusRoot = xNew := by
      dsimp only [buslovAbsorbingRoot]; rw [classDite_pos hex_arc, classDite_pos hex_root]
    have hk_pos : 1 ≤ k := by
      by_contra hk0; have hk_eq : k = 0 := by omega
      subst hk_eq
      obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp
        (mem_spanningForests_iff.mp (mem_minSpanningForests_iff.mp hF_min).1).2.2
      have hyx_eq : y = xNew := (Finset.mem_singleton.mp (hq₀_eq ▸ hy_in)).trans
        (Finset.mem_singleton.mp (hq₀_eq ▸ hxNew_in)).symm
      have hu_notY' : u ∉ treeVerts s.forest y := hu_notY
      rw [hyx_eq] at hu_notY'; exact hu_notY' huX
    have hF_min' : s.forest ∈ minSpanningForests V v (((k - 1) + 1) + 1) := by
      have hk_eq : (k - 1) + 1 = k := by omega
      rwa [hk_eq]
    obtain ⟨hvalid', hdesc⟩ := valid_of_fullLists hF_min' hmu hfull hδ hxNew_in hwu hwD hu_notY huX
    injection hsome with hs'_eq; rw [← hδ, hxNew_eq] at hs'_eq; rw [← hs'_eq]
    have hk_eq : (k - 1) + 1 = k := by omega
    exact ⟨hk_pos, hvalid', hk_eq ▸ (BuslovState.valid_iff.mp hvalid').1, hdesc.isDescendant⟩

private lemma buslovRecurrentLoop_spec [Fintype α] {V : Digraph α} {v : α → α → ℝ} :
    ∀ (m k : ℕ) {s : BuslovState α}, BuslovState.Valid V v k s → m ≤ k →
      ∀ (L : List (Digraph α)), L = s.forest :: buslovRecurrentLoop V v m s →
      L.length ≤ m + 1 ∧
        (∀ (j : ℕ) (hj : j < L.length), L[j] ∈ minSpanningForests V v (k + 1 - j)) ∧
        (∀ (j : ℕ) (hj : j + 1 < L.length), IsDescendant V L[j] L[j + 1]) ∧
        ((buslovRecurrentLoop V v m s).length = m ∨
          ∀ q ≤ k + 1 - L.length, spanningForests V q = ∅) := by
  intro m; induction m with
  | zero =>
    intro k s hs _ L hL; subst hL
    simp only [buslovRecurrentLoop_zero, List.length_singleton, le_refl, true_and]
    refine ⟨fun j hj ↦ ?_, fun _ hj ↦ by omega, .inl rfl⟩
    have hj0 : j = 0 := by omega
    subst hj0; exact (BuslovState.valid_iff.mp hs).1
  | succ m ih =>
    intro k s hs hmk L hL
    cases hstep : buslovRecurrentStep V v s with
    | none =>
      rw [buslovRecurrentLoop_succ, hstep] at hL; subst hL
      simp only [buslovRecurrentLoop_succ, hstep, List.length_singleton]
      refine ⟨by omega, fun j hj ↦ ?_, fun _ hj ↦ by omega, .inr ?_⟩
      · have hj0 : j = 0 := by omega
        subst hj0; exact (BuslovState.valid_iff.mp hs).1
      · simpa using buslovRecurrentStep_none_spec hs hstep
    | some s' =>
      obtain ⟨hk_pos, hs', _, hdesc⟩ := buslovRecurrentStep_some_valid hs hstep
      let L' := s'.forest :: buslovRecurrentLoop V v m s'
      obtain ⟨hlen, hmin, hrel, hterm⟩ := ih (k - 1) hs' (by omega) L' rfl
      rw [buslovRecurrentLoop_succ, hstep] at hL; change L = s.forest :: L' at hL; subst hL
      refine ⟨by simp only [List.length_cons]; omega, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
      · cases j with
        | zero => exact (BuslovState.valid_iff.mp hs).1
        | succ j' =>
          have hmem := hmin j' (by simp only [List.length_cons] at hj; omega)
          have hidx : (k - 1) + 1 - j' = k + 1 - (j' + 1) := by omega
          simpa [hidx] using hmem
      · cases j with
        | zero => exact hdesc
        | succ j' => exact hrel j' (by simp only [List.length_cons] at hj; omega)
      · simp only [buslovRecurrentLoop_succ, hstep, List.length_cons]
        rcases hterm with hfull | hemp
        · exact .inl (by omega)
        · exact .inr fun q hq ↦ hemp q (by omega)

/-- Main correctness theorem for `runBuslovAlgorithm`: starting from `⊥`, the algorithm outputs a
nonempty sequence `fs` of minimal spanning entering forests of `V` in descending root counts
`N - i`, consecutive forests satisfy `IsDescendant`, no spanning forest exists with fewer trees
than `N + 1 - fs.length`, and for nonempty `α` and `1 ≤ k ≤ N`, `k`-tree spanning forests exist if
and only if `N + 1 - fs.length ≤ k`. -/
theorem runBuslovAlgorithm_correct [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    let fs := runBuslovAlgorithm V v; let N := Fintype.card α
    fs ≠ [] ∧ fs.head? = some ⊥ ∧ fs.length ≤ max 1 N ∧
      (∀ (i : ℕ) (hi : i < fs.length), fs[i] ∈ minSpanningForests V v (N - i)) ∧
      (∀ (i : ℕ) (hi : i + 1 < fs.length), IsDescendant V fs[i] fs[i + 1]) ∧
      (∀ m < N + 1 - fs.length, spanningForests V m = ∅) ∧
      (∀ [Nonempty α] {k : ℕ}, 1 ≤ k → k ≤ N →
        ((spanningForests V k).Nonempty ↔ N + 1 - fs.length ≤ k)) := by
  intro fs N
  have hmain : ∀ (xs : List (Digraph α)), xs = runBuslovAlgorithm V v →
      xs ≠ [] ∧ xs.head? = some ⊥ ∧ xs.length ≤ max 1 N ∧
      (∀ (i : ℕ) (hi : i < xs.length), xs[i] ∈ minSpanningForests V v (N - i)) ∧
      (∀ (i : ℕ) (hi : i + 1 < xs.length), IsDescendant V xs[i] xs[i + 1]) ∧
      (∀ m < N + 1 - xs.length, spanningForests V m = ∅) := by
    intro xs hxs; rw [runBuslovAlgorithm_def] at hxs
    cases hstep1 : buslovStep1 V v with
    | none =>
      rw [hstep1] at hxs; subst hxs; have hemp := buslovStep1_none_iff.mp hstep1
      refine ⟨by simp, rfl, by simp, fun i hi ↦ ?_, fun _ hi ↦ by simp at hi, fun m hm ↦ ?_⟩
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp [N, minSpanningForests_card_univ]
      · simp only [List.length_singleton] at hm; exact hemp m (by omega)
    | some s₁ =>
      obtain ⟨hN_ge_two, hs₁, hdesc₀⟩ := buslovStep1_some_valid hstep1
      let L := s₁.forest :: buslovRecurrentLoop V v (N - 2) s₁
      obtain ⟨hlen, hmin, hrel, hterm⟩ :=
        buslovRecurrentLoop_spec (N - 2) (N - 2) hs₁ le_rfl L rfl
      rw [hstep1] at hxs; change xs = ⊥ :: L at hxs; subst hxs
      have hlen_le_N : (⊥ :: L).length ≤ N := by simp only [List.length_cons]; omega
      refine ⟨by simp, rfl, hlen_le_N.trans (le_max_right 1 N), fun i hi ↦ ?_, fun i hi ↦ ?_,
        fun m hm ↦ ?_⟩
      · cases i with
        | zero => simp [N, minSpanningForests_card_univ]
        | succ j =>
          have hmem := hmin j (by simp only [List.length_cons] at hi; omega)
          have hidx : (N - 2) + 1 - j = N - (j + 1) := by omega
          simpa [hidx] using hmem
      · cases i with
        | zero => exact hdesc₀
        | succ j => exact hrel j (by simp only [List.length_cons] at hi; omega)
      · rcases hterm with hfull | hemp
        · have hL_len : (⊥ :: L).length = N := by simp only [L, List.length_cons, hfull]; omega
          rw [hL_len] at hm; have hm0 : m = 0 := by omega
          subst hm0; have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
          exact spanningForests_zero_eq_empty V
        · exact hemp m (by simp only [List.length_cons] at hm; omega)
  obtain ⟨hne, hhead, hlen, hmin, hrel, hemp⟩ := hmain fs rfl
  refine ⟨hne, hhead, hlen, hmin, hrel, hemp,
    fun _ {k} hk₁ hk₂ ↦ ⟨fun hk_ne ↦ ?_, fun hle ↦ ?_⟩⟩
  · by_contra hlt; exact hk_ne.ne_empty (hemp k (by omega))
  · have hmem := hmin (N - k) (by omega)
    have hidx : N - (N - k) = k := by omega
    rw [hidx] at hmem; exact ⟨fs[N - k]'(by omega), (mem_minSpanningForests_iff.mp hmem).1⟩

/-- Whenever `V` has at least one spanning entering tree, `runBuslovAlgorithm V v` has exact length
`Fintype.card α`. -/
theorem length_runBuslovAlgorithm_of_spanningTree [Fintype α] [Nonempty α] {V : Digraph α}
    (v : α → α → ℝ) (htree : (spanningForests V 1).Nonempty) :
    (runBuslovAlgorithm V v).length = Fintype.card α := by
  have hN_pos : 1 ≤ Fintype.card α := Fintype.card_pos
  obtain ⟨_, _, hlen_max, _, _, _, hadm⟩ := runBuslovAlgorithm_correct V v
  have _ := (hadm (le_refl 1) hN_pos).mp htree
  rw [max_eq_right hN_pos] at hlen_max; omega

/-- Spanning-tree corollary: when `V` has at least one spanning entering tree,
`runBuslovAlgorithm V v` produces `Fintype.card α` related minimal spanning forests across all
`k ∈ {1, …, Fintype.card α}`, ending in `minSpanningForests V v 1`. -/
theorem runBuslovAlgorithm_of_spanningTree [Fintype α] [Nonempty α] {V : Digraph α}
    (v : α → α → ℝ) (htree : (spanningForests V 1).Nonempty) :
    let fs := runBuslovAlgorithm V v; let N := Fintype.card α
    fs.length = N ∧
      (∀ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ N),
        fs[N - k]'(by rw [length_runBuslovAlgorithm_of_spanningTree v htree]; omega) ∈
          minSpanningForests V v k) ∧
      (∀ (i : ℕ) (hi : i + 1 < fs.length), IsDescendant V fs[i] fs[i + 1]) ∧
      fs.getLast (runBuslovAlgorithm_ne_nil V v) ∈ minSpanningForests V v 1 := by
  intro fs N
  have hlen : fs.length = N := length_runBuslovAlgorithm_of_spanningTree v htree
  obtain ⟨_, _, _, hmin, hrel, _, _⟩ := runBuslovAlgorithm_correct V v
  refine ⟨hlen, fun k hk₁ hk₂ ↦ ?_, hrel, ?_⟩
  · have hmem := hmin (N - k) (by rw [hlen]; omega)
    have hidx : N - (N - k) = k := by omega
    rwa [hidx] at hmem
  · have hN_pos : 1 ≤ N := Fintype.card_pos
    rw [List.getLast_eq_getElem]
    have hmem := hmin (fs.length - 1) (by rw [hlen]; omega)
    have hidx : N - (fs.length - 1) = 1 := by rw [hlen]; omega
    rwa [hidx] at hmem

/-- Number of `computeOutForestMin` calls executed during `buslovRecurrentLoop V v m s`. -/
noncomputable def recurrentCleCalls [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    ℕ → BuslovState α → ℕ
  | 0, _ => 0
  | m + 1, s =>
    1 + match buslovRecurrentStep V v s with | none => 0 | some s' => recurrentCleCalls V v m s'
@[simp] theorem recurrentCleCalls_zero [Fintype α] (V : Digraph α) (v : α → α → ℝ)
    (s : BuslovState α) : recurrentCleCalls V v 0 s = 0 := rfl
@[simp] theorem recurrentCleCalls_succ [Fintype α] (V : Digraph α) (v : α → α → ℝ) (m : ℕ)
    (s : BuslovState α) :
    recurrentCleCalls V v (m + 1) s =
      1 + match buslovRecurrentStep V v s with
        | none => 0 | some s' => recurrentCleCalls V v m s' := rfl

/-- Total number of `computeOutForestMin` (Chu–Liu–Edmonds) invocations in `runBuslovAlgorithm`. -/
noncomputable def cleCallCount [Fintype α] (V : Digraph α) (v : α → α → ℝ) : ℕ :=
  match buslovStep1 V v with
  | none => 0 | some s₁ => recurrentCleCalls V v (Fintype.card α - 2) s₁
lemma cleCallCount_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    cleCallCount V v = match buslovStep1 V v with
      | none => 0 | some s₁ => recurrentCleCalls V v (Fintype.card α - 2) s₁ := rfl

/-- `runBuslovAlgorithm V v` invokes `computeOutForestMin` at most `Fintype.card α - 2` times. -/
theorem cleCallCount_le [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    cleCallCount V v ≤ Fintype.card α - 2 := by
  have hloop : ∀ (m : ℕ) (s : BuslovState α), recurrentCleCalls V v m s ≤ m := by
    intro m; induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro s; simp only [recurrentCleCalls_succ]
      cases hrec : buslovRecurrentStep V v s with
      | none => simp
      | some s' => have := ih s'; simp; omega
  rw [cleCallCount_def]
  cases buslovStep1 V v with | none => exact Nat.zero_le _ | some s₁ => exact hloop _ s₁

/-- Whenever `2 ≤ Fintype.card α` and `V` admits a spanning entering tree, `cleCallCount V v`
attains `Fintype.card α - 2`. -/
theorem cleCallCount_eq_of_spanningTree [Fintype α] [Nonempty α] {V : Digraph α}
    (v : α → α → ℝ) (hcard : 2 ≤ Fintype.card α) (htree : (spanningForests V 1).Nonempty) :
    cleCallCount V v = Fintype.card α - 2 := by
  have hlen := length_runBuslovAlgorithm_of_spanningTree v htree
  rw [runBuslovAlgorithm_def] at hlen; rw [cleCallCount_def]
  cases hstep1 : buslovStep1 V v with
  | none => rw [hstep1, List.length_singleton] at hlen; omega
  | some s₁ =>
    rw [hstep1, List.length_cons, List.length_cons] at hlen
    have heq : ∀ (m : ℕ) (s : BuslovState α),
        (buslovRecurrentLoop V v m s).length = m → recurrentCleCalls V v m s = m := by
      intro m; induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro s hl; simp only [buslovRecurrentLoop_succ] at hl
        cases hrec : buslovRecurrentStep V v s with
        | none => rw [hrec, List.length_nil] at hl; omega
        | some s' =>
          rw [hrec, List.length_cons] at hl
          simp only [recurrentCleCalls_succ, hrec, ih s' (by omega)]; omega
    exact heq (Fintype.card α - 2) s₁ (by omega)

end BuslovAlgorithm

section ComplexityBounds
variable {α : Type*}

/-- Under `BuslovState.Valid V v k s`, every tree of `s.forest` has at most `Fintype.card α - k`
vertices. -/
theorem card_treeFinset_le_step [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {s : BuslovState α} (hs : BuslovState.Valid V v k s) :
    ∀ q ∈ inRoots s.forest, (treeFinset s.forest q).card ≤ Fintype.card α - k := by
  obtain ⟨_, hF_in, hroots_card⟩ :=
    mem_spanningForests_iff.mp (mem_minSpanningForests_iff.mp (BuslovState.valid_iff.mp hs).1).1
  intro q hq; have hle := hF_in.card_treeFinset_le hq; rw [hroots_card] at hle; simpa using hle

/-- Under `BuslovState.Valid V v k s`, `Option (treeVerts s.forest s.focusRoot)` has at most
`Fintype.card α - k + 1` vertices. -/
theorem card_contracted_le_step_succ [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {s : BuslovState α} [Fintype (treeVerts s.forest s.focusRoot)]
    (hs : BuslovState.Valid V v k s) :
    Fintype.card (Option (treeVerts s.forest s.focusRoot)) ≤ Fintype.card α - k + 1 := by
  have hfocus : s.focusRoot ∈ inRoots s.forest := (BuslovState.valid_iff.mp hs).2.1
  have hmap : (Finset.univ : Finset (treeVerts s.forest s.focusRoot)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = treeFinset s.forest s.focusRoot := by
    ext x; simp [mem_treeFinset_iff]
  have hcard_eq : Fintype.card (treeVerts s.forest s.focusRoot) =
      (treeFinset s.forest s.focusRoot).card := by rw [← hmap, Finset.card_map, Finset.card_univ]
  rw [Fintype.card_option, hcard_eq]
  exact Nat.add_le_add_right (card_treeFinset_le_step hs s.focusRoot hfocus) 1

/-- Under `BuslovState.Valid V v k s`, `s.deltaList` has length at most `k`. -/
theorem length_deltaList_le_k [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {s : BuslovState α} (hs : BuslovState.Valid V v k s) : s.deltaList.length ≤ k := by
  classical
  obtain ⟨hF_min, hfocus, _, _, _, hdel_nodup, _, hdel_mem, _⟩ := BuslovState.valid_iff.mp hs
  have hroots_card := (mem_spanningForests_iff.mp (mem_minSpanningForests_iff.mp hF_min).1).2.2
  have hsub : (s.deltaList.map Prod.fst).toFinset ⊆ (inRoots s.forest).erase s.focusRoot := by
    intro q hq; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact Finset.mem_erase.mpr ⟨((hdel_mem d).mp hd).2.1, ((hdel_mem d).mp hd).1⟩
  have hlen : s.deltaList.length = (s.deltaList.map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hdel_nodup, List.length_map]
  have herase_card : ((inRoots s.forest).erase s.focusRoot).card = k := by
    rw [Finset.card_erase_of_mem hfocus, hroots_card]; rfl
  exact hlen ▸ herase_card ▸ Finset.card_le_card hsub

/-- Under `BuslovState.Valid V v k s`, every `inducedComponentOf H (treeVerts s.forest q) q`
(`q ∈ inRoots s.forest`) has cardinality at most `Fintype.card α - k`. -/
theorem ncard_inducedComponent_le_step [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {s : BuslovState α} (hs : BuslovState.Valid V v k s) :
    ∀ q ∈ inRoots s.forest, ∀ H : Digraph α,
      (inducedComponentOf H (treeVerts s.forest q) q).ncard ≤ Fintype.card α - k := by
  intro q hq H
  calc
    (inducedComponentOf H (treeVerts s.forest q) q).ncard
      ≤ (treeVerts s.forest q).ncard :=
        Set.ncard_le_ncard (inducedComponentOf_subset H _ q) (Set.toFinite _)
    _ = (treeFinset s.forest q).card := (card_treeFinset_eq_ncard_treeVerts s.forest q).symm
    _ ≤ Fintype.card α - k := card_treeFinset_le_step hs q hq

/-- Operation-count upper bound for `buslovStep1` on an `N`-vertex digraph. -/
def step1WorkBound (N : ℕ) : ℕ := N ^ 2 + N * Nat.clog 2 N
lemma step1WorkBound_def (N : ℕ) : step1WorkBound N = N ^ 2 + N * Nat.clog 2 N := rfl

/-- Operation-count upper bound for recurrent step `n` on an `N`-vertex digraph. -/
def recurrentStepWorkBound (N n : ℕ) : ℕ := (n + 1) ^ 2 + Nat.clog 2 (N - n) + n
lemma recurrentStepWorkBound_def (N n : ℕ) :
    recurrentStepWorkBound N n = (n + 1) ^ 2 + Nat.clog 2 (N - n) + n := rfl

/-- Total worst-case operation-count upper bound across `buslovStep1` and `n ∈ {2, …, N - 1}`. -/
def totalWorkBound (N : ℕ) : ℕ :=
  step1WorkBound N + ∑ n ∈ Finset.Icc 2 (N - 1), recurrentStepWorkBound N n
lemma totalWorkBound_def (N : ℕ) :
    totalWorkBound N =
      step1WorkBound N + ∑ n ∈ Finset.Icc 2 (N - 1), recurrentStepWorkBound N n := rfl

/-- Actual operation count of `buslovStep1` on `(V, v)`. -/
noncomputable def step1TraceWork [Fintype α] (V : Digraph α) (v : α → α → ℝ) : ℕ :=
  (Fintype.card α) ^ 2 + (step1Upsilon V v).length * Nat.clog 2 (step1Upsilon V v).length

/-- Actual operation count of a single recurrent step from state `s`. -/
noncomputable def recurrentStepTraceWork [Fintype α] (V : Digraph α) (v : α → α → ℝ)
    (s : BuslovState α) : ℕ :=
  let _ : Fintype (treeVerts s.forest s.focusRoot) := Fintype.ofFinite _
  let dfsWork := match (buslovPostCle V v s).2.1 with
    | [] => 0 | (y, _) :: _ => (treeFinset s.forest y).card
  Fintype.card (Option (treeVerts s.forest s.focusRoot)) ^ 2 +
    Nat.clog 2 s.deltaList.length + dfsWork

/-- Cumulative operation count over the executed recurrent steps in `buslovRecurrentLoop`. -/
noncomputable def recurrentLoopTraceWork [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    ℕ → BuslovState α → ℕ
  | 0, _ => 0
  | m + 1, s => recurrentStepTraceWork V v s +
      match buslovRecurrentStep V v s with | none => 0 | some s' => recurrentLoopTraceWork V v m s'
@[simp] theorem recurrentLoopTraceWork_zero [Fintype α] (V : Digraph α) (v : α → α → ℝ)
    (s : BuslovState α) : recurrentLoopTraceWork V v 0 s = 0 := rfl
@[simp] theorem recurrentLoopTraceWork_succ [Fintype α] (V : Digraph α) (v : α → α → ℝ)
    (m : ℕ) (s : BuslovState α) :
    recurrentLoopTraceWork V v (m + 1) s = recurrentStepTraceWork V v s +
      match buslovRecurrentStep V v s with
      | none => 0 | some s' => recurrentLoopTraceWork V v m s' := rfl

/-- Total actual state-trace operation count of `runBuslovAlgorithm V v`. -/
noncomputable def traceWork [Fintype α] (V : Digraph α) (v : α → α → ℝ) : ℕ :=
  step1TraceWork V v +
    match buslovStep1 V v with
    | none => 0 | some s₁ => recurrentLoopTraceWork V v (Fintype.card α - 2) s₁
lemma traceWork_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    traceWork V v = step1TraceWork V v +
      match buslovStep1 V v with
      | none => 0 | some s₁ => recurrentLoopTraceWork V v (Fintype.card α - 2) s₁ := rfl

private lemma step1TraceWork_le [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    step1TraceWork V v ≤ step1WorkBound (Fintype.card α) := by
  dsimp only [step1TraceWork, step1WorkBound]
  have hlen : (step1Upsilon V v).length ≤ Fintype.card α :=
    (List.length_filterMap_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ])
  exact Nat.add_le_add_left (Nat.mul_le_mul hlen (Nat.clog_mono_right 2 hlen)) _

private lemma recurrentStepTraceWork_le [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {s : BuslovState α} (hs : BuslovState.Valid V v k s) :
    recurrentStepTraceWork V v s ≤
      recurrentStepWorkBound (Fintype.card α) (Fintype.card α - k) := by
  let N := Fintype.card α
  let _ : Fintype (treeVerts s.forest s.focusRoot) := Fintype.ofFinite _
  have hcle_bound : Fintype.card (Option (treeVerts s.forest s.focusRoot)) ^ 2 ≤ (N - k + 1) ^ 2 :=
    Nat.pow_le_pow_left (card_contracted_le_step_succ hs) 2
  have hdel_le : s.deltaList.length ≤ N - (N - k) := by
    have hcard :=
      (mem_spanningForests_iff.mp
        (mem_minSpanningForests_iff.mp (BuslovState.valid_iff.mp hs).1).1).2.2
    have := card_inRoots_le_card s.forest; have := length_deltaList_le_k hs; omega
  obtain ⟨_, _, _, _, hdel_mem, _⟩ := buslovPostCle_spec hs
  have hdfs_bound :
      (match (buslovPostCle V v s).2.1 with
        | [] => 0 | (y, _) :: _ => (treeFinset s.forest y).card) ≤ N - k := by
    cases hδ : (buslovPostCle V v s).2.1 with
    | nil => exact Nat.zero_le _
    | cons head _ =>
      rcases head with ⟨y, incY⟩
      exact card_treeFinset_le_step hs y ((hdel_mem (y, incY)).mp (hδ ▸ List.mem_cons_self)).1
  dsimp only [recurrentStepTraceWork]; rw [recurrentStepWorkBound_def]
  exact Nat.add_le_add (Nat.add_le_add hcle_bound (Nat.clog_mono_right 2 hdel_le)) hdfs_bound

private lemma recurrentLoopTraceWork_le_sum_Ico [Fintype α] {V : Digraph α} {v : α → α → ℝ} :
    ∀ (m k : ℕ) {s : BuslovState α}, BuslovState.Valid V v k s → m ≤ k →
      k + 1 ≤ Fintype.card α → recurrentLoopTraceWork V v m s ≤
        ∑ n ∈ Finset.Ico (Fintype.card α - k) (Fintype.card α - k + m),
          recurrentStepWorkBound (Fintype.card α) n := by
  intro m; induction m with
  | zero => intro _ _ _ _ _; simp
  | succ m ih =>
    intro k s hs hmk hkN; let N := Fintype.card α
    have hsplit : Finset.Ico (N - k) (N - k + (m + 1)) =
        insert (N - k) (Finset.Ico (N - k + 1) (N - k + 1 + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot_mem : N - k ∉ Finset.Ico (N - k + 1) (N - k + 1 + m) := by
      simp only [Finset.mem_Ico]; omega
    rw [recurrentLoopTraceWork_succ, hsplit, Finset.sum_insert hnot_mem]
    have hfirst := recurrentStepTraceWork_le hs
    cases hrec : buslovRecurrentStep V v s with
    | none => simpa using le_trans hfirst (Nat.le_add_right _ _)
    | some s' =>
      obtain ⟨hk_pos, hs', _, _⟩ := buslovRecurrentStep_some_valid hs hrec
      have hrest := ih (k - 1) hs' (by omega) (by omega)
      have hidx₁ : Fintype.card α - (k - 1) = N - k + 1 := by omega
      rw [hidx₁] at hrest; exact Nat.add_le_add hfirst hrest

/-- The actual state-trace operation count `traceWork V v` never exceeds
`totalWorkBound (Fintype.card α)`. -/
theorem traceWork_le_totalWorkBound [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    traceWork V v ≤ totalWorkBound (Fintype.card α) := by
  rw [traceWork_def, totalWorkBound_def]; have h1 := step1TraceWork_le V v
  cases hstep1 : buslovStep1 V v with
  | none => simpa using le_trans h1 (Nat.le_add_right _ _)
  | some s₁ =>
    obtain ⟨hN_ge_two, hs₁, _⟩ := buslovStep1_some_valid hstep1; let N := Fintype.card α
    have hloop := recurrentLoopTraceWork_le_sum_Ico (N - 2) (N - 2) hs₁ le_rfl (by omega)
    have hIco_eq : Finset.Ico (N - (N - 2)) (N - (N - 2) + (N - 2)) = Finset.Icc 2 (N - 1) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco_eq] at hloop; exact Nat.add_le_add h1 hloop

private lemma clog_two_le_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  rcases le_or_gt m 1 with hm | hm
  · rw [Nat.clog_of_right_le_one hm]; exact Nat.zero_le m
  · exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_pow_self Nat.one_lt_two).le

/-- Explicit universal cubic bound: for every `N : ℕ`, `totalWorkBound N ≤ 4 * N ^ 3`. -/
theorem totalWorkBound_le_four_mul_cube (N : ℕ) : totalWorkBound N ≤ 4 * N ^ 3 := by
  rcases le_or_gt N 1 with hN1 | hN2
  · interval_cases N <;> simp [totalWorkBound_def, step1WorkBound_def]
  · have hstep1 : step1WorkBound N ≤ 2 * N ^ 2 := calc
      step1WorkBound N = N ^ 2 + N * Nat.clog 2 N := rfl
      _ ≤ N ^ 2 + N * N := Nat.add_le_add_left (Nat.mul_le_mul_left N (clog_two_le_self N)) _
      _ = 2 * N ^ 2 := by ring
    have hrec_le : ∀ n ∈ Finset.Icc 2 (N - 1), recurrentStepWorkBound N n ≤ 2 * N ^ 2 := by
      intro n hn; obtain ⟨_, hn_hi⟩ := Finset.mem_Icc.mp hn
      have hsq : (n + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hclog : Nat.clog 2 (N - n) + n ≤ N := by have := clog_two_le_self (N - n); omega
      calc
        recurrentStepWorkBound N n = (n + 1) ^ 2 + (Nat.clog 2 (N - n) + n) := by
          rw [recurrentStepWorkBound_def]; ring
        _ ≤ N ^ 2 + N := Nat.add_le_add hsq hclog
        _ ≤ N ^ 2 + N ^ 2 := Nat.add_le_add_left (by nlinarith) _
        _ = 2 * N ^ 2 := by ring
    have hcard_Icc : (Finset.Icc 2 (N - 1)).card = N - 2 := by rw [Nat.card_Icc]; omega
    have hsum_le : ∑ n ∈ Finset.Icc 2 (N - 1), recurrentStepWorkBound N n ≤
        (N - 2) * (2 * N ^ 2) := (Finset.sum_le_sum hrec_le).trans (by simp [hcard_Icc])
    rw [totalWorkBound_def]; have h1 : 1 + (N - 2) = N - 1 := by omega
    calc
      step1WorkBound N + ∑ n ∈ Finset.Icc 2 (N - 1), recurrentStepWorkBound N n
        ≤ 2 * N ^ 2 + (N - 2) * (2 * N ^ 2) := Nat.add_le_add hstep1 hsum_le
      _ = (1 + (N - 2)) * (2 * N ^ 2) := by ring
      _ = (N - 1) * (2 * N ^ 2) := by rw [h1]
      _ ≤ N * (2 * N ^ 2) := Nat.mul_le_mul_right _ (Nat.sub_le N 1)
      _ ≤ 4 * N ^ 3 := by nlinarith

/-- Dense-graph cubic operation-count bound for `runBuslovAlgorithm`. -/
theorem traceWork_le_cubic [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    traceWork V v ≤ 4 * (Fintype.card α) ^ 3 :=
  (traceWork_le_totalWorkBound V v).trans (totalWorkBound_le_four_mul_cube (Fintype.card α))

end ComplexityBounds

section BenchmarkFin4

/-- Explicit 4-vertex benchmark digraph with arcs `(1, 0)`, `(1, 3)`, `(0, 2)`, and `(2, 3)`. -/
def benchDigraph : Digraph (Fin 4) where
  Adj a b := (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3)
lemma benchDigraph_def : benchDigraph =
    ⟨fun a b ↦ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3)⟩ := rfl

/-- Explicit arc weights on `Fin 4`: `0` on `(1, 0)` and `(1, 3)`, `1` on `(0, 2)`, `5` on
`(2, 3)`. -/
def benchWeight : Fin 4 → Fin 4 → ℝ | 0, 2 => 1 | 2, 3 => 5 | _, _ => 0

/-- Minimal 3-tree spanning entering forest on `benchDigraph` with sole arc `(1, 0)`. -/
def benchForestF : Digraph (Fin 4) where Adj a b := a = 1 ∧ b = 0

/-- Minimal 2-tree spanning entering forest on `benchDigraph` with arcs `(1, 3)` and `(0, 2)`. -/
def benchForestG : Digraph (Fin 4) where Adj a b := (a = 1 ∧ b = 3) ∨ (a = 0 ∧ b = 2)

private def benchRank : Fin 4 → ℕ | 1 => 0 | 0 => 1 | 2 => 2 | 3 => 3

private lemma benchDigraph_isAcyclic : benchDigraph.IsAcyclic := by
  have hlt : ∀ {a b : Fin 4}, benchDigraph.Adj a b → benchRank a < benchRank b := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have htr : ∀ {a b : Fin 4}, TransGen benchDigraph.Adj a b → benchRank a < benchRank b := by
    intro a b h; induction h with
    | single hab => exact hlt hab | tail _ hbc ih => exact ih.trans (hlt hbc)
  exact fun x hxx ↦ (htr hxx).ne rfl

private lemma benchWeight_nonneg {a b : Fin 4} : 0 ≤ benchWeight a b := by
  fin_cases a <;> fin_cases b <;> norm_num [benchWeight]

private lemma benchForestF_isInForest : IsInForest benchForestF :=
  isInForest_iff.mpr ⟨benchDigraph_isAcyclic.anti (fun _ _ h ↦ Or.inl h),
    fun _ _ _ h₁ h₂ ↦ h₁.2.trans h₂.2.symm⟩

private lemma benchForestF_inRootSet : inRootSet benchForestF = ({0, 2, 3} : Set (Fin 4)) := by
  ext q; rw [mem_inRootSet_iff, Digraph.isSink_iff]; fin_cases q <;> simp [benchForestF]

private lemma benchForestF_treeVerts_zero : treeVerts benchForestF 0 = ({0, 1} : Set (Fin 4)) := by
  ext z; rw [mem_treeVerts_iff, Digraph.toWCC_eq_iff_reachable]; refine ⟨fun ⟨p⟩ ↦ ?_, ?_⟩
  · have hclosed : ∀ {a b : Fin 4}, benchForestF.toSimpleGraphInclusive.Walk a b →
        b ∈ ({0, 1} : Set (Fin 4)) → a ∈ ({0, 1} : Set (Fin 4)) := by
      intro a b wp; induction wp with
      | nil => exact id
      | cons hadj _ ih =>
        intro hb; have _ := ih hb; rcases hadj.2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    exact hclosed p (by simp)
  · rintro (rfl | rfl); exacts [.rfl, SimpleGraph.Adj.reachable ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩]

private lemma benchForestF_treeVerts_singleton {q : Fin 4} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    treeVerts benchForestF q = {q} := by
  ext z; rw [mem_treeVerts_iff, Digraph.toWCC_eq_iff_reachable, Set.mem_singleton_iff]
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ .rfl⟩
  have hiso : ∀ {a b : Fin 4}, benchForestF.toSimpleGraphInclusive.Walk a b → b = q → a = q := by
    intro a b wp; induction wp with
    | nil => exact id
    | cons hadj _ ih =>
      intro hb; have hc := ih hb; subst hc
      rcases hadj.2 with (⟨_, h⟩ | ⟨h, _⟩); exacts [(hq0 h).elim, (hq1 h).elim]
  exact hiso p rfl

/-- `benchForestF` belongs to `minSpanningForests benchDigraph benchWeight 3`, has `0` as a root,
and has component vertex set `treeVerts benchForestF 0 = {0, 1}`. -/
theorem benchForestF_mem_minSpanningForests :
    benchForestF ∈ minSpanningForests benchDigraph benchWeight 3 ∧
      0 ∈ inRoots benchForestF ∧ treeVerts benchForestF 0 = {0, 1} := by
  have hroots : inRoots benchForestF = {0, 2, 3} := by
    ext q; rw [mem_inRoots_iff, ← mem_inRootSet_iff, benchForestF_inRootSet]; simp
  have hF_span : benchForestF ∈ spanningForests benchDigraph 3 :=
    mem_spanningForests_iff.mpr ⟨fun _ _ h ↦ Or.inl h, benchForestF_isInForest,
      by rw [hroots]; decide⟩
  have harc : arcFinset benchForestF = {(1, 0)} := by
    ext ⟨a, b⟩; rw [mem_arcFinset_iff]; fin_cases a <;> fin_cases b <;> simp [benchForestF]
  have hwF : digraphWeight benchWeight benchForestF = 0 := by
    rw [digraphWeight_eq_sum, harc, Finset.sum_singleton]; rfl
  have hF_min : benchForestF ∈ minSpanningForests benchDigraph benchWeight 3 :=
    mem_minSpanningForests_iff_forall_le.mpr ⟨hF_span, fun F' _ ↦ by
      rw [hwF, digraphWeight_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ benchWeight_nonneg⟩
  exact ⟨hF_min, by rw [hroots]; simp, benchForestF_treeVerts_zero⟩

/-- `benchForestG` is a minimal 2-tree pseudo-descendant of `benchForestF` via root `0`, yet is not
a descendant of `benchForestF`. -/
theorem benchForestG_pseudoDescendant_not_descendant :
    benchForestG ∈ minSpanningForests benchDigraph benchWeight 2 ∩
        pseudoDescendants benchDigraph benchForestF 0 ∧
      ¬ IsDescendant benchDigraph benchForestF benchForestG := by
  have hG_le : benchForestG ≤ benchDigraph := by
    rintro a b (h | h); exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  have hG_in : IsInForest benchForestG := by
    refine isInForest_iff.mpr ⟨benchDigraph_isAcyclic.anti hG_le, ?_⟩
    rintro u v₁ v₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h₁, rfl⟩ | ⟨h₁, rfl⟩) <;> first | rfl | cases h₁
  have hG_roots : inRootSet benchForestG = ({2, 3} : Set (Fin 4)) := by
    ext q; rw [mem_inRootSet_iff, Digraph.isSink_iff]; fin_cases q <;> simp [benchForestG]
  have hG_finroots : inRoots benchForestG = {2, 3} := by
    ext q; rw [mem_inRoots_iff, ← mem_inRootSet_iff, hG_roots]; simp
  have hG_span : benchForestG ∈ spanningForests benchDigraph 2 :=
    mem_spanningForests_iff.mpr ⟨hG_le, hG_in, by rw [hG_finroots]; decide⟩
  have harcG : arcFinset benchForestG = {(1, 3), (0, 2)} := by
    ext ⟨a, b⟩; rw [mem_arcFinset_iff]; fin_cases a <;> fin_cases b <;> simp [benchForestG]
  have hwG : digraphWeight benchWeight benchForestG = 1 := by
    rw [digraphWeight_eq_sum, harcG, Finset.sum_pair (by decide)]; norm_num [benchWeight]
  have hG_min : benchForestG ∈ minSpanningForests benchDigraph benchWeight 2 := by
    refine mem_minSpanningForests_iff_forall_le.mpr ⟨hG_span, fun F' hF' ↦ ?_⟩
    obtain ⟨hF'_le, hF'_in, hF'_card⟩ := mem_spanningForests_iff.mp hF'
    have harc_card : (arcFinset F').card = 2 := by
      have := hF'_in.arcCount_add_card_inRoots; rw [card_arcFinset, Fintype.card_fin] at *; omega
    have hnot_sub : ¬ arcFinset F' ⊆ ({(1, 0), (1, 3)} : Finset (Fin 4 × Fin 4)) := fun hsub ↦ by
      have hpair_card : ({(1, 0), (1, 3)} : Finset (Fin 4 × Fin 4)).card = 2 := by decide
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      have h10 := (mem_arcFinset_iff (G := F') (e := (1, 0))).mp (by rw [heq]; simp)
      have h13 := (mem_arcFinset_iff (G := F') (e := (1, 3))).mp (by rw [heq]; simp)
      exact absurd (hF'_in.eq_of_adj_left h10 h13) (by decide)
    obtain ⟨⟨a, b⟩, heF', he_not⟩ := Finset.not_subset.mp hnot_sub
    have he_wt : 1 ≤ benchWeight a b := by
      rcases hF'_le (mem_arcFinset_iff.mp heF') with
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp at he_not
      · simp at he_not
      · norm_num [benchWeight]
      · norm_num [benchWeight]
    rw [hwG, digraphWeight_eq_sum]
    exact he_wt.trans (Finset.single_le_sum (f := fun e : Fin 4 × Fin 4 ↦ benchWeight e.1 e.2)
      (fun _ _ ↦ benchWeight_nonneg) heF')
  obtain ⟨hF_min, h0_root, _⟩ := benchForestF_mem_minSpanningForests
  have hF_span := (mem_minSpanningForests_iff.mp hF_min).1
  have hG_pseudo : benchForestG ∈ pseudoDescendants benchDigraph benchForestF 0 := by
    refine mem_pseudoDescendants_iff.mpr ⟨2, hF_span, hG_span, h0_root,
      by rw [hG_roots, benchForestF_inRootSet]; ext q; fin_cases q <;> simp, fun q hq ↦ ?_⟩
    rw [hG_roots] at hq
    have hsing : treeVerts benchForestF q = {q} := by
      rcases hq with rfl | rfl <;> exact benchForestF_treeVerts_singleton (by decide) (by decide)
    ext ⟨a, ha⟩ ⟨b, hb⟩; rw [Digraph.induce_adj, treeAt_adj]
    rw [hsing, Set.mem_singleton_iff] at ha hb; subst ha hb
    rcases hq with rfl | rfl <;> simp [benchForestG, benchForestF]
  refine ⟨⟨hG_min, hG_pseudo⟩, fun hdesc ↦ ?_⟩
  obtain ⟨y, _, hdesc_y⟩ := isDescendant_iff.mp hdesc
  obtain ⟨hG_pseudo_y, htree_y⟩ := isDescendantVia_iff.mp hdesc_y
  have hroots_y := (mem_pseudoDescendants_iff.mp hG_pseudo_y).choose_spec.2.2.2.1
  have hy0 : y = 0 := by
    by_contra hy_ne
    have h0_inG : (0 : Fin 4) ∈ inRootSet benchForestG := by
      rw [hroots_y, benchForestF_inRootSet]; exact ⟨by simp, Ne.symm hy_ne⟩
    rw [hG_roots] at h0_inG; simp at h0_inG
  subst hy0
  have h0_mem : (0 : Fin 4) ∈ treeVerts benchForestF 0 := by rw [benchForestF_treeVerts_zero]; simp
  have h1_mem : (1 : Fin 4) ∈ treeVerts benchForestF 0 := by rw [benchForestF_treeVerts_zero]; simp
  obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp ((isInTree_iff.mp htree_y).2.2 ⟨0, h0_mem⟩
    ⟨1, h1_mem⟩)
  cases p with
  | @cons _ c _ hadj _ =>
    have hc_set := (Set.ext_iff.mp benchForestF_treeVerts_zero c.1).mp c.2
    rcases hadj.2 with h0c | hc0
    · rcases Digraph.induce_adj.mp h0c with ⟨h, _⟩ | ⟨_, h⟩
      · nomatch h
      · rw [h] at hc_set; simp at hc_set
    · rcases Digraph.induce_adj.mp hc0 with ⟨_, h⟩ | ⟨_, h⟩ <;> nomatch h

/-- Surgical transformation on `benchForestG`: `D = {0} ⊂ {0, 1}`, and replacing outgoing arcs on
`D` yields a minimal 2-tree descendant of `benchForestF` via `0`. -/
theorem benchForestG_surgical_descendant :
    let D := inducedComponentOf benchForestG (treeVerts benchForestF 0) 0
    D = {0} ∧ D ⊂ treeVerts benchForestF 0 ∧
      arcReplace benchForestF benchForestG D ∈ minSpanningForests benchDigraph benchWeight 2 ∧
      IsDescendantVia benchDigraph benchForestF (arcReplace benchForestF benchForestG D) 0 := by
  intro D; obtain ⟨hF_min, h0_root, htree0⟩ := benchForestF_mem_minSpanningForests
  obtain ⟨⟨hG_min, hG_pseudo⟩, _⟩ := benchForestG_pseudoDescendant_not_descendant
  obtain ⟨hR_min, hR_desc⟩ :=
    theorem_one_minDescendant_of_pseudoDescendant hF_min h0_root hG_min hG_pseudo
  have hD_eq : D = {0} := by
    refine Set.Subset.antisymm (fun z hz ↦ ?_)
      (Set.singleton_subset_iff.mpr (self_mem_inducedComponentOf (self_mem_treeVerts _ 0)))
    obtain ⟨hy, hzY, hwcc⟩ := mem_inducedComponentOf_iff.mp hz
    obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp hwcc
    cases p with
    | nil => exact Set.mem_singleton 0
    | @cons _ c _ hadj _ =>
      have hz_set := (Set.ext_iff.mp htree0 z).mp hzY
      have hc_set := (Set.ext_iff.mp htree0 c.1).mp c.2
      rcases hadj.2 with hac | hca
      · rcases Digraph.induce_adj.mp hac with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at hc_set; simp at hc_set)
      · rcases Digraph.induce_adj.mp hca with ⟨_, h⟩ | ⟨_, h⟩ <;>
          (dsimp only at h; rw [h] at hz_set; simp at hz_set)
  have hD_ssub : D ⊂ treeVerts benchForestF 0 := by
    rw [hD_eq, htree0, Set.ssubset_iff_subset_ne]; refine ⟨by simp, fun heq ↦ ?_⟩
    have h1 : (1 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := by simp
    rw [← heq, Set.mem_singleton_iff] at h1; nomatch h1
  exact ⟨hD_eq, hD_ssub, hR_min, hR_desc⟩

/-- `benchDigraph` admits a spanning entering tree (`1 → 0 → 2 → 3`), so `runBuslovAlgorithm` has
length `4` and constructs a chain of `4` related minimal spanning forests. -/
theorem benchDigraph_runBuslovAlgorithm :
    let fs := runBuslovAlgorithm benchDigraph benchWeight
    (spanningForests benchDigraph 1).Nonempty ∧ fs.length = 4 ∧
      (∀ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 4),
        ∃ hk_lt : 4 - k < fs.length, fs[4 - k] ∈ minSpanningForests benchDigraph benchWeight k) ∧
      (∀ (i : ℕ) (hi : i + 1 < fs.length), IsDescendant benchDigraph fs[i] fs[i + 1]) := by
  intro fs
  let T₀ : Digraph (Fin 4) := ⟨fun a b ↦ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3)⟩
  have hT₀_le : T₀ ≤ benchDigraph := by
    rintro a b (h | h | h); exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr h))]
  have hT₀_in : IsInForest T₀ := by
    refine isInForest_iff.mpr ⟨benchDigraph_isAcyclic.anti hT₀_le, ?_⟩
    rintro u v₁ v₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      (⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩) <;> first | rfl | cases h₁
  have hT₀_finroots : inRoots T₀ = {3} := by
    ext q; rw [mem_inRoots_iff, Digraph.isSink_iff]; fin_cases q <;> simp [T₀]
  have htree : (spanningForests benchDigraph 1).Nonempty :=
    ⟨T₀, mem_spanningForests_iff.mpr ⟨hT₀_le, hT₀_in, by rw [hT₀_finroots]; decide⟩⟩
  obtain ⟨hlen, hmin, hrel, _⟩ := runBuslovAlgorithm_of_spanningTree benchWeight htree
  have hlen4 : fs.length = 4 := by simpa using hlen
  refine ⟨htree, hlen4, fun k hk₁ hk₂ ↦ ⟨by rw [hlen4]; omega, ?_⟩, hrel⟩
  exact hmin k hk₁ (by simpa using hk₂)

end BenchmarkFin4

end Papers.arxiv_2502_05946
