module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Kucherov, Yakov Nekrich, "Online
   computation of normalized substring complexity", arXiv:2510.16454,
   https://arxiv.org/abs/2510.16454. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Compacted Leaf Trees and the 1-Caterpillar + 1-Tree Weighted-Median Entropy Bound

This module develops compacted leaf trees (`LeafTree`) and proves the weighted-median entropy
bound (`caterpillar_tree_entropy_bound`) used to establish Theorem 2 (`th2`) of Kucherov and
Nekrich (`arXiv:2510.16454`).

## Main definitions

* `Papers.«arxiv-2510.16454».LeafTree`: compacted rooted tree with integer node depths and
  labeled leaves.
* `Papers.«arxiv-2510.16454».LeafTree.Valid`: structural validity (branching ≥ 2, pairwise
  disjoint child leaf sets, strictly increasing depths).
* `Papers.«arxiv-2510.16454».LeafTree.SplitsAt`: LCA-depth relation between distinct leaves.
* `Papers.«arxiv-2510.16454».LeafTree.restrict`: induced compacted subtree on a leaf subset.
* `Papers.«arxiv-2510.16454».treeEvents`: count of ancestor-record events in a leaf tree.
* `Papers.«arxiv-2510.16454».groupEntropy`: Shannon-style weight-group entropy.

## Main results

* `Papers.«arxiv-2510.16454».caterpillar_tree_entropy_bound`:
  `treeEvents t x ≤ 2 * groupEntropy t.leaves x + 2 * t.leaves.card`.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
-/

namespace Papers.arxiv_2510_16454

public section

variable {ι : Type*}

/-! ### Compacted Leaf Trees and Exact Prefix-Trie Construction -/

/-- Compacted depth-annotated rooted tree with leaves in `ι`. -/
inductive LeafTree (ι : Type*) where
  | leaf (a : ι) : LeafTree ι
  | node (depth : ℕ) (children : List (LeafTree ι)) : LeafTree ι

/-- Finset of all leaves appearing in a `LeafTree`. -/
@[expose] def LeafTree.leaves [DecidableEq ι] : LeafTree ι → Finset ι
  | .leaf a => {a}
  | .node _ cs => cs.foldr (fun c acc => c.leaves ∪ acc) ∅

/-- Total number of internal branching nodes in a `LeafTree`. -/
@[expose] def LeafTree.internalCount : LeafTree ι → ℕ
  | .leaf _ => 0
  | .node _ cs => 1 + (cs.map LeafTree.internalCount).sum

/-- Compacted-tree validity: every internal node has `≥ 2` disjoint children of strictly greater
depth. -/
@[expose] def LeafTree.Valid [DecidableEq ι] : LeafTree ι → Prop
  | .leaf _ => True
  | .node d cs =>
      2 ≤ cs.length ∧
      (∀ c ∈ cs, c.Valid) ∧
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves) ∧
      (∀ c ∈ cs, ∀ d' cs', c = .node d' cs' → d < d')

/-- Predicate asserting that leaves `a` and `b` split at an internal node of depth `dep`. -/
@[expose] def LeafTree.SplitsAt [DecidableEq ι] : LeafTree ι → ι → ι → ℕ → Prop
  | .leaf _, _, _, _ => False
  | .node d cs, a, b, dep =>
      (d = dep ∧ ∃ c₁ ∈ cs, ∃ c₂ ∈ cs,
        Disjoint c₁.leaves c₂.leaves ∧ a ∈ c₁.leaves ∧ b ∈ c₂.leaves) ∨
      (∃ c : { c // c ∈ cs }, c.1.SplitsAt a b dep)
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have hlt := List.sizeOf_lt_of_mem c.2
  omega

lemma LeafTree.leaves_leaf [DecidableEq ι] (a : ι) :
    (LeafTree.leaf a).leaves = {a} := by
  simp [LeafTree.leaves]

lemma LeafTree.leaves_node [DecidableEq ι] (d : ℕ) (cs : List (LeafTree ι)) :
    (LeafTree.node d cs).leaves = cs.foldr (fun c acc => c.leaves ∪ acc) ∅ := by
  simp [LeafTree.leaves]

lemma LeafTree.valid_leaf [DecidableEq ι] (a : ι) :
    (LeafTree.leaf a).Valid := by
  simp [LeafTree.Valid]

lemma LeafTree.valid_node_iff [DecidableEq ι] (d : ℕ) (cs : List (LeafTree ι)) :
    (LeafTree.node d cs).Valid ↔
      2 ≤ cs.length ∧
      (∀ c ∈ cs, c.Valid) ∧
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves) ∧
      (∀ c ∈ cs, ∀ d' cs', c = .node d' cs' → d < d') := by
  simp [LeafTree.Valid]

lemma LeafTree.splitsAt_leaf_iff [DecidableEq ι] (a x y : ι) (dep : ℕ) :
    (LeafTree.leaf a).SplitsAt x y dep ↔ False := by
  simp [LeafTree.SplitsAt]

lemma LeafTree.splitsAt_node_iff [DecidableEq ι] (d : ℕ) (cs : List (LeafTree ι))
    (a b : ι) (dep : ℕ) :
    (LeafTree.node d cs).SplitsAt a b dep ↔
      (d = dep ∧ ∃ c₁ ∈ cs, ∃ c₂ ∈ cs,
        Disjoint c₁.leaves c₂.leaves ∧ a ∈ c₁.leaves ∧ b ∈ c₂.leaves) ∨
      (∃ c ∈ cs, c.SplitsAt a b dep) := by
  conv_lhs => unfold LeafTree.SplitsAt
  simp only [Subtype.exists, exists_prop]

lemma mem_foldr_union_iff [DecidableEq ι] {cs : List (LeafTree ι)} {x : ι} :
    x ∈ cs.foldr (fun c acc => c.leaves ∪ acc) ∅ ↔ ∃ c ∈ cs, x ∈ c.leaves := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨c', hc', hx⟩)
      · exact ⟨c, Or.inl rfl, h⟩
      · exact ⟨c', Or.inr hc', hx⟩
    · rintro ⟨c', rfl | hc', hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨c', hc', hx⟩

lemma card_foldr_union_of_pairwise [DecidableEq ι] {cs : List (LeafTree ι)}
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves)) :
    (cs.foldr (fun (c : LeafTree ι) acc => c.leaves ∪ acc) ∅).card =
      (cs.map (fun (c : LeafTree ι) => c.leaves.card)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hdisj, hpw'⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have hd : Disjoint c.leaves (cs.foldr (fun c' acc => c'.leaves ∪ acc) ∅) := by
      rw [Finset.disjoint_left]
      intro x hxc hxr
      rcases mem_foldr_union_iff.mp hxr with ⟨c', hc', hxc'⟩
      exact Finset.disjoint_left.mp (hdisj c' hc') hxc hxc'
    rw [Finset.card_union_of_disjoint hd, ih hpw']

lemma LeafTree.leaves_nonempty [DecidableEq ι] :
    ∀ t : LeafTree ι, t.Valid → t.leaves.Nonempty
  | .leaf a, _ => ⟨a, by simp [LeafTree.leaves]⟩
  | .node _ cs, ht => by
    simp only [LeafTree.Valid] at ht
    rcases ht with ⟨hlen, hval, _, _⟩
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      obtain ⟨a, ha⟩ := c.leaves_nonempty (hval c (List.mem_cons_self ..))
      exact ⟨a, by
        rw [LeafTree.leaves]
        exact mem_foldr_union_iff.mpr ⟨c, List.mem_cons_self .., ha⟩⟩

lemma LeafTree.internalCount_lt_card [DecidableEq ι] :
    ∀ t : LeafTree ι, t.Valid → t.internalCount < t.leaves.card
  | .leaf _, _ => by simp [LeafTree.internalCount, LeafTree.leaves]
  | .node _ cs, ht => by
    simp only [LeafTree.Valid] at ht
    rcases ht with ⟨hlen, hval, hpw, _⟩
    simp only [LeafTree.internalCount, LeafTree.leaves]
    rw [card_foldr_union_of_pairwise hpw]
    have hlt : ∀ c ∈ cs, c.internalCount + 1 ≤ c.leaves.card :=
      fun c hc => c.internalCount_lt_card (hval c hc)
    have hsum : ∀ (l : List (LeafTree ι)), (∀ c ∈ l, c.internalCount + 1 ≤ c.leaves.card) →
        (l.map LeafTree.internalCount).sum + l.length ≤
          (l.map (fun c => c.leaves.card)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons c rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hl c (List.mem_cons_self ..)
        have h2 := ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
        omega
    have := hsum cs hlt
    omega

lemma LeafTree.splitsAt_mem [DecidableEq ι] :
    ∀ {t : LeafTree ι} {a b : ι} {d : ℕ},
      t.SplitsAt a b d → a ∈ t.leaves ∧ b ∈ t.leaves ∧ a ≠ b
  | .leaf _, _, _, _, h => by rw [LeafTree.splitsAt_leaf_iff] at h; exact h.elim
  | .node _ cs, a, b, dep, h => by
    rw [LeafTree.splitsAt_node_iff] at h
    rcases h with ⟨rfl, c₁, hc₁, c₂, hc₂, hdisj, ha, hb⟩ | ⟨c, hc, hsub⟩
    · refine ⟨by rw [LeafTree.leaves]; exact mem_foldr_union_iff.mpr ⟨c₁, hc₁, ha⟩,
        by rw [LeafTree.leaves]; exact mem_foldr_union_iff.mpr ⟨c₂, hc₂, hb⟩, ?_⟩
      rintro rfl
      exact Finset.disjoint_left.mp hdisj ha hb
    · obtain ⟨ha, hb, hne⟩ := LeafTree.splitsAt_mem hsub
      exact ⟨by rw [LeafTree.leaves]; exact mem_foldr_union_iff.mpr ⟨c, hc, ha⟩,
        by rw [LeafTree.leaves]; exact mem_foldr_union_iff.mpr ⟨c, hc, hb⟩, hne⟩

lemma LeafTree.splitsAt_unique [DecidableEq ι] :
    ∀ {t : LeafTree ι}, t.Valid → ∀ {a b : ι} {d₁ d₂ : ℕ},
      t.SplitsAt a b d₁ → t.SplitsAt a b d₂ → d₁ = d₂
  | .leaf _, _, _, _, _, _, h₁, _ => by rw [LeafTree.splitsAt_leaf_iff] at h₁; exact h₁.elim
  | .node d cs, ht, a, b, d₁, d₂, h₁, h₂ => by
    simp only [LeafTree.Valid] at ht
    rcases ht with ⟨_, hval, hpw, _⟩
    have hdisj_of_mem : ∀ {c₁ c₂ : LeafTree ι}, c₁ ∈ cs → c₂ ∈ cs →
        ∀ {x : ι}, x ∈ c₁.leaves → x ∈ c₂.leaves → c₁ = c₂ := by
      intro c₁ c₂ hc₁ hc₂ x hx₁ hx₂
      by_contra hne
      have hd : Disjoint c₁.leaves c₂.leaves := by
        rcases List.pairwise_iff_getElem.mp hpw with hget
        obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hc₁
        obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hc₂
        have hine : i₁ ≠ i₂ := by rintro rfl; exact hne rfl
        rcases lt_or_gt_of_ne hine with hlt | hgt
        · exact hget i₁ i₂ hi₁ hi₂ hlt
        · exact (hget i₂ i₁ hi₂ hi₁ hgt).symm
      exact Finset.disjoint_left.mp hd hx₁ hx₂
    rw [LeafTree.splitsAt_node_iff] at h₁ h₂
    rcases h₁ with ⟨rfl, c₁, hc₁, c₂, hc₂, hdisj, ha₁, hb₁⟩ | ⟨c, hc, hs₁⟩
    · rcases h₂ with ⟨rfl, _, _, _, _, _, _, _⟩ | ⟨c', hc', hs₂⟩
      · rfl
      · obtain ⟨ha', hb', _⟩ := LeafTree.splitsAt_mem hs₂
        have eq1 := hdisj_of_mem hc₁ hc' ha₁ ha'
        have eq2 := hdisj_of_mem hc₂ hc' hb₁ hb'
        subst eq1 eq2
        exact absurd ha₁ (Finset.disjoint_left.mp hdisj ha₁)
    · rcases h₂ with ⟨rfl, c₁, hc₁, c₂, hc₂, hdisj, ha₂, hb₂⟩ | ⟨c', hc', hs₂⟩
      · obtain ⟨ha', hb', _⟩ := LeafTree.splitsAt_mem hs₁
        have eq1 := hdisj_of_mem hc₁ hc ha₂ ha'
        have eq2 := hdisj_of_mem hc₂ hc hb₂ hb'
        subst eq1 eq2
        exact absurd ha₂ (Finset.disjoint_left.mp hdisj ha₂)
      · obtain ⟨ha₁, _, _⟩ := LeafTree.splitsAt_mem hs₁
        obtain ⟨ha₂, _, _⟩ := LeafTree.splitsAt_mem hs₂
        have eqc := hdisj_of_mem hc hc' ha₁ ha₂
        subst eqc
        exact LeafTree.splitsAt_unique (hval c hc) hs₁ hs₂

lemma LeafTree.splitsAt_depth_gt [DecidableEq ι] :
    ∀ {t : LeafTree ι}, t.Valid → ∀ {d d' : ℕ} {x y : ι},
      (∀ dn csn, t = .node dn csn → d < dn) →
      t.SplitsAt x y d' → d < d'
  | .leaf _, _, _, _, _, _, _, hs => by rw [LeafTree.splitsAt_leaf_iff] at hs; exact hs.elim
  | .node dn csn, ht, d, d', x, y, hgt, hs => by
    simp only [LeafTree.Valid] at ht
    rcases ht with ⟨_, hval, _, hdep⟩
    have hdlt : d < dn := hgt dn csn rfl
    rw [LeafTree.splitsAt_node_iff] at hs
    rcases hs with ⟨rfl, _⟩ | ⟨c, hc, hsub⟩
    · exact hdlt
    · have hlt2 := LeafTree.splitsAt_depth_gt (hval c hc) (d := dn) (d' := d')
        (fun dn' csn' heq => hdep c hc dn' csn' heq) hsub
      exact lt_trans hdlt hlt2

/-! ### Restricting a `LeafTree` to a Subset of Leaves -/

/-- Induced compacted subtree restricted to leaves satisfying predicate `P`. -/
@[expose] def LeafTree.restrict (P : ι → Bool) : LeafTree ι → Option (LeafTree ι)
  | .leaf a => if P a then some (.leaf a) else none
  | .node d cs =>
      match cs.filterMap (LeafTree.restrict P) with
      | [] => none
      | [c'] => some c'
      | cs' => some (.node d cs')

lemma LeafTree.restrict_leaf (P : ι → Bool) (a : ι) :
    (LeafTree.leaf a).restrict P = if P a then some (.leaf a) else none := by
  rw [LeafTree.restrict]

lemma LeafTree.restrict_node (P : ι → Bool) (d : ℕ) (cs : List (LeafTree ι)) :
    (LeafTree.node d cs).restrict P =
      match cs.filterMap (LeafTree.restrict P) with
      | [] => none
      | [c'] => some c'
      | cs' => some (.node d cs') := by
  rw [LeafTree.restrict]

lemma LeafTree.restrict_spec [DecidableEq ι] (P : ι → Bool) :
    ∀ t : LeafTree ι, t.Valid →
      (t.restrict P = none ∧ t.leaves.filter (fun z => P z = true) = ∅) ∨
      (∃ t', t.restrict P = some t' ∧ t'.Valid ∧
        t'.leaves = t.leaves.filter (fun z => P z = true) ∧
        (∀ d, (∀ dn csn, t = .node dn csn → d < dn) →
          ∀ dn' csn', t' = .node dn' csn' → d < dn'))
  | .leaf a, _ => by
    by_cases hP : P a = true
    · right
      refine ⟨.leaf a, by simp [LeafTree.restrict, hP], by simp [LeafTree.Valid], ?_,
        fun _ _ _ _ h => by cases h⟩
      ext z
      simp only [LeafTree.leaves, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hz => ⟨hz, hz ▸ hP⟩, fun h => h.1⟩
    · left
      have hPf : P a = false := Bool.eq_false_iff.mpr hP
      exact ⟨by simp [LeafTree.restrict, hPf], by simp [LeafTree.leaves, hP]⟩
  | .node d cs, ht => by
    simp only [LeafTree.Valid] at ht
    rcases ht with ⟨hlen, hval, hpw, hdep⟩
    have hrec : ∀ c ∈ cs,
        (c.restrict P = none ∧ c.leaves.filter (fun z => P z = true) = ∅) ∨
        (∃ c', c.restrict P = some c' ∧ c'.Valid ∧
          c'.leaves = c.leaves.filter (fun z => P z = true) ∧
          ∀ dn' csn', c' = .node dn' csn' → d < dn') := by
      intro c hc
      rcases LeafTree.restrict_spec P c (hval c hc) with hnone | ⟨c', hsome, hv', hl', hgt'⟩
      · exact Or.inl hnone
      · exact Or.inr ⟨c', hsome, hv', hl', hgt' d (hdep c hc)⟩
    set cs' := cs.filterMap (LeafTree.restrict P)
    have hmem_cs' : ∀ c' ∈ cs', ∃ c ∈ cs, c.restrict P = some c' ∧ c'.Valid ∧
        c'.leaves = c.leaves.filter (fun z => P z = true) ∧
        (∀ dn' csn', c' = .node dn' csn' → d < dn') := by
      intro c' hc'
      rcases List.mem_filterMap.mp hc' with ⟨c, hc, hsome⟩
      rcases hrec c hc with ⟨hnone, _⟩ | ⟨c'', hsome', hv', hl', hgt'⟩
      · rw [hnone] at hsome; cases hsome
      · rw [hsome'] at hsome
        cases hsome
        exact ⟨c, hc, hsome', hv', hl', hgt'⟩
    have hleaves_cs' :
        cs'.foldr (fun (c' : LeafTree ι) acc => c'.leaves ∪ acc) ∅ =
        (cs.foldr (fun (c : LeafTree ι) acc => c.leaves ∪ acc) ∅).filter (fun z => P z = true) := by
      ext z
      rw [mem_foldr_union_iff, Finset.mem_filter, mem_foldr_union_iff]
      constructor
      · rintro ⟨c', hc', hz⟩
        obtain ⟨c, hc, _, _, hl', _⟩ := hmem_cs' c' hc'
        rw [hl', Finset.mem_filter] at hz
        exact ⟨⟨c, hc, hz.1⟩, hz.2⟩
      · rintro ⟨⟨c, hc, hz⟩, hPz⟩
        rcases hrec c hc with ⟨_, hempty⟩ | ⟨c', hsome, _, hl', _⟩
        · have : z ∈ c.leaves.filter (fun x => P x = true) := Finset.mem_filter.mpr ⟨hz, hPz⟩
          rw [hempty] at this
          exact absurd this (Finset.notMem_empty _)
        · exact ⟨c', List.mem_filterMap.mpr ⟨c, hc, hsome⟩,
            by rw [hl']; exact Finset.mem_filter.mpr ⟨hz, hPz⟩⟩
    have hpw_cs' : cs'.Pairwise (fun a b => Disjoint a.leaves b.leaves) := by
      have aux : ∀ (l : List (LeafTree ι)),
          (∀ c ∈ l, ∀ c', c.restrict P = some c' →
            c'.leaves = c.leaves.filter (fun z => P z = true)) →
          l.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves) →
          (l.filterMap (LeafTree.restrict P)).Pairwise
            (fun a b => Disjoint a.leaves b.leaves) := by
        intro l hl hpl
        induction l with
        | nil => simp
        | cons c rest ih =>
          rw [List.pairwise_cons] at hpl
          rcases hpl with ⟨hdisj, hprest⟩
          have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hprest
          cases hrc : c.restrict P with
          | none => simpa [List.filterMap_cons, hrc] using ih'
          | some c' =>
            simp only [List.filterMap_cons, hrc, List.pairwise_cons]
            refine ⟨fun b hb => ?_, ih'⟩
            rcases List.mem_filterMap.mp hb with ⟨c₂, hc₂, hrc₂⟩
            rw [hl c (List.mem_cons_self ..) c' hrc,
              hl c₂ (List.mem_cons_of_mem _ hc₂) b hrc₂]
            exact Finset.disjoint_filter_filter (hdisj c₂ hc₂)
      exact aux cs (fun c hc c' hsome => by
        rcases hrec c hc with ⟨hnone, _⟩ | ⟨c'', hsome', _, hl', _⟩
        · rw [hnone] at hsome; cases hsome
        · rw [hsome'] at hsome; cases hsome; exact hl') hpw
    cases hcs' : cs' with
    | nil =>
      left
      refine ⟨by simp [LeafTree.restrict, cs', hcs'], ?_⟩
      simpa [LeafTree.leaves, cs', hcs'] using hleaves_cs'.symm
    | cons c₁ rest =>
      cases rest with
      | nil =>
        right
        obtain ⟨c, hc, _, hv₁, hl₁, hgt₁⟩ := hmem_cs' c₁ (by simp [hcs'])
        refine ⟨c₁, by simp [LeafTree.restrict, cs', hcs'], hv₁, ?_, ?_⟩
        · have : cs'.foldr (fun c' acc => c'.leaves ∪ acc) ∅ = c₁.leaves := by
            simp [hcs']
          simpa [LeafTree.leaves, this] using hleaves_cs'
        · intro d₀ hd₀ dn' csn' heq
          exact lt_trans (hd₀ d cs rfl) (hgt₁ dn' csn' heq)
      | cons c₂ rest₂ =>
        right
        refine ⟨.node d (c₁ :: c₂ :: rest₂), by simp [LeafTree.restrict, cs', hcs'], ?_, ?_, ?_⟩
        · rw [LeafTree.Valid]
          refine ⟨by simp, fun c' hc' => ?_, by rwa [← hcs'], fun c' hc' dn' csn' heq => ?_⟩
          · obtain ⟨_, _, _, hv', _, _⟩ := hmem_cs' c' (by rwa [hcs'])
            exact hv'
          · obtain ⟨_, _, _, _, _, hgt'⟩ := hmem_cs' c' (by rwa [hcs'])
            exact hgt' dn' csn' heq
        · simpa [LeafTree.leaves, hcs'] using hleaves_cs'
        · intro d₀ hd₀ dn' csn' heq
          cases heq
          exact hd₀ d cs rfl

/-! ### 1-Caterpillar + 1-Tree Weighted-Median Entropy Bound -/

/-- Maximum label `x z` over leaves `z < r` in subtree `t`. -/
@[expose] def nodeMaxBefore {n : ℕ} (t : LeafTree (Fin n)) (x : Fin n → ℕ) (r : Fin n) : ℕ :=
  (t.leaves.filter (· < r)).sup x

/-- Count of strict record-raising cross-child events among children `cs` under label map `x`. -/
@[expose] def nodeEventCount {n : ℕ} (cs : List (LeafTree (Fin n))) (x : Fin n → ℕ) : ℕ :=
  let allLeaves := cs.foldr (fun c acc => c.leaves ∪ acc) ∅
  (cs.map (fun c =>
    (c.leaves.filter (fun r =>
      (c.leaves.filter (· < r)).sup x < (allLeaves.filter (· < r)).sup x ∧
      (allLeaves.filter (· < r)).sup x < x r)).card)).sum

lemma nodeEventCount_eq_sum {n : ℕ} (cs : List (LeafTree (Fin n))) (x : Fin n → ℕ) :
    nodeEventCount cs x =
      let allLeaves : Finset (Fin n) := cs.foldr (fun c acc => c.leaves ∪ acc) ∅
      (cs.map (fun c =>
        (c.leaves.filter (fun r =>
          (c.leaves.filter (· < r)).sup x < (allLeaves.filter (· < r)).sup x ∧
          (allLeaves.filter (· < r)).sup x < x r)).card)).sum :=
  rfl

/-- Total cross-child record-raising events summed across all internal nodes of a `LeafTree`. -/
@[expose] def treeEvents {n : ℕ} : LeafTree (Fin n) → (Fin n → ℕ) → ℕ
  | .leaf _, _ => 0
  | .node _ cs, x => nodeEventCount cs x + (cs.map (fun c => treeEvents c x)).sum

private lemma card_filter_lt_eq_at_most_one {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ)
    (k : ℕ) :
    (S.filter (fun r => (S.filter (· < r)).sup x < k ∧ x r = k)).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun r₁ hr₁ r₂ hr₂ => ?_)
  rcases Finset.mem_filter.mp hr₁ with ⟨h1S, h1lt, h1eq⟩
  rcases Finset.mem_filter.mp hr₂ with ⟨h2S, h2lt, h2eq⟩
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have hle : x r₁ ≤ (S.filter (· < r₂)).sup x :=
      Finset.le_sup (f := x) (Finset.mem_filter.mpr ⟨h1S, hlt⟩)
    omega
  · exact heq
  · have hle : x r₂ ≤ (S.filter (· < r₁)).sup x :=
      Finset.le_sup (f := x) (Finset.mem_filter.mpr ⟨h2S, hgt⟩)
    omega

private lemma card_filter_le_gt_at_most_one {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ)
    (k : ℕ) :
    (S.filter (fun r => (S.filter (· < r)).sup x ≤ k ∧ k < x r)).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun r₁ hr₁ r₂ hr₂ => ?_)
  rcases Finset.mem_filter.mp hr₁ with ⟨h1S, h1le, h1gt⟩
  rcases Finset.mem_filter.mp hr₂ with ⟨h2S, h2le, h2gt⟩
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have hle : x r₁ ≤ (S.filter (· < r₂)).sup x :=
      Finset.le_sup (f := x) (Finset.mem_filter.mpr ⟨h1S, hlt⟩)
    omega
  · exact heq
  · have hle : x r₂ ≤ (S.filter (· < r₁)).sup x :=
      Finset.le_sup (f := x) (Finset.mem_filter.mpr ⟨h2S, hgt⟩)
    omega

private lemma treeEvents_split_le {n : ℕ} (x : Fin n → ℕ) (k : ℕ) :
    ∀ (t : LeafTree (Fin n)), t.Valid →
      treeEvents t x ≤
        (match t.restrict (fun z => decide (x z < k)) with
          | none => 0 | some tL => treeEvents tL x) +
        (match t.restrict (fun z => decide (k < x z)) with
          | none => 0 | some tR => treeEvents tR x) +
        2 * t.internalCount
  | .leaf _, _ => by
    simp only [treeEvents, LeafTree.internalCount, LeafTree.restrict]
    split_ifs <;> simp [treeEvents]
  | .node d cs, ht => by
    simp only [LeafTree.Valid] at ht
    rcases ht with ⟨hlen, hval, hpw, hdep⟩
    set PL : Fin n → Bool := fun z => decide (x z < k)
    set PR : Fin n → Bool := fun z => decide (k < x z)
    set allLeaves := cs.foldr (fun c acc => c.leaves ∪ acc) ∅
    have hrec_each : ∀ c ∈ cs,
        treeEvents c x ≤
          (match c.restrict PL with | none => 0 | some tL => treeEvents tL x) +
          (match c.restrict PR with | none => 0 | some tR => treeEvents tR x) +
          2 * c.internalCount :=
      fun c hc => treeEvents_split_le x k c (hval c hc)
    have hrec_sum :
        (cs.map (fun c => treeEvents c x)).sum ≤
        ((cs.filterMap (LeafTree.restrict PL)).map (fun c => treeEvents c x)).sum +
        ((cs.filterMap (LeafTree.restrict PR)).map (fun c => treeEvents c x)).sum +
        2 * (cs.map LeafTree.internalCount).sum := by
      have aux : ∀ (l : List (LeafTree (Fin n))),
          (∀ c ∈ l,
            treeEvents c x ≤
              (match c.restrict PL with | none => 0 | some tL => treeEvents tL x) +
              (match c.restrict PR with | none => 0 | some tR => treeEvents tR x) +
              2 * c.internalCount) →
          (l.map (fun c => treeEvents c x)).sum ≤
          ((l.filterMap (LeafTree.restrict PL)).map (fun c => treeEvents c x)).sum +
          ((l.filterMap (LeafTree.restrict PR)).map (fun c => treeEvents c x)).sum +
          2 * (l.map LeafTree.internalCount).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons c rest ih =>
          have h1 := hl c (List.mem_cons_self ..)
          have h2 := ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
          simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
          cases hcL : c.restrict PL with
          | none =>
            cases hcR : c.restrict PR with
            | none =>
              rw [hcL, hcR] at h1; dsimp only at h1 ⊢; omega
            | some cR =>
              rw [hcL, hcR] at h1; dsimp only at h1 ⊢
              simp only [List.map_cons, List.sum_cons]; omega
          | some cL =>
            cases hcR : c.restrict PR with
            | none =>
              rw [hcL, hcR] at h1; dsimp only at h1 ⊢
              simp only [List.map_cons, List.sum_cons]; omega
            | some cR =>
              rw [hcL, hcR] at h1; dsimp only at h1 ⊢
              simp only [List.map_cons, List.sum_cons]; omega
      exact aux cs hrec_each
    -- Partition the node-level events at `v = .node d cs` into:
    -- (1) x r < k, (2) k < M_v(r), (3) M_v(r) < k = x r, (4) M_v(r) ≤ k < x r.
    have hnode_split :
        nodeEventCount cs x ≤
        (match cs.filterMap (LeafTree.restrict PL) with
          | [] => 0 | [_] => 0 | csL => nodeEventCount csL x) +
        (match cs.filterMap (LeafTree.restrict PR) with
          | [] => 0 | [_] => 0 | csR => nodeEventCount csR x) + 2 := by
      -- For each child c ∈ cs, partition its event set into 4 parts.
      let evL (c : LeafTree (Fin n)) := c.leaves.filter (fun r =>
        (c.leaves.filter (· < r)).sup x < (allLeaves.filter (· < r)).sup x ∧
        (allLeaves.filter (· < r)).sup x < x r ∧ x r < k)
      let evR (c : LeafTree (Fin n)) := c.leaves.filter (fun r =>
        (c.leaves.filter (· < r)).sup x < (allLeaves.filter (· < r)).sup x ∧
        (allLeaves.filter (· < r)).sup x < x r ∧ k < (allLeaves.filter (· < r)).sup x)
      let ev3a (c : LeafTree (Fin n)) := c.leaves.filter (fun r =>
        (allLeaves.filter (· < r)).sup x < k ∧ x r = k)
      let ev3b (c : LeafTree (Fin n)) := c.leaves.filter (fun r =>
        (allLeaves.filter (· < r)).sup x ≤ k ∧ k < x r)
      have hcard_each : ∀ c ∈ cs,
          (c.leaves.filter (fun r =>
            (c.leaves.filter (· < r)).sup x < (allLeaves.filter (· < r)).sup x ∧
            (allLeaves.filter (· < r)).sup x < x r)).card ≤
          (evL c).card + (evR c).card + (ev3a c).card + (ev3b c).card := by
        intro c _
        have hsub : c.leaves.filter (fun r =>
            (c.leaves.filter (· < r)).sup x < (allLeaves.filter (· < r)).sup x ∧
            (allLeaves.filter (· < r)).sup x < x r) ⊆
            ((evL c ∪ evR c) ∪ ev3a c) ∪ ev3b c := by
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrc, hlt1, hlt2⟩
          simp only [Finset.mem_union, Finset.mem_filter, evL, evR, ev3a, ev3b]
          by_cases h1 : x r < k
          · exact Or.inl (Or.inl (Or.inl ⟨hrc, hlt1, hlt2, h1⟩))
          · by_cases h2 : x r = k
            · exact Or.inl (Or.inr ⟨hrc, by omega, h2⟩)
            · by_cases h3 : k < (allLeaves.filter (· < r)).sup x
              · exact Or.inl (Or.inl (Or.inr ⟨hrc, hlt1, hlt2, h3⟩))
              · exact Or.inr ⟨hrc, by omega, by omega⟩
        calc
          _ ≤ (((evL c ∪ evR c) ∪ ev3a c) ∪ ev3b c).card := Finset.card_le_card hsub
          _ ≤ ((evL c ∪ evR c) ∪ ev3a c).card + (ev3b c).card := Finset.card_union_le _ _
          _ ≤ (evL c ∪ evR c).card + (ev3a c).card + (ev3b c).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ (evL c).card + (evR c).card + (ev3a c).card + (ev3b c).card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      -- Bound ∑ ev3a ≤ 1 and ∑ ev3b ≤ 1 via pairwise disjointness of c.leaves!
      have hsum_disj : ∀ (Q : Fin n → Prop) [DecidablePred Q],
          (cs.map (fun c => (c.leaves.filter Q).card)).sum = (allLeaves.filter Q).card := by
        intro Q _
        have hpwQ : ∀ (l : List (LeafTree (Fin n))),
            l.Pairwise (fun c₁ c₂ => Disjoint c₁.leaves c₂.leaves) →
            (l.map (fun c => (c.leaves.filter Q).card)).sum =
              ((l.foldr (fun (c : LeafTree (Fin n)) acc => c.leaves ∪ acc) ∅).filter Q).card := by
          intro l hpl
          induction l with
          | nil => simp
          | cons c rest ih =>
            rw [List.pairwise_cons] at hpl
            rcases hpl with ⟨hd, hpr⟩
            simp only [List.map_cons, List.sum_cons, List.foldr_cons, Finset.filter_union]
            have hdj : Disjoint (c.leaves.filter Q)
                ((rest.foldr (fun (c' : LeafTree (Fin n)) acc => c'.leaves ∪ acc) ∅).filter Q) := by
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              rw [Finset.mem_filter] at hz1 hz2
              rcases mem_foldr_union_iff.mp hz2.1 with ⟨c', hc', hzc'⟩
              exact Finset.disjoint_left.mp (hd c' hc') hz1.1 hzc'
            rw [Finset.card_union_of_disjoint hdj, ih hpr]
        exact hpwQ cs hpw
      have h3a_le : (cs.map (fun c => (ev3a c).card)).sum ≤ 1 := by
        rw [hsum_disj]
        exact card_filter_lt_eq_at_most_one allLeaves x k
      have h3b_le : (cs.map (fun c => (ev3b c).card)).sum ≤ 1 := by
        rw [hsum_disj]
        exact card_filter_le_gt_at_most_one allLeaves x k
      -- Helper to relate restricted list filterMap leaves to filtered allLeaves
      have hrestrict_leaves : ∀ (P : Fin n → Bool),
          ((cs.filterMap (LeafTree.restrict P)).foldr (fun c acc => c.leaves ∪ acc) ∅) =
          allLeaves.filter (fun z => P z = true) := by
        intro P
        ext z
        rw [mem_foldr_union_iff, Finset.mem_filter, mem_foldr_union_iff]
        constructor
        · rintro ⟨c', hc', hz⟩
          rcases List.mem_filterMap.mp hc' with ⟨c, hc, hrc⟩
          rcases LeafTree.restrict_spec P c (hval c hc) with ⟨hn, _⟩ | ⟨c'', hs, _, hl, _⟩
          · rw [hn] at hrc; cases hrc
          · rw [hs] at hrc; cases hrc
            rw [hl, Finset.mem_filter] at hz
            exact ⟨⟨c, hc, hz.1⟩, hz.2⟩
        · rintro ⟨⟨c, hc, hz⟩, hPz⟩
          rcases LeafTree.restrict_spec P c (hval c hc) with ⟨_, hemp⟩ | ⟨c', hs, _, hl, _⟩
          · have hmem : z ∈ c.leaves.filter (fun y => P y = true) :=
              Finset.mem_filter.mpr ⟨hz, hPz⟩
            rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty _)
          · exact ⟨c', List.mem_filterMap.mpr ⟨c, hc, hs⟩,
              by rw [hl]; exact Finset.mem_filter.mpr ⟨hz, hPz⟩⟩
      -- Bound ∑ evL ≤ nodeEventCount csL
      have hL_le : (cs.map (fun c => (evL c).card)).sum ≤
          match cs.filterMap (LeafTree.restrict PL) with
          | [] => 0 | [_] => 0 | csL => nodeEventCount csL x := by
        set csL := cs.filterMap (LeafTree.restrict PL)
        have hallL : csL.foldr (fun c acc => c.leaves ∪ acc) ∅ =
            allLeaves.filter (fun z => x z < k) := by
          simpa [csL, PL] using hrestrict_leaves PL
        -- First show if ∑ evL > 0, then csL.length ≥ 2!
        by_cases hzero : (cs.map (fun c => (evL c).card)).sum = 0
        · omega
        · have hex_ev : ∃ c ∈ cs, (evL c).Nonempty := by
            by_contra hno
            push Not at hno
            have : (cs.map (fun c => (evL c).card)).sum = 0 := by
              rw [List.sum_eq_zero_iff]
              intro m hm
              rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩
              have := hno c hc
              simp [this]
            omega
          rcases hex_ev with ⟨c₀, hc₀, r₀, hr₀⟩
          rcases Finset.mem_filter.mp hr₀ with ⟨hr₀c, hlt1, hlt2, hr₀k⟩
          -- Since sup on allLeaves > sup on c₀, there exists j < r₀ in some c₁ ≠ c₀ with x j < k!
          have hpos_mv : 0 < (allLeaves.filter (· < r₀)).sup x := by omega
          have hex_j : ∃ j ∈ allLeaves.filter (· < r₀),
              x j = (allLeaves.filter (· < r₀)).sup x := by
            have hne : (allLeaves.filter (· < r₀)).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              simp [hemp] at hpos_mv
            obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup _ hne x
            exact ⟨j, hj, hmax.symm⟩
          rcases hex_j with ⟨j₀, hj₀, hxj₀⟩
          rcases Finset.mem_filter.mp hj₀ with ⟨hj₀a, hj₀lt⟩
          rcases mem_foldr_union_iff.mp hj₀a with ⟨c₁, hc₁, hj₀c₁⟩
          have hc₀_ne_c₁ : c₀ ≠ c₁ := by
            rintro rfl
            have hle : x j₀ ≤ (c₀.leaves.filter (· < r₀)).sup x :=
              Finset.le_sup (f := x) (Finset.mem_filter.mpr ⟨hj₀c₁, hj₀lt⟩)
            omega
          -- Both c₀ and c₁ survive restrict PL, so csL.length ≥ 2!
          have hlenL : 2 ≤ csL.length := by
            have hsurv : ∀ c ∈ cs, ∀ z ∈ c.leaves, x z < k →
                ∃ c', c.restrict PL = some c' ∧ z ∈ c'.leaves := by
              intro c hc z hz hzk
              rcases LeafTree.restrict_spec PL c (hval c hc) with ⟨_, hemp⟩ | ⟨c', hs, _, hl, _⟩
              · have hmem : z ∈ c.leaves.filter (fun y => PL y = true) :=
                  Finset.mem_filter.mpr ⟨hz, by simp [PL, hzk]⟩
                rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty _)
              · exact ⟨c', hs, by rw [hl]; exact Finset.mem_filter.mpr ⟨hz, by simp [PL, hzk]⟩⟩
            obtain ⟨c₀', hs₀, hz₀⟩ := hsurv c₀ hc₀ r₀ hr₀c hr₀k
            obtain ⟨c₁', hs₁, hz₁⟩ := hsurv c₁ hc₁ j₀ hj₀c₁ (by omega)
            have hne' : c₀' ≠ c₁' := by
              rintro rfl
              rcases LeafTree.restrict_spec PL c₀ (hval c₀ hc₀) with ⟨hn, _⟩ | ⟨_, hs₀', _, hl₀, _⟩
              · rw [hn] at hs₀; cases hs₀
              rcases LeafTree.restrict_spec PL c₁ (hval c₁ hc₁) with ⟨hn, _⟩ | ⟨_, hs₁', _, hl₁, _⟩
              · rw [hn] at hs₁; cases hs₁
              rw [hs₀'] at hs₀; cases hs₀
              rw [hs₁'] at hs₁; cases hs₁
              have hr0_c1 : r₀ ∈ c₁.leaves := by
                have := hl₁ ▸ hz₀
                exact (Finset.mem_filter.mp this).1
              -- c₀ ≠ c₁ are distinct elements of cs, hence disjoint!
              have hdisj : Disjoint c₀.leaves c₁.leaves := by
                rcases List.pairwise_iff_getElem.mp hpw with hget
                obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hc₀
                obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hc₁
                have hine : i₀ ≠ i₁ := by rintro rfl; exact hc₀_ne_c₁ rfl
                rcases lt_or_gt_of_ne hine with hlt | hgt
                · exact hget i₀ i₁ hi₀ hi₁ hlt
                · exact (hget i₁ i₀ hi₁ hi₀ hgt).symm
              exact Finset.disjoint_left.mp hdisj hr₀c hr0_c1
            have hm0 : c₀' ∈ csL := List.mem_filterMap.mpr ⟨c₀, hc₀, hs₀⟩
            have hm1 : c₁' ∈ csL := List.mem_filterMap.mpr ⟨c₁, hc₁, hs₁⟩
            cases hcsL : csL with
            | nil => rw [hcsL] at hm0; cases hm0
            | cons a t =>
              cases t with
              | nil =>
                rw [hcsL] at hm0 hm1
                simp only [List.mem_singleton] at hm0 hm1
                exact absurd (hm0.trans hm1.symm) hne'
              | cons b t' => simp
          -- Match on csL (length ≥ 2) and compare sums child-by-child!
          have hmatch : (match csL with | [] => 0 | [_] => 0 | l => nodeEventCount l x) =
              nodeEventCount csL x := by
            cases hcsL : csL with
            | nil => rw [hcsL] at hlenL; simp at hlenL
            | cons a t =>
              cases t with
              | nil => rw [hcsL] at hlenL; simp at hlenL
              | cons b t' => rfl
          rw [hmatch]
          unfold nodeEventCount
          rw [hallL]
          have auxL : ∀ (l : List (LeafTree (Fin n))), (∀ c ∈ l, c.Valid) →
              (l.map (fun c => (evL c).card)).sum ≤
              ((l.filterMap (LeafTree.restrict PL)).map (fun c' =>
                (c'.leaves.filter (fun r =>
                  (c'.leaves.filter (· < r)).sup x <
                    ((allLeaves.filter (fun z => x z < k)).filter (· < r)).sup x ∧
                  ((allLeaves.filter (fun z => x z < k)).filter (· < r)).sup x <
                    x r)).card)).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons c rest ih =>
              simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
              have ih' := ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
              rcases LeafTree.restrict_spec PL c (hl c (List.mem_cons_self ..)) with
                  ⟨hnone, hemp⟩ | ⟨c', hsome, _, hcl, _⟩
              · rw [hnone]
                have hzero_c : evL c = ∅ := by
                  ext r
                  simp only [evL, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro hrc _ _ hrk
                  have hmem : r ∈ c.leaves.filter (fun y => PL y = true) :=
                    Finset.mem_filter.mpr ⟨hrc, by simp [PL, hrk]⟩
                  rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
                simp only [hzero_c, Finset.card_empty, zero_add]
                exact ih'
              · rw [hsome, List.map_cons, List.sum_cons]
                refine Nat.add_le_add ?_ ih'
                apply Finset.card_le_card
                intro r hr
                rcases Finset.mem_filter.mp hr with ⟨hrc, hlt1, hlt2, hrk⟩
                have hcl' : c'.leaves = c.leaves.filter (fun z => x z < k) := by
                  simpa [PL] using hcl
                rw [Finset.mem_filter, hcl', Finset.mem_filter]
                refine ⟨⟨hrc, hrk⟩, ?_⟩
                -- Because (allLeaves.filter (< r)).sup x < x r < k, every j < r in allLeaves has x
                -- j < k!
                have hsup_eq_all : ((allLeaves.filter (fun z => x z < k)).filter (· < r)).sup x =
                    (allLeaves.filter (· < r)).sup x := by
                  congr 1
                  ext z
                  simp only [Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨hz, _⟩, hzr⟩; exact ⟨hz, hzr⟩
                  · rintro ⟨hz, hzr⟩
                    have hle : x z ≤ (allLeaves.filter (· < r)).sup x :=
                      Finset.le_sup (f := x) (Finset.mem_filter.mpr ⟨hz, hzr⟩)
                    exact ⟨⟨hz, by omega⟩, hzr⟩
                have hsup_le_c : ((c.leaves.filter (fun z => x z < k)).filter (· < r)).sup x ≤
                    (c.leaves.filter (· < r)).sup x := by
                  apply Finset.sup_mono
                  intro z hz
                  simp only [Finset.mem_filter] at hz ⊢
                  exact ⟨hz.1.1, hz.2⟩
                rw [hsup_eq_all]
                exact ⟨lt_of_le_of_lt hsup_le_c hlt1, hlt2⟩
          exact auxL cs hval
      -- Bound ∑ evR ≤ nodeEventCount csR (symmetric!)
      have hR_le : (cs.map (fun c => (evR c).card)).sum ≤
          match cs.filterMap (LeafTree.restrict PR) with
          | [] => 0 | [_] => 0 | csR => nodeEventCount csR x := by
        set csR := cs.filterMap (LeafTree.restrict PR)
        have hallR : csR.foldr (fun c acc => c.leaves ∪ acc) ∅ =
            allLeaves.filter (fun z => k < x z) := by
          simpa [csR, PR] using hrestrict_leaves PR
        by_cases hzero : (cs.map (fun c => (evR c).card)).sum = 0
        · omega
        · have hex_ev : ∃ c ∈ cs, (evR c).Nonempty := by
            by_contra hno
            push Not at hno
            have : (cs.map (fun c => (evR c).card)).sum = 0 := by
              rw [List.sum_eq_zero_iff]
              intro m hm
              rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩
              have := hno c hc
              simp [this]
            omega
          rcases hex_ev with ⟨c₀, hc₀, r₀, hr₀⟩
          rcases Finset.mem_filter.mp hr₀ with ⟨hr₀c, hlt1, hlt2, hklt⟩
          have hpos_mv : 0 < (allLeaves.filter (· < r₀)).sup x := by omega
          have hex_j : ∃ j ∈ allLeaves.filter (· < r₀),
              x j = (allLeaves.filter (· < r₀)).sup x := by
            have hne : (allLeaves.filter (· < r₀)).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              simp [hemp] at hpos_mv
            obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup _ hne x
            exact ⟨j, hj, hmax.symm⟩
          rcases hex_j with ⟨j₀, hj₀, hxj₀⟩
          rcases Finset.mem_filter.mp hj₀ with ⟨hj₀a, hj₀lt⟩
          rcases mem_foldr_union_iff.mp hj₀a with ⟨c₁, hc₁, hj₀c₁⟩
          have hc₀_ne_c₁ : c₀ ≠ c₁ := by
            rintro rfl
            have hle : x j₀ ≤ (c₀.leaves.filter (· < r₀)).sup x :=
              Finset.le_sup (f := x) (Finset.mem_filter.mpr ⟨hj₀c₁, hj₀lt⟩)
            omega
          have hlenR : 2 ≤ csR.length := by
            have hsurv : ∀ c ∈ cs, ∀ z ∈ c.leaves, k < x z →
                ∃ c', c.restrict PR = some c' ∧ z ∈ c'.leaves := by
              intro c hc z hz hzk
              rcases LeafTree.restrict_spec PR c (hval c hc) with ⟨_, hemp⟩ | ⟨c', hs, _, hl, _⟩
              · have hmem : z ∈ c.leaves.filter (fun y => PR y = true) :=
                  Finset.mem_filter.mpr ⟨hz, by simp [PR, hzk]⟩
                rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty _)
              · exact ⟨c', hs, by rw [hl]; exact Finset.mem_filter.mpr ⟨hz, by simp [PR, hzk]⟩⟩
            obtain ⟨c₀', hs₀, hz₀⟩ := hsurv c₀ hc₀ r₀ hr₀c (by omega)
            obtain ⟨c₁', hs₁, hz₁⟩ := hsurv c₁ hc₁ j₀ hj₀c₁ (by omega)
            have hne' : c₀' ≠ c₁' := by
              rintro rfl
              rcases LeafTree.restrict_spec PR c₀ (hval c₀ hc₀) with ⟨hn, _⟩ | ⟨_, hs₀', _, hl₀, _⟩
              · rw [hn] at hs₀; cases hs₀
              rcases LeafTree.restrict_spec PR c₁ (hval c₁ hc₁) with ⟨hn, _⟩ | ⟨_, hs₁', _, hl₁, _⟩
              · rw [hn] at hs₁; cases hs₁
              rw [hs₀'] at hs₀; cases hs₀
              rw [hs₁'] at hs₁; cases hs₁
              have hr0_c1 : r₀ ∈ c₁.leaves := (Finset.mem_filter.mp (hl₁ ▸ hz₀)).1
              have hdisj : Disjoint c₀.leaves c₁.leaves := by
                rcases List.pairwise_iff_getElem.mp hpw with hget
                obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hc₀
                obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hc₁
                have hine : i₀ ≠ i₁ := by rintro rfl; exact hc₀_ne_c₁ rfl
                rcases lt_or_gt_of_ne hine with hlt | hgt
                · exact hget i₀ i₁ hi₀ hi₁ hlt
                · exact (hget i₁ i₀ hi₁ hi₀ hgt).symm
              exact Finset.disjoint_left.mp hdisj hr₀c hr0_c1
            have hm0 : c₀' ∈ csR := List.mem_filterMap.mpr ⟨c₀, hc₀, hs₀⟩
            have hm1 : c₁' ∈ csR := List.mem_filterMap.mpr ⟨c₁, hc₁, hs₁⟩
            cases hcsR : csR with
            | nil => rw [hcsR] at hm0; cases hm0
            | cons a t =>
              cases t with
              | nil =>
                rw [hcsR] at hm0 hm1
                simp only [List.mem_singleton] at hm0 hm1
                exact absurd (hm0.trans hm1.symm) hne'
              | cons b t' => simp
          have hmatch : (match csR with | [] => 0 | [_] => 0 | l => nodeEventCount l x) =
              nodeEventCount csR x := by
            cases hcsR : csR with
            | nil => rw [hcsR] at hlenR; simp at hlenR
            | cons a t =>
              cases t with
              | nil => rw [hcsR] at hlenR; simp at hlenR
              | cons b t' => rfl
          rw [hmatch]
          unfold nodeEventCount
          rw [hallR]
          have auxR : ∀ (l : List (LeafTree (Fin n))), (∀ c ∈ l, c.Valid) →
              (l.map (fun c => (evR c).card)).sum ≤
              ((l.filterMap (LeafTree.restrict PR)).map (fun c' =>
                (c'.leaves.filter (fun r =>
                  (c'.leaves.filter (· < r)).sup x <
                    ((allLeaves.filter (fun z => k < x z)).filter (· < r)).sup x ∧
                  ((allLeaves.filter (fun z => k < x z)).filter (· < r)).sup x <
                    x r)).card)).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons c rest ih =>
              simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
              have ih' := ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
              rcases LeafTree.restrict_spec PR c (hl c (List.mem_cons_self ..)) with
                  ⟨hnone, hemp⟩ | ⟨c', hsome, _, hcl, _⟩
              · rw [hnone]
                have hzero_c : evR c = ∅ := by
                  ext r
                  simp only [evR, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro hrc _ hlt2 hklt
                  have hmem : r ∈ c.leaves.filter (fun y => PR y = true) :=
                    Finset.mem_filter.mpr ⟨hrc, by simp [PR]; omega⟩
                  rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
                simp only [hzero_c, Finset.card_empty, zero_add]
                exact ih'
              · rw [hsome, List.map_cons, List.sum_cons]
                refine Nat.add_le_add ?_ ih'
                apply Finset.card_le_card
                intro r hr
                rcases Finset.mem_filter.mp hr with ⟨hrc, hlt1, hlt2, hklt⟩
                have hcl' : c'.leaves = c.leaves.filter (fun z => k < x z) := by
                  simpa [PR] using hcl
                rw [Finset.mem_filter, hcl', Finset.mem_filter]
                refine ⟨⟨hrc, by omega⟩, ?_⟩
                -- Since (allLeaves.filter (< r)).sup x > k, its witness j satisfies k < x j!
                have hsup_eq_all : ((allLeaves.filter (fun z => k < x z)).filter (· < r)).sup x =
                    (allLeaves.filter (· < r)).sup x := by
                  apply le_antisymm
                  · apply Finset.sup_mono
                    intro z hz
                    simp only [Finset.mem_filter] at hz ⊢
                    exact ⟨hz.1.1, hz.2⟩
                  · have hne : (allLeaves.filter (· < r)).Nonempty := by
                      by_contra hemp
                      rw [Finset.not_nonempty_iff_eq_empty] at hemp
                      simp [hemp] at hklt
                    obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup _ hne x
                    rw [hmax]
                    apply Finset.le_sup (f := x)
                    rcases Finset.mem_filter.mp hj with ⟨hja, hjlt⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hja, by omega⟩, hjlt⟩
                have hsup_le_c : ((c.leaves.filter (fun z => k < x z)).filter (· < r)).sup x ≤
                    (c.leaves.filter (· < r)).sup x := by
                  apply Finset.sup_mono
                  intro z hz
                  simp only [Finset.mem_filter] at hz ⊢
                  exact ⟨hz.1.1, hz.2⟩
                rw [hsup_eq_all]
                exact ⟨lt_of_le_of_lt hsup_le_c hlt1, hlt2⟩
          exact auxR cs hval
      -- Combine the 4 sums!
      have htot : nodeEventCount cs x ≤
          (cs.map (fun c => (evL c).card)).sum + (cs.map (fun c => (evR c).card)).sum +
          (cs.map (fun c => (ev3a c).card)).sum + (cs.map (fun c => (ev3b c).card)).sum := by
        unfold nodeEventCount
        have hsum4 : ∀ (l : List (LeafTree (Fin n))),
            (∀ c ∈ l,
              (c.leaves.filter (fun r =>
                (c.leaves.filter (· < r)).sup x < (allLeaves.filter (· < r)).sup x ∧
                (allLeaves.filter (· < r)).sup x < x r)).card ≤
              (evL c).card + (evR c).card + (ev3a c).card + (ev3b c).card) →
            (l.map (fun c =>
              (c.leaves.filter (fun r =>
                (c.leaves.filter (· < r)).sup x < (allLeaves.filter (· < r)).sup x ∧
                (allLeaves.filter (· < r)).sup x < x r)).card)).sum ≤
            (l.map (fun c => (evL c).card)).sum + (l.map (fun c => (evR c).card)).sum +
            (l.map (fun c => (ev3a c).card)).sum + (l.map (fun c => (ev3b c).card)).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons c rest ih =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := hl c (List.mem_cons_self ..)
            have h2 := ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
            omega
        exact hsum4 cs hcard_each
      omega
    -- Finally connect `t.restrict PL` and `t.restrict PR` to `cs.filterMap (LeafTree.restrict
    -- ...)`.
    have hmatch_tot : ∀ (P : Fin n → Bool),
        (match cs.filterMap (LeafTree.restrict P) with
          | [] => 0 | [_] => 0 | l => nodeEventCount l x) +
        ((cs.filterMap (LeafTree.restrict P)).map (fun c => treeEvents c x)).sum =
        match (LeafTree.node d cs).restrict P with
        | none => 0 | some t' => treeEvents t' x := by
      intro P
      conv_rhs => unfold LeafTree.restrict
      cases cs.filterMap (LeafTree.restrict P) with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b rest' => simp [treeEvents]
    have hML := hmatch_tot PL
    have hMR := hmatch_tot PR
    simp only [treeEvents, LeafTree.internalCount]
    omega

/-- Shannon-style label-group entropy `∑_v m_v log₂(|S| / m_v)` of `x` on leaf set `S`. -/
@[expose] noncomputable def groupEntropy {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) : ℝ :=
  ∑ v ∈ S.image x,
    let mv := (S.filter (fun z => x z = v)).card
    (mv : ℝ) * Real.logb 2 ((S.card : ℝ) / (mv : ℝ))

lemma groupEntropy_eq_sum {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) :
    groupEntropy S x =
      ∑ v ∈ S.image x,
        ((S.filter (fun z => x z = v)).card : ℝ) *
          Real.logb 2 ((S.card : ℝ) / ((S.filter (fun z => x z = v)).card : ℝ)) := rfl

private lemma groupEntropy_term_nonneg {n : ℕ} {S : Finset (Fin n)} {x : Fin n → ℕ} {v : ℕ}
    (hv : v ∈ S.image x) :
    0 ≤ ((S.filter (fun z => x z = v)).card : ℝ) *
      Real.logb 2 ((S.card : ℝ) / ((S.filter (fun z => x z = v)).card : ℝ)) := by
  have hpos : 0 < (S.filter (fun z => x z = v)).card := by
    rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
  have hle : (S.filter (fun z => x z = v)).card ≤ S.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Real.logb_nonneg (by norm_num)
  rw [one_le_div (by positivity)]
  exact_mod_cast hle

lemma groupEntropy_nonneg {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) :
    0 ≤ groupEntropy S x :=
  Finset.sum_nonneg fun _ hv => groupEntropy_term_nonneg hv

private lemma groupEntropy_filter_le {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ)
    (Q : ℕ → Prop) [DecidablePred Q]
    (hsub : 2 * (S.filter (fun z => Q (x z))).card ≤ S.card) :
    let SQ := S.filter (fun z => Q (x z))
    groupEntropy SQ x + (SQ.card : ℝ) ≤
      ∑ v ∈ (S.image x).filter Q,
        ((S.filter (fun z => x z = v)).card : ℝ) *
          Real.logb 2 ((S.card : ℝ) / ((S.filter (fun z => x z = v)).card : ℝ)) := by
  intro SQ
  by_cases hSQ0 : SQ.card = 0
  · have hSQe : SQ = ∅ := Finset.card_eq_zero.mp hSQ0
    simp only [hSQe, groupEntropy, Finset.image_empty, Finset.sum_empty, Finset.card_empty,
      Nat.cast_zero, add_zero]
    exact Finset.sum_nonneg fun _ hv => groupEntropy_term_nonneg (Finset.mem_filter.mp hv).1
  · have hSQ_pos : (0 : ℝ) < (SQ.card : ℝ) := by positivity
    have hSQ_le : 2 * SQ.card ≤ S.card := hsub
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      have : 0 < S.card := by omega
      positivity
    have himg : SQ.image x = (S.image x).filter Q := by
      ext v
      simp only [SQ, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨z, ⟨hzS, hQz⟩, rfl⟩; exact ⟨⟨z, hzS, rfl⟩, hQz⟩
      · rintro ⟨⟨z, hzS, rfl⟩, hQz⟩; exact ⟨z, ⟨hzS, hQz⟩, rfl⟩
    have hfilt_eq : ∀ v ∈ (S.image x).filter Q,
        SQ.filter (fun z => x z = v) = S.filter (fun z => x z = v) := by
      intro v hv
      have hQv : Q v := (Finset.mem_filter.mp hv).2
      ext z
      simp only [SQ, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hz, _⟩, hxz⟩; exact ⟨hz, hxz⟩
      · rintro ⟨hz, hxz⟩; exact ⟨⟨hz, hxz ▸ hQv⟩, hxz⟩
    have hsum_card : (SQ.card : ℝ) =
        ∑ v ∈ (S.image x).filter Q, ((S.filter (fun z => x z = v)).card : ℝ) := by
      have hnat : SQ.card = ∑ v ∈ SQ.image x, (SQ.filter (fun z => x z = v)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext z
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
          constructor
          · intro hz; exact ⟨x z, ⟨z, hz, rfl⟩, hz, rfl⟩
          · rintro ⟨_, _, hz, _⟩; exact hz
        · intro v₁ _ v₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro z h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hnat, himg, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [hfilt_eq v hv]
    have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 ((S.card : ℝ) / (SQ.card : ℝ)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos hS_pos hSQ_pos)]
      rw [Real.rpow_one, le_div_iff₀ hSQ_pos]
      have h2 : (2 : ℝ) * (SQ.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hsub
      linarith
    have hlhs : groupEntropy SQ x + (SQ.card : ℝ) =
        ∑ v ∈ (S.image x).filter Q,
          (((S.filter (fun z => x z = v)).card : ℝ) *
            Real.logb 2 ((SQ.card : ℝ) / ((S.filter (fun z => x z = v)).card : ℝ)) +
            ((S.filter (fun z => x z = v)).card : ℝ)) := by
      unfold groupEntropy
      rw [himg]
      conv_lhs => arg 2; rw [hsum_card]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [hfilt_eq v hv]
    rw [hlhs]
    refine Finset.sum_le_sum (fun v hv => ?_)
    have hmv_pos : (0 : ℝ) < ((S.filter (fun z => x z = v)).card : ℝ) := by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv).1 with ⟨z, hz, rfl⟩
      have : 0 < (S.filter (fun y => x y = x z)).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
      positivity
    have hlog_add :
        Real.logb 2 ((SQ.card : ℝ) / ((S.filter (fun z => x z = v)).card : ℝ)) +
        Real.logb 2 ((S.card : ℝ) / (SQ.card : ℝ)) =
        Real.logb 2 ((S.card : ℝ) / ((S.filter (fun z => x z = v)).card : ℝ)) := by
      rw [← Real.logb_mul (ne_of_gt (div_pos hSQ_pos hmv_pos))
        (ne_of_gt (div_pos hS_pos hSQ_pos))]
      congr 1
      field_simp
    calc
      ((S.filter (fun z => x z = v)).card : ℝ) *
          Real.logb 2 ((SQ.card : ℝ) / ((S.filter (fun z => x z = v)).card : ℝ)) +
        ((S.filter (fun z => x z = v)).card : ℝ)
        ≤ ((S.filter (fun z => x z = v)).card : ℝ) *
            Real.logb 2 ((SQ.card : ℝ) / ((S.filter (fun z => x z = v)).card : ℝ)) +
          ((S.filter (fun z => x z = v)).card : ℝ) *
            Real.logb 2 ((S.card : ℝ) / (SQ.card : ℝ)) := by
          gcongr
          exact le_mul_of_one_le_right (le_of_lt hmv_pos) hlog_ge_one
      _ = ((S.filter (fun z => x z = v)).card : ℝ) *
            Real.logb 2 ((S.card : ℝ) / ((S.filter (fun z => x z = v)).card : ℝ)) := by
          rw [← mul_add, hlog_add]

/-- **1-Caterpillar + 1-Tree Entropy Lemma**: For any valid `LeafTree` `t` on `Fin n` and any
weight function `x : Fin n → ℕ`, the total number of ancestor-record events satisfies
`treeEvents t x ≤ 2 * groupEntropy t.leaves x + 2 * t.leaves.card`. -/
theorem caterpillar_tree_entropy_bound {n : ℕ} (x : Fin n → ℕ) :
    ∀ (m : ℕ) (t : LeafTree (Fin n)), t.Valid → t.leaves.card ≤ m →
      (treeEvents t x : ℝ) ≤ 2 * groupEntropy t.leaves x + 2 * (t.leaves.card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t ht hm
    set S := t.leaves
    have hSne : S.Nonempty := t.leaves_nonempty ht
    have hvals_ne : (S.image x).Nonempty := hSne.image x
    -- Choose weighted median k* := min { v ∈ S.image x | S.card < 2 * |{z ∈ S | x z ≤ v}| }.
    let cands := (S.image x).filter (fun v => S.card < 2 * (S.filter (fun z => x z ≤ v)).card)
    have hcands_ne : cands.Nonempty := by
      set vmax := (S.image x).max' hvals_ne
      refine ⟨vmax, Finset.mem_filter.mpr ⟨Finset.max'_mem _ hvals_ne, ?_⟩⟩
      have hall : S.filter (fun z => x z ≤ vmax) = S := by
        ext z
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hz
        exact Finset.le_max' _ (x z) (Finset.mem_image_of_mem x hz)
      rw [hall]
      have hpos : 0 < S.card := Finset.card_pos.mpr hSne
      omega
    set k := cands.min' hcands_ne
    have hk_mem := Finset.min'_mem cands hcands_ne
    have hk_gt : S.card < 2 * (S.filter (fun z => x z ≤ k)).card :=
      (Finset.mem_filter.mp hk_mem).2
    have hR_le_half : 2 * (S.filter (fun z => k < x z)).card ≤ S.card := by
      have hpart : (S.filter (fun z => x z ≤ k)).card + (S.filter (fun z => k < x z)).card =
          S.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext z
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
          · intro hz
            by_cases hzk : x z ≤ k
            · exact Or.inl ⟨hz, hzk⟩
            · exact Or.inr ⟨hz, by omega⟩
        · rw [Finset.disjoint_left]
          intro z h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
      omega
    have hL_le_half : 2 * (S.filter (fun z => x z < k)).card ≤ S.card := by
      by_cases hLempty : (S.filter (fun z => x z < k)).card = 0
      · omega
      · have hLne : ((S.image x).filter (· < k)).Nonempty := by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hLempty)
          rcases Finset.mem_filter.mp hz with ⟨hzS, hzk⟩
          exact ⟨x z, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x hzS, hzk⟩⟩
        set vprev := ((S.image x).filter (· < k)).max' hLne
        have hvprev_mem := Finset.max'_mem _ hLne
        rcases Finset.mem_filter.mp hvprev_mem with ⟨hvprev_img, hvprev_lt⟩
        have hnot_cand : vprev ∉ cands := fun hc =>
          not_le.mpr hvprev_lt (Finset.min'_le cands vprev hc)
        have hvprev_le : 2 * (S.filter (fun z => x z ≤ vprev)).card ≤ S.card := by
          by_contra hgt
          exact hnot_cand (Finset.mem_filter.mpr ⟨hvprev_img, by omega⟩)
        have heq_filt : S.filter (fun z => x z < k) = S.filter (fun z => x z ≤ vprev) := by
          ext z
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hzS, hzk⟩
            exact ⟨hzS, Finset.le_max' _ (x z)
              (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x hzS, hzk⟩)⟩
          · rintro ⟨hzS, hzv⟩
            exact ⟨hzS, lt_of_le_of_lt hzv hvprev_lt⟩
        rw [heq_filt]
        exact hvprev_le
    -- Apply treeEvents_split_le at k.
    have hsplit := treeEvents_split_le x k t ht
    have hint_lt : t.internalCount < S.card := t.internalCount_lt_card ht
    have hL_bound :
        ((match t.restrict (fun z => decide (x z < k)) with
            | none => 0 | some tL => treeEvents tL x) : ℝ) ≤
        2 * groupEntropy (S.filter (fun z => x z < k)) x +
          2 * ((S.filter (fun z => x z < k)).card : ℝ) := by
      rcases LeafTree.restrict_spec (fun z => decide (x z < k)) t ht with
          ⟨hnone, _⟩ | ⟨tL, hsome, hvL, hlL, _⟩
      · rw [hnone]
        have := groupEntropy_nonneg (S.filter (fun z => x z < k)) x
        positivity
      · rw [hsome]
        have hlL' : tL.leaves = S.filter (fun z => x z < k) := by simpa [S] using hlL
        have hlt_m : tL.leaves.card < m := by
          rw [hlL']
          have hpos : 0 < S.card := Finset.card_pos.mpr hSne
          omega
        have hih := ih tL.leaves.card hlt_m tL hvL le_rfl
        rwa [hlL'] at hih
    have hR_bound :
        ((match t.restrict (fun z => decide (k < x z)) with
            | none => 0 | some tR => treeEvents tR x) : ℝ) ≤
        2 * groupEntropy (S.filter (fun z => k < x z)) x +
          2 * ((S.filter (fun z => k < x z)).card : ℝ) := by
      rcases LeafTree.restrict_spec (fun z => decide (k < x z)) t ht with
          ⟨hnone, _⟩ | ⟨tR, hsome, hvR, hlR, _⟩
      · rw [hnone]
        have := groupEntropy_nonneg (S.filter (fun z => k < x z)) x
        positivity
      · rw [hsome]
        have hlR' : tR.leaves = S.filter (fun z => k < x z) := by simpa [S] using hlR
        have hlt_m : tR.leaves.card < m := by
          rw [hlR']
          have hpos : 0 < S.card := Finset.card_pos.mpr hSne
          omega
        have hih := ih tR.leaves.card hlt_m tR hvR le_rfl
        rwa [hlR'] at hih
    have hentL := groupEntropy_filter_le S x (· < k) hL_le_half
    have hentR := groupEntropy_filter_le S x (k < ·) hR_le_half
    -- Sum of filtered entropies for (< k) and (> k) is ≤ groupEntropy S x!
    have hent_sum :
        (∑ v ∈ (S.image x).filter (· < k),
          ((S.filter (fun z => x z = v)).card : ℝ) *
            Real.logb 2 ((S.card : ℝ) / ((S.filter (fun z => x z = v)).card : ℝ))) +
        (∑ v ∈ (S.image x).filter (k < ·),
          ((S.filter (fun z => x z = v)).card : ℝ) *
            Real.logb 2 ((S.card : ℝ) / ((S.filter (fun z => x z = v)).card : ℝ))) ≤
        groupEntropy S x := by
      have hdisj : Disjoint ((S.image x).filter (· < k)) ((S.image x).filter (k < ·)) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      rw [← Finset.sum_union hdisj]
      unfold groupEntropy
      refine Finset.sum_le_sum_of_subset_of_nonneg (by
        intro v hv
        rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_filter.mp h).1) ?_
      intro v hv _
      exact groupEntropy_term_nonneg hv
    have hsplitR : (treeEvents t x : ℝ) ≤
        ((match t.restrict (fun z => decide (x z < k)) with
            | none => 0 | some tL => treeEvents tL x) : ℝ) +
        ((match t.restrict (fun z => decide (k < x z)) with
            | none => 0 | some tR => treeEvents tR x) : ℝ) +
        2 * (t.internalCount : ℝ) := by
      cases h1 : t.restrict (fun z => decide (x z < k)) <;>
        cases h2 : t.restrict (fun z => decide (k < x z)) <;>
        simp only [h1, h2] at hsplit ⊢ <;>
        exact_mod_cast hsplit
    have hintR : (t.internalCount : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast le_of_lt hint_lt
    linarith


end

end Papers.arxiv_2510_16454
