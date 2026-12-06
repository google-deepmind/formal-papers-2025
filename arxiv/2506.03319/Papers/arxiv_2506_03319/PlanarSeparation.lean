module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Daniel W. Cranston, "A
   Linear Kernel for Independent Set Reconfiguration in Planar Graphs", arXiv:2506.03319 (v2),
   https://arxiv.org/abs/2506.03319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03319.Defs
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces
import PaperLib.Topology.JordanCurve.ThetaCurve.Planar
import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Topology.ConnectedComponents

/-!
# Planar $2$-Class Structure, Neighborhood Bounds, and Topological Separation

This module formalizes Section 3.2 (`\label{sec:firstobs}`) of Nicolas Bousquet and Daniel W.
Cranston, *A Linear Kernel for Independent Set Reconfiguration in Planar Graphs*
(`arXiv:2506.03319v2`), together with the acyclic token-jumping reconfiguration lemma used in
reconfiguring small independent sets inside $2$-classes.

## Main declarations

- `tokenJumpReachableWithin_of_isAcyclic_induce`: any two equicardinal finite independent sets
  whose union induces a forest are token-jump reachable within their union.
- `degree_le_two_in_twoClass`, `isAcyclic_induce_of_ssubset_twoClass`,
  `twoClass_isAcyclic_or_spanning_cycle`, `exists_isIndepSet_twoClass_two_mul_card_add_one_ge`,
  `exists_isIndepSet_ssubset_twoClass_two_mul_card_ge`,
  `tokenJumpReachableWithin_twoClass_of_card_add_lt`: Remark `\label{rem:pathorcycle}` and its
  independent-set and reconfiguration consequences for $2$-classes in planar graphs.
- `card_nbrs_in_twoClass_of_connected_le_two`, `rem_CC'_b`, `rem_CC'_a_card`, `rem_CC'_a`:
  Remark `\label{rem:CC'}` (both parts (a) and (b)).
- `twoClassTrace`, `lem_deletion2perclass`, `lem_deletion2perclass_all`,
  `lem_deletion2perclass_asym`, `lem_deletion2perclass_upd_a`: topological face-boundary engine
  via the Planar Theta-Curve Theorem, establishing Lemmas `\label{lem:deletion2perclass}` and
  `\label{lem:deletion2perclass_upd}`(a) under standard Lean axioms.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`), Section 3.2 (`sec:firstobs`):
- Remark `\label{rem:pathorcycle}`: `degree_le_two_in_twoClass`,
  `isAcyclic_induce_of_ssubset_twoClass`, `twoClass_isAcyclic_or_spanning_cycle`,
  `exists_isIndepSet_twoClass_two_mul_card_add_one_ge`,
  `exists_isIndepSet_ssubset_twoClass_two_mul_card_ge`,
  `tokenJumpReachableWithin_twoClass_of_card_add_lt`.
- Remark `\label{rem:CC'}`: `card_nbrs_in_twoClass_of_connected_le_two`, `rem_CC'_b`,
  `rem_CC'_a_card`, `rem_CC'_a`.
- Lemma `\label{lem:deletion2perclass}`: `lem_deletion2perclass`, `lem_deletion2perclass_all`.
- Lemma `\label{lem:deletion2perclass_upd}`(a): `lem_deletion2perclass_asym`,
  `lem_deletion2perclass_upd_a`.
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

/-! ### 1. Acyclic Token-Jumping Reconfiguration -/

section AcyclicTokenJumping

variable {V : Type*}

private lemma tokenJump_step_of_deg_le_one [DecidableEq V] {G : SimpleGraph V}
    {I₁ I₂ : Finset V} {m : ℕ}
    (hI₁ : G.IsIndepSet (I₁ : Set V)) (hI₂ : G.IsIndepSet (I₂ : Set V))
    (hcard : I₁.card = I₂.card) (hsdiff : (I₁ \ I₂).card = m + 1)
    {x : V} (hx : x ∈ I₂ \ I₁)
    (hdeg : ∀ y₁ ∈ I₁ \ I₂, ∀ y₂ ∈ I₁ \ I₂, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂) :
    ∃ I₁' : Finset V,
      TokenJumpAdj G I₁ I₁' ∧
      (I₁' : Set V) ⊆ (I₁ : Set V) ∪ (I₂ : Set V) ∧
      ((I₁' : Set V) ∪ (I₂ : Set V)) ⊆ (I₁ : Set V) ∪ (I₂ : Set V) ∧
      I₁'.card = I₂.card ∧
      (I₁' \ I₂).card = m := by
  classical
  have hx₂ : x ∈ I₂ := (Finset.mem_sdiff.mp hx).1
  have hx₁ : x ∉ I₁ := (Finset.mem_sdiff.mp hx).2
  have hAne : (I₁ \ I₂).Nonempty := Finset.card_pos.mp (by omega)
  have hpick : ∃ a ∈ I₁ \ I₂, ∀ y ∈ I₁ \ I₂, y ≠ a → ¬ G.Adj x y := by
    by_cases hex : ∃ a ∈ I₁ \ I₂, G.Adj x a
    · obtain ⟨a, ha, hxa⟩ := hex
      exact ⟨a, ha, fun y hy hne hxy ↦ hne (hdeg y hy a ha hxy hxa)⟩
    · push Not at hex
      obtain ⟨a, ha⟩ := hAne
      exact ⟨a, ha, fun y hy _ ↦ hex y hy⟩
  obtain ⟨a, ha, ha_uniq⟩ := hpick
  have ha₁ : a ∈ I₁ := (Finset.mem_sdiff.mp ha).1
  let I₁' : Finset V := insert x (I₁.erase a)
  have hI₁'_ind : G.IsIndepSet (I₁' : Set V) := by
    intro u hu v hv huv hadj
    simp only [I₁', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | ⟨huI₁, hua⟩ <;> rcases hv with rfl | ⟨hvI₁, hva⟩
    · exact huv rfl
    · by_cases hv₂ : v ∈ I₂
      · exact hI₂ hx₂ hv₂ huv hadj
      · exact ha_uniq v (Finset.mem_sdiff.mpr ⟨hvI₁, hv₂⟩) hva hadj
    · by_cases hu₂ : u ∈ I₂
      · exact hI₂ hu₂ hx₂ huv hadj
      · exact ha_uniq u (Finset.mem_sdiff.mpr ⟨huI₁, hu₂⟩) hua hadj.symm
    · exact hI₁ huI₁ hvI₁ huv hadj
  have hadj : TokenJumpAdj G I₁ I₁' :=
    TokenJumpAdj.of_insert_erase hI₁ hI₁'_ind ha₁ hx₁
  have hsub : (I₁' : Set V) ⊆ (I₁ : Set V) ∪ (I₂ : Set V) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Or.inr hx₂
    · exact Or.inl (Finset.mem_of_mem_erase hz')
  have hsdiff_eq : I₁' \ I₂ = (I₁ \ I₂).erase a := by
    ext z
    simp only [I₁', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    refine ⟨?_, fun ⟨hza, hz₁, hz₂⟩ ↦ ⟨Or.inr ⟨hza, hz₁⟩, hz₂⟩⟩
    rintro ⟨rfl | ⟨hza, hz₁⟩, hz₂⟩
    · exact (hz₂ hx₂).elim
    · exact ⟨hza, hz₁, hz₂⟩
  refine ⟨I₁', hadj, hsub, Set.union_subset hsub Set.subset_union_right,
    hadj.card_eq.symm.trans hcard, ?_⟩
  rw [hsdiff_eq, Finset.card_erase_of_mem ha, hsdiff, Nat.add_sub_cancel]

/-- Any two equicardinal finite independent sets `I₁, I₂` whose union induces an acyclic subgraph
(a forest) are token-jump reachable from each other within `I₁ ∪ I₂`. -/
theorem tokenJumpReachableWithin_of_isAcyclic_induce {G : SimpleGraph V}
    {I₁ I₂ : Finset V} (hI₁ : G.IsIndepSet (I₁ : Set V)) (hI₂ : G.IsIndepSet (I₂ : Set V))
    (hcard : I₁.card = I₂.card)
    (hacyc : (G.induce ((I₁ : Set V) ∪ (I₂ : Set V))).IsAcyclic) :
    TokenJumpReachableWithin G ((I₁ : Set V) ∪ (I₂ : Set V)) I₁ I₂ := by
  classical
  suffices ∀ n : ℕ, ∀ A B : Finset V,
      G.IsIndepSet (A : Set V) → G.IsIndepSet (B : Set V) → A.card = B.card →
      (A \ B).card = n → (G.induce ((A : Set V) ∪ (B : Set V))).IsAcyclic →
      TokenJumpReachableWithin G ((A : Set V) ∪ (B : Set V)) A B from
    this (I₁ \ I₂).card I₁ I₂ hI₁ hI₂ hcard rfl hacyc
  intro n
  induction n with
  | zero =>
    intro A B _ _ hAB hsdiff _
    have hsub : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff)
    rw [Finset.eq_of_subset_of_card_le hsub hAB.ge]
    exact .refl
  | succ m ih =>
    intro A B hA hB hAB hsdiff hK
    have hcardA := Finset.card_sdiff_add_card_inter A B
    have hcardB := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at hcardB
    have hsdiffBA : (B \ A).card = m + 1 := by omega
    let S : Finset V := (A \ B) ∪ (B \ A)
    have hSsub : (S : Set V) ⊆ (A : Set V) ∪ (B : Set V) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · exact Or.inl (Finset.mem_sdiff.mp hz1).1
      · exact Or.inr (Finset.mem_sdiff.mp hz2).1
    have hSacyc : (G.induce (S : Set V)).IsAcyclic := hK.embedding (G.induceHomOfLE hSsub)
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (show 0 < (A \ B).card by omega)
    have : Nonempty (S : Set V) := ⟨⟨a₀, Finset.mem_union_left _ ha₀⟩⟩
    obtain ⟨⟨x, hxS⟩, hdeg⟩ := hSacyc.exists_degree_le_one
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    have hdeg_uniq : ∀ y₁ ∈ S, ∀ y₂ ∈ S, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂ :=
      fun y₁ hy₁ y₂ hy₂ h1 h2 ↦
        congrArg Subtype.val <| Finset.card_le_one.mp hdeg ⟨y₁, hy₁⟩ (by simpa using h1)
          ⟨y₂, hy₂⟩ (by simpa using h2)
    rcases Finset.mem_union.mp hxS with hxA | hxB
    · obtain ⟨B', hadj, hB'sub, hUsub, hB'card, hB'sdiff⟩ :=
        tokenJump_step_of_deg_le_one hB hA hAB.symm hsdiffBA hxA
          (fun y₁ hy₁ y₂ hy₂ ↦ hdeg_uniq y₁ (Finset.mem_union_right _ hy₁) y₂
            (Finset.mem_union_right _ hy₂))
      have hreach' : TokenJumpReachableWithin G ((B' : Set V) ∪ (A : Set V)) B' A :=
        ih B' A hadj.isIndepSet_right hA hB'card hB'sdiff
          (by
            have hK' : (G.induce ((B : Set V) ∪ (A : Set V))).IsAcyclic := by
              rwa [Set.union_comm]
            exact hK'.embedding (G.induceHomOfLE hUsub))
      have hstep : TokenJumpReachableWithin G ((B : Set V) ∪ (A : Set V)) B A :=
        (TokenJumpReachableWithin.single hadj Set.subset_union_left hB'sub).trans
          (hreach'.mono_set hUsub)
      rw [Set.union_comm] at hstep
      exact hstep.symm
    · obtain ⟨A', hadj, hA'sub, hUsub, hA'card, hA'sdiff⟩ :=
        tokenJump_step_of_deg_le_one hA hB hAB hsdiff hxB
          (fun y₁ hy₁ y₂ hy₂ ↦ hdeg_uniq y₁ (Finset.mem_union_left _ hy₁) y₂
            (Finset.mem_union_left _ hy₂))
      have hreach' : TokenJumpReachableWithin G ((A' : Set V) ∪ (B : Set V)) A' B :=
        ih A' B hadj.isIndepSet_right hB hA'card hA'sdiff (hK.embedding (G.induceHomOfLE hUsub))
      exact (TokenJumpReachableWithin.single hadj Set.subset_union_left hA'sub).trans
        (hreach'.mono_set hUsub)

end AcyclicTokenJumping

/-! ### 2. Remark `\label{rem:pathorcycle}` and Remark `\label{rem:CC'}` -/

section PlanarMinorBounds

variable {V : Type*}

private lemma connected_induce_singleton {G : SimpleGraph V} (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨Preconnected.of_subsingleton, ⟨⟨v, Set.mem_singleton v⟩⟩⟩

private lemma connected_induce_star {G : SimpleGraph V} {c : V} {S : Set V}
    (hc : c ∈ S) (hadj : ∀ u ∈ S, u ≠ c → G.Adj c u) : (G.induce S).Connected := by
  have : Nonempty S := ⟨⟨c, hc⟩⟩
  refine Connected.mk fun u v ↦ ?_
  have hreach : ∀ w : S, (G.induce S).Reachable ⟨c, hc⟩ w := fun ⟨w, hw⟩ ↦ by
    by_cases hwc : w = c
    · subst hwc; exact Reachable.refl _
    · exact Adj.reachable (hadj w hw hwc)
  exact (hreach u).symm.trans (hreach v)

private lemma connected_induce_walk_support {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    (G.induce {v : V | v ∈ p.support}).Connected := by
  classical
  have ha : a ∈ {v : V | v ∈ p.support} := p.start_mem_support
  have : Nonempty {v : V | v ∈ p.support} := ⟨⟨a, ha⟩⟩
  refine Connected.mk fun u v ↦ ?_
  have hreach : ∀ w : {v : V | v ∈ p.support},
      (G.induce {v : V | v ∈ p.support}).Reachable ⟨a, ha⟩ w := fun ⟨w, hw⟩ ↦
    ⟨(p.takeUntil w hw).induce _ fun _ hm ↦ p.support_takeUntil_subset_support hw hm⟩
  exact (hreach u).symm.trans (hreach v)

private lemma false_of_planar_K33_branch [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {x y : V} {A : Set V} {w : Fin 3 → V}
    (hA : (G.induce A).Connected) (hxy : x ≠ y) (hxA : x ∉ A) (hyA : y ∉ A)
    (hw_inj : Function.Injective w)
    (hw_disj : ∀ i, w i ≠ x ∧ w i ≠ y ∧ w i ∉ A)
    (hw_adj : ∀ i, G.Adj x (w i) ∧ G.Adj y (w i) ∧ ∃ s ∈ A, G.Adj s (w i)) : False := by
  have hW : G.IsWagnerPlanar := (isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG
  apply hW.not_isMinor_completeBipartiteGraph_fin3
  let M : Fin 3 ⊕ Fin 3 → Set V
    | Sum.inl 0 => {x}
    | Sum.inl 1 => {y}
    | Sum.inl 2 => A
    | Sum.inr j => {w j}
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · fin_cases i
      · exact Set.singleton_nonempty x
      · exact Set.singleton_nonempty y
      · obtain ⟨⟨s, hs⟩⟩ := hA.nonempty; exact ⟨s, hs⟩
    · exact Set.singleton_nonempty (w j)
  · rintro (i | j)
    · fin_cases i
      · exact connected_induce_singleton x
      · exact connected_induce_singleton y
      · exact hA
    · exact connected_induce_singleton (w j)
  · intro u v huv
    rcases u with i | i <;> rcases v with j | j
    · fin_cases i <;> fin_cases j <;> simp only [M]
      all_goals first
        | exact (huv rfl).elim
        | exact Set.disjoint_singleton.mpr hxy
        | exact Set.disjoint_singleton.mpr hxy.symm
        | exact Set.disjoint_singleton_left.mpr hxA
        | exact Set.disjoint_singleton_right.mpr hxA
        | exact Set.disjoint_singleton_left.mpr hyA
        | exact Set.disjoint_singleton_right.mpr hyA
    · fin_cases i <;> simp only [M]
      · exact Set.disjoint_singleton.mpr (hw_disj j).1.symm
      · exact Set.disjoint_singleton.mpr (hw_disj j).2.1.symm
      · exact Set.disjoint_singleton_right.mpr (hw_disj j).2.2
    · fin_cases j <;> simp only [M]
      · exact Set.disjoint_singleton.mpr (hw_disj i).1
      · exact Set.disjoint_singleton.mpr (hw_disj i).2.1
      · exact Set.disjoint_singleton_left.mpr (hw_disj i).2.2
    · exact Set.disjoint_singleton.mpr (hw_inj.ne (fun h ↦ huv (congrArg Sum.inr h)))
  · have hpair : ∀ (i j : Fin 3), ∃ a ∈ M (Sum.inl i), ∃ b ∈ M (Sum.inr j), G.Adj a b := by
      intro i j
      fin_cases i <;> simp only [M]
      · exact ⟨x, Set.mem_singleton x, w j, Set.mem_singleton _, (hw_adj j).1⟩
      · exact ⟨y, Set.mem_singleton y, w j, Set.mem_singleton _, (hw_adj j).2.1⟩
      · obtain ⟨s, hs, hsj⟩ := (hw_adj j).2.2
        exact ⟨s, hs, w j, Set.mem_singleton _, hsj⟩
    rintro (i | i) (j | j) hij
    · simp at hij
    · exact hpair i j
    · obtain ⟨a, ha, b, hb, hab⟩ := hpair j i
      exact ⟨b, hb, a, ha, hab.symm⟩
    · simp at hij

private lemma exists_three_of_three_le_card {s : Finset V} (h : 3 ≤ s.card) :
    ∃ w : Fin 3 → V, Function.Injective w ∧ ∀ i, w i ∈ s := by
  classical
  obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq h
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
  let w : Fin 3 → V | 0 => a | 1 => b | 2 => c
  refine ⟨w, fun i j hij ↦ ?_, fun i ↦ hts (by fin_cases i <;> simp [w])⟩
  fin_cases i <;> fin_cases j <;> simp only [w] at hij ⊢
  all_goals first
    | exact (hab hij).elim
    | exact (hac hij).elim
    | exact (hbc hij).elim
    | exact (hab hij.symm).elim
    | exact (hac hij.symm).elim
    | exact (hbc hij.symm).elim

variable [Fintype V] [DecidableEq V]

/-- **Remark `\label{rem:pathorcycle}` (degree bound):** in a planar graph `G`, every vertex of a
$2$-class `projClass G X Y` has at most `2` neighbors inside `projClass G X Y`. -/
theorem degree_le_two_in_twoClass {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y : Finset V} (hY : Y.card = 2)
    {v : V} (hv : v ∈ projClass G X Y) :
    ((projClass G X Y).filter (G.Adj v)).card ≤ 2 := by
  by_contra hgt
  obtain ⟨x, y, hxy, hYeq⟩ := Finset.card_eq_two.mp hY
  have hYx : x ∈ X := ((mem_projClass_iff.mp hv).2 ▸ xNbr_subset G X v) (hYeq ▸ by simp)
  have hYy : y ∈ X := ((mem_projClass_iff.mp hv).2 ▸ xNbr_subset G X v) (hYeq ▸ by simp)
  obtain ⟨w, hwinj, hwmem⟩ := exists_three_of_three_le_card
    (by omega : 3 ≤ ((projClass G X Y).filter (G.Adj v)).card)
  have hwC : ∀ i, w i ∈ projClass G X Y := fun i ↦ (Finset.mem_filter.mp (hwmem i)).1
  have hwA : ∀ i, G.Adj v (w i) := fun i ↦ (Finset.mem_filter.mp (hwmem i)).2
  exact false_of_planar_K33_branch hG (x := x) (y := y) (A := {v}) (w := w)
    (connected_induce_singleton v) hxy
    (fun h ↦ (mem_projClass_iff.mp hv).1 (Set.mem_singleton_iff.mp h ▸ hYx))
    (fun h ↦ (mem_projClass_iff.mp hv).1 (Set.mem_singleton_iff.mp h ▸ hYy))
    hwinj
    (fun i ↦ ⟨fun h ↦ (mem_projClass_iff.mp (hwC i)).1 (h ▸ hYx),
      fun h ↦ (mem_projClass_iff.mp (hwC i)).1 (h ▸ hYy),
      fun h ↦ G.loopless.irrefl v (Set.mem_singleton_iff.mp h ▸ hwA i)⟩)
    (fun i ↦ ⟨(adj_of_mem_projClass (hwC i) (hYeq ▸ by simp)).symm,
      (adj_of_mem_projClass (hwC i) (hYeq ▸ by simp)).symm,
      v, Set.mem_singleton v, hwA i⟩)

/-- **Remark `\label{rem:pathorcycle}` (proper-subset acyclicity):** in a planar graph `G`, every
strict subset `D ⊂ projClass G X Y` of a $2$-class induces an acyclic subgraph. -/
theorem isAcyclic_induce_of_ssubset_twoClass {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y D : Finset V} (hY : Y.card = 2)
    (hD : D ⊂ projClass G X Y) : (G.induce (D : Set V)).IsAcyclic := by
  have hW : G.IsWagnerPlanar := (isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG
  obtain ⟨u, huC, huD⟩ := Finset.exists_of_ssubset hD
  obtain ⟨x, y, hxy, hYeq⟩ := Finset.card_eq_two.mp hY
  have hxY : x ∈ Y := hYeq ▸ by simp
  have hyY : y ∈ Y := hYeq ▸ by simp
  have hYx : x ∈ X := ((mem_projClass_iff.mp huC).2 ▸ xNbr_subset G X u) hxY
  have hYy : y ∈ X := ((mem_projClass_iff.mp huC).2 ▸ xNbr_subset G X u) hyY
  intro v₀ c hc
  apply hW.not_isMinor_completeGraph_fin5
  let p : G.Walk v₀.1 v₀.1 := c.map (Embedding.induce (D : Set V)).toHom
  have hp : p.IsCycle := (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mpr hc
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hpD : ∀ z ∈ p.support, z ∈ D := by
    intro z hz
    have hsupp : p.support = c.support.map Subtype.val := Walk.support_map _ c
    rw [hsupp] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact w.2
  have hpC : ∀ z ∈ p.support, z ∈ projClass G X Y := fun z hz ↦ hD.subset (hpD z hz)
  let r := (p.take (p.length - 1)).drop 2
  have hlen_t : (p.take (p.length - 1)).length = p.length - 1 := by
    rw [Walk.take_length]
    exact min_eq_left (by omega)
  have hlen_r : r.length = p.length - 1 - 2 := by
    dsimp only [r]
    rw [Walk.drop_length, hlen_t]
  have hr_sub : ∀ z ∈ r.support, z ∈ p.support := fun z hz ↦
    ((Walk.isSubwalk_drop _ 2).trans (Walk.isSubwalk_take p _)).support_subset hz
  have hr_idx : ∀ z ∈ r.support, ∃ k : ℕ, 2 ≤ k ∧ k ≤ p.length - 1 ∧ p.getVert k = z := by
    intro z hz
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    refine ⟨2 + j, by omega, by omega, ?_⟩
    dsimp only [r]
    rw [Walk.drop_getVert, Walk.take_getVert, min_eq_right (by omega)]
  have hp2_r : p.getVert 2 ∈ r.support := by
    have hmem := r.getVert_mem_support 0
    have h0 : r.getVert 0 = p.getVert 2 := by
      dsimp only [r]
      rw [Walk.drop_getVert, Walk.take_getVert, add_zero, min_eq_right (by omega)]
    rwa [h0] at hmem
  have hpL_r : p.getVert (p.length - 1) ∈ r.support := by
    have hmem := r.getVert_mem_support r.length
    have hlast : r.getVert r.length = p.getVert (p.length - 1) := by
      rw [hlen_r]
      dsimp only [r]
      rw [Walk.drop_getVert, Walk.take_getVert,
        show 2 + (p.length - 1 - 2) = p.length - 1 by omega, min_eq_right (by omega)]
    rwa [hlast] at hmem
  have hne01 : p.getVert 0 ≠ p.getVert 1 := fun h ↦ by
    have := hp.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) h
    omega
  have hnot_r : ∀ i ≤ 1, p.getVert i ∉ {z | z ∈ r.support} := fun i hi hm ↦ by
    obtain ⟨k, hk2, hkL, heq⟩ := hr_idx _ hm
    have := hp.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) heq
    omega
  have hdisj_xu : ∀ z ∈ p.support, z ≠ x ∧ z ≠ u := fun z hz ↦
    ⟨fun h ↦ (mem_projClass_iff.mp (hpC z hz)).1 (h ▸ hYx), fun h ↦ huD (h ▸ hpD z hz)⟩
  have hdisj_y : ∀ z ∈ p.support, z ≠ y := fun z hz h ↦
    (mem_projClass_iff.mp (hpC z hz)).1 (h ▸ hYy)
  let B : Fin 5 → Set V
    | 0 => {x, u}
    | 1 => {y}
    | 2 => {p.getVert 0}
    | 3 => {p.getVert 1}
    | 4 => {z | z ∈ r.support}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨x, Set.mem_insert x {u}⟩
    · exact Set.singleton_nonempty y
    · exact Set.singleton_nonempty _
    · exact Set.singleton_nonempty _
    · exact ⟨p.getVert 2, hp2_r⟩
  · intro i; fin_cases i
    · exact connected_induce_star (c := x) (Set.mem_insert x {u}) fun z hz hzx ↦ by
        rcases hz with rfl | rfl
        · exact (hzx rfl).elim
        · exact (adj_of_mem_projClass huC hxY).symm
    · exact connected_induce_singleton y
    · exact connected_induce_singleton _
    · exact connected_induce_singleton _
    · exact connected_induce_walk_support r
  · have hxu_disj_p : ∀ {S : Set V}, (∀ z ∈ S, z ∈ p.support) → Disjoint ({x, u} : Set V) S :=
      fun hS ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
        rcases hz1 with rfl | rfl
        · exact (hdisj_xu _ (hS _ hz2)).1 rfl
        · exact (hdisj_xu _ (hS _ hz2)).2 rfl
    have hy_disj_p : ∀ {S : Set V}, (∀ z ∈ S, z ∈ p.support) → Disjoint ({y} : Set V) S :=
      fun hS ↦ Set.disjoint_singleton_left.mpr fun hm ↦ hdisj_y _ (hS _ hm) rfl
    have h01_disj : Disjoint ({x, u} : Set V) {y} :=
      Set.disjoint_singleton_right.mpr fun hm ↦ by
        rcases hm with h | h
        · exact hxy h.symm
        · exact (mem_projClass_iff.mp huC).1 (h ▸ hYy)
    have hsub0 : ∀ z ∈ ({p.getVert 0} : Set V), z ∈ p.support :=
      fun _ h ↦ h ▸ p.getVert_mem_support 0
    have hsub1 : ∀ z ∈ ({p.getVert 1} : Set V), z ∈ p.support :=
      fun _ h ↦ h ▸ p.getVert_mem_support 1
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [B]
    all_goals first
      | exact (hij rfl).elim
      | exact h01_disj | exact h01_disj.symm
      | exact hxu_disj_p hsub0 | exact (hxu_disj_p hsub0).symm
      | exact hxu_disj_p hsub1 | exact (hxu_disj_p hsub1).symm
      | exact hxu_disj_p hr_sub | exact (hxu_disj_p hr_sub).symm
      | exact hy_disj_p hsub0 | exact (hy_disj_p hsub0).symm
      | exact hy_disj_p hsub1 | exact (hy_disj_p hsub1).symm
      | exact hy_disj_p hr_sub | exact (hy_disj_p hr_sub).symm
      | exact Set.disjoint_singleton.mpr hne01
      | exact Set.disjoint_singleton.mpr hne01.symm
      | exact Set.disjoint_singleton_left.mpr (hnot_r 0 (by omega))
      | exact Set.disjoint_singleton_right.mpr (hnot_r 0 (by omega))
      | exact Set.disjoint_singleton_left.mpr (hnot_r 1 (by omega))
      | exact Set.disjoint_singleton_right.mpr (hnot_r 1 (by omega))
  · have hadj_lt : ∀ i j : Fin 5, i < j → ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact (absurd hij (by decide))
        | simp only [B]
      · exact ⟨u, Set.mem_insert_of_mem x rfl, y, Set.mem_singleton y,
          adj_of_mem_projClass huC hyY⟩
      · exact ⟨x, Set.mem_insert x {u}, p.getVert 0, Set.mem_singleton _,
          (adj_of_mem_projClass (hpC _ (p.getVert_mem_support 0)) hxY).symm⟩
      · exact ⟨x, Set.mem_insert x {u}, p.getVert 1, Set.mem_singleton _,
          (adj_of_mem_projClass (hpC _ (p.getVert_mem_support 1)) hxY).symm⟩
      · exact ⟨x, Set.mem_insert x {u}, p.getVert 2, hp2_r,
          (adj_of_mem_projClass (hpC _ (p.getVert_mem_support 2)) hxY).symm⟩
      · exact ⟨y, Set.mem_singleton y, p.getVert 0, Set.mem_singleton _,
          (adj_of_mem_projClass (hpC _ (p.getVert_mem_support 0)) hyY).symm⟩
      · exact ⟨y, Set.mem_singleton y, p.getVert 1, Set.mem_singleton _,
          (adj_of_mem_projClass (hpC _ (p.getVert_mem_support 1)) hyY).symm⟩
      · exact ⟨y, Set.mem_singleton y, p.getVert 2, hp2_r,
          (adj_of_mem_projClass (hpC _ (p.getVert_mem_support 2)) hyY).symm⟩
      · exact ⟨p.getVert 0, Set.mem_singleton _, p.getVert 1, Set.mem_singleton _,
          p.adj_getVert_succ (by omega)⟩
      · exact ⟨p.getVert 0, Set.mem_singleton _, p.getVert (p.length - 1), hpL_r, by
          have hstep := p.adj_getVert_succ (show p.length - 1 < p.length by omega)
          rw [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at hstep
          rw [Walk.getVert_zero]
          exact hstep.symm⟩
      · exact ⟨p.getVert 1, Set.mem_singleton _, p.getVert 2, hp2_r,
          p.adj_getVert_succ (by omega)⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hadj_lt i j hlt
    · obtain ⟨a, ha, b, hb, hab⟩ := hadj_lt j i hgt
      exact ⟨b, hb, a, ha, hab.symm⟩

/-- **Remark `\label{rem:pathorcycle}` (full dichotomy):** for any $2$-class `C = projClass G X Y`
in a planar graph `G`, either `G[C]` is acyclic with maximum degree at most `2` (a disjoint union
of paths), or `G[C]` is connected, `2`-regular, and admits a spanning cycle. -/
theorem twoClass_isAcyclic_or_spanning_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y : Finset V} (hY : Y.card = 2) :
    ((G.induce ((projClass G X Y : Finset V) : Set V)).IsAcyclic ∧
        ∀ v ∈ projClass G X Y, ((projClass G X Y).filter (G.Adj v)).card ≤ 2) ∨
      ((G.induce ((projClass G X Y : Finset V) : Set V)).Connected ∧
        (∀ v ∈ projClass G X Y, ((projClass G X Y).filter (G.Adj v)).card = 2) ∧
        ∃ (v₀ : (projClass G X Y : Set V))
          (c : (G.induce ((projClass G X Y : Finset V) : Set V)).Walk v₀ v₀),
          c.IsCycle ∧ ∀ w : (projClass G X Y : Set V), w ∈ c.support) := by
  by_cases hacyc : (G.induce ((projClass G X Y : Finset V) : Set V)).IsAcyclic
  · exact Or.inl ⟨hacyc, fun v hv ↦ degree_le_two_in_twoClass hG hY hv⟩
  · right
    rw [IsAcyclic] at hacyc
    push Not at hacyc
    obtain ⟨v₀, c, hc⟩ := hacyc
    have hspan : ∀ w : (projClass G X Y : Set V), w ∈ c.support := by
      intro w
      by_contra hw
      let D : Finset V := (projClass G X Y).erase w.1
      have hDsub : D ⊂ projClass G X Y := Finset.erase_ssubset w.2
      have hDacyc := isAcyclic_induce_of_ssubset_twoClass hG hY hDsub
      have hmemD : ∀ z ∈ c.support, z.1 ∈ D := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hw (Subtype.ext heq ▸ hz), z.2⟩
      let cD : (G.induce (D : Set V)).Walk ⟨v₀.1, hmemD v₀ c.start_mem_support⟩
          ⟨v₀.1, hmemD v₀ c.start_mem_support⟩ :=
        (c.map (Embedding.induce ((projClass G X Y : Finset V) : Set V)).toHom).induce (D : Set V)
          (fun z hz ↦ by
            rw [Walk.support_map] at hz
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
            exact hmemD t ht)
      have hcD : cD.IsCycle := by
        have hmap : (cD.map (Embedding.induce (D : Set V)).toHom).IsCycle := by
          have heq : cD.map (Embedding.induce (D : Set V)).toHom =
              c.map (Embedding.induce ((projClass G X Y : Finset V) : Set V)).toHom :=
            Walk.map_induce _ _
          rw [heq]
          exact (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mpr hc
        exact hmap.of_map
      exact hDacyc cD hcD
    have hconn : (G.induce ((projClass G X Y : Finset V) : Set V)).Connected := by
      have : Nonempty (projClass G X Y : Set V) := ⟨v₀⟩
      refine Connected.mk fun u v ↦ ?_
      have hreach : ∀ w : (projClass G X Y : Set V),
          (G.induce ((projClass G X Y : Finset V) : Set V)).Reachable v₀ w := fun w ↦
        ⟨c.takeUntil w (hspan w)⟩
      exact (hreach u).symm.trans (hreach v)
    have hdeg2 : ∀ v ∈ projClass G X Y, ((projClass G X Y).filter (G.Adj v)).card = 2 := by
      intro v hv
      have hle := degree_le_two_in_twoClass hG hY hv
      let c' := c.rotate ⟨v, hv⟩ (hspan ⟨v, hv⟩)
      have hc' : c'.IsCycle := hc.rotate (hspan ⟨v, hv⟩)
      have hpair_sub : ({c'.snd.1, c'.penultimate.1} : Finset V) ⊆
          (projClass G X Y).filter (G.Adj v) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨c'.snd.2, c'.adj_snd hc'.not_nil⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨c'.penultimate.2, (c'.adj_penultimate hc'.not_nil).symm⟩
      have hne : c'.snd.1 ≠ c'.penultimate.1 := fun h ↦ hc'.snd_ne_penultimate (Subtype.ext h)
      have hge : 2 ≤ ((projClass G X Y).filter (G.Adj v)).card := by
        calc 2 = ({c'.snd.1, c'.penultimate.1} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ ((projClass G X Y).filter (G.Adj v)).card := Finset.card_le_card hpair_sub
      omega
    exact ⟨hconn, hdeg2, v₀, c, hc, hspan⟩

/-- Every $2$-class `C` in a planar graph contains an independent set `I ⊆ C` with
`|C| ≤ 2 * |I| + 1` (i.e. `|I| ≥ ⌊|C| / 2⌋`). -/
theorem exists_isIndepSet_twoClass_two_mul_card_add_one_ge {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTopologicallyPlanar) {X Y : Finset V} (hY : Y.card = 2) :
    ∃ I ⊆ projClass G X Y,
      G.IsIndepSet (I : Set V) ∧ (projClass G X Y).card ≤ 2 * I.card + 1 := by
  by_cases hempty : (projClass G X Y).Nonempty
  · obtain ⟨v, hv⟩ := hempty
    let D : Finset V := (projClass G X Y).erase v
    have hDacyc : (G.induce (D : Set V)).IsAcyclic :=
      isAcyclic_induce_of_ssubset_twoClass hG hY (Finset.erase_ssubset hv)
    obtain ⟨I', hI'ind, hI'card⟩ := exists_isIndepSet_two_mul_card_ge_of_isAcyclic hDacyc
    let I : Finset V := I'.map (Function.Embedding.subtype (· ∈ (D : Set V)))
    refine ⟨I, fun x hx ↦ ?_, fun x hx y hy hne hadj ↦ ?_, ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_of_mem_erase u.2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hI'ind ha hb (fun h ↦ hne (congrArg Subtype.val h)) hadj
    · have hcardD : Fintype.card (D : Set V) = D.card := Fintype.card_coe D
      rw [hcardD, Finset.card_erase_of_mem hv] at hI'card
      have hpos : 1 ≤ (projClass G X Y).card := Finset.card_pos.mpr ⟨v, hv⟩
      have hIcard : I.card = I'.card := Finset.card_map _
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact ⟨∅, Finset.empty_subset _, by simp, by simp [hempty]⟩

/-- Every strict subset `D ⊂ C` of a $2$-class in a planar graph contains an independent set
`I ⊆ D` with `|D| ≤ 2 * |I|` (i.e. `|I| ≥ ⌈|D| / 2⌉`). -/
theorem exists_isIndepSet_ssubset_twoClass_two_mul_card_ge {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTopologicallyPlanar) {X Y D : Finset V} (hY : Y.card = 2)
    (hD : D ⊂ projClass G X Y) :
    ∃ I ⊆ D, G.IsIndepSet (I : Set V) ∧ D.card ≤ 2 * I.card := by
  have hDacyc : (G.induce (D : Set V)).IsAcyclic := isAcyclic_induce_of_ssubset_twoClass hG hY hD
  obtain ⟨I', hI'ind, hI'card⟩ := exists_isIndepSet_two_mul_card_ge_of_isAcyclic hDacyc
  let I : Finset V := I'.map (Function.Embedding.subtype (· ∈ (D : Set V)))
  refine ⟨I, fun x hx ↦ ?_, fun x hx y hy hne hadj ↦ ?_, ?_⟩
  · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hI'ind ha hb (fun h ↦ hne (congrArg Subtype.val h)) hadj
  · have hcardD : Fintype.card (D : Set V) = D.card := Fintype.card_coe D
    rw [hcardD] at hI'card
    simpa [I] using hI'card

/-- Any two equicardinal independent sets `I₁, I₂` inside a $2$-class `C` of a planar graph with
`|I₁| + |I₂| < |C|` are token-jump reachable within `C`. -/
theorem tokenJumpReachableWithin_twoClass_of_card_add_lt {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTopologicallyPlanar) {X Y I₁ I₂ : Finset V} (hY : Y.card = 2)
    (hI₁sub : I₁ ⊆ projClass G X Y) (hI₂sub : I₂ ⊆ projClass G X Y)
    (hI₁ : G.IsIndepSet (I₁ : Set V)) (hI₂ : G.IsIndepSet (I₂ : Set V))
    (hcard : I₁.card = I₂.card) (hlt : I₁.card + I₂.card < (projClass G X Y).card) :
    TokenJumpReachableWithin G ((projClass G X Y : Finset V) : Set V) I₁ I₂ := by
  have hUsub : I₁ ∪ I₂ ⊆ projClass G X Y := Finset.union_subset hI₁sub hI₂sub
  have hUssub : I₁ ∪ I₂ ⊂ projClass G X Y :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hUsub, fun heq ↦ by
      have := Finset.card_union_le I₁ I₂
      rw [heq] at this; omega⟩
  have hacyc : (G.induce ((I₁ : Set V) ∪ (I₂ : Set V))).IsAcyclic := by
    rw [← Finset.coe_union]
    exact isAcyclic_induce_of_ssubset_twoClass hG hY hUssub
  exact (tokenJumpReachableWithin_of_isAcyclic_induce hI₁ hI₂ hcard hacyc).mono_set
    (Finset.coe_union I₁ I₂ ▸ Finset.coe_subset.mpr hUsub)

/-- General $K_{3,3}$-minor bound for Remark `\label{rem:CC'}`: any connected vertex subset `S`
disjoint from `projClass G X Y ∪ Y` has at most `2` neighbors in `projClass G X Y`. -/
theorem card_nbrs_in_twoClass_of_connected_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y S : Finset V} (hY : Y.card = 2)
    (hdisjC : Disjoint S (projClass G X Y)) (hdisjY : Disjoint S Y)
    (hconn : (G.induce (S : Set V)).Connected) :
    ((projClass G X Y).filter (fun v ↦ ∃ s ∈ S, G.Adj s v)).card ≤ 2 := by
  by_contra hgt
  obtain ⟨w, hwinj, hwmem⟩ := exists_three_of_three_le_card
    (by omega : 3 ≤ ((projClass G X Y).filter (fun v ↦ ∃ s ∈ S, G.Adj s v)).card)
  have hwC : ∀ i, w i ∈ projClass G X Y := fun i ↦ (Finset.mem_filter.mp (hwmem i)).1
  have hwS : ∀ i, ∃ s ∈ (S : Set V), G.Adj s (w i) := fun i ↦
    (Finset.mem_filter.mp (hwmem i)).2
  obtain ⟨x, y, hxy, hYeq⟩ := Finset.card_eq_two.mp hY
  have hxY : x ∈ Y := hYeq ▸ by simp
  have hyY : y ∈ Y := hYeq ▸ by simp
  have hYx : x ∈ X := ((mem_projClass_iff.mp (hwC 0)).2 ▸ xNbr_subset G X (w 0)) hxY
  have hYy : y ∈ X := ((mem_projClass_iff.mp (hwC 0)).2 ▸ xNbr_subset G X (w 0)) hyY
  exact false_of_planar_K33_branch hG (x := x) (y := y) (A := (S : Set V)) (w := w)
    hconn hxy
    (fun hxS ↦ Finset.disjoint_left.mp hdisjY hxS hxY)
    (fun hyS ↦ Finset.disjoint_left.mp hdisjY hyS hyY)
    hwinj
    (fun i ↦ ⟨fun h ↦ (mem_projClass_iff.mp (hwC i)).1 (h ▸ hYx),
      fun h ↦ (mem_projClass_iff.mp (hwC i)).1 (h ▸ hYy),
      fun hwSi ↦ Finset.disjoint_left.mp hdisjC hwSi (hwC i)⟩)
    (fun i ↦ ⟨(adj_of_mem_projClass (hwC i) hxY).symm,
      (adj_of_mem_projClass (hwC i) hyY).symm, hwS i⟩)

/-- **Remark `\label{rem:CC'}`(b):** for any $2$-class `C = projClass G X Y` and any key vertex
`z ∈ X \ Y`, the union of all projection classes incident to `z` (equivalently all vertices in
`V \ X` adjacent to `z`) has at most `2` neighbors in `C`. -/
theorem rem_CC'_b {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y : Finset V} (hY : Y.card = 2)
    {z : V} (hzX : z ∈ X) (hzY : z ∉ Y) :
    ((projClass G X Y).filter
      (fun v ↦ ∃ w ∈ (Finset.univ \ X).filter (G.Adj z), G.Adj w v)).card ≤ 2 := by
  by_cases hCne : (projClass G X Y).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hCne
    have hYsub : Y ⊆ X := (mem_projClass_iff.mp hv₀).2 ▸ xNbr_subset G X v₀
    let T : Finset V := (Finset.univ \ X).filter (G.Adj z)
    let S : Finset V := insert z T
    have hdisjC : Disjoint S (projClass G X Y) := by
      rw [Finset.disjoint_left]
      intro u huS huC
      rcases Finset.mem_insert.mp huS with rfl | huT
      · exact (mem_projClass_iff.mp huC).1 hzX
      · have hzu : G.Adj z u := (Finset.mem_filter.mp huT).2
        exact hzY ((adj_iff_mem_of_mem_projClass huC hzX).mp hzu.symm)
    have hdisjY : Disjoint S Y := by
      rw [Finset.disjoint_left]
      intro u huS huY
      rcases Finset.mem_insert.mp huS with rfl | huT
      · exact hzY huY
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp huT).1).2 (hYsub huY)
    have hconn : (G.induce (S : Set V)).Connected :=
      connected_induce_star (c := z) (Finset.mem_insert_self z T) fun u hu hne ↦ by
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact (hne rfl).elim
        · exact (Finset.mem_filter.mp huT).2
    refine (Finset.card_le_card (t := (projClass G X Y).filter (fun v ↦ ∃ s ∈ S, G.Adj s v))
        ?_).trans (card_nbrs_in_twoClass_of_connected_le_two hG hY hdisjC hdisjY hconn)
    intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    rcases hv with ⟨hvC, w, hwT, hwv⟩
    exact ⟨hvC, w, Finset.mem_insert_of_mem (Finset.mem_filter.mpr hwT), hwv⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hCne
    simp [hCne]

/-- **Remark `\label{rem:CC'}`(a) (cardinality bound):** for any two distinct $2$-classes
`C = projClass G X Y` and `C' = projClass G X Y'` (`Y ≠ Y'`), `C` has at most `2` neighbors in
`C'`. -/
theorem rem_CC'_a_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y Y' : Finset V}
    (hY : Y.card = 2) (hY' : Y'.card = 2) (hne : Y ≠ Y') :
    ((projClass G X Y').filter (fun v ↦ ∃ u ∈ projClass G X Y, G.Adj u v)).card ≤ 2 := by
  by_cases hCne : (projClass G X Y).Nonempty
  · by_cases hC'ne : (projClass G X Y').Nonempty
    · obtain ⟨v₀, hv₀⟩ := hCne
      obtain ⟨v₀', hv₀'⟩ := hC'ne
      have hYsub : Y ⊆ X := (mem_projClass_iff.mp hv₀).2 ▸ xNbr_subset G X v₀
      have hY'sub : Y' ⊆ X := (mem_projClass_iff.mp hv₀').2 ▸ xNbr_subset G X v₀'
      have hnsub : ¬ Y ⊆ Y' := fun h ↦ hne (Finset.eq_of_subset_of_card_le h (by omega))
      obtain ⟨x, hxY, hxY'⟩ := Finset.not_subset.mp hnsub
      let S : Finset V := insert x (projClass G X Y)
      have hdisjC' : Disjoint S (projClass G X Y') := by
        rw [Finset.disjoint_left]
        intro w hwS hwC'
        rcases Finset.mem_insert.mp hwS with rfl | hwC
        · exact (mem_projClass_iff.mp hwC').1 (hYsub hxY)
        · exact Finset.disjoint_left.mp (disjoint_projClass hne) hwC hwC'
      have hdisjY' : Disjoint S Y' := by
        rw [Finset.disjoint_left]
        intro w hwS hwY'
        rcases Finset.mem_insert.mp hwS with rfl | hwC
        · exact hxY' hwY'
        · exact (mem_projClass_iff.mp hwC).1 (hY'sub hwY')
      have hconn : (G.induce (S : Set V)).Connected :=
        connected_induce_star (c := x) (Finset.mem_insert_self x _) fun w hw hne' ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hwC
          · exact (hne' rfl).elim
          · exact (adj_of_mem_projClass hwC hxY).symm
      have hsub : (projClass G X Y').filter (fun v ↦ ∃ u ∈ projClass G X Y, G.Adj u v) ⊆
          (projClass G X Y').filter (fun v ↦ ∃ s ∈ S, G.Adj s v) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvC', u, huC, huv⟩
        exact Finset.mem_filter.mpr ⟨hvC', u, Finset.mem_insert_of_mem huC, huv⟩
      exact (Finset.card_le_card hsub).trans
        (card_nbrs_in_twoClass_of_connected_le_two hG hY' hdisjC' hdisjY' hconn)
    · rw [Finset.not_nonempty_iff_eq_empty] at hC'ne; simp [hC'ne]
  · rw [Finset.not_nonempty_iff_eq_empty] at hCne; simp [hCne]

private lemma deg_in_twoClass_le_one_of_two_nbrs_nonadj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y Y' : Finset V}
    (hY : Y.card = 2) (hY' : Y'.card = 2) (hne : Y ≠ Y')
    {u v : V} (hu : u ∈ projClass G X Y') (hv : v ∈ projClass G X Y') (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v)
    (huN : ∃ a ∈ projClass G X Y, G.Adj a u) (hvN : ∃ b ∈ projClass G X Y, G.Adj b v) :
    ((projClass G X Y').filter (G.Adj u)).card ≤ 1 := by
  by_contra hgt
  obtain ⟨s, hs, hs2⟩ := Finset.exists_subset_card_eq
    (by omega : 2 ≤ ((projClass G X Y').filter (G.Adj u)).card)
  obtain ⟨w₁, w₂, hw₁₂, rfl⟩ := Finset.card_eq_two.mp hs2
  have hw₁ : w₁ ∈ (projClass G X Y').filter (G.Adj u) := hs (by simp)
  have hw₂ : w₂ ∈ (projClass G X Y').filter (G.Adj u) := hs (by simp)
  have hw₁C' : w₁ ∈ projClass G X Y' := (Finset.mem_filter.mp hw₁).1
  have hw₂C' : w₂ ∈ projClass G X Y' := (Finset.mem_filter.mp hw₂).1
  have huw₁ : G.Adj u w₁ := (Finset.mem_filter.mp hw₁).2
  have huw₂ : G.Adj u w₂ := (Finset.mem_filter.mp hw₂).2
  have hw₁v : w₁ ≠ v := fun h ↦ hnadj (h ▸ huw₁)
  have hw₂v : w₂ ≠ v := fun h ↦ hnadj (h ▸ huw₂)
  obtain ⟨a, haC, hau⟩ := huN
  obtain ⟨b, hbC, hbv⟩ := hvN
  have hYsub : Y ⊆ X := (mem_projClass_iff.mp haC).2 ▸ xNbr_subset G X a
  have hY'sub : Y' ⊆ X := (mem_projClass_iff.mp hu).2 ▸ xNbr_subset G X u
  have hnsub : ¬ Y ⊆ Y' := fun h ↦ hne (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨x, hxY, hxY'⟩ := Finset.not_subset.mp hnsub
  obtain ⟨x', y', hx'y', hY'eq⟩ := Finset.card_eq_two.mp hY'
  have hx'Y' : x' ∈ Y' := hY'eq ▸ by simp
  have hy'Y' : y' ∈ Y' := hY'eq ▸ by simp
  let A : Set V := insert u (insert x (projClass G X Y : Set V))
  have hAconn : (G.induce A).Connected := by
    have hxA : x ∈ A := Or.inr (Or.inl rfl)
    have : Nonempty A := ⟨⟨x, hxA⟩⟩
    refine Connected.mk fun p q ↦ ?_
    have hreach : ∀ t : A, (G.induce A).Reachable ⟨x, hxA⟩ t := fun ⟨t, ht⟩ ↦ by
      rcases ht with ht1 | ht2 | htC
      · subst t
        have hxa : (G.induce A).Adj ⟨x, hxA⟩ ⟨a, Or.inr (Or.inr haC)⟩ :=
          (adj_of_mem_projClass haC hxY).symm
        have hau' : (G.induce A).Adj ⟨a, Or.inr (Or.inr haC)⟩ ⟨u, Or.inl rfl⟩ := hau
        exact hxa.reachable.trans hau'.reachable
      · subst t
        exact Reachable.refl _
      · exact Adj.reachable (adj_of_mem_projClass htC hxY).symm
    exact (hreach p).symm.trans (hreach q)
  let w : Fin 3 → V | 0 => w₁ | 1 => w₂ | 2 => v
  have hwinj : Function.Injective w := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [w] at hij ⊢
    all_goals first
      | exact (hw₁₂ hij).elim
      | exact (hw₁₂ hij.symm).elim
      | exact (hw₁v hij).elim
      | exact (hw₁v hij.symm).elim
      | exact (hw₂v hij).elim
      | exact (hw₂v hij.symm).elim
  have hnotA_X : ∀ q ∈ Y', q ∉ A := fun q hq hqA ↦ by
    rcases hqA with rfl | rfl | hqC
    · exact (mem_projClass_iff.mp hu).1 (hY'sub hq)
    · exact hxY' hq
    · exact (mem_projClass_iff.mp hqC).1 (hY'sub hq)
  have hwC' : ∀ i, w i ∈ projClass G X Y' := fun i ↦ by fin_cases i <;> assumption
  have hw_neu : ∀ i, w i ≠ u := fun i h ↦ by
    fin_cases i
    · exact G.loopless.irrefl u (h ▸ huw₁)
    · exact G.loopless.irrefl u (h ▸ huw₂)
    · exact huv h.symm
  exact false_of_planar_K33_branch hG (x := x') (y := y') (A := A) (w := w)
    hAconn hx'y' (hnotA_X x' hx'Y') (hnotA_X y' hy'Y') hwinj
    (fun i ↦ ⟨fun h ↦ (mem_projClass_iff.mp (hwC' i)).1 (h ▸ hY'sub hx'Y'),
      fun h ↦ (mem_projClass_iff.mp (hwC' i)).1 (h ▸ hY'sub hy'Y'),
      fun h ↦ by
        rcases h with h1 | h2 | h3
        · exact hw_neu i h1
        · exact (mem_projClass_iff.mp (hwC' i)).1 (h2 ▸ hYsub hxY)
        · exact Finset.disjoint_left.mp (disjoint_projClass hne) h3 (hwC' i)⟩)
    (fun i ↦ ⟨(adj_of_mem_projClass (hwC' i) hx'Y').symm,
      (adj_of_mem_projClass (hwC' i) hy'Y').symm, by
        fin_cases i
        · exact ⟨u, Or.inl rfl, huw₁⟩
        · exact ⟨u, Or.inl rfl, huw₂⟩
        · exact ⟨b, Or.inr (Or.inr hbC), hbv⟩⟩)

/-- **Remark `\label{rem:CC'}`(a):** if `C = projClass G X Y` and `C' = projClass G X Y'` are
distinct $2$-classes in a planar graph `G` and `u, v ∈ C'` are two distinct neighbors of `C` in
`C'`, then either `G.Adj u v` (consecutive on a path or cycle of `G[C']`) or both `u` and `v` have
degree at most `1` in `G[C']` (endpoints of one or two paths of `G[C']`). -/
theorem rem_CC'_a {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y Y' : Finset V}
    (hY : Y.card = 2) (hY' : Y'.card = 2) (hne : Y ≠ Y')
    {u v : V} (hu : u ∈ projClass G X Y') (hv : v ∈ projClass G X Y') (huv : u ≠ v)
    (huN : ∃ a ∈ projClass G X Y, G.Adj a u) (hvN : ∃ b ∈ projClass G X Y, G.Adj b v) :
    G.Adj u v ∨
      (((projClass G X Y').filter (G.Adj u)).card ≤ 1 ∧
        ((projClass G X Y').filter (G.Adj v)).card ≤ 1) := by
  by_cases hadj : G.Adj u v
  · exact Or.inl hadj
  · exact Or.inr
      ⟨deg_in_twoClass_le_one_of_two_nbrs_nonadj hG hY hY' hne hu hv huv hadj huN hvN,
       deg_in_twoClass_le_one_of_two_nbrs_nonadj hG hY hY' hne hv hu huv.symm
         (fun h ↦ hadj h.symm) hvN huN⟩

end PlanarMinorBounds

/-! ### 3. Topological Face-Boundary Engine and Deletion Lemmas -/

section TopologicalSeparation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The $K_{2, |C|}$-skeleton trace of the $2$-class `projClass G X Y` in a topological planar
drawing `(ν, γ)` of `G`: the placed key vertices `ν '' Y` together with the closed arcs of all
edges between `projClass G X Y` and `Y`. -/
def twoClassTrace (G : SimpleGraph V) [DecidableRel G.Adj] (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (X Y : Finset V) : Set ℂ :=
  (ν '' (Y : Set V)) ∪
    ⋃ (v : V) (_ : v ∈ projClass G X Y) (y : V) (_ : y ∈ Y) (h : G.Adj v y), Set.range (γ h)

/-- Explicit unfolding of `twoClassTrace`. -/
theorem twoClassTrace_def (G : SimpleGraph V) [DecidableRel G.Adj] (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (X Y : Finset V) :
    twoClassTrace G ν γ X Y =
      (ν '' (Y : Set V)) ∪
        ⋃ (v : V) (_ : v ∈ projClass G X Y) (y : V) (_ : y ∈ Y) (h : G.Adj v y),
          Set.range (γ h) := by rfl

/-- Membership characterization of `twoClassTrace`. -/
theorem mem_twoClassTrace_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {X Y : Finset V} {z : ℂ} :
    z ∈ twoClassTrace G ν γ X Y ↔
      (∃ y ∈ Y, ν y = z) ∨
        ∃ (v : V) (_ : v ∈ projClass G X Y) (y : V) (_ : y ∈ Y) (h : G.Adj v y),
          z ∈ Set.range (γ h) := by
  simp only [twoClassTrace_def, Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_iUnion,
    exists_prop]

private lemma isClosed_twoClassTrace {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (X Y : Finset V) :
    IsClosed (twoClassTrace G ν γ X Y) := by
  have hcpt : IsCompact (twoClassTrace G ν γ X Y) := by
    refine ((Set.toFinite (Y : Set V)).image ν).isCompact.union ?_
    refine isCompact_iUnion fun v ↦ isCompact_iUnion fun _ ↦ isCompact_iUnion fun y ↦
      isCompact_iUnion fun _ ↦ isCompact_iUnion fun h ↦ ?_
    exact isCompact_range (γ h).continuous
  exact hcpt.isClosed

private lemma twoClassTrace_subset_planarDrawingSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (X Y : Finset V) :
    twoClassTrace G ν γ X Y ⊆ planarDrawingSet G ν γ := by
  intro z hz
  rw [mem_twoClassTrace_iff] at hz
  rw [mem_planarDrawingSet_iff]
  rcases hz with ⟨y, _, rfl⟩ | ⟨v, _, y, _, h, hz⟩
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨v, y, h, hz⟩

private lemma vertex_mem_twoClassTrace_of_mem_projClass {G : SimpleGraph V} [DecidableRel G.Adj]
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {X Y : Finset V} (hYne : Y.Nonempty) {v : V} (hv : v ∈ projClass G X Y) :
    ν v ∈ twoClassTrace G ν γ X Y := by
  obtain ⟨y, hy⟩ := hYne
  exact mem_twoClassTrace_iff.mpr
    (Or.inr ⟨v, hv, y, hy, adj_of_mem_projClass hv hy, (γ _).source_mem_range⟩)

private lemma vertex_notMem_twoClassTrace {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {X Y : Finset V} {w : V} (hwC : w ∉ projClass G X Y) (hwY : w ∉ Y) :
    ν w ∉ twoClassTrace G ν γ X Y := by
  intro hmem
  rcases mem_twoClassTrace_iff.mp hmem with ⟨y, hy, heq⟩ | ⟨v, hv, y, hy, hvy, hrange⟩
  · exact hwY (hD.injective_vertex heq ▸ hy)
  · exact hD.vertex_notMem_range (w := w) hvy (fun h ↦ hwC (h ▸ hv)) (fun h ↦ hwY (h ▸ hy)) hrange

private lemma twoClassTrace_inter_subset {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {X Y₁ Y₂ : Finset V} (hY₁sub : Y₁ ⊆ X) (hY₂sub : Y₂ ⊆ X) (hne : Y₁ ≠ Y₂) :
    twoClassTrace G ν γ X Y₁ ∩ twoClassTrace G ν γ X Y₂ ⊆
      ν '' ((Y₁ ∩ Y₂ : Finset V) : Set V) := by
  rintro z ⟨hz₁, hz₂⟩
  have hmem_pair : ∀ {a : V}, a ∈ Y₁ → a ∈ Y₂ → ν a ∈ ν '' ((Y₁ ∩ Y₂ : Finset V) : Set V) :=
    fun {a} ha1 ha2 ↦ ⟨a, Finset.mem_inter.mpr ⟨ha1, ha2⟩, rfl⟩
  rcases mem_twoClassTrace_iff.mp hz₁ with ⟨y₁, hy₁, rfl⟩ | ⟨v₁, hv₁, y₁, hy₁, h₁, hz₁⟩
  · rcases mem_twoClassTrace_iff.mp hz₂ with ⟨y₂, hy₂, heq⟩ | ⟨v₂, hv₂, y₂, hy₂, h₂, hz₂⟩
    · exact hmem_pair hy₁ (hD.injective_vertex heq ▸ hy₂)
    · by_cases h12 : y₁ = y₂
      · exact hmem_pair hy₁ (h12 ▸ hy₂)
      · exact (hD.vertex_notMem_range h₂
          (fun h ↦ (mem_projClass_iff.mp hv₂).1 (h ▸ hY₁sub hy₁)) h12 hz₂).elim
  · rcases mem_twoClassTrace_iff.mp hz₂ with ⟨y₂, hy₂, rfl⟩ | ⟨v₂, hv₂, y₂, hy₂, h₂, hz₂⟩
    · by_cases h21 : y₂ = y₁
      · exact hmem_pair (h21 ▸ hy₁) hy₂
      · exact (hD.vertex_notMem_range h₁
          (fun h ↦ (mem_projClass_iff.mp hv₁).1 (h ▸ hY₂sub hy₂)) h21 hz₁).elim
    · have hedgene : s(v₁, y₁) ≠ s(v₂, y₂) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Finset.disjoint_left.mp (disjoint_projClass hne) hv₁ hv₂
        · exact (mem_projClass_iff.mp hv₁).1 (hY₂sub hy₂)
      obtain ⟨rfl | rfl, heq | heq⟩ := hD.endpoints_of_mem_inter_range h₁ h₂ hedgene hz₁ hz₂
      · exact (Finset.disjoint_left.mp (disjoint_projClass hne) hv₁
          (hD.injective_vertex heq ▸ hv₂)).elim
      · exact ((mem_projClass_iff.mp hv₁).1 (hD.injective_vertex heq ▸ hY₂sub hy₂)).elim
      · exact ((mem_projClass_iff.mp hv₂).1 (hD.injective_vertex heq.symm ▸ hY₁sub hy₁)).elim
      · exact hmem_pair hy₁ (hD.injective_vertex heq ▸ hy₂)

/-- At most `2` vertices of a $2$-class `projClass G X Y` lie in the closure of any single
complementary connected component `connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀`. -/
private lemma card_boundary_twoClass_le_two {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {X Y : Finset V} (hY : Y.card = 2) {p₀ : ℂ} (hp₀ : p₀ ∉ twoClassTrace G ν γ X Y)
    [DecidablePred
      (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀))] :
    ((projClass G X Y).filter
      (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀))).card ≤ 2 := by
  by_contra hgt
  obtain ⟨w, hwinj, hwmem⟩ := exists_three_of_three_le_card
    (by omega : 3 ≤ ((projClass G X Y).filter
      (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀))).card)
  have hwC : ∀ i, w i ∈ projClass G X Y := fun i ↦ (Finset.mem_filter.mp (hwmem i)).1
  have hwcl : ∀ i, ν (w i) ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀) :=
    fun i ↦ (Finset.mem_filter.mp (hwmem i)).2
  obtain ⟨x, y, hxy, hYeq⟩ := Finset.card_eq_two.mp hY
  have hxY : x ∈ Y := hYeq ▸ by simp
  have hyY : y ∈ Y := hYeq ▸ by simp
  let hx : ∀ i : Fin 3, G.Adj x (w i) := fun i ↦ (adj_of_mem_projClass (hwC i) hxY).symm
  let hy : ∀ i : Fin 3, G.Adj (w i) y := fun i ↦ adj_of_mem_projClass (hwC i) hyY
  let α : Fin 3 → _root_.Path (ν x) (ν y) := fun i ↦ (γ (hx i)).trans (γ (hy i))
  have hθ : TauCeti.IsThetaTriad (α 0) (α 1) (α 2) :=
    TauCeti.isThetaTriad_iff.mpr
      ⟨hD.injective_trans_of_ne (hx 0) (hy 0) hxy,
       hD.injective_trans_of_ne (hx 1) (hy 1) hxy,
       hD.injective_trans_of_ne (hx 2) (hy 2) hxy,
       hD.range_trans_inter_eq_pair (hx 0) (hy 0) (hx 1) (hy 1) (hwinj.ne (by decide)),
       hD.range_trans_inter_eq_pair (hx 1) (hy 1) (hx 2) (hy 2) (hwinj.ne (by decide)),
       hD.range_trans_inter_eq_pair (hx 0) (hy 0) (hx 2) (hy 2) (hwinj.ne (by decide))⟩
  have hrange_sub : ∀ i : Fin 3, Set.range (α i) ⊆ twoClassTrace G ν γ X Y := by
    intro i z hz
    rw [_root_.Path.trans_range] at hz
    rcases hz with hz1 | hz2
    · rw [← hD.range_symm (hx i)] at hz1
      exact mem_twoClassTrace_iff.mpr (Or.inr ⟨w i, hwC i, x, hxY, (hx i).symm, hz1⟩)
    · exact mem_twoClassTrace_iff.mpr (Or.inr ⟨w i, hwC i, y, hyY, hy i, hz2⟩)
  have hθsub : TauCeti.thetaSet (α 0) (α 1) (α 2) ⊆ twoClassTrace G ν γ X Y := by
    rw [TauCeti.thetaSet_def]
    exact Set.union_subset (Set.union_subset (hrange_sub 0) (hrange_sub 1)) (hrange_sub 2)
  have hcl_sub : closure (connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀) ⊆
      closure (connectedComponentIn (TauCeti.thetaSet (α 0) (α 1) (α 2))ᶜ p₀) :=
    closure_mono (connectedComponentIn_mono p₀ (Set.compl_subset_compl.mpr hθsub))
  have hw_ioo : ∀ i : Fin 3, ν (w i) ∈ α i '' Set.Ioo (0 : unitInterval) 1 := fun i ↦ by
    rw [hD.image_Ioo_trans_of_ne (hx i) (hy i) hxy]
    exact Or.inl (Or.inr rfl)
  rcases hθ.exists_notMem_closure_connectedComponentIn_compl_of_mem_open_arcs
      (hw_ioo 0) (hw_ioo 1) (hw_ioo 2) (fun h ↦ hp₀ (hθsub h)) with h0 | h1 | h2
  · exact h0 (hcl_sub (hwcl 0))
  · exact h1 (hcl_sub (hwcl 1))
  · exact h2 (hcl_sub (hwcl 2))

private lemma mem_closure_range_sdiff_source {p q : ℂ} (γ : _root_.Path p q)
    (hγ : Function.Injective γ) : p ∈ closure (Set.range γ \ {p}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδsub⟩ :=
    Metric.continuousAt_iff.mp (γ.continuous.continuousAt (x := 0)) ε hε
  let t : unitInterval := ⟨min (δ / 2) 1, by positivity, min_le_right _ _⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := lt_min (by linarith) zero_lt_one
  have htne : t ≠ 0 := fun h ↦ ht0.ne' (congrArg Subtype.val h)
  refine ⟨γ t, ⟨Set.mem_range_self t, fun h ↦ htne (hγ (h.trans γ.source.symm))⟩, ?_⟩
  rw [_root_.dist_comm]
  have hlt : dist (γ t) (γ 0) < ε := by
    apply hδsub
    rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_pos ht0]
    have hmin : (t : ℝ) ≤ δ / 2 := min_le_left _ _
    linarith
  rwa [γ.source] at hlt

/-- Edge-hitting-boundary lemma: if `v` is adjacent to `w ∉ projClass G X Y ∪ Y` with
`ν w ∈ connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀`, then `ν v` lies in the closure of
that component. -/
private lemma mem_closure_of_adj_mem_component {G : SimpleGraph V} [DecidableRel G.Adj]
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {X Y : Finset V} {p₀ : ℂ} {v w : V}
    (hwC : w ∉ projClass G X Y) (hwY : w ∉ Y) (hvw : G.Adj v w)
    (hwU : ν w ∈ connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀) :
    ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀) := by
  set U := connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀
  let P : Set ℂ := Set.range (γ hvw) \ {ν v}
  have hPsub : P ⊆ (twoClassTrace G ν γ X Y)ᶜ := by
    rintro z ⟨hz_range, hzv⟩ hzT
    by_cases hzw : z = ν w
    · exact connectedComponentIn_subset _ _ hwU (hzw ▸ hzT)
    · have hzioo : z ∈ γ hvw '' Set.Ioo (0 : unitInterval) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc hvw)]
        exact ⟨hz_range, fun hm ↦ hm.elim hzv hzw⟩
      rcases mem_twoClassTrace_iff.mp hzT with ⟨y, _, rfl⟩ | ⟨v', hv', y', hy', h', hz'⟩
      · exact hD.vertex_notMem_image_Ioo hvw y hzioo
      · have hedgene : s(v, w) ≠ s(v', y') := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hwY hy'
          · exact hwC hv'
        exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne hvw h' hedgene) hzioo hz'
  have hPconn : IsPreconnected P :=
    (_root_.Path.isConnected_range_sdiff_source (hD.injective_arc hvw)).isPreconnected
  have hwP : ν w ∈ P := ⟨(γ hvw).target_mem_range, hD.injective_vertex.ne hvw.ne.symm⟩
  have hPU : P ⊆ U := by
    rw [show U = connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ (ν w) from
      connectedComponentIn_eq hwU]
    exact hPconn.subset_connectedComponentIn hwP hPsub
  exact closure_mono hPU (mem_closure_range_sdiff_source (γ hvw) (hD.injective_arc hvw))

private lemma isPreconnected_of_forall_exists_preconnected {A : Set ℂ} {a₀ : ℂ}
    (h : ∀ z ∈ A, ∃ S, IsPreconnected S ∧ S ⊆ A ∧ a₀ ∈ S ∧ z ∈ S) : IsPreconnected A := by
  have heq : A = connectedComponentIn A a₀ :=
    Set.Subset.antisymm (fun z hz ↦ by
      obtain ⟨S, hS, hSA, ha₀S, hzS⟩ := h z hz
      exact hS.subset_connectedComponentIn ha₀S hSA hzS)
      (connectedComponentIn_subset A a₀)
  rw [heq]
  exact isPreconnected_connectedComponentIn

private lemma isPreconnected_twoClassTrace_sdiff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {X Y₁ Y₂ : Finset V}
    (hY₁sub : Y₁ ⊆ X) (hY₂sub : Y₂ ⊆ X) (hY₁card : Y₁.card = 2) (hY₂card : Y₂.card = 2)
    (hne : Y₁ ≠ Y₂) {v₀ : V} (hv₀ : v₀ ∈ projClass G X Y₂) :
    IsPreconnected (twoClassTrace G ν γ X Y₂ \ twoClassTrace G ν γ X Y₁) := by
  have hnsub : ¬ Y₂ ⊆ Y₁ := fun h ↦ hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨y₂, hy₂Y₂, hy₂Y₁⟩ := Finset.not_subset.mp hnsub
  obtain ⟨y₂', hy₂'eq⟩ := Finset.card_eq_one.mp
    (show (Y₂.erase y₂).card = 1 by rw [Finset.card_erase_of_mem hy₂Y₂, hY₂card])
  have hy₂'mem : y₂' ∈ Y₂.erase y₂ := hy₂'eq ▸ Finset.mem_singleton_self y₂'
  have hy₂'Y₂ : y₂' ∈ Y₂ := Finset.mem_of_mem_erase hy₂'mem
  have hy₂'ne : y₂' ≠ y₂ := (Finset.mem_erase.mp hy₂'mem).1
  have hY₂_eq : ∀ y ∈ Y₂, y = y₂ ∨ y = y₂' := fun y hy ↦ by
    by_cases h : y = y₂
    · exact Or.inl h
    · exact Or.inr (Finset.mem_singleton.mp (hy₂'eq ▸ Finset.mem_erase.mpr ⟨h, hy⟩))
  have hinter_sub : twoClassTrace G ν γ X Y₂ ∩ twoClassTrace G ν γ X Y₁ ⊆ {ν y₂'} := by
    intro z ⟨hz2, hz1⟩
    obtain ⟨q, hq, rfl⟩ := twoClassTrace_inter_subset hD hY₁sub hY₂sub hne ⟨hz1, hz2⟩
    rcases Finset.mem_inter.mp hq with ⟨hq1, hq2⟩
    rcases hY₂_eq q hq2 with rfl | rfl
    · exact (hy₂Y₁ hq1).elim
    · exact Set.mem_singleton _
  have hy₂_in : ν y₂ ∈ twoClassTrace G ν γ X Y₂ \ twoClassTrace G ν γ X Y₁ :=
    ⟨mem_twoClassTrace_iff.mpr (Or.inl ⟨y₂, hy₂Y₂, rfl⟩),
      vertex_notMem_twoClassTrace hD (fun h ↦ (mem_projClass_iff.mp h).1 (hY₂sub hy₂Y₂)) hy₂Y₁⟩
  have hrange_y₂_sub : ∀ {v : V} (hv : v ∈ projClass G X Y₂) (h : G.Adj v y₂),
      Set.range (γ h) ⊆ twoClassTrace G ν γ X Y₂ \ twoClassTrace G ν γ X Y₁ := by
    intro v hv h z hz
    refine ⟨mem_twoClassTrace_iff.mpr (Or.inr ⟨v, hv, y₂, hy₂Y₂, h, hz⟩), fun hz1 ↦ ?_⟩
    have hzy₂' : z = ν y₂' :=
      hinter_sub ⟨mem_twoClassTrace_iff.mpr (Or.inr ⟨v, hv, y₂, hy₂Y₂, h, hz⟩), hz1⟩
    exact hD.vertex_notMem_range h
      (fun h' ↦ (mem_projClass_iff.mp hv).1 (h' ▸ hY₂sub hy₂'Y₂)) hy₂'ne (hzy₂' ▸ hz)
  refine isPreconnected_of_forall_exists_preconnected (a₀ := ν y₂) fun z ⟨hz2, hz1⟩ ↦ ?_
  by_cases hzy₂' : z = ν y₂'
  · subst hzy₂'
    have hdisj : Disjoint (twoClassTrace G ν γ X Y₂) (twoClassTrace G ν γ X Y₁) :=
      Set.disjoint_left.mpr fun w hw2 hw1 ↦
        hz1 (Set.mem_singleton_iff.mp (hinter_sub ⟨hw2, hw1⟩) ▸ hw1)
    let h₁ : G.Adj v₀ y₂ := adj_of_mem_projClass hv₀ hy₂Y₂
    let h₂ : G.Adj v₀ y₂' := adj_of_mem_projClass hv₀ hy₂'Y₂
    refine ⟨Set.range (γ h₁) ∪ Set.range (γ h₂),
      (isPreconnected_range (γ h₁).continuous).union (ν v₀)
        (γ h₁).source_mem_range (γ h₂).source_mem_range (isPreconnected_range (γ h₂).continuous),
      ?_, Or.inl (γ h₁).target_mem_range, Or.inr (γ h₂).target_mem_range⟩
    rintro w (hw | hw)
    · have hw2 : w ∈ twoClassTrace G ν γ X Y₂ :=
        mem_twoClassTrace_iff.mpr (Or.inr ⟨v₀, hv₀, y₂, hy₂Y₂, h₁, hw⟩)
      exact ⟨hw2, Set.disjoint_left.mp hdisj hw2⟩
    · have hw2 : w ∈ twoClassTrace G ν γ X Y₂ :=
        mem_twoClassTrace_iff.mpr (Or.inr ⟨v₀, hv₀, y₂', hy₂'Y₂, h₂, hw⟩)
      exact ⟨hw2, Set.disjoint_left.mp hdisj hw2⟩
  · rcases mem_twoClassTrace_iff.mp hz2 with ⟨y, hy, rfl⟩ | ⟨v, hv, y, hy, hvy, hzr⟩
    · rcases hY₂_eq y hy with rfl | rfl
      · exact ⟨{ν y}, isPreconnected_singleton, Set.singleton_subset_iff.mpr hy₂_in, rfl, rfl⟩
      · exact (hzy₂' rfl).elim
    · rcases hY₂_eq y hy with hy1 | hy2
      · subst y
        exact ⟨Set.range (γ hvy), isPreconnected_range (γ hvy).continuous,
          hrange_y₂_sub hv hvy, (γ hvy).target_mem_range, hzr⟩
      · subst y
        let h₂ : G.Adj v y₂ := adj_of_mem_projClass hv hy₂Y₂
        let S : Set ℂ := Set.range (γ h₂) ∪ (Set.range (γ hvy) \ {ν y₂'})
        refine ⟨S, (isPreconnected_range (γ h₂).continuous).union (ν v)
            (γ h₂).source_mem_range
            ⟨(γ hvy).source_mem_range, hD.injective_vertex.ne hvy.ne⟩
            (_root_.Path.isConnected_range_sdiff_target (hD.injective_arc hvy)).isPreconnected,
          ?_, Or.inl (γ h₂).target_mem_range, Or.inr ⟨hzr, hzy₂'⟩⟩
        rintro w (hw | ⟨hw, hwne⟩)
        · exact hrange_y₂_sub hv h₂ hw
        · have hw2 : w ∈ twoClassTrace G ν γ X Y₂ :=
            mem_twoClassTrace_iff.mpr (Or.inr ⟨v, hv, y₂', hy₂'Y₂, hvy, hw⟩)
          exact ⟨hw2, fun hw1 ↦ hwne (Set.mem_singleton_iff.mp (hinter_sub ⟨hw2, hw1⟩))⟩

/-- Core pairwise-anticompleteness engine: for any two distinct $2$-class key pairs `Y₁ ≠ Y₂` and
any basepoint `p₀ ∉ T(Y₁) ∪ T(Y₂)`, removing the boundary vertices `B(Y₁)` and `B(Y₂)` renders the
remaining portions of `projClass G X Y₁` and `projClass G X Y₂` anticomplete. -/
private lemma isAnticomplete_sdiff_boundary {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {X Y₁ Y₂ : Finset V} (hY₁sub : Y₁ ⊆ X) (hY₂sub : Y₂ ⊆ X)
    (hY₁card : Y₁.card = 2) (hY₂card : Y₂.card = 2) (hne : Y₁ ≠ Y₂)
    {p₀ : ℂ} (hp₁ : p₀ ∉ twoClassTrace G ν γ X Y₁) (hp₂ : p₀ ∉ twoClassTrace G ν γ X Y₂)
    [DecidablePred
      (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y₁)ᶜ p₀))]
    [DecidablePred
      (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y₂)ᶜ p₀))] :
    IsAnticomplete G
      (projClass G X Y₁ \ (projClass G X Y₁).filter
        (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y₁)ᶜ p₀)))
      (projClass G X Y₂ \ (projClass G X Y₂).filter
        (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y₂)ᶜ p₀))) := by
  set T₁ := twoClassTrace G ν γ X Y₁
  set T₂ := twoClassTrace G ν γ X Y₂
  set U₁ := connectedComponentIn T₁ᶜ p₀
  set U₂ := connectedComponentIn T₂ᶜ p₀
  rw [isAnticomplete_iff]
  refine ⟨(disjoint_projClass hne).mono Finset.sdiff_subset Finset.sdiff_subset,
    fun u hu v hv huv ↦ ?_⟩
  simp only [Finset.mem_sdiff, Finset.mem_filter] at hu hv
  have huC₁ : u ∈ projClass G X Y₁ := hu.1
  have hucl : ν u ∉ closure U₁ := fun h ↦ hu.2 ⟨huC₁, h⟩
  have hvC₂ : v ∈ projClass G X Y₂ := hv.1
  have hvcl : ν v ∉ closure U₂ := fun h ↦ hv.2 ⟨hvC₂, h⟩
  have hvnotU₁ : ν v ∉ U₁ := fun hvU₁ ↦
    hucl (mem_closure_of_adj_mem_component hD
      (fun h ↦ Finset.disjoint_left.mp (disjoint_projClass hne) h hvC₂)
      (fun h ↦ (mem_projClass_iff.mp hvC₂).1 (hY₁sub h)) huv hvU₁)
  have hunotU₂ : ν u ∉ U₂ := fun huU₂ ↦
    hvcl (mem_closure_of_adj_mem_component hD
      (fun h ↦ Finset.disjoint_left.mp (disjoint_projClass hne) huC₁ h)
      (fun h ↦ (mem_projClass_iff.mp huC₁).1 (hY₂sub h)) huv.symm huU₂)
  have hU₁subU₂ : U₁ ⊆ U₂ := by
    have hT₂conn := isPreconnected_twoClassTrace_sdiff hD hY₁sub hY₂sub hY₁card hY₂card hne hvC₂
    have hv_in : ν v ∈ T₂ \ T₁ :=
      ⟨vertex_mem_twoClassTrace_of_mem_projClass (Finset.card_pos.mp (by omega)) hvC₂,
        vertex_notMem_twoClassTrace hD
          (fun h ↦ Finset.disjoint_left.mp (disjoint_projClass hne) h hvC₂)
          (fun h ↦ (mem_projClass_iff.mp hvC₂).1 (hY₁sub h))⟩
    have hU₁sub_compl : U₁ ⊆ T₂ᶜ := by
      intro z hzU₁ hzT₂
      have hzT₁ : z ∉ T₁ := connectedComponentIn_subset T₁ᶜ p₀ hzU₁
      have hz_in : z ∈ T₂ \ T₁ := ⟨hzT₂, hzT₁⟩
      have hsub : T₂ \ T₁ ⊆ U₁ := by
        rw [show U₁ = connectedComponentIn T₁ᶜ z from connectedComponentIn_eq hzU₁]
        exact hT₂conn.subset_connectedComponentIn hz_in (fun _ hw ↦ hw.2)
      exact hvnotU₁ (hsub hv_in)
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hp₁) hU₁sub_compl
  have hU₂subU₁ : U₂ ⊆ U₁ := by
    have hT₁conn :=
      isPreconnected_twoClassTrace_sdiff hD hY₂sub hY₁sub hY₂card hY₁card hne.symm huC₁
    have hu_in : ν u ∈ T₁ \ T₂ :=
      ⟨vertex_mem_twoClassTrace_of_mem_projClass (Finset.card_pos.mp (by omega)) huC₁,
        vertex_notMem_twoClassTrace hD
          (fun h ↦ Finset.disjoint_left.mp (disjoint_projClass hne) huC₁ h)
          (fun h ↦ (mem_projClass_iff.mp huC₁).1 (hY₂sub h))⟩
    have hU₂sub_compl : U₂ ⊆ T₁ᶜ := by
      intro z hzU₂ hzT₁
      have hzT₂ : z ∉ T₂ := connectedComponentIn_subset T₂ᶜ p₀ hzU₂
      have hz_in : z ∈ T₁ \ T₂ := ⟨hzT₁, hzT₂⟩
      have hsub : T₁ \ T₂ ⊆ U₂ := by
        rw [show U₂ = connectedComponentIn T₂ᶜ z from connectedComponentIn_eq hzU₂]
        exact hT₁conn.subset_connectedComponentIn hz_in (fun _ hw ↦ hw.2)
      exact hunotU₂ (hsub hu_in)
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hp₂) hU₂sub_compl
  have hUeq : U₁ = U₂ := Set.Subset.antisymm hU₁subU₂ hU₂subU₁
  have hU₁open : IsOpen U₁ := (isClosed_twoClassTrace X Y₁).isOpen_compl.connectedComponentIn
  have hfr1 : frontier U₁ ⊆ T₁ := by
    simpa using TauCeti.frontier_connectedComponentIn_subset_compl
      (isClosed_twoClassTrace X Y₁).isOpen_compl p₀
  have hfr2 : frontier U₁ ⊆ T₂ := by
    rw [hUeq]
    simpa using TauCeti.frontier_connectedComponentIn_subset_compl
      (isClosed_twoClassTrace X Y₂).isOpen_compl p₀
  have hy₀_ex : ∃ y₀ ∈ Y₁, Y₁ ∩ Y₂ ⊆ {y₀} := by
    by_cases hinter : (Y₁ ∩ Y₂).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hinter
      have hle1 : (Y₁ ∩ Y₂).card ≤ 1 := by
        have hlt : (Y₁ ∩ Y₂).card < Y₁.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦
            hne (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right) (by omega))⟩)
        omega
      refine ⟨y₀, (Finset.mem_inter.mp hy₀).1, fun q hq ↦ ?_⟩
      exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hle1 q hq y₀ hy₀)
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (show 0 < Y₁.card by omega)
      rw [Finset.not_nonempty_iff_eq_empty] at hinter
      exact ⟨y₀, hy₀, by simp [hinter]⟩
  obtain ⟨y₀, hy₀Y₁, hy₀sub⟩ := hy₀_ex
  have hfr_sub : frontier U₁ ⊆ {ν y₀} := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := twoClassTrace_inter_subset hD hY₁sub hY₂sub hne ⟨hfr1 hz, hfr2 hz⟩
    exact Set.mem_singleton_iff.mpr (congrArg ν (Finset.mem_singleton.mp (hy₀sub hq)))
  have hconn_compl : IsPreconnected ({ν y₀}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (ν y₀)).isPreconnected
  have hcov : ({ν y₀}ᶜ : Set ℂ) ⊆ U₁ ∪ (closure U₁)ᶜ := by
    intro z hz
    by_cases hzU : z ∈ U₁
    · exact Or.inl hzU
    · right
      intro hzcl
      have hfr : z ∈ frontier U₁ := ⟨hzcl, by rwa [hU₁open.interior_eq]⟩
      exact hz (hfr_sub hfr)
  have hne1 : (({ν y₀}ᶜ : Set ℂ) ∩ U₁).Nonempty :=
    ⟨p₀, fun h ↦
        hp₁ (Set.mem_singleton_iff.mp h ▸ mem_twoClassTrace_iff.mpr (Or.inl ⟨y₀, hy₀Y₁, rfl⟩)),
      mem_connectedComponentIn hp₁⟩
  have hne2 : (({ν y₀}ᶜ : Set ℂ) ∩ (closure U₁)ᶜ).Nonempty :=
    ⟨ν u, fun h ↦ (mem_projClass_iff.mp huC₁).1
        (hD.injective_vertex (Set.mem_singleton_iff.mp h) ▸ hY₁sub hy₀Y₁),
      hucl⟩
  obtain ⟨z, _, hzU, hzcl⟩ := hconn_compl U₁ (closure U₁)ᶜ hU₁open isClosed_closure.isOpen_compl
    hcov hne1 hne2
  exact hzcl (subset_closure hzU)

/-- **Lemma `\label{lem:deletion2perclass}`:** given a planar graph `G`, a family `Ys` of
$2$-class key pairs, and a designated $2$-class key pair `Y_r ∉ Ys`, one can delete at most `2`
vertices from each `projClass G X Y` (`Y ∈ Ys`) while leaving `projClass G X Y_r` untouched so
that the resulting subsets and `projClass G X Y_r` are pairwise anticomplete. -/
theorem lem_deletion2perclass {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X : Finset V} {Ys : Finset (Finset V)} {Y_r : Finset V}
    (hYs : ∀ Y ∈ Ys, Y ∈ twoClassKeys G X) (hYr : Y_r ∈ twoClassKeys G X) (hYr_not : Y_r ∉ Ys) :
    ∃ f : Finset V → Finset V,
      (∀ Y ∈ Ys, f Y ⊆ projClass G X Y ∧ (projClass G X Y).card ≤ (f Y).card + 2) ∧
      (∀ Y ∈ Ys, IsAnticomplete G (f Y) (projClass G X Y_r)) ∧
      (∀ Y₁ ∈ Ys, ∀ Y₂ ∈ Ys, Y₁ ≠ Y₂ → IsAnticomplete G (f Y₁) (f Y₂)) := by
  classical
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hG
  obtain ⟨hYr_sub, hYr_card, r₀, hr₀⟩ := mem_twoClassKeys_iff.mp hYr
  let p₀ : ℂ := ν r₀
  let B : Finset V → Finset V := fun Y ↦
    (projClass G X Y).filter
      (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀))
  let f : Finset V → Finset V := fun Y ↦ projClass G X Y \ B Y
  have hp₀ : ∀ Y ∈ Ys, p₀ ∉ twoClassTrace G ν γ X Y := by
    intro Y hY
    have hne : Y ≠ Y_r := fun h ↦ hYr_not (h ▸ hY)
    have hYsub : Y ⊆ X := (mem_twoClassKeys_iff.mp (hYs Y hY)).1
    exact vertex_notMem_twoClassTrace hD
      (fun h ↦ Finset.disjoint_left.mp (disjoint_projClass hne) h hr₀)
      (fun h ↦ (mem_projClass_iff.mp hr₀).1 (hYsub h))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro Y hY
    have hBcard : (B Y).card ≤ 2 :=
      card_boundary_twoClass_le_two hD (mem_twoClassKeys_iff.mp (hYs Y hY)).2.1 (hp₀ Y hY)
    have hBsub : B Y ⊆ projClass G X Y := Finset.filter_subset _ _
    have hsdiff := Finset.card_sdiff_add_card_eq_card hBsub
    exact ⟨Finset.sdiff_subset, by dsimp [f]; omega⟩
  · intro Y hY
    have hne : Y ≠ Y_r := fun h ↦ hYr_not (h ▸ hY)
    obtain ⟨hYsub, hYcard, _⟩ := mem_twoClassKeys_iff.mp (hYs Y hY)
    rw [isAnticomplete_iff]
    refine ⟨(disjoint_projClass hne).mono Finset.sdiff_subset Subset.rfl, fun u hu w hw huw ↦ ?_⟩
    have huC : u ∈ projClass G X Y := (Finset.mem_sdiff.mp hu).1
    have hucl : ν u ∉ closure (connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀) := fun h ↦
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huC, h⟩)
    have hTr_conn := isPreconnected_twoClassTrace_sdiff hD hYsub hYr_sub hYcard hYr_card hne hr₀
    have hr₀_in : p₀ ∈ twoClassTrace G ν γ X Y_r \ twoClassTrace G ν γ X Y :=
      ⟨vertex_mem_twoClassTrace_of_mem_projClass (Finset.card_pos.mp (by omega)) hr₀, hp₀ Y hY⟩
    have hw_in : ν w ∈ twoClassTrace G ν γ X Y_r \ twoClassTrace G ν γ X Y :=
      ⟨vertex_mem_twoClassTrace_of_mem_projClass (Finset.card_pos.mp (by omega)) hw,
        vertex_notMem_twoClassTrace hD
          (fun h ↦ Finset.disjoint_left.mp (disjoint_projClass hne) h hw)
          (fun h ↦ (mem_projClass_iff.mp hw).1 (hYsub h))⟩
    have hwU : ν w ∈ connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀ :=
      hTr_conn.subset_connectedComponentIn hr₀_in (fun _ hz ↦ hz.2) hw_in
    exact hucl (mem_closure_of_adj_mem_component hD
      (fun h ↦ Finset.disjoint_left.mp (disjoint_projClass hne) h hw)
      (fun h ↦ (mem_projClass_iff.mp hw).1 (hYsub h)) huw hwU)
  · intro Y₁ hY₁ Y₂ hY₂ hne
    obtain ⟨hY₁sub, hY₁card, _⟩ := mem_twoClassKeys_iff.mp (hYs Y₁ hY₁)
    obtain ⟨hY₂sub, hY₂card, _⟩ := mem_twoClassKeys_iff.mp (hYs Y₂ hY₂)
    exact isAnticomplete_sdiff_boundary hD hY₁sub hY₂sub hY₁card hY₂card hne
      (hp₀ Y₁ hY₁) (hp₀ Y₂ hY₂)

/-- Symmetric variant of Lemma `\label{lem:deletion2perclass}`: given any family `Ys` of $2$-class
key pairs in a planar graph `G`, deleting at most `2` vertices from each `projClass G X Y`
(`Y ∈ Ys`) yields pairwise anticomplete subsets. -/
theorem lem_deletion2perclass_all {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X : Finset V} {Ys : Finset (Finset V)}
    (hYs : ∀ Y ∈ Ys, Y ∈ twoClassKeys G X) :
    ∃ f : Finset V → Finset V,
      (∀ Y ∈ Ys, f Y ⊆ projClass G X Y ∧ (projClass G X Y).card ≤ (f Y).card + 2) ∧
      (∀ Y₁ ∈ Ys, ∀ Y₂ ∈ Ys, Y₁ ≠ Y₂ → IsAnticomplete G (f Y₁) (f Y₂)) := by
  classical
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hG
  obtain ⟨R, hR⟩ :=
    (isCompact_planarDrawingSet (G := G) (ν := ν) (γ := γ)).isBounded.subset_ball 0
  let p₀ : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have hp₀_draw : p₀ ∉ planarDrawingSet G ν γ := fun hmem ↦ by
    have hlt := Metric.mem_ball.mp (hR hmem)
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [le_max_right R 0])] at hlt
    linarith [le_max_left R 0]
  have hp₀ : ∀ Y ∈ Ys, p₀ ∉ twoClassTrace G ν γ X Y := fun Y _ h ↦
    hp₀_draw (twoClassTrace_subset_planarDrawingSet X Y h)
  let B : Finset V → Finset V := fun Y ↦
    (projClass G X Y).filter
      (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀))
  let f : Finset V → Finset V := fun Y ↦ projClass G X Y \ B Y
  refine ⟨f, ?_, ?_⟩
  · intro Y hY
    have hBcard : (B Y).card ≤ 2 :=
      card_boundary_twoClass_le_two hD (mem_twoClassKeys_iff.mp (hYs Y hY)).2.1 (hp₀ Y hY)
    have hBsub : B Y ⊆ projClass G X Y := Finset.filter_subset _ _
    have hsdiff := Finset.card_sdiff_add_card_eq_card hBsub
    exact ⟨Finset.sdiff_subset, by dsimp [f]; omega⟩
  · intro Y₁ hY₁ Y₂ hY₂ hne
    obtain ⟨hY₁sub, hY₁card, _⟩ := mem_twoClassKeys_iff.mp (hYs Y₁ hY₁)
    obtain ⟨hY₂sub, hY₂card, _⟩ := mem_twoClassKeys_iff.mp (hYs Y₂ hY₂)
    exact isAnticomplete_sdiff_boundary hD hY₁sub hY₂sub hY₁card hY₂card hne
      (hp₀ Y₁ hY₁) (hp₀ Y₂ hY₂)

private lemma range_walkPath_subset_compl_twoClassTrace {G : SimpleGraph V} [DecidableRel G.Adj]
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {X Y C : Finset V}
    (hdisjC : Disjoint C (projClass G X Y)) (hdisjY : Disjoint C Y)
    {a b : V} (q : G.Walk a b) (hq : ∀ u ∈ q.support, u ∈ C) :
    Set.range (walkPath γ q) ⊆ (twoClassTrace G ν γ X Y)ᶜ := by
  have hedge : ∀ {u v : V} (h : G.Adj u v), u ∈ C → v ∈ C →
      Set.range (γ h) ⊆ (twoClassTrace G ν γ X Y)ᶜ := by
    intro u v h huC hvC z hz hzT
    rcases mem_twoClassTrace_iff.mp hzT with ⟨y, hy, rfl⟩ | ⟨v', hv', y, hy, hvy, hz'⟩
    · exact hD.vertex_notMem_range (w := y) h
        (fun h' ↦ Finset.disjoint_left.mp hdisjY huC (h' ▸ hy))
        (fun h' ↦ Finset.disjoint_left.mp hdisjY hvC (h' ▸ hy)) hz
    · have hpair : Disjoint ({u, v} : Set V) {v', y} := by
        refine Set.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
        rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
        · exact Finset.disjoint_left.mp hdisjC huC hv'
        · exact Finset.disjoint_left.mp hdisjY huC hy
        · exact Finset.disjoint_left.mp hdisjC hvC hv'
        · exact Finset.disjoint_left.mp hdisjY hvC hy
      exact Set.disjoint_left.mp (hD.disjoint_range_of_disjoint_pair h hvy hpair) hz hz'
  induction q with
  | nil =>
    rw [walkPath_nil, _root_.Path.refl_range]
    rintro _ rfl
    have haC : _ ∈ C := hq _ (Walk.start_mem_support _)
    exact vertex_notMem_twoClassTrace hD
      (Finset.disjoint_left.mp hdisjC haC) (Finset.disjoint_left.mp hdisjY haC)
  | @cons u v w h q' ih =>
    cases q' with
    | nil =>
      rw [walkPath_cons_nil]
      exact hedge h (hq u (by simp)) (hq v (by simp))
    | cons h' q'' =>
      rw [walkPath_cons_cons, _root_.Path.trans_range]
      exact Set.union_subset (hedge h (hq u (by simp)) (hq v (by simp)))
        (ih fun x hx ↦ hq x (List.mem_cons_of_mem _ hx))

/-- Asymmetric topological separation for two distinct $2$-classes `Y₁, Y₂` and two preconnected
sets `K₁, K₂` sharing a vertex `c₀ ∈ K₁ ∩ K₂` with `Disjoint K₁ (projClass G X Y₁ ∪ Y₁)` and
`Disjoint K₂ (projClass G X Y₂ ∪ Y₂)`: deleting at most `2` boundary vertices from each of `C₁`
and `C₂` around the shared face containing `ν c₀` yields `C₁' ⊆ C₁` and `C₂' ⊆ C₂` with
`IsAnticomplete G C₁' C₂'`, `IsAnticomplete G C₁' K₁`, and `IsAnticomplete G C₂' K₂`. -/
theorem lem_deletion2perclass_asym {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y₁ Y₂ K₁ K₂ : Finset V} {c₀ : V}
    (hY₁ : Y₁ ∈ twoClassKeys G X) (hY₂ : Y₂ ∈ twoClassKeys G X) (hne : Y₁ ≠ Y₂)
    (hc₁ : c₀ ∈ K₁) (hc₂ : c₀ ∈ K₂)
    (hdisj₁ : Disjoint K₁ (projClass G X Y₁ ∪ Y₁))
    (hdisj₂ : Disjoint K₂ (projClass G X Y₂ ∪ Y₂))
    (hconn₁ : (G.induce (K₁ : Set V)).Preconnected)
    (hconn₂ : (G.induce (K₂ : Set V)).Preconnected) :
    ∃ C₁' C₂' : Finset V,
      C₁' ⊆ projClass G X Y₁ ∧ (projClass G X Y₁).card ≤ C₁'.card + 2 ∧
      C₂' ⊆ projClass G X Y₂ ∧ (projClass G X Y₂).card ≤ C₂'.card + 2 ∧
      IsAnticomplete G C₁' C₂' ∧ IsAnticomplete G C₁' K₁ ∧ IsAnticomplete G C₂' K₂ := by
  classical
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hG
  obtain ⟨hY₁sub, hY₁card, _⟩ := mem_twoClassKeys_iff.mp hY₁
  obtain ⟨hY₂sub, hY₂card, _⟩ := mem_twoClassKeys_iff.mp hY₂
  have hDC₁ : Disjoint K₁ (projClass G X Y₁) := hdisj₁.mono_right Finset.subset_union_left
  have hDY₁ : Disjoint K₁ Y₁ := hdisj₁.mono_right Finset.subset_union_right
  have hDC₂ : Disjoint K₂ (projClass G X Y₂) := hdisj₂.mono_right Finset.subset_union_left
  have hDY₂ : Disjoint K₂ Y₂ := hdisj₂.mono_right Finset.subset_union_right
  let p₀ : ℂ := ν c₀
  have hp₁ : p₀ ∉ twoClassTrace G ν γ X Y₁ :=
    vertex_notMem_twoClassTrace hD (Finset.disjoint_left.mp hDC₁ hc₁)
      (Finset.disjoint_left.mp hDY₁ hc₁)
  have hp₂ : p₀ ∉ twoClassTrace G ν γ X Y₂ :=
    vertex_notMem_twoClassTrace hD (Finset.disjoint_left.mp hDC₂ hc₂)
      (Finset.disjoint_left.mp hDY₂ hc₂)
  set B₁ := (projClass G X Y₁).filter
    (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y₁)ᶜ p₀))
  set B₂ := (projClass G X Y₂).filter
    (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y₂)ᶜ p₀))
  have hantiK : ∀ {K Y : Finset V}, c₀ ∈ K → (G.induce (K : Set V)).Preconnected →
      Disjoint K (projClass G X Y) → Disjoint K Y →
      IsAnticomplete G
        (projClass G X Y \ (projClass G X Y).filter
          (fun v ↦ ν v ∈ closure (connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀))) K := by
    intro K Y hcK hconnK hDC hDY
    rw [isAnticomplete_iff]
    refine ⟨hDC.symm.mono_left Finset.sdiff_subset, fun u hu w hw huw ↦ ?_⟩
    obtain ⟨q⟩ := hconnK ⟨c₀, hcK⟩ ⟨w, hw⟩
    let q' := q.map (Embedding.induce (K : Set V)).toHom
    have hq'K : ∀ z ∈ q'.support, z ∈ K := fun z hz ↦ by
      have hz' : z ∈ List.map (Embedding.induce (K : Set V)).toHom q.support :=
        (Walk.support_map (Embedding.induce (K : Set V)).toHom q) ▸ hz
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz'; exact t.2
    have hw_comp : ν w ∈ connectedComponentIn (twoClassTrace G ν γ X Y)ᶜ p₀ :=
      (isPreconnected_range (walkPath γ q').continuous).subset_connectedComponentIn
        (walkPath γ q').source_mem_range
        (range_walkPath_subset_compl_twoClassTrace hD hDC hDY q' hq'K)
        (walkPath γ q').target_mem_range
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,
      mem_closure_of_adj_mem_component hD
        (Finset.disjoint_left.mp hDC hw) (Finset.disjoint_left.mp hDY hw) huw hw_comp⟩)
  have hB₁card : B₁.card ≤ 2 := card_boundary_twoClass_le_two hD hY₁card hp₁
  have hB₂card : B₂.card ≤ 2 := card_boundary_twoClass_le_two hD hY₂card hp₂
  have hs1 : (projClass G X Y₁ \ B₁).card + B₁.card = (projClass G X Y₁).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hs2 : (projClass G X Y₂ \ B₂).card + B₂.card = (projClass G X Y₂).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  exact ⟨projClass G X Y₁ \ B₁, projClass G X Y₂ \ B₂, Finset.sdiff_subset, by omega,
    Finset.sdiff_subset, by omega,
    isAnticomplete_sdiff_boundary hD hY₁sub hY₂sub hY₁card hY₂card hne hp₁ hp₂,
    hantiK hc₁ hconn₁ hDC₁ hDY₁, hantiK hc₂ hconn₂ hDC₂ hDY₂⟩

/-- **Lemma `\label{lem:deletion2perclass_upd}`(a):** given a planar graph `G`, two distinct
$2$-class key pairs `Y₁, Y₂`, and a vertex set `C` disjoint from `C₁ ∪ C₂ ∪ Y₁ ∪ Y₂` (in
particular disjoint from `C₁ ∪ C₂ ∪ X`) inducing a preconnected subgraph, one can delete at most
`2` vertices from each of `C₁` and `C₂` so that the remaining subsets `C₁'`, `C₂'`, and `C` are
pairwise anticomplete. -/
theorem lem_deletion2perclass_upd_a {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y₁ Y₂ C : Finset V}
    (hY₁ : Y₁ ∈ twoClassKeys G X) (hY₂ : Y₂ ∈ twoClassKeys G X) (hne : Y₁ ≠ Y₂)
    (hdisj : Disjoint C (projClass G X Y₁ ∪ projClass G X Y₂ ∪ Y₁ ∪ Y₂))
    (hconn : (G.induce (C : Set V)).Preconnected) :
    ∃ C₁' C₂' : Finset V,
      C₁' ⊆ projClass G X Y₁ ∧ (projClass G X Y₁).card ≤ C₁'.card + 2 ∧
      C₂' ⊆ projClass G X Y₂ ∧ (projClass G X Y₂).card ≤ C₂'.card + 2 ∧
      IsAnticomplete G C₁' C₂' ∧ IsAnticomplete G C₁' C ∧ IsAnticomplete G C₂' C := by
  classical
  by_cases hCne : C.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hCne
    exact lem_deletion2perclass_asym hG hY₁ hY₂ hne hc₀ hc₀
      (Finset.disjoint_union_right.mpr ⟨hdisj.mono_right ((Finset.subset_union_left.trans
        Finset.subset_union_left).trans Finset.subset_union_left),
        hdisj.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)⟩)
      (Finset.disjoint_union_right.mpr ⟨hdisj.mono_right ((Finset.subset_union_right.trans
        Finset.subset_union_left).trans Finset.subset_union_left),
        hdisj.mono_right Finset.subset_union_right⟩)
      hconn hconn
  · rw [Finset.not_nonempty_iff_eq_empty] at hCne
    subst hCne
    obtain ⟨f, hcard, hanti⟩ := lem_deletion2perclass_all hG (Ys := {Y₁, Y₂}) fun Y hY ↦ by
      rcases Finset.mem_insert.mp hY with rfl | hY'
      · exact hY₁
      · exact (Finset.mem_singleton.mp hY') ▸ hY₂
    have h1 := hcard Y₁ (by simp)
    have h2 := hcard Y₂ (by simp)
    refine ⟨f Y₁, f Y₂, h1.1, h1.2, h2.1, h2.2, hanti Y₁ (by simp) Y₂ (by simp) hne,
      isAnticomplete_iff.mpr
        ⟨Finset.disjoint_empty_right _, fun _ _ _ hb ↦ (Finset.notMem_empty _ hb).elim⟩,
      isAnticomplete_iff.mpr
        ⟨Finset.disjoint_empty_right _, fun _ _ _ hb ↦ (Finset.notMem_empty _ hb).elim⟩⟩

end TopologicalSeparation

end Papers.arxiv_2506_03319
