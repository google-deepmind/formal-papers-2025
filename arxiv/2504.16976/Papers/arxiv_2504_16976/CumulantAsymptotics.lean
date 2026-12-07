module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Le Jan, "Loop clusters on complete
   graphs", arXiv:2504.16976 (v2), https://arxiv.org/abs/2504.16976. Original copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16976.IsolatedVertices

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Exponential-Tilt Tail Bounds and Cumulant Asymptotics (`c_d^(α) ~ α (d - 1)! n^(-d)`)

Asymptotic connectedness of isolated vertex sets and cumulant decay under standard Lean axioms for
Poisson ensembles of Markov loops on complete graphs `K_n` with unit conductances and constant
killing rate `κ > 0`:

1. **Single-spanning-polygon event and combinatorial size gap**: definition and measurability of
   `SingleSpanningPolygonEvent`, connectivity of configurations containing a spanning polygon, and
   the lower bound `loopConfigSize ω ≥ d + 1` for every non-polygon connected loop configuration on
   `d` vertices (`singleSpanningPolygon_or_add_one_le_loopConfigSize`).
2. **Exponential-tilt Markov tail bound and single-polygon equivalence**: exponential generating
   function bound via the shifted Green matrix `G̃^D`, decay `O((n + κ - 1)^(-(d + 1)))` for
   configurations of size `≥ d + 1`, and asymptotic equivalence of single-cluster connectedness and
   `SingleSpanningPolygonEvent` on an isolated `d`-set (`2 ≤ d`)
   (`tendsto_prob_connected_div_prob_singleSpanningPolygon`).
3. **Cumulant asymptotic and `d = 1` boundary**: proof of `c_d^(α) ~ α (d - 1)! n^(-d)` for all
   `2 ≤ d` (`tendsto_expGammaCumulant_div`, Lemma 2, `\label{rnafu}`), together with the explicit
   disproof at `d = 1` where `c_1^(α) → 1` (`not_tendsto_expGammaCumulant_one_div`).

## Main declarations

* `Papers.«arxiv-2504.16976».SingleSpanningPolygonEvent`,
  `Papers.«arxiv-2504.16976».clusterPartition_eq_top_of_mem_singleSpanningPolygonEvent`,
  `Papers.«arxiv-2504.16976».measurableSet_singleSpanningPolygonEvent`,
  `Papers.«arxiv-2504.16976».singleSpanningPolygon_or_add_one_le_loopConfigSize`,
  `Papers.«arxiv-2504.16976».eventually_prob_add_one_le_loopConfigSize_le`,
  `Papers.«arxiv-2504.16976».prob_singleSpanningPolygonEvent_completeLoopEnsemble`,
  `Papers.«arxiv-2504.16976».tendsto_prob_singleSpanningPolygonEvent_div`,
  `Papers.«arxiv-2504.16976».tendsto_prob_connected_div_prob_singleSpanningPolygon`,
  `Papers.«arxiv-2504.16976».tendsto_expGammaCumulant_div`,
  `Papers.«arxiv-2504.16976».not_tendsto_expGammaCumulant_one_div`.

## Source correspondence

Corresponds to Section 3 of `completeloops3-1.tex`
(`arXiv:2504.16976v2`, lines 204–230):
* Lines 204–218 (Lemma 2, `\label{rnafu}`): cumulant asymptotic `c_d^(α) ~ α (d - 1)! n^(-d)`
  for `2 ≤ d`, exponential-tilt tail bound, and disproof at `d = 1`.
* Line 229: asymptotic equivalence of connectedness and the single-`d`-gon event on an isolated
  `d`-set.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set BoundedContinuousFunction
open scoped ENNReal NNReal Nat Topology Matrix

namespace Papers.arxiv_2504_16976

section SpanningPolygonsAndCumulant

/-- Event that a loop configuration on `SimpleGraph.completeGraph X` consists of a single spanning
oriented polygon with multiplicity `1` and no other loops. -/
@[expose] def SingleSpanningPolygonEvent (X : Type*) [Fintype X] [DecidableEq X] :
    Set (LoopConfig (SimpleGraph.completeGraph X)) :=
  {ω | ∃ ξ : DiscreteLoop (SimpleGraph.completeGraph X),
    IsSpanningPolygon Finset.univ ξ ∧ ω ξ = 1 ∧ ∀ ζ ≠ ξ, ω ζ = 0}

/-- Unfolding equation for `SingleSpanningPolygonEvent`. -/
theorem singleSpanningPolygonEvent_def (X : Type*) [Fintype X] [DecidableEq X] :
    SingleSpanningPolygonEvent X =
      {ω | ∃ ξ : DiscreteLoop (SimpleGraph.completeGraph X),
        IsSpanningPolygon Finset.univ ξ ∧ ω ξ = 1 ∧ ∀ ζ ≠ ξ, ω ζ = 0} :=
  rfl

/-- Membership characterization for `SingleSpanningPolygonEvent`. -/
@[simp, grind =]
theorem mem_singleSpanningPolygonEvent_iff {X : Type*} [Fintype X] [DecidableEq X]
    (ω : LoopConfig (SimpleGraph.completeGraph X)) :
    ω ∈ SingleSpanningPolygonEvent X ↔
      ∃ ξ : DiscreteLoop (SimpleGraph.completeGraph X),
        IsSpanningPolygon Finset.univ ξ ∧ ω ξ = 1 ∧ ∀ ζ ≠ ξ, ω ζ = 0 :=
  Iff.rfl

/-- Every configuration in `SingleSpanningPolygonEvent X` connects all of `X` into a single
cluster. -/
theorem clusterPartition_eq_top_of_mem_singleSpanningPolygonEvent {X : Type*} [Fintype X]
    [DecidableEq X] {ω : LoopConfig (SimpleGraph.completeGraph X)}
    (hω : ω ∈ SingleSpanningPolygonEvent X) :
    clusterPartition (SimpleGraph.completeGraph X) ω = ⊤ := by
  obtain ⟨ξ, hξ, hξ1, -⟩ := hω
  rw [clusterPartition_eq_top_iff]
  intro x y
  refine reachable_occupiedEdgeGraph_of_mem_vertices (ξ := ξ) (by omega) ?_ ?_
  · rw [hξ.1]; exact Finset.mem_univ x
  · rw [hξ.1]; exact Finset.mem_univ y

/-- Measurability of `SingleSpanningPolygonEvent X`. -/
theorem measurableSet_singleSpanningPolygonEvent (X : Type*) [Fintype X] [DecidableEq X] :
    MeasurableSet (SingleSpanningPolygonEvent X) := by
  have heq : SingleSpanningPolygonEvent X =
      ⋃ ξ ∈ {ξ : DiscreteLoop (SimpleGraph.completeGraph X) | IsSpanningPolygon Finset.univ ξ},
        ({ω : LoopConfig (SimpleGraph.completeGraph X) | ω ξ = 1} ∩
          ⋂ ζ ∈ ({ξ}ᶜ : Set (DiscreteLoop (SimpleGraph.completeGraph X))),
            {ω | ω ζ = 0}) := by
    ext ω
    simp only [mem_singleSpanningPolygonEvent_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff, exists_prop]
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun ξ _ ↦
    ((measurable_pi_apply ξ) (MeasurableSet.singleton 1)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun ζ _ ↦
        (measurable_pi_apply ζ) (MeasurableSet.singleton 0))

/-- Adding one loop `ξ` to a simple graph `H` decreases the number of connected components by at
most `ξ.vertices.card - 1`. -/
private lemma card_components_add_loop_bound {X : Type*} [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} (H : SimpleGraph X) (ξ : DiscreteLoop G) :
    let _ := Classical.decRel H.Reachable
    let H' : SimpleGraph X := H ⊔
      { Adj := fun x y ↦ x ≠ y ∧ ξ.HasEdge x y
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let _ := Classical.decRel H'.Reachable
    (Finpartition.ofSetoid H.reachableSetoid).parts.card ≤
      (Finpartition.ofSetoid H'.reachableSetoid).parts.card + (ξ.vertices.card - 1) := by
  classical
  let Gξ : SimpleGraph X :=
    { Adj := fun x y ↦ x ≠ y ∧ ξ.HasEdge x y
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let H' : SimpleGraph X := H ⊔ Gξ
  let P : Finpartition (Finset.univ : Finset X) := Finpartition.ofSetoid H.reachableSetoid
  let P' : Finpartition (Finset.univ : Finset X) := Finpartition.ofSetoid H'.reachableSetoid
  change P.parts.card ≤ P'.parts.card + (ξ.vertices.card - 1)
  have hle : P ≤ P' := by
    intro A hA
    obtain ⟨x₀, hx₀⟩ := P.nonempty_of_mem_parts hA
    refine ⟨P'.part x₀, P'.part_mem.mpr (Finset.mem_univ x₀), fun y hy ↦ ?_⟩
    have hA_eq : A = P.part x₀ := (P.part_eq_of_mem hA hx₀).symm
    have hreachH : H.Reachable x₀ y := by
      have : y ∈ P.part x₀ := hA_eq ▸ hy
      exact Finpartition.mem_part_ofSetoid_iff_rel.mp this
    exact Finpartition.mem_part_ofSetoid_iff_rel.mpr
      (hreachH.mono (le_sup_left : H ≤ H'))
  let hit : Finset (Finset X) := P.parts.filter fun A ↦ ¬ Disjoint A ξ.vertices
  let miss : Finset (Finset X) := P.parts.filter fun A ↦ Disjoint A ξ.vertices
  have hparts_eq : P.parts.card = hit.card + miss.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext A
      simp only [hit, miss, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      exact h1 h2
  have hmiss_sub : miss ⊆ P'.parts := by
    intro A hA
    obtain ⟨hAP, hdisj⟩ := Finset.mem_filter.mp hA
    obtain ⟨x₀, hx₀⟩ := P.nonempty_of_mem_parts hAP
    have hA_eq : A = P.part x₀ := (P.part_eq_of_mem hAP hx₀).symm
    have hA_eq' : A = P'.part x₀ := by
      ext y
      constructor
      · intro hy
        have hreach : H.Reachable x₀ y :=
          Finpartition.mem_part_ofSetoid_iff_rel.mp (hA_eq ▸ hy)
        exact Finpartition.mem_part_ofSetoid_iff_rel.mpr (hreach.mono (le_sup_left : H ≤ H'))
      · intro hy
        have hreach' : Relation.ReflTransGen H'.Adj x₀ y :=
          (SimpleGraph.reachable_iff_reflTransGen x₀ y).mp
            (Finpartition.mem_part_ofSetoid_iff_rel.mp hy)
        have hmemA : y ∈ A := by
          induction hreach' with
          | refl => exact hx₀
          | @tail a b hxa hab ih =>
            have haP' : a ∈ P'.part x₀ :=
              Finpartition.mem_part_ofSetoid_iff_rel.mpr
                ((SimpleGraph.reachable_iff_reflTransGen x₀ a).mpr hxa)
            have haA : a ∈ A := ih haP'
            rcases hab with habH | ⟨_, hξab⟩
            · have haP : a ∈ P.part x₀ := hA_eq ▸ haA
              have hax : H.Reachable x₀ a := Finpartition.mem_part_ofSetoid_iff_rel.mp haP
              have hbx : H.Reachable x₀ b := hax.trans habH.reachable
              exact hA_eq.symm ▸ (Finpartition.mem_part_ofSetoid_iff_rel.mpr hbx)
            · exact (Finset.disjoint_left.mp hdisj haA hξab.mem_vertices_left).elim
        exact hmemA
    rw [hA_eq']
    exact P'.part_mem.mpr (Finset.mem_univ x₀)
  obtain ⟨v₀, hv₀⟩ := ξ.vertices_nonempty
  have hB0_mem : P'.part v₀ ∈ P'.parts := P'.part_mem.mpr (Finset.mem_univ v₀)
  have hB0_notMem : P'.part v₀ ∉ miss := by
    intro hmem
    have hdisj := (Finset.mem_filter.mp hmem).2
    exact Finset.disjoint_left.mp hdisj (P'.mem_part (Finset.mem_univ v₀)) hv₀
  have hmiss_card : miss.card + 1 ≤ P'.parts.card := by
    have hsub : insert (P'.part v₀) miss ⊆ P'.parts :=
      Finset.insert_subset hB0_mem hmiss_sub
    simpa [Finset.card_insert_of_notMem hB0_notMem] using Finset.card_le_card hsub
  have hhit_card : hit.card ≤ ξ.vertices.card := by
    have hsub : hit ⊆ ξ.vertices.image P.part := by
      intro A hA
      obtain ⟨hAP, hnot⟩ := Finset.mem_filter.mp hA
      obtain ⟨v, hvA, hvξ⟩ := Finset.not_disjoint_iff.mp hnot
      exact Finset.mem_image.mpr ⟨v, hvξ, P.part_eq_of_mem hAP hvA⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hξ_pos : 1 ≤ ξ.vertices.card := Finset.card_pos.mpr ξ.vertices_nonempty
  omega

/-- Inductive component lower bound for a finite list of loops:
`#components(H_L) + ∑ ξ ∈ L, (ξ.length - 1) ≥ |X|`. -/
private lemma card_components_list_bound {X : Type*} [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} (L : List (DiscreteLoop G)) :
    let H : SimpleGraph X :=
      { Adj := fun x y ↦ x ≠ y ∧ ∃ ξ ∈ L, ξ.HasEdge x y
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hmem, he⟩ ↦ ⟨hmem, he.symm⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let _ := Classical.decRel H.Reachable
    Fintype.card X ≤
      (Finpartition.ofSetoid H.reachableSetoid).parts.card + (L.map fun ξ ↦ ξ.length - 1).sum := by
  classical
  induction L with
  | nil =>
    let H₀ : SimpleGraph X :=
      { Adj := fun x y ↦ x ≠ y ∧ ∃ ξ ∈ ([] : List (DiscreteLoop G)), ξ.HasEdge x y
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hmem, he⟩ ↦ ⟨hmem, he.symm⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let P₀ := Finpartition.ofSetoid H₀.reachableSetoid
    have hcard : P₀.parts.card = Fintype.card X := by
      have himg : P₀.parts = Finset.univ.image (fun x : X ↦ ({x} : Finset X)) := by
        ext A
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hpart_sing : ∀ x : X, P₀.part x = {x} := fun x ↦ by
          ext y
          simp only [Finset.mem_singleton, P₀, Finpartition.mem_part_ofSetoid_iff_rel]
          constructor
          · intro hreach
            have hrt := (SimpleGraph.reachable_iff_reflTransGen x y).mp hreach
            cases hrt with
            | refl => rfl
            | tail _ hstep => exact (by simp [H₀] at hstep)
          · rintro rfl; exact SimpleGraph.Reachable.refl _
        constructor
        · intro hA
          obtain ⟨x, hx⟩ := P₀.nonempty_of_mem_parts hA
          exact ⟨x, ((P₀.part_eq_of_mem hA hx).symm.trans (hpart_sing x)).symm⟩
        · rintro ⟨x, rfl⟩
          rw [← hpart_sing x]
          exact P₀.part_mem.mpr (Finset.mem_univ x)
      rw [himg, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact hcard.ge
  | cons ξ L ih =>
    let H_L : SimpleGraph X :=
      { Adj := fun x y ↦ x ≠ y ∧ ∃ ζ ∈ L, ζ.HasEdge x y
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hmem, he⟩ ↦ ⟨hmem, he.symm⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let H_c : SimpleGraph X :=
      { Adj := fun x y ↦ x ≠ y ∧ ∃ ζ ∈ ξ :: L, ζ.HasEdge x y
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hmem, he⟩ ↦ ⟨hmem, he.symm⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let Gξ : SimpleGraph X :=
      { Adj := fun x y ↦ x ≠ y ∧ ξ.HasEdge x y
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hH_eq : H_c = H_L ⊔ Gξ := by
      ext x y
      simp only [H_c, H_L, Gξ, SimpleGraph.sup_adj, List.mem_cons]
      constructor
      · rintro ⟨hne, ζ, rfl | hmem, hζ⟩
        · exact Or.inr ⟨hne, hζ⟩
        · exact Or.inl ⟨hne, ζ, hmem, hζ⟩
      · rintro (⟨hne, ζ, hmem, hζ⟩ | ⟨hne, hξ⟩)
        · exact ⟨hne, ζ, Or.inr hmem, hζ⟩
        · exact ⟨hne, ξ, Or.inl rfl, hξ⟩
    have hstep := card_components_add_loop_bound H_L ξ
    rw [← hH_eq] at hstep
    have h1 : Fintype.card X ≤
        (Finpartition.ofSetoid H_L.reachableSetoid).parts.card +
          (L.map fun ξ ↦ ξ.length - 1).sum := ih
    have h2 : (Finpartition.ofSetoid H_L.reachableSetoid).parts.card ≤
        (Finpartition.ofSetoid H_c.reachableSetoid).parts.card + (ξ.vertices.card - 1) := hstep
    have hlen : ξ.vertices.card - 1 ≤ ξ.length - 1 :=
      Nat.sub_le_sub_right ξ.card_vertices_le_length 1
    simp only [List.map_cons, List.sum_cons]
    change Fintype.card X ≤ (Finpartition.ofSetoid H_c.reachableSetoid).parts.card + _
    omega

/-- Combinatorial size dichotomy for connected finite-support loop configurations on `K_d`
(`2 ≤ |X|`): every connected configuration is either a single spanning oriented `d`-gon or has
total size `loopConfigSize ω ≥ |X| + 1`. -/
theorem singleSpanningPolygon_or_add_one_le_loopConfigSize {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 2 ≤ Fintype.card X) {ω : LoopConfig (SimpleGraph.completeGraph X)}
    (hfin : (Function.support ω).Finite)
    (hconn : clusterPartition (SimpleGraph.completeGraph X) ω = ⊤) :
    ω ∈ SingleSpanningPolygonEvent X ∨ Fintype.card X + 1 ≤ loopConfigSize ω := by
  classical
  let S : Finset (DiscreteLoop (SimpleGraph.completeGraph X)) := hfin.toFinset
  have hmemS : ∀ ξ, ξ ∈ S ↔ 0 < ω ξ := fun ξ ↦ by
    simp [S, Function.mem_support, Nat.pos_iff_ne_zero]
  have hM_eq : loopConfigSize ω = ∑ ξ ∈ S, ω ξ * ξ.length := by
    rw [loopConfigSize_def, tsum_eq_sum (s := S)]
    intro ξ hξ
    have h0 : ω ξ = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hξ ((hmemS ξ).mpr hpos)
    simp [h0]
  let L : List (DiscreteLoop (SimpleGraph.completeGraph X)) := S.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList S
  have hL_mem : ∀ ξ, ξ ∈ L ↔ 0 < ω ξ := fun ξ ↦ by
    simp [L, hmemS]
  have hgraph_eq : occupiedEdgeGraph (SimpleGraph.completeGraph X) ω =
      { Adj := fun x y ↦ x ≠ y ∧ ∃ ξ ∈ L, ξ.HasEdge x y
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hmem, he⟩ ↦ ⟨hmem, he.symm⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
    ext x y
    simp only [occupiedEdgeGraph_adj, hL_mem]
  have hbound := card_components_list_bound L
  dsimp only at hbound
  have hcomp_one : (clusterPartition (SimpleGraph.completeGraph X) ω).parts.card = 1 := by
    rw [hconn]
    have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    have hne : (Finset.univ : Finset X) ≠ ⊥ := Finset.univ_nonempty.ne_empty
    obtain ⟨B, hB⟩ := (⊤ : Finpartition (Finset.univ : Finset X)).parts_nonempty hne
    have hsub := Finpartition.parts_top_subset (Finset.univ : Finset X)
    have hparts : (⊤ : Finpartition (Finset.univ : Finset X)).parts = {Finset.univ} := by
      ext C
      refine ⟨fun hC ↦ hsub hC, fun hC ↦ ?_⟩
      rcases Finset.mem_singleton.mp hC with rfl
      exact (Finset.mem_singleton.mp (hsub hB)) ▸ hB
    rw [hparts, Finset.card_singleton]
  have hsumL : (L.map fun ξ ↦ ξ.length - 1).sum = ∑ ξ ∈ S, (ξ.length - 1) := by
    have hnodup_sum : ∀ l : List (DiscreteLoop (SimpleGraph.completeGraph X)),
        l.Nodup → (l.map fun ξ ↦ ξ.length - 1).sum = ∑ ξ ∈ l.toFinset, (ξ.length - 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        simp [hl.1, ih hl.2]
    simp [L]
  have hP_eq :
      (Finpartition.ofSetoid
        ({ Adj := fun x y ↦ x ≠ y ∧ ∃ ξ ∈ L, ξ.HasEdge x y
           symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hmem, he⟩ ↦ ⟨hmem, he.symm⟩⟩⟩
           loopless := ⟨fun _ h ↦ h.1 rfl⟩ } : SimpleGraph X).reachableSetoid).parts.card = 1 := by
    convert hcomp_one using 2
    rw [← hgraph_eq]
    rfl
  rw [hP_eq, hsumL] at hbound
  have hsum_le : ∑ ξ ∈ S, (ξ.length - 1) + ∑ ξ ∈ S, ω ξ ≤ loopConfigSize ω := by
    rw [hM_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ξ hξ ↦ ?_
    have hω_pos : 1 ≤ ω ξ := (hmemS ξ).mp hξ
    have hlen_pos : 1 ≤ ξ.length := ξ.length_pos
    have h1 : ξ.length - 1 + ω ξ ≤ ω ξ * ξ.length := by
      have : (ω ξ - 1) * (ξ.length - 1) + (ξ.length - 1 + ω ξ) = ω ξ * ξ.length := by
        zify [hω_pos, hlen_pos]
        ring
      omega
    exact h1
  let r : ℕ := ∑ ξ ∈ S, ω ξ
  have hr_bound : Fintype.card X - 1 + r ≤ loopConfigSize ω := by omega
  rcases Nat.lt_trichotomy r 1 with hr0 | hr1 | hr2
  · exfalso
    have hr_zero : r = 0 := by omega
    have hS_emp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ξ hξ
      have hpos : 0 < ω ξ := (hmemS ξ).mp hξ
      have hle : ω ξ ≤ r := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hξ
      omega
    rw [hS_emp, Finset.sum_empty] at hbound
    omega
  · -- `r = 1`: unique loop `ξ` with `ω ξ = 1`
    have hS_card : S.card = 1 := by
      have hle : S.card ≤ r := by
        calc S.card = ∑ _ ∈ S, 1 := by simp
          _ ≤ ∑ ξ ∈ S, ω ξ := Finset.sum_le_sum fun ξ hξ ↦ (hmemS ξ).mp hξ
      have hne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [r, hemp] at hr1
      have hge : 1 ≤ S.card := Finset.card_pos.mpr hne
      omega
    obtain ⟨ξ, hS_eq⟩ := Finset.card_eq_one.mp hS_card
    have hωξ : ω ξ = 1 := by
      simpa [r, hS_eq] using hr1
    have hother : ∀ ζ ≠ ξ, ω ζ = 0 := fun ζ hne ↦ by
      by_contra h0
      have hmem : ζ ∈ S := (hmemS ζ).mpr (Nat.pos_of_ne_zero h0)
      rw [hS_eq, Finset.mem_singleton] at hmem
      exact hne hmem
    have hM_val : loopConfigSize ω = ξ.length := by
      simp [hM_eq, hS_eq, hωξ]
    by_cases hlen : Fintype.card X + 1 ≤ ξ.length
    · exact Or.inr (hM_val.symm ▸ hlen)
    · left
      refine ⟨ξ, ⟨?_, ?_⟩, hωξ, hother⟩
      · ext x
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨y, hyx⟩ : ∃ y : X, y ≠ x := by
          obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
          by_cases hax : a = x
          · exact ⟨b, fun h ↦ hab (hax.trans h.symm)⟩
          · exact ⟨a, hax⟩
        have hreach : (occupiedEdgeGraph (SimpleGraph.completeGraph X) ω).Reachable x y :=
          (clusterPartition_eq_top_iff _ _).mp hconn x y
        obtain ⟨w⟩ := hreach
        cases w with
        | nil => exact absurd rfl hyx
        | @cons _ z _ hadj _ =>
          obtain ⟨-, ζ, hωζ, hζ⟩ := hadj
          have hζξ : ζ = ξ := by
            by_contra hne
            have := hother ζ hne
            omega
          exact hζξ ▸ hζ.mem_vertices_left
      · have hcard : Fintype.card X ≤ ξ.length := by
          have hv : ξ.vertices = Finset.univ := by
            ext x
            simp only [Finset.mem_univ, iff_true]
            obtain ⟨y, hyx⟩ : ∃ y : X, y ≠ x := by
              obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
              by_cases hax : a = x
              · exact ⟨b, fun h ↦ hab (hax.trans h.symm)⟩
              · exact ⟨a, hax⟩
            have hreach : (occupiedEdgeGraph (SimpleGraph.completeGraph X) ω).Reachable x y :=
              (clusterPartition_eq_top_iff _ _).mp hconn x y
            obtain ⟨w⟩ := hreach
            cases w with
            | nil => exact absurd rfl hyx
            | @cons _ z _ hadj _ =>
              obtain ⟨-, ζ, hωζ, hζ⟩ := hadj
              have hζξ : ζ = ξ := by
                by_contra hne
                have := hother ζ hne
                omega
              exact hζξ ▸ hζ.mem_vertices_left
          have hle := ξ.card_vertices_le_length
          rw [hv, Finset.card_univ] at hle
          exact hle
        rw [Finset.card_univ]
        omega
  · exact Or.inr (by omega)

private lemma lintegral_finset_prod_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : Finset ι) (f : ι → Ω → ℝ≥0∞)
    (hind : iIndepFun f μ) (hmeas : ∀ i, Measurable (f i)) :
    ∫⁻ ω, ∏ i ∈ F, f i ω ∂μ = ∏ i ∈ F, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hprod_meas : Measurable (fun ω ↦ ∏ i ∈ s, f i ω) :=
      Finset.measurable_prod s fun i _ ↦ hmeas i
    have hind_a : IndepFun (∏ i ∈ s, f i) (f a) μ :=
      hind.indepFun_finsetProd_of_notMem hmeas ha
    have hind_a' : IndepFun (fun ω ↦ ∏ i ∈ s, f i ω) (f a) μ := by
      convert hind_a using 1
      ext ω
      simp [Finset.prod_apply]
    rw [← ih]
    exact ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (hmeas a).aemeasurable hprod_meas.aemeasurable hind_a'.symm

/-- Exact exponential-tilt identity for the probability-generating function of a finite sum of
independent weighted Poisson loop counts on `completeGraph (Fin d)`. -/
private lemma lintegral_prod_tilt_le {d : ℕ} (hd : 2 ≤ d) {α κ' R : ℝ}
    (hα : 0 < α) (hκ' : 0 < κ') (hR : 1 ≤ R)
    (hstep : R / ((d : ℝ) - 1 + κ') ≤ 1 / (2 * (d : ℝ)))
    (F : Finset (DiscreteLoop (SimpleGraph.completeGraph (Fin d)))) :
    ∫⁻ ω, ∏ ξ ∈ F, ENNReal.ofReal ((R ^ ξ.length) ^ (ω ξ))
        ∂(completeLoopEnsemble d κ' α) ≤
      ENNReal.ofReal (Real.exp (α * (completeLoopMeasure d ((d : ℝ) + 1) Set.univ).toReal)) := by
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let G := SimpleGraph.completeGraph (Fin d)
  let μ := completeLoopEnsemble d κ' α
  have _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [completeLoopEnsemble_def]
    infer_instance
  have hweight : ∀ x : Fin d,
      0 < vertexWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') x :=
    vertexWeight_pos G (connected_completeGraph _) (unitConductance_nonneg _)
      (unitConductance_pos_iff_adj _) (constKilling_nonneg _ hκ'.le)
      (exists_constKilling_pos _ hκ')
  have hκ0_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hweight0 : ∀ x : Fin d,
      0 < vertexWeight (unitConductance (Fin d)) (constKilling (Fin d) ((d : ℝ) + 1)) x :=
    vertexWeight_pos G (connected_completeGraph _) (unitConductance_nonneg _)
      (unitConductance_pos_iff_adj _) (constKilling_nonneg _ hκ0_pos.le)
      (exists_constKilling_pos _ hκ0_pos)
  have hind : iIndepFun
      (fun (ξ : DiscreteLoop G) (ω : LoopConfig G) ↦ ENNReal.ofReal ((R ^ ξ.length) ^ (ω ξ)))
      μ := by
    have hraw := iIndepFun_poissonLoopEnsemble G (unitConductance (Fin d)) (constKilling (Fin d) κ')
      α
    exact hraw.comp (fun ξ (m : ℕ) ↦ ENNReal.ofReal ((R ^ ξ.length) ^ m))
      (fun _ ↦ Measurable.of_discrete)
  have hmeas : ∀ ξ : DiscreteLoop G,
      Measurable (fun ω : LoopConfig G ↦ ENNReal.ofReal ((R ^ ξ.length) ^ (ω ξ))) := fun ξ ↦
    (Measurable.of_discrete : Measurable fun m : ℕ ↦ ENNReal.ofReal ((R ^ ξ.length) ^ m)).comp
      (measurable_pi_apply ξ)
  change ∫⁻ ω, ∏ ξ ∈ F, ENNReal.ofReal ((R ^ ξ.length) ^ (ω ξ)) ∂μ ≤ _
  rw [lintegral_finset_prod_of_iIndepFun F _ hind hmeas]
  have hfac : ∀ ξ ∈ F,
      ∫⁻ ω, ENNReal.ofReal ((R ^ ξ.length) ^ (ω ξ)) ∂μ =
        ENNReal.ofReal (Real.exp ((poissonLoopRate (unitConductance (Fin d))
          (constKilling (Fin d) κ') α ξ : ℝ) * (R ^ ξ.length - 1))) := by
    intro ξ _
    have hlaw := hasLaw_eval_poissonLoopEnsemble G (unitConductance (Fin d))
      (constKilling (Fin d) κ') α ξ
    have hmap := lintegral_map (μ := μ)
      (f := fun m : ℕ ↦ ENNReal.ofReal ((R ^ ξ.length) ^ m))
      (g := fun ω : LoopConfig G ↦ ω ξ) Measurable.of_discrete (measurable_pi_apply ξ)
    dsimp only [μ] at hmap ⊢
    rw [completeLoopEnsemble_def, hlaw.map_eq] at hmap
    rw [completeLoopEnsemble_def, ← hmap]
    have hhs := TauCeti.Probability.hasSum_pow_poissonMeasure
      (poissonLoopRate (unitConductance (Fin d)) (constKilling (Fin d) κ') α ξ) (R ^ ξ.length)
    rw [TauCeti.Probability.lintegral_ofReal_poissonMeasure
      (fun m ↦ pow_nonneg (pow_nonneg (zero_le_one.trans hR) _) m) _ hhs]
    congr 2
    ring
  rw [Finset.prod_congr rfl hfac,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hterm_le : ∀ ξ ∈ F,
      (poissonLoopRate (unitConductance (Fin d)) (constKilling (Fin d) κ') α ξ : ℝ) *
          (R ^ ξ.length - 1) ≤
        α * loopWeight (unitConductance (Fin d)) (constKilling (Fin d) ((d : ℝ) + 1)) ξ := by
    intro ξ _
    rw [coe_poissonLoopRate hα.le (unitConductance_nonneg _) hweight ξ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    have hlw_scale : loopWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') ξ *
          R ^ ξ.length ≤
        loopWeight (unitConductance (Fin d)) (constKilling (Fin d) ((d : ℝ) + 1)) ξ := by
      rw [loopWeight_def, loopWeight_def, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
      rw [Cycle.mk_eq_coe] at hl
      have hlen : l.length = ξ.length := by
        simp [DiscreteLoop.length_def, ← hl, Cycle.length_coe]
      rw [loopStepProduct_eq_prod_of_coe_eq _ _ hl, loopStepProduct_eq_prod_of_coe_eq _ _ hl,
        ← hlen]
      have hprod_R : R ^ l.length = ∏ _ : Fin l.length, R := by
        simp [Finset.prod_const, Fintype.card_fin]
      rw [hprod_R, ← Finset.prod_mul_distrib]
      have hpt_nonneg : ∀ i : Fin l.length, 0 ≤
          transMatrix (unitConductance (Fin d)) (constKilling (Fin d) κ')
            l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) * R := by
        intro i
        have hstep' : ξ.HasDirectedStep l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) :=
          (DiscreteLoop.hasDirectedStep_iff_of_coe_eq hl).mpr ⟨i, rfl, rfl⟩
        rw [transMatrix_completeGraph_apply, ite_eq_right hstep'.ne]
        simp only [Fintype.card_fin]
        have hden : 0 < (d : ℝ) - 1 + κ' := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        exact mul_nonneg (div_nonneg zero_le_one hden.le) (zero_le_one.trans hR)
      have hpt_le : ∀ i : Fin l.length,
          transMatrix (unitConductance (Fin d)) (constKilling (Fin d) κ')
            l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) * R ≤
          transMatrix (unitConductance (Fin d)) (constKilling (Fin d) ((d : ℝ) + 1))
            l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) := by
        intro i
        have hstep' : ξ.HasDirectedStep l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) :=
          (DiscreteLoop.hasDirectedStep_iff_of_coe_eq hl).mpr ⟨i, rfl, rfl⟩
        rw [transMatrix_completeGraph_apply, transMatrix_completeGraph_apply,
          ite_eq_right hstep'.ne, ite_eq_right hstep'.ne]
        simp only [Fintype.card_fin]
        have hden2 : (d : ℝ) - 1 + ((d : ℝ) + 1) = 2 * (d : ℝ) := by ring
        rw [hden2, one_div_mul_eq_div]
        exact hstep
      induction (Finset.univ : Finset (Fin l.length)) using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (hpt_le i) ih
          (Finset.prod_nonneg fun j _ ↦ hpt_nonneg j) ((hpt_nonneg i).trans (hpt_le i))
    have hlw_nn : 0 ≤ loopWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') ξ :=
      loopWeight_nonneg (unitConductance_nonneg _) hweight ξ
    nlinarith
  calc ∑ ξ ∈ F, (poissonLoopRate (unitConductance (Fin d)) (constKilling (Fin d) κ') α ξ : ℝ) *
        (R ^ ξ.length - 1)
      ≤ ∑ ξ ∈ F,
          α * loopWeight (unitConductance (Fin d)) (constKilling (Fin d) ((d : ℝ) + 1)) ξ :=
        Finset.sum_le_sum hterm_le
    _ = α * ∑ ξ ∈ F,
          loopWeight (unitConductance (Fin d)) (constKilling (Fin d) ((d : ℝ) + 1)) ξ := by
        rw [Finset.mul_sum]
    _ ≤ α * (completeLoopMeasure d ((d : ℝ) + 1) Set.univ).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ hα.le
        have hs := summable_loopWeight G (connected_completeGraph _) (unitConductance_symm _)
          (unitConductance_nonneg _) (unitConductance_pos_iff_adj _)
          (constKilling_nonneg _ hκ0_pos.le) (exists_constKilling_pos _ hκ0_pos)
        have hle_tsum : ∑ ξ ∈ F,
            loopWeight (unitConductance (Fin d)) (constKilling (Fin d) ((d : ℝ) + 1)) ξ ≤
            ∑' ξ : DiscreteLoop G,
              loopWeight (unitConductance (Fin d)) (constKilling (Fin d) ((d : ℝ) + 1)) ξ :=
          hs.sum_le_tsum F (fun ξ _ ↦ loopWeight_nonneg (unitConductance_nonneg _) hweight0 ξ)
        have huniv : (completeLoopMeasure d ((d : ℝ) + 1) Set.univ).toReal =
            ∑' ξ : DiscreteLoop G,
              loopWeight (unitConductance (Fin d)) (constKilling (Fin d) ((d : ℝ) + 1)) ξ := by
          rw [completeLoopMeasure_def, loopMeasure_apply_eq_ofReal_tsum G
            (connected_completeGraph _) (unitConductance_symm _) (unitConductance_nonneg _)
            (unitConductance_pos_iff_adj _) (constKilling_nonneg _ hκ0_pos.le)
            (exists_constKilling_pos _ hκ0_pos) Set.univ]
          rw [ENNReal.toReal_ofReal (tsum_nonneg fun ξ : (Set.univ : Set (DiscreteLoop G)) ↦
            loopWeight_nonneg (unitConductance_nonneg _) hweight0 ξ.1)]
          exact (Equiv.Set.univ (DiscreteLoop G)).tsum_eq _
        rw [huniv]
        exact hle_tsum

/-- Exponential-tilt Markov tail bound for loop configurations of total size at least `d + 1` on
`K_d` (`2 ≤ d`) with shifted killing `κ' = n - d + κ`. -/
theorem eventually_prob_add_one_le_loopConfigSize_le {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α)
    (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
        {ω | d + 1 ≤ loopConfigSize ω} ≤ C / ((n : ℝ) + κ - 1) ^ (d + 1) := by
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let G := SimpleGraph.completeGraph (Fin d)
  let C₀ : ℝ := Real.exp (α * (completeLoopMeasure d ((d : ℝ) + 1) Set.univ).toReal)
  let C : ℝ := C₀ * (2 * (d : ℝ)) ^ (d + 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * (d : ℝ) + 1 - κ) ((d : ℝ) - κ + 1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn_gt : max (2 * (d : ℝ) + 1 - κ) ((d : ℝ) - κ + 1) < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr hn)
  have hκ'_pos : 0 < (n : ℝ) - (d : ℝ) + κ := by
    linarith [le_max_right (2 * (d : ℝ) + 1 - κ) ((d : ℝ) - κ + 1)]
  have hden_ge : 2 * (d : ℝ) ≤ (n : ℝ) + κ - 1 := by
    linarith [le_max_left (2 * (d : ℝ) + 1 - κ) ((d : ℝ) - κ + 1)]
  have hden_pos : 0 < (n : ℝ) + κ - 1 := by linarith
  let κ' : ℝ := (n : ℝ) - (d : ℝ) + κ
  let R : ℝ := ((n : ℝ) + κ - 1) / (2 * (d : ℝ))
  have hR_ge : 1 ≤ R := (one_le_div (by positivity)).mpr hden_ge
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge
  have hstep : R / ((d : ℝ) - 1 + κ') ≤ 1 / (2 * (d : ℝ)) := by
    have hden_eq : (d : ℝ) - 1 + κ' = (n : ℝ) + κ - 1 := by dsimp [κ']; ring
    rw [hden_eq]
    simp only [R, div_div_cancel_left₀ hden_pos.ne', one_div, le_rfl]
  let μ := completeLoopEnsemble d κ' α
  let encNat : Encodable (DiscreteLoop G) := Encodable.ofCountable (DiscreteLoop G)
  let enc : ℕ → Finset (DiscreteLoop G) :=
    fun m ↦ (Finset.range m).biUnion fun k ↦ (encNat.decode k).toFinset
  have henc_mono : Monotone enc := by
    intro a b hab ξ hξ
    simp only [enc, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset] at hξ ⊢
    obtain ⟨k, hk, hopt⟩ := hξ
    exact ⟨k, lt_of_lt_of_le hk hab, hopt⟩
  have henc_cov : ∀ ξ : DiscreteLoop G, ∃ m : ℕ, ξ ∈ enc m := fun ξ ↦
    ⟨encNat.encode ξ + 1,
      Finset.mem_biUnion.mpr ⟨encNat.encode ξ, Finset.mem_range.mpr (Nat.lt_succ_self _),
        Option.mem_toFinset.mpr (encNat.encodek ξ)⟩⟩
  let E_m : ℕ → Set (LoopConfig G) :=
    fun m ↦ {ω | d + 1 ≤ ∑ ξ ∈ enc m, ω ξ * ξ.length}
  have hE_mono : Monotone E_m := by
    intro a b hab ω hω
    change d + 1 ≤ ∑ ξ ∈ enc b, ω ξ * ξ.length
    exact le_trans hω (Finset.sum_le_sum_of_subset (henc_mono hab))
  have hE_meas : ∀ m : ℕ, MeasurableSet (E_m m) := fun m ↦ by
    have hm : Measurable (fun ω : LoopConfig G ↦ ∑ ξ ∈ enc m, ω ξ * ξ.length) :=
      Finset.measurable_sum _ fun ξ _ ↦ (measurable_pi_apply ξ).mul measurable_const
    exact hm measurableSet_Ici
  have hE_bound : ∀ m : ℕ, μ (E_m m) ≤ ENNReal.ofReal (C₀ / R ^ (d + 1)) := by
    intro m
    let f : LoopConfig G → ℝ≥0∞ :=
      fun ω ↦ ∏ ξ ∈ enc m, ENNReal.ofReal ((R ^ ξ.length) ^ (ω ξ))
    have hf_meas : Measurable f :=
      Finset.measurable_prod _ fun ξ _ ↦
        (Measurable.of_discrete : Measurable fun k : ℕ ↦ ENNReal.ofReal ((R ^ ξ.length) ^ k)).comp
          (measurable_pi_apply ξ)
    have hsub : E_m m ⊆ {ω | ENNReal.ofReal (R ^ (d + 1)) ≤ f ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, f]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun ξ _ ↦ pow_nonneg (pow_nonneg hR_pos.le _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hprod_eq : ∏ ξ ∈ enc m, (R ^ ξ.length) ^ (ω ξ) =
          R ^ (∑ ξ ∈ enc m, ω ξ * ξ.length) := by
        have hterm : ∀ ξ ∈ enc m, (R ^ ξ.length) ^ (ω ξ) = R ^ (ω ξ * ξ.length) := fun ξ _ ↦ by
          rw [← pow_mul, mul_comm]
        rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
      rw [hprod_eq]
      exact pow_le_pow_right₀ hR_ge hω
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hf_meas.aemeasurable
      (ENNReal.ofReal (R ^ (d + 1)))
    have hlt : ENNReal.ofReal (R ^ (d + 1)) * μ (E_m m) ≤ ENNReal.ofReal C₀ :=
      (mul_le_mul_right (measure_mono hsub) _).trans
        (hmarkov.trans (lintegral_prod_tilt_le hd hα hκ'_pos hR_ge hstep (enc m)))
    have hRp_pos : 0 < R ^ (d + 1) := pow_pos hR_pos (d + 1)
    have hRp_ne0 : ENNReal.ofReal (R ^ (d + 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hRp_pos).ne'
    have hRp_neTop : ENNReal.ofReal (R ^ (d + 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_div_of_pos hRp_pos, ENNReal.le_div_iff_mul_le (Or.inl hRp_ne0)
      (Or.inl hRp_neTop), mul_comm]
    exact hlt
  have hae_fin := ae_finite_support_poissonLoopEnsemble G α (connected_completeGraph _)
    (unitConductance_symm _) (unitConductance_nonneg _) (unitConductance_pos_iff_adj _)
    (constKilling_nonneg _ hκ'_pos.le) (exists_constKilling_pos _ hκ'_pos)
  have hsub_ae : ({ω : LoopConfig G | d + 1 ≤ loopConfigSize ω} : Set (LoopConfig G)) ≤ᵐ[μ]
      ⋃ m : ℕ, E_m m := by
    filter_upwards [hae_fin] with ω hfin hω
    have hex_m : ∃ m : ℕ, hfin.toFinset ⊆ enc m := by
      induction hfin.toFinset using Finset.induction_on with
      | empty => exact ⟨0, Finset.empty_subset _⟩
      | @insert ξ s _ ih =>
        obtain ⟨m₁, hm₁⟩ := ih
        obtain ⟨m₂, hm₂⟩ := henc_cov ξ
        refine ⟨max m₁ m₂, Finset.insert_subset (henc_mono (le_max_right m₁ m₂) hm₂)
          (hm₁.trans (henc_mono (le_max_left m₁ m₂)))⟩
    obtain ⟨m, hm⟩ := hex_m
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    change d + 1 ≤ ∑ ξ ∈ enc m, ω ξ * ξ.length
    have hsum_eq : loopConfigSize ω = ∑ ξ ∈ enc m, ω ξ * ξ.length := by
      rw [loopConfigSize_def, tsum_eq_sum (s := enc m)]
      intro ξ hξ
      have hnot : ξ ∉ hfin.toFinset := fun hmem ↦ hξ (hm hmem)
      have h0 : ω ξ = 0 := by
        simpa [Function.mem_support] using hnot
      simp [h0]
    exact hsum_eq ▸ hω
  have hle_union : μ {ω | d + 1 ≤ loopConfigSize ω} ≤ ENNReal.ofReal (C₀ / R ^ (d + 1)) := by
    calc μ {ω | d + 1 ≤ loopConfigSize ω}
        ≤ μ (⋃ m : ℕ, E_m m) := measure_mono_ae hsub_ae
      _ = ⨆ m : ℕ, μ (E_m m) := hE_mono.measure_iUnion
      _ ≤ ENNReal.ofReal (C₀ / R ^ (d + 1)) := iSup_le hE_bound
  have hreal_le : μ.real {ω | d + 1 ≤ loopConfigSize ω} ≤ C₀ / R ^ (d + 1) := by
    rw [measureReal_def]
    calc (μ {ω | d + 1 ≤ loopConfigSize ω}).toReal
        ≤ (ENNReal.ofReal (C₀ / R ^ (d + 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_union
      _ = C₀ / R ^ (d + 1) := ENNReal.toReal_ofReal (by positivity)
  have hCR : C₀ / R ^ (d + 1) = C / ((n : ℝ) + κ - 1) ^ (d + 1) := by
    dsimp only [C, R]
    rw [div_pow, div_div_eq_mul_div]
  exact hCR ▸ hreal_le

/-- Exact probability of `SingleSpanningPolygonEvent (Fin d)` under `completeLoopEnsemble d κ' α`
for `2 ≤ d`, `0 < α`, and `0 < κ'`. -/
theorem prob_singleSpanningPolygonEvent_completeLoopEnsemble {d : ℕ} (hd : 2 ≤ d)
    {α κ' : ℝ} (hα : 0 < α) (hκ' : 0 < κ') :
    (completeLoopEnsemble d κ' α).real (SingleSpanningPolygonEvent (Fin d)) =
      α * ((d - 1).factorial : ℝ) * (1 / ((d : ℝ) - 1 + κ')) ^ d *
        Real.exp (-α * (completeLoopMeasure d κ' Set.univ).toReal) := by
  classical
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let G := SimpleGraph.completeGraph (Fin d)
  let μ := completeLoopEnsemble d κ' α
  let P_set : Set (DiscreteLoop G) := {ξ | IsSpanningPolygon Finset.univ ξ}
  have hP_fin : P_set.Finite := finite_isSpanningPolygon_completeGraph (by simpa using hd)
  let P_fin : Finset (DiscreteLoop G) := hP_fin.toFinset
  have hP_card : P_fin.card = (d - 1).factorial := by
    have hnat := card_spanningPolygon_completeGraph (X := Fin d) (by simpa using hd)
    rw [Fintype.card_fin] at hnat
    rw [← hnat, ← Set.ncard_coe_finset P_fin, Set.Finite.coe_toFinset]
    exact (Set.ncard_def P_set).symm
  have hweight : ∀ x : Fin d,
      0 < vertexWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') x :=
    vertexWeight_pos G (connected_completeGraph _) (unitConductance_nonneg _)
      (unitConductance_pos_iff_adj _) (constKilling_nonneg _ hκ'.le)
      (exists_constKilling_pos _ hκ')
  let E_xi : DiscreteLoop G → Set (LoopConfig G) :=
    fun ξ ↦ {ω | ω ξ = 1 ∧ ∀ ζ ≠ ξ, ω ζ = 0}
  have hdisj_E : (P_fin : Set (DiscreteLoop G)).PairwiseDisjoint E_xi := by
    intro ξ₁ _ ξ₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro ω ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
    have := h2 ξ₁ hne
    omega
  have hunion : SingleSpanningPolygonEvent (Fin d) = ⋃ ξ ∈ P_fin, E_xi ξ := by
    ext ω
    simp only [SingleSpanningPolygonEvent, E_xi, P_fin, P_set, Set.mem_ofPred_eq,
      Set.Finite.mem_toFinset, Set.mem_iUnion, exists_prop]
    rfl
  have hmE : ∀ ξ : DiscreteLoop G, MeasurableSet (E_xi ξ) := fun ξ ↦ by
    have heq : E_xi ξ = {ω : LoopConfig G | ω ξ = 1} ∩
        ⋂ ζ ∈ ({ξ}ᶜ : Set (DiscreteLoop G)), {ω | ω ζ = 0} := by
      ext ω; simp [E_xi]
    rw [heq]
    exact ((measurable_pi_apply ξ) (MeasurableSet.singleton 1)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun ζ _ ↦
        (measurable_pi_apply ζ) (MeasurableSet.singleton 0))
  change μ.real (SingleSpanningPolygonEvent (Fin d)) = _
  rw [hunion, measureReal_biUnion_finset hdisj_E (fun ξ _ ↦ hmE ξ)]
  have hterm : ∀ ξ ∈ P_fin,
      μ.real (E_xi ξ) =
        α * (1 / ((d : ℝ) - 1 + κ')) ^ d *
          Real.exp (-α * (completeLoopMeasure d κ' Set.univ).toReal) := by
    intro ξ hξ
    have hξ_sp : IsSpanningPolygon Finset.univ ξ := hP_fin.mem_toFinset.mp hξ
    let Z : DiscreteLoop G → LoopConfig G → ℕ := fun ζ ω ↦ ω ζ
    have hindZ : iIndepFun Z μ := iIndepFun_poissonLoopEnsemble G _ _ α
    have hmZ : ∀ ζ : DiscreteLoop G, Measurable (Z ζ) := fun ζ ↦ measurable_pi_apply ζ
    let A₁ : Set (LoopConfig G) := {ω | ω ξ = 1}
    let A₂ : Set (LoopConfig G) := {ω | ∀ ζ ∈ ({ξ}ᶜ : Set (DiscreteLoop G)), ω ζ = 0}
    have hE_eq : E_xi ξ = A₁ ∩ A₂ := by ext ω; simp [E_xi, A₁, A₂]
    have hA₁_blk : MeasurableSet[TauCeti.Probability.blockSigma Z {ξ}] A₁ :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton ξ))
        (MeasurableSet.singleton 1)
    have hA₂_blk : MeasurableSet[TauCeti.Probability.blockSigma Z {ξ}ᶜ] A₂ := by
      have heq : A₂ = ⋂ ζ ∈ ({ξ}ᶜ : Set (DiscreteLoop G)), {ω | Z ζ ω = 0} := by
        ext ω; simp [A₂, Z]
      rw [heq]
      exact MeasurableSet.biInter (Set.to_countable _) fun ζ hζ ↦
        (TauCeti.Probability.measurable_blockSigma_of_mem hζ) (MeasurableSet.singleton 0)
    have hind_blk : Indep (TauCeti.Probability.blockSigma Z {ξ})
        (TauCeti.Probability.blockSigma Z {ξ}ᶜ) μ :=
      TauCeti.Probability.indep_blockSigma_of_disjoint hindZ hmZ disjoint_compl_right
    rw [hE_eq, measureReal_def, (Indep_iff _ _ _).mp hind_blk _ _ hA₁_blk hA₂_blk,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hA₁_val : μ.real A₁ =
        Real.exp (-α * loopWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') ξ) *
          (α * loopWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') ξ) := by
      have hlaw := hasLaw_eval_poissonLoopEnsemble G (unitConductance (Fin d))
        (constKilling (Fin d) κ') α ξ
      dsimp only [μ, A₁]
      rw [completeLoopEnsemble_def,
        hlaw.measureReal_eq (p := fun m : ℕ ↦ m = 1) (MeasurableSet.singleton 1)]
      change (poissonMeasure (poissonLoopRate _ _ α ξ)).real {1} = _
      rw [ProbabilityTheory.poissonMeasure_real_singleton, Nat.factorial_one, Nat.cast_one,
        div_one, pow_one, coe_poissonLoopRate hα.le (unitConductance_nonneg _) hweight ξ, neg_mul]
    have hA₂_val : μ.real A₂ =
        Real.exp (-α * (completeLoopMeasure d κ' {ξ}ᶜ).toReal) :=
      prob_all_zero_poissonLoopEnsemble G hα.le (connected_completeGraph _)
        (unitConductance_symm _) (unitConductance_nonneg _) (unitConductance_pos_iff_adj _)
        (constKilling_nonneg _ hκ'.le) (exists_constKilling_pos _ hκ') {ξ}ᶜ
    have hfin_nu : IsFiniteMeasure (completeLoopMeasure d κ') :=
      isFiniteMeasure_loopMeasure G (connected_completeGraph _) (unitConductance_symm _)
        (unitConductance_nonneg _) (unitConductance_pos_iff_adj _)
        (constKilling_nonneg _ hκ'.le) (exists_constKilling_pos _ hκ')
    have hmass_add :
        loopWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') ξ +
            (completeLoopMeasure d κ' {ξ}ᶜ).toReal =
          (completeLoopMeasure d κ' Set.univ).toReal := by
      have hpart := measure_add_measure_compl (μ := completeLoopMeasure d κ')
        (s := {ξ}) MeasurableSet.of_discrete
      have hsing : (completeLoopMeasure d κ' {ξ}).toReal =
          loopWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') ξ := by
        rw [completeLoopMeasure_def, loopMeasure_singleton,
          ENNReal.toReal_ofReal (loopWeight_nonneg (unitConductance_nonneg _) hweight ξ)]
      rw [← hsing, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hpart]
    rw [hA₁_val, hA₂_val]
    have hlw := loopWeight_of_isSpanningPolygon_completeGraph κ' hξ_sp
    rw [Fintype.card_fin] at hlw
    calc Real.exp (-α * loopWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') ξ) *
            (α * loopWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') ξ) *
            Real.exp (-α * (completeLoopMeasure d κ' {ξ}ᶜ).toReal)
        = α * loopWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') ξ *
            (Real.exp (-α * loopWeight (unitConductance (Fin d)) (constKilling (Fin d) κ') ξ) *
              Real.exp (-α * (completeLoopMeasure d κ' {ξ}ᶜ).toReal)) := by ring
      _ = α * (1 / ((d : ℝ) - 1 + κ')) ^ d *
            Real.exp (-α * (completeLoopMeasure d κ' Set.univ).toReal) := by
          rw [← Real.exp_add, ← mul_add, hmass_add, hlw]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hP_card, nsmul_eq_mul]
  ring

/-- Total loop-measure mass on `K_d` with shifted killing `n - d + κ` vanishes as `n → ∞`. -/
private lemma tendsto_completeLoopMeasure_univ_zero {d : ℕ} (hd : 1 ≤ d) (κ : ℝ) :
    Tendsto (fun n : ℕ ↦ (completeLoopMeasure d ((n : ℝ) - (d : ℝ) + κ) Set.univ).toReal)
      atTop (𝓝 0) := by
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hdet_tend : Tendsto
      (fun n : ℕ ↦
        (1 - transMatrix (unitConductance (Fin d))
          (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ))).det)
      atTop (𝓝 1) := by
    have hdet_eq : ∀ᶠ n : ℕ in atTop,
        (1 - transMatrix (unitConductance (Fin d))
          (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ))).det =
        (((n : ℝ) + κ) / ((n : ℝ) + κ - 1)) ^ (d - 1) *
          (((n : ℝ) - (d : ℝ) + κ) / ((n : ℝ) + κ - 1)) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (max ((d : ℝ) - κ + 1) (1 - κ + 1))
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : max ((d : ℝ) - κ + 1) (1 - κ + 1) < (n : ℝ) :=
        hN.trans_le (Nat.cast_le.mpr hn)
      have hκ'_pos : 0 < (n : ℝ) - (d : ℝ) + κ := by
        linarith [le_max_left ((d : ℝ) - κ + 1) (1 - κ + 1)]
      have hden_pos : 0 < (n : ℝ) + κ - 1 := by
        linarith [le_max_right ((d : ℝ) - κ + 1) (1 - κ + 1)]
      have hL : killedLaplacian (unitConductance (Fin d))
          (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ)) =
          Matrix.diagonal (vertexWeight (unitConductance (Fin d))
            (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ))) *
          (1 - transMatrix (unitConductance (Fin d))
            (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ))) :=
        killedLaplacian_eq_diagonal_mul_one_sub fun x ↦ by
          rw [vertexWeight_completeGraph, Fintype.card_fin]
          have : (d : ℝ) - 1 + ((n : ℝ) - (d : ℝ) + κ) = (n : ℝ) + κ - 1 := by ring
          rw [this]
          exact hden_pos.ne'
      have hdetL := congrArg Matrix.det hL
      rw [Matrix.det_mul, Matrix.det_diagonal] at hdetL
      have hdiag : (∏ x : Fin d, vertexWeight (unitConductance (Fin d))
          (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ)) x) = ((n : ℝ) + κ - 1) ^ d := by
        have hpt : ∀ x : Fin d, vertexWeight (unitConductance (Fin d))
            (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ)) x = (n : ℝ) + κ - 1 := fun x ↦ by
          rw [vertexWeight_completeGraph, Fintype.card_fin]; ring
        rw [Finset.prod_congr rfl fun x _ ↦ hpt x, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      have hLdet : (killedLaplacian (unitConductance (Fin d))
          (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ))).det =
          ((n : ℝ) + κ) ^ (d - 1) * ((n : ℝ) - (d : ℝ) + κ) := by
        rw [killedLaplacian_completeGraph, Fintype.card_fin, sub_eq_add_neg,
          show -onesMatrix (Fin d) = (-1 : ℝ) • onesMatrix (Fin d) by simp,
          det_smul_one_add_smul_onesMatrix, Fintype.card_fin]
        congr 1 <;> ring
      rw [hdiag, hLdet] at hdetL
      have hpow : ((n : ℝ) + κ - 1) ^ d = ((n : ℝ) + κ - 1) ^ (d - 1) * ((n : ℝ) + κ - 1) := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      have hne1 : ((n : ℝ) + κ - 1) ^ (d - 1) ≠ 0 := pow_ne_zero _ hden_pos.ne'
      rw [hpow] at hdetL
      rw [div_pow]
      field_simp [hne1, hden_pos.ne']
      linarith
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + κ) / ((n : ℝ) + κ - 1)) atTop (𝓝 1) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + κ - 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds))
      rw [add_zero] at ht
      refine ht.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 - κ + 1)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hden : (n : ℝ) + κ - 1 ≠ 0 := by
        have := hN.trans_le (Nat.cast_le.mpr hn)
        linarith
      field_simp [hden]
      ring
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (d : ℝ) + κ) / ((n : ℝ) + κ - 1)) atTop (𝓝 1) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((d : ℝ) - 1) / ((n : ℝ) + κ - 1)) atTop
          (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds))
      rw [sub_zero] at ht
      refine ht.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 - κ + 1)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hden : (n : ℝ) + κ - 1 ≠ 0 := by
        have := hN.trans_le (Nat.cast_le.mpr hn)
        linarith
      field_simp [hden]
      ring
    have hprod : Tendsto
        (fun n : ℕ ↦
          (((n : ℝ) + κ) / ((n : ℝ) + κ - 1)) ^ (d - 1) *
            (((n : ℝ) - (d : ℝ) + κ) / ((n : ℝ) + κ - 1)))
        atTop (𝓝 1) := by
      simpa only [one_pow, mul_one] using (h1.pow (d - 1)).mul h2
    exact hprod.congr' (hdet_eq.mono fun _ h ↦ h.symm)
  have hlog : Tendsto (fun n : ℕ ↦ -Real.log (1 - transMatrix (unitConductance (Fin d))
      (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ))).det) atTop (𝓝 0) := by
    simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hdet_tend).neg
  refine hlog.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℝ) - κ + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hκ'_pos : 0 < (n : ℝ) - (d : ℝ) + κ := by
    have := hN.trans_le (Nat.cast_le.mpr hn)
    linarith
  have hmass := loopMeasure_univ_eq_neg_log_det (SimpleGraph.completeGraph (Fin d))
    (connected_completeGraph _) (unitConductance_symm _) (unitConductance_nonneg _)
    (unitConductance_pos_iff_adj _) (constKilling_nonneg _ hκ'_pos.le)
    (exists_constKilling_pos _ hκ'_pos)
  have hnn : 0 ≤ -Real.log (1 - transMatrix (unitConductance (Fin d))
      (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ))).det := by
    have hs := hasSum_loopWeight_univ_eq_neg_log_det (SimpleGraph.completeGraph (Fin d))
      (connected_completeGraph _) (unitConductance_symm _) (unitConductance_nonneg _)
      (unitConductance_pos_iff_adj _) (constKilling_nonneg _ hκ'_pos.le)
      (exists_constKilling_pos _ hκ'_pos)
    rw [← hs.tsum_eq]
    exact tsum_nonneg fun ξ ↦ loopWeight_nonneg (unitConductance_nonneg _)
      (vertexWeight_pos (SimpleGraph.completeGraph (Fin d)) (connected_completeGraph _)
        (unitConductance_nonneg _) (unitConductance_pos_iff_adj _)
        (constKilling_nonneg _ hκ'_pos.le) (exists_constKilling_pos _ hκ'_pos)) ξ
  rw [completeLoopMeasure_def, hmass, ENNReal.toReal_ofReal hnn]

/-- Asymptotic of the single-spanning-polygon event probability on `K_d` (`2 ≤ d`) with shifted
killing `n - d + κ`: `P(SingleSpanningPolygonEvent) / (α (d - 1)! n^(-d)) → 1`. -/
theorem tendsto_prob_singleSpanningPolygonEvent_div {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α)
    (κ : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
            (SingleSpanningPolygonEvent (Fin d)) /
          (α * ((d - 1).factorial : ℝ) * ((n : ℝ) ^ d)⁻¹))
      atTop (𝓝 1) := by
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + κ - 1)) ^ d) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + κ - 1) / (n : ℝ)) atTop (𝓝 1) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (κ - 1) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
      ring
    have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + κ - 1) / (n : ℝ))⁻¹) atTop (𝓝 1⁻¹) :=
      h1.inv₀ one_ne_zero
    simp only [inv_div, inv_one] at hinv
    simpa [one_pow] using hinv.pow d
  have hexp : Tendsto
      (fun n : ℕ ↦ Real.exp (-α * (completeLoopMeasure d ((n : ℝ) - (d : ℝ) + κ) Set.univ).toReal))
      atTop (𝓝 1) := by
    have hneg : Tendsto
        (fun n : ℕ ↦ -α * (completeLoopMeasure d ((n : ℝ) - (d : ℝ) + κ) Set.univ).toReal)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_completeLoopMeasure_univ_zero (by omega : 1 ≤ d) κ).const_mul (-α)
    exact Real.exp_zero ▸ ((Real.continuous_exp.tendsto 0).comp hneg)
  have hmul : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + κ - 1)) ^ d *
        Real.exp (-α * (completeLoopMeasure d ((n : ℝ) - (d : ℝ) + κ) Set.univ).toReal))
      atTop (𝓝 1) := by
    simpa [mul_one] using hratio.mul hexp
  refine hmul.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((d : ℝ) - κ + 1) (1 - κ + 1))
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hlt : max ((d : ℝ) - κ + 1) (1 - κ + 1) < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
  have hκ'_pos : 0 < (n : ℝ) - (d : ℝ) + κ := by
    linarith [le_max_left ((d : ℝ) - κ + 1) (1 - κ + 1)]
  have hden_pos : 0 < (n : ℝ) + κ - 1 := by
    linarith [le_max_right ((d : ℝ) - κ + 1) (1 - κ + 1)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right _ _) hn))
  rw [prob_singleSpanningPolygonEvent_completeLoopEnsemble hd hα hκ'_pos]
  have hden_eq : (d : ℝ) - 1 + ((n : ℝ) - (d : ℝ) + κ) = (n : ℝ) + κ - 1 := by ring
  rw [hden_eq, one_div_pow, div_pow]
  have hfac_ne : ((d - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_ne : ((n : ℝ) ^ d) ≠ 0 := pow_ne_zero d hn_pos.ne'
  have hden_ne : ((n : ℝ) + κ - 1) ^ d ≠ 0 := pow_ne_zero d hden_pos.ne'
  field_simp [hα.ne', hfac_ne, hpow_ne, hden_ne]

/-- Asymptotic equivalence of single-cluster connectedness and the single-spanning-polygon event on
an isolated `d`-set (`2 ≤ d`, line 229):
`P_{K_d, n - d + κ}(C_α = ⊤) / P_{K_d, n - d + κ}(SingleSpanningPolygonEvent) → 1`. -/
theorem tendsto_prob_connected_div_prob_singleSpanningPolygon {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ} (hα : 0 < α) (κ : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
            {ω | clusterPartition (SimpleGraph.completeGraph (Fin d)) ω = ⊤} /
          (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
            (SingleSpanningPolygonEvent (Fin d)))
      atTop (𝓝 1) := by
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨C, hC_pos, htail⟩ := eventually_prob_add_one_le_loopConfigSize_le hd hα κ
  have hsp_asymp := tendsto_prob_singleSpanningPolygonEvent_div hd hα κ
  have hratio_zero : Tendsto
      (fun n : ℕ ↦
        (C / ((n : ℝ) + κ - 1) ^ (d + 1)) /
          (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
            (SingleSpanningPolygonEvent (Fin d)))
      atTop (𝓝 0) := by
    have hinv_n : Tendsto
        (fun n : ℕ ↦
          (C / (α * ((d - 1).factorial : ℝ))) *
            (((n : ℝ) / ((n : ℝ) + κ - 1)) ^ d * (1 / ((n : ℝ) + κ - 1))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + κ - 1)) ^ d) atTop (𝓝 1) := by
        have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + κ - 1) / (n : ℝ)) atTop (𝓝 1) := by
          have hs : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (κ - 1) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          rw [add_zero] at hs
          refine hs.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]; ring
        have hinv := ht.inv₀ one_ne_zero
        simp only [inv_div, inv_one] at hinv
        simpa [one_pow] using hinv.pow d
      have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + κ - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
      simpa [mul_zero] using (h1.mul h2).const_mul (C / (α * ((d - 1).factorial : ℝ)))
    have hquot : Tendsto
        (fun n : ℕ ↦
          ((C / (α * ((d - 1).factorial : ℝ))) *
            (((n : ℝ) / ((n : ℝ) + κ - 1)) ^ d * (1 / ((n : ℝ) + κ - 1)))) /
          ((completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
            (SingleSpanningPolygonEvent (Fin d)) /
            (α * ((d - 1).factorial : ℝ) * ((n : ℝ) ^ d)⁻¹)))
        atTop (𝓝 (0 / 1)) := hinv_n.div hsp_asymp one_ne_zero
    rw [zero_div] at hquot
    refine hquot.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 - κ + 1)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hden_pos : 0 < (n : ℝ) + κ - 1 := by
      have := hN.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      (le_trans (le_max_right _ _) hn))
    have hfac_ne : ((d - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [pow_succ, div_pow]
    field_simp [hα.ne', hfac_ne, hden_pos.ne', hn_pos.ne']
  have hupper : Tendsto
      (fun n : ℕ ↦
        1 + (C / ((n : ℝ) + κ - 1) ^ (d + 1)) /
          (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
            (SingleSpanningPolygonEvent (Fin d)))
      atTop (𝓝 1) := by
    simpa [add_zero] using tendsto_const_nhds.add hratio_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℝ) - κ + 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hκ'_pos : 0 < (n : ℝ) - (d : ℝ) + κ := by
      have := hN.trans_le (Nat.cast_le.mpr hn)
      linarith
    have hsp_pos : 0 < (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
        (SingleSpanningPolygonEvent (Fin d)) := by
      rw [prob_singleSpanningPolygonEvent_completeLoopEnsemble hd hα hκ'_pos]
      have hden_pos : 0 < (d : ℝ) - 1 + ((n : ℝ) - (d : ℝ) + κ) := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    rw [one_le_div hsp_pos]
    exact measureReal_mono (fun ω hω ↦ clusterPartition_eq_top_of_mem_singleSpanningPolygonEvent hω)
  · obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℝ) - κ + 1)
    filter_upwards [eventually_ge_atTop N, htail] with n hn htail_n
    have hκ'_pos : 0 < (n : ℝ) - (d : ℝ) + κ := by
      have := hN.trans_le (Nat.cast_le.mpr hn)
      linarith
    let μ := completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α
    have hsp_pos : 0 < μ.real (SingleSpanningPolygonEvent (Fin d)) := by
      rw [prob_singleSpanningPolygonEvent_completeLoopEnsemble hd hα hκ'_pos]
      have hden_pos : 0 < (d : ℝ) - 1 + ((n : ℝ) - (d : ℝ) + κ) := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    have hae_fin := ae_finite_support_poissonLoopEnsemble (SimpleGraph.completeGraph (Fin d)) α
      (connected_completeGraph _) (unitConductance_symm _) (unitConductance_nonneg _)
      (unitConductance_pos_iff_adj _) (constKilling_nonneg _ hκ'_pos.le)
      (exists_constKilling_pos _ hκ'_pos)
    have hsub_ae : {ω | clusterPartition (SimpleGraph.completeGraph (Fin d)) ω = ⊤} ≤ᵐ[μ]
        SingleSpanningPolygonEvent (Fin d) ∪ {ω | d + 1 ≤ loopConfigSize ω} := by
      filter_upwards [hae_fin] with ω hfin hconn
      rcases singleSpanningPolygon_or_add_one_le_loopConfigSize (by simpa using hd) hfin hconn with
        h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa using h2)
    have hconn_le : μ.real {ω | clusterPartition (SimpleGraph.completeGraph (Fin d)) ω = ⊤} ≤
        μ.real (SingleSpanningPolygonEvent (Fin d)) + C / ((n : ℝ) + κ - 1) ^ (d + 1) := by
      have h1 : μ {ω | clusterPartition (SimpleGraph.completeGraph (Fin d)) ω = ⊤} ≤
          μ (SingleSpanningPolygonEvent (Fin d)) + μ {ω | d + 1 ≤ loopConfigSize ω} :=
        (measure_mono_ae hsub_ae).trans (measure_union_le _ _)
      have h2 : μ.real {ω | clusterPartition (SimpleGraph.completeGraph (Fin d)) ω = ⊤} ≤
          μ.real (SingleSpanningPolygonEvent (Fin d)) +
            μ.real {ω | d + 1 ≤ loopConfigSize ω} := by
        simp only [measureReal_def]
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          h1
      linarith
    calc μ.real {ω | clusterPartition (SimpleGraph.completeGraph (Fin d)) ω = ⊤} /
          μ.real (SingleSpanningPolygonEvent (Fin d))
        ≤ (μ.real (SingleSpanningPolygonEvent (Fin d)) + C / ((n : ℝ) + κ - 1) ^ (d + 1)) /
            μ.real (SingleSpanningPolygonEvent (Fin d)) :=
          div_le_div_of_nonneg_right hconn_le hsp_pos.le
      _ = 1 + (C / ((n : ℝ) + κ - 1) ^ (d + 1)) /
            μ.real (SingleSpanningPolygonEvent (Fin d)) := by
          rw [add_div, div_self hsp_pos.ne']

/-- Asymptotic equivalence of the order-`d` exponential-Gamma cumulant `c_d^(α)` for `2 ≤ d`:
`c_d^(α) / (α (d - 1)! n^(-d)) → 1` as `n → ∞`. -/
theorem tendsto_expGammaCumulant_div {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (κ : ℝ) :
    Tendsto
      (fun n : ℕ ↦ expGammaCumulant α n κ d / (α * ((d - 1).factorial : ℝ) * ((n : ℝ) ^ d)⁻¹))
      atTop (𝓝 1) := by
  have h1 := tendsto_expGammaMoment_atTop hα κ d
  have h2 := tendsto_prob_connected_div_prob_singleSpanningPolygon hd hα κ
  have h3 := tendsto_prob_singleSpanningPolygonEvent_div hd hα κ
  have hprod : Tendsto
      (fun n : ℕ ↦
        expGammaMoment α n κ d *
          ((completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
              {ω | clusterPartition (SimpleGraph.completeGraph (Fin d)) ω = ⊤} /
            (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
              (SingleSpanningPolygonEvent (Fin d))) *
          ((completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
              (SingleSpanningPolygonEvent (Fin d)) /
            (α * ((d - 1).factorial : ℝ) * ((n : ℝ) ^ d)⁻¹)))
      atTop (𝓝 (1 * 1 * 1)) := (h1.mul h2).mul h3
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℝ) - κ + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hκ'_pos : 0 < (n : ℝ) - (d : ℝ) + κ := by
    have := hN.trans_le (Nat.cast_le.mpr hn)
    linarith
  have hsp_pos : 0 < (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
      (SingleSpanningPolygonEvent (Fin d)) := by
    rw [prob_singleSpanningPolygonEvent_completeLoopEnsemble hd hα hκ'_pos]
    have hden_pos : 0 < (d : ℝ) - 1 + ((n : ℝ) - (d : ℝ) + κ) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hconn_eq := prob_clusterPartition_eq_top_completeLoopEnsemble (n := d) (by omega) hα hκ'_pos
  rw [expGammaCumulant_shift, expGammaMoment_shift] at hconn_eq
  have hm_pos : 0 < expGammaMoment α n κ d :=
    expGammaMoment_pos hα (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (by linarith)
  rw [hconn_eq]
  field_simp [hsp_pos.ne', hm_pos.ne']

/-- Disproof of the cumulant asymptotic at `d = 1`: `c_1^(α) = m_1^(α) → 1`, so
`c_1^(α) / (α · 0! · n^(-1))` diverges and does not tend to `1`. -/
theorem not_tendsto_expGammaCumulant_one_div {α : ℝ} (hα : 0 < α) (κ : ℝ) :
    ¬ Tendsto
      (fun n : ℕ ↦
        expGammaCumulant α n κ 1 / (α * ((1 - 1).factorial : ℝ) * ((n : ℝ) ^ 1)⁻¹))
      atTop (𝓝 1) := by
  intro ht
  have hmul : Tendsto
      (fun n : ℕ ↦
        (expGammaCumulant α n κ 1 / (α * ((1 - 1).factorial : ℝ) * ((n : ℝ) ^ 1)⁻¹)) *
          (α * ((1 - 1).factorial : ℝ) * ((n : ℝ) ^ 1)⁻¹))
      atTop (𝓝 (1 * 0)) := by
    refine ht.mul ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) atTop (𝓝 0) := by
      simpa only [pow_one, one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hinv.const_mul (α * ((1 - 1).factorial : ℝ))
  rw [mul_zero] at hmul
  have hcongr : Tendsto (fun n : ℕ ↦ expGammaCumulant α n κ 1) atTop (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden : α * ((1 - 1).factorial : ℝ) * ((n : ℝ) ^ 1)⁻¹ ≠ 0 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hα.ne', hn0]
    exact div_mul_cancel₀ _ hden
  have h1 : Tendsto (fun n : ℕ ↦ expGammaCumulant α n κ 1) atTop (𝓝 1) := by
    simpa only [expGammaCumulant_one] using tendsto_expGammaMoment_atTop hα κ 1
  exact zero_ne_one (tendsto_nhds_unique hcongr h1)

end SpanningPolygonsAndCumulant


end Papers.arxiv_2504_16976
