module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giordano Colli, "Monitoring graph edges via
   shortest paths: computational complexity and approximation algorithms", arXiv:2506.12021,
   https://arxiv.org/abs/2506.12021. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12021.Gadget
public import Papers.arxiv_2506_12021.Verifier

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.Sublists

/-!
# Polynomial-Time Encoded Gadgets (`arXiv:2506.12021`)

Executable `Cslib.Complexity.Graph` constructions for:
* `addUniversalGraph H` ($H_s$, `main.tex:178, 323-332`) and cover stripping `stripUniversal`;
* `encodeReplicatedMegGraph F c` (the Section 4.1 / Section 5 `c`-replicated MEG gadget,
  `main.tex:189-196, 335-352`) and minimum-slice extraction `extractBestCopy`.

We establish explicit graph isomorphisms onto `addUniversal H.induced` and
`replicatedMegGadget F.induced c`, exact MEG-number and vertex-cover correspondences, and
`ComputableInPolyTime` proofs under `encGraph`, `encUnary`, and `encList encNat`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2506_12021.addUniversalGraph`, `Papers.arxiv_2506_12021.stripUniversal`
* `Papers.arxiv_2506_12021.encodeReplicatedMegGraph`, `Papers.arxiv_2506_12021.extractBestCopy`

## Main results

* `Papers.arxiv_2506_12021.addUniversalGraph_iso`,
  `Papers.arxiv_2506_12021.vertexCoverNum_addUniversalGraph`,
  `Papers.arxiv_2506_12021.computableInPolyTime_addUniversalGraph`
* `Papers.arxiv_2506_12021.encodeReplicatedMegGraph_iso`,
  `Papers.arxiv_2506_12021.megNum_encodeReplicatedMegGraph_addUniversal`,
  `Papers.arxiv_2506_12021.extractBestCopy_isCover_and_bound`,
  `Papers.arxiv_2506_12021.computableInPolyTime_encodeReplicatedMegGraph`,
  `Papers.arxiv_2506_12021.computableInPolyTime_extractBestCopy`
-/

public section

namespace Papers.arxiv_2506_12021

open PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encoded Universal-Vertex Augmentation (`addUniversalGraph`) -/

/-- Executable `Cslib.Complexity.Graph` adding universal vertex `0` to `H` (shifting all declared
vertices of `H` by `+ 1`). -/
def addUniversalGraph (H : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  ⟨0 :: H.distinctVertices.map (· + 1),
    (H.distinctVertices.map fun v => (0, v + 1)) ++
      (VertexCover.declaredEdges H).map fun e => (e.1 + 1, e.2 + 1)⟩

/-- Removing the universal vertex `0` and shifting remaining vertex labels back by `- 1`. -/
def stripUniversal (C : List ℕ) : List ℕ :=
  (C.filter fun x => decide (x ≠ 0)).map (· - 1)

theorem mem_vertices_addUniversalGraph {H : Cslib.Complexity.Graph} {x : ℕ} :
    x ∈ (addUniversalGraph H).vertices ↔ x = 0 ∨ ∃ v ∈ H.vertices, x = v + 1 := by
  simp only [addUniversalGraph, List.mem_cons, List.mem_map,
    Cslib.Complexity.Graph.mem_distinctVertices, eq_comm (a := x)]

theorem nodup_vertices_addUniversalGraph (H : Cslib.Complexity.Graph) :
    (addUniversalGraph H).vertices.Nodup := by
  simp only [addUniversalGraph, List.nodup_cons, List.mem_map]
  refine ⟨fun ⟨_, _, h⟩ => Nat.succ_ne_zero _ h,
    H.nodup_distinctVertices.map fun _ _ h => Nat.succ.inj h⟩

theorem card_vertices_addUniversalGraph (H : Cslib.Complexity.Graph) :
    (addUniversalGraph H).vertices.toFinset.card = H.vertices.toFinset.card + 1 := by
  rw [List.toFinset_card_of_nodup (nodup_vertices_addUniversalGraph H)]
  simp only [addUniversalGraph, List.length_cons, List.length_map,
    Cslib.Complexity.Graph.length_distinctVertices]

private theorem addUniversalGraph_adj_zero_succ {H : Cslib.Complexity.Graph} {v : ℕ}
    (hv : v ∈ H.vertices) :
    (addUniversalGraph H).toSimpleGraph.Adj 0 (v + 1) := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  refine ⟨(Nat.succ_ne_zero v).symm, Or.inl ?_⟩
  simp only [addUniversalGraph, List.mem_append, List.mem_map,
    Cslib.Complexity.Graph.mem_distinctVertices]
  exact Or.inl ⟨v, hv, rfl⟩

private theorem addUniversalGraph_adj_succ_succ {H : Cslib.Complexity.Graph} {u v : ℕ}
    (hu : u ∈ H.vertices) (hv : v ∈ H.vertices) :
    (addUniversalGraph H).toSimpleGraph.Adj (u + 1) (v + 1) ↔ H.toSimpleGraph.Adj u v := by
  simp only [Cslib.Complexity.Graph.toSimpleGraph_adj, addUniversalGraph, List.mem_append,
    List.mem_map, Cslib.Complexity.Graph.mem_distinctVertices, VertexCover.mem_declaredEdges,
    ne_eq, Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨hne, (⟨_, _, h⟩ | ⟨⟨a, b⟩, ⟨hab, _, _⟩, h⟩) |
        (⟨_, _, h⟩ | ⟨⟨a, b⟩, ⟨hab, _, _⟩, h⟩)⟩
    · exact absurd (Prod.mk.inj h).1.symm (Nat.succ_ne_zero u)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact ⟨hne, Or.inl (Nat.succ.inj h1 ▸ Nat.succ.inj h2 ▸ hab)⟩
    · exact absurd (Prod.mk.inj h).1.symm (Nat.succ_ne_zero v)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact ⟨hne, Or.inr (Nat.succ.inj h1 ▸ Nat.succ.inj h2 ▸ hab)⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl (Or.inr ⟨(u, v), ⟨h, hu, hv⟩, rfl⟩)⟩
    · exact ⟨hne, Or.inr (Or.inr ⟨(v, u), ⟨h, hv, hu⟩, rfl⟩)⟩

/-- Explicit graph isomorphism `(addUniversalGraph H).induced ≃g addUniversal H.induced`. -/
noncomputable def addUniversalGraph_iso (H : Cslib.Complexity.Graph) :
    (addUniversalGraph H).induced ≃g addUniversal H.induced where
  toFun := fun ⟨x, hx⟩ =>
    match x, hx with
    | 0, _ => none
    | v + 1, hv => some ⟨v, by
        rcases mem_vertices_addUniversalGraph.1 hv with h0 | ⟨w, hw, hEq⟩
        · exact absurd h0 (Nat.succ_ne_zero v)
        · exact Nat.succ.inj hEq ▸ hw⟩
  invFun := fun
    | none => ⟨0, mem_vertices_addUniversalGraph.2 (Or.inl rfl)⟩
    | some ⟨v, hv⟩ => ⟨v + 1, mem_vertices_addUniversalGraph.2 (Or.inr ⟨v, hv, rfl⟩)⟩
  left_inv := by
    rintro ⟨x, hx⟩
    cases x with
    | zero => rfl
    | succ v => rfl
  right_inv := by
    rintro (⟨⟩ | ⟨v, hv⟩) <;> rfl
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    cases a with
    | zero =>
      cases b with
      | zero =>
        simp only [Equiv.coe_fn_mk, Cslib.Complexity.Graph.induced_adj,
          Cslib.Complexity.Graph.toSimpleGraph_adj, ne_eq, not_true_eq_false, false_and, iff_false]
        exact (addUniversal H.induced).loopless.irrefl none
      | succ v =>
        have hv : v ∈ H.vertices := by
          rcases mem_vertices_addUniversalGraph.1 hb with h0 | ⟨w, hw, hEq⟩
          · exact absurd h0 (Nat.succ_ne_zero v)
          · exact Nat.succ.inj hEq ▸ hw
        simp only [Equiv.coe_fn_mk, addUniversal_adj_none_some, Cslib.Complexity.Graph.induced_adj,
          addUniversalGraph_adj_zero_succ hv]
    | succ u =>
      have hu : u ∈ H.vertices := by
        rcases mem_vertices_addUniversalGraph.1 ha with h0 | ⟨w, hw, hEq⟩
        · exact absurd h0 (Nat.succ_ne_zero u)
        · exact Nat.succ.inj hEq ▸ hw
      cases b with
      | zero =>
        simp only [Equiv.coe_fn_mk, addUniversal_adj_some_none, Cslib.Complexity.Graph.induced_adj]
        exact ⟨fun _ => (addUniversalGraph_adj_zero_succ hu).symm, fun _ => trivial⟩
      | succ v =>
        have hv : v ∈ H.vertices := by
          rcases mem_vertices_addUniversalGraph.1 hb with h0 | ⟨w, hw, hEq⟩
          · exact absurd h0 (Nat.succ_ne_zero v)
          · exact Nat.succ.inj hEq ▸ hw
        simp only [Equiv.coe_fn_mk, addUniversal_adj_some_some, Cslib.Complexity.Graph.induced_adj]
        exact (addUniversalGraph_adj_succ_succ hu hv).symm

theorem connected_addUniversalGraph (H : Cslib.Complexity.Graph) :
    (addUniversalGraph H).induced.Connected :=
  (addUniversalGraph_iso H).symm.connected_iff.1 (connected_addUniversal H.induced)

theorem edist_addUniversalGraph_le_two (H : Cslib.Complexity.Graph)
    (x y : {v // v ∈ (addUniversalGraph H).vertices}) :
    (addUniversalGraph H).induced.edist x y ≤ 2 := by
  rw [← (addUniversalGraph_iso H).edist_eq x y]
  exact edist_addUniversal_le_two H.induced _ _

/-- On any graph `H` with at least one declared vertex, adding a universal vertex increases
`Cslib.Complexity.Graph.vertexCoverNum` by exactly `1`. -/
theorem vertexCoverNum_addUniversalGraph (H : Cslib.Complexity.Graph) (hne : H.vertices ≠ []) :
    (addUniversalGraph H).vertexCoverNum = H.vertexCoverNum + 1 := by
  apply le_antisymm
  · apply Cslib.Complexity.Graph.vertexCoverNum_le_of_mem_VertexCover
    rw [Cslib.Complexity.mem_VertexCover_iff_mk]
    have hmem := Cslib.Complexity.Graph.vertexCoverNum_mem_VertexCover H
    rw [Cslib.Complexity.mem_VertexCover_iff_mk] at hmem
    obtain ⟨S, hSV, hScov, hScard⟩ := hmem
    refine ⟨insert 0 (S.image (· + 1)), ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact mem_vertices_addUniversalGraph.2 (Or.inl rfl)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx'
        exact mem_vertices_addUniversalGraph.2 (Or.inr ⟨v, hSV v hv, rfl⟩)
    · intro x hx y hy hxy
      cases x with
      | zero => exact Or.inl (Finset.mem_insert_self 0 _)
      | succ u =>
        cases y with
        | zero => exact Or.inr (Finset.mem_insert_self 0 _)
        | succ v =>
          have hu : u ∈ H.vertices := by
            rcases mem_vertices_addUniversalGraph.1 hx with h0 | ⟨w, hw, hEq⟩
            · exact absurd h0 (Nat.succ_ne_zero u)
            · exact Nat.succ.inj hEq ▸ hw
          have hv : v ∈ H.vertices := by
            rcases mem_vertices_addUniversalGraph.1 hy with h0 | ⟨w, hw, hEq⟩
            · exact absurd h0 (Nat.succ_ne_zero v)
            · exact Nat.succ.inj hEq ▸ hw
          have huv := (addUniversalGraph_adj_succ_succ hu hv).1 hxy
          rcases hScov u hu v hv huv with huS | hvS
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huS))
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hvS))
    · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Nat.succ_injective, hScard]
      simp
  · have hmem := Cslib.Complexity.Graph.vertexCoverNum_mem_VertexCover (addUniversalGraph H)
    rw [Cslib.Complexity.mem_VertexCover_iff_mk] at hmem
    obtain ⟨C, hCV, hCcov, hCcard⟩ := hmem
    rw [← hCcard]
    by_cases h0 : 0 ∈ C
    · let S : Finset ℕ := (C.erase 0).image (· - 1)
      have hSmem : (⟨H, S.card⟩ : VertexCoverInstance) ∈ VertexCover := by
        rw [Cslib.Complexity.mem_VertexCover_iff_mk]
        refine ⟨S, ?_, ?_, rfl⟩
        · intro v hv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
          have hx0 : x ≠ 0 := (Finset.mem_erase.1 hx).1
          rcases mem_vertices_addUniversalGraph.1 (hCV x (Finset.mem_erase.1 hx).2) with
            rfl | ⟨w, hw, rfl⟩
          · exact absurd rfl hx0
          · simpa using hw
        · intro u hu v hv huv
          have hxy : (addUniversalGraph H).toSimpleGraph.Adj (u + 1) (v + 1) :=
            (addUniversalGraph_adj_succ_succ hu hv).2 huv
          rcases hCcov (u + 1) (mem_vertices_addUniversalGraph.2 (Or.inr ⟨u, hu, rfl⟩))
              (v + 1) (mem_vertices_addUniversalGraph.2 (Or.inr ⟨v, hv, rfl⟩)) hxy with
            huC | hvC
          · exact Or.inl (Finset.mem_image.2 ⟨u + 1,
              Finset.mem_erase.2 ⟨Nat.succ_ne_zero u, huC⟩, by simp⟩)
          · exact Or.inr (Finset.mem_image.2 ⟨v + 1,
              Finset.mem_erase.2 ⟨Nat.succ_ne_zero v, hvC⟩, by simp⟩)
      have hle := Cslib.Complexity.Graph.vertexCoverNum_le_of_mem_VertexCover hSmem
      have hScard : S.card ≤ C.card - 1 := by
        calc
          S.card ≤ (C.erase 0).card := Finset.card_image_le
          _ = C.card - 1 := Finset.card_erase_of_mem h0
      have hpos : 1 ≤ C.card := Finset.card_pos.2 ⟨0, h0⟩
      omega
    · have hall : ∀ v ∈ H.vertices, v + 1 ∈ C := fun v hv =>
        (hCcov 0 (mem_vertices_addUniversalGraph.2 (Or.inl rfl))
          (v + 1) (mem_vertices_addUniversalGraph.2 (Or.inr ⟨v, hv, rfl⟩))
          (addUniversalGraph_adj_zero_succ hv)).resolve_left h0
      have hsub : H.vertices.toFinset.image (· + 1) ⊆ C := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        exact hall v (List.mem_toFinset.1 hv)
      have hVleC : H.vertices.toFinset.card ≤ C.card := by
        calc
          H.vertices.toFinset.card = (H.vertices.toFinset.image (· + 1)).card :=
            (Finset.card_image_of_injective _ Nat.succ_injective).symm
          _ ≤ C.card := Finset.card_le_card hsub
      obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil H.vertices hne
      let S : Finset ℕ := H.vertices.toFinset.erase v₀
      have hSmem : (⟨H, S.card⟩ : VertexCoverInstance) ∈ VertexCover := by
        rw [Cslib.Complexity.mem_VertexCover_iff_mk]
        refine ⟨S, fun v hv => List.mem_toFinset.1 (Finset.mem_erase.1 hv).2, ?_, rfl⟩
        intro u hu v hv huv
        by_cases hu0 : u = v₀
        · right
          refine Finset.mem_erase.2 ⟨?_, List.mem_toFinset.2 hv⟩
          rintro rfl
          exact huv.ne hu0
        · exact Or.inl (Finset.mem_erase.2 ⟨hu0, List.mem_toFinset.2 hu⟩)
      have hle := Cslib.Complexity.Graph.vertexCoverNum_le_of_mem_VertexCover hSmem
      have hScard : S.card + 1 = H.vertices.toFinset.card :=
        Finset.card_erase_add_one (List.mem_toFinset.2 hv₀)
      omega

/-- Stripping vertex `0` from a valid vertex cover `C` of `addUniversalGraph H` gives a valid
vertex cover of `H` of length at most `C.length` (and cardinality at most `C.toFinset.card`). -/
theorem stripUniversal_isCover {H : Cslib.Complexity.Graph} {C : List ℕ}
    (hCV : ∀ x ∈ C, x ∈ (addUniversalGraph H).vertices)
    (hCcov : VertexCover.isCover (addUniversalGraph H) C = true) :
    (∀ v ∈ stripUniversal C, v ∈ H.vertices) ∧
      VertexCover.isCover H (stripUniversal C) = true ∧
      (stripUniversal C).length ≤ C.length ∧
      (stripUniversal C).toFinset.card ≤ C.toFinset.card := by
  rw [VertexCover.isCover_eq_true_iff] at hCcov ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    simp only [stripUniversal, List.mem_map, List.mem_filter, decide_eq_true_eq] at hv
    obtain ⟨x, ⟨hxC, hx0⟩, rfl⟩ := hv
    rcases mem_vertices_addUniversalGraph.1 (hCV x hxC) with rfl | ⟨w, hw, rfl⟩
    · exact absurd rfl hx0
    · simpa using hw
  · intro u hu v hv huv
    have hxy := (addUniversalGraph_adj_succ_succ hu hv).2 huv
    rcases hCcov (u + 1) (mem_vertices_addUniversalGraph.2 (Or.inr ⟨u, hu, rfl⟩))
        (v + 1) (mem_vertices_addUniversalGraph.2 (Or.inr ⟨v, hv, rfl⟩)) hxy with
      huC | hvC
    · left
      simp only [stripUniversal, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨u + 1, ⟨huC, Nat.succ_ne_zero u⟩, by simp⟩
    · right
      simp only [stripUniversal, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨v + 1, ⟨hvC, Nat.succ_ne_zero v⟩, by simp⟩
  · simp only [stripUniversal, List.length_map]
    exact List.length_filter_le _ _
  · have hsub : (stripUniversal C).toFinset ⊆ C.toFinset.image (· - 1) := by
      intro v hv
      simp only [stripUniversal, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hv
      obtain ⟨x, ⟨hxC, _⟩, rfl⟩ := hv
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 hxC)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

@[fun_prop]
theorem computableInPolyTime_addUniversalGraph :
    ComputableInPolyTime addUniversalGraph encGraph encGraph := by
  unfold addUniversalGraph
  have hshift : ComputableInPolyTime (fun v : ℕ => v + 1) encNat encNat :=
    binary_add' id' (const 1)
  have hvs : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => 0 :: H.distinctVertices.map (· + 1))
      encGraph (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun H : Cslib.Complexity.Graph => H.distinctVertices.map (· + 1))
        encGraph (encList encNat) :=
      mapWithInput Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
        (hshift.comp' (snd encGraph encNat))
    exact (cons encNat).comp' ((const 0).prod hmap)
  have he1 : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => H.distinctVertices.map fun v => (0, v + 1))
      encGraph (encList (encPair encNat encNat)) :=
    mapWithInput Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
      ((const 0).prod (hshift.comp' (snd encGraph encNat)))
  have he2 : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph =>
        (VertexCover.declaredEdges H).map fun e => (e.1 + 1, e.2 + 1))
      encGraph (encList (encPair encNat encNat)) := by
    have hstep : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => (p.2.1 + 1, p.2.2 + 1))
        (encPair encGraph (encPair encNat encNat)) (encPair encNat encNat) :=
      (binary_add'
        ((fst encNat encNat).comp' (snd encGraph (encPair encNat encNat))) (const 1)).prod
        (binary_add'
          ((snd encNat encNat).comp' (snd encGraph (encPair encNat encNat))) (const 1))
    exact mapWithInput VertexCover.computableInPolyTime_declaredEdges hstep
  have hes : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph =>
        (H.distinctVertices.map fun v => (0, v + 1)) ++
          (VertexCover.declaredEdges H).map fun e => (e.1 + 1, e.2 + 1))
      encGraph (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp' (he1.prod he2)
  exact encGraph_mk_polyTime hvs hes

@[fun_prop]
theorem computableInPolyTime_stripUniversal :
    ComputableInPolyTime stripUniversal (encList encNat) (encList encNat) := by
  unfold stripUniversal
  have hfilt : ComputableInPolyTime
      (fun C : List ℕ => C.filter fun x => decide (x ≠ 0))
      (encList encNat) (encList encNat) :=
    filter (bool_not.comp' (decide_eq' id' (const 0)))
  have hsub : ComputableInPolyTime (fun x : ℕ => x - 1) encNat encNat :=
    binary_sub' id' (const 1)
  exact mapWithInput hfilt (hsub.comp' (snd (encList encNat) encNat))

/-! ### Encoded `c`-Replicated MEG Gadget (`encodeReplicatedMegGraph`) -/

/-- Vertex label of `MegVertex.prime v` in `encodeReplicatedMegGraph F c`. -/
def megPrimeCode (c v : ℕ) : ℕ := (c + 2) * v + 2

/-- Vertex label of `MegVertex.dprime v` in `encodeReplicatedMegGraph F c`. -/
def megDprimeCode (c v : ℕ) : ℕ := (c + 2) * v + 3

/-- Vertex label of `MegVertex.copy i v` in `encodeReplicatedMegGraph F c` (for `i < c`). -/
def megCopyCode (c i v : ℕ) : ℕ := (c + 2) * v + i + 4

/-- Encode any `MegVertex {v // v ∈ F.vertices} c` as a natural number label. -/
def encodeMegVertex {F : Cslib.Complexity.Graph} {c : ℕ} :
    MegVertex {v // v ∈ F.vertices} c → ℕ
  | .star => 0
  | .starPrime => 1
  | .prime v => megPrimeCode c v.1
  | .dprime v => megDprimeCode c v.1
  | .copy i v => megCopyCode c i.1 v.1

theorem encodeMegVertex_injective {F : Cslib.Complexity.Graph} {c : ℕ} :
    Function.Injective (encodeMegVertex (F := F) (c := c)) := by
  intro a b h
  have hdiv_mod (v r : ℕ) (hr : r < c + 2) :
      ((c + 2) * v + r) / (c + 2) = v ∧ ((c + 2) * v + r) % (c + 2) = r := by
    have hpos : 0 < c + 2 := by omega
    rw [Nat.mul_add_div hpos, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
    exact ⟨by omega, rfl⟩
  cases a <;> cases b <;>
    simp only [encodeMegVertex, megPrimeCode, megDprimeCode, megCopyCode] at h
  · rename_i i u j v
    have h' : (c + 2) * u.1 + (i.1 + 2) = (c + 2) * v.1 + (j.1 + 2) := by omega
    have h1 := hdiv_mod u.1 (i.1 + 2) (by omega)
    have h2 := hdiv_mod v.1 (j.1 + 2) (by omega)
    have huv : u.1 = v.1 := by rw [← h1.1, h', h2.1]
    have hij : i.1 + 2 = j.1 + 2 := by rw [← h1.2, h', h2.2]
    exact congrArg₂ MegVertex.copy (Fin.ext (by omega)) (Subtype.ext huv)
  · rename_i i u v
    have h' : (c + 2) * u.1 + (i.1 + 2) = (c + 2) * v.1 + 0 := by omega
    have h1 := (hdiv_mod u.1 (i.1 + 2) (by omega)).2
    have h2 := (hdiv_mod v.1 0 (by omega)).2
    have heq : i.1 + 2 = 0 := by rw [← h1, h', h2]
    omega
  · rename_i i u v
    have h' : (c + 2) * u.1 + (i.1 + 2) = (c + 2) * v.1 + 1 := by omega
    have h1 := (hdiv_mod u.1 (i.1 + 2) (by omega)).2
    have h2 := (hdiv_mod v.1 1 (by omega)).2
    have heq : i.1 + 2 = 1 := by rw [← h1, h', h2]
    omega
  · omega
  · omega
  · rename_i u j v
    have h' : (c + 2) * u.1 + 0 = (c + 2) * v.1 + (j.1 + 2) := by omega
    have h1 := (hdiv_mod u.1 0 (by omega)).2
    have h2 := (hdiv_mod v.1 (j.1 + 2) (by omega)).2
    have heq : 0 = j.1 + 2 := by rw [← h1, h', h2]
    omega
  · rename_i u v
    have h' : (c + 2) * u.1 = (c + 2) * v.1 := by omega
    have huv : u.1 = v.1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < c + 2) h'
    exact congrArg MegVertex.prime (Subtype.ext huv)
  · rename_i u v
    have h' : (c + 2) * u.1 + 0 = (c + 2) * v.1 + 1 := by omega
    have h1 := (hdiv_mod u.1 0 (by omega)).2
    have h2 := (hdiv_mod v.1 1 (by omega)).2
    have heq : 0 = 1 := by rw [← h1, h', h2]
    omega
  · omega
  · omega
  · rename_i u j v
    have h' : (c + 2) * u.1 + 1 = (c + 2) * v.1 + (j.1 + 2) := by omega
    have h1 := (hdiv_mod u.1 1 (by omega)).2
    have h2 := (hdiv_mod v.1 (j.1 + 2) (by omega)).2
    have heq : 1 = j.1 + 2 := by rw [← h1, h', h2]
    omega
  · rename_i u v
    have h' : (c + 2) * u.1 + 1 = (c + 2) * v.1 + 0 := by omega
    have h1 := (hdiv_mod u.1 1 (by omega)).2
    have h2 := (hdiv_mod v.1 0 (by omega)).2
    have heq : 1 = 0 := by rw [← h1, h', h2]
    omega
  · rename_i u v
    have h' : (c + 2) * u.1 = (c + 2) * v.1 := by omega
    have huv : u.1 = v.1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < c + 2) h'
    exact congrArg MegVertex.dprime (Subtype.ext huv)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · rfl

/-- Executable `Cslib.Complexity.Graph` implementing the `c`-replicated MEG gadget
(`main.tex:189-196, 335-352`). -/
def encodeReplicatedMegGraph (F : Cslib.Complexity.Graph) (c : ℕ) : Cslib.Complexity.Graph :=
  let V := F.distinctVertices
  let verts :=
    [0, 1] ++
      V.map (megPrimeCode c) ++
      V.map (megDprimeCode c) ++
      (List.range c).flatMap fun i => V.map (megCopyCode c i)
  let edges :=
    [(0, 1)] ++
      V.map (fun v => (0, megPrimeCode c v)) ++
      V.map (fun v => (megPrimeCode c v, megDprimeCode c v)) ++
      ((List.range c).flatMap fun i => V.map fun v => (megCopyCode c i v, megPrimeCode c v)) ++
      ((List.range c).flatMap fun i =>
        (VertexCover.declaredEdges F).map fun e => (megCopyCode c i e.1, megCopyCode c i e.2))
  ⟨verts, edges⟩

theorem mem_vertices_encodeReplicatedMegGraph {F : Cslib.Complexity.Graph} {c x : ℕ} :
    x ∈ (encodeReplicatedMegGraph F c).vertices ↔
      ∃ a : MegVertex {v // v ∈ F.vertices} c, encodeMegVertex a = x := by
  simp only [encodeReplicatedMegGraph, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, List.mem_range, Cslib.Complexity.Graph.mem_distinctVertices]
  constructor
  · rintro ((((rfl | rfl) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨i, hi, v, hv, rfl⟩)
    · exact ⟨.star, rfl⟩
    · exact ⟨.starPrime, rfl⟩
    · exact ⟨.prime ⟨v, hv⟩, rfl⟩
    · exact ⟨.dprime ⟨v, hv⟩, rfl⟩
    · exact ⟨.copy ⟨i, hi⟩ ⟨v, hv⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    cases a with
    | star => exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    | starPrime => exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    | prime v => exact Or.inl (Or.inl (Or.inr ⟨v.1, v.2, rfl⟩))
    | dprime v => exact Or.inl (Or.inr ⟨v.1, v.2, rfl⟩)
    | copy i v => exact Or.inr ⟨i.1, i.2, v.1, v.2, rfl⟩

/-- Explicit graph isomorphism
`replicatedMegGadget F.induced c ≃g (encodeReplicatedMegGraph F c).induced`. -/
noncomputable def encodeReplicatedMegGraph_iso (F : Cslib.Complexity.Graph) (c : ℕ) :
    replicatedMegGadget F.induced c ≃g (encodeReplicatedMegGraph F c).induced :=
  let f : MegVertex {v // v ∈ F.vertices} c → {x // x ∈ (encodeReplicatedMegGraph F c).vertices} :=
    fun a => ⟨encodeMegVertex a, mem_vertices_encodeReplicatedMegGraph.2 ⟨a, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b h => encodeMegVertex_injective (Subtype.mk.inj h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := mem_vertices_encodeReplicatedMegGraph.1 hx
    exact ⟨a, rfl⟩
  { Equiv.ofBijective f hf_bij with
    map_rel_iff' := by
      intro a b
      simp only [Equiv.ofBijective_apply, f, Cslib.Complexity.Graph.induced_adj,
        Cslib.Complexity.Graph.toSimpleGraph_adj]
      have hpair_mem : ∀ x y : MegVertex {v // v ∈ F.vertices} c,
          (encodeMegVertex x, encodeMegVertex y) ∈ (encodeReplicatedMegGraph F c).edges ↔
            (x = .star ∧ y = .starPrime) ∨
            (∃ v : {v // v ∈ F.vertices}, x = .star ∧ y = .prime v) ∨
            (∃ v : {v // v ∈ F.vertices}, x = .prime v ∧ y = .dprime v) ∨
            (∃ (i : Fin c) (v : {v // v ∈ F.vertices}), x = .copy i v ∧ y = .prime v) ∨
            (∃ (i : Fin c) (u v : {v // v ∈ F.vertices}),
              (u.1, v.1) ∈ F.edges ∧ x = .copy i u ∧ y = .copy i v) := by
        intro x y
        simp only [encodeReplicatedMegGraph, List.mem_append, List.mem_singleton, List.mem_map,
          List.mem_flatMap, List.mem_range, Cslib.Complexity.Graph.mem_distinctVertices,
          VertexCover.mem_declaredEdges]
        constructor
        · rintro ((((h | ⟨v, hv, h⟩) | ⟨v, hv, h⟩) | ⟨i, hi, v, hv, h⟩) |
              ⟨i, hi, ⟨u, v⟩, ⟨huv, hu, hv⟩, h⟩)
          · obtain ⟨hx, hy⟩ := Prod.mk.inj h
            exact Or.inl ⟨encodeMegVertex_injective hx, encodeMegVertex_injective hy⟩
          · obtain ⟨hx, hy⟩ := Prod.mk.inj h
            exact Or.inr (Or.inl ⟨⟨v, hv⟩, encodeMegVertex_injective hx.symm,
              encodeMegVertex_injective hy.symm⟩)
          · obtain ⟨hx, hy⟩ := Prod.mk.inj h
            exact Or.inr (Or.inr (Or.inl ⟨⟨v, hv⟩, encodeMegVertex_injective hx.symm,
              encodeMegVertex_injective hy.symm⟩))
          · obtain ⟨hx, hy⟩ := Prod.mk.inj h
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, ⟨v, hv⟩,
              encodeMegVertex_injective hx.symm, encodeMegVertex_injective hy.symm⟩)))
          · obtain ⟨hx, hy⟩ := Prod.mk.inj h
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨i, hi⟩, ⟨u, hu⟩, ⟨v, hv⟩, huv,
              encodeMegVertex_injective hx.symm, encodeMegVertex_injective hy.symm⟩)))
        · rintro (⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨i, v, rfl, rfl⟩ |
              ⟨i, u, v, huv, rfl, rfl⟩)
          · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨v.1, v.2, rfl⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨v.1, v.2, rfl⟩))
          · exact Or.inl (Or.inr ⟨i.1, i.2, v.1, v.2, rfl⟩)
          · exact Or.inr ⟨i.1, i.2, (u.1, v.1), ⟨huv, u.2, v.2⟩, rfl⟩
      rw [hpair_mem a b, hpair_mem b a]
      constructor
      · rintro ⟨hne, h | h⟩
        · rw [replicatedMegGadget_adj_iff]
          rcases h with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨i, v, rfl, rfl⟩ |
            ⟨i, u, v, huv, rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, Or.inl ⟨rfl, rfl⟩⟩)))
          · exact Or.inr (Or.inr (Or.inl ⟨v, Or.inl ⟨rfl, rfl⟩⟩))
          · exact Or.inr (Or.inl ⟨i, v, Or.inl ⟨rfl, rfl⟩⟩)
          · refine Or.inl ⟨i, u, v, ?_, rfl, rfl⟩
            rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
            exact ⟨fun hEq => hne (by rw [Subtype.ext hEq]), Or.inl huv⟩
        · rw [replicatedMegGadget_adj_iff]
          rcases h with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨i, v, rfl, rfl⟩ |
            ⟨i, u, v, huv, rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, Or.inr ⟨rfl, rfl⟩⟩)))
          · exact Or.inr (Or.inr (Or.inl ⟨v, Or.inr ⟨rfl, rfl⟩⟩))
          · exact Or.inr (Or.inl ⟨i, v, Or.inr ⟨rfl, rfl⟩⟩)
          · refine Or.inl ⟨i, v, u, ?_, rfl, rfl⟩
            rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
            exact ⟨fun hEq => hne (by rw [Subtype.ext hEq]), Or.inr huv⟩
      · intro hadj
        have hne : encodeMegVertex a ≠ encodeMegVertex b :=
          fun hEq => (replicatedMegGadget F.induced c).ne_of_adj hadj
            (encodeMegVertex_injective hEq)
        refine ⟨hne, ?_⟩
        rw [replicatedMegGadget_adj_iff] at hadj
        rcases hadj with ⟨i, u, v, huv, rfl, rfl⟩ | ⟨i, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
          rcases huv.2 with h1 | h2
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, u, v, h1, rfl, rfl⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, v, u, h2, rfl, rfl⟩))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, v, rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, v, rfl, rfl⟩))))
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨v, rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl, rfl⟩)))
        · exact Or.inl (Or.inr (Or.inl ⟨v, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨v, rfl, rfl⟩))
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩) }

theorem connected_encodeReplicatedMegGraph (F : Cslib.Complexity.Graph) (c : ℕ) :
    (encodeReplicatedMegGraph F c).induced.Connected :=
  (encodeReplicatedMegGraph_iso F c).connected_iff.1 (connected_replicatedMegGadget F.induced c)

/-! ### Executable Copy-Slice Extraction (`extractBestCopy`) -/

/-- Vertices of `F` appearing in copy `i` of `M`. -/
def copySlice (F : Cslib.Complexity.Graph) (c i : ℕ) (M : List ℕ) : List ℕ :=
  F.distinctVertices.filter fun v => decide (megCopyCode c i v ∈ M)

/-- Pick the smallest copy-slice `copySlice F c i M` over `i ∈ List.range c` (Lemma 5.2 / Algorithm
`Apx-VC`, `main.tex:419-425, 442`). -/
def extractBestCopy (F : Cslib.Complexity.Graph) (c : ℕ) (M : List ℕ) : List ℕ :=
  (List.range c).foldl
    (fun best i =>
      let cur := copySlice F c i M
      if cur.length < best.length then cur else best)
    F.distinctVertices

private theorem copySlice_sublist (F : Cslib.Complexity.Graph) (c i : ℕ) (M : List ℕ) :
    List.Sublist (copySlice F c i M) F.distinctVertices :=
  List.filter_sublist

private theorem extractBestCopy_foldl_props (F : Cslib.Complexity.Graph) (c : ℕ) (M : List ℕ)
    (l : List ℕ) (init : List ℕ) (hinit : List.Sublist init F.distinctVertices) :
    let res := l.foldl
      (fun best i =>
        let cur := copySlice F c i M
        if cur.length < best.length then cur else best)
      init
    List.Sublist res F.distinctVertices ∧
      (res = init ∨ ∃ i ∈ l, res = copySlice F c i M) ∧
      res.length ≤ init.length ∧
      ∀ i ∈ l, res.length ≤ (copySlice F c i M).length := by
  induction l generalizing init with
  | nil =>
    exact ⟨hinit, Or.inl rfl, le_rfl, fun _ h => by cases h⟩
  | cons a t ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hsub, hor, hle, hall⟩ := ih (copySlice F c a M) (copySlice_sublist F c a M)
      refine ⟨hsub, ?_, hle.trans hlt.le, fun i hi => ?_⟩
      · rcases hor with heq | ⟨j, hj, heq⟩
        · exact Or.inr ⟨a, List.mem_cons_self, heq⟩
        · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, heq⟩
      · rcases List.mem_cons.1 hi with rfl | hi'
        · exact hle
        · exact hall i hi'
    · obtain ⟨hsub, hor, hle, hall⟩ := ih init hinit
      refine ⟨hsub, ?_, hle, fun i hi => ?_⟩
      · rcases hor with heq | ⟨j, hj, heq⟩
        · exact Or.inl heq
        · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, heq⟩
      · rcases List.mem_cons.1 hi with rfl | hi'
        · exact hle.trans (not_lt.1 hlt)
        · exact hall i hi'

/-- **Encoded Lemma 5.2 / `extractBestCopy` correctness**: on any diameter-`≤ 2` nonempty encoded
graph `F` with `c > 0`, if `M` is a MEG-set of `encodeReplicatedMegGraph F c`, then
`extractBestCopy F c M` is a `Nodup` vertex cover of `F` whose size satisfies
`c * |extractBestCopy F c M| + |V(F)| + 1 ≤ |M ∩ V(G_c)| ≤ |M|`. -/
theorem extractBestCopy_isCover_and_bound {F : Cslib.Complexity.Graph} {c : ℕ} {M : List ℕ}
    (hne : F.vertices ≠ [])
    (hdiam : ∀ a b : {v // v ∈ F.vertices}, F.induced.edist a b ≤ 2)
    (hM : IsMEGSet (encodeReplicatedMegGraph F c).induced {v | v.1 ∈ M}) :
    (extractBestCopy F c M).Nodup ∧
      (∀ v ∈ extractBestCopy F c M, v ∈ F.vertices) ∧
      VertexCover.isCover F (extractBestCopy F c M) = true ∧
      c * (extractBestCopy F c M).length + F.vertices.toFinset.card + 1 ≤
        (M.filter fun x => decide (x ∈ (encodeReplicatedMegGraph F c).vertices)).toFinset.card := by
  classical
  let φ := encodeReplicatedMegGraph_iso F c
  let M' : Finset (MegVertex {v // v ∈ F.vertices} c) :=
    Finset.univ.filter fun a => (φ a).1 ∈ M
  have hM'_set : (M' : Set (MegVertex {v // v ∈ F.vertices} c)) =
      φ ⁻¹' {v | v.1 ∈ M} := by
    ext a
    simp [M']
  have hM'_meg : IsMEGSet (replicatedMegGadget F.induced c) (M' : Set _) := by
    rw [hM'_set]
    exact (PaperLib.SimpleGraph.Iso.isMonitoringEdgeGeodeticSet_preimage_iff φ _).2 hM
  have hM'_card : M'.card =
      (M.filter fun x => decide (x ∈ (encodeReplicatedMegGraph F c).vertices)).toFinset.card := by
    have hbij : M'.image (fun a => (φ a).1) =
        (M.filter fun x => decide (x ∈ (encodeReplicatedMegGraph F c).vertices)).toFinset := by
      ext x
      simp only [Finset.mem_image, M', Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨ha, (φ a).2⟩
      · rintro ⟨hxM, hxV⟩
        refine ⟨φ.symm ⟨x, hxV⟩, ?_, ?_⟩
        · simpa using hxM
        · exact congrArg Subtype.val (φ.apply_symm_apply ⟨x, hxV⟩)
    rw [← hbij, Finset.card_image_of_injective]
    intro a b h
    exact φ.injective (Subtype.ext h)
  have hslice_eq (i : Fin c) :
      (copySlice F c i.1 M).length =
        (Finset.univ.filter fun v : {v // v ∈ F.vertices} => MegVertex.copy i v ∈ M').card := by
    have hnodup : (copySlice F c i.1 M).Nodup :=
      F.nodup_distinctVertices.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    have himg : (Finset.univ.filter fun v : {v // v ∈ F.vertices} =>
        MegVertex.copy i v ∈ M').image Subtype.val = (copySlice F c i.1 M).toFinset := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, M', φ,
        encodeReplicatedMegGraph_iso, encodeMegVertex,
        List.mem_toFinset, copySlice, List.mem_filter,
        Cslib.Complexity.Graph.mem_distinctVertices, decide_eq_true_eq]
      exact ⟨fun ⟨u, hu, hEq⟩ => ⟨hEq ▸ u.2, hEq ▸ hu⟩,
        fun ⟨hv, hMmem⟩ => ⟨⟨v, hv⟩, hMmem, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hsum := sum_card_copySlice_add_le_card hM'_meg
  rw [hM'_card, Cslib.Complexity.Graph.card_vertexSubtype] at hsum
  obtain ⟨hsub, hor, hle_all, hall⟩ :=
    extractBestCopy_foldl_props F c M (List.range c) F.distinctVertices (List.Sublist.refl _)
  have hnodup : (extractBestCopy F c M).Nodup :=
    F.nodup_distinctVertices.sublist hsub
  have hmemV : ∀ v ∈ extractBestCopy F c M, v ∈ F.vertices :=
    fun v hv => F.mem_distinctVertices.1 (hsub.subset hv)
  have hcov : VertexCover.isCover F (extractBestCopy F c M) = true := by
    rw [VertexCover.isCover_eq_true_iff]
    rcases hor with heq | ⟨i, hi, heq⟩
    · unfold extractBestCopy
      rw [heq]
      intro u hu _ _ _
      exact Or.inl (F.mem_distinctVertices.2 hu)
    · have hi' : i < c := List.mem_range.1 hi
      obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil F.vertices hne
      have : Nonempty {v // v ∈ F.vertices} := ⟨⟨v₀, hv₀⟩⟩
      have hvc := isVertexCover_copySlice_of_isMEGSet hdiam hM'_meg ⟨i, hi'⟩
      intro u hu v hv huv
      have hadj : F.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      rcases hvc hadj with hu' | hv'
      · left
        unfold extractBestCopy
        rw [heq]
        simp only [copySlice, List.mem_filter, Cslib.Complexity.Graph.mem_distinctVertices,
          decide_eq_true_eq]
        refine ⟨hu, ?_⟩
        simpa [M', φ, encodeReplicatedMegGraph_iso, encodeMegVertex] using hu'
      · right
        unfold extractBestCopy
        rw [heq]
        simp only [copySlice, List.mem_filter, Cslib.Complexity.Graph.mem_distinctVertices,
          decide_eq_true_eq]
        refine ⟨hv, ?_⟩
        simpa [M', φ, encodeReplicatedMegGraph_iso, encodeMegVertex] using hv'
  have hbound : c * (extractBestCopy F c M).length + F.vertices.toFinset.card + 1 ≤
      (M.filter fun x => decide (x ∈ (encodeReplicatedMegGraph F c).vertices)).toFinset.card := by
    have hmul_le : c * (extractBestCopy F c M).length ≤
        ∑ i : Fin c,
          (Finset.univ.filter fun v : {v // v ∈ F.vertices} => MegVertex.copy i v ∈ M').card := by
      calc
        c * (extractBestCopy F c M).length
            = ∑ _i : Fin c, (extractBestCopy F c M).length := by
              simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i : Fin c, (copySlice F c i.1 M).length :=
              Finset.sum_le_sum fun i _ => hall i.1 (List.mem_range.2 i.2)
        _ = ∑ i : Fin c,
              (Finset.univ.filter fun v : {v // v ∈ F.vertices} =>
                MegVertex.copy i v ∈ M').card :=
              Finset.sum_congr rfl fun i _ => hslice_eq i
    omega
  exact ⟨hnodup, hmemV, hcov, hbound⟩

/-- **Exact MEG number of the `c`-replicated gadget over `addUniversalGraph H`** (for nonempty `H`
and `c > 0`): `megNum (encodeReplicatedMegGraph (addUniversalGraph H) c).induced =
c * (H.vertexCoverNum + 1) + (H.vertices.toFinset.card + 1) + 1`. -/
theorem megNum_encodeReplicatedMegGraph_addUniversal (H : Cslib.Complexity.Graph)
    (hne : H.vertices ≠ []) (c : ℕ) :
    megNum (encodeReplicatedMegGraph (addUniversalGraph H) c).induced =
      c * (H.vertexCoverNum + 1) + (H.vertices.toFinset.card + 1) + 1 := by
  classical
  let F := addUniversalGraph H
  let G := encodeReplicatedMegGraph F c
  have hFne : F.vertices ≠ [] := by simp [F, addUniversalGraph]
  have hFcard : F.vertices.toFinset.card = H.vertices.toFinset.card + 1 :=
    card_vertices_addUniversalGraph H
  have hFcard2 : 2 ≤ Fintype.card {v // v ∈ F.vertices} := by
    rw [Cslib.Complexity.Graph.card_vertexSubtype, hFcard]
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil H.vertices hne
    have h1 : 1 ≤ H.vertices.toFinset.card := Finset.card_pos.2 ⟨v₀, List.mem_toFinset.2 hv₀⟩
    omega
  have hFvc : F.vertexCoverNum = H.vertexCoverNum + 1 := vertexCoverNum_addUniversalGraph H hne
  apply le_antisymm
  · have hmem := Cslib.Complexity.Graph.vertexCoverNum_mem_VertexCover F
    rw [Cslib.Complexity.mem_VertexCover_iff_mk] at hmem
    obtain ⟨S, hSV, hScov, hScard⟩ := hmem
    let VC : Finset {v // v ∈ F.vertices} := S.subtype (· ∈ F.vertices)
    have hVC_card : VC.card = F.vertexCoverNum := by
      have hmap : VC.map (.subtype _) = S :=
        (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSV)
      rw [← Finset.card_map (.subtype _), hmap, hScard]
    have hVC_cov : F.induced.IsVertexCover (VC : Set _) := by
      intro u v huv
      rcases hScov u.1 u.2 v.1 v.2 huv with hu | hv
      · exact Or.inl (Finset.mem_coe.2 (Finset.mem_subtype.2 hu))
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_subtype.2 hv))
    obtain ⟨M, hM, hMcard, _⟩ :=
      vertexCoverToMegReplicated (c := c) (connected_addUniversalGraph H) hFcard2 hVC_cov le_rfl
    let φ := encodeReplicatedMegGraph_iso F c
    have hM' : IsMEGSet G.induced ((M.image φ : Finset _) : Set _) := by
      rw [Finset.coe_image]
      exact (PaperLib.SimpleGraph.Iso.isMonitoringEdgeGeodeticSet_image_iff φ _).2 hM
    calc
      megNum G.induced ≤ (M.image φ).card :=
        PaperLib.SimpleGraph.monitoringEdgeGeodeticNum_le_card hM'
      _ = M.card := Finset.card_image_of_injective M φ.injective
      _ = c * (H.vertexCoverNum + 1) + (H.vertices.toFinset.card + 1) + 1 := by
        rw [hMcard, hVC_card, hFvc, Cslib.Complexity.Graph.card_vertexSubtype, hFcard]
  · obtain ⟨Mfin, hM, hMcard⟩ :=
      PaperLib.SimpleGraph.exists_isMonitoringEdgeGeodeticSet_card_eq G.induced
    change c * (H.vertexCoverNum + 1) + (H.vertices.toFinset.card + 1) + 1 ≤
      PaperLib.SimpleGraph.monitoringEdgeGeodeticNum G.induced
    rw [← hMcard]
    let Mlist : List ℕ := (Mfin.image Subtype.val).toList
    have hMlist_set : ({v : {v // v ∈ G.vertices} | v.1 ∈ Mlist} : Set _) = (Mfin : Set _) := by
      ext v
      simp only [Set.mem_ofPred_eq, Mlist, Finset.mem_toList, Finset.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨u, hu, hEq⟩ => Subtype.ext hEq ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩
    have hMlist_meg : IsMEGSet G.induced {v | v.1 ∈ Mlist} := hMlist_set ▸ hM
    obtain ⟨hnodup, hmemV, hcov, hbound⟩ :=
      extractBestCopy_isCover_and_bound hFne (edist_addUniversalGraph_le_two H) hMlist_meg
    have hFmem : (⟨F, (extractBestCopy F c Mlist).length⟩ : VertexCoverInstance) ∈ VertexCover := by
      rw [Cslib.Complexity.mem_VertexCover_iff_mk]
      rw [VertexCover.isCover_eq_true_iff] at hcov
      refine ⟨(extractBestCopy F c Mlist).toFinset,
        fun v hv => hmemV v (List.mem_toFinset.1 hv), ?_, List.toFinset_card_of_nodup hnodup⟩
      intro u hu v hv huv
      rcases hcov u hu v hv huv with hu' | hv'
      · exact Or.inl (List.mem_toFinset.2 hu')
      · exact Or.inr (List.mem_toFinset.2 hv')
    have hvc_le : F.vertexCoverNum ≤ (extractBestCopy F c Mlist).length :=
      Cslib.Complexity.Graph.vertexCoverNum_le_of_mem_VertexCover hFmem
    have hfilt_le :
        (Mlist.filter fun x => decide (x ∈ G.vertices)).toFinset.card ≤ Mfin.card := by
      calc
        (Mlist.filter fun x => decide (x ∈ G.vertices)).toFinset.card
            ≤ Mlist.toFinset.card :=
              Finset.card_le_card fun x hx =>
                List.mem_toFinset.2 (List.mem_of_mem_filter (List.mem_toFinset.1 hx))
        _ = (Mfin.image Subtype.val).card := by
              simp [Mlist]
        _ ≤ Mfin.card := Finset.card_image_le
    have hbound' : c * (extractBestCopy F c Mlist).length + F.vertices.toFinset.card + 1 ≤
        Mfin.card := hbound.trans hfilt_le
    rw [← hFvc, ← hFcard]
    have hmul : c * F.vertexCoverNum ≤ c * (extractBestCopy F c Mlist).length :=
      Nat.mul_le_mul_left c hvc_le
    omega

/-! ### Polynomial-Time Computability of `encodeReplicatedMegGraph` and `extractBestCopy` -/

private theorem computableInPolyTime_megPrimeCode :
    ComputableInPolyTime (fun p : ℕ × ℕ => megPrimeCode p.1 p.2)
      (encPair encUnary encNat) encNat := by
  unfold megPrimeCode
  have hc2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 2) (encPair encUnary encNat) encNat :=
    binary_add' (unary_to_binary.comp' (fst encUnary encNat)) (const 2)
  exact binary_add' (binary_mul.comp' (hc2.prod (snd encUnary encNat))) (const 2)

private theorem computableInPolyTime_megDprimeCode :
    ComputableInPolyTime (fun p : ℕ × ℕ => megDprimeCode p.1 p.2)
      (encPair encUnary encNat) encNat := by
  unfold megDprimeCode
  have hc2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 2) (encPair encUnary encNat) encNat :=
    binary_add' (unary_to_binary.comp' (fst encUnary encNat)) (const 2)
  exact binary_add' (binary_mul.comp' (hc2.prod (snd encUnary encNat))) (const 3)

private theorem computableInPolyTime_megCopyCode :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => megCopyCode p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat) encNat := by
  unfold megCopyCode
  have hc2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1 + 2)
      (encPair (encPair encUnary encUnary) encNat) encNat :=
    binary_add' (unary_to_binary.comp' ((fst encUnary encUnary).comp' (fst _ _))) (const 2)
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encUnary encUnary) encNat) encNat :=
    unary_to_binary.comp' ((snd encUnary encUnary).comp' (fst _ _))
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encUnary encUnary) encNat) encNat :=
    snd _ _
  exact binary_add' (binary_add' (binary_mul.comp' (hc2.prod hv)) hi) (const 4)

@[fun_prop]
theorem computableInPolyTime_encodeReplicatedMegGraph :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => encodeReplicatedMegGraph p.1 p.2)
      (encPair encGraph encUnary) encGraph := by
  unfold encodeReplicatedMegGraph
  dsimp only
  have hF : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1)
      (encPair encGraph encUnary) encGraph := fst encGraph encUnary
  have hc : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2)
      (encPair encGraph encUnary) encUnary := snd encGraph encUnary
  have hV : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices)
      (encPair encGraph encUnary) (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp' hF
  have hE : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => VertexCover.declaredEdges p.1)
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
    VertexCover.computableInPolyTime_declaredEdges.comp' hF
  have hrc : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => List.range p.2)
      (encPair encGraph encUnary) (encList encUnary) :=
    range.comp' hc
  have hvPrime : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.map (megPrimeCode p.2))
      (encPair encGraph encUnary) (encList encNat) :=
    mapWithInput hV (computableInPolyTime_megPrimeCode.comp'
      ((hc.comp' (fst _ _)).prod (snd _ _)))
  have hvDprime : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.map (megDprimeCode p.2))
      (encPair encGraph encUnary) (encList encNat) :=
    mapWithInput hV (computableInPolyTime_megDprimeCode.comp'
      ((hc.comp' (fst _ _)).prod (snd _ _)))
  have hvCopy_inner : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        q.1.1.distinctVertices.map (megCopyCode q.1.2 q.2))
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
    mapWithInput (hV.comp' (fst _ _))
      (computableInPolyTime_megCopyCode.comp'
        (((hc.comp' ((fst _ _).comp' (fst _ _))).prod
          ((snd (encPair encGraph encUnary) encUnary).comp' (fst _ _))).prod
          (snd _ _)))
  have hvCopy : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range p.2).flatMap fun i => p.1.distinctVertices.map (megCopyCode p.2 i))
      (encPair encGraph encUnary) (encList encNat) :=
    flatMapWithInput hrc hvCopy_inner
  have hverts : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        [0, 1] ++ p.1.distinctVertices.map (megPrimeCode p.2) ++
          p.1.distinctVertices.map (megDprimeCode p.2) ++
          (List.range p.2).flatMap fun i => p.1.distinctVertices.map (megCopyCode p.2 i))
      (encPair encGraph encUnary) (encList encNat) :=
    (listAppend encNat).comp'
      (((listAppend encNat).comp'
        (((listAppend encNat).comp' ((const [0, 1]).prod hvPrime)).prod hvDprime)).prod hvCopy)
  have heStar : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        p.1.distinctVertices.map fun v => (0, megPrimeCode p.2 v))
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
    mapWithInput hV ((const 0).prod
      (computableInPolyTime_megPrimeCode.comp' ((hc.comp' (fst _ _)).prod (snd _ _))))
  have hePend : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        p.1.distinctVertices.map fun v => (megPrimeCode p.2 v, megDprimeCode p.2 v))
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
    mapWithInput hV
      ((computableInPolyTime_megPrimeCode.comp' ((hc.comp' (fst _ _)).prod (snd _ _))).prod
        (computableInPolyTime_megDprimeCode.comp' ((hc.comp' (fst _ _)).prod (snd _ _))))
  have heCP_inner : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        q.1.1.distinctVertices.map fun v => (megCopyCode q.1.2 q.2 v, megPrimeCode q.1.2 v))
      (encPair (encPair encGraph encUnary) encUnary) (encList (encPair encNat encNat)) :=
    mapWithInput (hV.comp' (fst _ _))
      ((computableInPolyTime_megCopyCode.comp'
        (((hc.comp' ((fst _ _).comp' (fst _ _))).prod
          ((snd (encPair encGraph encUnary) encUnary).comp' (fst _ _))).prod (snd _ _))).prod
        (computableInPolyTime_megPrimeCode.comp'
          ((hc.comp' ((fst _ _).comp' (fst _ _))).prod (snd _ _))))
  have heCP : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range p.2).flatMap fun i =>
          p.1.distinctVertices.map fun v => (megCopyCode p.2 i v, megPrimeCode p.2 v))
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
    flatMapWithInput hrc heCP_inner
  have heCopy_inner : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        (VertexCover.declaredEdges q.1.1).map fun e =>
          (megCopyCode q.1.2 q.2 e.1, megCopyCode q.1.2 q.2 e.2))
      (encPair (encPair encGraph encUnary) encUnary) (encList (encPair encNat encNat)) := by
    have hci : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) × ℕ) × (ℕ × ℕ) => (r.1.1.2, r.1.2))
        (encPair (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat))
        (encPair encUnary encUnary) :=
      (hc.comp' ((fst _ _).comp' (fst _ _))).prod
        ((snd (encPair encGraph encUnary) encUnary).comp' (fst _ _))
    have he1 : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) × ℕ) × (ℕ × ℕ) => r.2.1)
        (encPair (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat)) encNat :=
      (fst encNat encNat).comp' (snd _ _)
    have he2 : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) × ℕ) × (ℕ × ℕ) => r.2.2)
        (encPair (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat)) encNat :=
      (snd encNat encNat).comp' (snd _ _)
    exact mapWithInput (hE.comp' (fst _ _))
      ((computableInPolyTime_megCopyCode.comp' (hci.prod he1)).prod
        (computableInPolyTime_megCopyCode.comp' (hci.prod he2)))
  have heCopy : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range p.2).flatMap fun i =>
          (VertexCover.declaredEdges p.1).map fun e =>
            (megCopyCode p.2 i e.1, megCopyCode p.2 i e.2))
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
    flatMapWithInput hrc heCopy_inner
  have hedges : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        [(0, 1)] ++
          p.1.distinctVertices.map (fun v => (0, megPrimeCode p.2 v)) ++
          p.1.distinctVertices.map (fun v => (megPrimeCode p.2 v, megDprimeCode p.2 v)) ++
          ((List.range p.2).flatMap fun i =>
            p.1.distinctVertices.map fun v => (megCopyCode p.2 i v, megPrimeCode p.2 v)) ++
          ((List.range p.2).flatMap fun i =>
            (VertexCover.declaredEdges p.1).map fun e =>
              (megCopyCode p.2 i e.1, megCopyCode p.2 i e.2)))
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp'
      (((listAppend (encPair encNat encNat)).comp'
        (((listAppend (encPair encNat encNat)).comp'
          (((listAppend (encPair encNat encNat)).comp'
            ((const [(0, 1)]).prod heStar)).prod hePend)).prod heCP)).prod heCopy)
  exact encGraph_mk_polyTime hverts hedges

private theorem computableInPolyTime_copySlice :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ =>
        copySlice p.1.1.1 p.1.1.2 p.2 p.1.2)
      (encPair (encPair (encPair encGraph encUnary) (encList encNat)) encUnary)
      (encList encNat) := by
  unfold copySlice
  let encP := encPair (encPair (encPair encGraph encUnary) (encList encNat)) encUnary
  have hV : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => p.1.1.1.distinctVertices)
      encP (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp'
      ((fst encGraph encUnary).comp' ((fst _ _).comp' (fst _ _)))
  have hM : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.2)
      (encPair encP encNat) (encList encNat) :=
    (snd (encPair encGraph encUnary) (encList encNat)).comp' ((fst _ _).comp' (fst _ _))
  have hc : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.2)
      (encPair encP encNat) encUnary :=
    (snd encGraph encUnary).comp' ((fst _ _).comp' ((fst _ _).comp' (fst _ _)))
  have hi : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
      (encPair encP encNat) encUnary :=
    (snd (encPair (encPair encGraph encUnary) (encList encNat)) encUnary).comp' (fst _ _)
  have hv : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ) × ℕ => q.2)
      (encPair encP encNat) encNat :=
    snd encP encNat
  have hcode : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ) × ℕ =>
        megCopyCode q.1.1.1.2 q.1.2 q.2)
      (encPair encP encNat) encNat :=
    computableInPolyTime_megCopyCode.comp' ((hc.prod hi).prod hv)
  exact filterWithInput hV (decide_mem hM hcode)

@[fun_prop]
theorem computableInPolyTime_extractBestCopy :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => extractBestCopy p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat) := by
  unfold extractBestCopy
  let encIn := encPair (encPair encGraph encUnary) (encList encNat)
  have hinit : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => p.1.1.distinctVertices)
      encIn (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp'
      ((fst encGraph encUnary).comp' (fst _ _))
  have hlist : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => List.range p.1.2)
      encIn (encList encUnary) :=
    range.comp' ((snd encGraph encUnary).comp' (fst _ _))
  let encS := encPair (encPair encIn (encList encNat)) encUnary
  have hcur : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) × ℕ =>
        copySlice q.1.1.1.1 q.1.1.1.2 q.2 q.1.1.2)
      encS (encList encNat) :=
    computableInPolyTime_copySlice.comp'
      (((fst encIn (encList encNat)).comp' (fst _ _)).prod (snd _ _))
  have hbest : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) × ℕ => q.1.2)
      encS (encList encNat) :=
    (snd encIn (encList encNat)).comp' (fst _ _)
  have hstep : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) × ℕ =>
        let cur := copySlice q.1.1.1.1 q.1.1.1.2 q.2 q.1.1.2
        if cur.length < q.1.2.length then cur else q.1.2)
      encS (encList encNat) :=
    ite_decide
      (unary_lt' ((length_list encNat).comp' hcur) ((length_list encNat).comp' hbest))
      hcur hbest
  exact foldlWith (par := fun p => p) id' hlist hinit hstep hinit.polyBounded_length
    fun p i _ =>
      length_encList_sublist encNat
        (extractBestCopy_foldl_props p.1.1 p.1.2 p.2 ((List.range p.1.2).take i)
          p.1.1.distinctVertices (List.Sublist.refl _)).1

end Papers.arxiv_2506_12021
