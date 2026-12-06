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

public import Papers.arxiv_2506_12021.EncodedGadget

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# NP-Completeness of the MEG-Set Decision Problem (`arXiv:2506.12021`, Theorem 4.5)

Formalizes **Theorem 4.5** (`\label{MegNPComplete}`, `main.tex:274-315`): the MEG-set decision
problem (`MEGSet`) — as well as its restriction to connected graphs (`ConnectedMEGSet`) — is
`NP`-complete.

The polynomial-time Karp reduction `vcToMeg` transforms any `VertexCoverInstance` `(H, k)` into a
`MEGSetInstance` by forming `addUniversalGraph H` ($H_s$) and applying the Section 4.1 gadget
`encodeReplicatedMegGraph (addUniversalGraph H) 1` with threshold `k + |V(H)| + 3`, handling empty
graphs and out-of-range thresholds `k > |V(H)|` directly.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2506_12021.vcToMeg`: polynomial-time Karp reduction from `VertexCover` to
  `MEGSet` (and `ConnectedMEGSet`).

## Main results

* `Papers.arxiv_2506_12021.vcToMeg_mem_MEGSet_iff`,
  `Papers.arxiv_2506_12021.vcToMeg_mem_ConnectedMEGSet_iff`,
  `Papers.arxiv_2506_12021.computableInPolyTime_vcToMeg`
* `Papers.arxiv_2506_12021.MEGSet_npHard`, `Papers.arxiv_2506_12021.MEGSet_npComplete`
* `Papers.arxiv_2506_12021.ConnectedMEGSet_npHard`,
  `Papers.arxiv_2506_12021.ConnectedMEGSet_npComplete`
-/

public section

namespace Papers.arxiv_2506_12021

open PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Fixed YES instance of `ConnectedMEGSet` and `MEGSet` (one vertex, no edges, `k = 0`). -/
def yesMEGInstance : MEGSetInstance := (⟨[0], []⟩, 0)

/-- A fixed NO instance of `MEGSet` (single edge `{0, 1}`, threshold `k = 1 < 2`). -/
def noMEGInstance : MEGSetInstance := (⟨[0, 1], [(0, 1)]⟩, 1)

theorem yesMEGInstance_mem_ConnectedMEGSet : yesMEGInstance ∈ ConnectedMEGSet := by
  rw [mem_ConnectedMEGSet_iff, mem_MEGSet_iff]
  refine ⟨?_, ∅, ?_, by simp only [Finset.card_empty, Nat.zero_le]⟩
  · have : Nonempty {v // v ∈ yesMEGInstance.1.vertices} := ⟨⟨0, by simp [yesMEGInstance]⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : a.1 = 0 := List.mem_singleton.1 a.2
    have hb : b.1 = 0 := List.mem_singleton.1 b.2
    have hEq : a = b := Subtype.ext (ha.trans hb.symm)
    subst hEq
    exact _root_.SimpleGraph.Reachable.refl a
  · rw [isMEGSet_iff]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : yesMEGInstance.1.toSimpleGraph.Adj u.1 v.1 := he
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
      simp [yesMEGInstance] at huv

theorem yesMEGInstance_mem_MEGSet : yesMEGInstance ∈ MEGSet :=
  (mem_ConnectedMEGSet_iff.1 yesMEGInstance_mem_ConnectedMEGSet).2

theorem noMEGInstance_notMem_MEGSet : noMEGInstance ∉ MEGSet := by
  rw [mem_MEGSet_iff]
  rintro ⟨M, hM, hcard⟩
  have h01 : noMEGInstance.1.induced.Adj
      ⟨0, by simp [noMEGInstance]⟩ ⟨1, by simp [noMEGInstance]⟩ := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    exact ⟨by decide, Or.inl (by simp [noMEGInstance])⟩
  have hdeg0 : noMEGInstance.1.induced.degree ⟨0, by simp [noMEGInstance]⟩ = 1 := by
    rw [_root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨⟨1, by simp [noMEGInstance]⟩, h01, fun w hw => ?_⟩
    have hne : (0 : ℕ) ≠ w.1 := hw.1
    rcases List.mem_cons.1 w.2 with h0 | h1
    · exact absurd h0.symm hne
    · exact Subtype.ext (List.mem_singleton.1 h1)
  have hdeg1 : noMEGInstance.1.induced.degree ⟨1, by simp [noMEGInstance]⟩ = 1 := by
    rw [_root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨⟨0, by simp [noMEGInstance]⟩, h01.symm, fun w hw => ?_⟩
    have hne : (1 : ℕ) ≠ w.1 := hw.1
    rcases List.mem_cons.1 w.2 with h0 | h1
    · exact Subtype.ext h0
    · exact absurd (List.mem_singleton.1 h1).symm hne
  have h0M : (⟨0, by simp [noMEGInstance]⟩ : {v // v ∈ noMEGInstance.1.vertices}) ∈ M :=
    PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet.mem_of_degree_eq_one hdeg0 hM
  have h1M : (⟨1, by simp [noMEGInstance]⟩ : {v // v ∈ noMEGInstance.1.vertices}) ∈ M :=
    PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet.mem_of_degree_eq_one hdeg1 hM
  have hsub : ({⟨0, by simp [noMEGInstance]⟩, ⟨1, by simp [noMEGInstance]⟩} :
      Finset {v // v ∈ noMEGInstance.1.vertices}) ⊆ M := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0M
    · exact h1M
  have h2le : 2 ≤ M.card := by
    have hpair : ({⟨0, by simp [noMEGInstance]⟩, ⟨1, by simp [noMEGInstance]⟩} :
        Finset {v // v ∈ noMEGInstance.1.vertices}).card = 2 := by
      rw [Finset.card_pair]
      intro h
      exact absurd (congrArg Subtype.val h) (by decide)
    exact hpair ▸ Finset.card_le_card hsub
  change M.card ≤ 1 at hcard
  omega

theorem noMEGInstance_notMem_ConnectedMEGSet : noMEGInstance ∉ ConnectedMEGSet :=
  fun h => noMEGInstance_notMem_MEGSet (mem_ConnectedMEGSet_iff.1 h).2

/-- Polynomial-time Karp reduction from `VertexCover` to `MEGSet` / `ConnectedMEGSet`
(`main.tex:178-277`). -/
def vcToMeg (x : VertexCoverInstance) : MEGSetInstance :=
  if x.graph.vertices.isEmpty then
    if x.k = 0 then yesMEGInstance else noMEGInstance
  else if x.k ≤ x.graph.distinctVertices.length then
    (encodeReplicatedMegGraph (addUniversalGraph x.graph) 1,
      x.k + x.graph.distinctVertices.length + 3)
  else
    noMEGInstance

/-- `vcToMeg` reduces `VertexCover` to `ConnectedMEGSet`. -/
theorem vcToMeg_mem_ConnectedMEGSet_iff (x : VertexCoverInstance) :
    vcToMeg x ∈ ConnectedMEGSet ↔ x ∈ VertexCover := by
  unfold vcToMeg
  split_ifs with hempty hk0 hkle
  · have hnil : x.graph.vertices = [] := List.isEmpty_iff.1 hempty
    refine ⟨fun _ => ?_, fun _ => yesMEGInstance_mem_ConnectedMEGSet⟩
    rw [Cslib.Complexity.mem_VertexCover_iff]
    exact ⟨∅, fun _ h => by simp at h, fun u hu => by rw [hnil] at hu; simp at hu, by simp [hk0]⟩
  · have hnil : x.graph.vertices = [] := List.isEmpty_iff.1 hempty
    refine ⟨fun h => absurd h noMEGInstance_notMem_ConnectedMEGSet, fun hx => ?_⟩
    rw [Cslib.Complexity.mem_VertexCover_iff] at hx
    obtain ⟨S, hSV, _, hScard⟩ := hx
    have hSempty : S = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      have := hSV v hv; rw [hnil] at this; cases this
    subst hSempty
    exact absurd hScard.symm hk0
  · have hne : x.graph.vertices ≠ [] := fun h => by simp [h] at hempty
    have hcard_eq : x.graph.distinctVertices.length = x.graph.vertices.toFinset.card :=
      x.graph.length_distinctVertices
    have hkle' : x.k ≤ x.graph.vertices.toFinset.card := hcard_eq ▸ hkle
    set G := encodeReplicatedMegGraph (addUniversalGraph x.graph) 1
    have hconn : G.induced.Connected := connected_encodeReplicatedMegGraph _ 1
    have hmegNum : megNum G.induced =
        x.graph.vertexCoverNum + x.graph.vertices.toFinset.card + 3 := by
      have h : megNum G.induced =
          1 * (x.graph.vertexCoverNum + 1) + (x.graph.vertices.toFinset.card + 1) + 1 :=
        megNum_encodeReplicatedMegGraph_addUniversal x.graph hne 1
      omega
    rw [mem_ConnectedMEGSet_iff, mem_MEGSet_iff_megNum_le, hmegNum, hcard_eq]
    simp only [hconn, true_and]
    constructor
    · intro hle
      have hvc_le : x.graph.vertexCoverNum ≤ x.k := by omega
      have hmem := Cslib.Complexity.Graph.vertexCoverNum_mem_VertexCover x.graph
      rw [Cslib.Complexity.mem_VertexCover_iff_mk] at hmem
      obtain ⟨S, hSV, hScov, hScard⟩ := hmem
      rw [Cslib.Complexity.mem_VertexCover_iff_exists_card_le]
      exact ⟨hkle', S, hSV, hScov, hScard ▸ hvc_le⟩
    · intro hx
      have hvc_le : x.graph.vertexCoverNum ≤ x.k :=
        Cslib.Complexity.Graph.vertexCoverNum_le_of_mem_VertexCover hx
      omega
  · refine ⟨fun h => absurd h noMEGInstance_notMem_ConnectedMEGSet, fun hx => ?_⟩
    rw [Cslib.Complexity.mem_VertexCover_iff_exists_card_le] at hx
    rw [x.graph.length_distinctVertices] at hkle
    exact absurd hx.1 hkle

/-- `vcToMeg` reduces `VertexCover` to `MEGSet`. -/
theorem vcToMeg_mem_MEGSet_iff (x : VertexCoverInstance) :
    vcToMeg x ∈ MEGSet ↔ x ∈ VertexCover := by
  constructor
  · intro h
    unfold vcToMeg at h
    split_ifs at h with hempty hk0 hkle
    · have hnil : x.graph.vertices = [] := List.isEmpty_iff.1 hempty
      rw [Cslib.Complexity.mem_VertexCover_iff]
      exact ⟨∅, fun _ h => by simp at h, fun u hu => by rw [hnil] at hu; simp at hu, by simp [hk0]⟩
    · exact absurd h noMEGInstance_notMem_MEGSet
    · have hconn : (encodeReplicatedMegGraph (addUniversalGraph x.graph) 1).induced.Connected :=
        connected_encodeReplicatedMegGraph _ 1
      have h' : vcToMeg x ∈ ConnectedMEGSet := by
        have hv : vcToMeg x = (encodeReplicatedMegGraph (addUniversalGraph x.graph) 1,
            x.k + x.graph.distinctVertices.length + 3) := by
          simp [vcToMeg, hempty, hkle]
        rw [hv, mem_ConnectedMEGSet_iff]
        exact ⟨hconn, h⟩
      exact (vcToMeg_mem_ConnectedMEGSet_iff x).1 h'
    · exact absurd h noMEGInstance_notMem_MEGSet
  · intro hx
    exact (mem_ConnectedMEGSet_iff.1 ((vcToMeg_mem_ConnectedMEGSet_iff x).2 hx)).2

/-- `vcToMeg` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vcToMeg :
    ComputableInPolyTime vcToMeg encVertexCoverInstance encMEGSetInstance := by
  unfold vcToMeg
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph :=
    encVertexCoverInstance_graph_polyTime id'
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat :=
    encVertexCoverInstance_k_polyTime id'
  have hempty : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.vertices.isEmpty)
      encVertexCoverInstance encBool :=
    (listIsEmpty' encNat).comp' (encGraph_vertices_polyTime hG)
  have hk0 : ComputableInPolyTime (fun x : VertexCoverInstance => decide (x.k = 0))
      encVertexCoverInstance encBool :=
    decide_eq' hk (const 0)
  have hlenU : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (length_list encNat).comp'
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp' hG)
  have hlen : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encNat :=
    unary_to_binary.comp' hlenU
  have hkle : ComputableInPolyTime
      (fun x : VertexCoverInstance => decide (x.k ≤ x.graph.distinctVertices.length))
      encVertexCoverInstance encBool :=
    binary_le' hk hlen
  have hbranch1 : ComputableInPolyTime
      (fun x : VertexCoverInstance => if x.k = 0 then yesMEGInstance else noMEGInstance)
      encVertexCoverInstance encMEGSetInstance :=
    ite_decide hk0 (const yesMEGInstance) (const noMEGInstance)
  have hmainG : ComputableInPolyTime
      (fun x : VertexCoverInstance => encodeReplicatedMegGraph (addUniversalGraph x.graph) 1)
      encVertexCoverInstance encGraph :=
    computableInPolyTime_encodeReplicatedMegGraph.comp'
      ((computableInPolyTime_addUniversalGraph.comp' hG).prod (const 1))
  have hmainK : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.k + x.graph.distinctVertices.length + 3)
      encVertexCoverInstance encNat :=
    binary_add' (binary_add' hk hlen) (const 3)
  have hbranch2 : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        if x.k ≤ x.graph.distinctVertices.length then
          (encodeReplicatedMegGraph (addUniversalGraph x.graph) 1,
            x.k + x.graph.distinctVertices.length + 3)
        else noMEGInstance)
      encVertexCoverInstance encMEGSetInstance :=
    ite_decide hkle (hmainG.prod hmainK) (const noMEGInstance)
  exact ComputableInPolyTime.ite hempty hbranch1 hbranch2

/-- `VertexCover` reduces in polynomial time to `MEGSet`. -/
theorem polyTimeReducible_VertexCover_MEGSet :
    PolyTimeReducible encVertexCoverInstance encMEGSetInstance VertexCover MEGSet :=
  ⟨vcToMeg, computableInPolyTime_vcToMeg, fun x => (vcToMeg_mem_MEGSet_iff x).symm⟩

/-- `VertexCover` reduces in polynomial time to `ConnectedMEGSet`. -/
theorem polyTimeReducible_VertexCover_ConnectedMEGSet :
    PolyTimeReducible encVertexCoverInstance encMEGSetInstance VertexCover ConnectedMEGSet :=
  ⟨vcToMeg, computableInPolyTime_vcToMeg, fun x => (vcToMeg_mem_ConnectedMEGSet_iff x).symm⟩

/-- `MEGSet` is `NP`-hard (`main.tex:274-279`). -/
theorem MEGSet_npHard : NPHard encMEGSetInstance MEGSet :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_MEGSet

/-- **Theorem 4.5 (`\label{MegNPComplete}`, `main.tex:274-315`)**: the MEG-set decision problem is
`NP`-complete. -/
theorem MEGSet_npComplete : NPComplete encMEGSetInstance MEGSet :=
  ⟨MEGSet_mem_NP, MEGSet_npHard⟩

/-- `ConnectedMEGSet` is `NP`-hard. -/
theorem ConnectedMEGSet_npHard : NPHard encMEGSetInstance ConnectedMEGSet :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_ConnectedMEGSet

/-- **Theorem 4.5 (connected-graph form, `main.tex:274-315`)**: the MEG-set decision problem on
connected graphs is `NP`-complete. -/
theorem ConnectedMEGSet_npComplete : NPComplete encMEGSetInstance ConnectedMEGSet :=
  ⟨ConnectedMEGSet_mem_NP, ConnectedMEGSet_npHard⟩

end Papers.arxiv_2506_12021
