module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08151.Section2Examples
public import Papers.arxiv_2501_08151.Renormalisation

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5.3 Diagrams: Four-Vertex `\Phi^4_3` Multigraphs and Automorphisms

Formalizes the three 4-vertex 4-regular `\Phi^4_3` Feynman diagrams from Section 5.3 of Bruned and
Hou (`arXiv:2501.08151v3`, `multi_indices_QFT.tex` L507–584 and L3227–3240) under standard Lean
axioms:

- Edge-multiplicity API (`pairEdges`, `edgeMult`, `arity_eq_sum_edgeMult`, `edgeMult_map`,
  `iso_of_nv_two`, `iso_of_edgeMult_eq`) and the multigraph automorphism cardinality formula.
- Concrete and isomorphism-class representatives for `\ZIVI` (`z4DoubleCycle`), `\ZIVII`
  (`z4DoubleMatchK4`), and `\ZIV` (`z4TwoBananas`), with pairwise distinctness.
- Exact automorphism counts and symmetry factors `128`, `32`, and `144` (`L3230–3232`).
- Counting maps (`z_4^4`) and `\Phi^4_3` divergence degrees (`= 1`) for all three diagrams.

## Source correspondence

- Diagram macros `\ZIV`, `\ZIVI`, `\ZIVII` (`multi_indices_QFT.tex`, L507–584)
- Symmetry factors `S(\ZIVI) = 8 \cdot 2!^4 = 128`, `S(\ZIVII) = 2!^3 2!^2 = 32`,
  `S(\ZIV) = 4 \cdot 3!^2 = 144` (`multi_indices_QFT.tex`, Section 5.3, L3230–3232)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators DiagramAut TensorProduct

/-! ### Private Endpoint-Pair Builders, Edge Multiplicities, and Automorphism Helpers -/

private def mkEndsGraph {nv ne : ℕ} (endA endB : Fin ne → Fin nv) :
    Graph (Fin nv) (Fin ne) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u w := (u = endA e ∧ w = endB e) ∨ (u = endB e ∧ w = endA e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨endA e, endB e, Or.inl ⟨rfl, rfl⟩⟩

private theorem mkEndsGraph_loopless {nv ne : ℕ} (endA endB : Fin ne → Fin nv)
    (hne : ∀ e, endA e ≠ endB e) : (mkEndsGraph endA endB).Loopless := by
  refine ⟨fun e x hx ↦ ?_⟩
  rw [← Graph.isLink_self_iff] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne e (h1.symm.trans h2)
  · exact hne e (h2.symm.trans h1)

private theorem mkEndsGraph_connected_four {ne : ℕ} (endA endB : Fin ne → Fin 4)
    (r01 : (mkEndsGraph endA endB).Reachable 0 1)
    (r02 : (mkEndsGraph endA endB).Reachable 0 2)
    (r23 : (mkEndsGraph endA endB).Reachable 2 3) :
    (mkEndsGraph endA endB).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, trivial⟩, fun a b _ _ ↦ ?_⟩
  have r03 : (mkEndsGraph endA endB).Reachable 0 3 := r02.trans r23
  have r12 : (mkEndsGraph endA endB).Reachable 1 2 := r01.symm.trans r02
  have r13 : (mkEndsGraph endA endB).Reachable 1 3 := r01.symm.trans r03
  fin_cases a <;> fin_cases b <;> first
    | exact Graph.Reachable.refl trivial | exact r01 | exact r02 | exact r03
    | exact r01.symm | exact r12 | exact r13 | exact r02.symm
    | exact r12.symm | exact r23 | exact r03.symm | exact r13.symm | exact r23.symm

private def mkEndsDiagram {nv ne : ℕ} (hnePos : 0 < ne) (endA endB : Fin ne → Fin nv)
    (hne : ∀ e, endA e ≠ endB e) (hconn : (mkEndsGraph endA endB).Connected) :
    ConcreteDiagram where
  nv := nv
  ne := ne
  graph := mkEndsGraph endA endB
  vertexSet_eq := rfl
  edgeSet_eq := rfl
  loopless := mkEndsGraph_loopless endA endB hne
  connected := hconn
  ne_pos := hnePos

private theorem isLink_iff_ne_of_nv_two {G : ConcreteDiagram} (hnv : G.nv = 2)
    (e : Fin G.ne) (u v : Fin G.nv) : G.graph.IsLink e u v ↔ u ≠ v := by
  refine ⟨G.ne_of_isLink, fun huv ↦ ?_⟩
  obtain ⟨a, b, hab, hlink⟩ := G.exists_isLink e
  have hpair : ({a, b} : Finset (Fin G.nv)) = Finset.univ := by
    refine Finset.eq_univ_of_card {a, b} ?_
    rw [Finset.card_pair hab, Fintype.card_fin, hnv]
  have hua : u = a ∨ u = b := by
    have hu : u ∈ ({a, b} : Finset (Fin G.nv)) := hpair ▸ Finset.mem_univ u
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
  have hva : v = a ∨ v = b := by
    have hv : v ∈ ({a, b} : Finset (Fin G.nv)) := hpair ▸ Finset.mem_univ v
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
  rcases hua with rfl | rfl <;> rcases hva with rfl | rfl
  · exact absurd rfl huv
  · exact hlink
  · exact hlink.symm
  · exact absurd rfl huv

/-! ### Edge Multiplicities and Multigraph Isomorphisms -/

public section

/-- Any two loopless concrete diagrams on 2 vertices with the same number of edges are
isomorphic. -/
theorem iso_of_nv_two {G₁ G₂ : ConcreteDiagram}
    (h1v : G₁.nv = 2) (h2v : G₂.nv = 2) (he : G₁.ne = G₂.ne) :
    Nonempty (DiagramIso G₁ G₂) := by
  refine ⟨DiagramIso.mkFin (finCongr (h1v.trans h2v.symm)) (finCongr he) fun e x y ↦ ?_⟩
  rw [isLink_iff_ne_of_nv_two h1v, isLink_iff_ne_of_nv_two h2v]
  simp

/-- The finite set of edges joining vertices `u` and `v` in `G`. -/
noncomputable def pairEdges (G : ConcreteDiagram) (u v : Fin G.nv) :
    Finset (Fin G.ne) := by
  classical
  exact Finset.univ.filter fun e ↦ G.graph.IsLink e u v

/-- Unfolding lemma for `pairEdges`. -/
theorem pairEdges_def (G : ConcreteDiagram) (u v : Fin G.nv) :
    pairEdges G u v = by
      classical
      exact Finset.univ.filter fun e ↦ G.graph.IsLink e u v := by rfl

@[simp]
theorem mem_pairEdges {G : ConcreteDiagram} {u v : Fin G.nv} {e : Fin G.ne} :
    e ∈ pairEdges G u v ↔ G.graph.IsLink e u v := by
  classical
  simp [pairEdges]

/-- Number of parallel edges between vertices `u` and `v` in `G`. -/
noncomputable def edgeMult (G : ConcreteDiagram) (u v : Fin G.nv) : ℕ :=
  (pairEdges G u v).card

/-- Unfolding lemma for `edgeMult`. -/
theorem edgeMult_def (G : ConcreteDiagram) (u v : Fin G.nv) :
    edgeMult G u v = (pairEdges G u v).card := by rfl

/-- Edge multiplicity is symmetric in the two vertices. -/
theorem edgeMult_symm (G : ConcreteDiagram) (u v : Fin G.nv) :
    edgeMult G u v = edgeMult G v u := by
  have hp : pairEdges G u v = pairEdges G v u := by
    ext e; simp only [mem_pairEdges]; exact ⟨Graph.IsLink.symm, Graph.IsLink.symm⟩
  rw [edgeMult, hp, edgeMult]

/-- Loopless diagrams have zero self-multiplicity. -/
@[simp]
theorem edgeMult_self (G : ConcreteDiagram) (u : Fin G.nv) :
    edgeMult G u u = 0 := by
  have hempty : pairEdges G u u = ∅ := by
    ext e; simp only [mem_pairEdges, Finset.notMem_empty, iff_false]
    exact fun h ↦ G.ne_of_isLink h rfl
  rw [edgeMult, hempty, Finset.card_empty]

/-- Edge sets joining `u` to distinct neighbors `v₁ ≠ v₂` are disjoint. -/
theorem pairEdges_disjoint (G : ConcreteDiagram) (u : Fin G.nv) {v₁ v₂ : Fin G.nv}
    (hne : v₁ ≠ v₂) : Disjoint (pairEdges G u v₁) (pairEdges G u v₂) := by
  refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
  rw [mem_pairEdges] at h1 h2
  rcases h2.inc_right.eq_or_eq_of_isLink h1 with h2u | h21
  · exact G.ne_of_isLink h2 h2u.symm
  · exact hne h21.symm

/-- The arity of a vertex `u` is the sum of edge multiplicities to all vertices. -/
theorem arity_eq_sum_edgeMult (G : ConcreteDiagram) (u : Fin G.nv) :
    G.arity u = ∑ v : Fin G.nv, edgeMult G u v := by
  classical
  rw [ConcreteDiagram.arity_eq_card_incEdges]
  have hinc : G.incEdges u = Finset.univ.biUnion (pairEdges G u) := by
    ext e
    simp only [ConcreteDiagram.mem_incEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_pairEdges]
    rfl
  rw [hinc, Finset.card_biUnion fun v₁ _ v₂ _ hne ↦ pairEdges_disjoint G u hne]
  rfl

/-- Diagram isomorphisms preserve edge multiplicities. -/
theorem edgeMult_map {G₁ G₂ : ConcreteDiagram} (φ : DiagramIso G₁ G₂)
    (u v : Fin G₁.nv) :
    edgeMult G₂ (DiagramIso.vEquiv φ u) (DiagramIso.vEquiv φ v) = edgeMult G₁ u v := by
  rw [edgeMult, edgeMult]
  refine Finset.card_bij (fun e _ ↦ (DiagramIso.eEquiv φ).symm e) ?_ ?_ ?_
  · intro e he
    rw [mem_pairEdges] at he ⊢
    exact (DiagramIso.map_isLink_fin_iff φ ((DiagramIso.eEquiv φ).symm e) u v).mp (by
      simpa using he)
  · intro _ _ _ _ h; exact (DiagramIso.eEquiv φ).symm.injective h
  · intro e he
    refine ⟨DiagramIso.eEquiv φ e, ?_, by simp⟩
    rw [mem_pairEdges] at he ⊢
    exact (DiagramIso.map_isLink_fin_iff φ e u v).mpr he

/-- Compute `edgeMult` from an explicit endpoint characterization of `IsLink`. -/
theorem edgeMult_of_hLink {G : ConcreteDiagram} {nv ne : ℕ}
    (vE : Fin G.nv ≃ Fin nv) (eE : Fin G.ne ≃ Fin ne)
    {endA endB : Fin ne → Fin nv}
    (hLink : ∀ e u v, G.graph.IsLink (eE.symm e) (vE.symm u) (vE.symm v) ↔
      (u = endA e ∧ v = endB e) ∨ (u = endB e ∧ v = endA e))
    (u v : Fin nv) :
    edgeMult G (vE.symm u) (vE.symm v) =
      ∑ e : Fin ne,
        if (u = endA e ∧ v = endB e) ∨ (u = endB e ∧ v = endA e) then 1 else 0 := by
  classical
  rw [edgeMult, pairEdges, Finset.card_filter]
  rw [← Fintype.sum_equiv eE.symm
    (fun e ↦ if G.graph.IsLink (eE.symm e) (vE.symm u) (vE.symm v) then 1 else 0)
    (fun e ↦ if G.graph.IsLink e (vE.symm u) (vE.symm v) then 1 else 0) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [hLink e u v]

/-- Edges induced on a two-vertex subset `{u, v}` coincide with `pairEdges G u v`. -/
theorem inducedEdges_pair_eq_pairEdges (G : ConcreteDiagram) (u v : Fin G.nv) :
    inducedEdges G {u, v} = pairEdges G u v := by
  ext e
  rw [mem_inducedEdges, mem_pairEdges]
  constructor
  · rintro ⟨a, ha, b, hb, hlink⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl (G.ne_of_isLink hlink)
    · exact hlink
    · exact hlink.symm
    · exact absurd rfl (G.ne_of_isLink hlink)
  · intro hlink
    exact ⟨u, Finset.mem_insert_self _ _, v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      hlink⟩

end

private noncomputable def edgeEnds (G : ConcreteDiagram) (e : Fin G.ne) :
    Finset (Fin G.nv) := by
  classical
  exact Finset.univ.filter fun v ↦ G.graph.Inc e v

private theorem mem_edgeEnds {G : ConcreteDiagram} {e : Fin G.ne} {v : Fin G.nv} :
    v ∈ edgeEnds G e ↔ G.graph.Inc e v := by
  classical
  simp [edgeEnds]

private theorem edgeEnds_eq_pair_of_isLink {G : ConcreteDiagram} {e : Fin G.ne}
    {u v : Fin G.nv} (h : G.graph.IsLink e u v) : edgeEnds G e = {u, v} := by
  ext w
  simp only [mem_edgeEnds, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun hw ↦ hw.eq_or_eq_of_isLink h,
    fun hw ↦ hw.elim (fun hwu ↦ hwu ▸ h.inc_left) (fun hwv ↦ hwv ▸ h.inc_right)⟩

private theorem isLink_iff_edgeEnds {G : ConcreteDiagram} {e : Fin G.ne} {u v : Fin G.nv} :
    G.graph.IsLink e u v ↔ u ≠ v ∧ edgeEnds G e = {u, v} := by
  refine ⟨fun h ↦ ⟨G.ne_of_isLink h, edgeEnds_eq_pair_of_isLink h⟩, fun ⟨huv, heq⟩ ↦ ?_⟩
  obtain ⟨a, b, _, hlink⟩ := G.exists_isLink e
  have hpair : ({u, v} : Finset (Fin G.nv)) = {a, b} := heq.symm.trans
    (edgeEnds_eq_pair_of_isLink hlink)
  have hu : u = a ∨ u = b := by
    have : u ∈ ({a, b} : Finset (Fin G.nv)) := hpair ▸ Finset.mem_insert_self u {v}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hv : v = a ∨ v = b := by
    have : v ∈ ({a, b} : Finset (Fin G.nv)) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact hlink
  · exact hlink.symm
  · exact absurd rfl huv

private theorem pairEdges_eq_filter_edgeEnds (G : ConcreteDiagram) {u v : Fin G.nv}
    (huv : u ≠ v) :
    pairEdges G u v = Finset.univ.filter fun e ↦ edgeEnds G e = {u, v} := by
  ext e
  simp only [mem_pairEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    isLink_iff_edgeEnds, huv, ne_eq, not_false_eq_true]

private noncomputable def finsetImageEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : Finset α ≃ Finset β :=
  ⟨Finset.image e, Finset.image e.symm, fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩

private theorem card_edgeEnds_eq_image {G₁ G₂ : ConcreteDiagram} (vE : Fin G₁.nv ≃ Fin G₂.nv)
    (hm : ∀ u v : Fin G₁.nv, edgeMult G₁ u v = edgeMult G₂ (vE u) (vE v))
    (S : Finset (Fin G₁.nv)) :
    Fintype.card { e : Fin G₁.ne // edgeEnds G₁ e = S } =
      Fintype.card { e : Fin G₂.ne // edgeEnds G₂ e = S.image vE } := by
  classical
  by_cases hS : ∃ u v : Fin G₁.nv, u ≠ v ∧ S = {u, v}
  · obtain ⟨u, v, huv, rfl⟩ := hS
    have h1 : Fintype.card { e : Fin G₁.ne // edgeEnds G₁ e = {u, v} } = edgeMult G₁ u v := by
      rw [Fintype.card_subtype, ← pairEdges_eq_filter_edgeEnds G₁ huv, edgeMult]
    have huv2 : vE u ≠ vE v := vE.injective.ne huv
    have himg : ({u, v} : Finset (Fin G₁.nv)).image vE = {vE u, vE v} := by simp
    have h2 : Fintype.card { e : Fin G₂.ne // edgeEnds G₂ e = ({u, v} : Finset _).image vE } =
        edgeMult G₂ (vE u) (vE v) := by
      rw [himg, Fintype.card_subtype, ← pairEdges_eq_filter_edgeEnds G₂ huv2, edgeMult]
    exact h1.trans ((hm u v).trans h2.symm)
  · have h1 : Fintype.card { e : Fin G₁.ne // edgeEnds G₁ e = S } = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨e, he⟩ ↦ ?_⟩
      obtain ⟨u, v, huv, hlink⟩ := G₁.exists_isLink e
      exact hS ⟨u, v, huv, he.symm.trans (edgeEnds_eq_pair_of_isLink hlink)⟩
    have h2 : Fintype.card { e : Fin G₂.ne // edgeEnds G₂ e = S.image vE } = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨e, he⟩ ↦ ?_⟩
      obtain ⟨u₂, v₂, huv₂, hlink⟩ := G₂.exists_isLink e
      have himg : S.image vE = ({vE.symm u₂, vE.symm v₂} : Finset (Fin G₁.nv)).image vE := by
        rw [← he, edgeEnds_eq_pair_of_isLink hlink]; simp
      exact hS ⟨vE.symm u₂, vE.symm v₂, vE.symm.injective.ne huv₂,
        Finset.image_injective vE.injective himg⟩
    exact h1.trans h2.symm

public section

/-- A vertex bijection preserving all pairwise edge multiplicities lifts to a diagram
isomorphism. -/
theorem iso_of_edgeMult_eq {G₁ G₂ : ConcreteDiagram} (vE : Fin G₁.nv ≃ Fin G₂.nv)
    (hm : ∀ u v : Fin G₁.nv, edgeMult G₁ u v = edgeMult G₂ (vE u) (vE v)) :
    Nonempty (DiagramIso G₁ G₂) := by
  classical
  have hcard := card_edgeEnds_eq_image vE hm
  let eFib : (Σ S : Finset (Fin G₁.nv), { e : Fin G₁.ne // edgeEnds G₁ e = S }) ≃
      (Σ T : Finset (Fin G₂.nv), { e : Fin G₂.ne // edgeEnds G₂ e = T }) :=
    Equiv.sigmaCongr (finsetImageEquiv vE) fun S ↦ Fintype.equivOfCardEq (hcard S)
  let eE : Fin G₁.ne ≃ Fin G₂.ne :=
    (Equiv.sigmaFiberEquiv (edgeEnds G₁)).symm.trans
      (eFib.trans (Equiv.sigmaFiberEquiv (edgeEnds G₂)))
  have heEnds : ∀ e : Fin G₁.ne, edgeEnds G₂ (eE e) = (edgeEnds G₁ e).image vE := fun e ↦
    (Fintype.equivOfCardEq (hcard (edgeEnds G₁ e)) ⟨e, rfl⟩).2
  refine ⟨DiagramIso.mkFin vE eE fun e x y ↦ ?_⟩
  rw [isLink_iff_edgeEnds, isLink_iff_edgeEnds, heEnds, vE.injective.ne_iff]
  have himg : ({x, y} : Finset (Fin G₁.nv)).image vE = {vE x, vE y} := by simp
  rw [← himg, (Finset.image_injective vE.injective).eq_iff]

/-! ### Four-Vertex Four-Regular Diagrams (`\ZIVI`, `\ZIVII`, `\ZIV`) -/

private def z4DoubleCycleEndA : Fin 8 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3, 3]
private def z4DoubleCycleEndB : Fin 8 → Fin 4 := ![1, 1, 2, 2, 3, 3, 0, 0]

/-- Concrete representative of the doubled 4-cycle diagram `\ZIVI` (`L526–553`). -/
def concreteZ4DoubleCycle : ConcreteDiagram :=
  mkEndsDiagram (by omega) z4DoubleCycleEndA z4DoubleCycleEndB (fun e ↦ by fin_cases e <;> decide)
    (mkEndsGraph_connected_four z4DoubleCycleEndA z4DoubleCycleEndB
      (Graph.IsLink.reachable (e := (0 : Fin 8)) (Or.inl ⟨rfl, rfl⟩))
      ((Graph.IsLink.reachable (e := (0 : Fin 8)) (Or.inl ⟨rfl, rfl⟩)).trans
        (Graph.IsLink.reachable (e := (2 : Fin 8)) (Or.inl ⟨rfl, rfl⟩)))
      (Graph.IsLink.reachable (e := (4 : Fin 8)) (Or.inl ⟨rfl, rfl⟩)))

/-- Isomorphism class of the doubled 4-cycle diagram `\ZIVI`. -/
def z4DoubleCycle : FeynmanDiagram :=
  concreteZ4DoubleCycle.toFeynmanDiagram

private def z4DoubleMatchK4EndA : Fin 8 → Fin 4 := ![0, 0, 2, 2, 0, 0, 1, 1]
private def z4DoubleMatchK4EndB : Fin 8 → Fin 4 := ![1, 1, 3, 3, 2, 3, 2, 3]

/-- Concrete representative of `\ZIVII` (`L557–584`): `K_4` with two disjoint doubled edges. -/
def concreteZ4DoubleMatchK4 : ConcreteDiagram :=
  mkEndsDiagram (by omega) z4DoubleMatchK4EndA z4DoubleMatchK4EndB
    (fun e ↦ by fin_cases e <;> decide)
    (mkEndsGraph_connected_four z4DoubleMatchK4EndA z4DoubleMatchK4EndB
      (Graph.IsLink.reachable (e := (0 : Fin 8)) (Or.inl ⟨rfl, rfl⟩))
      (Graph.IsLink.reachable (e := (4 : Fin 8)) (Or.inl ⟨rfl, rfl⟩))
      (Graph.IsLink.reachable (e := (2 : Fin 8)) (Or.inl ⟨rfl, rfl⟩)))

/-- Isomorphism class of `\ZIVII`. -/
def z4DoubleMatchK4 : FeynmanDiagram :=
  concreteZ4DoubleMatchK4.toFeynmanDiagram

private def z4TwoBananasEndA : Fin 8 → Fin 4 := ![0, 0, 0, 2, 2, 2, 0, 1]
private def z4TwoBananasEndB : Fin 8 → Fin 4 := ![1, 1, 1, 3, 3, 3, 2, 3]

/-- Concrete representative of `\ZIV` (`L507–523`): two 3-edge sunsets joined by two edges. -/
def concreteZ4TwoBananas : ConcreteDiagram :=
  mkEndsDiagram (by omega) z4TwoBananasEndA z4TwoBananasEndB
    (fun e ↦ by fin_cases e <;> decide)
    (mkEndsGraph_connected_four z4TwoBananasEndA z4TwoBananasEndB
      (Graph.IsLink.reachable (e := (0 : Fin 8)) (Or.inl ⟨rfl, rfl⟩))
      (Graph.IsLink.reachable (e := (6 : Fin 8)) (Or.inl ⟨rfl, rfl⟩))
      (Graph.IsLink.reachable (e := (3 : Fin 8)) (Or.inl ⟨rfl, rfl⟩)))

/-- Isomorphism class of `\ZIV`. -/
def z4TwoBananas : FeynmanDiagram :=
  concreteZ4TwoBananas.toFeynmanDiagram

theorem z4DoubleCycle_def : z4DoubleCycle = concreteZ4DoubleCycle.toFeynmanDiagram := by rfl
theorem z4DoubleMatchK4_def :
    z4DoubleMatchK4 = concreteZ4DoubleMatchK4.toFeynmanDiagram := by rfl
theorem z4TwoBananas_def : z4TwoBananas = concreteZ4TwoBananas.toFeynmanDiagram := by rfl

@[simp] theorem concreteZ4DoubleCycle_nv : concreteZ4DoubleCycle.nv = 4 := by rfl
@[simp] theorem concreteZ4DoubleCycle_ne : concreteZ4DoubleCycle.ne = 8 := by rfl
@[simp] theorem concreteZ4DoubleMatchK4_nv : concreteZ4DoubleMatchK4.nv = 4 := by rfl
@[simp] theorem concreteZ4DoubleMatchK4_ne : concreteZ4DoubleMatchK4.ne = 8 := by rfl
@[simp] theorem concreteZ4TwoBananas_nv : concreteZ4TwoBananas.nv = 4 := by rfl
@[simp] theorem concreteZ4TwoBananas_ne : concreteZ4TwoBananas.ne = 8 := by rfl

@[simp] theorem z4DoubleCycle_nv : z4DoubleCycle.numVertices = 4 := by
  rw [z4DoubleCycle_def, FeynmanDiagram.numVertices_mk, concreteZ4DoubleCycle_nv]
@[simp] theorem z4DoubleCycle_ne : z4DoubleCycle.numEdges = 8 := by
  rw [z4DoubleCycle_def, FeynmanDiagram.numEdges_mk, concreteZ4DoubleCycle_ne]
@[simp] theorem z4DoubleMatchK4_nv : z4DoubleMatchK4.numVertices = 4 := by
  rw [z4DoubleMatchK4_def, FeynmanDiagram.numVertices_mk, concreteZ4DoubleMatchK4_nv]
@[simp] theorem z4DoubleMatchK4_ne : z4DoubleMatchK4.numEdges = 8 := by
  rw [z4DoubleMatchK4_def, FeynmanDiagram.numEdges_mk, concreteZ4DoubleMatchK4_ne]
@[simp] theorem z4TwoBananas_nv : z4TwoBananas.numVertices = 4 := by
  rw [z4TwoBananas_def, FeynmanDiagram.numVertices_mk, concreteZ4TwoBananas_nv]
@[simp] theorem z4TwoBananas_ne : z4TwoBananas.numEdges = 8 := by
  rw [z4TwoBananas_def, FeynmanDiagram.numEdges_mk, concreteZ4TwoBananas_ne]

/-- Edge incidence relation for `concreteZ4DoubleCycle`. -/
theorem concreteZ4DoubleCycle_isLink_iff (e : Fin 8) (u v : Fin 4) :
    concreteZ4DoubleCycle.graph.IsLink ((finCongr concreteZ4DoubleCycle_ne).symm e)
        ((finCongr concreteZ4DoubleCycle_nv).symm u)
        ((finCongr concreteZ4DoubleCycle_nv).symm v) ↔
      (u = ![0, 0, 1, 1, 2, 2, 3, 3] e ∧ v = ![1, 1, 2, 2, 3, 3, 0, 0] e) ∨
      (u = ![1, 1, 2, 2, 3, 3, 0, 0] e ∧ v = ![0, 0, 1, 1, 2, 2, 3, 3] e) := by rfl

/-- Edge incidence relation for `concreteZ4DoubleMatchK4`. -/
theorem concreteZ4DoubleMatchK4_isLink_iff (e : Fin 8) (u v : Fin 4) :
    concreteZ4DoubleMatchK4.graph.IsLink ((finCongr concreteZ4DoubleMatchK4_ne).symm e)
        ((finCongr concreteZ4DoubleMatchK4_nv).symm u)
        ((finCongr concreteZ4DoubleMatchK4_nv).symm v) ↔
      (u = ![0, 0, 2, 2, 0, 0, 1, 1] e ∧ v = ![1, 1, 3, 3, 2, 3, 2, 3] e) ∨
      (u = ![1, 1, 3, 3, 2, 3, 2, 3] e ∧ v = ![0, 0, 2, 2, 0, 0, 1, 1] e) := by rfl

/-- Edge incidence relation for `concreteZ4TwoBananas`. -/
theorem concreteZ4TwoBananas_isLink_iff (e : Fin 8) (u v : Fin 4) :
    concreteZ4TwoBananas.graph.IsLink ((finCongr concreteZ4TwoBananas_ne).symm e)
        ((finCongr concreteZ4TwoBananas_nv).symm u)
        ((finCongr concreteZ4TwoBananas_nv).symm v) ↔
      (u = ![0, 0, 0, 2, 2, 2, 0, 1] e ∧ v = ![1, 1, 1, 3, 3, 3, 2, 3] e) ∨
      (u = ![1, 1, 1, 3, 3, 3, 2, 3] e ∧ v = ![0, 0, 0, 2, 2, 2, 0, 1] e) := by rfl

/-- Explicit edge-multiplicity matrix of `concreteZ4DoubleCycle`. -/
theorem edgeMult_concreteZ4DoubleCycle (u v : Fin 4) :
    edgeMult concreteZ4DoubleCycle ((finCongr concreteZ4DoubleCycle_nv).symm u)
        ((finCongr concreteZ4DoubleCycle_nv).symm v) =
      ![![0, 2, 0, 2], ![2, 0, 2, 0], ![0, 2, 0, 2], ![2, 0, 2, 0]] u v := by
  rw [edgeMult_of_hLink (finCongr concreteZ4DoubleCycle_nv) (finCongr concreteZ4DoubleCycle_ne)
    concreteZ4DoubleCycle_isLink_iff]
  revert u v; decide

/-- Explicit edge-multiplicity matrix of `concreteZ4DoubleMatchK4`. -/
theorem edgeMult_concreteZ4DoubleMatchK4 (u v : Fin 4) :
    edgeMult concreteZ4DoubleMatchK4 ((finCongr concreteZ4DoubleMatchK4_nv).symm u)
        ((finCongr concreteZ4DoubleMatchK4_nv).symm v) =
      ![![0, 2, 1, 1], ![2, 0, 1, 1], ![1, 1, 0, 2], ![1, 1, 2, 0]] u v := by
  rw [edgeMult_of_hLink (finCongr concreteZ4DoubleMatchK4_nv) (finCongr concreteZ4DoubleMatchK4_ne)
    concreteZ4DoubleMatchK4_isLink_iff]
  revert u v; decide

/-- Explicit edge-multiplicity matrix of `concreteZ4TwoBananas`. -/
theorem edgeMult_concreteZ4TwoBananas (u v : Fin 4) :
    edgeMult concreteZ4TwoBananas ((finCongr concreteZ4TwoBananas_nv).symm u)
        ((finCongr concreteZ4TwoBananas_nv).symm v) =
      ![![0, 3, 1, 0], ![3, 0, 0, 1], ![1, 0, 0, 3], ![0, 1, 3, 0]] u v := by
  rw [edgeMult_of_hLink (finCongr concreteZ4TwoBananas_nv) (finCongr concreteZ4TwoBananas_ne)
    concreteZ4TwoBananas_isLink_iff]
  revert u v; decide

/-- Every pair of vertices in `concreteZ4DoubleCycle` has multiplicity at most `2`. -/
theorem edgeMult_concreteZ4DoubleCycle_le_two (u v : Fin concreteZ4DoubleCycle.nv) :
    edgeMult concreteZ4DoubleCycle u v ≤ 2 := by
  obtain ⟨a, rfl⟩ := (finCongr concreteZ4DoubleCycle_nv).symm.surjective u
  obtain ⟨b, rfl⟩ := (finCongr concreteZ4DoubleCycle_nv).symm.surjective v
  rw [edgeMult_concreteZ4DoubleCycle]; revert a b; decide

/-- Every pair of vertices in `concreteZ4DoubleMatchK4` has multiplicity at most `2`. -/
theorem edgeMult_concreteZ4DoubleMatchK4_le_two (u v : Fin concreteZ4DoubleMatchK4.nv) :
    edgeMult concreteZ4DoubleMatchK4 u v ≤ 2 := by
  obtain ⟨a, rfl⟩ := (finCongr concreteZ4DoubleMatchK4_nv).symm.surjective u
  obtain ⟨b, rfl⟩ := (finCongr concreteZ4DoubleMatchK4_nv).symm.surjective v
  rw [edgeMult_concreteZ4DoubleMatchK4]; revert a b; decide

/-- `\ZIVI` and `\ZIVII` represent distinct Feynman diagrams. -/
theorem z4DoubleCycle_ne_z4DoubleMatchK4 : z4DoubleCycle ≠ z4DoubleMatchK4 := by
  intro h
  rw [z4DoubleCycle_def, z4DoubleMatchK4_def, ConcreteDiagram.toFeynmanDiagram_eq_iff] at h
  obtain ⟨φ⟩ := h
  have hm := edgeMult_map φ.symm ((finCongr concreteZ4DoubleMatchK4_nv).symm 0)
    ((finCongr concreteZ4DoubleMatchK4_nv).symm 2)
  have h1 : edgeMult concreteZ4DoubleMatchK4 ((finCongr concreteZ4DoubleMatchK4_nv).symm 0)
      ((finCongr concreteZ4DoubleMatchK4_nv).symm 2) = 1 := by
    rw [edgeMult_concreteZ4DoubleMatchK4]; decide
  obtain ⟨a, ha⟩ := (finCongr concreteZ4DoubleCycle_nv).symm.surjective
    (DiagramIso.vEquiv φ.symm ((finCongr concreteZ4DoubleMatchK4_nv).symm 0))
  obtain ⟨b, hb⟩ := (finCongr concreteZ4DoubleCycle_nv).symm.surjective
    (DiagramIso.vEquiv φ.symm ((finCongr concreteZ4DoubleMatchK4_nv).symm 2))
  rw [← ha, ← hb, edgeMult_concreteZ4DoubleCycle, h1] at hm
  have hne1 : ∀ x y : Fin 4,
      ![![0, 2, 0, 2], ![2, 0, 2, 0], ![0, 2, 0, 2], ![2, 0, 2, 0]] x y ≠ 1 := by decide
  exact hne1 a b hm

/-- `\ZIVI` and `\ZIV` represent distinct Feynman diagrams. -/
theorem z4DoubleCycle_ne_z4TwoBananas : z4DoubleCycle ≠ z4TwoBananas := by
  intro h
  rw [z4DoubleCycle_def, z4TwoBananas_def, ConcreteDiagram.toFeynmanDiagram_eq_iff] at h
  obtain ⟨φ⟩ := h
  have hle := edgeMult_concreteZ4DoubleCycle_le_two
    (DiagramIso.vEquiv φ.symm ((finCongr concreteZ4TwoBananas_nv).symm 0))
    (DiagramIso.vEquiv φ.symm ((finCongr concreteZ4TwoBananas_nv).symm 1))
  have hm := edgeMult_map φ.symm ((finCongr concreteZ4TwoBananas_nv).symm 0)
    ((finCongr concreteZ4TwoBananas_nv).symm 1)
  have h3 : edgeMult concreteZ4TwoBananas ((finCongr concreteZ4TwoBananas_nv).symm 0)
      ((finCongr concreteZ4TwoBananas_nv).symm 1) = 3 := by
    rw [edgeMult_concreteZ4TwoBananas]; decide
  rw [h3] at hm; omega

/-- `\ZIVII` and `\ZIV` represent distinct Feynman diagrams. -/
theorem z4DoubleMatchK4_ne_z4TwoBananas : z4DoubleMatchK4 ≠ z4TwoBananas := by
  intro h
  rw [z4DoubleMatchK4_def, z4TwoBananas_def, ConcreteDiagram.toFeynmanDiagram_eq_iff] at h
  obtain ⟨φ⟩ := h
  have hle := edgeMult_concreteZ4DoubleMatchK4_le_two
    (DiagramIso.vEquiv φ.symm ((finCongr concreteZ4TwoBananas_nv).symm 0))
    (DiagramIso.vEquiv φ.symm ((finCongr concreteZ4TwoBananas_nv).symm 1))
  have hm := edgeMult_map φ.symm ((finCongr concreteZ4TwoBananas_nv).symm 0)
    ((finCongr concreteZ4TwoBananas_nv).symm 1)
  have h3 : edgeMult concreteZ4TwoBananas ((finCongr concreteZ4TwoBananas_nv).symm 0)
      ((finCongr concreteZ4TwoBananas_nv).symm 1) = 3 := by
    rw [edgeMult_concreteZ4TwoBananas]; decide
  rw [h3] at hm; omega

end

/-! ### Multigraph Automorphism Formula and Symmetry Factors (`128`, `32`, `144`) -/

private noncomputable def diagramAutSigmaEquiv (G : ConcreteDiagram) :
    DiagramAut G ≃
      Σ vP : { vP : Equiv.Perm (Fin G.nv) //
          ∀ u v, edgeMult G (vP u) (vP v) = edgeMult G u v },
        { eP : Equiv.Perm (Fin G.ne) // ∀ e, edgeEnds G (eP e) = (edgeEnds G e).image vP.1 } where
  toFun φ :=
    ⟨⟨DiagramIso.vEquiv φ, fun u v ↦ edgeMult_map φ u v⟩,
      ⟨DiagramIso.eEquiv φ, fun e ↦ by
        obtain ⟨u, v, _, hlink⟩ := G.exists_isLink e
        have hmap := (DiagramIso.map_isLink_fin_iff φ e u v).mpr hlink
        rw [edgeEnds_eq_pair_of_isLink hmap, edgeEnds_eq_pair_of_isLink hlink]
        simp⟩⟩
  invFun p :=
    DiagramIso.mkFin p.1.1 p.2.1 fun e x y ↦ by
      rw [isLink_iff_edgeEnds, isLink_iff_edgeEnds, p.2.2 e, p.1.1.injective.ne_iff]
      have himg : ({x, y} : Finset (Fin G.nv)).image p.1.1 = {p.1.1 x, p.1.1 y} := by simp
      rw [← himg, (Finset.image_injective p.1.1.injective).eq_iff]
  left_inv φ := DiagramIso.ext_fin (by simp) (by simp)
  right_inv p := by
    rcases p with ⟨⟨vP, hvP⟩, ⟨eP, heP⟩⟩
    refine Sigma.ext (Subtype.ext (DiagramIso.vEquiv_mkFin _ _ _)) ?_
    refine (Subtype.heq_iff_coe_eq fun x ↦ ?_).mpr (DiagramIso.eEquiv_mkFin _ _ _)
    simp [DiagramIso.vEquiv_mkFin]

private noncomputable def edgeFiberEquiv (G : ConcreteDiagram) (vP : Equiv.Perm (Fin G.nv)) :
    { eP : Equiv.Perm (Fin G.ne) // ∀ e, edgeEnds G (eP e) = (edgeEnds G e).image vP } ≃
      ((S : Finset (Fin G.nv)) →
        { e : Fin G.ne // edgeEnds G e = S } ≃
          { e : Fin G.ne // edgeEnds G e = S.image vP }) where
  toFun eP S :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨eP.1 e, (eP.2 e).trans (he ▸ rfl)⟩
      invFun := fun ⟨e', he'⟩ ↦ ⟨eP.1.symm e', Finset.image_injective vP.injective (by
        rw [← eP.2 (eP.1.symm e'), eP.1.apply_symm_apply, he'])⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (eP.1.symm_apply_apply e)
      right_inv := fun ⟨e', _⟩ ↦ Subtype.ext (eP.1.apply_symm_apply e') }
  invFun f :=
    let eFib : (Σ S : Finset (Fin G.nv), { e : Fin G.ne // edgeEnds G e = S }) ≃
        (Σ T : Finset (Fin G.nv), { e : Fin G.ne // edgeEnds G e = T }) :=
      Equiv.sigmaCongr (finsetImageEquiv vP) f
    ⟨(Equiv.sigmaFiberEquiv (edgeEnds G)).symm.trans
        (eFib.trans (Equiv.sigmaFiberEquiv (edgeEnds G))),
      fun e ↦ (f (edgeEnds G e) ⟨e, rfl⟩).2⟩
  left_inv eP := by
    refine Subtype.ext (Equiv.ext fun e ↦ ?_)
    rfl
  right_inv f := by
    funext S
    refine Equiv.ext fun ⟨e, he⟩ ↦ Subtype.ext ?_
    subst he
    rfl

private theorem card_diagramAut_of_edgeMult_matrix {G : ConcreteDiagram} {nv : ℕ}
    (vE : Fin G.nv ≃ Fin nv) {M : Fin nv → Fin nv → ℕ}
    (hM : ∀ u v : Fin nv, edgeMult G (vE.symm u) (vE.symm v) = M u v) :
    Fintype.card (DiagramAut G) =
      Fintype.card { vP : Equiv.Perm (Fin nv) // ∀ u v, M (vP u) (vP v) = M u v } *
        ∏ p ∈ Finset.univ.filter (fun p : Fin nv × Fin nv ↦ p.1 < p.2), (M p.1 p.2).factorial := by
  classical
  have hfiber : ∀ vP : { vP : Equiv.Perm (Fin G.nv) //
      ∀ u v, edgeMult G (vP u) (vP v) = edgeMult G u v },
      Fintype.card
          { eP : Equiv.Perm (Fin G.ne) // ∀ e, edgeEnds G (eP e) = (edgeEnds G e).image vP.1 } =
        ∏ S : Finset (Fin G.nv), (Fintype.card { e : Fin G.ne // edgeEnds G e = S }).factorial := by
    intro vP
    rw [Fintype.card_congr (edgeFiberEquiv G vP.1), Fintype.card_pi]
    refine Finset.prod_congr rfl fun S _ ↦ ?_
    have hcard : Fintype.card { e : Fin G.ne // edgeEnds G e = S } =
        Fintype.card { e : Fin G.ne // edgeEnds G e = S.image vP.1 } :=
      card_edgeEnds_eq_image vP.1 (fun u v ↦ (vP.2 u v).symm) S
    let eqS : { e : Fin G.ne // edgeEnds G e = S.image vP.1 } ≃
        { e : Fin G.ne // edgeEnds G e = S } := (Fintype.equivOfCardEq hcard).symm
    have hperm : ({ e : Fin G.ne // edgeEnds G e = S } ≃
          { e : Fin G.ne // edgeEnds G e = S.image vP.1 }) ≃
        Equiv.Perm { e : Fin G.ne // edgeEnds G e = S } :=
      Equiv.equivCongr (Equiv.refl _) eqS
    rw [Fintype.card_congr hperm, Fintype.card_perm]
  have hcardAut : Fintype.card (DiagramAut G) =
      Fintype.card { vP : Equiv.Perm (Fin G.nv) //
          ∀ u v, edgeMult G (vP u) (vP v) = edgeMult G u v } *
        ∏ S : Finset (Fin G.nv), (Fintype.card { e : Fin G.ne // edgeEnds G e = S }).factorial := by
    rw [Fintype.card_congr (diagramAutSigmaEquiv G), Fintype.card_sigma]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hVAut :
      Fintype.card { vP : Equiv.Perm (Fin G.nv) //
          ∀ u v, edgeMult G (vP u) (vP v) = edgeMult G u v } =
        Fintype.card { vP : Equiv.Perm (Fin nv) // ∀ u v, M (vP u) (vP v) = M u v } := by
    refine Fintype.card_congr
      { toFun := fun ⟨vP, hvP⟩ ↦ ⟨Equiv.permCongr vE vP, fun u v ↦ by
          rw [← hM, ← hM]
          simpa [Equiv.permCongr_apply] using hvP (vE.symm u) (vE.symm v)⟩
        invFun := fun ⟨vP, hvP⟩ ↦ ⟨Equiv.permCongr vE.symm vP, fun u v ↦ by
          have h := hvP (vE u) (vE v)
          rw [← hM, ← hM] at h
          simpa [Equiv.permCongr_apply] using h⟩
        left_inv := fun ⟨vP, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
        right_inv := fun ⟨vP, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply]) }
  let pairIdx : Finset (Fin nv × Fin nv) := Finset.univ.filter fun p ↦ p.1 < p.2
  let toPairSet : Fin nv × Fin nv → Finset (Fin G.nv) := fun p ↦ {vE.symm p.1, vE.symm p.2}
  have hinj : Set.InjOn toPairSet pairIdx := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, pairIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin nv)) := by
      have hm : vE.symm p₁.1 ∈ toPairSet p₂ := heq ▸ Finset.mem_insert_self _ _
      simpa [toPairSet, vE.symm.injective.eq_iff] using hm
    have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin nv)) := by
      have hm : vE.symm p₁.2 ∈ toPairSet p₂ :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simpa [toPairSet, vE.symm.injective.eq_iff] using hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · exact absurd (h1a.trans h2a.symm) (ne_of_lt hp₁)
    · exact Prod.ext h1a h2b
    · exact absurd (h1b ▸ h2a ▸ hp₁) (not_lt_of_gt hp₂)
    · exact absurd (h1b.trans h2b.symm) (ne_of_lt hp₁)
  have hprod :
      ∏ S : Finset (Fin G.nv), (Fintype.card { e : Fin G.ne // edgeEnds G e = S }).factorial =
        ∏ p ∈ pairIdx, (M p.1 p.2).factorial := by
    rw [← Finset.prod_subset (Finset.subset_univ (pairIdx.image toPairSet))]
    · rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp only [pairIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hne : vE.symm p.1 ≠ vE.symm p.2 := vE.symm.injective.ne (ne_of_lt hp)
      rw [Fintype.card_subtype, ← pairEdges_eq_filter_edgeEnds G hne, ← edgeMult_def, hM p.1 p.2]
    · intro S _ hS
      have hzero : Fintype.card { e : Fin G.ne // edgeEnds G e = S } = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨e, he⟩ ↦ ?_⟩
        obtain ⟨u, v, huv, hlink⟩ := G.exists_isLink e
        have hne : vE u ≠ vE v := vE.injective.ne huv
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine hS (Finset.mem_image.mpr ⟨(vE u, vE v), ?_, ?_⟩)
          · simp [pairIdx, hlt]
          · simp [toPairSet, ← he, edgeEnds_eq_pair_of_isLink hlink]
        · refine hS (Finset.mem_image.mpr ⟨(vE v, vE u), ?_, ?_⟩)
          · simp [pairIdx, hgt]
          · simp [toPairSet, ← he, edgeEnds_eq_pair_of_isLink hlink, Finset.pair_comm]
      rw [hzero, Nat.factorial_zero]
  rw [hcardAut, hVAut, hprod]

private def z4dcMat : Fin 4 → Fin 4 → ℕ :=
  ![![0, 2, 0, 2], ![2, 0, 2, 0], ![0, 2, 0, 2], ![2, 0, 2, 0]]

private def z4dmMat : Fin 4 → Fin 4 → ℕ :=
  ![![0, 2, 1, 1], ![2, 0, 1, 1], ![1, 1, 0, 2], ![1, 1, 2, 0]]

private def z4tbMat : Fin 4 → Fin 4 → ℕ :=
  ![![0, 3, 1, 0], ![3, 0, 0, 1], ![1, 0, 0, 3], ![0, 1, 3, 0]]

private def z4dcVPerm (r : Fin 4) (flip : Bool) : Equiv.Perm (Fin 4) where
  toFun i := if flip then r - i else r + i
  invFun j := if flip then r - j else j - r
  left_inv i := by cases flip <;> simp
  right_inv j := by cases flip <;> simp

private theorem z4dcVPerm_preserves :
    ∀ (r : Fin 4) (flip : Bool) (u v : Fin 4),
      z4dcMat (z4dcVPerm r flip u) (z4dcVPerm r flip v) = z4dcMat u v := by
  decide

private def z4dcVAutEquiv :
    { vP : Equiv.Perm (Fin 4) // ∀ u v, z4dcMat (vP u) (vP v) = z4dcMat u v } ≃
      Fin 4 × Bool where
  toFun v := (v.1 0, decide (v.1 1 = v.1 0 - 1))
  invFun p := ⟨z4dcVPerm p.1 p.2, z4dcVPerm_preserves p.1 p.2⟩
  left_inv v := by
    rcases v with ⟨vP, hvP⟩
    refine Subtype.ext (Equiv.ext fun i ↦ ?_)
    have h01 := hvP 0 1; have h02 := hvP 0 2; have h03 := hvP 0 3
    have hne02 : vP 2 ≠ vP 0 := vP.injective.ne (by decide)
    have hne13 : vP 3 ≠ vP 1 := vP.injective.ne (by decide)
    have h01' : vP 1 = vP 0 - 1 ∨ vP 1 = vP 0 + 1 := by
      revert h01; generalize vP 0 = a; generalize vP 1 = b; decide +revert
    have h02' : vP 2 = vP 0 + 2 := by
      revert h02 hne02; generalize vP 0 = a; generalize vP 2 = c; decide +revert
    have h03' : vP 3 = vP 0 - 1 ∨ vP 3 = vP 0 + 1 := by
      revert h03; generalize vP 0 = a; generalize vP 3 = d; decide +revert
    have hpm : vP 0 + 1 ≠ vP 0 - 1 := by
      generalize vP 0 = a; revert a; decide
    fin_cases i
    · change (if decide (vP 1 = vP 0 - 1) then vP 0 - 0 else vP 0 + 0) = vP 0
      cases decide (vP 1 = vP 0 - 1) <;> simp
    · change (if decide (vP 1 = vP 0 - 1) then vP 0 - 1 else vP 0 + 1) = vP 1
      rcases h01' with h | h <;> simp [h, hpm]
    · change (if decide (vP 1 = vP 0 - 1) then vP 0 - 2 else vP 0 + 2) = vP 2
      rw [h02']; generalize vP 0 = a; generalize decide (vP 1 = a - 1) = b
      revert a b; decide
    · change (if decide (vP 1 = vP 0 - 1) then vP 0 - 3 else vP 0 + 3) = vP 3
      have h3m : vP 0 - 3 = vP 0 + 1 ∧ vP 0 + 3 = vP 0 - 1 := by
        generalize vP 0 = a; revert a; decide
      rcases h01' with h1 | h1 <;> rcases h03' with h3 | h3
      · exact absurd (h3.trans h1.symm) hne13
      · simp [h1, h3, h3m.1]
      · simp [h1, h3, hpm, h3m.2]
      · exact absurd (h3.trans h1.symm) hne13
  right_inv p := by
    rcases p with ⟨r, flip⟩
    refine Prod.ext (by cases flip <;> simp [z4dcVPerm]) ?_
    revert r flip; decide

private def z4Mate : Fin 4 → Fin 4 := ![1, 0, 3, 2]
private def z4OtherLo : Fin 4 → Fin 4 := ![2, 2, 0, 0]
private def z4OtherHi : Fin 4 → Fin 4 := ![3, 3, 1, 1]

private def z4dmVFun (a : Fin 4) (b : Bool) : Fin 4 → Fin 4 :=
  ![a, z4Mate a, if b then z4OtherHi a else z4OtherLo a, if b then z4OtherLo a else z4OtherHi a]

private def z4dmVInv (a : Fin 4) (b : Bool) (j : Fin 4) : Fin 4 :=
  if j = a then 0
  else if j = z4Mate a then 1
  else if j = (if b then z4OtherHi a else z4OtherLo a) then 2
  else 3

private theorem z4dmVInv_left :
    ∀ (a : Fin 4) (b : Bool) (i : Fin 4), z4dmVInv a b (z4dmVFun a b i) = i := by
  decide

private theorem z4dmVInv_right :
    ∀ (a : Fin 4) (b : Bool) (j : Fin 4), z4dmVFun a b (z4dmVInv a b j) = j := by
  decide

private def z4dmVPerm (a : Fin 4) (b : Bool) : Equiv.Perm (Fin 4) where
  toFun := z4dmVFun a b
  invFun := z4dmVInv a b
  left_inv := z4dmVInv_left a b
  right_inv := z4dmVInv_right a b

private theorem z4dmVPerm_preserves :
    ∀ (a : Fin 4) (b : Bool) (u v : Fin 4),
      z4dmMat (z4dmVPerm a b u) (z4dmVPerm a b v) = z4dmMat u v := by
  decide

private def z4dmVAutEquiv :
    { vP : Equiv.Perm (Fin 4) // ∀ u v, z4dmMat (vP u) (vP v) = z4dmMat u v } ≃
      Fin 4 × Bool where
  toFun v := (v.1 0, decide (v.1 2 = z4OtherHi (v.1 0)))
  invFun p := ⟨z4dmVPerm p.1 p.2, z4dmVPerm_preserves p.1 p.2⟩
  left_inv v := by
    rcases v with ⟨vP, hvP⟩
    refine Subtype.ext (Equiv.ext fun i ↦ ?_)
    have h01 := hvP 0 1; have h02 := hvP 0 2; have h23 := hvP 2 3
    have hv1 : vP 1 = z4Mate (vP 0) := by
      revert h01; generalize vP 0 = a; generalize vP 1 = b; decide +revert
    have hv2 : vP 2 = z4OtherLo (vP 0) ∨ vP 2 = z4OtherHi (vP 0) := by
      revert h02; generalize vP 0 = a; generalize vP 2 = c; decide +revert
    have hv3 : vP 3 = z4Mate (vP 2) := by
      revert h23; generalize vP 2 = c; generalize vP 3 = d; decide +revert
    have hne : z4OtherLo (vP 0) ≠ z4OtherHi (vP 0) := by
      generalize vP 0 = a; revert a; decide
    have hmLo : z4Mate (z4OtherLo (vP 0)) = z4OtherHi (vP 0) := by
      generalize vP 0 = a; revert a; decide
    have hmHi : z4Mate (z4OtherHi (vP 0)) = z4OtherLo (vP 0) := by
      generalize vP 0 = a; revert a; decide
    fin_cases i
    · rfl
    · exact hv1.symm
    · change (if decide (vP 2 = z4OtherHi (vP 0)) then z4OtherHi (vP 0) else z4OtherLo (vP 0)) =
        vP 2
      rcases hv2 with h | h <;> simp [h, hne]
    · change (if decide (vP 2 = z4OtherHi (vP 0)) then z4OtherLo (vP 0) else z4OtherHi (vP 0)) =
        vP 3
      rw [hv3]
      rcases hv2 with h | h <;> simp [h, hne, hmLo, hmHi]
  right_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext rfl ?_
    revert a b; decide

private def z4Cross : Fin 4 → Fin 4 := ![2, 3, 0, 1]

private def z4tbVFun (a : Fin 4) : Fin 4 → Fin 4 :=
  ![a, z4Mate a, z4Cross a, z4Mate (z4Cross a)]

private theorem z4tbVFun_invol :
    ∀ (a i : Fin 4), z4tbVFun a (z4tbVFun a i) = i := by
  decide

private def z4tbVPerm (a : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := z4tbVFun a
  invFun := z4tbVFun a
  left_inv := z4tbVFun_invol a
  right_inv := z4tbVFun_invol a

private theorem z4tbVPerm_preserves :
    ∀ (a u v : Fin 4), z4tbMat (z4tbVPerm a u) (z4tbVPerm a v) = z4tbMat u v := by
  decide

private def z4tbVAutEquiv :
    { vP : Equiv.Perm (Fin 4) // ∀ u v, z4tbMat (vP u) (vP v) = z4tbMat u v } ≃ Fin 4 where
  toFun v := v.1 0
  invFun a := ⟨z4tbVPerm a, z4tbVPerm_preserves a⟩
  left_inv v := by
    rcases v with ⟨vP, hvP⟩
    refine Subtype.ext (Equiv.ext fun i ↦ ?_)
    have h01 := hvP 0 1; have h02 := hvP 0 2; have h23 := hvP 2 3
    have hv1 : vP 1 = z4Mate (vP 0) := by
      revert h01; generalize vP 0 = a; generalize vP 1 = b; decide +revert
    have hv2 : vP 2 = z4Cross (vP 0) := by
      revert h02; generalize vP 0 = a; generalize vP 2 = c; decide +revert
    have hv3 : vP 3 = z4Mate (vP 2) := by
      revert h23; generalize vP 2 = c; generalize vP 3 = d; decide +revert
    fin_cases i
    · rfl
    · exact hv1.symm
    · exact hv2.symm
    · exact (hv2 ▸ hv3).symm
  right_inv _ := rfl

private theorem prod_lt_fin4 (f : Fin 4 → Fin 4 → ℕ) :
    ∏ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2), f p.1 p.2 =
      f 0 1 * f 0 2 * f 0 3 * f 1 2 * f 1 3 * f 2 3 := by
  have hset : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [hset]
  simp [mul_assoc]

public section

/-- Automorphism count `|\mathrm{Aut}(\ZIVI)| = 8 \cdot 2!^4 = 128` (`L3230`). -/
theorem card_diagramAut_z4DoubleCycle :
    Fintype.card (DiagramAut concreteZ4DoubleCycle) = 128 := by
  rw [card_diagramAut_of_edgeMult_matrix (finCongr concreteZ4DoubleCycle_nv)
    (M := z4dcMat) edgeMult_concreteZ4DoubleCycle]
  rw [Fintype.card_congr z4dcVAutEquiv, prod_lt_fin4 (fun u v ↦ (z4dcMat u v).factorial)]
  norm_num [z4dcMat, Nat.factorial]

/-- Automorphism count `|\mathrm{Aut}(\ZIVII)| = 2!^3 \cdot 2!^2 = 32` (`L3231`). -/
theorem card_diagramAut_z4DoubleMatchK4 :
    Fintype.card (DiagramAut concreteZ4DoubleMatchK4) = 32 := by
  rw [card_diagramAut_of_edgeMult_matrix (finCongr concreteZ4DoubleMatchK4_nv)
    (M := z4dmMat) edgeMult_concreteZ4DoubleMatchK4]
  rw [Fintype.card_congr z4dmVAutEquiv, prod_lt_fin4 (fun u v ↦ (z4dmMat u v).factorial)]
  norm_num [z4dmMat, Nat.factorial]

/-- Automorphism count `|\mathrm{Aut}(\ZIV)| = 4 \cdot 3!^2 = 144` (`L3232`). -/
theorem card_diagramAut_z4TwoBananas :
    Fintype.card (DiagramAut concreteZ4TwoBananas) = 144 := by
  rw [card_diagramAut_of_edgeMult_matrix (finCongr concreteZ4TwoBananas_nv)
    (M := z4tbMat) edgeMult_concreteZ4TwoBananas]
  rw [Fintype.card_congr z4tbVAutEquiv, prod_lt_fin4 (fun u v ↦ (z4tbMat u v).factorial)]
  norm_num [z4tbMat, Nat.factorial]

/-- Symmetry factor `S_\mathbf{F}(\ZIVI) = 128` (`L3230`). -/
@[simp]
theorem symmFactorF_z4DoubleCycle : symmFactorF z4DoubleCycle = 128 := by
  rw [z4DoubleCycle_def, symmFactorF_mk, concreteSymmFactor_def]
  exact card_diagramAut_z4DoubleCycle

/-- Symmetry factor `S_\mathbf{F}(\ZIVII) = 32` (`L3231`). -/
@[simp]
theorem symmFactorF_z4DoubleMatchK4 : symmFactorF z4DoubleMatchK4 = 32 := by
  rw [z4DoubleMatchK4_def, symmFactorF_mk, concreteSymmFactor_def]
  exact card_diagramAut_z4DoubleMatchK4

/-- Symmetry factor `S_\mathbf{F}(\ZIV) = 144` (`L3232`). -/
@[simp]
theorem symmFactorF_z4TwoBananas : symmFactorF z4TwoBananas = 144 := by
  rw [z4TwoBananas_def, symmFactorF_mk, concreteSymmFactor_def]
  exact card_diagramAut_z4TwoBananas

/-! ### Vertex Arities, Counting Maps, and `\Phi^4_3` Degrees -/

private theorem countingMapRaw_of_nv_four_reg_four {G : ConcreteDiagram} (hnv : G.nv = 4)
    (har : ∀ v : Fin G.nv, G.arity v = 4) :
    countingMapRaw G.toFeynmanDiagram = Finsupp.single 4 4 := by
  rw [countingMapRaw_mk, ConcreteDiagram.countingMapRaw_def]
  rw [Fintype.sum_equiv (finCongr hnv) _ (fun _ : Fin 4 ↦ Finsupp.single 4 1)
    (fun v ↦ by rw [har v])]
  rw [Fin.sum_univ_four]
  simp only [← Finsupp.single_add]

/-- Every vertex of `concreteZ4DoubleCycle` has arity `4`. -/
theorem concreteZ4DoubleCycle_arity (v : Fin concreteZ4DoubleCycle.nv) :
    concreteZ4DoubleCycle.arity v = 4 := by
  obtain ⟨u, rfl⟩ := (finCongr concreteZ4DoubleCycle_nv).symm.surjective v
  rw [arity_eq_sum_edgeMult]
  rw [← Fintype.sum_equiv (finCongr concreteZ4DoubleCycle_nv).symm
    (fun w : Fin 4 ↦ edgeMult concreteZ4DoubleCycle
      ((finCongr concreteZ4DoubleCycle_nv).symm u) ((finCongr concreteZ4DoubleCycle_nv).symm w))
    (fun w ↦ edgeMult concreteZ4DoubleCycle ((finCongr concreteZ4DoubleCycle_nv).symm u) w)
    (fun _ ↦ rfl)]
  simp_rw [edgeMult_concreteZ4DoubleCycle]
  revert u; decide

/-- Every vertex of `concreteZ4DoubleMatchK4` has arity `4`. -/
theorem concreteZ4DoubleMatchK4_arity (v : Fin concreteZ4DoubleMatchK4.nv) :
    concreteZ4DoubleMatchK4.arity v = 4 := by
  obtain ⟨u, rfl⟩ := (finCongr concreteZ4DoubleMatchK4_nv).symm.surjective v
  rw [arity_eq_sum_edgeMult]
  rw [← Fintype.sum_equiv (finCongr concreteZ4DoubleMatchK4_nv).symm
    (fun w : Fin 4 ↦ edgeMult concreteZ4DoubleMatchK4
      ((finCongr concreteZ4DoubleMatchK4_nv).symm u) ((finCongr concreteZ4DoubleMatchK4_nv).symm w))
    (fun w ↦ edgeMult concreteZ4DoubleMatchK4 ((finCongr concreteZ4DoubleMatchK4_nv).symm u) w)
    (fun _ ↦ rfl)]
  simp_rw [edgeMult_concreteZ4DoubleMatchK4]
  revert u; decide

/-- Every vertex of `concreteZ4TwoBananas` has arity `4`. -/
theorem concreteZ4TwoBananas_arity (v : Fin concreteZ4TwoBananas.nv) :
    concreteZ4TwoBananas.arity v = 4 := by
  obtain ⟨u, rfl⟩ := (finCongr concreteZ4TwoBananas_nv).symm.surjective v
  rw [arity_eq_sum_edgeMult]
  rw [← Fintype.sum_equiv (finCongr concreteZ4TwoBananas_nv).symm
    (fun w : Fin 4 ↦ edgeMult concreteZ4TwoBananas
      ((finCongr concreteZ4TwoBananas_nv).symm u) ((finCongr concreteZ4TwoBananas_nv).symm w))
    (fun w ↦ edgeMult concreteZ4TwoBananas ((finCongr concreteZ4TwoBananas_nv).symm u) w)
    (fun _ ↦ rfl)]
  simp_rw [edgeMult_concreteZ4TwoBananas]
  revert u; decide

/-- Raw counting map `\Phi(\ZIVI) = z_4^4`. -/
theorem countingMapRaw_z4DoubleCycle :
    countingMapRaw z4DoubleCycle = Finsupp.single 4 4 :=
  countingMapRaw_of_nv_four_reg_four concreteZ4DoubleCycle_nv concreteZ4DoubleCycle_arity

/-- Raw counting map `\Phi(\ZIVII) = z_4^4`. -/
theorem countingMapRaw_z4DoubleMatchK4 :
    countingMapRaw z4DoubleMatchK4 = Finsupp.single 4 4 :=
  countingMapRaw_of_nv_four_reg_four concreteZ4DoubleMatchK4_nv concreteZ4DoubleMatchK4_arity

/-- Raw counting map `\Phi(\ZIV) = z_4^4`. -/
theorem countingMapRaw_z4TwoBananas :
    countingMapRaw z4TwoBananas = Finsupp.single 4 4 :=
  countingMapRaw_of_nv_four_reg_four concreteZ4TwoBananas_nv concreteZ4TwoBananas_arity

/-- Counting map value of `\ZIVI` is `z_4^4`. -/
theorem countingMap_z4DoubleCycle :
    (countingMap z4DoubleCycle).1 = Finsupp.single 4 4 := by
  rw [countingMap_val]; exact countingMapRaw_z4DoubleCycle

/-- Counting map value of `\ZIVII` is `z_4^4`. -/
theorem countingMap_z4DoubleMatchK4 :
    (countingMap z4DoubleMatchK4).1 = Finsupp.single 4 4 := by
  rw [countingMap_val]; exact countingMapRaw_z4DoubleMatchK4

/-- Counting map value of `\ZIV` is `z_4^4`. -/
theorem countingMap_z4TwoBananas :
    (countingMap z4TwoBananas).1 = Finsupp.single 4 4 := by
  rw [countingMap_val]; exact countingMapRaw_z4TwoBananas

/-- Degree of `\ZIVI` in `\Phi^4_3` (`d = 3`, `\ell = -1`) is `1`. -/
theorem diagramDeg_z4DoubleCycle_phi43 : diagramDeg 3 (-1) z4DoubleCycle = 1 := by
  rw [diagramDeg_def, z4DoubleCycle_ne, z4DoubleCycle_nv]
  norm_num

/-- Degree of `\ZIVII` in `\Phi^4_3` (`d = 3`, `\ell = -1`) is `1`. -/
theorem diagramDeg_z4DoubleMatchK4_phi43 : diagramDeg 3 (-1) z4DoubleMatchK4 = 1 := by
  rw [diagramDeg_def, z4DoubleMatchK4_ne, z4DoubleMatchK4_nv]
  norm_num

/-- Degree of `\ZIV` in `\Phi^4_3` (`d = 3`, `\ell = -1`) is `1`. -/
theorem diagramDeg_z4TwoBananas_phi43 : diagramDeg 3 (-1) z4TwoBananas = 1 := by
  rw [diagramDeg_def, z4TwoBananas_ne, z4TwoBananas_nv]
  norm_num

/-- `\ZIVI` does not lie in `\mathbf{F}_-` for `\Phi^4_3`. -/
theorem not_isNegDegDiagram_z4DoubleCycle_phi43 : ¬ IsNegDegDiagram 3 (-1) z4DoubleCycle := by
  rw [isNegDegDiagram_iff, diagramDeg_z4DoubleCycle_phi43]
  norm_num

/-- `\ZIVII` does not lie in `\mathbf{F}_-` for `\Phi^4_3`. -/
theorem not_isNegDegDiagram_z4DoubleMatchK4_phi43 :
    ¬ IsNegDegDiagram 3 (-1) z4DoubleMatchK4 := by
  rw [isNegDegDiagram_iff, diagramDeg_z4DoubleMatchK4_phi43]
  norm_num

/-- `\ZIV` does not lie in `\mathbf{F}_-` for `\Phi^4_3`. -/
theorem not_isNegDegDiagram_z4TwoBananas_phi43 : ¬ IsNegDegDiagram 3 (-1) z4TwoBananas := by
  rw [isNegDegDiagram_iff, diagramDeg_z4TwoBananas_phi43]
  norm_num

end

end Papers.arxiv_2501_08151
