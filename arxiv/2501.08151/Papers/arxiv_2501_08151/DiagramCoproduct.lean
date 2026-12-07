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

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.RingTheory.TensorProduct.Maps
public import Papers.arxiv_2501_08151.FeynmanDiagram

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Extraction-Contraction Coproducts and Twisted Antipode of Feynman Diagrams

Formalizes the extraction-contraction coproducts (`\Delta_\mathbf{F}`, `\Delta_\mathbf{F}^-`,
`\hat{\Delta}_\mathbf{F}^-`) and twisted antipode (`\mathcal{A}_\mathbf{F}`) of vacuum Feynman
diagrams under standard Lean axioms, following Bruned and Hou (`arXiv:2501.08151v3`, Sections
2.2–2.3 and 4.2, `multi_indices_QFT.tex` L1704–1761, L2666–2668, L2707–2708, L2785, L2977–2980).
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

private theorem connected_of_map {α β α' β' : Type*} {H : Graph α β} {H' : Graph α' β'}
    (hH : H.Connected) (f : α → α') (hmem : ∀ x ∈ H.vertexSet, f x ∈ H'.vertexSet)
    (hsurj : ∀ y ∈ H'.vertexSet, ∃ x ∈ H.vertexSet, f x = y)
    (hstep : ∀ e x y, H.IsLink e x y → f x = f y ∨ ∃ e', H'.IsLink e' (f x) (f y)) :
    H'.Connected := by
  have hwalk : ∀ {x y}, x ∈ H.vertexSet → H.Walk x y → H'.Reachable (f x) (f y) := by
    intro _ _ hx p; induction p with
    | nil => exact Graph.Reachable.refl (hmem _ hx)
    | @cons u v _ e hl _ ih =>
      exact (hstep e u v hl).elim (· ▸ ih hl.right_mem) fun ⟨_, h'⟩ ↦
        h'.reachable.trans (ih hl.right_mem)
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨let ⟨x, hx⟩ := hH.nonempty; ⟨f x, hmem x hx⟩, fun a b ha hb ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hsurj a ha; obtain ⟨y, hy, rfl⟩ := hsurj b hb
  have hr := hH.reachable hx hy; rw [Graph.reachable_def] at hr
  exact let ⟨_, ⟨p⟩⟩ := hr; hwalk hx p

private def finsetImageEquiv {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Finset α ≃ Finset β :=
  ⟨Finset.image e, Finset.image e.symm, fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩

/-! ### Vertex-Induced Connected Subdiagrams -/

public section

/-- The edges of `G` with both endpoints in the vertex subset `V`. -/
noncomputable def inducedEdges (G : ConcreteDiagram) (V : Finset (Fin G.nv)) :
    Finset (Fin G.ne) := by
  classical
  exact Finset.univ.filter fun e ↦ ∃ u ∈ V, ∃ v ∈ V, G.graph.IsLink e u v
@[simp] theorem mem_inducedEdges {G : ConcreteDiagram} {V : Finset (Fin G.nv)} {e : Fin G.ne} :
    e ∈ inducedEdges G V ↔ ∃ u ∈ V, ∃ v ∈ V, G.graph.IsLink e u v := by
  classical
  simp [inducedEdges]
theorem mem_inducedEdges_of_isLink {G : ConcreteDiagram} {V : Finset (Fin G.nv)}
    {e : Fin G.ne} {x y : Fin G.nv} (h : G.graph.IsLink e x y) :
    e ∈ inducedEdges G V ↔ x ∈ V ∧ y ∈ V := by
  rw [mem_inducedEdges]
  exact ⟨fun ⟨_, hu, _, hv, huv⟩ ↦ ⟨(h.left_eq_or_eq huv).elim (· ▸ hu) (· ▸ hv),
    (h.symm.left_eq_or_eq huv).elim (· ▸ hu) (· ▸ hv)⟩, fun ⟨hx, hy⟩ ↦ ⟨x, hx, y, hy, h⟩⟩

/-- Predicate asserting that `V` has at least two vertices and induces a connected subgraph. -/
def IsConnectedVertexBlock (G : ConcreteDiagram) (V : Finset (Fin G.nv)) : Prop :=
  2 ≤ V.card ∧ (G.graph.induce (V : Set (Fin G.nv))).Connected
@[simp] theorem isConnectedVertexBlock_iff {G : ConcreteDiagram} {V : Finset (Fin G.nv)} :
    IsConnectedVertexBlock G V ↔ 2 ≤ V.card ∧ (G.graph.induce (V : Set (Fin G.nv))).Connected :=
  Iff.rfl
theorem IsConnectedVertexBlock.inducedEdges_pos {G : ConcreteDiagram} {V : Finset (Fin G.nv)}
    (hV : IsConnectedVertexBlock G V) : 0 < (inducedEdges G V).card := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by omega) hV.1)
  have hr := hV.2.reachable hu hv; rw [Graph.reachable_def] at hr
  obtain ⟨_, ⟨p⟩⟩ := hr
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ y _ e hl _ =>
    exact Finset.card_pos.mpr ⟨e, mem_inducedEdges.mpr ⟨u, hl.2.1, y, hl.2.2, hl.1⟩⟩
theorem IsConnectedVertexBlock.mapIso {G₁ G₂ : ConcreteDiagram} (φ : DiagramIso G₁ G₂)
    {V : Finset (Fin G₁.nv)} (hV : IsConnectedVertexBlock G₁ V) :
    IsConnectedVertexBlock G₂ (V.image (DiagramIso.vEquiv φ)) :=
  ⟨by rw [Finset.card_image_of_injective V (DiagramIso.vEquiv φ).injective]; exact hV.1,
    connected_of_map hV.2 (DiagramIso.vEquiv φ)
      (fun _ hx ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      (fun _ hy ↦ Finset.mem_image.mp (Finset.mem_coe.mp hy))
      (fun e x y hl ↦ Or.inr ⟨DiagramIso.eEquiv φ e, (DiagramIso.map_isLink_fin_iff φ e x y).mpr
        hl.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl.2.1),
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl.2.2)⟩)⟩

/-- The concrete Feynman diagram induced on a connected vertex block `V`. -/
noncomputable def inducedSubdiagram (G : ConcreteDiagram) (V : Finset (Fin G.nv))
    (hV : IsConnectedVertexBlock G V) : ConcreteDiagram :=
  let eV := (V.orderIsoOfFin rfl).toEquiv
  let eE := ((inducedEdges G V).orderIsoOfFin rfl).toEquiv
  { nv := V.card, ne := (inducedEdges G V).card
    graph :=
      { vertexSet := Set.univ, edgeSet := Set.univ
        IsLink := fun e x y ↦ G.graph.IsLink (eE e).1 (eV x).1 (eV y).1
        isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 ↦
          (h1.left_eq_or_eq h2).imp (fun h ↦ eV.injective (Subtype.ext h))
            (fun h ↦ eV.injective (Subtype.ext h))
        edge_mem_iff_exists_isLink := fun e ↦ by
          simp only [Set.mem_univ, true_iff]
          obtain ⟨u, hu, v, hv, huv⟩ := mem_inducedEdges.mp (eE e).2
          exact ⟨eV.symm ⟨u, hu⟩, eV.symm ⟨v, hv⟩, by simpa using huv⟩ }
    vertexSet_eq := rfl, edgeSet_eq := rfl
    loopless := ⟨fun e x h ↦ G.not_isLoopAt (eE e).1 (eV x).1 h⟩
    connected := by
      have h0 : 0 < V.card := Nat.lt_of_lt_of_le (by omega) hV.1
      refine connected_of_map hV.2
        (fun x ↦ if hx : x ∈ V then eV.symm ⟨x, hx⟩ else ⟨0, h0⟩) (fun _ _ ↦ trivial)
        (fun y _ ↦ ⟨(eV y).1, (eV y).2, by simp [(eV y).2]⟩) fun e x y hl ↦ ?_
      have hx : x ∈ V := hl.2.1; have hy : y ∈ V := hl.2.2
      refine Or.inr ⟨eE.symm ⟨e, mem_inducedEdges.mpr ⟨x, hx, y, hy, hl.1⟩⟩, ?_⟩
      change G.graph.IsLink (eE (eE.symm _)).1 _ _
      simp only [hx, hy, ↓reduceDIte, Equiv.apply_symm_apply]; exact hl.1
    ne_pos := hV.inducedEdges_pos }

section InducedAPI
variable (G : ConcreteDiagram) (V : Finset (Fin G.nv)) (hV : IsConnectedVertexBlock G V)
@[simp] theorem inducedSubdiagram_nv : (inducedSubdiagram G V hV).nv = V.card := by rfl
@[simp] theorem inducedSubdiagram_ne :
    (inducedSubdiagram G V hV).ne = (inducedEdges G V).card := by rfl
/-- Canonical bijection between vertices of `inducedSubdiagram G V hV` and `V`. -/
noncomputable def inducedSubdiagram_vertexEquiv : Fin (inducedSubdiagram G V hV).nv ≃ V :=
  (V.orderIsoOfFin rfl).toEquiv
/-- Canonical bijection between edges of `inducedSubdiagram G V hV` and `inducedEdges G V`. -/
noncomputable def inducedSubdiagram_edgeEquiv :
    Fin (inducedSubdiagram G V hV).ne ≃ inducedEdges G V :=
  ((inducedEdges G V).orderIsoOfFin rfl).toEquiv
theorem inducedSubdiagram_isLink_iff (e : Fin (inducedSubdiagram G V hV).ne)
    (x y : Fin (inducedSubdiagram G V hV).nv) :
    (inducedSubdiagram G V hV).graph.IsLink e x y ↔
      G.graph.IsLink (inducedSubdiagram_edgeEquiv G V hV e).1
        (inducedSubdiagram_vertexEquiv G V hV x).1
        (inducedSubdiagram_vertexEquiv G V hV y).1 := by rfl
end InducedAPI

/-- Isomorphism between induced subdiagrams induced by a diagram isomorphism. -/
noncomputable def inducedSubdiagram_iso {G₁ G₂ : ConcreteDiagram} (φ : DiagramIso G₁ G₂)
    {V : Finset (Fin G₁.nv)} (hV : IsConnectedVertexBlock G₁ V) :
    DiagramIso (inducedSubdiagram G₁ V hV)
      (inducedSubdiagram G₂ (V.image (DiagramIso.vEquiv φ)) (hV.mapIso φ)) := by
  have hvM : ∀ x, x ∈ V ↔ DiagramIso.vEquiv φ x ∈ V.image (DiagramIso.vEquiv φ) := fun _ ↦ by
    simp [(DiagramIso.vEquiv φ).injective.eq_iff]
  have heM : ∀ e, e ∈ inducedEdges G₁ V ↔
      DiagramIso.eEquiv φ e ∈ inducedEdges G₂ (V.image (DiagramIso.vEquiv φ)) := fun e ↦ by
    obtain ⟨u, v, _, huv⟩ := G₁.exists_isLink e
    rw [mem_inducedEdges_of_isLink ((DiagramIso.map_isLink_fin_iff φ e u v).mpr huv),
      mem_inducedEdges_of_isLink huv, hvM, hvM]
  let V₂ := V.image (DiagramIso.vEquiv φ)
  let vE := (inducedSubdiagram_vertexEquiv G₁ V hV).trans
    ((Equiv.subtypeEquiv (DiagramIso.vEquiv φ) hvM).trans
      (inducedSubdiagram_vertexEquiv G₂ V₂ (hV.mapIso φ)).symm)
  let eE := (inducedSubdiagram_edgeEquiv G₁ V hV).trans
    ((Equiv.subtypeEquiv (DiagramIso.eEquiv φ) heM).trans
      (inducedSubdiagram_edgeEquiv G₂ V₂ (hV.mapIso φ)).symm)
  refine DiagramIso.mkFin vE eE fun e x y ↦ ?_
  rw [inducedSubdiagram_isLink_iff, inducedSubdiagram_isLink_iff]
  dsimp only [vE, eE, V₂]; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (DiagramIso.map_isLink_fin_iff φ _ _ _).symm

theorem inducedSubdiagram_toFeynmanDiagram_eq_of_iso {G₁ G₂ : ConcreteDiagram}
    (φ : DiagramIso G₁ G₂) {V : Finset (Fin G₁.nv)} (hV : IsConnectedVertexBlock G₁ V) :
    (inducedSubdiagram G₁ V hV).toFeynmanDiagram =
      (inducedSubdiagram G₂ (V.image (DiagramIso.vEquiv φ)) (hV.mapIso φ)).toFeynmanDiagram :=
  ConcreteDiagram.toFeynmanDiagram_eq_iff.mpr ⟨inducedSubdiagram_iso φ hV⟩

end

/-! ### Admissible Subforests -/

@[expose] public section
/-- A nonempty pairwise-disjoint collection of proper connected vertex blocks in `G`. -/
structure AdmissibleSubforest (G : ConcreteDiagram) where
  /-- The underlying set of vertex blocks. -/
  blocks : Finset (Finset (Fin G.nv))
  /-- At least one block is extracted. -/
  blocks_nonempty : blocks.Nonempty
  /-- Each block has at least two vertices and induces a connected subgraph. -/
  blocks_valid : ∀ V ∈ blocks, IsConnectedVertexBlock G V
  /-- Distinct blocks are vertex-disjoint. -/
  blocks_disjoint : (blocks : Set (Finset (Fin G.nv))).PairwiseDisjoint id
  /-- Extracting the whole diagram as a single block is excluded. -/
  not_full : blocks ≠ {Finset.univ}
end

public section
namespace AdmissibleSubforest
variable {G G₁ G₂ : ConcreteDiagram}

@[ext] theorem ext {S₁ S₂ : AdmissibleSubforest G} (h : S₁.blocks = S₂.blocks) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]; exact h
theorem eq_of_mem_of_mem (S : AdmissibleSubforest G) {V W : Finset (Fin G.nv)}
    (hV : V ∈ S.blocks) (hW : W ∈ S.blocks) {v : Fin G.nv} (hvV : v ∈ V) (hvW : v ∈ W) :
    V = W := by
  by_contra hne; exact Finset.disjoint_left.mp (S.blocks_disjoint hV hW hne) hvV hvW
/-- `AdmissibleSubforest G` is finite via its injection `blocks` into finsets of finsets. -/
noncomputable instance instFintypeAdmissibleSubforest (G : ConcreteDiagram) :
    Fintype (AdmissibleSubforest G) :=
  Fintype.ofInjective (fun S : AdmissibleSubforest G ↦ S.blocks) fun _ _ h ↦ ext h
theorem block_card_lt (S : AdmissibleSubforest G) {V : Finset (Fin G.nv)} (hV : V ∈ S.blocks) :
    V.card < G.nv := by
  refine lt_of_le_of_ne (by simpa using Finset.card_le_univ V) fun heq ↦ S.not_full ?_
  have hVu : V = Finset.univ := Finset.eq_univ_of_card V (by simpa using heq)
  ext W; simp only [Finset.mem_singleton]
  refine ⟨fun hW ↦ ?_, fun hW ↦ hW ▸ hVu ▸ hV⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) (S.blocks_valid W hW).1)
  exact (S.eq_of_mem_of_mem hW hV hv (hVu ▸ Finset.mem_univ v)).trans hVu

private def mapIsoFun (φ : DiagramIso G₁ G₂) (S : AdmissibleSubforest G₁) :
    AdmissibleSubforest G₂ where
  blocks := S.blocks.image (finsetImageEquiv (DiagramIso.vEquiv φ))
  blocks_nonempty := S.blocks_nonempty.image _
  blocks_valid := fun _ hW ↦ let ⟨V, hV, hEq⟩ := Finset.mem_image.mp hW
    hEq ▸ (S.blocks_valid V hV).mapIso φ
  blocks_disjoint := fun _ hW₁ _ hW₂ hne ↦ by
    obtain ⟨V₁, hV₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hW₁)
    obtain ⟨V₂, hV₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hW₂)
    refine Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
    obtain ⟨_, ha, rfl⟩ := Finset.mem_image.mp hx₁; obtain ⟨_, hb, hab⟩ := Finset.mem_image.mp hx₂
    exact Finset.disjoint_left.mp (S.blocks_disjoint hV₁ hV₂ fun h ↦ hne (congrArg _ h))
      ha ((DiagramIso.vEquiv φ).injective hab ▸ hb)
  not_full := fun hfull ↦ S.not_full <| by
    let e := finsetImageEquiv (DiagramIso.vEquiv φ)
    have hu : e Finset.univ = Finset.univ := by
      ext y; exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦
        Finset.mem_image.mpr ⟨(DiagramIso.vEquiv φ).symm y, Finset.mem_univ _, by simp⟩⟩
    ext V; rw [← show e V ∈ S.blocks.image e ↔ V ∈ S.blocks by simp [e.injective.eq_iff],
      hfull, Finset.mem_singleton, Finset.mem_singleton, ← hu, e.injective.eq_iff]

private theorem mapIsoFun_symm (φ : DiagramIso G₁ G₂) (S : AdmissibleSubforest G₁) :
    mapIsoFun φ.symm (mapIsoFun φ S) = S := by
  ext V; simp only [mapIsoFun, finsetImageEquiv, Equiv.coe_fn_mk, Finset.mem_image,
    DiagramIso.vEquiv_symm]
  exact ⟨fun ⟨_, ⟨U, hU, rfl⟩, hUV⟩ ↦ (by rw [← hUV]; ext; simp : U = V) ▸ hU,
    fun hV ↦ ⟨V.image (DiagramIso.vEquiv φ), ⟨V, hV, rfl⟩, by ext; simp⟩⟩

/-- Transport of admissible subforests along a diagram isomorphism. -/
def mapIso (φ : DiagramIso G₁ G₂) : AdmissibleSubforest G₁ ≃ AdmissibleSubforest G₂ :=
  ⟨mapIsoFun φ, mapIsoFun φ.symm, mapIsoFun_symm φ, fun S ↦ by
    simpa [Graph.Iso.symm_symm] using mapIsoFun_symm φ.symm S⟩
@[simp] theorem mapIso_blocks (φ : DiagramIso G₁ G₂) (S : AdmissibleSubforest G₁) :
    (mapIso φ S).blocks = S.blocks.image (Finset.image (DiagramIso.vEquiv φ)) := by rfl
theorem mem_mapIso_blocks_iff (φ : DiagramIso G₁ G₂) (S : AdmissibleSubforest G₁)
    (V : Finset (Fin G₁.nv)) :
    V.image (DiagramIso.vEquiv φ) ∈ (mapIso φ S).blocks ↔ V ∈ S.blocks := by
  have hi : Function.Injective (Finset.image (DiagramIso.vEquiv φ)) :=
    (finsetImageEquiv (DiagramIso.vEquiv φ)).injective
  rw [mapIso_blocks]; simp [hi.eq_iff]
/-- Bijection between blocks of `S` and blocks of `mapIso φ S`. -/
def blockEquivIso (φ : DiagramIso G₁ G₂) (S : AdmissibleSubforest G₁) :
    S.blocks ≃ (mapIso φ S).blocks :=
  Equiv.subtypeEquiv (finsetImageEquiv (DiagramIso.vEquiv φ)) fun V ↦
    (mem_mapIso_blocks_iff φ S V).symm

/-- The forest of Feynman diagrams extracted from `G` by an admissible subforest `S`. -/
noncomputable def extractedForest (S : AdmissibleSubforest G) : DiagramForest :=
  ∑ V : S.blocks,
    Finsupp.single (inducedSubdiagram G V.1 (S.blocks_valid V.1 V.2)).toFeynmanDiagram 1
theorem extractedForest_def (S : AdmissibleSubforest G) : S.extractedForest = ∑ V : S.blocks,
    Finsupp.single (inducedSubdiagram G V.1 (S.blocks_valid V.1 V.2)).toFeynmanDiagram 1 := by rfl
theorem mem_support_extractedForest_iff (S : AdmissibleSubforest G) {Γ : FeynmanDiagram} :
    Γ ∈ S.extractedForest.support ↔ ∃ (V : Finset (Fin G.nv)) (hV : V ∈ S.blocks),
      (inducedSubdiagram G V (S.blocks_valid V hV)).toFeynmanDiagram = Γ := by
  classical
  rw [Finsupp.mem_support_iff, extractedForest_def]
  change (Finsupp.applyAddHom Γ) (∑ V : S.blocks, _) ≠ 0 ↔ _
  rw [map_sum, ne_eq, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_imp_iff, not_forall, Finsupp.applyAddHom_apply,
    Finsupp.single_apply, ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not]
  exact ⟨fun ⟨⟨V, hV⟩, h⟩ ↦ ⟨V, hV, h⟩, fun ⟨V, hV, h⟩ ↦ ⟨⟨V, hV⟩, h⟩⟩
theorem extractedForest_ne_zero (S : AdmissibleSubforest G) : S.extractedForest ≠ 0 :=
  let ⟨V, hV⟩ := S.blocks_nonempty
  Finsupp.support_nonempty_iff.mp ⟨_, (mem_support_extractedForest_iff S).mpr ⟨V, hV, rfl⟩⟩
theorem isNegDegForest_extractedForest_iff (d : ℕ) (ℓ : ℝ) (S : AdmissibleSubforest G) :
    IsNegDegForest d ℓ S.extractedForest ↔ ∀ (V : Finset (Fin G.nv)) (hV : V ∈ S.blocks),
      IsNegDegDiagram d ℓ (inducedSubdiagram G V (S.blocks_valid V hV)).toFeynmanDiagram := by
  rw [isNegDegForest_iff]
  exact ⟨fun h V hV ↦ h.2 _ ((mem_support_extractedForest_iff S).mpr ⟨V, hV, rfl⟩),
    fun h ↦ ⟨S.extractedForest_ne_zero, fun _ hΓ ↦
      let ⟨V, hV, hEq⟩ := (mem_support_extractedForest_iff S).mp hΓ; hEq ▸ h V hV⟩⟩

theorem numVertices_lt_of_mem_extractedForest (S : AdmissibleSubforest G)
    {Γ : FeynmanDiagram} (hΓ : Γ ∈ S.extractedForest.support) : Γ.numVertices < G.nv := by
  obtain ⟨V, hV, rfl⟩ := (mem_support_extractedForest_iff S).mp hΓ; simpa using S.block_card_lt hV

theorem extractedForest_mapIso (φ : DiagramIso G₁ G₂) (S : AdmissibleSubforest G₁) :
    (mapIso φ S).extractedForest = S.extractedForest := by
  rw [extractedForest_def, extractedForest_def]
  refine (Fintype.sum_equiv (blockEquivIso φ S) _ _ fun V ↦ ?_).symm
  dsimp only [blockEquivIso, Equiv.subtypeEquiv_apply, finsetImageEquiv, Equiv.coe_fn_mk]
  exact congrArg (fun Γ ↦ Finsupp.single Γ 1)
    (inducedSubdiagram_toFeynmanDiagram_eq_of_iso φ (S.blocks_valid V.1 V.2))

end AdmissibleSubforest

end

@[expose] public section

/-- Admissible subforests whose extracted connected diagrams all have non-positive degree. -/
abbrev NegDegAdmissibleSubforest (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) :=
  {S : AdmissibleSubforest G // IsNegDegForest d ℓ S.extractedForest}

/-! ### Contraction of Admissible Subforests -/

/-- Vertices of the contracted diagram: one per block plus all uncontracted vertices. -/
abbrev ContractVertex (G : ConcreteDiagram) (S : AdmissibleSubforest G) :=
  S.blocks ⊕ {v : Fin G.nv // ∀ V ∈ S.blocks, v ∉ V}

end

public section

/-- Edges surviving contraction of `S`: those not wholly contained in any block of `S`. -/
noncomputable def contractEdges (G : ConcreteDiagram) (S : AdmissibleSubforest G) :
    Finset (Fin G.ne) :=
  Finset.univ.filter fun e ↦ ∀ V ∈ S.blocks, e ∉ inducedEdges G V
theorem mem_contractEdges {G : ConcreteDiagram} {S : AdmissibleSubforest G} {e : Fin G.ne} :
    e ∈ contractEdges G S ↔ ∀ V ∈ S.blocks, e ∉ inducedEdges G V := by simp [contractEdges]
theorem mem_contractEdges_of_isLink {G : ConcreteDiagram} {S : AdmissibleSubforest G}
    {e : Fin G.ne} {x y : Fin G.nv} (h : G.graph.IsLink e x y) :
    e ∈ contractEdges G S ↔ ∀ V ∈ S.blocks, ¬ (x ∈ V ∧ y ∈ V) := by
  rw [mem_contractEdges]; exact forall₂_congr fun _ _ ↦ by rw [mem_inducedEdges_of_isLink h]

private noncomputable def contractVertexOf (G : ConcreteDiagram) (S : AdmissibleSubforest G)
    (v : Fin G.nv) : ContractVertex G S :=
  if h : ∃ V ∈ S.blocks, v ∈ V then Sum.inl ⟨h.choose, h.choose_spec.1⟩
  else Sum.inr ⟨v, fun V hV hv ↦ h ⟨V, hV, hv⟩⟩

private theorem contractVertexOf_of_mem {G : ConcreteDiagram} (S : AdmissibleSubforest G)
    {V : Finset (Fin G.nv)} (hV : V ∈ S.blocks) {v : Fin G.nv} (hv : v ∈ V) :
    contractVertexOf G S v = Sum.inl ⟨V, hV⟩ := by
  unfold contractVertexOf; split_ifs with h
  · exact congrArg Sum.inl (Subtype.ext
      (S.eq_of_mem_of_mem h.choose_spec.1 hV h.choose_spec.2 hv))
  · exact absurd ⟨V, hV, hv⟩ h

private theorem contractVertexOf_of_notMem {G : ConcreteDiagram} (S : AdmissibleSubforest G)
    {v : Fin G.nv} (hv : ∀ V ∈ S.blocks, v ∉ V) : contractVertexOf G S v = Sum.inr ⟨v, hv⟩ := by
  unfold contractVertexOf; split_ifs with h
  · exact absurd h.choose_spec.2 (hv _ h.choose_spec.1)
  · rfl

private theorem contractVertexOf_eq_iff {G : ConcreteDiagram} (S : AdmissibleSubforest G)
    {x y : Fin G.nv} :
    contractVertexOf G S x = contractVertexOf G S y ↔ x = y ∨ ∃ V ∈ S.blocks, x ∈ V ∧ y ∈ V := by
  unfold contractVertexOf; split_ifs with hx hy hy
  · simp only [Sum.inl.injEq, Subtype.mk.injEq]
    refine ⟨fun h ↦ Or.inr ⟨hx.choose, hx.choose_spec.1, hx.choose_spec.2, h ▸ hy.choose_spec.2⟩,
      fun h ↦ h.elim (fun hxy ↦ S.eq_of_mem_of_mem hx.choose_spec.1 hy.choose_spec.1
        hx.choose_spec.2 (hxy ▸ hy.choose_spec.2)) fun ⟨_, hU, hxU, hyU⟩ ↦
      (S.eq_of_mem_of_mem hx.choose_spec.1 hU hx.choose_spec.2 hxU).trans
        (S.eq_of_mem_of_mem hy.choose_spec.1 hU hy.choose_spec.2 hyU).symm⟩
  · exact ⟨(fun h ↦ by cases h), fun h ↦ h.elim (fun hxy ↦ hy ⟨hx.choose, hx.choose_spec.1,
      hxy ▸ hx.choose_spec.2⟩) fun ⟨W, hW, _, hyW⟩ ↦ hy ⟨W, hW, hyW⟩⟩
  · exact ⟨(fun h ↦ by cases h), fun h ↦ h.elim (fun hxy ↦ hx ⟨hy.choose, hy.choose_spec.1,
      hxy.symm ▸ hy.choose_spec.2⟩) fun ⟨W, hW, hxW, _⟩ ↦ hx ⟨W, hW, hxW⟩⟩
  · simp only [Sum.inr.injEq, Subtype.mk.injEq]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨U, hU, hxU, _⟩ ↦ absurd ⟨U, hU, hxU⟩ hx⟩

private theorem contractVertexOf_surjective {G : ConcreteDiagram} (S : AdmissibleSubforest G) :
    Function.Surjective (contractVertexOf G S) := by
  rintro (⟨V, hV⟩ | ⟨v, hv⟩)
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) (S.blocks_valid V hV).1)
    exact ⟨v, contractVertexOf_of_mem S hV hv⟩
  · exact ⟨v, contractVertexOf_of_notMem S hv⟩

private theorem contractEdges_pos (G : ConcreteDiagram) (S : AdmissibleSubforest G) :
    0 < (contractEdges G S).card := by
  obtain ⟨V, hV⟩ := S.blocks_nonempty
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) (S.blocks_valid V hV).1)
  have hlt := S.block_card_lt hV
  obtain ⟨w, hw⟩ : ∃ w : Fin G.nv, w ∉ V := by
    by_contra hall; push Not at hall
    rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin] at hlt
    exact lt_irrefl _ hlt
  have hne : contractVertexOf G S v ≠ contractVertexOf G S w := fun h ↦
    ((contractVertexOf_eq_iff S).mp h).elim (fun hvw ↦ hw (hvw ▸ hv)) fun ⟨_, hU, hvU, hwU⟩ ↦
      hw (S.eq_of_mem_of_mem hV hU hv hvU ▸ hwU)
  have hstep : ∀ {a b}, G.graph.Walk a b →
      contractVertexOf G S a ≠ contractVertexOf G S b → (contractEdges G S).Nonempty := by
    intro _ _ p; induction p with
    | nil => exact fun h ↦ absurd rfl h
    | @cons x y _ e hl _ ih =>
      exact fun hxz ↦ if hxy : contractVertexOf G S x = contractVertexOf G S y then ih (hxy ▸ hxz)
        else ⟨e, (mem_contractEdges_of_isLink hl).mpr fun U hU hm ↦
          hxy ((contractVertexOf_eq_iff S).mpr (Or.inr ⟨U, hU, hm⟩))⟩
  have hr := G.connected.reachable (G.mem_vertexSet v) (G.mem_vertexSet w)
  rw [Graph.reachable_def] at hr; exact let ⟨_, ⟨p⟩⟩ := hr; Finset.card_pos.mpr (hstep p hne)

/-- Contraction `G / S` of an admissible subforest `S` in `G` to single vertices. -/
noncomputable def contract (G : ConcreteDiagram) (S : AdmissibleSubforest G) : ConcreteDiagram :=
  let eV := (Fintype.equivFin (ContractVertex G S)).symm
  let eE := ((contractEdges G S).orderIsoOfFin rfl).toEquiv
  let p := fun v ↦ eV.symm (contractVertexOf G S v)
  { nv := Fintype.card (ContractVertex G S), ne := (contractEdges G S).card
    graph :=
      { vertexSet := Set.univ, edgeSet := Set.univ
        IsLink := fun e a b ↦ ∃ x y, G.graph.IsLink (eE e).1 x y ∧ p x = a ∧ p y = b
        isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨x, y, h, hx, hy⟩ ↦ ⟨y, x, h.symm, hy, hx⟩⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨_, _, h₁, hx₁, _⟩ ⟨_, _, h₂, hx₂, hy₂⟩ ↦ by
          rcases h₁.left_eq_or_eq h₂ with rfl | rfl
          · exact Or.inl (hx₁.symm.trans hx₂)
          · exact Or.inr (hx₁.symm.trans hy₂)
        edge_mem_iff_exists_isLink := fun e ↦ by
          simp only [Set.mem_univ, true_iff]
          obtain ⟨x, y, _, hxy⟩ := G.exists_isLink (eE e).1
          exact ⟨p x, p y, x, y, hxy, rfl, rfl⟩ }
    vertexSet_eq := rfl, edgeSet_eq := rfl
    loopless := ⟨fun e _ h ↦ by
      rcases h with ⟨x, y, hxy, hx, hy⟩
      rcases (contractVertexOf_eq_iff S).mp (eV.symm.injective (hx.trans hy.symm)) with
        rfl | ⟨V, hV, hxV, hyV⟩
      · exact G.ne_of_isLink hxy rfl
      · exact (mem_contractEdges_of_isLink hxy).mp (eE e).2 V hV ⟨hxV, hyV⟩⟩
    connected := by
      refine connected_of_map G.connected p (fun _ _ ↦ trivial)
        (fun a _ ↦ let ⟨v, hv⟩ := contractVertexOf_surjective S (eV a)
          ⟨v, G.mem_vertexSet v, by simp [p, hv]⟩)
        fun e x y hl ↦ if hxy : p x = p y then Or.inl hxy else
          Or.inr ⟨eE.symm ⟨e, (mem_contractEdges_of_isLink hl).mpr fun V hV hm ↦
            hxy (congrArg eV.symm ((contractVertexOf_eq_iff S).mpr (Or.inr ⟨V, hV, hm⟩)))⟩,
            x, y, by simpa using hl, rfl, rfl⟩
    ne_pos := contractEdges_pos G S }

section ContractAPI
variable (G : ConcreteDiagram) (S : AdmissibleSubforest G)
/-- Canonical bijection between vertices of `contract G S` and `ContractVertex G S`. -/
noncomputable def contract_vertexEquiv : Fin (contract G S).nv ≃ ContractVertex G S :=
  (Fintype.equivFin (ContractVertex G S)).symm
/-- Canonical bijection between edges of `contract G S` and `contractEdges G S`. -/
noncomputable def contract_edgeEquiv : Fin (contract G S).ne ≃ contractEdges G S :=
  ((contractEdges G S).orderIsoOfFin rfl).toEquiv
/-- Canonical vertex projection `Fin G.nv → Fin (contract G S).nv` of a contraction. -/
noncomputable def contractProj (v : Fin G.nv) : Fin (contract G S).nv :=
  (contract_vertexEquiv G S).symm (contractVertexOf G S v)
theorem contract_isLink_iff (e : Fin (contract G S).ne) (a b : Fin (contract G S).nv) :
    (contract G S).graph.IsLink e a b ↔ ∃ x y : Fin G.nv,
      G.graph.IsLink (contract_edgeEquiv G S e).1 x y ∧
        contractProj G S x = a ∧ contractProj G S y = b := by rfl
theorem contractProj_of_mem {V : Finset (Fin G.nv)} (hV : V ∈ S.blocks)
    {v : Fin G.nv} (hv : v ∈ V) :
    contractProj G S v = (contract_vertexEquiv G S).symm (Sum.inl ⟨V, hV⟩) := by
  rw [contractProj, contractVertexOf_of_mem S hV hv]
theorem contractProj_of_notMem {v : Fin G.nv} (hv : ∀ V ∈ S.blocks, v ∉ V) :
    contractProj G S v = (contract_vertexEquiv G S).symm (Sum.inr ⟨v, hv⟩) := by
  rw [contractProj, contractVertexOf_of_notMem S hv]
theorem contractProj_eq_iff {x y : Fin G.nv} :
    contractProj G S x = contractProj G S y ↔ x = y ∨ ∃ V ∈ S.blocks, x ∈ V ∧ y ∈ V := by
  rw [contractProj, contractProj, (contract_vertexEquiv G S).symm.injective.eq_iff,
    contractVertexOf_eq_iff]
theorem contractProj_surjective : Function.Surjective (contractProj G S) :=
  (contract_vertexEquiv G S).symm.surjective.comp (contractVertexOf_surjective S)
theorem contract_nv_lt : (contract G S).nv < G.nv := by
  let U : Finset (Fin G.nv) := S.blocks.biUnion id
  have hpart : (Finset.univ \ U).card + U.card = G.nv := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  have hUc : U.card = ∑ V ∈ S.blocks, V.card :=
    Finset.card_biUnion fun _ hV _ hW hne ↦ S.blocks_disjoint hV hW hne
  have hout : Fintype.card {v : Fin G.nv // ∀ V ∈ S.blocks, v ∉ V} = (Finset.univ \ U).card := by
    rw [Fintype.card_subtype]; congr 1; ext; simp [U]
  have hsum : S.blocks.card < ∑ V ∈ S.blocks, V.card := by
    simpa using Finset.sum_lt_sum_of_nonempty S.blocks_nonempty (f := fun _ ↦ 1)
      fun V hV ↦ Nat.lt_of_lt_of_le (by omega) (S.blocks_valid V hV).1
  change Fintype.card (ContractVertex G S) < G.nv
  rw [Fintype.card_sum, Fintype.card_coe, hout]; omega
end ContractAPI

/-- Isomorphism between contracted diagrams induced by a diagram isomorphism. -/
noncomputable def contract_iso {G₁ G₂ : ConcreteDiagram} (φ : DiagramIso G₁ G₂)
    (S : AdmissibleSubforest G₁) :
    DiagramIso (contract G₁ S) (contract G₂ (AdmissibleSubforest.mapIso φ S)) := by
  let S₂ := AdmissibleSubforest.mapIso φ S
  have hbm := AdmissibleSubforest.mem_mapIso_blocks_iff φ S
  have houtM : ∀ v, (∀ V ∈ S.blocks, v ∉ V) ↔ ∀ W ∈ S₂.blocks, DiagramIso.vEquiv φ v ∉ W :=
    fun v ↦ ⟨fun h W hW hvW ↦ by
        rw [AdmissibleSubforest.mapIso_blocks] at hW
        obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
        obtain ⟨_, huV, huv⟩ := Finset.mem_image.mp hvW
        exact h V hV ((DiagramIso.vEquiv φ).injective huv ▸ huV),
      fun h V hV hvV ↦ h _ ((hbm V).mpr hV) (Finset.mem_image_of_mem _ hvV)⟩
  let bOut : {v : Fin G₁.nv // ∀ V ∈ S.blocks, v ∉ V} ≃
      {v : Fin G₂.nv // ∀ W ∈ S₂.blocks, v ∉ W} := Equiv.subtypeEquiv (DiagramIso.vEquiv φ) houtM
  let vE := (contract_vertexEquiv G₁ S).trans
    ((Equiv.sumCongr (AdmissibleSubforest.blockEquivIso φ S) bOut).trans
      (contract_vertexEquiv G₂ S₂).symm)
  have hvProj : ∀ x, vE (contractProj G₁ S x) = contractProj G₂ S₂ (DiagramIso.vEquiv φ x) := by
    intro x; by_cases hx : ∃ V ∈ S.blocks, x ∈ V
    · obtain ⟨V, hV, hxV⟩ := hx
      rw [contractProj_of_mem G₁ S hV hxV,
        contractProj_of_mem G₂ S₂ ((hbm V).mpr hV) (Finset.mem_image_of_mem _ hxV)]
      simp [vE, AdmissibleSubforest.blockEquivIso, finsetImageEquiv]
    · push Not at hx
      rw [contractProj_of_notMem G₁ S hx, contractProj_of_notMem G₂ S₂ ((houtM x).mp hx)]
      simp [vE, bOut]
  have hce : ∀ {G : ConcreteDiagram} {T : AdmissibleSubforest G} {e x y}, G.graph.IsLink e x y →
      (e ∈ contractEdges G T ↔ contractProj G T x ≠ contractProj G T y) := fun {G _ _ _ _} h ↦ by
    rw [mem_contractEdges_of_isLink h, ne_eq, contractProj_eq_iff]; simp [G.ne_of_isLink h]
  have heM : ∀ e, e ∈ contractEdges G₁ S ↔ DiagramIso.eEquiv φ e ∈ contractEdges G₂ S₂ := by
    intro e; obtain ⟨x, y, _, hxy⟩ := G₁.exists_isLink e
    rw [hce hxy, hce ((DiagramIso.map_isLink_fin_iff φ e x y).mpr hxy), ← hvProj, ← hvProj,
      vE.injective.ne_iff]
  let bE := Equiv.subtypeEquiv (DiagramIso.eEquiv φ) heM
  let eE := (contract_edgeEquiv G₁ S).trans (bE.trans (contract_edgeEquiv G₂ S₂).symm)
  refine DiagramIso.mkFin vE eE fun e a b ↦ ?_
  rw [contract_isLink_iff, contract_isLink_iff,
    show (contract_edgeEquiv G₂ S₂ (eE e)).1 =
      DiagramIso.eEquiv φ (contract_edgeEquiv G₁ S e).1 by simp [eE, bE]]
  exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ ⟨DiagramIso.vEquiv φ x, DiagramIso.vEquiv φ y,
      (DiagramIso.map_isLink_fin_iff φ _ x y).mpr hxy,
      hx ▸ (hvProj x).symm, hy ▸ (hvProj y).symm⟩,
    fun ⟨x₂, y₂, hxy₂, hx₂, hy₂⟩ ↦
      let x := (DiagramIso.vEquiv φ).symm x₂; let y := (DiagramIso.vEquiv φ).symm y₂
      ⟨x, y, (DiagramIso.map_isLink_fin_iff φ _ x y).mp (by simpa [x, y] using hxy₂),
        vE.injective (by rw [hvProj]; simpa [x] using hx₂),
        vE.injective (by rw [hvProj]; simpa [y] using hy₂)⟩⟩

theorem contract_toFeynmanDiagram_eq_of_iso {G₁ G₂ : ConcreteDiagram} (φ : DiagramIso G₁ G₂)
    (S : AdmissibleSubforest G₁) :
    (contract G₁ S).toFeynmanDiagram =
      (contract G₂ (AdmissibleSubforest.mapIso φ S)).toFeynmanDiagram :=
  ConcreteDiagram.toFeynmanDiagram_eq_iff.mpr ⟨contract_iso φ S⟩

/-! ### Projection onto Divergent Forests and Extraction-Contraction Coproducts -/

/-- Algebra projection `\pi_\mathbf{F}^-` onto forests of non-positive-degree diagrams. -/
noncomputable def projNegF (d : ℕ) (ℓ : ℝ) : DiagramForestAlg →ₐ[ℝ] DiagramForestAlg :=
  MvPolynomial.aeval fun Γ ↦ by
    classical
    exact if IsNegDegDiagram d ℓ Γ then MvPolynomial.X Γ else 0
theorem projNegF_X (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) :
    projNegF d ℓ (MvPolynomial.X Γ) = by
      classical
      exact if IsNegDegDiagram d ℓ Γ then MvPolynomial.X Γ else 0 := by
  classical
  simp [projNegF]
theorem projNegF_X_of_negDeg {d : ℕ} {ℓ : ℝ} {Γ : FeynmanDiagram} (h : IsNegDegDiagram d ℓ Γ) :
    projNegF d ℓ (MvPolynomial.X Γ) = MvPolynomial.X Γ := by
  classical
  rw [projNegF_X, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
theorem projNegF_X_of_not_negDeg {d : ℕ} {ℓ : ℝ} {Γ : FeynmanDiagram}
    (h : ¬ IsNegDegDiagram d ℓ Γ) : projNegF d ℓ (MvPolynomial.X Γ) = 0 := by
  classical
  rw [projNegF_X, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
theorem projNegF_monomial (d : ℕ) (ℓ : ℝ) (F : DiagramForest) :
    projNegF d ℓ (forestMonomialF F) = by
      classical
      exact if IsNegDegForestOrEmpty d ℓ F then forestMonomialF F else 0 := by
  classical
  rw [projNegF, forestMonomialF_def, MvPolynomial.aeval_monomial, map_one, one_mul]
  split_ifs with hF
  · rw [MvPolynomial.monomial_eq, map_one, one_mul]
    refine Finset.prod_congr rfl fun Γ hΓ ↦ by
      dsimp only
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd ((isNegDegForestOrEmpty_iff d ℓ F).mp hF Γ hΓ) hn]
  · rw [isNegDegForestOrEmpty_iff] at hF; push Not at hF
    obtain ⟨Γ, hΓ, hneg⟩ := hF; refine Finset.prod_eq_zero hΓ ?_; dsimp only
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hneg, zero_pow (Finsupp.mem_support_iff.mp hΓ)]
theorem projNegF_comp_projNegF (d : ℕ) (ℓ : ℝ) :
    (projNegF d ℓ).comp (projNegF d ℓ) = projNegF d ℓ :=
  MvPolynomial.algHom_ext fun Γ ↦ by
    classical
    rw [AlgHom.comp_apply, projNegF_X]
    split_ifs with h
    · rw [projNegF_X, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    · rw [map_zero]

/-- Unrestricted concrete reduced extraction-contraction coproduct on `ConcreteDiagram`. -/
noncomputable def concreteDeltaFFull (G : ConcreteDiagram) :
    DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  ∑ S : AdmissibleSubforest G,
    forestMonomialF S.extractedForest ⊗ₜ[ℝ] MvPolynomial.X (contract G S).toFeynmanDiagram
theorem concreteDeltaFFull_def (G : ConcreteDiagram) : concreteDeltaFFull G =
    ∑ S : AdmissibleSubforest G,
      forestMonomialF S.extractedForest ⊗ₜ[ℝ] MvPolynomial.X (contract G S).toFeynmanDiagram := by
  rfl
/-- Degree-restricted concrete reduced extraction-contraction coproduct on `ConcreteDiagram`. -/
noncomputable def concreteDeltaF (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) :
    DiagramForestAlg ⊗[ℝ] DiagramForestAlg := by
  classical
  exact ∑ S : AdmissibleSubforest G, if IsNegDegForest d ℓ S.extractedForest then
    forestMonomialF S.extractedForest ⊗ₜ[ℝ] MvPolynomial.X (contract G S).toFeynmanDiagram else 0
theorem concreteDeltaF_def (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) : concreteDeltaF d ℓ G = by
    classical
    exact ∑ S : AdmissibleSubforest G, if IsNegDegForest d ℓ S.extractedForest then
      forestMonomialF S.extractedForest ⊗ₜ[ℝ] MvPolynomial.X (contract G S).toFeynmanDiagram
    else 0 := by rfl
/-- Unrestricted reduced extraction-contraction coproduct on `FeynmanDiagram`. -/
noncomputable def deltaFFull : FeynmanDiagram → DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  FeynmanDiagram.lift concreteDeltaFFull fun _ _ ⟨φ⟩ ↦
    Fintype.sum_equiv (AdmissibleSubforest.mapIso φ) _ _ fun S ↦ by
      rw [AdmissibleSubforest.extractedForest_mapIso φ S, contract_toFeynmanDiagram_eq_of_iso φ S]
@[simp] theorem deltaFFull_mk (G : ConcreteDiagram) :
    deltaFFull G.toFeynmanDiagram = concreteDeltaFFull G := FeynmanDiagram.lift_mk _ _ G
/-- Degree-restricted reduced extraction-contraction coproduct `\Delta_\mathbf{F}` (`eq:EC_F`). -/
noncomputable def deltaF (d : ℕ) (ℓ : ℝ) :
    FeynmanDiagram → DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  FeynmanDiagram.lift (concreteDeltaF d ℓ) fun _ _ ⟨φ⟩ ↦
    Fintype.sum_equiv (AdmissibleSubforest.mapIso φ) _ _ fun S ↦ by
      rw [AdmissibleSubforest.extractedForest_mapIso φ S, contract_toFeynmanDiagram_eq_of_iso φ S]
@[simp] theorem deltaF_mk (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) :
    deltaF d ℓ G.toFeynmanDiagram = concreteDeltaF d ℓ G := FeynmanDiagram.lift_mk _ _ G
theorem deltaF_eq_projNegF_deltaFFull (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) : deltaF d ℓ Γ =
    Algebra.TensorProduct.map (projNegF d ℓ) (AlgHom.id ℝ DiagramForestAlg) (deltaFFull Γ) := by
  classical
  induction Γ using FeynmanDiagram.ind with
  | _ G =>
    simp only [deltaF_mk, deltaFFull_mk, concreteDeltaF, concreteDeltaFFull, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [projNegF_monomial, isNegDegForest_iff, isNegDegForestOrEmpty_iff]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1.2 h2
    · exact absurd ⟨S.extractedForest_ne_zero, h3⟩ h1
    · rw [TensorProduct.zero_tmul]

/-- Concrete count of subforests in `G` with extracted forest `F` and contraction `Γbar`. -/
noncomputable def concreteExtractCountFull (F : DiagramForest) (Γbar : FeynmanDiagram)
    (G : ConcreteDiagram) : ℕ := by
  classical
  exact Fintype.card
    {S : AdmissibleSubforest G // S.extractedForest = F ∧ (contract G S).toFeynmanDiagram = Γbar}
theorem concreteExtractCountFull_def (F : DiagramForest) (Γbar : FeynmanDiagram)
    (G : ConcreteDiagram) : concreteExtractCountFull F Γbar G = by
      classical
      exact Fintype.card {S : AdmissibleSubforest G //
        S.extractedForest = F ∧ (contract G S).toFeynmanDiagram = Γbar} := by rfl
/-- Number of admissible extractions of `(F, Γbar)` from `Γ`. -/
noncomputable def extractCountFull (F : DiagramForest) (Γbar : FeynmanDiagram) :
    FeynmanDiagram → ℕ :=
  FeynmanDiagram.lift (concreteExtractCountFull F Γbar) fun _ _ ⟨φ⟩ ↦ by
    classical
    exact Fintype.card_congr <| Equiv.subtypeEquiv (AdmissibleSubforest.mapIso φ) fun S ↦ by
      rw [AdmissibleSubforest.extractedForest_mapIso φ S, contract_toFeynmanDiagram_eq_of_iso φ S]
@[simp] theorem extractCountFull_mk (F : DiagramForest) (Γbar : FeynmanDiagram)
    (G : ConcreteDiagram) :
    extractCountFull F Γbar G.toFeynmanDiagram = concreteExtractCountFull F Γbar G :=
  FeynmanDiagram.lift_mk _ _ G

private theorem tensorInnerF_filtered_sum (G : ConcreteDiagram) (P : DiagramForest → Prop)
    (Γbar : FeynmanDiagram) (F : DiagramForest) :
    tensorInnerF
        (by
          classical
          exact ∑ S : AdmissibleSubforest G, if P S.extractedForest then
            forestMonomialF S.extractedForest ⊗ₜ[ℝ] MvPolynomial.X (contract G S).toFeynmanDiagram
          else 0) (forestMonomialF F ⊗ₜ[ℝ] MvPolynomial.X Γbar) = by
      classical
      exact if P F then (concreteExtractCountFull F Γbar G : ℝ) *
        (forestSymmFactorF F : ℝ) * (symmFactorF Γbar : ℝ) else 0 := by
  classical
  simp only [map_sum, LinearMap.sum_apply, concreteExtractCountFull]
  trans ∑ S : AdmissibleSubforest G,
      if P F ∧ S.extractedForest = F ∧ (contract G S).toFeynmanDiagram = Γbar then
        (forestSymmFactorF F : ℝ) * (symmFactorF Γbar : ℝ) else 0
  · refine Finset.sum_congr rfl fun S _ ↦ ?_; split_ifs with hS h1 h2
    · rw [tensorInnerF_tmul, ← forestMonomialF_single_one (contract G S).toFeynmanDiagram,
        ← forestMonomialF_single_one Γbar, h1.2.1, h1.2.2, forestInnerF_monomial_self,
        forestInnerF_monomial_self, forestSymmFactorF_single_one]
    · rw [tensorInnerF_tmul, ← forestMonomialF_single_one (contract G S).toFeynmanDiagram,
        ← forestMonomialF_single_one Γbar]
      by_cases hEq : S.extractedForest = F
      · rw [forestInnerF_monomial_ne fun heq ↦ h1 ⟨hEq ▸ hS, hEq,
          (Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0)).mp heq⟩, mul_zero]
      · rw [forestInnerF_monomial_ne hEq, zero_mul]
    · exact absurd (h2.2.1 ▸ h2.1) hS
    · rw [map_zero, LinearMap.zero_apply]
  · split_ifs with hPF
    · simp only [hPF, true_and, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, Fintype.card_subtype, mul_assoc]
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hPF]

theorem tensorInnerF_deltaFFull (Γ Γbar : FeynmanDiagram) (F : DiagramForest) :
    tensorInnerF (deltaFFull Γ) (forestMonomialF F ⊗ₜ[ℝ] MvPolynomial.X Γbar) =
      (extractCountFull F Γbar Γ : ℝ) * (forestSymmFactorF F : ℝ) * (symmFactorF Γbar : ℝ) := by
  induction Γ using FeynmanDiagram.ind with
  | _ G => simpa [concreteDeltaFFull] using tensorInnerF_filtered_sum G (fun _ ↦ True) Γbar F
theorem tensorInnerF_deltaF (d : ℕ) (ℓ : ℝ) (Γ Γbar : FeynmanDiagram) (F : DiagramForest) :
    tensorInnerF (deltaF d ℓ Γ) (forestMonomialF F ⊗ₜ[ℝ] MvPolynomial.X Γbar) = by
      classical
      exact if IsNegDegForest d ℓ F then
        (extractCountFull F Γbar Γ : ℝ) * (forestSymmFactorF F : ℝ) * (symmFactorF Γbar : ℝ)
      else 0 := by
  classical
  induction Γ using FeynmanDiagram.ind with
  | _ G => simpa [concreteDeltaF] using tensorInnerF_filtered_sum G (IsNegDegForest d ℓ) Γbar F

section FullCoproducts
variable (d : ℕ) (ℓ : ℝ)
/-- Full extraction-contraction coproduct `\Delta_\mathbf{F}^-` with projected primitive term. -/
noncomputable def deltaFMinus (Γ : FeynmanDiagram) : DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  1 ⊗ₜ[ℝ] MvPolynomial.X Γ + projNegF d ℓ (MvPolynomial.X Γ) ⊗ₜ[ℝ] 1 + deltaF d ℓ Γ
theorem deltaFMinus_def (Γ : FeynmanDiagram) : deltaFMinus d ℓ Γ =
    1 ⊗ₜ[ℝ] MvPolynomial.X Γ + projNegF d ℓ (MvPolynomial.X Γ) ⊗ₜ[ℝ] 1 + deltaF d ℓ Γ := by rfl
/-- Multiplicative algebra extension of `deltaFMinus` to `DiagramForestAlg`. -/
noncomputable def deltaFMinusAlg :
    DiagramForestAlg →ₐ[ℝ] DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  MvPolynomial.aeval (deltaFMinus d ℓ)
@[simp] theorem deltaFMinusAlg_X (Γ : FeynmanDiagram) :
    deltaFMinusAlg d ℓ (MvPolynomial.X Γ) = deltaFMinus d ℓ Γ := by simp [deltaFMinusAlg]
/-- Verbatim unprojected full coproduct with primitive term `Γ ⊗ 1` for all `Γ`. -/
noncomputable def deltaFMinusUnproj (Γ : FeynmanDiagram) :
    DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  1 ⊗ₜ[ℝ] MvPolynomial.X Γ + MvPolynomial.X Γ ⊗ₜ[ℝ] 1 + deltaF d ℓ Γ
theorem deltaFMinusUnproj_def (Γ : FeynmanDiagram) : deltaFMinusUnproj d ℓ Γ =
    1 ⊗ₜ[ℝ] MvPolynomial.X Γ + MvPolynomial.X Γ ⊗ₜ[ℝ] 1 + deltaF d ℓ Γ := by rfl
/-- Multiplicative algebra extension of `deltaFMinusUnproj` to `DiagramForestAlg`. -/
noncomputable def deltaFMinusUnprojAlg :
    DiagramForestAlg →ₐ[ℝ] DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  MvPolynomial.aeval (deltaFMinusUnproj d ℓ)
@[simp] theorem deltaFMinusUnprojAlg_X (Γ : FeynmanDiagram) :
    deltaFMinusUnprojAlg d ℓ (MvPolynomial.X Γ) = deltaFMinusUnproj d ℓ Γ := by
  simp [deltaFMinusUnprojAlg]
theorem deltaFMinus_eq_unproj_of_negDeg {d : ℕ} {ℓ : ℝ} {Γ : FeynmanDiagram}
    (h : IsNegDegDiagram d ℓ Γ) : deltaFMinus d ℓ Γ = deltaFMinusUnproj d ℓ Γ := by
  rw [deltaFMinus_def, deltaFMinusUnproj_def, projNegF_X_of_negDeg h]
theorem projNegF_left_deltaF (Γ : FeynmanDiagram) :
    Algebra.TensorProduct.map (projNegF d ℓ) (AlgHom.id ℝ DiagramForestAlg) (deltaF d ℓ Γ) =
      deltaF d ℓ Γ := by
  rw [deltaF_eq_projNegF_deltaFFull, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp, projNegF_comp_projNegF, AlgHom.id_comp]
theorem projNegF_left_deltaFMinus (Γ : FeynmanDiagram) :
    Algebra.TensorProduct.map (projNegF d ℓ) (AlgHom.id ℝ DiagramForestAlg) (deltaFMinus d ℓ Γ) =
      deltaFMinus d ℓ Γ := by
  rw [deltaFMinus_def, map_add, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, AlgHom.id_apply,
    ← AlgHom.comp_apply, projNegF_comp_projNegF, projNegF_left_deltaF]
theorem projNegF_left_deltaFMinusAlg :
    (Algebra.TensorProduct.map (projNegF d ℓ) (AlgHom.id ℝ DiagramForestAlg)).comp
        (deltaFMinusAlg d ℓ) = deltaFMinusAlg d ℓ :=
  MvPolynomial.algHom_ext fun Γ ↦ by simp [projNegF_left_deltaFMinus]
/-- Projected Hopf coproduct `\hat{\Delta}_\mathbf{F}^- = (\mathrm{id} \otimes \pi_\mathbf{F}^-)
\circ \Delta_\mathbf{F}^-`. -/
noncomputable def deltaFHat : DiagramForestAlg →ₐ[ℝ] DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (projNegF d ℓ)).comp
    (deltaFMinusAlg d ℓ)
theorem deltaFHat_apply (x : DiagramForestAlg) : deltaFHat d ℓ x =
    Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (projNegF d ℓ)
      (deltaFMinusAlg d ℓ x) := by rfl
end FullCoproducts

/-! ### Forest Multiplication and Twisted Antipode -/

/-- Multiplication map `\mu_\mathbf{F}` on `DiagramForestAlg ⊗[ℝ] DiagramForestAlg`. -/
noncomputable def mulF : DiagramForestAlg ⊗[ℝ] DiagramForestAlg →ₐ[ℝ] DiagramForestAlg :=
  Algebra.TensorProduct.lmul' ℝ
@[simp] theorem mulF_tmul (a b : DiagramForestAlg) : mulF (a ⊗ₜ[ℝ] b) = a * b := by rfl

private noncomputable def antipodeFUpTo (d : ℕ) (ℓ : ℝ) : ℕ → FeynmanDiagram → DiagramForestAlg
  | 0, _ => 0
  | n + 1, Γ => by
      classical
      exact if IsNegDegDiagram d ℓ Γ then -MvPolynomial.X Γ - mulF
        (Algebra.TensorProduct.map (MvPolynomial.aeval (antipodeFUpTo d ℓ n))
          (AlgHom.id ℝ DiagramForestAlg) (deltaF d ℓ Γ)) else 0

private theorem aeval_deltaF_congr (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram)
    {f g : FeynmanDiagram → DiagramForestAlg}
    (h : ∀ Γ' : FeynmanDiagram, Γ'.numVertices < Γ.numVertices → f Γ' = g Γ') :
    Algebra.TensorProduct.map (MvPolynomial.aeval f) (AlgHom.id ℝ DiagramForestAlg)
        (deltaF d ℓ Γ) =
      Algebra.TensorProduct.map (MvPolynomial.aeval g) (AlgHom.id ℝ DiagramForestAlg)
        (deltaF d ℓ Γ) := by
  classical
  induction Γ using FeynmanDiagram.ind with
  | _ G =>
    simp only [deltaF_mk, concreteDeltaF, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_; split_ifs with hS
    · simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, forestMonomialF_def,
        MvPolynomial.aeval_monomial]
      exact congrArg (· ⊗ₜ[ℝ] _) (congrArg _ (Finset.prod_congr rfl fun Γ' hΓ' ↦ by
        dsimp only; rw [h Γ' (by simpa using S.numVertices_lt_of_mem_extractedForest hΓ')]))
    · simp

private theorem antipodeFUpTo_stable (d : ℕ) (ℓ : ℝ) :
    ∀ n m : ℕ, n ≤ m → ∀ Γ : FeynmanDiagram, Γ.numVertices ≤ n →
      antipodeFUpTo d ℓ m Γ = antipodeFUpTo d ℓ n Γ
  | 0, _, _, Γ, hΓ => by have := Γ.two_le_numVertices; omega
  | n + 1, m, hm, Γ, hΓ => by
    classical
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show n + 1 + k = (n + k) + 1 by omega]; simp only [antipodeFUpTo]
    split_ifs with hneg
    · exact congrArg (fun t ↦ -MvPolynomial.X Γ - mulF t) (aeval_deltaF_congr d ℓ Γ fun Γ' hlt ↦
        antipodeFUpTo_stable d ℓ n (n + k) (Nat.le_add_right n k) Γ' (by omega))
    · rfl

/-- Twisted antipode `\mathcal{A}_\mathbf{F}` on `DiagramForestAlg` (`eq:antipode1`). -/
noncomputable def antipodeF (d : ℕ) (ℓ : ℝ) : DiagramForestAlg →ₐ[ℝ] DiagramForestAlg :=
  MvPolynomial.aeval fun Γ ↦ antipodeFUpTo d ℓ Γ.numVertices Γ
theorem antipodeF_one (d : ℕ) (ℓ : ℝ) : antipodeF d ℓ 1 = 1 := map_one _
theorem antipodeF_mul (d : ℕ) (ℓ : ℝ) (x y : DiagramForestAlg) :
    antipodeF d ℓ (x * y) = antipodeF d ℓ x * antipodeF d ℓ y := map_mul _ x y
theorem antipodeF_X_of_not_negDeg {d : ℕ} {ℓ : ℝ} {Γ : FeynmanDiagram}
    (h : ¬ IsNegDegDiagram d ℓ Γ) : antipodeF d ℓ (MvPolynomial.X Γ) = 0 := by
  classical
  have hpos : 0 < Γ.numVertices := Nat.lt_of_lt_of_le (by omega) Γ.two_le_numVertices
  rw [antipodeF, MvPolynomial.aeval_X]; conv_lhs => rw [← Nat.sub_add_cancel hpos]
  rw [antipodeFUpTo, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
theorem antipodeF_X_of_negDeg {d : ℕ} {ℓ : ℝ} {Γ : FeynmanDiagram} (h : IsNegDegDiagram d ℓ Γ) :
    antipodeF d ℓ (MvPolynomial.X Γ) = -MvPolynomial.X Γ - mulF
      (Algebra.TensorProduct.map (antipodeF d ℓ) (AlgHom.id ℝ DiagramForestAlg)
        (deltaF d ℓ Γ)) := by
  classical
  have hpos : 0 < Γ.numVertices := Nat.lt_of_lt_of_le (by omega) Γ.two_le_numVertices
  rw [antipodeF, MvPolynomial.aeval_X]; conv_lhs => rw [← Nat.sub_add_cancel hpos]
  rw [antipodeFUpTo, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  exact congrArg (fun t ↦ -MvPolynomial.X Γ - mulF t) (aeval_deltaF_congr d ℓ Γ fun Γ' hlt ↦
    antipodeFUpTo_stable d ℓ Γ'.numVertices (Γ.numVertices - 1) (by omega) Γ' le_rfl)
theorem antipodeF_comp_projNegF (d : ℕ) (ℓ : ℝ) :
    (antipodeF d ℓ).comp (projNegF d ℓ) = antipodeF d ℓ :=
  MvPolynomial.algHom_ext fun Γ ↦ by
    classical
    rw [AlgHom.comp_apply, projNegF_X]
    split_ifs with h
    · rfl
    · rw [map_zero, antipodeF_X_of_not_negDeg h]
theorem antipodeF_forestMonomialF_of_not_negDeg {d : ℕ} {ℓ : ℝ} {F : DiagramForest}
    (h : ¬ IsNegDegForestOrEmpty d ℓ F) : antipodeF d ℓ (forestMonomialF F) = 0 := by
  classical
  rw [← antipodeF_comp_projNegF d ℓ, AlgHom.comp_apply, projNegF_monomial,
    ite_eq_right_iff.mpr fun hp ↦ absurd hp h, map_zero]
theorem mul_antipodeF_deltaFMinus_eq_zero {d : ℕ} {ℓ : ℝ} {Γ : FeynmanDiagram}
    (h : IsNegDegDiagram d ℓ Γ) : mulF (Algebra.TensorProduct.map (antipodeF d ℓ)
      (AlgHom.id ℝ DiagramForestAlg) (deltaFMinus d ℓ Γ)) = 0 := by
  rw [deltaFMinus_def, map_add, map_add, map_add, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, projNegF_X_of_negDeg h, AlgHom.id_apply,
    AlgHom.id_apply, mulF_tmul, mulF_tmul, one_mul, mul_one, antipodeF_X_of_negDeg h]; ring
theorem mul_antipodeF_deltaFMinusAlg_eq_zero {d : ℕ} {ℓ : ℝ} {F : DiagramForest}
    (h : IsNegDegForest d ℓ F) : mulF (Algebra.TensorProduct.map (antipodeF d ℓ)
      (AlgHom.id ℝ DiagramForestAlg) (deltaFMinusAlg d ℓ (forestMonomialF F))) = 0 := by
  rw [isNegDegForest_iff] at h
  let ψ := (mulF.comp (Algebra.TensorProduct.map (antipodeF d ℓ)
    (AlgHom.id ℝ DiagramForestAlg))).comp (deltaFMinusAlg d ℓ)
  change ψ (forestMonomialF F) = 0
  rw [forestMonomialF_def, MvPolynomial.monomial_eq, map_mul, map_one, map_one, one_mul,
    map_finsuppProd]
  obtain ⟨Γ, hΓ⟩ := Finsupp.support_nonempty_iff.mpr h.1
  refine Finset.prod_eq_zero hΓ ?_; dsimp only
  rw [map_pow, show ψ (MvPolynomial.X Γ) = 0 from by
    simpa [ψ] using mul_antipodeF_deltaFMinus_eq_zero (h.2 Γ hΓ),
    zero_pow (Finsupp.mem_support_iff.mp hΓ)]
end
end Papers.arxiv_2501_08151
