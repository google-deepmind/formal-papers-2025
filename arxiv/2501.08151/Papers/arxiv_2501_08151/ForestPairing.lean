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

public import Papers.arxiv_2501_08151.HalfEdgePairing
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Induced Diagram Forests, Pairing Multiplicities, and Orbit-Stabilizer

Formalizes the decomposition of loopless half-edge pairings into connected Feynman diagram
components, the induced forest map and pairing multiplicities `N(F)` and `N(\Gamma)`, the
Orbit-Stabilizer identity relating multi-index and diagram symmetry factors, the pairing-count
expansion of `\mathcal{P}`, and the sunset pairing multiplicity `N(\FGIII) = 6` under standard Lean
axioms, following Bruned and Hou (`arXiv:2501.08151v3`, Sections 2.1, 3, and 4.1).

## Main declarations

- `pairingCompDiagram`, `pairingSigmaVertexEquiv`, `pairingSigmaEdgeEquiv`,
  `pairingCompDiagram_isLink_iff`, `pairingToForest`, `pairingToForest_eq_sum_comp`:
  connected-component concrete diagrams and induced `DiagramForest` of a loopless pairing.
- `forestTotalMultiIndex`, `forestPairingCount`, `forestPairingCount_eq_card_filter`,
  `diagramPairingCount`: total multi-index and pairing multiplicities `N(F)` and `N(\Gamma)`.
- `rawSymmFactorM_forestTotalMultiIndex`, `prop_Sta_Orb`: Orbit-Stabilizer identities for forests
  and connected Feynman diagrams.
- `mapP_eq_sum_diagramPairingCount`, `mapPAlg_X_eq_sum_diagramPairingCount`: pairing-count
  expansion of `\mathcal{P}`.
- `diagramPairingCount_fgIII`, `diagramPairingCount_mul_symmFactorF_fgIII`: pairing multiplicity
  evaluation `N(\FGIII) = 6` and `6 * 12 = 72`.

## Source correspondence

- Loopless half-edge pairing forests (`multi_indices_QFT.tex`, `eq:pairing_problem`, L1921–1928)
- Pairing expansion of `\mathcal{P}` (`eq:P_map_function`, L2266–2268)
- Orbit-Stabilizer proposition (`prop:Sta_Orb`, L2324–2349)
- Sunset diagram `\FGIII` pairing count (Example, L2354–2382)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators DiagramAut

/-! ### Component Decomposition of Finite Loopless Vacuum Multigraphs -/

section VacuumForestGraph

private theorem graphIso_ext {α β α' β' : Type*} {G₁ : Graph α β} {G₂ : Graph α' β'}
    {φ ψ : Graph.Iso G₁ G₂} (hv : ∀ x, (φ.vertexEquiv x).1 = (ψ.vertexEquiv x).1)
    (he : ∀ e, (φ.edgeEquiv e).1 = (ψ.edgeEquiv e).1) : φ = ψ := by
  cases φ with | mk v₁ e₁ _ =>
  cases ψ with | mk v₂ e₂ _ =>
  have hv' : v₁ = v₂ := Equiv.ext fun x ↦ Subtype.ext (hv x)
  have he' : e₁ = e₂ := Equiv.ext fun e ↦ Subtype.ext (he e)
  subst hv'; subst he'; rfl

private theorem graphIso_heq {α β α' β' : Type*} {H : Graph α β} {K₁ K₂ : Graph α' β'}
    (hK : K₁ = K₂) (φ₁ : Graph.Iso H K₁) (φ₂ : Graph.Iso H K₂)
    (hv : ∀ x, (φ₁.vertexEquiv x).1 = (φ₂.vertexEquiv x).1)
    (he : ∀ e, (φ₁.edgeEquiv e).1 = (φ₂.edgeEquiv e).1) : HEq φ₁ φ₂ := by
  subst hK
  exact heq_of_eq (graphIso_ext hv he)

private theorem comp_eq_subgraph {V E : Type*} {G : Graph V E} (C : G.ConnectedComponent) :
    G.connectedComponentSubgraph C.toSimple = C.1 := by
  rw [← Graph.ConnectedComponent.coe_ofSimple]
  exact congrArg Subtype.val C.ofSimple_toSimple

private theorem comp_isLink_iff {V E : Type*} {G : Graph V E} (C : G.ConnectedComponent)
    (e : E) (x y : V) :
    (C.1).IsLink e x y ↔ G.IsLink e x y ∧ x ∈ (C.1).vertexSet ∧ y ∈ (C.1).vertexSet := by
  rw [← comp_eq_subgraph C, Graph.connectedComponentSubgraph_isLink,
    Graph.vertexSet_connectedComponentSubgraph]

private theorem comp_mem_edgeSet_of_isLink_left {V E : Type*} {G : Graph V E}
    (C : G.ConnectedComponent) {e : E} {x y : V} (hlink : G.IsLink e x y)
    (hx : x ∈ (C.1).vertexSet) : (C.1).IsLink e x y ∧ e ∈ (C.1).edgeSet := by
  have hC : C = G.connectedComponentOf x (C.property.le.vertexSet_mono hx) :=
    Graph.ConnectedComponent.eq_connectedComponentOf hx
  have hy : y ∈ (C.1).vertexSet := by
    rw [hC, Graph.mem_vertexSet_connectedComponentOf_iff]
    exact hlink.reachable
  have hcl : (C.1).IsLink e x y := (comp_isLink_iff C e x y).mpr ⟨hlink, hx, hy⟩
  exact ⟨hcl, hcl.edge_mem⟩

private theorem comp_inc_iff {V E : Type*} {G : Graph V E} (C : G.ConnectedComponent)
    {x : V} (hx : x ∈ (C.1).vertexSet) (e : E) :
    (C.1).Inc e x ↔ G.Inc e x := by
  constructor
  · exact fun ⟨y, h⟩ ↦ ⟨y, ((comp_isLink_iff C e x y).mp h).1⟩
  · exact fun ⟨y, h⟩ ↦ ⟨y, (comp_mem_edgeSet_of_isLink_left C h hx).1⟩

private noncomputable def sigmaCompVertexEquiv {V E : Type*} {G : Graph V E}
    (hV : G.vertexSet = Set.univ) :
    (Σ C : G.ConnectedComponent, (C.1).vertexSet) ≃ V where
  toFun p := p.2.1
  invFun v :=
    ⟨G.connectedComponentOf v (hV ▸ trivial),
      ⟨v, Graph.mem_vertexSet_connectedComponentOf_self (hV ▸ trivial)⟩⟩
  left_inv := fun ⟨C, ⟨v, hv⟩⟩ ↦ by
    have hC : G.connectedComponentOf v (hV ▸ trivial) = C :=
      (Graph.ConnectedComponent.eq_connectedComponentOf hv).symm
    rcases hC with rfl
    rfl
  right_inv _ := rfl

private noncomputable def sigmaCompEdgeEquiv {V E : Type*} {G : Graph V E}
    (hV : G.vertexSet = Set.univ) (hE : G.edgeSet = Set.univ) :
    (Σ C : G.ConnectedComponent, (C.1).edgeSet) ≃ E where
  toFun p := p.2.1
  invFun e :=
    let he : e ∈ G.edgeSet := hE ▸ trivial
    let u := Classical.choose (G.exists_isLink_of_mem_edgeSet he)
    let hlink := Classical.choose_spec
      (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet he))
    let C := G.connectedComponentOf u (hV ▸ trivial)
    let huC : u ∈ (C.1).vertexSet :=
      Graph.mem_vertexSet_connectedComponentOf_self (hV ▸ trivial)
    ⟨C, ⟨e, (comp_mem_edgeSet_of_isLink_left C hlink huC).2⟩⟩
  left_inv := fun ⟨C, ⟨e, heC⟩⟩ ↦ by
    dsimp only
    have he : e ∈ G.edgeSet := hE ▸ trivial
    set u := Classical.choose (G.exists_isLink_of_mem_edgeSet he)
    set w := Classical.choose (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet he))
    have hlink : G.IsLink e u w :=
      Classical.choose_spec (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet he))
    obtain ⟨u', w', hcl⟩ := (C.1).exists_isLink_of_mem_edgeSet heC
    have hlink' : G.IsLink e u' w' := ((comp_isLink_iff C e u' w').mp hcl).1
    have huC : u ∈ (C.1).vertexSet := by
      rcases hlink.left_eq_or_eq hlink' with rfl | rfl
      · exact hcl.left_mem
      · exact hcl.right_mem
    have hC : G.connectedComponentOf u (hV ▸ trivial) = C :=
      (Graph.ConnectedComponent.eq_connectedComponentOf huC).symm
    rcases hC with rfl
    rfl
  right_inv _ := rfl

private theorem walk_reachable_of_equiv {α β α' β' : Type*} {H : Graph α β} {H' : Graph α' β'}
    (fV : H.vertexSet ≃ H'.vertexSet) (fE : H.edgeSet ≃ H'.edgeSet)
    (hlink : ∀ (e : H.edgeSet) (x y : H.vertexSet),
      H.IsLink e.1 x.1 y.1 ↔ H'.IsLink (fE e).1 (fV x).1 (fV y).1)
    {x y : α} (p : H.Walk x y) (hx : x ∈ H.vertexSet) (hy : y ∈ H.vertexSet) :
    H'.Reachable (fV ⟨x, hx⟩).1 (fV ⟨y, hy⟩).1 := by
  induction p with
  | @nil u => exact Graph.Reachable.refl (fV ⟨u, hx⟩).2
  | @cons u v w e hl _ ih =>
    have hl' : H'.IsLink (fE ⟨e, hl.edge_mem⟩).1 (fV ⟨u, hx⟩).1 (fV ⟨v, hl.right_mem⟩).1 :=
      (hlink ⟨e, hl.edge_mem⟩ ⟨u, hx⟩ ⟨v, hl.right_mem⟩).mp hl
    exact hl'.reachable.trans (ih hl.right_mem hy)

private theorem connected_of_equiv {α β α' β' : Type*} {H : Graph α β} {H' : Graph α' β'}
    (hH : H.Connected) (fV : H.vertexSet ≃ H'.vertexSet) (fE : H.edgeSet ≃ H'.edgeSet)
    (hlink : ∀ (e : H.edgeSet) (x y : H.vertexSet),
      H.IsLink e.1 x.1 y.1 ↔ H'.IsLink (fE e).1 (fV x).1 (fV y).1) :
    H'.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  obtain ⟨x₀, hx₀⟩ := hH.nonempty
  refine ⟨⟨(fV ⟨x₀, hx₀⟩).1, (fV ⟨x₀, hx₀⟩).2⟩, fun a b ha hb ↦ ?_⟩
  set x := fV.symm ⟨a, ha⟩
  set y := fV.symm ⟨b, hb⟩
  have hr := hH.reachable x.2 y.2
  rw [Graph.reachable_def] at hr
  obtain ⟨_, ⟨p⟩⟩ := hr
  have hreach := walk_reachable_of_equiv fV fE hlink p x.2 y.2
  simpa [x, y] using hreach

private noncomputable def compConcreteDiagram {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) [G.Loopless] (hnoIso : ∀ v ∈ G.vertexSet, ∃ e w, G.IsLink e v w)
    (C : G.ConnectedComponent) : ConcreteDiagram :=
  let ftV : Fintype (C.1).vertexSet := Fintype.ofFinite (C.1).vertexSet
  let ftE : Fintype (C.1).edgeSet := Fintype.ofFinite (C.1).edgeSet
  let eV : (C.1).vertexSet ≃ Fin (@Fintype.card (C.1).vertexSet ftV) :=
    @Fintype.equivFin (C.1).vertexSet ftV
  let eE : (C.1).edgeSet ≃ Fin (@Fintype.card (C.1).edgeSet ftE) :=
    @Fintype.equivFin (C.1).edgeSet ftE
  { nv := @Fintype.card (C.1).vertexSet ftV
    ne := @Fintype.card (C.1).edgeSet ftE
    graph :=
      { vertexSet := Set.univ
        edgeSet := Set.univ
        IsLink := fun e x y ↦ (C.1).IsLink (eE.symm e).1 (eV.symm x).1 (eV.symm y).1
        isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 ↦
          (h1.left_eq_or_eq h2).imp
            (fun h ↦ eV.symm.injective (Subtype.ext h))
            (fun h ↦ eV.symm.injective (Subtype.ext h))
        edge_mem_iff_exists_isLink := fun e ↦ by
          simp only [Set.mem_univ, true_iff]
          obtain ⟨x, y, hxy⟩ := (C.1).exists_isLink_of_mem_edgeSet (eE.symm e).2
          exact ⟨eV ⟨x, hxy.left_mem⟩, eV ⟨y, hxy.right_mem⟩, by simpa using hxy⟩ }
    vertexSet_eq := rfl
    edgeSet_eq := rfl
    loopless := by
      have _ : (C.1).Loopless := Graph.Loopless.anti C.property.le
      exact ⟨fun e x h ↦ by
        rw [← Graph.isLink_self_iff] at h
        exact (C.1).not_isLoopAt (eE.symm e).1 (eV.symm x).1 (Graph.isLink_self_iff.mp h)⟩
    connected := by
      refine connected_of_equiv C.property.connected
        (eV.trans { toFun := fun x ↦ ⟨x, trivial⟩, invFun := fun x ↦ x.1,
                    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
        (eE.trans { toFun := fun e ↦ ⟨e, trivial⟩, invFun := fun e ↦ e.1,
                    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
        fun e x y ↦ ?_
      change (C.1).IsLink e.1 x.1 y.1 ↔
        (C.1).IsLink (eE.symm (eE e)).1 (eV.symm (eV x)).1 (eV.symm (eV y)).1
      simp
    ne_pos := by
      obtain ⟨v, hv⟩ := C.property.nonempty
      obtain ⟨e, w, hlink⟩ := hnoIso v (C.property.le.vertexSet_mono hv)
      exact @Fintype.card_pos (C.1).edgeSet ftE
        ⟨⟨e, (comp_mem_edgeSet_of_isLink_left C hlink hv).2⟩⟩ }

private noncomputable def compConcreteDiagramIso {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) [G.Loopless] (hnoIso : ∀ v ∈ G.vertexSet, ∃ e w, G.IsLink e v w)
    (C : G.ConnectedComponent) :
    Graph.Iso C.1 (compConcreteDiagram G hnoIso C).graph :=
  let ftV : Fintype (C.1).vertexSet := Fintype.ofFinite (C.1).vertexSet
  let ftE : Fintype (C.1).edgeSet := Fintype.ofFinite (C.1).edgeSet
  let D := compConcreteDiagram G hnoIso C
  let eV : (C.1).vertexSet ≃ Fin D.nv := @Fintype.equivFin (C.1).vertexSet ftV
  let eE : (C.1).edgeSet ≃ Fin D.ne := @Fintype.equivFin (C.1).edgeSet ftE
  { vertexEquiv := eV.trans D.vertexEquivFin.symm
    edgeEquiv := eE.trans D.edgeEquivFin.symm
    map_isLink_iff := fun e x y ↦ by
      simp only [Equiv.trans_apply, ConcreteDiagram.edgeEquivFin_symm_apply,
        ConcreteDiagram.vertexEquivFin_symm_apply]
      change (C.1).IsLink (eE.symm (eE e)).1 (eV.symm (eV x)).1 (eV.symm (eV y)).1 ↔
        (C.1).IsLink e.1 x.1 y.1
      simp }

private noncomputable def compFeynmanDiagram {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) [G.Loopless] (hnoIso : ∀ v ∈ G.vertexSet, ∃ e w, G.IsLink e v w)
    (C : G.ConnectedComponent) : FeynmanDiagram :=
  (compConcreteDiagram G hnoIso C).toFeynmanDiagram

private theorem compFeynmanDiagram_eq_iff {V₁ E₁ V₂ E₂ : Type*}
    [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
    {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂} [G₁.Loopless] [G₂.Loopless]
    (h₁ : ∀ v ∈ G₁.vertexSet, ∃ e w, G₁.IsLink e v w)
    (h₂ : ∀ v ∈ G₂.vertexSet, ∃ e w, G₂.IsLink e v w)
    (C₁ : G₁.ConnectedComponent) (C₂ : G₂.ConnectedComponent) :
    compFeynmanDiagram G₁ h₁ C₁ = compFeynmanDiagram G₂ h₂ C₂ ↔
      Nonempty (Graph.Iso C₁.1 C₂.1) := by
  rw [compFeynmanDiagram, compFeynmanDiagram, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  let φ₁ := compConcreteDiagramIso G₁ h₁ C₁
  let φ₂ := compConcreteDiagramIso G₂ h₂ C₂
  exact ⟨fun ⟨ψ⟩ ↦ ⟨φ₁.trans (ψ.trans φ₂.symm)⟩, fun ⟨ψ⟩ ↦ ⟨φ₁.symm.trans (ψ.trans φ₂)⟩⟩

private noncomputable def vacuumGraphToForest {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) [G.Loopless] (hnoIso : ∀ v ∈ G.vertexSet, ∃ e w, G.IsLink e v w) :
    DiagramForest := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  exact ∑ C : G.ConnectedComponent, Finsupp.single (compFeynmanDiagram G hnoIso C) 1

private theorem iso_reachable {α β α' β' : Type*} {G₁ : Graph α β} {G₂ : Graph α' β'}
    (φ : Graph.Iso G₁ G₂) {x y : α} (hx : x ∈ G₁.vertexSet) (hy : y ∈ G₁.vertexSet)
    (hr : G₁.Reachable x y) :
    G₂.Reachable (φ.vertexEquiv ⟨x, hx⟩).1 (φ.vertexEquiv ⟨y, hy⟩).1 := by
  rw [Graph.reachable_def] at hr
  obtain ⟨_, ⟨p⟩⟩ := hr
  exact walk_reachable_of_equiv φ.vertexEquiv φ.edgeEquiv
    (fun e a b ↦ (φ.map_isLink_iff e a b).symm) p hx hy

private theorem iso_reachable_iff {α β α' β' : Type*} {G₁ : Graph α β} {G₂ : Graph α' β'}
    (φ : Graph.Iso G₁ G₂) (x y : G₁.vertexSet) :
    G₂.Reachable (φ.vertexEquiv x).1 (φ.vertexEquiv y).1 ↔ G₁.Reachable x.1 y.1 :=
  ⟨fun h ↦ by simpa using iso_reachable φ.symm (φ.vertexEquiv x).2 (φ.vertexEquiv y).2 h,
   iso_reachable φ x.2 y.2⟩

private noncomputable def isoMapComp {A B A' B' : Type*} {H₁ : Graph A B} {H₂ : Graph A' B'}
    (ψ : Graph.Iso H₁ H₂) (C : H₁.ConnectedComponent) : H₂.ConnectedComponent :=
  let x := Classical.choose C.property.nonempty
  let hx : x ∈ (C.1).vertexSet := Classical.choose_spec C.property.nonempty
  let hxG : x ∈ H₁.vertexSet := C.property.le.vertexSet_mono hx
  H₂.connectedComponentOf (ψ.vertexEquiv ⟨x, hxG⟩).1 (ψ.vertexEquiv ⟨x, hxG⟩).2

private theorem mem_isoMapComp_iff {A B A' B' : Type*} {H₁ : Graph A B} {H₂ : Graph A' B'}
    (ψ : Graph.Iso H₁ H₂) (C : H₁.ConnectedComponent) (x : H₁.vertexSet) :
    (ψ.vertexEquiv x).1 ∈ ((isoMapComp ψ C).1).vertexSet ↔ x.1 ∈ (C.1).vertexSet := by
  dsimp only [isoMapComp]
  set x₀ := Classical.choose C.property.nonempty
  have hx₀ : x₀ ∈ (C.1).vertexSet := Classical.choose_spec C.property.nonempty
  have hx₀G : x₀ ∈ H₁.vertexSet := C.property.le.vertexSet_mono hx₀
  rw [Graph.mem_vertexSet_connectedComponentOf_iff, iso_reachable_iff ψ ⟨x₀, hx₀G⟩ x,
    ← Graph.mem_vertexSet_connectedComponentOf_iff hx₀G,
    ← Graph.ConnectedComponent.eq_connectedComponentOf hx₀]

private theorem isoMapComp_symm {A B A' B' : Type*} {H₁ : Graph A B} {H₂ : Graph A' B'}
    (hV₁ : H₁.vertexSet = Set.univ) (φ : Graph.Iso H₁ H₂) (C : H₁.ConnectedComponent) :
    isoMapComp φ.symm (isoMapComp φ C) = C := by
  obtain ⟨x, hxC⟩ := C.property.nonempty
  have hxG : x ∈ H₁.vertexSet := hV₁ ▸ trivial
  have hyC : (φ.vertexEquiv ⟨x, hxG⟩).1 ∈ ((isoMapComp φ C).1).vertexSet :=
    (mem_isoMapComp_iff φ C ⟨x, hxG⟩).mpr hxC
  have hxC' : (φ.symm.vertexEquiv (φ.vertexEquiv ⟨x, hxG⟩)).1 ∈
      ((isoMapComp φ.symm (isoMapComp φ C)).1).vertexSet :=
    (mem_isoMapComp_iff φ.symm (isoMapComp φ C) (φ.vertexEquiv ⟨x, hxG⟩)).mpr hyC
  rw [Graph.Iso.symm_vertexEquiv_apply_vertexEquiv] at hxC'
  exact Graph.ConnectedComponent.eq_of_mem_of_mem hxC' hxC

private noncomputable def isoCompEquiv {V₁ E₁ V₂ E₂ : Type*}
    {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (hV₁ : G₁.vertexSet = Set.univ) (hV₂ : G₂.vertexSet = Set.univ)
    (φ : Graph.Iso G₁ G₂) : G₁.ConnectedComponent ≃ G₂.ConnectedComponent where
  toFun := isoMapComp φ
  invFun := isoMapComp φ.symm
  left_inv := isoMapComp_symm hV₁ φ
  right_inv D := by simpa using isoMapComp_symm hV₂ φ.symm D

@[simp]
private theorem isoCompEquiv_apply {V₁ E₁ V₂ E₂ : Type*}
    {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (hV₁ : G₁.vertexSet = Set.univ) (hV₂ : G₂.vertexSet = Set.univ)
    (φ : Graph.Iso G₁ G₂) (C : G₁.ConnectedComponent) :
    isoCompEquiv hV₁ hV₂ φ C = isoMapComp φ C := rfl

private noncomputable def graphIsoToCompIso {V₁ E₁ V₂ E₂ : Type*}
    {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (hV₁ : G₁.vertexSet = Set.univ) (hE₁ : G₁.edgeSet = Set.univ)
    (hV₂ : G₂.vertexSet = Set.univ) (hE₂ : G₂.edgeSet = Set.univ)
    (φ : Graph.Iso G₁ G₂) (C : G₁.ConnectedComponent) :
    Graph.Iso C.1 (isoCompEquiv hV₁ hV₂ φ C).1 :=
  have hedge : ∀ e : G₁.edgeSet,
      (φ.edgeEquiv e).1 ∈ ((isoMapComp φ C).1).edgeSet ↔ e.1 ∈ (C.1).edgeSet := by
    intro e
    constructor
    · intro he'
      obtain ⟨u', w', hcl'⟩ := ((isoMapComp φ C).1).exists_isLink_of_mem_edgeSet he'
      have hl₂ : G₂.IsLink (φ.edgeEquiv e).1 u' w' :=
        ((comp_isLink_iff (isoMapComp φ C) _ u' w').mp hcl').1
      set xu := φ.vertexEquiv.symm ⟨u', hV₂ ▸ trivial⟩
      set xw := φ.vertexEquiv.symm ⟨w', hV₂ ▸ trivial⟩
      have hl₁ : G₁.IsLink e.1 xu.1 xw.1 :=
        (φ.map_isLink_iff e xu xw).mp (by simpa [xu, xw] using hl₂)
      have hxuC : xu.1 ∈ (C.1).vertexSet :=
        (mem_isoMapComp_iff φ C xu).mp (by simpa [xu] using hcl'.left_mem)
      exact (comp_mem_edgeSet_of_isLink_left C hl₁ hxuC).2
    · intro heC
      obtain ⟨u, w, hcl⟩ := (C.1).exists_isLink_of_mem_edgeSet heC
      have hl₁ : G₁.IsLink e.1 u w := ((comp_isLink_iff C _ u w).mp hcl).1
      have hl₂ : G₂.IsLink (φ.edgeEquiv e).1
          (φ.vertexEquiv ⟨u, hV₁ ▸ trivial⟩).1 (φ.vertexEquiv ⟨w, hV₁ ▸ trivial⟩).1 :=
        (φ.map_isLink_iff e ⟨u, hV₁ ▸ trivial⟩ ⟨w, hV₁ ▸ trivial⟩).mpr hl₁
      have hu' : (φ.vertexEquiv ⟨u, hV₁ ▸ trivial⟩).1 ∈ ((isoMapComp φ C).1).vertexSet :=
        (mem_isoMapComp_iff φ C ⟨u, hV₁ ▸ trivial⟩).mpr hcl.left_mem
      exact (comp_mem_edgeSet_of_isLink_left (isoMapComp φ C) hl₂ hu').2
  { vertexEquiv :=
      { toFun := fun ⟨x, hx⟩ ↦
          ⟨(φ.vertexEquiv ⟨x, hV₁ ▸ trivial⟩).1,
            (mem_isoMapComp_iff φ C ⟨x, hV₁ ▸ trivial⟩).mpr hx⟩
        invFun := fun ⟨y, hy⟩ ↦
          ⟨(φ.vertexEquiv.symm ⟨y, hV₂ ▸ trivial⟩).1,
            (mem_isoMapComp_iff φ C (φ.vertexEquiv.symm ⟨y, hV₂ ▸ trivial⟩)).mp <| by
              have hEq : (φ.vertexEquiv (φ.vertexEquiv.symm ⟨y, hV₂ ▸ trivial⟩)).1 = y :=
                congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply ⟨y, hV₂ ▸ trivial⟩)
              exact hEq.symm ▸ hy⟩
        left_inv := fun ⟨x, _⟩ ↦ by
          apply Subtype.ext; dsimp only
          exact congrArg Subtype.val (φ.vertexEquiv.symm_apply_apply ⟨x, hV₁ ▸ trivial⟩)
        right_inv := fun ⟨y, _⟩ ↦ by
          apply Subtype.ext; dsimp only
          exact congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply ⟨y, hV₂ ▸ trivial⟩) }
    edgeEquiv :=
      { toFun := fun ⟨e, he⟩ ↦
          ⟨(φ.edgeEquiv ⟨e, hE₁ ▸ trivial⟩).1, (hedge ⟨e, hE₁ ▸ trivial⟩).mpr he⟩
        invFun := fun ⟨f, hf⟩ ↦
          ⟨(φ.edgeEquiv.symm ⟨f, hE₂ ▸ trivial⟩).1,
            (hedge (φ.edgeEquiv.symm ⟨f, hE₂ ▸ trivial⟩)).mp <| by
              have hEq : (φ.edgeEquiv (φ.edgeEquiv.symm ⟨f, hE₂ ▸ trivial⟩)).1 = f :=
                congrArg Subtype.val (φ.edgeEquiv.apply_symm_apply ⟨f, hE₂ ▸ trivial⟩)
              exact hEq.symm ▸ hf⟩
        left_inv := fun ⟨e, _⟩ ↦ by
          apply Subtype.ext; dsimp only
          exact congrArg Subtype.val (φ.edgeEquiv.symm_apply_apply ⟨e, hE₁ ▸ trivial⟩)
        right_inv := fun ⟨f, _⟩ ↦ by
          apply Subtype.ext; dsimp only
          exact congrArg Subtype.val (φ.edgeEquiv.apply_symm_apply ⟨f, hE₂ ▸ trivial⟩) }
    map_isLink_iff := fun ⟨e, _⟩ ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      change ((isoMapComp φ C).1).IsLink (φ.edgeEquiv ⟨e, hE₁ ▸ trivial⟩).1
          (φ.vertexEquiv ⟨x, hV₁ ▸ trivial⟩).1 (φ.vertexEquiv ⟨y, hV₁ ▸ trivial⟩).1 ↔
        (C.1).IsLink e x y
      rw [comp_isLink_iff, comp_isLink_iff]
      simp only [(mem_isoMapComp_iff φ C ⟨x, hV₁ ▸ trivial⟩).mpr hx,
        (mem_isoMapComp_iff φ C ⟨y, hV₁ ▸ trivial⟩).mpr hy, hx, hy, and_true]
      exact φ.map_isLink_iff ⟨e, hE₁ ▸ trivial⟩ ⟨x, hV₁ ▸ trivial⟩ ⟨y, hV₁ ▸ trivial⟩ }

private noncomputable def compIsoToGraphIso {V₁ E₁ V₂ E₂ : Type*}
    {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (hV₁ : G₁.vertexSet = Set.univ) (hE₁ : G₁.edgeSet = Set.univ)
    (hV₂ : G₂.vertexSet = Set.univ) (hE₂ : G₂.edgeSet = Set.univ)
    (σ : G₁.ConnectedComponent ≃ G₂.ConnectedComponent)
    (ψ : ∀ C : G₁.ConnectedComponent, Graph.Iso C.1 (σ C).1) :
    Graph.Iso G₁ G₂ :=
  let vE : V₁ ≃ V₂ :=
    (sigmaCompVertexEquiv hV₁).symm.trans
      ((Equiv.sigmaCongr σ fun C ↦ (ψ C).vertexEquiv).trans (sigmaCompVertexEquiv hV₂))
  let eE : E₁ ≃ E₂ :=
    (sigmaCompEdgeEquiv hV₁ hE₁).symm.trans
      ((Equiv.sigmaCongr σ fun C ↦ (ψ C).edgeEquiv).trans (sigmaCompEdgeEquiv hV₂ hE₂))
  { vertexEquiv :=
      { toFun := fun x ↦ ⟨vE x.1, hV₂ ▸ trivial⟩
        invFun := fun y ↦ ⟨vE.symm y.1, hV₁ ▸ trivial⟩
        left_inv := fun x ↦ Subtype.ext (vE.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (vE.apply_symm_apply y.1) }
    edgeEquiv :=
      { toFun := fun e ↦ ⟨eE e.1, hE₂ ▸ trivial⟩
        invFun := fun f ↦ ⟨eE.symm f.1, hE₁ ▸ trivial⟩
        left_inv := fun e ↦ Subtype.ext (eE.symm_apply_apply e.1)
        right_inv := fun f ↦ Subtype.ext (eE.apply_symm_apply f.1) }
    map_isLink_iff := fun e x y ↦ by
      change G₂.IsLink (eE e.1) (vE x.1) (vE y.1) ↔ G₁.IsLink e.1 x.1 y.1
      rcases he : (sigmaCompEdgeEquiv hV₁ hE₁).symm e.1 with ⟨Ce, ee⟩
      rcases hx : (sigmaCompVertexEquiv hV₁).symm x.1 with ⟨Cx, vx⟩
      rcases hy : (sigmaCompVertexEquiv hV₁).symm y.1 with ⟨Cy, vy⟩
      have heval : ee.1 = e.1 :=
        (congrArg (sigmaCompEdgeEquiv hV₁ hE₁) he).symm.trans
          ((sigmaCompEdgeEquiv hV₁ hE₁).apply_symm_apply e.1)
      have hxval : vx.1 = x.1 :=
        (congrArg (sigmaCompVertexEquiv hV₁) hx).symm.trans
          ((sigmaCompVertexEquiv hV₁).apply_symm_apply x.1)
      have hyval : vy.1 = y.1 :=
        (congrArg (sigmaCompVertexEquiv hV₁) hy).symm.trans
          ((sigmaCompVertexEquiv hV₁).apply_symm_apply y.1)
      have heE : eE e.1 = ((ψ Ce).edgeEquiv ee).1 := by
        dsimp only [eE, Equiv.trans_apply]; rw [he]; rfl
      have hvEx : vE x.1 = ((ψ Cx).vertexEquiv vx).1 := by
        dsimp only [vE, Equiv.trans_apply]; rw [hx]; rfl
      have hvEy : vE y.1 = ((ψ Cy).vertexEquiv vy).1 := by
        dsimp only [vE, Equiv.trans_apply]; rw [hy]; rfl
      rw [heE, hvEx, hvEy]
      constructor
      · intro hl₂
        obtain ⟨a', b', hcl'⟩ := ((σ Ce).1).exists_isLink_of_mem_edgeSet
          ((ψ Ce).edgeEquiv ee).2
        have hl₂' : G₂.IsLink ((ψ Ce).edgeEquiv ee).1 a' b' :=
          ((comp_isLink_iff (σ Ce) _ a' b').mp hcl').1
        have hvxmem : ((ψ Cx).vertexEquiv vx).1 ∈ ((σ Ce).1).vertexSet := by
          rcases hl₂.left_eq_or_eq hl₂' with h | h
          · exact h ▸ hcl'.left_mem
          · exact h ▸ hcl'.right_mem
        have hvymem : ((ψ Cy).vertexEquiv vy).1 ∈ ((σ Ce).1).vertexSet := by
          rcases hl₂.symm.left_eq_or_eq hl₂' with h | h
          · exact h ▸ hcl'.left_mem
          · exact h ▸ hcl'.right_mem
        have hCx : Ce = Cx := σ.injective
          (Graph.ConnectedComponent.eq_of_mem_of_mem hvxmem ((ψ Cx).vertexEquiv vx).2)
        have hCy : Ce = Cy := σ.injective
          (Graph.ConnectedComponent.eq_of_mem_of_mem hvymem ((ψ Cy).vertexEquiv vy).2)
        rcases hCx with rfl; rcases hCy with rfl
        have hcl₂ : ((σ Ce).1).IsLink ((ψ Ce).edgeEquiv ee).1
            ((ψ Ce).vertexEquiv vx).1 ((ψ Ce).vertexEquiv vy).1 :=
          (comp_isLink_iff (σ Ce) _ _ _).mpr
            ⟨hl₂, ((ψ Ce).vertexEquiv vx).2, ((ψ Ce).vertexEquiv vy).2⟩
        have hcl₁ := ((ψ Ce).map_isLink_iff ee vx vy).mp hcl₂
        rw [← heval, ← hxval, ← hyval]
        exact ((comp_isLink_iff Ce _ _ _).mp hcl₁).1
      · intro hl₁
        rw [← heval, ← hxval, ← hyval] at hl₁
        obtain ⟨a, b, hcl⟩ := (Ce.1).exists_isLink_of_mem_edgeSet ee.2
        have hl₁' : G₁.IsLink ee.1 a b := ((comp_isLink_iff Ce _ a b).mp hcl).1
        have hvxmem : vx.1 ∈ (Ce.1).vertexSet := by
          rcases hl₁.left_eq_or_eq hl₁' with h | h
          · exact h ▸ hcl.left_mem
          · exact h ▸ hcl.right_mem
        have hvymem : vy.1 ∈ (Ce.1).vertexSet := by
          rcases hl₁.symm.left_eq_or_eq hl₁' with h | h
          · exact h ▸ hcl.left_mem
          · exact h ▸ hcl.right_mem
        have hCx : Ce = Cx := Graph.ConnectedComponent.eq_of_mem_of_mem hvxmem vx.2
        have hCy : Ce = Cy := Graph.ConnectedComponent.eq_of_mem_of_mem hvymem vy.2
        rcases hCx with rfl; rcases hCy with rfl
        have hcl₁ : (Ce.1).IsLink ee.1 vx.1 vy.1 :=
          (comp_isLink_iff Ce _ _ _).mpr ⟨hl₁, vx.2, vy.2⟩
        have hcl₂ := ((ψ Ce).map_isLink_iff ee vx vy).mpr hcl₁
        exact ((comp_isLink_iff (σ Ce) _ _ _).mp hcl₂).1 }

private noncomputable def graphIsoEquivCompIso {V₁ E₁ V₂ E₂ : Type*}
    {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (hV₁ : G₁.vertexSet = Set.univ) (hE₁ : G₁.edgeSet = Set.univ)
    (hV₂ : G₂.vertexSet = Set.univ) (hE₂ : G₂.edgeSet = Set.univ) :
    Graph.Iso G₁ G₂ ≃
      (Σ σ : G₁.ConnectedComponent ≃ G₂.ConnectedComponent,
        ∀ C : G₁.ConnectedComponent, Graph.Iso C.1 (σ C).1) where
  toFun φ := ⟨isoCompEquiv hV₁ hV₂ φ, graphIsoToCompIso hV₁ hE₁ hV₂ hE₂ φ⟩
  invFun p := compIsoToGraphIso hV₁ hE₁ hV₂ hE₂ p.1 p.2
  left_inv φ := graphIso_ext (fun ⟨_, _⟩ ↦ rfl) (fun ⟨_, _⟩ ↦ rfl)
  right_inv := fun ⟨σ, ψ⟩ ↦ by
    let φ := compIsoToGraphIso hV₁ hE₁ hV₂ hE₂ σ ψ
    have hσeq : isoCompEquiv hV₁ hV₂ φ = σ := Equiv.ext fun C ↦ by
      change isoMapComp φ C = σ C
      dsimp only [isoMapComp, φ, compIsoToGraphIso, sigmaCompVertexEquiv, Equiv.trans_apply,
        Equiv.sigmaCongr]
      let x₀ := Classical.choose C.property.nonempty
      have hx₀ : x₀ ∈ (C.1).vertexSet := Classical.choose_spec C.property.nonempty
      have hCx₀ : G₁.connectedComponentOf x₀ (hV₁ ▸ trivial) = C :=
        (Graph.ConnectedComponent.eq_connectedComponentOf hx₀).symm
      exact (Graph.ConnectedComponent.eq_connectedComponentOf
        ((ψ (G₁.connectedComponentOf x₀ (hV₁ ▸ trivial))).vertexEquiv
          ⟨x₀, Graph.mem_vertexSet_connectedComponentOf_self (hV₁ ▸ trivial)⟩).2).symm.trans
        (congrArg σ hCx₀)
    refine Sigma.ext hσeq (Function.hfunext rfl fun C _ hC ↦ ?_)
    cases hC
    refine graphIso_heq (congrArg Subtype.val (DFunLike.congr_fun hσeq C))
      (graphIsoToCompIso hV₁ hE₁ hV₂ hE₂ φ C) (ψ C) (fun ⟨x, hx⟩ ↦ ?_) (fun ⟨e, he⟩ ↦ ?_)
    · change ((compIsoToGraphIso hV₁ hE₁ hV₂ hE₂ σ ψ).vertexEquiv ⟨x, hV₁ ▸ trivial⟩).1 =
        ((ψ C).vertexEquiv ⟨x, hx⟩).1
      dsimp only [compIsoToGraphIso, sigmaCompVertexEquiv, Equiv.trans_apply, Equiv.sigmaCongr]
      have hC : G₁.connectedComponentOf x (hV₁ ▸ trivial) = C :=
        (Graph.ConnectedComponent.eq_connectedComponentOf hx).symm
      rcases hC with rfl
      rfl
    · change ((compIsoToGraphIso hV₁ hE₁ hV₂ hE₂ σ ψ).edgeEquiv ⟨e, hE₁ ▸ trivial⟩).1 =
        ((ψ C).edgeEquiv ⟨e, he⟩).1
      dsimp only [compIsoToGraphIso, sigmaCompEdgeEquiv, Equiv.trans_apply, Equiv.sigmaCongr]
      have heG : e ∈ G₁.edgeSet := hE₁ ▸ trivial
      set u := Classical.choose (G₁.exists_isLink_of_mem_edgeSet heG)
      have hl : G₁.IsLink e u _ :=
        Classical.choose_spec (Classical.choose_spec (G₁.exists_isLink_of_mem_edgeSet heG))
      obtain ⟨u', w', hcl⟩ := (C.1).exists_isLink_of_mem_edgeSet he
      have hl' : G₁.IsLink e u' w' := ((comp_isLink_iff C e u' w').mp hcl).1
      have huC : u ∈ (C.1).vertexSet := by
        rcases hl.left_eq_or_eq hl' with rfl | rfl
        · exact hcl.left_mem
        · exact hcl.right_mem
      have hC : G₁.connectedComponentOf u (hV₁ ▸ trivial) = C :=
        (Graph.ConnectedComponent.eq_connectedComponentOf huC).symm
      rcases hC with rfl
      rfl

private theorem sum_single_one_apply {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (b : β) :
    (∑ a : α, Finsupp.single (f a) (1 : ℕ)) b = (Finset.univ.filter fun a ↦ f a = b).card := by
  change (Finsupp.applyAddHom b) (∑ a : α, Finsupp.single (f a) 1) = _
  rw [map_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Finsupp.single_apply, eq_comm]

private theorem nonempty_iso_iff_vacuumGraphToForest_eq {V₁ E₁ V₂ E₂ : Type*}
    [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
    {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂} [G₁.Loopless] [G₂.Loopless]
    (hV₁ : G₁.vertexSet = Set.univ) (hE₁ : G₁.edgeSet = Set.univ)
    (hV₂ : G₂.vertexSet = Set.univ) (hE₂ : G₂.edgeSet = Set.univ)
    (h₁ : ∀ v ∈ G₁.vertexSet, ∃ e w, G₁.IsLink e v w)
    (h₂ : ∀ v ∈ G₂.vertexSet, ∃ e w, G₂.IsLink e v w) :
    Nonempty (Graph.Iso G₁ G₂) ↔ vacuumGraphToForest G₁ h₁ = vacuumGraphToForest G₂ h₂ := by
  classical
  let _ : Fintype G₁.ConnectedComponent := Fintype.ofFinite G₁.ConnectedComponent
  let _ : Fintype G₂.ConnectedComponent := Fintype.ofFinite G₂.ConnectedComponent
  constructor
  · rintro ⟨φ⟩
    obtain ⟨σ, ψ⟩ := graphIsoEquivCompIso hV₁ hE₁ hV₂ hE₂ φ
    have hEq : ∀ C : G₁.ConnectedComponent,
        compFeynmanDiagram G₁ h₁ C = compFeynmanDiagram G₂ h₂ (σ C) := fun C ↦
      (compFeynmanDiagram_eq_iff h₁ h₂ C (σ C)).mpr ⟨ψ C⟩
    change ∑ C : G₁.ConnectedComponent, Finsupp.single (compFeynmanDiagram G₁ h₁ C) 1 =
      ∑ D : G₂.ConnectedComponent, Finsupp.single (compFeynmanDiagram G₂ h₂ D) 1
    exact Fintype.sum_equiv σ _ _ fun C ↦ by rw [hEq C]
  · intro hF
    let f₁ := compFeynmanDiagram G₁ h₁
    let f₂ := compFeynmanDiagram G₂ h₂
    have hcard : ∀ Γ : FeynmanDiagram,
        Fintype.card { C : G₁.ConnectedComponent // f₁ C = Γ } =
          Fintype.card { D : G₂.ConnectedComponent // f₂ D = Γ } := fun Γ ↦ by
      rw [Fintype.card_subtype, Fintype.card_subtype, ← sum_single_one_apply f₁ Γ,
        ← sum_single_one_apply f₂ Γ]
      exact congrArg (fun F : DiagramForest ↦ F Γ) hF
    let fibEquiv : ∀ Γ : FeynmanDiagram,
        { C : G₁.ConnectedComponent // f₁ C = Γ } ≃ { D : G₂.ConnectedComponent // f₂ D = Γ } :=
      fun Γ ↦ Fintype.equivOfCardEq (hcard Γ)
    let σ : G₁.ConnectedComponent ≃ G₂.ConnectedComponent :=
      (Equiv.sigmaFiberEquiv f₁).symm.trans
        ((Equiv.sigmaCongrRight fibEquiv).trans (Equiv.sigmaFiberEquiv f₂))
    have hσ : ∀ C : G₁.ConnectedComponent, f₁ C = f₂ (σ C) := fun C ↦
      (fibEquiv (f₁ C) ⟨C, rfl⟩).2.symm
    have hψ : ∀ C : G₁.ConnectedComponent, Nonempty (Graph.Iso C.1 (σ C).1) := fun C ↦
      (compFeynmanDiagram_eq_iff h₁ h₂ C (σ C)).mp (hσ C)
    exact ⟨(graphIsoEquivCompIso hV₁ hE₁ hV₂ hE₂).symm ⟨σ, fun C ↦ Classical.choice (hψ C)⟩⟩

private instance instFiniteGraphIso {α β α' β' : Type*} [Finite α] [Finite β]
    (H₁ : Graph α β) (H₂ : Graph α' β') : Finite (Graph.Iso H₁ H₂) :=
  Finite.of_injective
    (fun φ : Graph.Iso H₁ H₂ ↦ (φ.vertexEquiv, φ.edgeEquiv))
    (fun _ _ h ↦ graphIso_ext
      (fun x ↦ congrArg Subtype.val (Equiv.congr_fun (congrArg Prod.fst h) x))
      (fun e ↦ congrArg Subtype.val (Equiv.congr_fun (congrArg Prod.snd h) e)))

private noncomputable def fiberPermEquiv {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    (let F : β →₀ ℕ := ∑ a : α, Finsupp.single (f a) 1
     { σ : Equiv.Perm α // ∀ a, f (σ a) = f a } ≃
       ∀ y : F.support, Equiv.Perm { a : α // f a = y.1 }) := by
  let F : β →₀ ℕ := ∑ a : α, Finsupp.single (f a) 1
  have hmem : ∀ a : α, f a ∈ F.support := fun a ↦ by
    rw [Finsupp.mem_support_iff, sum_single_one_apply]
    exact (Finset.card_pos.mpr ⟨a, by simp⟩).ne'
  exact
    { toFun := fun σ y ↦
        { toFun := fun ⟨a, ha⟩ ↦ ⟨σ.1 a, (σ.2 a).trans ha⟩
          invFun := fun ⟨a, ha⟩ ↦ ⟨σ.1.symm a, by
            have h := σ.2 (σ.1.symm a)
            rw [σ.1.apply_symm_apply] at h
            exact h.symm.trans ha⟩
          left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (σ.1.symm_apply_apply a)
          right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (σ.1.apply_symm_apply a) }
      invFun := fun τ ↦
        ⟨{ toFun := fun a ↦ (τ ⟨f a, hmem a⟩ ⟨a, rfl⟩).1
           invFun := fun a ↦ ((τ ⟨f a, hmem a⟩).symm ⟨a, rfl⟩).1
           left_inv := fun a ↦ by
             dsimp only
             set b := (τ ⟨f a, hmem a⟩ ⟨a, rfl⟩).1
             have hfb : f b = f a := (τ ⟨f a, hmem a⟩ ⟨a, rfl⟩).2
             have hsub : (⟨f b, hmem b⟩ : F.support) = ⟨f a, hmem a⟩ := Subtype.ext hfb
             have hval : ∀ y : F.support, ∀ hb : f b = y.1,
                 y = ⟨f a, hmem a⟩ → ((τ y).symm ⟨b, hb⟩).1 = a := by
               rintro y hb rfl
               exact congrArg Subtype.val ((τ ⟨f a, hmem a⟩).symm_apply_apply ⟨a, rfl⟩)
             exact hval ⟨f b, hmem b⟩ rfl hsub
           right_inv := fun a ↦ by
             dsimp only
             set b := ((τ ⟨f a, hmem a⟩).symm ⟨a, rfl⟩).1
             have hfb : f b = f a := ((τ ⟨f a, hmem a⟩).symm ⟨a, rfl⟩).2
             have hsub : (⟨f b, hmem b⟩ : F.support) = ⟨f a, hmem a⟩ := Subtype.ext hfb
             have hval : ∀ y : F.support, ∀ hb : f b = y.1,
                 y = ⟨f a, hmem a⟩ → (τ y ⟨b, hb⟩).1 = a := by
               rintro y hb rfl
               exact congrArg Subtype.val ((τ ⟨f a, hmem a⟩).apply_symm_apply ⟨a, rfl⟩)
             exact hval ⟨f b, hmem b⟩ rfl hsub },
         fun a ↦ (τ ⟨f a, hmem a⟩ ⟨a, rfl⟩).2⟩
      left_inv := fun σ ↦ by
        apply Subtype.ext; ext a; rfl
      right_inv := fun τ ↦ by
        funext ⟨y, hy⟩
        apply Equiv.ext
        rintro ⟨a, ha⟩
        apply Subtype.ext
        dsimp only at ha ⊢
        subst ha
        rfl }

private theorem card_graphAut_eq_forestSymmFactorF {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) [G.Loopless] (hV : G.vertexSet = Set.univ) (hE : G.edgeSet = Set.univ)
    (hnoIso : ∀ v ∈ G.vertexSet, ∃ e w, G.IsLink e v w) [ftAut : Fintype (Graph.Iso G G)] :
    @Fintype.card (Graph.Iso G G) ftAut = forestSymmFactorF (vacuumGraphToForest G hnoIso) := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let ftIso : ∀ C D : G.ConnectedComponent, Fintype (Graph.Iso C.1 D.1) :=
    fun C D ↦ Fintype.ofFinite (Graph.Iso C.1 D.1)
  let f := compFeynmanDiagram G hnoIso
  let F := vacuumGraphToForest G hnoIso
  have hFdef : F = ∑ C : G.ConnectedComponent, Finsupp.single (f C) 1 := rfl
  rw [Fintype.card_congr (graphIsoEquivCompIso hV hE hV hE), Fintype.card_sigma,
    Finset.univ.sum_congr rfl (fun σ _ ↦ Fintype.card_pi)]
  have hterm : ∀ σ : Equiv.Perm G.ConnectedComponent,
      (∏ C : G.ConnectedComponent, @Fintype.card (Graph.Iso C.1 (σ C).1) (ftIso C (σ C))) =
        if ∀ C, f (σ C) = f C then ∏ C : G.ConnectedComponent, symmFactorF (f C) else 0 := by
    intro σ
    split_ifs with hσ
    · refine Finset.prod_congr rfl fun C _ ↦ ?_
      obtain ⟨ψ₀⟩ := (compFeynmanDiagram_eq_iff hnoIso hnoIso C (σ C)).mp (hσ C).symm
      let φC := compConcreteDiagramIso G hnoIso C
      let D := compConcreteDiagram G hnoIso C
      let _ := DiagramAut.instFintypeDiagramAut D
      let eqv : Graph.Iso C.1 (σ C).1 ≃ DiagramAut D :=
        { toFun := fun ψ ↦ φC.symm.trans (ψ.trans (ψ₀.symm.trans φC))
          invFun := fun α ↦ φC.trans (α.trans (φC.symm.trans ψ₀))
          left_inv := fun ψ ↦ graphIso_ext (fun x ↦ by simp) (fun e ↦ by simp)
          right_inv := fun α ↦ graphIso_ext (fun x ↦ by simp) (fun e ↦ by simp) }
      rw [Fintype.card_congr eqv, ← concreteSymmFactor_def D, ← symmFactorF_mk D]
      rfl
    · push Not at hσ
      obtain ⟨C, hC⟩ := hσ
      refine Finset.prod_eq_zero (Finset.mem_univ C) ?_
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ψ ↦ hC ((compFeynmanDiagram_eq_iff hnoIso hnoIso C (σ C)).mpr ⟨ψ⟩).symm⟩
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [← Fintype.card_subtype]
  have hperm_card : Fintype.card { σ : Equiv.Perm G.ConnectedComponent // ∀ C, f (σ C) = f C } =
      ∏ Γ ∈ F.support, (F Γ).factorial := by
    rw [Fintype.card_congr (fiberPermEquiv f), Fintype.card_pi]
    simp_rw [Fintype.card_perm, Fintype.card_subtype, ← sum_single_one_apply f, ← hFdef]
    exact Finset.prod_coe_sort F.support fun Γ ↦ (F Γ).factorial
  have hprod_symm : (∏ C : G.ConnectedComponent, symmFactorF (f C)) =
      ∏ Γ ∈ F.support, (symmFactorF Γ) ^ (F Γ) := by
    have hmaps : ∀ C ∈ (Finset.univ : Finset G.ConnectedComponent), f C ∈ F.support := by
      intro C _
      rw [hFdef, Finsupp.mem_support_iff, sum_single_one_apply]
      exact (Finset.card_pos.mpr ⟨C, by simp⟩).ne'
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun Γ _ ↦ ?_
    have hconst : (∏ C ∈ Finset.univ.filter (fun C ↦ f C = Γ), symmFactorF (f C)) =
        ∏ _ ∈ Finset.univ.filter (fun C ↦ f C = Γ), symmFactorF Γ :=
      Finset.prod_congr rfl fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2]
    rw [hconst, Finset.prod_const, hFdef, sum_single_one_apply]
  rw [hperm_card, hprod_symm, ← Finset.prod_mul_distrib, forestSymmFactorF_def]

end VacuumForestGraph

/-! ### Induced Diagram Forests, Pairing Multiplicities, and Orbit-Stabilizer -/

public section

/-- `IsLooplessPairing` is decidable on finite half-edge partitions. -/
instance instDecidablePredIsLooplessPairing {β : RawMultiIndex} :
    DecidablePred (IsLooplessPairing (β := β)) :=
  fun P ↦ decidable_of_iff _ (isLooplessPairing_iff P).symm

/-- Concrete Feynman diagram representing connected component `C` of `pairingGraph P`. -/
noncomputable def pairingCompDiagram {β : RawMultiIndex} (P : LooplessPairing β)
    (C : (pairingGraph P).ConnectedComponent) : ConcreteDiagram :=
  compConcreteDiagram (pairingGraph P) (fun v _ ↦ pairingGraph_exists_isLink P v) C

/-- Canonical bijection from component vertices `(C, u)` of `pairingGraph P` to `PreVertex \beta`
when `\beta(0) = 0`. -/
noncomputable def pairingSigmaVertexEquiv {β : RawMultiIndex} (hβ : β 0 = 0)
    (P : LooplessPairing β) :
    (Σ C : (pairingGraph P).ConnectedComponent, Fin (pairingCompDiagram P C).nv) ≃ PreVertex β :=
  (Equiv.sigmaCongrRight fun (C : (pairingGraph P).ConnectedComponent) ↦
    (@Fintype.equivFin (C.1).vertexSet (Fintype.ofFinite _)).symm).trans
    ((sigmaCompVertexEquiv (pairingGraph_vertexSet P)).trans (activePreVertexEquiv hβ))

/-- Canonical bijection from component edges `(C, e)` of `pairingGraph P` to `P.1.parts`. -/
noncomputable def pairingSigmaEdgeEquiv {β : RawMultiIndex} (P : LooplessPairing β) :
    (Σ C : (pairingGraph P).ConnectedComponent, Fin (pairingCompDiagram P C).ne) ≃ P.1.parts :=
  (Equiv.sigmaCongrRight fun (C : (pairingGraph P).ConnectedComponent) ↦
    (@Fintype.equivFin (C.1).edgeSet (Fintype.ofFinite _)).symm).trans
    (sigmaCompEdgeEquiv (pairingGraph_vertexSet P) (pairingGraph_edgeSet P))

/-- Edge-endpoint link relation on `pairingCompDiagram P C` in terms of `pairingSigmaEdgeEquiv`
and `pairingSigmaVertexEquiv`. -/
theorem pairingCompDiagram_isLink_iff {β : RawMultiIndex} (hβ : β 0 = 0) (P : LooplessPairing β)
    (C : (pairingGraph P).ConnectedComponent) (e : Fin (pairingCompDiagram P C).ne)
    (u w : Fin (pairingCompDiagram P C).nv) :
    (pairingCompDiagram P C).graph.IsLink e u w ↔
      u ≠ w ∧
        (∃ x ∈ (pairingSigmaEdgeEquiv P ⟨C, e⟩).1,
          x.1 = pairingSigmaVertexEquiv hβ P ⟨C, u⟩) ∧
        (∃ y ∈ (pairingSigmaEdgeEquiv P ⟨C, e⟩).1,
          y.1 = pairingSigmaVertexEquiv hβ P ⟨C, w⟩) := by
  let ftV : Fintype (C.1).vertexSet := Fintype.ofFinite (C.1).vertexSet
  let ftE : Fintype (C.1).edgeSet := Fintype.ofFinite (C.1).edgeSet
  let eV : (C.1).vertexSet ≃ Fin (pairingCompDiagram P C).nv := @Fintype.equivFin _ ftV
  let eE : (C.1).edgeSet ≃ Fin (pairingCompDiagram P C).ne := @Fintype.equivFin _ ftE
  change (C.1).IsLink (eE.symm e).1 (eV.symm u).1 (eV.symm w).1 ↔ _
  rw [comp_isLink_iff, pairingGraph_isLink_iff]
  simp only [(eV.symm u).2, (eV.symm w).2, and_true]
  have hne : (eV.symm u).1 ≠ (eV.symm w).1 ↔ u ≠ w := by
    simp [← Subtype.ext_iff, eV.symm.injective.eq_iff]
  have heqE : (pairingSigmaEdgeEquiv P ⟨C, e⟩).1 = (eE.symm e).1.1 := rfl
  have heqVu : pairingSigmaVertexEquiv hβ P ⟨C, u⟩ = (eV.symm u).1.1 := by
    dsimp only [pairingSigmaVertexEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      sigmaCompVertexEquiv]
    exact activePreVertexEquiv_apply hβ (eV.symm u).1
  have heqVw : pairingSigmaVertexEquiv hβ P ⟨C, w⟩ = (eV.symm w).1.1 := by
    dsimp only [pairingSigmaVertexEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      sigmaCompVertexEquiv]
    exact activePreVertexEquiv_apply hβ (eV.symm w).1
  rw [heqE, heqVu, heqVw]
  exact and_congr hne Iff.rfl

/-- The Feynman diagram forest induced by the connected components of `pairingGraph P`. -/
noncomputable def pairingToForest {β : RawMultiIndex} (P : LooplessPairing β) : DiagramForest :=
  vacuumGraphToForest (pairingGraph P) (fun v _ ↦ pairingGraph_exists_isLink P v)

/-- `pairingToForest P` equals the sum of component diagrams over
`C : (pairingGraph P).ConnectedComponent`. -/
theorem pairingToForest_eq_sum_comp {β : RawMultiIndex} (P : LooplessPairing β)
    [ft : Fintype (pairingGraph P).ConnectedComponent] :
    pairingToForest P =
      @Finset.sum _ _ _ (@Finset.univ _ ft)
        (fun C ↦ Finsupp.single (pairingCompDiagram P C).toFeynmanDiagram 1) := by
  change vacuumGraphToForest (pairingGraph P) _ = _
  dsimp only [vacuumGraphToForest, compFeynmanDiagram, pairingCompDiagram]
  exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl

/-- Two loopless pairings induce the same diagram forest if and only if their multigraphs are
isomorphic. -/
theorem pairingToForest_eq_iff_nonempty_iso {β₁ β₂ : RawMultiIndex}
    (P : LooplessPairing β₁) (Q : LooplessPairing β₂) :
    pairingToForest P = pairingToForest Q ↔
      Nonempty (Graph.Iso (pairingGraph P) (pairingGraph Q)) :=
  (nonempty_iso_iff_vacuumGraphToForest_eq
    (pairingGraph_vertexSet P) (pairingGraph_edgeSet P)
    (pairingGraph_vertexSet Q) (pairingGraph_edgeSet Q) _ _).symm

/-- Total raw multi-index of a diagram forest `F`: sum of vertex-arity multi-indices across all
connected components weighted by multiplicity. -/
noncomputable def forestTotalMultiIndex (F : DiagramForest) : RawMultiIndex :=
  F.sum fun Γ r ↦ r • (countingMap Γ).1

/-- Unfolding lemma for `forestTotalMultiIndex`. -/
theorem forestTotalMultiIndex_def (F : DiagramForest) :
    forestTotalMultiIndex F = F.sum fun Γ r ↦ r • (countingMap Γ).1 := by rfl

/-- The empty forest has zero total multi-index. -/
@[simp]
theorem forestTotalMultiIndex_zero : forestTotalMultiIndex 0 = 0 := by simp [forestTotalMultiIndex]

/-- Total multi-index of a single-component forest with multiplicity `r`. -/
@[simp]
theorem forestTotalMultiIndex_single (Γ : FeynmanDiagram) (r : ℕ) :
    forestTotalMultiIndex (Finsupp.single Γ r) = r • (countingMap Γ).1 := by
  rw [forestTotalMultiIndex_def, Finsupp.sum_single_index (by simp)]

/-- Additivity of `forestTotalMultiIndex` under forest multiplication (`+`). -/
@[simp]
theorem forestTotalMultiIndex_add (F₁ F₂ : DiagramForest) :
    forestTotalMultiIndex (F₁ + F₂) = forestTotalMultiIndex F₁ + forestTotalMultiIndex F₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Additivity of `forestTotalMultiIndex` over finite sums. -/
theorem forestTotalMultiIndex_sum {ι : Type*} (s : Finset ι) (f : ι → DiagramForest) :
    forestTotalMultiIndex (∑ i ∈ s, f i) = ∑ i ∈ s, forestTotalMultiIndex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Every diagram forest has zero vertices of arity `0`. -/
@[simp]
theorem forestTotalMultiIndex_apply_zero (F : DiagramForest) :
    forestTotalMultiIndex F 0 = 0 := by
  rw [forestTotalMultiIndex_def, Finsupp.sum]
  change (Finsupp.applyAddHom 0) (∑ Γ ∈ F.support, F Γ • (countingMap Γ).1) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun Γ _ ↦ by simp [countingMapRaw_apply_zero]

private noncomputable def halfEdgeSlotEquivCompInc {β : RawMultiIndex} (P : LooplessPairing β)
    (C : (pairingGraph P).ConnectedComponent) (v : (C.1).vertexSet) :
    Fin v.1.1.1.1 ≃ (pairingCompDiagram P C).incEdges
      (@Fintype.equivFin (C.1).vertexSet (Fintype.ofFinite _) v) := by
  let ftV : Fintype (C.1).vertexSet := Fintype.ofFinite (C.1).vertexSet
  let ftE : Fintype (C.1).edgeSet := Fintype.ofFinite (C.1).edgeSet
  let eV : (C.1).vertexSet ≃ Fin (pairingCompDiagram P C).nv := @Fintype.equivFin _ ftV
  let eE : (C.1).edgeSet ≃ Fin (pairingCompDiagram P C).ne := @Fintype.equivFin _ ftE
  let D := pairingCompDiagram P C
  have hinc_iff : ∀ e : Fin D.ne, e ∈ D.incEdges (eV v) ↔ (pairingGraph P).Inc (eE.symm e).1 v.1 :=
    fun e ↦ by
      rw [ConcreteDiagram.mem_incEdges, ← comp_inc_iff C v.2]
      constructor
      · rintro ⟨w, hw⟩
        have hw' : (C.1).IsLink (eE.symm e).1 (eV.symm (eV v)).1 (eV.symm w).1 := hw
        rw [eV.symm_apply_apply] at hw'
        exact ⟨(eV.symm w).1, hw'⟩
      · rintro ⟨w, hw⟩
        refine ⟨eV ⟨w, hw.right_mem⟩, ?_⟩
        change (C.1).IsLink (eE.symm e).1 (eV.symm (eV v)).1 (eV.symm (eV ⟨w, hw.right_mem⟩)).1
        simpa using hw
  let toF : Fin v.1.1.1.1 → D.incEdges (eV v) := fun i ↦
    let B : P.1.parts := ⟨P.1.part ⟨v.1.1, i⟩, P.1.part_mem.mpr (Finset.mem_univ _)⟩
    let hincP : (pairingGraph P).Inc B v.1 :=
      (pairingGraph_inc_iff P B v.1).mpr
        ⟨⟨v.1.1, i⟩, P.1.mem_part_self.mpr (Finset.mem_univ _), rfl⟩
    let heC : B ∈ (C.1).edgeSet :=
      (comp_mem_edgeSet_of_isLink_left C (Classical.choose_spec hincP) v.2).2
    ⟨eE ⟨B, heC⟩, (hinc_iff (eE ⟨B, heC⟩)).mpr (by simpa using hincP)⟩
  let invF : D.incEdges (eV v) → Fin v.1.1.1.1 := fun ⟨e, he⟩ ↦
    let hincP : (pairingGraph P).Inc (eE.symm e).1 v.1 := (hinc_iff e).mp he
    let x := Classical.choose (pairingGraph_existsUnique_mem_of_inc P hincP)
    let hx := (Classical.choose_spec (pairingGraph_existsUnique_mem_of_inc P hincP)).1
    Fin.cast (congrArg (fun u : PreVertex β ↦ u.1.1) hx.2) x.2
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun i ↦ by
        let B : P.1.parts := ⟨P.1.part ⟨v.1.1, i⟩, P.1.part_mem.mpr (Finset.mem_univ _)⟩
        let hincB : (pairingGraph P).Inc B v.1 :=
          (pairingGraph_inc_iff P B v.1).mpr
            ⟨⟨v.1.1, i⟩, P.1.mem_part_self.mpr (Finset.mem_univ _), rfl⟩
        let heC : B ∈ (C.1).edgeSet :=
          (comp_mem_edgeSet_of_isLink_left C (Classical.choose_spec hincB) v.2).2
        have htoF_val : (toF i).1 = eE ⟨B, heC⟩ := rfl
        let hinc_inv : (pairingGraph P).Inc (eE.symm (toF i).1).1 v.1 :=
          (hinc_iff (toF i).1).mp (toF i).2
        let hu : ∃! x : PreHalfEdge β, x ∈ (eE.symm (toF i).1).1.1 ∧ x.1 = v.1.1 :=
          pairingGraph_existsUnique_mem_of_inc P hinc_inv
        have hinvF : invF (toF i) =
            Fin.cast (congrArg (fun u : PreVertex β ↦ u.1.1) (Classical.choose_spec hu).1.2)
              (Classical.choose hu).2 := rfl
        have hmemB : (⟨v.1.1, i⟩ : PreHalfEdge β) ∈ (eE.symm (toF i).1).1.1 := by
          rw [htoF_val, eE.symm_apply_apply]
          exact P.1.mem_part_self.mpr (Finset.mem_univ _)
        have huniq : ∀ y : PreHalfEdge β, y ∈ (eE.symm (toF i).1).1.1 ∧ y.1 = v.1.1 →
            y = Classical.choose hu := (Classical.choose_spec hu).2
        have heq : (⟨v.1.1, i⟩ : PreHalfEdge β) = Classical.choose hu :=
          huniq ⟨v.1.1, i⟩ ⟨hmemB, rfl⟩
        rw [hinvF]
        apply Fin.ext
        exact (congrArg (fun z : PreHalfEdge β ↦ z.2.1) heq).symm
      right_inv := fun ⟨e, he⟩ ↦ by
        apply Subtype.ext
        let hincP : (pairingGraph P).Inc (eE.symm e).1 v.1 := (hinc_iff e).mp he
        let hu := pairingGraph_existsUnique_mem_of_inc P hincP
        set x := Classical.choose hu
        have hx1 : x ∈ (eE.symm e).1.1 := (Classical.choose_spec hu).1.1
        have hx2 : x.1 = v.1.1 := (Classical.choose_spec hu).1.2
        let j : Fin v.1.1.1.1 := invF ⟨e, he⟩
        have hj : (⟨v.1.1, j⟩ : PreHalfEdge β) = x := by
          change (⟨v.1.1, Fin.cast (congrArg (fun u : PreVertex β ↦ u.1.1) hx2) x.2⟩ :
            PreHalfEdge β) = x
          rcases x with ⟨xv, xi⟩
          dsimp only at hx2; subst xv; rfl
        have hpart : P.1.part ⟨v.1.1, j⟩ = (eE.symm e).1.1 := by
          rw [hj]
          exact (P.1.eq_of_mem_parts (eE.symm e).1.2 (P.1.part_mem.mpr (Finset.mem_univ x)) hx1
            (P.1.mem_part_self.mpr (Finset.mem_univ x))).symm
        apply eE.symm.injective
        have htoF_symm : (eE.symm (toF j).1).1.1 = P.1.part ⟨v.1.1, j⟩ := by
          have : ∃ heC, (toF j).1 = eE ⟨⟨P.1.part ⟨v.1.1, j⟩,
              P.1.part_mem.mpr (Finset.mem_univ _)⟩, heC⟩ := ⟨_, rfl⟩
          obtain ⟨heC, h1⟩ := this
          rw [h1, eE.symm_apply_apply]
        exact Subtype.ext (Subtype.ext (htoF_symm.trans hpart)) }

/-- When `\beta(0) = 0`, the total multi-index of `pairingToForest P` equals `\beta`. -/
@[simp]
theorem forestTotalMultiIndex_pairingToForest {β : RawMultiIndex} (hβ : β 0 = 0)
    (P : LooplessPairing β) :
    forestTotalMultiIndex (pairingToForest P) = β := by
  classical
  let ftC : Fintype (pairingGraph P).ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ C : (pairingGraph P).ConnectedComponent, Fintype (C.1).vertexSet :=
    fun _ ↦ Fintype.ofFinite _
  rw [@pairingToForest_eq_sum_comp _ P ftC, forestTotalMultiIndex_sum]
  simp only [forestTotalMultiIndex_single, one_smul, countingMap_val,
    countingMapRaw_mk, ConcreteDiagram.countingMapRaw_def]
  have hcomp : ∀ C : (pairingGraph P).ConnectedComponent,
      (∑ u : Fin (pairingCompDiagram P C).nv, Finsupp.single ((pairingCompDiagram P C).arity u) 1) =
        ∑ v : (C.1).vertexSet, Finsupp.single v.1.1.1.1 1 := fun C ↦ by
    let eV : (C.1).vertexSet ≃ Fin (pairingCompDiagram P C).nv :=
      @Fintype.equivFin (C.1).vertexSet (Fintype.ofFinite _)
    refine (Fintype.sum_equiv eV (fun v ↦ Finsupp.single v.1.1.1.1 1)
      (fun u ↦ Finsupp.single ((pairingCompDiagram P C).arity u) 1) fun v ↦ ?_).symm
    have harity : (pairingCompDiagram P C).arity (eV v) = v.1.1.1.1 := by
      rw [ConcreteDiagram.arity_eq_card_incEdges, ← Fintype.card_coe]
      exact (Fintype.card_congr (halfEdgeSlotEquivCompInc P C v)).symm.trans (Fintype.card_fin _)
    rw [harity]
  simp_rw [hcomp]
  rw [← Fintype.sum_sigma (f := fun p : Σ C : (pairingGraph P).ConnectedComponent,
      (C.1).vertexSet ↦ Finsupp.single p.2.1.1.1.1 1),
    Fintype.sum_equiv ((sigmaCompVertexEquiv (pairingGraph_vertexSet P)).trans
      (activePreVertexEquiv hβ)) (fun p ↦ Finsupp.single p.2.1.1.1.1 1)
      (fun w : PreVertex β ↦ Finsupp.single w.1.1 1) (fun _ ↦ by simp [sigmaCompVertexEquiv])]
  ext k
  change (Finsupp.applyAddHom k) (∑ w : PreVertex β, Finsupp.single w.1.1 1) = β k
  rw [map_sum, Fintype.sum_sigma]
  simp only [Finsupp.applyAddHom_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ β.support
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hjk ↦ by simp [show j.1 ≠ k from
      fun h ↦ hjk (Subtype.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ k from fun h ↦ hk (h ▸ j.2)]

/-- Pairing multiplicity `N(F)` of a Feynman diagram forest `F`: number of loopless half-edge
pairings on `PreHalfEdge (forestTotalMultiIndex F)` whose induced forest equals `F`. -/
noncomputable def forestPairingCount (F : DiagramForest) : ℕ :=
  let _ : DecidablePred (fun P : LooplessPairing (forestTotalMultiIndex F) ↦
    pairingToForest P = F) := Classical.decPred _
  Fintype.card { P : LooplessPairing (forestTotalMultiIndex F) // pairingToForest P = F }

/-- Unfolding lemma for `forestPairingCount` via `Finset.univ.filter`. -/
theorem forestPairingCount_eq_card_filter (F : DiagramForest)
    [dp : DecidablePred (fun P : LooplessPairing (forestTotalMultiIndex F) ↦
      pairingToForest P = F)] :
    forestPairingCount F =
      (Finset.univ.filter fun P : LooplessPairing (forestTotalMultiIndex F) ↦
        pairingToForest P = F).card := by
  dsimp only [forestPairingCount]
  exact (@Fintype.card_congr _ _
    (@Subtype.fintype _ _ (Classical.decPred _) _) (@Subtype.fintype _ _ dp _)
    (Equiv.refl _)).trans (Fintype.card_subtype _)

/-- Pairing multiplicity `N(\Gamma)` of a connected Feynman diagram `\Gamma`. -/
noncomputable def diagramPairingCount (Γ : FeynmanDiagram) : ℕ :=
  forestPairingCount (Finsupp.single Γ 1)

/-- Unfolding lemma for `diagramPairingCount`. -/
theorem diagramPairingCount_def (Γ : FeynmanDiagram) :
    diagramPairingCount Γ = forestPairingCount (Finsupp.single Γ 1) := by rfl

section ModelForestPairing

private abbrev ForestCopyIdx (F : DiagramForest) := Σ Γ : F.support, Fin (F Γ.1)

private noncomputable abbrev copyDiagram {F : DiagramForest} (c : ForestCopyIdx F) :
    ConcreteDiagram := c.1.1.out

private noncomputable def forestModelGraph (F : DiagramForest) :
    Graph (Σ c : ForestCopyIdx F, Fin (copyDiagram c).nv)
      (Σ c : ForestCopyIdx F, Fin (copyDiagram c).ne) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := ∃ (hx : x.1 = e.1) (hy : y.1 = e.1),
    (copyDiagram e.1).graph.IsLink e.2 (hx ▸ x.2) (hy ▸ y.2)
  isLink_symm _ _ := ⟨fun _ _ ⟨hx, hy, hl⟩ ↦ ⟨hy, hx, hl.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro ⟨c, e⟩ ⟨cx, x⟩ ⟨cy, y⟩ ⟨cx', x'⟩ ⟨cy', y'⟩ ⟨hx, hy, hl1⟩ ⟨hx', hy', hl2⟩
    dsimp only at hx hy hx' hy' hl1 hl2
    subst cx; subst cy; subst cx'; subst cy'
    exact (hl1.left_eq_or_eq hl2).imp (congrArg (Sigma.mk c)) (congrArg (Sigma.mk c))
  edge_mem_iff_exists_isLink := fun ⟨c, e⟩ ↦ by
    simp only [Set.mem_univ, true_iff]
    obtain ⟨u, w, _, hl⟩ := (copyDiagram c).exists_isLink e
    exact ⟨⟨c, u⟩, ⟨c, w⟩, rfl, rfl, hl⟩

private instance instLooplessForestModelGraph (F : DiagramForest) :
    (forestModelGraph F).Loopless where
  not_isLoopAt := fun ⟨c, e⟩ ⟨cx, x⟩ h ↦ by
    rw [← Graph.isLink_self_iff] at h
    rcases h with ⟨hx, hy, hl⟩
    dsimp only at hx hy hl
    subst cx
    have hhy : hy = rfl := Subsingleton.elim _ _
    rw [hhy] at hl
    exact (copyDiagram c).not_isLoopAt e x (Graph.isLink_self_iff.mp hl)

private theorem forestModelGraph_exists_isLink (F : DiagramForest)
    (x : Σ c : ForestCopyIdx F, Fin (copyDiagram c).nv)
    (_ : x ∈ (forestModelGraph F).vertexSet) :
    ∃ e y, (forestModelGraph F).IsLink e x y := by
  have hpos : 0 < ((copyDiagram x.1).incEdges x.2).card := by
    rw [← ConcreteDiagram.arity_eq_card_incEdges]
    exact (copyDiagram x.1).one_le_arity x.2
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  obtain ⟨y, hl⟩ := ((copyDiagram x.1).mem_incEdges.mp he)
  exact ⟨⟨x.1, e⟩, ⟨x.1, y⟩, rfl, rfl, hl⟩

private theorem forestModelGraph_reachable_iff (F : DiagramForest)
    (x y : Σ c : ForestCopyIdx F, Fin (copyDiagram c).nv) :
    (forestModelGraph F).Reachable x y ↔ x.1 = y.1 := by
  constructor
  · intro hr
    rw [Graph.reachable_def] at hr
    obtain ⟨_, ⟨p⟩⟩ := hr
    induction p with
    | nil => rfl
    | @cons u v w e hl _ ih =>
      have hrm : v ∈ (forestModelGraph F).vertexSet := hl.right_mem
      obtain ⟨hu, hv, _⟩ := hl
      exact (hu.trans hv.symm).trans (ih hrm)
  · rintro hxy
    rcases x with ⟨c, u⟩
    rcases y with ⟨cy, w⟩
    dsimp at hxy
    subst hxy
    have hr := (copyDiagram c).connected.reachable
      ((copyDiagram c).mem_vertexSet u) ((copyDiagram c).mem_vertexSet w)
    rw [Graph.reachable_def] at hr
    obtain ⟨_, ⟨p⟩⟩ := hr
    induction p with
    | @nil a => exact Graph.Reachable.refl trivial
    | @cons a b z e hl _ ih =>
      have hl' : (forestModelGraph F).IsLink ⟨c, e⟩ ⟨c, a⟩ ⟨c, b⟩ := ⟨rfl, rfl, hl⟩
      exact hl'.reachable.trans (ih hl.right_mem)

private theorem forestModelGraph_mem_vertexSet {F : DiagramForest}
    (x : Σ c : ForestCopyIdx F, Fin (copyDiagram c).nv) :
    x ∈ (forestModelGraph F).vertexSet := Set.mem_univ x

private theorem forestModelGraph_mem_edgeSet {F : DiagramForest}
    (e : Σ c : ForestCopyIdx F, Fin (copyDiagram c).ne) :
    e ∈ (forestModelGraph F).edgeSet := Set.mem_univ e

private noncomputable def forestCopyEquivComp (F : DiagramForest) :
    ForestCopyIdx F ≃ (forestModelGraph F).ConnectedComponent where
  toFun c := (forestModelGraph F).connectedComponentOf
    ⟨c, ⟨0, Nat.lt_of_lt_of_le (by omega) (copyDiagram c).two_le_nv⟩⟩
    (forestModelGraph_mem_vertexSet _)
  invFun C := (Classical.choose C.property.nonempty).1
  left_inv c := by
    have hx := Classical.choose_spec
      ((forestModelGraph F).connectedComponentOf
        ⟨c, ⟨0, Nat.lt_of_lt_of_le (by omega) (copyDiagram c).two_le_nv⟩⟩
        (forestModelGraph_mem_vertexSet _)).property.nonempty
    exact ((forestModelGraph_reachable_iff F _ _).mp
      ((Graph.mem_vertexSet_connectedComponentOf_iff _).mp hx)).symm
  right_inv C := by
    set x := Classical.choose C.property.nonempty
    have hx : x ∈ (C.1).vertexSet := Classical.choose_spec C.property.nonempty
    have hmem : ⟨x.1, ⟨0, Nat.lt_of_lt_of_le (by omega) (copyDiagram x.1).two_le_nv⟩⟩ ∈
        (C.1).vertexSet := by
      rw [Graph.ConnectedComponent.eq_connectedComponentOf hx,
        Graph.mem_vertexSet_connectedComponentOf_iff]
      exact (forestModelGraph_reachable_iff F x _).mpr rfl
    exact (Graph.ConnectedComponent.eq_connectedComponentOf hmem).symm

private theorem vacuumGraphToForest_forestModelGraph (F : DiagramForest) :
    vacuumGraphToForest (forestModelGraph F) (forestModelGraph_exists_isLink F) = F := by
  classical
  let _ : Fintype (forestModelGraph F).ConnectedComponent := Fintype.ofFinite _
  change ∑ C : (forestModelGraph F).ConnectedComponent,
    Finsupp.single (compFeynmanDiagram (forestModelGraph F) _ C) 1 = F
  have hcomp : ∀ c : ForestCopyIdx F,
      compFeynmanDiagram (forestModelGraph F) (forestModelGraph_exists_isLink F)
        (forestCopyEquivComp F c) = c.1.1 := fun c ↦ by
    rw [← c.1.1.out_eq]
    let C := forestCopyEquivComp F c
    have hmemV : ∀ p : Σ d : ForestCopyIdx F, Fin (copyDiagram d).nv,
        p ∈ (C.1).vertexSet ↔ p.1 = c := fun p ↦ by
      change p ∈ (((forestModelGraph F).connectedComponentOf _ _).1).vertexSet ↔ p.1 = c
      rw [Graph.mem_vertexSet_connectedComponentOf_iff, forestModelGraph_reachable_iff, eq_comm]
    have hmemE : ∀ q : Σ d : ForestCopyIdx F, Fin (copyDiagram d).ne,
        q ∈ (C.1).edgeSet ↔ q.1 = c := fun ⟨d, e⟩ ↦ by
      constructor
      · intro heC
        obtain ⟨x, _, hcl⟩ := (C.1).exists_isLink_of_mem_edgeSet heC
        obtain ⟨⟨hx, _, _⟩, hxC, _⟩ := (comp_isLink_iff C ⟨d, e⟩ x _).mp hcl
        exact hx.symm.trans ((hmemV x).mp hxC)
      · rintro rfl
        obtain ⟨u, w, _, hl⟩ := (copyDiagram d).exists_isLink e
        exact (comp_mem_edgeSet_of_isLink_left C (y := ⟨d, w⟩) ⟨rfl, rfl, hl⟩
          ((hmemV ⟨d, u⟩).mpr rfl)).2
    have hiso : Graph.Iso (copyDiagram c).graph C.1 :=
      { vertexEquiv :=
          { toFun := fun v ↦ ⟨⟨c, v.1⟩, (hmemV ⟨c, v.1⟩).mpr rfl⟩
            invFun := fun ⟨p, hp⟩ ↦ ⟨(hmemV p).mp hp ▸ p.2, (copyDiagram c).mem_vertexSet _⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun ⟨⟨d, v⟩, hp⟩ ↦ by cases (hmemV ⟨d, v⟩).mp hp; rfl }
        edgeEquiv :=
          { toFun := fun e ↦ ⟨⟨c, e.1⟩, (hmemE ⟨c, e.1⟩).mpr rfl⟩
            invFun := fun ⟨q, hq⟩ ↦ ⟨(hmemE q).mp hq ▸ q.2, (copyDiagram c).mem_edgeSet _⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun ⟨⟨d, e⟩, hq⟩ ↦ by cases (hmemE ⟨d, e⟩).mp hq; rfl }
        map_isLink_iff := fun e x y ↦ by
          change (C.1).IsLink ⟨c, e.1⟩ ⟨c, x.1⟩ ⟨c, y.1⟩ ↔
            (copyDiagram c).graph.IsLink e.1 x.1 y.1
          rw [comp_isLink_iff]
          simp only [(hmemV ⟨c, x.1⟩).mpr rfl, (hmemV ⟨c, y.1⟩).mpr rfl, and_true]
          exact ⟨fun ⟨_, _, hl⟩ ↦ hl, fun hl ↦ ⟨rfl, rfl, hl⟩⟩ }
    exact ConcreteDiagram.toFeynmanDiagram_eq_iff.mpr
      ⟨(compConcreteDiagramIso _ _ C).symm.trans hiso.symm⟩
  rw [← Fintype.sum_equiv (forestCopyEquivComp F) (fun c ↦ Finsupp.single c.1.1 1) _
    fun c ↦ by rw [hcomp], Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_coe_sort F.support (fun Δ ↦ F Δ • Finsupp.single Δ 1)]
  ext Γ
  change (Finsupp.applyAddHom Γ) (∑ Δ ∈ F.support, F Δ • Finsupp.single Δ 1) = F Γ
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero]
  by_cases hΓ : Γ ∈ F.support
  · rw [Finset.sum_eq_single Γ (fun Δ _ hne ↦ by simp [hne]) (fun h ↦ absurd hΓ h)]; simp
  · rw [Finsupp.notMem_support_iff.mp hΓ]
    exact Finset.sum_eq_zero fun Δ hΔ ↦ by simp [show Δ ≠ Γ from fun h ↦ hΓ (h ▸ hΔ)]

/-- Every diagram forest `F` arises as `pairingToForest P` for some loopless half-edge pairing `P`
on `forestTotalMultiIndex F`. -/
theorem exists_looplessPairing_of_forest (F : DiagramForest) :
    ∃ P : LooplessPairing (forestTotalMultiIndex F), pairingToForest P = F := by
  classical
  let V := Σ c : ForestCopyIdx F, Fin (copyDiagram c).nv
  let E := Σ c : ForestCopyIdx F, Fin (copyDiagram c).ne
  let arity : V → ℕ := fun p ↦ (copyDiagram p.1).arity p.2
  have hsum : (∑ p : V, Finsupp.single (arity p) 1) = forestTotalMultiIndex F := by
    rw [Fintype.sum_sigma]
    have hcopy : ∀ c : ForestCopyIdx F,
        (∑ v : Fin (copyDiagram c).nv, Finsupp.single (arity ⟨c, v⟩) 1) =
          (countingMap c.1.1).1 := fun c ↦ by
      rw [← ConcreteDiagram.countingMapRaw_def, ← countingMapRaw_mk, c.1.1.out_eq,
        countingMap_val]
    simp_rw [hcopy]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_coe_sort F.support (fun Δ ↦ F Δ • (countingMap Δ).1),
      forestTotalMultiIndex_def, Finsupp.sum]
  let eV : V ≃ PreVertex (forestTotalMultiIndex F) :=
    (equivPreVertexOfArity arity).trans (preVertexCongr hsum)
  have heV_arity : ∀ p : V, (eV p).1.1 = arity p := fun p ↦ by simp [eV, preVertexCongr_arity]
  let H := Σ p : V, (copyDiagram p.1).incEdges p.2
  let eH : H ≃ PreHalfEdge (forestTotalMultiIndex F) :=
    Equiv.sigmaCongr eV fun p ↦ Fintype.equivFinOfCardEq <| by
      rw [Fintype.card_coe, ← ConcreteDiagram.arity_eq_card_incEdges, heV_arity p]
  have heH_fst : ∀ h : H, (eH h).1 = eV h.1 := fun _ ↦ rfl
  let edgeOf : H → E := fun h ↦ ⟨h.1.1, h.2.1⟩
  let blockH : E → Finset H := fun e ↦ Finset.univ.filter (fun h ↦ edgeOf h = e)
  have hblock_eq : ∀ (c : ForestCopyIdx F) (e : Fin (copyDiagram c).ne)
      {u w : Fin (copyDiagram c).nv} (hl : (copyDiagram c).graph.IsLink e u w),
      blockH ⟨c, e⟩ =
        {⟨⟨c, u⟩, ⟨e, (copyDiagram c).mem_incEdges.mpr hl.inc_left⟩⟩,
         ⟨⟨c, w⟩, ⟨e, (copyDiagram c).mem_incEdges.mpr hl.inc_right⟩⟩} := by
    intro c e u w hl
    ext ⟨⟨d, v⟩, ⟨f, hf⟩⟩
    simp only [blockH, edgeOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro heq
      rcases congrArg Sigma.fst heq with rfl
      have hfe : f = e := by cases heq; rfl
      subst hfe
      rcases ((copyDiagram d).mem_incEdges.mp hf).eq_or_eq_of_isLink hl with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h) <;> cases h <;> rfl
  have hpairH : ∀ e : E, ∃ a b : H, a ≠ b ∧ a.1 ≠ b.1 ∧ blockH e = {a, b} := fun ⟨c, e⟩ ↦ by
    obtain ⟨u, w, huw, hl⟩ := (copyDiagram c).exists_isLink e
    let a : H := ⟨⟨c, u⟩, ⟨e, (copyDiagram c).mem_incEdges.mpr hl.inc_left⟩⟩
    let b : H := ⟨⟨c, w⟩, ⟨e, (copyDiagram c).mem_incEdges.mpr hl.inc_right⟩⟩
    have hab_v : a.1 ≠ b.1 := fun h ↦ huw (by cases h; rfl)
    exact ⟨a, b, fun h ↦ hab_v (congrArg Sigma.fst h), hab_v, hblock_eq c e hl⟩
  let PH : Finpartition (Finset.univ : Finset H) :=
    Finpartition.ofExistsUnique (Finset.univ.image blockH) (fun _ _ ↦ Finset.subset_univ _)
      (fun h _ ↦ ⟨blockH (edgeOf h),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [blockH]⟩,
        fun t ⟨ht, hht⟩ ↦ by
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
          rw [(Finset.mem_filter.mp hht).2]⟩)
      (fun hemp ↦ by
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp hemp
        obtain ⟨a, b, _, _, hab⟩ := hpairH e
        exact Finset.insert_ne_empty a {b} (hab ▸ he))
  let P : LooplessPairing (forestTotalMultiIndex F) :=
    ⟨mapUnivFinpartition eH PH, by
      refine ⟨Finpartition.isPairing_iff.mpr fun C hC ↦ ?_, fun C hC x hx y hy hxy ↦ ?_⟩
      · rw [mapUnivFinpartition_parts] at hC
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨a, b, hab, _, hBe⟩ := hpairH e
        rw [Finset.card_image_of_injective _ eH.injective, hBe, Finset.card_pair hab]
      · rw [mapUnivFinpartition_parts] at hC
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨a, b, _, habv, hBe⟩ := hpairH e
        obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
        have hne : x₀ ≠ y₀ := fun h ↦ hxy (congrArg eH h)
        rw [heH_fst, heH_fst]
        intro hv
        have hv₀ : x₀.1 = y₀.1 := eV.injective hv
        rw [hBe, Finset.mem_insert, Finset.mem_singleton] at hx₀ hy₀
        rcases hx₀ with rfl | rfl <;> rcases hy₀ with rfl | rfl
        · exact hne rfl
        · exact habv hv₀
        · exact habv hv₀.symm
        · exact hne rfl⟩
  have hblock_inj : Function.Injective (fun e : E ↦ (blockH e).image eH) := by
    intro e₁ e₂ h12
    dsimp only at h12
    obtain ⟨a, _, _, _, ha⟩ := hpairH e₁
    have hmem : eH a ∈ (blockH e₂).image eH := by rw [← h12, ha]; simp
    obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp hmem
    rcases eH.injective hza with rfl
    have hza1 : z ∈ blockH e₁ := by rw [ha]; simp
    exact ((Finset.mem_filter.mp hza1).2).symm.trans (Finset.mem_filter.mp hz).2
  let isoG : Graph.Iso (forestModelGraph F) (pairingGraph P) :=
    { vertexEquiv :=
        { toFun := fun ⟨p, _⟩ ↦
            ⟨⟨eV p, PreVertex.one_le_arity_of_apply_zero (forestTotalMultiIndex_apply_zero F) _⟩,
              (pairingGraph_vertexSet P).symm ▸ Set.mem_univ _⟩
          invFun := fun ⟨v, _⟩ ↦ ⟨eV.symm v.1, forestModelGraph_mem_vertexSet _⟩
          left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (eV.symm_apply_apply p)
          right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Subtype.ext (eV.apply_symm_apply v.1)) }
      edgeEquiv :=
        { toFun := fun ⟨e, _⟩ ↦
            ⟨⟨(blockH e).image eH, by
              change _ ∈ (mapUnivFinpartition eH PH).parts
              rw [mapUnivFinpartition_parts]
              exact Finset.mem_image.mpr
                ⟨blockH e, Finset.mem_image_of_mem _ (Finset.mem_univ e), rfl⟩⟩,
              (pairingGraph_edgeSet P).symm ▸ Set.mem_univ _⟩
          invFun := fun ⟨C, _⟩ ↦
            ⟨Classical.choose (by
              let Cval : Finset (PreHalfEdge (forestTotalMultiIndex F)) := C.1
              have hC : Cval ∈ (mapUnivFinpartition eH PH).parts := C.2
              rw [mapUnivFinpartition_parts] at hC
              obtain ⟨B, hB, hBC⟩ := Finset.mem_image.mp hC
              obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hB
              exact ⟨e, hBC⟩ : ∃ e : E, (blockH e).image eH = C.1),
              forestModelGraph_mem_edgeSet _⟩
          left_inv := fun ⟨e, _⟩ ↦ Subtype.ext <| hblock_inj <|
            Classical.choose_spec
              (α := E) (p := fun e' ↦ (blockH e').image eH = (blockH e).image eH) ⟨e, rfl⟩
          right_inv := fun ⟨C, _⟩ ↦ by
            apply Subtype.ext; apply Subtype.ext
            exact Classical.choose_spec (α := E) (p := fun e' ↦ (blockH e').image eH = C.1) _ }
      map_isLink_iff := fun ⟨⟨c, e⟩, _⟩ ⟨⟨cp, up⟩, _⟩ ⟨⟨cq, uq⟩, _⟩ ↦ by
        rw [pairingGraph_isLink_iff]
        simp only [Equiv.coe_fn_mk]
        obtain ⟨u, w, _, hl⟩ := (copyDiagram c).exists_isLink e
        let a : H := ⟨⟨c, u⟩, ⟨e, (copyDiagram c).mem_incEdges.mpr hl.inc_left⟩⟩
        let b : H := ⟨⟨c, w⟩, ⟨e, (copyDiagram c).mem_incEdges.mpr hl.inc_right⟩⟩
        rw [hblock_eq c e hl]
        constructor
        · rintro ⟨hne, ⟨x, hx, hxp⟩, ⟨y, hy, hyq⟩⟩
          have hpq : (⟨cp, up⟩ : V) ≠ ⟨cq, uq⟩ := fun h ↦ hne (Subtype.ext (congrArg eV h))
          obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
          have hxp' : x₀.1 = ⟨cp, up⟩ := eV.injective hxp
          have hyq' : y₀.1 = ⟨cq, uq⟩ := eV.injective hyq
          rw [Finset.mem_insert, Finset.mem_singleton] at hx₀ hy₀
          rcases hx₀ with rfl | rfl <;> rcases hy₀ with rfl | rfl
          · exact absurd (hxp'.symm.trans hyq') hpq
          · cases hxp'; cases hyq'; exact ⟨rfl, rfl, hl⟩
          · cases hxp'; cases hyq'; exact ⟨rfl, rfl, hl.symm⟩
          · exact absurd (hxp'.symm.trans hyq') hpq
        · rintro ⟨hp, hq, hlpq⟩
          dsimp only at hp hq hlpq
          subst cp; subst cq
          have hpq : (⟨c, up⟩ : V) ≠ ⟨c, uq⟩ :=
            fun h ↦ (copyDiagram c).ne_of_isLink hlpq (by cases h; rfl)
          refine ⟨fun h ↦ hpq (eV.injective (congrArg Subtype.val h)), ?_, ?_⟩
          · rcases hlpq.left_eq_or_eq hl with hp | hp
            · refine ⟨eH a, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), ?_⟩
              rw [heH_fst]; exact congrArg eV (Sigma.ext rfl (by simpa using hp.symm))
            · refine ⟨eH b, Finset.mem_image_of_mem _
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
              rw [heH_fst]; exact congrArg eV (Sigma.ext rfl (by simpa using hp.symm))
          · rcases hlpq.symm.left_eq_or_eq hl with hq | hq
            · refine ⟨eH a, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), ?_⟩
              rw [heH_fst]; exact congrArg eV (Sigma.ext rfl (by simpa using hq.symm))
            · refine ⟨eH b, Finset.mem_image_of_mem _
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
              rw [heH_fst]; exact congrArg eV (Sigma.ext rfl (by simpa using hq.symm)) }
  have _ : (pairingGraph P).Loopless := instLooplessPairingGraph P
  refine ⟨P, ?_⟩
  have hEq := (nonempty_iso_iff_vacuumGraphToForest_eq
    (G₁ := forestModelGraph F) (G₂ := pairingGraph P)
    rfl rfl (pairingGraph_vertexSet P) (pairingGraph_edgeSet P)
    (forestModelGraph_exists_isLink F) (fun v _ ↦ pairingGraph_exists_isLink P v)).mp ⟨isoG⟩
  exact hEq.symm.trans (vacuumGraphToForest_forestModelGraph F)

end ModelForestPairing

/-- Every diagram forest has at least one realizing half-edge pairing (`N(F) > 0`). -/
theorem forestPairingCount_pos (F : DiagramForest) : 0 < forestPairingCount F := by
  obtain ⟨P, hP⟩ := exists_looplessPairing_of_forest F
  dsimp only [forestPairingCount]
  let _ : DecidablePred (fun Q : LooplessPairing (forestTotalMultiIndex F) ↦
    pairingToForest Q = F) := Classical.decPred _
  exact Fintype.card_pos_iff.mpr ⟨⟨P, hP⟩⟩

/-- Every connected Feynman diagram has at least one realizing half-edge pairing (`N(\Gamma) > 0`).
-/
theorem diagramPairingCount_pos (Γ : FeynmanDiagram) : 0 < diagramPairingCount Γ :=
  forestPairingCount_pos (Finsupp.single Γ 1)

/-- Two loopless pairings on `\beta` lie in the same `PreIsoGroup \beta`-orbit if and only if they
induce the same diagram forest. -/
theorem orbit_looplessPairing_iff {β : RawMultiIndex} (P Q : LooplessPairing β) :
    Q ∈ MulAction.orbit (PreIsoGroup β) P ↔ pairingToForest Q = pairingToForest P := by
  rw [← nonempty_pairingGraphIso_iff_mem_orbit, eq_comm, pairingToForest_eq_iff_nonempty_iso]

/-- Orbit-Stabilizer identity for diagram forests:
`S_\mathbf{M}(\text{total}(F)) = N(F) \cdot S_\mathbf{F}(F)`. -/
theorem rawSymmFactorM_forestTotalMultiIndex (F : DiagramForest) :
    rawSymmFactorM (forestTotalMultiIndex F) = forestPairingCount F * forestSymmFactorF F := by
  classical
  set β := forestTotalMultiIndex F
  obtain ⟨P, hP⟩ := exists_looplessPairing_of_forest F
  have hβ : β 0 = 0 := forestTotalMultiIndex_apply_zero F
  let ftAut : Fintype (Graph.Iso (pairingGraph P) (pairingGraph P)) := Fintype.ofFinite _
  have hOS : Fintype.card (MulAction.orbit (PreIsoGroup β) P) *
      Fintype.card (MulAction.stabilizer (PreIsoGroup β) P) = Fintype.card (PreIsoGroup β) :=
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group (PreIsoGroup β) P
  have horbit : Fintype.card (MulAction.orbit (PreIsoGroup β) P) = forestPairingCount F := by
    dsimp only [forestPairingCount]
    let _ : DecidablePred (fun Q : LooplessPairing β ↦ pairingToForest Q = F) :=
      Classical.decPred _
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight fun Q ↦ by rw [orbit_looplessPairing_iff, hP])
  have hstab : Fintype.card (MulAction.stabilizer (PreIsoGroup β) P) = forestSymmFactorF F := by
    rw [Fintype.card_congr (stabilizer_looplessPairing_equiv_aut hβ P),
      card_graphAut_eq_forestSymmFactorF (pairingGraph P)
        (pairingGraph_vertexSet P) (pairingGraph_edgeSet P)
        (fun v _ ↦ pairingGraph_exists_isLink P v)]
    change forestSymmFactorF (pairingToForest P) = forestSymmFactorF F
    rw [hP]
  rw [← card_preIsoGroup β, ← hOS, horbit, hstab]

/-- Orbit-Stabilizer identity for connected Feynman diagrams:
`S_\mathbf{M}(\Phi(\Gamma)) = N(\Gamma) \cdot S_\mathbf{F}(\Gamma)`. -/
theorem prop_Sta_Orb (Γ : FeynmanDiagram) :
    symmFactorM (countingMap Γ) = diagramPairingCount Γ * symmFactorF Γ := by
  have h := rawSymmFactorM_forestTotalMultiIndex (Finsupp.single Γ 1)
  rw [forestTotalMultiIndex_single, one_smul, ← symmFactorM_def, forestSymmFactorF_single_one,
    ← diagramPairingCount_def] at h
  exact h

/-- Pairing-multiplicity ratio identity `(S_\mathbf{M}(\beta) : \mathbb{R}) / S_\mathbf{F}(\Gamma) =
N(\Gamma)` when `\Phi(\Gamma) = \beta`. -/
theorem symmFactorM_div_symmFactorF_eq_diagramPairingCount {β : MultiIndex} {Γ : FeynmanDiagram}
    (hΓ : countingMap Γ = β) :
    (symmFactorM β : ℝ) / (symmFactorF Γ : ℝ) = (diagramPairingCount Γ : ℝ) := by
  subst hΓ
  have hpos : (symmFactorF Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (symmFactorF_pos Γ).ne'
  rw [div_eq_iff hpos, ← Nat.cast_mul, prop_Sta_Orb Γ]

/-- Entry of `mapP \beta` at `\Gamma` in terms of `diagramPairingCount \Gamma`. -/
theorem mapP_apply_eq_diagramPairingCount (β : MultiIndex) (Γ : FeynmanDiagram) :
    mapP β Γ = if countingMap Γ = β then (diagramPairingCount Γ : ℝ) else 0 := by
  rw [mapP_apply]
  split_ifs with h
  · exact symmFactorM_div_symmFactorF_eq_diagramPairingCount h
  · rfl

/-- Pairing-count expansion of `\mathcal{P}` on a basis multi-index:
`\mathcal{P}(z^\beta) = \sum_{\Phi(\Gamma) = z^\beta} N(\Gamma) \Gamma`. -/
theorem mapP_eq_sum_diagramPairingCount (β : MultiIndex) :
    mapP β = ∑ Γ ∈ fiberFinset β, (diagramPairingCount Γ : ℝ) • Finsupp.single Γ 1 := by
  classical
  ext Δ
  rw [mapP_apply_eq_diagramPairingCount]
  change _ = (Finsupp.applyAddHom Δ)
    (∑ Γ ∈ fiberFinset β, (diagramPairingCount Γ : ℝ) • Finsupp.single Γ 1)
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero]
  split_ifs with hΔ
  · rw [Finset.sum_eq_single Δ (fun Γ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      (fun h ↦ absurd (mem_fiberFinset.mpr hΔ) h)]
    simp
  · symm
    exact Finset.sum_eq_zero fun Γ hΓ ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (hΔ (h ▸ mem_fiberFinset.mp hΓ))

/-- Pairing-count expansion of the algebra homomorphism `mapPAlg` on generators:
`\mathcal{P}(z^\beta) = \sum_{\Phi(\Gamma) = z^\beta} N(\Gamma) X_\Gamma`. -/
theorem mapPAlg_X_eq_sum_diagramPairingCount (β : MultiIndex) :
    mapPAlg (MvPolynomial.X β) =
      ∑ Γ ∈ fiberFinset β, (diagramPairingCount Γ : ℝ) • MvPolynomial.X Γ := by
  rw [mapPAlg_X]
  refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
  rw [symmFactorM_div_symmFactorF_eq_diagramPairingCount (mem_fiberFinset.mp hΓ)]

/-- Sunset diagram pairing multiplicity: `N(\FGIII) = 6`. -/
@[simp]
theorem diagramPairingCount_fgIII : diagramPairingCount fgIII = 6 := by
  have h := prop_Sta_Orb fgIII
  rw [symmFactorM_fgIII, symmFactorF_fgIII] at h
  omega

/-- Explicit Orbit-Stabilizer verification `N(\FGIII) \cdot S_\mathbf{F}(\FGIII) = 72`. -/
theorem diagramPairingCount_mul_symmFactorF_fgIII :
    diagramPairingCount fgIII * symmFactorF fgIII = 72 := by
  rw [diagramPairingCount_fgIII, symmFactorF_fgIII]

end

end Papers.arxiv_2501_08151
