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

public import Papers.arxiv_2501_08151.MultiIndexHopf

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Note 5 Counterexample: Character-Composition Order (`multi_indices_QFT.tex:2971–2975`)

Constructs the concrete `Φ^4_3` (`d = 3, \ell = -1`) 3-vertex 7-edge Feynman diagram
`erratum5Diagram` with edge multiplicities `(3, 2, 2)` (`erratum5MultiIndex` = `z_5^2 z_4`) and
refutes the literal forward composition order `M_f \circ M_g = M_{f \star^- g}` displayed at
`multi_indices_QFT.tex:2975` (`arXiv:2501.08151v3`) for both `DiagramChar 3 (-1)`
(`renormMapF_comp_ne_mul`, `exists_renormMapF_comp_ne_mul`) and `MultiIndexChar 3 (-1)`
(`renormMapM_comp_ne_mul`, `exists_renormMapM_comp_ne_mul`), complementing the true left-comodule
anti-homomorphism law `M_g \circ M_f = M_{f \star^- g}` (`renormMapF_mul`, `renormMapM_mul`).

## Main declarations

- `erratum5DiagramConcrete`, `erratum5Diagram`, `erratum5Banana4`, `erratum5MultiIndex`:
  concrete 3-vertex 7-edge diagram (`z_5^2 z_4`) and 4-edge 2-vertex banana `\FGIV` (`z_4^2`).
- `deltaF_erratum5Diagram`: proves `\Delta_\mathbf{F}(erratum5Diagram) = \FGIII \otimes \FGIV` in
  `Φ^4_3`.
- `erratum5CharF₁`, `erratum5CharF₂`, `renormMapF_comp_ne_mul`, `exists_renormMapF_comp_ne_mul`:
  diagram-character counterexample on `\mathcal{G}_\mathbf{F}^-`.
- `erratum5CharM₁`, `erratum5CharM₂`, `renormMapM_comp_ne_mul`, `exists_renormMapM_comp_ne_mul`:
  multi-index character counterexample on `\mathcal{G}_\mathbf{M}^-`.

## Formalization Notes

See `Papers/arxiv_2501_08151/README.md` (`## Formalization Notes`, Note 5).
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

private theorem iso_of_nv_two_local {G₁ G₂ : ConcreteDiagram}
    (h1v : G₁.nv = 2) (h2v : G₂.nv = 2) (he : G₁.ne = G₂.ne) :
    Nonempty (DiagramIso G₁ G₂) := by
  have hl : ∀ {G : ConcreteDiagram}, G.nv = 2 →
      ∀ (e : Fin G.ne) (u v : Fin G.nv), G.graph.IsLink e u v ↔ u ≠ v := by
    intro G hnv e u v
    refine ⟨G.ne_of_isLink, fun huv ↦ ?_⟩
    obtain ⟨a, b, hab, hlink⟩ := G.exists_isLink e
    have hpair : ({a, b} : Finset (Fin G.nv)) = Finset.univ :=
      Finset.eq_univ_of_card {a, b} (by rw [Finset.card_pair hab, Fintype.card_fin, hnv])
    have hua : u ∈ ({a, b} : Finset (Fin G.nv)) := hpair ▸ Finset.mem_univ u
    have hva : v ∈ ({a, b} : Finset (Fin G.nv)) := hpair ▸ Finset.mem_univ v
    have ha : u = a ∨ u = b := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hua
    have hb : v = a ∨ v = b := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hva
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl huv | exact hlink | exact hlink.symm
  refine ⟨DiagramIso.mkFin (finCongr (h1v.trans h2v.symm)) (finCongr he) fun e x y ↦ ?_⟩
  rw [hl h1v, hl h2v]
  simp

private def e5EndA (e : Fin 7) : Fin 3 := if e.1 < 5 then 0 else 1

private def e5EndB (e : Fin 7) : Fin 3 := if e.1 < 3 then 1 else 2

private def e5Graph : Graph (Fin 3) (Fin 7) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u w := (u = e5EndA e ∧ w = e5EndB e) ∨ (u = e5EndB e ∧ w = e5EndA e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨e5EndA e, e5EndB e, Or.inl ⟨rfl, rfl⟩⟩

private def e5Concrete : ConcreteDiagram where
  nv := 3
  ne := 7
  graph := e5Graph
  vertexSet_eq := rfl
  edgeSet_eq := rfl
  loopless := ⟨fun e x hx ↦ by
    have hne : e5EndA e ≠ e5EndB e := by fin_cases e <;> decide
    rw [← Graph.isLink_self_iff] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)⟩
  connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, trivial⟩, fun a b _ _ ↦ ?_⟩
    have h01 : e5Graph.IsLink 0 0 1 := Or.inl ⟨rfl, rfl⟩
    have h02 : e5Graph.IsLink 3 0 2 := Or.inl ⟨rfl, rfl⟩
    have r01 := h01.reachable
    have r02 := h02.reachable
    have r12 := r01.symm.trans r02
    fin_cases a <;> fin_cases b <;> first
      | exact Graph.Reachable.refl trivial | exact r01 | exact r02
      | exact r01.symm | exact r12 | exact r02.symm | exact r12.symm
  ne_pos := by omega

private theorem e5Concrete_nv : e5Concrete.nv = 3 := by rfl

private theorem e5Concrete_ne : e5Concrete.ne = 7 := by rfl

private def e5VEquiv : Fin e5Concrete.nv ≃ Fin 3 := finCongr e5Concrete_nv

private def e5EEquiv : Fin e5Concrete.ne ≃ Fin 7 := finCongr e5Concrete_ne

private theorem e5Concrete_isLink (k : Fin 7) :
    e5Concrete.graph.IsLink (e5EEquiv.symm k) (e5VEquiv.symm (e5EndA k))
      (e5VEquiv.symm (e5EndB k)) :=
  Or.inl ⟨rfl, rfl⟩

public section

/-- Concrete 3-vertex 7-edge diagram with vertex arities `(5, 5, 4)` (`z_5^2 z_4`) and edge
multiplicities `(3, 2, 2)`, used for the Note 5 counterexample (`multi_indices_QFT.tex:2975`). -/
def erratum5DiagramConcrete : ConcreteDiagram := e5Concrete

/-- Isomorphism class of `erratum5DiagramConcrete` (`\Phi(\cdot) = z_5^2 z_4`). -/
def erratum5Diagram : FeynmanDiagram := erratum5DiagramConcrete.toFeynmanDiagram

/-- Isomorphism class of the 4-edge 2-vertex banana diagram `\FGIV` (`z_4^2`). -/
def erratum5Banana4 : FeynmanDiagram := (concreteBanana 4 (by omega)).toFeynmanDiagram

/-- Vertex count of `erratum5Diagram` is `3`. -/
@[simp]
theorem erratum5Diagram_numVertices : erratum5Diagram.numVertices = 3 := by
  rw [erratum5Diagram, erratum5DiagramConcrete, FeynmanDiagram.numVertices_mk]
  exact e5Concrete_nv

/-- Edge count of `erratum5Diagram` is `7`. -/
@[simp]
theorem erratum5Diagram_numEdges : erratum5Diagram.numEdges = 7 := by
  rw [erratum5Diagram, erratum5DiagramConcrete, FeynmanDiagram.numEdges_mk]
  exact e5Concrete_ne

/-- Vertex count of `\FGIII` is `2`. -/
@[simp]
theorem fgIII_numVertices_eq : fgIII.numVertices = 2 := by
  have h := multiNorm_countingMapRaw fgIII
  rw [countingMapRaw_fgIII, multiNorm_single] at h
  exact h.symm

/-- Edge count of `\FGIII` is `3`. -/
@[simp]
theorem fgIII_numEdges_eq : fgIII.numEdges = 3 := by
  have h := multiEdgeSum_countingMapRaw fgIII
  rw [countingMapRaw_fgIII, multiEdgeSum_single] at h
  omega

/-- Vertex count of `erratum5Banana4` is `2`. -/
@[simp]
theorem erratum5Banana4_numVertices_eq : erratum5Banana4.numVertices = 2 := by
  have h0 : erratum5Banana4 = (concreteBanana 4 (by omega)).toFeynmanDiagram := rfl
  have h := multiNorm_countingMapRaw erratum5Banana4
  rw [h0] at h
  rw [countingMapRaw_mk, concreteBanana_countingMapRaw, multiNorm_single] at h
  rw [h0, ← h]

/-- Edge count of `erratum5Banana4` is `4`. -/
@[simp]
theorem erratum5Banana4_numEdges_eq : erratum5Banana4.numEdges = 4 := by
  have h0 : erratum5Banana4 = (concreteBanana 4 (by omega)).toFeynmanDiagram := rfl
  have h := multiEdgeSum_countingMapRaw erratum5Banana4
  rw [h0] at h
  rw [countingMapRaw_mk, concreteBanana_countingMapRaw, multiEdgeSum_single] at h
  have hlen : (concreteBanana 4 (by omega)).toFeynmanDiagram.numEdges = 4 := by omega
  rw [h0, hlen]

/-- In `Φ^4_3` (`d = 3, \ell = -1`), `erratum5Diagram` has degree `-1 ≤ 0`. -/
theorem isNegDegDiagram_erratum5Diagram : IsNegDegDiagram 3 (-1) erratum5Diagram := by
  rw [isNegDegDiagram_iff, diagramDeg_def, erratum5Diagram_numEdges, erratum5Diagram_numVertices]
  norm_num

/-- In `Φ^4_3` (`d = 3, \ell = -1`), `\FGIII` (`z_3^2`) has degree `0 ≤ 0`. -/
theorem isNegDegDiagram_fgIII : IsNegDegDiagram 3 (-1) fgIII := by
  rw [isNegDegDiagram_iff, diagramDeg_def, fgIII_numEdges_eq, fgIII_numVertices_eq]
  norm_num

/-- In `Φ^4_3` (`d = 3, \ell = -1`), `erratum5Banana4` (`z_4^2`) has degree `-1 ≤ 0`. -/
theorem isNegDegDiagram_erratum5Banana4 : IsNegDegDiagram 3 (-1) erratum5Banana4 := by
  rw [isNegDegDiagram_iff, diagramDeg_def, erratum5Banana4_numEdges_eq,
    erratum5Banana4_numVertices_eq]
  norm_num

end

private theorem fgIII_ne_erratum5Banana4 : fgIII ≠ erratum5Banana4 := fun h ↦ by
  have he := congrArg FeynmanDiagram.numEdges h
  rw [fgIII_numEdges_eq, erratum5Banana4_numEdges_eq] at he
  omega

private theorem fgIII_ne_erratum5Diagram : fgIII ≠ erratum5Diagram := fun h ↦ by
  have hv := congrArg FeynmanDiagram.numVertices h
  rw [fgIII_numVertices_eq, erratum5Diagram_numVertices] at hv
  omega

private theorem erratum5Banana4_ne_erratum5Diagram : erratum5Banana4 ≠ erratum5Diagram := fun h ↦ by
  have hv := congrArg FeynmanDiagram.numVertices h
  rw [erratum5Banana4_numVertices_eq, erratum5Diagram_numVertices] at hv
  omega

private def e5Block : Finset (Fin e5Concrete.nv) := {e5VEquiv.symm 0, e5VEquiv.symm 1}

private theorem mem_e5Block_iff (x : Fin e5Concrete.nv) :
    x ∈ e5Block ↔ e5VEquiv x = 0 ∨ e5VEquiv x = 1 := by
  simp only [e5Block, Finset.mem_insert, Finset.mem_singleton, ← e5VEquiv.eq_symm_apply]

private theorem e5Block_card : e5Block.card = 2 :=
  Finset.card_pair (e5VEquiv.symm.injective.ne (by decide))

private theorem e5Block_valid : IsConnectedVertexBlock e5Concrete e5Block := by
  rw [isConnectedVertexBlock_iff]
  refine ⟨by rw [e5Block_card], ?_⟩
  rw [Graph.connected_iff_forall_reachable]
  have hv0 : e5VEquiv.symm 0 ∈ e5Block := (mem_e5Block_iff _).mpr (Or.inl (by simp))
  have hv1 : e5VEquiv.symm 1 ∈ e5Block := (mem_e5Block_iff _).mpr (Or.inr (by simp))
  have h01 : (e5Concrete.graph.induce (e5Block : Set (Fin e5Concrete.nv))).IsLink
      (e5EEquiv.symm 0) (e5VEquiv.symm 0) (e5VEquiv.symm 1) :=
    ⟨e5Concrete_isLink 0, hv0, hv1⟩
  have hr : ∀ x : Fin e5Concrete.nv, x ∈ (e5Block : Set (Fin e5Concrete.nv)) →
      (e5Concrete.graph.induce (e5Block : Set (Fin e5Concrete.nv))).Reachable
        (e5VEquiv.symm 0) x := fun x hx ↦ by
    rcases (mem_e5Block_iff x).mp hx with hx0 | hx1
    · obtain rfl : x = e5VEquiv.symm 0 := e5VEquiv.eq_symm_apply.mpr hx0
      exact Graph.Reachable.refl hv0
    · obtain rfl : x = e5VEquiv.symm 1 := e5VEquiv.eq_symm_apply.mpr hx1
      exact h01.reachable
  exact ⟨⟨e5VEquiv.symm 0, hv0⟩, fun a b ha hb ↦ (hr a ha).symm.trans (hr b hb)⟩

private def e5Subforest : AdmissibleSubforest e5Concrete where
  blocks := {e5Block}
  blocks_nonempty := Finset.singleton_nonempty _
  blocks_valid := fun V hV ↦ (Finset.mem_singleton.mp hV) ▸ e5Block_valid
  blocks_disjoint := by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
  not_full := fun h ↦ by
    have h2 : e5VEquiv.symm 2 ∈ e5Block := by
      have : e5Block ∈ ({Finset.univ} : Finset (Finset (Fin e5Concrete.nv))) := by
        rw [← h]; exact Finset.mem_singleton_self _
      rw [Finset.mem_singleton.mp this]
      exact Finset.mem_univ _
    rw [mem_e5Block_iff, Equiv.apply_symm_apply] at h2
    exact h2.elim (by decide) (by decide)

private theorem inducedEdges_e5Block :
    inducedEdges e5Concrete e5Block =
      {e5EEquiv.symm 0, e5EEquiv.symm 1, e5EEquiv.symm 2} := by
  ext e
  obtain ⟨k, rfl⟩ := e5EEquiv.symm.surjective e
  rw [mem_inducedEdges_of_isLink (e5Concrete_isLink k)]
  simp only [mem_e5Block_iff, Equiv.apply_symm_apply, Finset.mem_insert, Finset.mem_singleton,
    e5EEquiv.symm.injective.eq_iff]
  fin_cases k <;> decide

private theorem contractEdges_e5Subforest :
    contractEdges e5Concrete e5Subforest =
      {e5EEquiv.symm 3, e5EEquiv.symm 4, e5EEquiv.symm 5, e5EEquiv.symm 6} := by
  ext e
  obtain ⟨k, rfl⟩ := e5EEquiv.symm.surjective e
  rw [mem_contractEdges_of_isLink (e5Concrete_isLink k)]
  simp only [e5Subforest, Finset.mem_singleton, forall_eq, mem_e5Block_iff,
    Equiv.apply_symm_apply, Finset.mem_insert, e5EEquiv.symm.injective.eq_iff]
  fin_cases k <;> decide

private theorem extractedForest_e5Subforest :
    e5Subforest.extractedForest = Finsupp.single fgIII 1 := by
  let _ : Unique e5Subforest.blocks :=
    ⟨⟨⟨e5Block, by simp [e5Subforest]⟩⟩,
      fun ⟨V, hV⟩ ↦ Subtype.ext (by simpa [e5Subforest] using hV)⟩
  rw [AdmissibleSubforest.extractedForest_def, Fintype.sum_unique]
  change Finsupp.single (inducedSubdiagram e5Concrete e5Block e5Block_valid).toFeynmanDiagram 1 =
    Finsupp.single fgIII 1
  congr 1
  have hnv1 : (inducedSubdiagram e5Concrete e5Block e5Block_valid).nv = 2 := by
    rw [inducedSubdiagram_nv, e5Block_card]
  have hne1 : (inducedSubdiagram e5Concrete e5Block e5Block_valid).ne = 3 := by
    rw [inducedSubdiagram_ne, inducedEdges_e5Block, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact e5EEquiv.symm.injective.ne (by decide)
    · simp [e5EEquiv.symm.injective.eq_iff]
  rw [← fgIII.out_eq, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  refine iso_of_nv_two_local hnv1 ?_ ?_
  · rw [← FeynmanDiagram.numVertices_mk, fgIII.out_eq, fgIII_numVertices_eq]
  · rw [hne1, ← FeynmanDiagram.numEdges_mk, fgIII.out_eq, fgIII_numEdges_eq]

private theorem contract_e5Subforest :
    (contract e5Concrete e5Subforest).toFeynmanDiagram = erratum5Banana4 := by
  have hge := (contract e5Concrete e5Subforest).two_le_nv
  have hlt := (contract_nv_lt e5Concrete e5Subforest).trans_eq e5Concrete_nv
  have hne : (contract e5Concrete e5Subforest).ne = 4 := by
    have hc := Fintype.card_congr (contract_edgeEquiv e5Concrete e5Subforest)
    rw [Fintype.card_fin, Fintype.card_coe, contractEdges_e5Subforest,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] at hc
    · exact hc
    · exact e5EEquiv.symm.injective.ne (by decide)
    · simp [e5EEquiv.symm.injective.eq_iff]
    · simp [e5EEquiv.symm.injective.eq_iff]
  rw [← erratum5Banana4.out_eq, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  refine iso_of_nv_two_local (by omega) ?_ ?_
  · rw [← FeynmanDiagram.numVertices_mk, erratum5Banana4.out_eq, erratum5Banana4_numVertices_eq]
  · rw [hne, ← FeynmanDiagram.numEdges_mk, erratum5Banana4.out_eq, erratum5Banana4_numEdges_eq]

private theorem unique_negDegAdmissibleSubforest_e5
    {S : AdmissibleSubforest e5Concrete}
    (hneg : IsNegDegForest 3 (-1) S.extractedForest) : S = e5Subforest := by
  obtain ⟨V, hV⟩ := S.blocks_nonempty
  have hV_ge : 2 ≤ V.card := (isConnectedVertexBlock_iff.mp (S.blocks_valid V hV)).1
  have hV_lt : V.card < 3 := (S.block_card_lt hV).trans_eq e5Concrete_nv
  have hV2 : V.card = 2 := by omega
  have hblocks : S.blocks = {V} := by
    ext W
    refine ⟨fun hW ↦ Finset.mem_singleton.mpr ?_, fun hW ↦ Finset.mem_singleton.mp hW ▸ hV⟩
    by_contra hne
    have hdisj : Disjoint W V := S.blocks_disjoint hW hV hne
    have hW_ge : 2 ≤ W.card := (isConnectedVertexBlock_iff.mp (S.blocks_valid W hW)).1
    have hu : (W ∪ V).card ≤ 3 :=
      (Finset.card_le_univ (W ∪ V)).trans (by rw [Fintype.card_fin, e5Concrete_nv])
    rw [Finset.card_union_of_disjoint hdisj] at hu
    omega
  have hdeg := (AdmissibleSubforest.isNegDegForest_extractedForest_iff 3 (-1) S).mp hneg V hV
  rw [isNegDegDiagram_iff, diagramDeg_def, FeynmanDiagram.numEdges_mk,
    FeynmanDiagram.numVertices_mk, inducedSubdiagram_ne, inducedSubdiagram_nv, hV2] at hdeg
  have hE_ge : 3 ≤ (inducedEdges e5Concrete V).card := by
    by_contra hlt
    push Not at hlt
    have hle : ((inducedEdges e5Concrete V).card : ℝ) ≤ 2 := by
      exact_mod_cast Nat.le_pred_of_lt hlt
    have hconst : ((3 : ℕ) : ℝ) * (((2 - 1 : ℕ) : ℝ)) = 3 := by norm_num
    rw [hconst] at hdeg
    linarith
  have h0 : e5VEquiv.symm 0 ∈ V := by
    by_contra hn
    have hsub : inducedEdges e5Concrete V ⊆ {e5EEquiv.symm 5, e5EEquiv.symm 6} := by
      intro e he
      obtain ⟨k, rfl⟩ := e5EEquiv.symm.surjective e
      rw [mem_inducedEdges_of_isLink (e5Concrete_isLink k)] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, e5EEquiv.symm.injective.eq_iff]
      fin_cases k
      · exact absurd he.1 hn
      · exact absurd he.1 hn
      · exact absurd he.1 hn
      · exact absurd he.1 hn
      · exact absurd he.1 hn
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hle : (inducedEdges e5Concrete V).card ≤
        ({e5EEquiv.symm 5, e5EEquiv.symm 6} : Finset (Fin e5Concrete.ne)).card :=
      Finset.card_le_card hsub
    have h2 : ({e5EEquiv.symm 5, e5EEquiv.symm 6} : Finset (Fin e5Concrete.ne)).card = 2 :=
      Finset.card_pair (e5EEquiv.symm.injective.ne (by decide))
    omega
  have h1 : e5VEquiv.symm 1 ∈ V := by
    by_contra hn
    have hsub : inducedEdges e5Concrete V ⊆ {e5EEquiv.symm 3, e5EEquiv.symm 4} := by
      intro e he
      obtain ⟨k, rfl⟩ := e5EEquiv.symm.surjective e
      rw [mem_inducedEdges_of_isLink (e5Concrete_isLink k)] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, e5EEquiv.symm.injective.eq_iff]
      fin_cases k
      · exact absurd he.2 hn
      · exact absurd he.2 hn
      · exact absurd he.2 hn
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd he.1 hn
      · exact absurd he.1 hn
    have hle : (inducedEdges e5Concrete V).card ≤
        ({e5EEquiv.symm 3, e5EEquiv.symm 4} : Finset (Fin e5Concrete.ne)).card :=
      Finset.card_le_card hsub
    have h2 : ({e5EEquiv.symm 3, e5EEquiv.symm 4} : Finset (Fin e5Concrete.ne)).card = 2 :=
      Finset.card_pair (e5EEquiv.symm.injective.ne (by decide))
    omega
  have hsubB : e5Block ⊆ V := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact h0
    · rw [Finset.mem_singleton.mp hx1]; exact h1
  have hVeq : V = e5Block := (Finset.eq_of_subset_of_card_le hsubB (by rw [hV2, e5Block_card])).symm
  subst hVeq
  exact AdmissibleSubforest.ext hblocks

public section

/-- Exact `Φ^4_3` reduced coproduct on `erratum5Diagram`:
`\Delta_\mathbf{F}(erratum5Diagram) = \FGIII \otimes \FGIV`. -/
theorem deltaF_erratum5Diagram :
    deltaF 3 (-1) erratum5Diagram =
      MvPolynomial.X fgIII ⊗ₜ[ℝ] MvPolynomial.X erratum5Banana4 := by
  classical
  rw [erratum5Diagram, erratum5DiagramConcrete, deltaF_mk, concreteDeltaF_def,
    Finset.sum_eq_single e5Subforest]
  · have hneg : IsNegDegForest 3 (-1) e5Subforest.extractedForest := by
      rw [extractedForest_e5Subforest, isNegDegForest_iff]
      refine ⟨Finsupp.single_ne_zero.mpr (by decide), fun Γ hΓ ↦ ?_⟩
      rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hΓ
      split_ifs at hΓ with h
      · exact h ▸ isNegDegDiagram_fgIII
      · exact absurd rfl hΓ
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneg h), extractedForest_e5Subforest,
      forestMonomialF_single_one, contract_e5Subforest]
  · intro S _ hne
    by_cases hneg : IsNegDegForest 3 (-1) S.extractedForest
    · exact absurd (unique_negDegAdmissibleSubforest_e5 hneg) hne
    · simp only [hneg, ↓reduceIte]
  · exact fun h ↦ absurd (Finset.mem_univ e5Subforest) h

private theorem deltaFHatSub_eq (d : ℕ) (ℓ : ℝ) (x : NegDegDiagramSubalg d ℓ) :
    deltaFHatSub d ℓ x =
      Algebra.TensorProduct.map (projNegFToSub d ℓ) (projNegFToSub d ℓ) (deltaFHat d ℓ x.1) := by
  have h := AlgHom.congr_fun (map_val_val_deltaFHatSub d ℓ) x
  have h2 := congrArg (Algebra.TensorProduct.map (projNegFToSub d ℓ) (projNegFToSub d ℓ)) h
  rw [← AlgHom.comp_apply (Algebra.TensorProduct.map (projNegFToSub d ℓ) (projNegFToSub d ℓ)),
    ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, projNegFToSub_comp_val,
    Algebra.TensorProduct.map_id, AlgHom.id_comp] at h2
  simpa only [AlgHom.comp_apply, Subalgebra.coe_val] using h2

private theorem projNegFToSub_X_of_negDeg {d : ℕ} {ℓ : ℝ} {Γ : FeynmanDiagram}
    (hΓ : IsNegDegDiagram d ℓ Γ) :
    projNegFToSub d ℓ (MvPolynomial.X Γ) = negDegX d ℓ ⟨Γ, hΓ⟩ :=
  Subtype.ext (by rw [coe_projNegFToSub, coe_negDegX, projNegF_X_of_negDeg hΓ])

/-- Character evaluating to `1` on `\FGIII` and `0` on all other generators in `\mathbf{F}_-`.
-/
noncomputable def erratum5CharF₁ : DiagramChar 3 (-1) where
  toAlgHom := by
    classical
    exact (MvPolynomial.aeval fun Γ : {Γ : FeynmanDiagram // IsNegDegDiagram 3 (-1) Γ} ↦
      if Γ.1 = fgIII then (1 : ℝ) else 0).comp (negDegForestAlgEquiv 3 (-1)).symm.toAlgHom

/-- Character evaluating to `1` on `erratum5Banana4` and `0` on all other generators in
`\mathbf{F}_-`. -/
noncomputable def erratum5CharF₂ : DiagramChar 3 (-1) where
  toAlgHom := by
    classical
    exact (MvPolynomial.aeval fun Γ : {Γ : FeynmanDiagram // IsNegDegDiagram 3 (-1) Γ} ↦
      if Γ.1 = erratum5Banana4 then (1 : ℝ) else 0).comp (negDegForestAlgEquiv 3 (-1)).symm.toAlgHom

@[simp]
theorem erratum5CharF₁_negDegX (Γ : {Γ : FeynmanDiagram // IsNegDegDiagram 3 (-1) Γ}) :
    erratum5CharF₁.toAlgHom (negDegX 3 (-1) Γ) = by
      classical
      exact if Γ.1 = fgIII then 1 else 0 := by
  classical
  simp only [erratum5CharF₁, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    ← negDegForestAlgEquiv_X 3 (-1) Γ, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]

@[simp]
theorem erratum5CharF₂_negDegX (Γ : {Γ : FeynmanDiagram // IsNegDegDiagram 3 (-1) Γ}) :
    erratum5CharF₂.toAlgHom (negDegX 3 (-1) Γ) = by
      classical
      exact if Γ.1 = erratum5Banana4 then 1 else 0 := by
  classical
  simp only [erratum5CharF₂, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    ← negDegForestAlgEquiv_X 3 (-1) Γ, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]

private theorem deltaFHatSub_erratum5Diagram :
    deltaFHatSub 3 (-1) (negDegX 3 (-1) ⟨erratum5Diagram, isNegDegDiagram_erratum5Diagram⟩) =
      1 ⊗ₜ[ℝ] negDegX 3 (-1) ⟨erratum5Diagram, isNegDegDiagram_erratum5Diagram⟩ +
      negDegX 3 (-1) ⟨erratum5Diagram, isNegDegDiagram_erratum5Diagram⟩ ⊗ₜ[ℝ] 1 +
      negDegX 3 (-1) ⟨fgIII, isNegDegDiagram_fgIII⟩ ⊗ₜ[ℝ]
        negDegX 3 (-1) ⟨erratum5Banana4, isNegDegDiagram_erratum5Banana4⟩ := by
  rw [deltaFHatSub_eq, coe_negDegX, deltaFHat_apply, deltaFMinusAlg_X, deltaFMinus_def,
    projNegF_X_of_negDeg isNegDegDiagram_erratum5Diagram, deltaF_erratum5Diagram]
  simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
    projNegF_X_of_negDeg isNegDegDiagram_erratum5Diagram,
    projNegF_X_of_negDeg isNegDegDiagram_erratum5Banana4,
    projNegFToSub_X_of_negDeg isNegDegDiagram_erratum5Diagram,
    projNegFToSub_X_of_negDeg isNegDegDiagram_fgIII,
    projNegFToSub_X_of_negDeg isNegDegDiagram_erratum5Banana4]

theorem counitF_renormMapF_erratum5_mul :
    counitF
      (renormMapF (erratum5CharF₁ * erratum5CharF₂) (MvPolynomial.X erratum5Diagram)) = 1 := by
  have hx : (MvPolynomial.X erratum5Diagram : DiagramForestAlg) =
      (negDegX 3 (-1) ⟨erratum5Diagram, isNegDegDiagram_erratum5Diagram⟩).1 :=
    (coe_negDegX 3 (-1) ⟨erratum5Diagram, isNegDegDiagram_erratum5Diagram⟩).symm
  rw [hx, counitF_renormMapF, DiagramChar.mul_apply, deltaFHatSub_erratum5Diagram]
  simp only [map_add, Algebra.TensorProduct.map_tmul, map_one,
    Algebra.TensorProduct.lmul'_apply_tmul, erratum5CharF₁_negDegX, erratum5CharF₂_negDegX,
    erratum5Banana4_ne_erratum5Diagram.symm, fgIII_ne_erratum5Diagram.symm, ↓reduceIte]
  norm_num

theorem counitF_renormMapF_erratum5_comp :
    counitF (((renormMapF erratum5CharF₁).comp (renormMapF erratum5CharF₂))
      (MvPolynomial.X erratum5Diagram)) = 0 := by
  rw [← renormMapF_mul erratum5CharF₂ erratum5CharF₁]
  have hx : (MvPolynomial.X erratum5Diagram : DiagramForestAlg) =
      (negDegX 3 (-1) ⟨erratum5Diagram, isNegDegDiagram_erratum5Diagram⟩).1 :=
    (coe_negDegX 3 (-1) ⟨erratum5Diagram, isNegDegDiagram_erratum5Diagram⟩).symm
  rw [hx, counitF_renormMapF, DiagramChar.mul_apply, deltaFHatSub_erratum5Diagram]
  simp only [map_add, Algebra.TensorProduct.map_tmul, map_one,
    Algebra.TensorProduct.lmul'_apply_tmul, erratum5CharF₁_negDegX, erratum5CharF₂_negDegX,
    fgIII_ne_erratum5Diagram.symm, erratum5Banana4_ne_erratum5Diagram.symm,
    fgIII_ne_erratum5Banana4, fgIII_ne_erratum5Banana4.symm, ↓reduceIte]
  norm_num

/-- Note 5 (character-composition order on `\mathcal{G}_\mathbf{F}^-`):
`M_f \circ M_g \ne M_{f \star_\mathbf{F}^- g}` for `f = erratum5CharF₁` and
`g = erratum5CharF₂` (`multi_indices_QFT.tex:2975`). -/
theorem renormMapF_comp_ne_mul :
    (renormMapF erratum5CharF₁).comp (renormMapF erratum5CharF₂) ≠
      renormMapF (erratum5CharF₁ * erratum5CharF₂) := by
  intro heq
  have h1 := congrArg (fun φ : DiagramForestAlg →ₐ[ℝ] DiagramForestAlg ↦
    counitF (φ (MvPolynomial.X erratum5Diagram))) heq
  rw [counitF_renormMapF_erratum5_comp, counitF_renormMapF_erratum5_mul] at h1
  norm_num at h1

/-- Note 5 (existential refutation of `L2975` on `\mathcal{G}_\mathbf{F}^-`). -/
theorem exists_renormMapF_comp_ne_mul :
    ∃ f g : DiagramChar 3 (-1), (renormMapF f).comp (renormMapF g) ≠ renormMapF (f * g) :=
  ⟨erratum5CharF₁, erratum5CharF₂, renormMapF_comp_ne_mul⟩

/-! ### Multi-Index Counterexample on `\mathcal{G}_\mathbf{M}^-` -/

/-- The `Φ^4_3` populated multi-index `z_5^2 z_4` corresponding to `erratum5Diagram`. -/
noncomputable def erratum5MultiIndex : MultiIndex :=
  countingMap erratum5Diagram

/-- Explicit `RawMultiIndex` value of `erratum5MultiIndex`: `z_5^2 z_4`. -/
theorem erratum5MultiIndex_val :
    erratum5MultiIndex.1 = Finsupp.single 5 2 + Finsupp.single 4 1 := by
  classical
  rw [erratum5MultiIndex, countingMap_val, erratum5Diagram, erratum5DiagramConcrete,
    countingMapRaw_mk, ConcreteDiagram.countingMapRaw_def]
  have har : ∀ v : Fin e5Concrete.nv, e5Concrete.arity v =
      (Finset.univ.filter fun k : Fin 7 ↦ e5EndA k = e5VEquiv v ∨ e5EndB k = e5VEquiv v).card :=
    fun v ↦ by
      rw [ConcreteDiagram.arity_eq_card_incEdges]
      refine Finset.card_bij (fun e _ ↦ e5EEquiv e) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ e5EEquiv.injective h) (fun k hk ↦ ?_)
      · rw [e5Concrete.mem_incEdges] at he
        obtain ⟨w, hw⟩ := he
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨k, rfl⟩ := e5EEquiv.symm.surjective e
        obtain ⟨a, rfl⟩ := e5VEquiv.symm.surjective v
        obtain ⟨b, rfl⟩ := e5VEquiv.symm.surjective w
        rcases hw with ⟨ha, _⟩ | ⟨hb, _⟩
        · have ha' : a = e5EndA k := e5VEquiv.symm.injective ha
          simp only [Equiv.apply_symm_apply]
          exact Or.inl ha'.symm
        · have hb' : a = e5EndB k := e5VEquiv.symm.injective hb
          simp only [Equiv.apply_symm_apply]
          exact Or.inr hb'.symm
      · refine ⟨e5EEquiv.symm k, (e5Concrete.mem_incEdges).mpr ?_, Equiv.apply_symm_apply _ _⟩
        rw [Finset.mem_filter] at hk
        obtain ⟨a, rfl⟩ := e5VEquiv.symm.surjective v
        simp only [Equiv.apply_symm_apply] at hk
        rcases hk.2 with hA | hB
        · exact ⟨e5VEquiv.symm (e5EndB k), Or.inl ⟨congrArg e5VEquiv.symm hA.symm, rfl⟩⟩
        · exact ⟨e5VEquiv.symm (e5EndA k), Or.inr ⟨congrArg e5VEquiv.symm hB.symm, rfl⟩⟩
  rw [← Fintype.sum_equiv e5VEquiv.symm
    (fun i : Fin 3 ↦ Finsupp.single (e5Concrete.arity (e5VEquiv.symm i)) 1)
    (fun v : Fin e5Concrete.nv ↦ Finsupp.single (e5Concrete.arity v) 1) (fun _ ↦ rfl)]
  have h0 : e5Concrete.arity (e5VEquiv.symm 0) = 5 := by
    rw [har]; simp only [Equiv.apply_symm_apply]; decide
  have h1 : e5Concrete.arity (e5VEquiv.symm 1) = 5 := by
    rw [har]; simp only [Equiv.apply_symm_apply]; decide
  have h2 : e5Concrete.arity (e5VEquiv.symm 2) = 4 := by
    rw [har]; simp only [Equiv.apply_symm_apply]; decide
  rw [Fin.sum_univ_three, h0, h1, h2, ← Finsupp.single_add]

/-- Pullback of `erratum5CharF₁` to `\mathcal{G}_\mathbf{M}^-`. -/
noncomputable def erratum5CharM₁ : MultiIndexChar 3 (-1) :=
  pullbackCharP 3 (-1) erratum5CharF₁

/-- Pullback of `erratum5CharF₂` to `\mathcal{G}_\mathbf{M}^-`. -/
noncomputable def erratum5CharM₂ : MultiIndexChar 3 (-1) :=
  pullbackCharP 3 (-1) erratum5CharF₂

private theorem counitF_comp_mapPAlg_e5 :
    counitF.comp mapPAlg = counitM := by
  refine MvPolynomial.algHom_ext fun β ↦ ?_
  rw [AlgHom.comp_apply, mapPAlg_X, counitM_X, map_sum]
  exact Finset.sum_eq_zero fun Γ _ ↦ by rw [map_smul, counitF_X, smul_zero]

private theorem isNegDeg_of_mem_fiber_e5 {Γ : FeynmanDiagram}
    (hΓ : Γ ∈ fiberFinset erratum5MultiIndex) :
    IsNegDegDiagram 3 (-1) Γ := by
  rw [mem_fiberFinset] at hΓ
  have h0 : countingMap erratum5Diagram = erratum5MultiIndex := rfl
  rw [isNegDegDiagram_iff, diagramDeg_eq_multiDeg, hΓ, ← h0, ← diagramDeg_eq_multiDeg,
    ← isNegDegDiagram_iff]
  exact isNegDegDiagram_erratum5Diagram

private theorem pos_countingMapRaw_arity (G : ConcreteDiagram) (v : Fin G.nv) :
    0 < G.countingMapRaw (G.arity v) := by
  rw [ConcreteDiagram.countingMapRaw_def]
  let f : Fin G.nv → RawMultiIndex := fun u ↦ Finsupp.single (G.arity u) 1
  have hsum : (∑ u : Fin G.nv, f u) (G.arity v) = ∑ u : Fin G.nv, f u (G.arity v) := by simp
  change 0 < (∑ u : Fin G.nv, f u) (G.arity v)
  rw [hsum]
  have hle : f v (G.arity v) ≤ ∑ u : Fin G.nv, f u (G.arity v) :=
    Finset.single_le_sum (f := fun u ↦ f u (G.arity v)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ v)
  have hv : f v (G.arity v) = 1 := Finsupp.single_eq_same
  omega

private theorem four_le_arity_of_mem_fiber_e5 {Γ : FeynmanDiagram}
    (hΓ : Γ ∈ fiberFinset erratum5MultiIndex) (v : Fin Γ.out.nv) :
    4 ≤ Γ.out.arity v := by
  rw [mem_fiberFinset] at hΓ
  have hpos : 0 < Γ.out.countingMapRaw (Γ.out.arity v) := pos_countingMapRaw_arity Γ.out v
  have hraw : Γ.out.countingMapRaw = Finsupp.single 5 2 + Finsupp.single 4 1 := by
    rw [← countingMapRaw_mk, Γ.out_eq, ← countingMap_val, hΓ, erratum5MultiIndex_val]
  rw [hraw] at hpos
  by_contra hlt
  push Not at hlt
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega),
    Finsupp.single_eq_of_ne (by omega)] at hpos
  omega

private theorem nv_ne_of_mem_fiber_e5 {Γ : FeynmanDiagram}
    (hΓ : Γ ∈ fiberFinset erratum5MultiIndex) :
    Γ.numVertices = 3 ∧ Γ.numEdges = 7 := by
  rw [mem_fiberFinset] at hΓ
  have hraw : countingMapRaw Γ = countingMapRaw erratum5Diagram := by
    rw [← countingMap_val, hΓ, erratum5MultiIndex, countingMap_val]
  have hnv : Γ.numVertices = 3 := by
    have h1 := multiNorm_countingMapRaw Γ
    have h2 := multiNorm_countingMapRaw erratum5Diagram
    rw [hraw] at h1
    rw [← h1, h2, erratum5Diagram_numVertices]
  have hne : Γ.numEdges = 7 := by
    have h1 := multiEdgeSum_countingMapRaw Γ
    have h2 := multiEdgeSum_countingMapRaw erratum5Diagram
    rw [hraw] at h1
    rw [erratum5Diagram_numEdges] at h2
    omega
  exact ⟨hnv, hne⟩

private theorem erratum5CharF₁_proj_nonneg (x : DiagramForestAlg)
    (hx : ∃ F : DiagramForest, x = forestMonomialF F) :
    0 ≤ erratum5CharF₁.toAlgHom (projNegFToSub 3 (-1) x) := by
  rcases hx with ⟨F, rfl⟩
  rw [forestMonomialF_def, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
  simp only [map_prod, map_pow]
  refine Finset.prod_nonneg fun Γ _ ↦ pow_nonneg ?_ _
  classical
  by_cases hneg : IsNegDegDiagram 3 (-1) Γ
  · rw [projNegFToSub_X_of_negDeg hneg, erratum5CharF₁_negDegX]
    split_ifs <;> norm_num
  · have hz : projNegFToSub 3 (-1) (MvPolynomial.X Γ) = 0 :=
      Subtype.ext (by rw [coe_projNegFToSub, projNegF_X_of_not_negDeg hneg]; rfl)
    rw [hz, map_zero]

private theorem erratum5CharF₂_projX_nonneg (Γ : FeynmanDiagram) :
    0 ≤ erratum5CharF₂.toAlgHom (projNegFToSub 3 (-1) (MvPolynomial.X Γ)) := by
  classical
  by_cases hneg : IsNegDegDiagram 3 (-1) Γ
  · rw [projNegFToSub_X_of_negDeg hneg, erratum5CharF₂_negDegX]
    split_ifs <;> norm_num
  · have hz : projNegFToSub 3 (-1) (MvPolynomial.X Γ) = 0 :=
      Subtype.ext (by rw [coe_projNegFToSub, projNegF_X_of_not_negDeg hneg]; rfl)
    rw [hz, map_zero]

private theorem erratum5CharF_mul_nonneg {Γ : FeynmanDiagram}
    (hΓ : Γ ∈ fiberFinset erratum5MultiIndex) :
    0 ≤ counitF (renormMapF (erratum5CharF₁ * erratum5CharF₂) (MvPolynomial.X Γ)) := by
  have hneg := isNegDeg_of_mem_fiber_e5 hΓ
  have hx : (MvPolynomial.X Γ : DiagramForestAlg) = (negDegX 3 (-1) ⟨Γ, hneg⟩).1 :=
    (coe_negDegX 3 (-1) ⟨Γ, hneg⟩).symm
  rw [hx, counitF_renormMapF, DiagramChar.mul_apply, deltaFHatSub_eq, coe_negDegX,
    deltaFHat_apply, deltaFMinusAlg_X, deltaFMinus_def, projNegF_X_of_negDeg hneg]
  simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
    projNegF_X_of_negDeg hneg, Algebra.TensorProduct.lmul'_apply_tmul]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · classical
    rw [projNegFToSub_X_of_negDeg hneg, erratum5CharF₂_negDegX, one_mul]
    split_ifs <;> norm_num
  · classical
    rw [projNegFToSub_X_of_negDeg hneg, erratum5CharF₁_negDegX, mul_one]
    split_ifs <;> norm_num
  · rw [← Γ.out_eq, deltaF_mk, concreteDeltaF_def, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_nonneg fun S _ ↦ ?_
    split_ifs with hS
    · simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.lmul'_apply_tmul]
      refine mul_nonneg (erratum5CharF₁_proj_nonneg _ ⟨S.extractedForest, rfl⟩) ?_
      classical
      by_cases hc : IsNegDegDiagram 3 (-1) (contract Γ.out S).toFeynmanDiagram
      · rw [projNegF_X_of_negDeg hc]
        exact erratum5CharF₂_projX_nonneg _
      · rw [projNegF_X_of_not_negDeg hc, map_zero, map_zero]
    · simp

private theorem erratum5CharF_comp_zero {Γ : FeynmanDiagram}
    (hΓ : Γ ∈ fiberFinset erratum5MultiIndex) :
    counitF (((renormMapF erratum5CharF₁).comp (renormMapF erratum5CharF₂))
      (MvPolynomial.X Γ)) = 0 := by
  have hneg := isNegDeg_of_mem_fiber_e5 hΓ
  obtain ⟨hnv, hne⟩ := nv_ne_of_mem_fiber_e5 hΓ
  have hΓv : Γ.out.nv = 3 := by rw [← FeynmanDiagram.numVertices_mk, Γ.out_eq, hnv]
  have hΓe : Γ.out.ne = 7 := by rw [← FeynmanDiagram.numEdges_mk, Γ.out_eq, hne]
  have hneB : Γ ≠ erratum5Banana4 := fun h ↦ by
    have hv := congrArg FeynmanDiagram.numVertices h
    rw [hnv, erratum5Banana4_numVertices_eq] at hv; omega
  have hneF : Γ ≠ fgIII := fun h ↦ by
    have hv := congrArg FeynmanDiagram.numVertices h
    rw [hnv, fgIII_numVertices_eq] at hv; omega
  rw [← renormMapF_mul erratum5CharF₂ erratum5CharF₁]
  have hx : (MvPolynomial.X Γ : DiagramForestAlg) = (negDegX 3 (-1) ⟨Γ, hneg⟩).1 :=
    (coe_negDegX 3 (-1) ⟨Γ, hneg⟩).symm
  rw [hx, counitF_renormMapF, DiagramChar.mul_apply, deltaFHatSub_eq, coe_negDegX,
    deltaFHat_apply, deltaFMinusAlg_X, deltaFMinus_def, projNegF_X_of_negDeg hneg]
  simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
    projNegF_X_of_negDeg hneg, Algebra.TensorProduct.lmul'_apply_tmul,
    projNegFToSub_X_of_negDeg hneg, erratum5CharF₁_negDegX, erratum5CharF₂_negDegX,
    hneF, hneB, ↓reduceIte, mul_zero, zero_mul, zero_add]
  rw [← Γ.out_eq, deltaF_mk, concreteDeltaF_def, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  split_ifs with hS
  · simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.lmul'_apply_tmul]
    obtain ⟨V, hV⟩ := S.blocks_nonempty
    have hV_ge : 2 ≤ V.card := (isConnectedVertexBlock_iff.mp (S.blocks_valid V hV)).1
    have hV_lt : V.card < Γ.out.nv := S.block_card_lt hV
    have hV2 : V.card = 2 := by omega
    have hblocks : S.blocks = {V} := by
      ext W
      refine ⟨fun hW ↦ Finset.mem_singleton.mpr ?_, fun hW ↦ Finset.mem_singleton.mp hW ▸ hV⟩
      by_contra hneW
      have hW_ge : 2 ≤ W.card := (isConnectedVertexBlock_iff.mp (S.blocks_valid W hW)).1
      have hdisj : Disjoint W V := S.blocks_disjoint hW hV hneW
      have hu : (W ∪ V).card ≤ Γ.out.nv :=
        (Finset.card_le_univ (W ∪ V)).trans (by rw [Fintype.card_fin])
      rw [Finset.card_union_of_disjoint hdisj] at hu
      omega
    have hnot : ∃ v : Fin Γ.out.nv, v ∉ V := by
      by_contra hall
      push Not at hall
      have hu : V = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [hu, Finset.card_univ, Fintype.card_fin] at hV_lt
      exact lt_irrefl _ hV_lt
    obtain ⟨v, hv⟩ := hnot
    have hdisj : Disjoint (inducedEdges Γ.out V) (Γ.out.incEdges v) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨x, y, _, hxy⟩ := Γ.out.exists_isLink e
      rw [ConcreteDiagram.mem_incEdges] at he2
      have hmem := (mem_inducedEdges_of_isLink hxy).mp he1
      rcases he2.eq_or_eq_of_isLink hxy with rfl | rfl
      · exact hv hmem.1
      · exact hv hmem.2
    have hsum_card : (inducedEdges Γ.out V).card + (Γ.out.incEdges v).card ≤ Γ.out.ne := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
    have harv : 4 ≤ (Γ.out.incEdges v).card := by
      rw [← Γ.out.arity_eq_card_incEdges v]
      exact four_le_arity_of_mem_fiber_e5 hΓ v
    have hle3 : (inducedEdges Γ.out V).card ≤ 3 := by omega
    have hsubF : S.extractedForest =
        Finsupp.single (inducedSubdiagram Γ.out V (S.blocks_valid V hV)).toFeynmanDiagram 1 := by
      let _ : Unique S.blocks :=
        ⟨⟨⟨V, hV⟩⟩, fun ⟨W, hW⟩ ↦ Subtype.ext (Finset.mem_singleton.mp (hblocks ▸ hW))⟩
      rw [AdmissibleSubforest.extractedForest_def, Fintype.sum_unique]
      rfl
    have hsubNeg : IsNegDegDiagram 3 (-1)
        (inducedSubdiagram Γ.out V (S.blocks_valid V hV)).toFeynmanDiagram :=
      (AdmissibleSubforest.isNegDegForest_extractedForest_iff 3 (-1) S).mp hS V hV
    have hsubNe : (inducedSubdiagram Γ.out V (S.blocks_valid V hV)).toFeynmanDiagram ≠
        erratum5Banana4 := fun h ↦ by
      have he := congrArg FeynmanDiagram.numEdges h
      rw [FeynmanDiagram.numEdges_mk, inducedSubdiagram_ne, erratum5Banana4_numEdges_eq] at he
      omega
    rw [hsubF, forestMonomialF_single_one, projNegFToSub_X_of_negDeg hsubNeg,
      erratum5CharF₂_negDegX]
    simp only [hsubNe, ↓reduceIte, zero_mul]
  · simp

/-- Note 5 (character-composition order on `\mathcal{G}_\mathbf{M}^-`):
`M_{f_\mathbf{M}} \circ M_{g_\mathbf{M}} \ne M_{f_\mathbf{M} \star_\mathbf{M}^- g_\mathbf{M}}`
for `f_\mathbf{M} = erratum5CharM₁` and `g_\mathbf{M} = erratum5CharM₂` evaluated on
`erratum5MultiIndex` (`z_5^2 z_4`) (`multi_indices_QFT.tex:2975`). -/
theorem renormMapM_comp_ne_mul :
    (renormMapM erratum5CharM₁).comp (renormMapM erratum5CharM₂) ≠
      renormMapM (erratum5CharM₁ * erratum5CharM₂) := by
  intro heq
  have hM₁ : erratum5CharM₁ = pullbackCharP 3 (-1) erratum5CharF₁ := rfl
  have hM₂ : erratum5CharM₂ = pullbackCharP 3 (-1) erratum5CharF₂ := rfl
  have hlhs : counitM (((renormMapM erratum5CharM₁).comp (renormMapM erratum5CharM₂))
      (MvPolynomial.X erratum5MultiIndex)) = 0 := by
    rw [hM₁, hM₂, ← counitF_comp_mapPAlg_e5, AlgHom.comp_apply, AlgHom.comp_apply,
      ← AlgHom.comp_apply mapPAlg, ← renormMapF_comp_mapPAlg erratum5CharF₁, AlgHom.comp_apply,
      ← AlgHom.comp_apply mapPAlg, ← renormMapF_comp_mapPAlg erratum5CharF₂, AlgHom.comp_apply,
      mapPAlg_X, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun Γ hΓ ↦ ?_
    simp only [map_smul]
    rw [smul_eq_mul, ← AlgHom.comp_apply (renormMapF erratum5CharF₁) (renormMapF erratum5CharF₂),
      erratum5CharF_comp_zero hΓ, mul_zero]
  have hrhs : 0 < counitM (renormMapM (erratum5CharM₁ * erratum5CharM₂)
      (MvPolynomial.X erratum5MultiIndex)) := by
    rw [← counitF_comp_mapPAlg_e5, AlgHom.comp_apply]
    have hm : erratum5CharM₁ * erratum5CharM₂ =
        pullbackCharP 3 (-1) (erratum5CharF₁ * erratum5CharF₂) :=
      (pullbackCharP_mul 3 (-1) erratum5CharF₁ erratum5CharF₂).symm
    rw [hm, ← AlgHom.comp_apply mapPAlg, ← renormMapF_comp_mapPAlg, AlgHom.comp_apply,
      mapPAlg_X, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
    have hmem : erratum5Diagram ∈ fiberFinset erratum5MultiIndex :=
      mem_fiberFinset.mpr rfl
    have hterm : 0 < ((symmFactorM erratum5MultiIndex : ℝ) /
        (symmFactorF erratum5Diagram : ℝ)) *
        counitF (renormMapF (erratum5CharF₁ * erratum5CharF₂)
          (MvPolynomial.X erratum5Diagram)) := by
      rw [counitF_renormMapF_erratum5_mul, mul_one]
      exact div_pos (Nat.cast_pos.mpr (symmFactorM_pos _)) (Nat.cast_pos.mpr (symmFactorF_pos _))
    have hle := Finset.single_le_sum (f := fun Γ ↦
        ((symmFactorM erratum5MultiIndex : ℝ) / (symmFactorF Γ : ℝ)) *
          counitF (renormMapF (erratum5CharF₁ * erratum5CharF₂) (MvPolynomial.X Γ)))
      (fun Γ hΓ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (erratum5CharF_mul_nonneg hΓ)) hmem
    exact lt_of_lt_of_le hterm hle
  have hc := congrArg (fun φ : MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg ↦
    counitM (φ (MvPolynomial.X erratum5MultiIndex))) heq
  rw [hlhs] at hc
  linarith

/-- Note 5 (existential refutation of `L2975` on `\mathcal{G}_\mathbf{M}^-`). -/
theorem exists_renormMapM_comp_ne_mul :
    ∃ f g : MultiIndexChar 3 (-1), (renormMapM f).comp (renormMapM g) ≠ renormMapM (f * g) :=
  ⟨erratum5CharM₁, erratum5CharM₂, renormMapM_comp_ne_mul⟩

end

end Papers.arxiv_2501_08151
