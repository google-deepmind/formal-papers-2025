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

public import Papers.arxiv_2501_08151.DivergenceDegree
public import Papers.arxiv_2501_08151.DiagramCoproduct
public import Papers.arxiv_2501_08151.DiagramInsertion
public import Papers.arxiv_2501_08151.ForestPairing
public import Papers.arxiv_2501_08151.InsertionMorphism

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Section 1–2 Examples: Diagrams, Valuations, Coproducts, and Rule Insertions

Formalizes all concrete Feynman-diagram examples from Sections 1 and 2 of Yvain Bruned and Yingtong
Hou, *Renormalising Feynman diagrams with multi-indices* (`arXiv:2501.08151v3`), under standard
Lean axioms:

- Exclusion of the one-vertex self-loop (`\FGLoop`) via `loopless_one_vertex_empty`.
- Concrete representatives and isomorphism classes (`fgi`, `yII`, `fgIItwice`, `fgVI`,
  `fgIIIplus`, `isoL`, `isoR`) together with `isoL_eq_isoR`, counting maps, symmetry factors,
  and `\Phi^4_3` degrees (`d = 3`, `\ell = -1`).
- Exact evaluation of `\Pi_{\mathbf{F}}` on `\FGIII`, `\FGIItwice`, `\FGVI`, and `\FGIIIplus`, plus
  convergence certificates (`HasPosSubgraphDeg`) and boundedness for `\YII` and `\FGIItwice`.
- Extraction-contraction coproducts (`deltaF`, `deltaFMinusUnproj`, `deltaFMinus`) and twisted
  antipode (`antipodeF`) on `\FGIII` and `\FGIIIplus` in `\Phi^4_3`.
- Rule insertion example `\FGIII \triangleright_\mathcal{R} \YII = 4 \FGIIIplus` for `\Phi^4_3`
  with rule `R = {2, 4}`.

## Source correspondence

- Excluded self-loop and concrete diagrams (`multi_indices_QFT.tex`, L205–425, L1573, L1648–1673)
- Exact valuation integrals and convergence (`eq:valuation`, L1654–1657; `prop:divergence_degree`)
- `\Phi^4_3` coproduct and antipode on `\FGIIIplus` (`multi_indices_QFT.tex`, L1763–1777)
- `\Phi^4_3` rule insertion `\FGIII \triangleright_\mathcal{R} \YII` (L1829–1854)

## Formalization Notes

See `Papers/arxiv_2501_08151/README.md` (`## Formalization Notes`, Note 4): at `L1775`,
`eq:antipode1`'s `\mathbf{F}_-` recursion is applied to `\FGIIIplus`, which has degree `+1 > 0`
in `\Phi^4_3` and therefore lies outside `\mathbf{F}_-`, yielding
`-\FGIIIplus + \FGIII \tilde{\bullet}_\mathbf{F} \YII` rather than
`\mathcal{A}_\mathbf{F}(\FGIIIplus) = 0` (witnessed by `antipodeF_fgIIIplus_phi43_ne_rec`).
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct
open MeasureTheory

/-! ### Private Endpoint-Pair Graph Builders and Banana Representatives -/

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

private theorem mkEndsGraph_connected_two {ne : ℕ} (hnePos : 0 < ne)
    (endA endB : Fin ne → Fin 2) (hne : ∀ e, endA e ≠ endB e) :
    (mkEndsGraph endA endB).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, trivial⟩, fun a b _ _ ↦ ?_⟩
  let e0 : Fin ne := ⟨0, hnePos⟩
  have hlink : (mkEndsGraph endA endB).IsLink e0 (endA e0) (endB e0) := Or.inl ⟨rfl, rfl⟩
  have h01 : (mkEndsGraph endA endB).Reachable 0 1 := by
    have ha := hne e0
    generalize hA : endA e0 = a0
    generalize hB : endB e0 = b0
    rw [hA, hB] at ha hlink
    fin_cases a0 <;> fin_cases b0 <;>
      first | exact absurd rfl ha | exact hlink.reachable | exact hlink.symm.reachable
  fin_cases a <;> fin_cases b <;>
    first | exact Graph.Reachable.refl trivial | exact h01 | exact h01.symm

private theorem mkEndsGraph_connected_three {ne : ℕ} (endA endB : Fin ne → Fin 3)
    (h01 : ∃ e, (mkEndsGraph endA endB).IsLink e 0 1)
    (h12 : ∃ e, (mkEndsGraph endA endB).IsLink e 1 2) :
    (mkEndsGraph endA endB).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, trivial⟩, fun a b _ _ ↦ ?_⟩
  obtain ⟨e01, h01'⟩ := h01
  obtain ⟨e12, h12'⟩ := h12
  have r01 : (mkEndsGraph endA endB).Reachable 0 1 := h01'.reachable
  have r12 : (mkEndsGraph endA endB).Reachable 1 2 := h12'.reachable
  have r02 : (mkEndsGraph endA endB).Reachable 0 2 := r01.trans r12
  fin_cases a <;> fin_cases b <;> first
    | exact Graph.Reachable.refl trivial | exact r01 | exact r02
    | exact r01.symm | exact r12 | exact r02.symm | exact r12.symm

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

private theorem mkEndsDiagram_isLink_iff {nv ne : ℕ} (hnePos : 0 < ne)
    (endA endB : Fin ne → Fin nv) (hne : ∀ e, endA e ≠ endB e)
    (hconn : (mkEndsGraph endA endB).Connected) (e : Fin ne) (u w : Fin nv) :
    (mkEndsDiagram hnePos endA endB hne hconn).graph.IsLink e u w ↔
      (u = endA e ∧ w = endB e) ∨ (u = endB e ∧ w = endA e) := by
  rfl

private theorem mkEndsDiagram_arity {nv ne : ℕ} (hnePos : 0 < ne)
    (endA endB : Fin ne → Fin nv) (hne : ∀ e, endA e ≠ endB e)
    (hconn : (mkEndsGraph endA endB).Connected) (v : Fin nv) :
    (mkEndsDiagram hnePos endA endB hne hconn).arity v =
      (Finset.univ.filter fun e : Fin ne ↦ endA e = v ∨ endB e = v).card := by
  have har : (mkEndsDiagram hnePos endA endB hne hconn).arity v =
      ((mkEndsDiagram hnePos endA endB hne hconn).incEdges v).card :=
    ConcreteDiagram.arity_eq_card_incEdges (mkEndsDiagram hnePos endA endB hne hconn) v
  rw [har]
  refine Finset.card_bij (fun (e : Fin ne) _ ↦ e) (fun (e : Fin ne) he ↦ ?_)
    (fun _ _ _ _ h ↦ h) (fun (e : Fin ne) he ↦ ?_)
  · obtain ⟨w, hw⟩ :=
      (@ConcreteDiagram.mem_incEdges (mkEndsDiagram hnePos endA endB hne hconn) v e).mp he
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases (mkEndsDiagram_isLink_iff hnePos endA endB hne hconn e v w).mp hw with
      ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · refine ⟨e, (@ConcreteDiagram.mem_incEdges (mkEndsDiagram hnePos endA endB hne hconn)
      v e).mpr ?_, rfl⟩
    rw [Finset.mem_filter] at he
    rcases he.2 with hA | hB
    · exact ⟨endB e, (mkEndsDiagram_isLink_iff hnePos endA endB hne hconn e v (endB e)).mpr
        (Or.inl ⟨hA.symm, rfl⟩)⟩
    · exact ⟨endA e, (mkEndsDiagram_isLink_iff hnePos endA endB hne hconn e v (endA e)).mpr
        (Or.inr ⟨hB.symm, rfl⟩)⟩

private theorem mkEndsDiagram_edgeWeight {d nv ne : ℕ} {hnePos : 0 < ne}
    {endA endB : Fin ne → Fin nv} {hne : ∀ e, endA e ≠ endB e}
    {hconn : (mkEndsGraph endA endB).Connected} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ z, K (-z) = K z) (x : Fin nv → EuclideanSpace ℝ (Fin d)) (e : Fin ne) :
    edgeWeight K (mkEndsDiagram hnePos endA endB hne hconn) x e = K (x (endA e) - x (endB e)) :=
  let hlink : (mkEndsDiagram hnePos endA endB hne hconn).graph.IsLink e (endA e) (endB e) :=
    Or.inl ⟨rfl, rfl⟩
  edgeWeight_eq_of_isLink hK hlink x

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

private theorem iso_of_nv_two {G₁ G₂ : ConcreteDiagram}
    (h1v : G₁.nv = 2) (h2v : G₂.nv = 2) (he : G₁.ne = G₂.ne) :
    Nonempty (DiagramIso G₁ G₂) := by
  refine ⟨DiagramIso.mkFin (finCongr (h1v.trans h2v.symm)) (finCongr he) fun e x y ↦ ?_⟩
  rw [isLink_iff_ne_of_nv_two h1v, isLink_iff_ne_of_nv_two h2v]
  simp

private def bananaLocal (k : ℕ) (hk : 0 < k) : ConcreteDiagram :=
  mkEndsDiagram hk (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2)) (fun _ ↦ by decide)
    (mkEndsGraph_connected_two hk _ _ (fun _ ↦ by decide))

private theorem bananaLocal_nv (k : ℕ) (hk : 0 < k) : (bananaLocal k hk).nv = 2 := by rfl
private theorem bananaLocal_ne (k : ℕ) (hk : 0 < k) : (bananaLocal k hk).ne = k := by rfl

private theorem bananaLocal_arity (k : ℕ) (hk : 0 < k) (v : Fin 2) :
    (bananaLocal k hk).arity v = k := by
  have har := mkEndsDiagram_arity hk (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))
    (fun _ ↦ by decide) (mkEndsGraph_connected_two hk _ _ (fun _ ↦ by decide)) v
  change (mkEndsDiagram hk (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2)) (fun _ ↦ by decide)
    (mkEndsGraph_connected_two hk _ _ (fun _ ↦ by decide))).arity v = k
  rw [har]
  have huniv : (Finset.univ.filter fun _ : Fin k ↦ (0 : Fin 2) = v ∨ (1 : Fin 2) = v) =
      Finset.univ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases v <;> simp
  rw [huniv, Finset.card_univ, Fintype.card_fin]

private theorem concreteBanana_nv (k : ℕ) (hk : 0 < k) : (concreteBanana k hk).nv = 2 := by
  have h := multiNorm_countingMapRaw (concreteBanana k hk).toFeynmanDiagram
  rw [countingMapRaw_mk, concreteBanana_countingMapRaw, multiNorm_single,
    FeynmanDiagram.numVertices_mk] at h
  exact h.symm

private theorem concreteBanana_ne (k : ℕ) (hk : 0 < k) : (concreteBanana k hk).ne = k := by
  have h := multiEdgeSum_countingMapRaw (concreteBanana k hk).toFeynmanDiagram
  rw [countingMapRaw_mk, concreteBanana_countingMapRaw, multiEdgeSum_single,
    FeynmanDiagram.numEdges_mk] at h
  omega

private theorem bananaLocal_toFeynmanDiagram (k : ℕ) (hk : 0 < k) :
    (bananaLocal k hk).toFeynmanDiagram = (concreteBanana k hk).toFeynmanDiagram :=
  ConcreteDiagram.toFeynmanDiagram_eq_iff.mpr
    (iso_of_nv_two rfl (concreteBanana_nv k hk) (concreteBanana_ne k hk).symm)

/-! ### Concrete Diagrams from Sections 1–2 -/

public section

/-- Concrete representative of the 1-edge single-propagator diagram `\FGI`. -/
def concreteFGI : ConcreteDiagram :=
  concreteBanana 1 (by omega)

/-- Isomorphism class of the 1-edge single-propagator diagram `\FGI`. -/
def fgi : FeynmanDiagram :=
  concreteFGI.toFeynmanDiagram

/-- Concrete representative of the 2-edge bubble diagram `\YII`. -/
def concreteYII : ConcreteDiagram :=
  concreteBanana 2 (by omega)

/-- Isomorphism class of the 2-edge bubble diagram `\YII`. -/
def yII : FeynmanDiagram :=
  concreteYII.toFeynmanDiagram

/-- Endpoint maps for `concreteFGIItwice`: edges `(0,1)` twice and `(1,2)` twice. -/
private def fgIItwiceEndA : Fin 4 → Fin 3 := ![0, 0, 1, 1]
private def fgIItwiceEndB : Fin 4 → Fin 3 := ![1, 1, 2, 2]

/-- Concrete representative of `\FGIItwice` (3 vertices, 4 edges). -/
def concreteFGIItwice : ConcreteDiagram :=
  mkEndsDiagram (by omega) fgIItwiceEndA fgIItwiceEndB (fun e ↦ by fin_cases e <;> decide)
    (mkEndsGraph_connected_three fgIItwiceEndA fgIItwiceEndB
      ⟨0, Or.inl ⟨rfl, rfl⟩⟩ ⟨2, Or.inl ⟨rfl, rfl⟩⟩)

/-- Isomorphism class of `\FGIItwice`. -/
def fgIItwice : FeynmanDiagram :=
  concreteFGIItwice.toFeynmanDiagram

/-- Endpoint maps for `concreteFGVI`: edges `(0,1) x 2`, `(1,2) x 2`, `(0,2) x 2`. -/
private def fgVIEndA : Fin 6 → Fin 3 := ![0, 0, 1, 1, 0, 0]
private def fgVIEndB : Fin 6 → Fin 3 := ![1, 1, 2, 2, 2, 2]

/-- Concrete representative of `\FGVI` (3 vertices, 6 edges). -/
def concreteFGVI : ConcreteDiagram :=
  mkEndsDiagram (by omega) fgVIEndA fgVIEndB (fun e ↦ by fin_cases e <;> decide)
    (mkEndsGraph_connected_three fgVIEndA fgVIEndB
      ⟨0, Or.inl ⟨rfl, rfl⟩⟩ ⟨2, Or.inl ⟨rfl, rfl⟩⟩)

/-- Isomorphism class of `\FGVI`. -/
def fgVI : FeynmanDiagram :=
  concreteFGVI.toFeynmanDiagram

/-- Endpoint maps for `concreteFGIIIplus`: edges `(1,2) x 3`, `(0,1)`, `(0,2)`. -/
private def fgIIIplusEndA : Fin 5 → Fin 3 := ![1, 1, 1, 0, 0]
private def fgIIIplusEndB : Fin 5 → Fin 3 := ![2, 2, 2, 1, 2]

/-- Concrete representative of `\FGIIIplus` (3 vertices, 5 edges: `(1,2) x 3, (0,1), (0,2)`). -/
def concreteFGIIIplus : ConcreteDiagram :=
  mkEndsDiagram (by omega) fgIIIplusEndA fgIIIplusEndB (fun e ↦ by fin_cases e <;> decide)
    (mkEndsGraph_connected_three fgIIIplusEndA fgIIIplusEndB
      ⟨3, Or.inl ⟨rfl, rfl⟩⟩ ⟨0, Or.inl ⟨rfl, rfl⟩⟩)

/-- Isomorphism class of `\FGIIIplus`. -/
def fgIIIplus : FeynmanDiagram :=
  concreteFGIIIplus.toFeynmanDiagram

/-- Endpoint maps for `concreteISOL`: edges `(0,1) x 2`, `(0,2) x 2`, `(1,2)`. -/
private def isoLEndA : Fin 5 → Fin 3 := ![0, 0, 0, 0, 1]
private def isoLEndB : Fin 5 → Fin 3 := ![1, 1, 2, 2, 2]

/-- Concrete representative of `\ISOL` (3 vertices, 5 edges). -/
def concreteISOL : ConcreteDiagram :=
  mkEndsDiagram (by omega) isoLEndA isoLEndB (fun e ↦ by fin_cases e <;> decide)
    (mkEndsGraph_connected_three isoLEndA isoLEndB
      ⟨0, Or.inl ⟨rfl, rfl⟩⟩ ⟨4, Or.inl ⟨rfl, rfl⟩⟩)

/-- Isomorphism class of `\ISOL`. -/
def isoL : FeynmanDiagram :=
  concreteISOL.toFeynmanDiagram

/-- Endpoint maps for `concreteISOR`: edges `(0,2) x 2`, `(1,2) x 2`, `(0,1)`. -/
private def isoREndA : Fin 5 → Fin 3 := ![0, 0, 1, 1, 0]
private def isoREndB : Fin 5 → Fin 3 := ![2, 2, 2, 2, 1]

/-- Concrete representative of `\ISOR` (3 vertices, 5 edges). -/
def concreteISOR : ConcreteDiagram :=
  mkEndsDiagram (by omega) isoREndA isoREndB (fun e ↦ by fin_cases e <;> decide)
    (mkEndsGraph_connected_three isoREndA isoREndB
      ⟨4, Or.inl ⟨rfl, rfl⟩⟩ ⟨2, Or.inl ⟨rfl, rfl⟩⟩)

/-- Isomorphism class of `\ISOR`. -/
def isoR : FeynmanDiagram :=
  concreteISOR.toFeynmanDiagram

theorem concreteFGI_def : concreteFGI = concreteBanana 1 (by omega) := by rfl
theorem fgi_def : fgi = concreteFGI.toFeynmanDiagram := by rfl
theorem concreteYII_def : concreteYII = concreteBanana 2 (by omega) := by rfl
theorem yII_def : yII = concreteYII.toFeynmanDiagram := by rfl
theorem fgIItwice_def : fgIItwice = concreteFGIItwice.toFeynmanDiagram := by rfl
theorem fgVI_def : fgVI = concreteFGVI.toFeynmanDiagram := by rfl
theorem fgIIIplus_def : fgIIIplus = concreteFGIIIplus.toFeynmanDiagram := by rfl
theorem isoL_def : isoL = concreteISOL.toFeynmanDiagram := by rfl
theorem isoR_def : isoR = concreteISOR.toFeynmanDiagram := by rfl

@[simp] theorem concreteFGIItwice_nv : concreteFGIItwice.nv = 3 := by rfl
@[simp] theorem concreteFGIItwice_ne : concreteFGIItwice.ne = 4 := by rfl
@[simp] theorem concreteFGVI_nv : concreteFGVI.nv = 3 := by rfl
@[simp] theorem concreteFGVI_ne : concreteFGVI.ne = 6 := by rfl
@[simp] theorem concreteFGIIIplus_nv : concreteFGIIIplus.nv = 3 := by rfl
@[simp] theorem concreteFGIIIplus_ne : concreteFGIIIplus.ne = 5 := by rfl
@[simp] theorem concreteISOL_nv : concreteISOL.nv = 3 := by rfl
@[simp] theorem concreteISOL_ne : concreteISOL.ne = 5 := by rfl
@[simp] theorem concreteISOR_nv : concreteISOR.nv = 3 := by rfl
@[simp] theorem concreteISOR_ne : concreteISOR.ne = 5 := by rfl

private theorem mkEnds_iso_of_pairs {nv₁ ne₁ nv₂ ne₂ : ℕ}
    {eA₁ eB₁ : Fin ne₁ → Fin nv₁} {eA₂ eB₂ : Fin ne₂ → Fin nv₂}
    (vE : Fin nv₁ ≃ Fin nv₂) (eE : Fin ne₁ ≃ Fin ne₂)
    (h : ∀ e, (vE (eA₁ e) = eA₂ (eE e) ∧ vE (eB₁ e) = eB₂ (eE e)) ∨
      (vE (eA₁ e) = eB₂ (eE e) ∧ vE (eB₁ e) = eA₂ (eE e))) (e : Fin ne₁) (x y : Fin nv₁) :
    ((x = eA₁ e ∧ y = eB₁ e) ∨ (x = eB₁ e ∧ y = eA₁ e)) ↔
      ((vE x = eA₂ (eE e) ∧ vE y = eB₂ (eE e)) ∨
       (vE x = eB₂ (eE e) ∧ vE y = eA₂ (eE e))) := by
  rcases h e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [← h1, ← h2, vE.injective.eq_iff]
  · simp only [← h1, ← h2, vE.injective.eq_iff]
    exact or_comm

private def fg3pVEquiv : Fin concreteFGIIIplus.nv ≃ Fin 3 := finCongr concreteFGIIIplus_nv
private def fg3pEEquiv : Fin concreteFGIIIplus.ne ≃ Fin 5 := finCongr concreteFGIIIplus_ne

private theorem concreteFGIIIplus_isLink_iff (e : Fin 5) (u w : Fin 3) :
    concreteFGIIIplus.graph.IsLink (fg3pEEquiv.symm e) (fg3pVEquiv.symm u) (fg3pVEquiv.symm w) ↔
      (u = fgIIIplusEndA e ∧ w = fgIIIplusEndB e) ∨
      (u = fgIIIplusEndB e ∧ w = fgIIIplusEndA e) := by
  rfl

private theorem concreteFGIIIplus_arity (v : Fin 3) :
    concreteFGIIIplus.arity (fg3pVEquiv.symm v) = if v = 0 then 2 else 4 := by
  change (mkEndsDiagram _ fgIIIplusEndA fgIIIplusEndB _ _).arity v = _
  rw [mkEndsDiagram_arity]
  fin_cases v <;> decide

private theorem fgIII_eq_mk_bananaLocal : fgIII = (bananaLocal 3 (by omega)).toFeynmanDiagram := by
  rw [← fgIII.out_eq, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  have hnv : fgIII.out.nv = 2 := by
    have h := multiNorm_countingMapRaw fgIII.out.toFeynmanDiagram
    rw [FeynmanDiagram.numVertices_mk, fgIII.out_eq, countingMapRaw_fgIII,
      multiNorm_single] at h
    exact h.symm
  have hne : fgIII.out.ne = 3 := by
    have h := multiEdgeSum_countingMapRaw fgIII.out.toFeynmanDiagram
    rw [FeynmanDiagram.numEdges_mk, fgIII.out_eq, countingMapRaw_fgIII,
      multiEdgeSum_single] at h
    omega
  exact iso_of_nv_two hnv rfl hne

private theorem yII_eq_mk_bananaLocal : yII = (bananaLocal 2 (by omega)).toFeynmanDiagram :=
  (bananaLocal_toFeynmanDiagram 2 (by omega)).symm

private theorem fgi_eq_mk_bananaLocal : fgi = (bananaLocal 1 (by omega)).toFeynmanDiagram :=
  (bananaLocal_toFeynmanDiagram 1 (by omega)).symm

/-! ### Non-Diagrams, Isomorphisms, Counting Maps, Symmetry Factors, and Degrees -/

/-- A loopless graph on one vertex with all `Fin ne` indices active as edges must have `ne = 0`
(excluding `\FGLoop` from vacuum Feynman diagrams). -/
theorem loopless_one_vertex_empty {ne : ℕ} (G : Graph (Fin 1) (Fin ne))
    (hE : G.edgeSet = Set.univ) (hloop : G.Loopless) : ne = 0 := by
  by_contra hne
  have hpos : 0 < ne := Nat.pos_of_ne_zero hne
  let e : Fin ne := ⟨0, hpos⟩
  have he : e ∈ G.edgeSet := hE ▸ Set.mem_univ e
  obtain ⟨u, v, huv⟩ := (G.edge_mem_iff_exists_isLink e).mp he
  have hsub : u = v := Subsingleton.elim u v
  rw [hsub, Graph.isLink_self_iff] at huv
  exact hloop.not_isLoopAt e v huv

/-- Explicit isomorphism between `\ISOL` and `\ISOR` via the vertex transposition `0 ↔ 2`. -/
theorem isoL_eq_isoR : isoL = isoR := by
  rw [isoL_def, isoR_def, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  let vE : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let eE : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 1 3
  refine ⟨DiagramIso.mkFin ((finCongr concreteISOL_nv).trans (vE.trans
    (finCongr concreteISOR_nv).symm)) ((finCongr concreteISOL_ne).trans (eE.trans
      (finCongr concreteISOR_ne).symm)) fun e x y ↦ ?_⟩
  change ((x = isoLEndA e ∧ y = isoLEndB e) ∨ (x = isoLEndB e ∧ y = isoLEndA e)) ↔
    ((vE x = isoREndA (eE e) ∧ vE y = isoREndB (eE e)) ∨
     (vE x = isoREndB (eE e) ∧ vE y = isoREndA (eE e)))
  refine mkEnds_iso_of_pairs vE eE (fun e ↦ ?_) e x y
  fin_cases e <;> right <;>
    simp [vE, eE, Equiv.swap_apply_def, isoLEndA, isoLEndB, isoREndA, isoREndB]

/-- The counting map of `\FGIIIplus` is `z_2 z_4^2`. -/
theorem countingMap_fgIIIplus :
    (countingMap fgIIIplus).1 = Finsupp.single 2 1 + Finsupp.single 4 2 := by
  rw [fgIIIplus_def, countingMap_val, countingMapRaw_mk, ConcreteDiagram.countingMapRaw_def]
  rw [Fintype.sum_equiv fg3pVEquiv _ (fun v : Fin 3 ↦
    Finsupp.single (concreteFGIIIplus.arity (fg3pVEquiv.symm v)) 1) (fun _ ↦ by simp)]
  simp only [Fin.sum_univ_three, concreteFGIIIplus_arity]
  norm_num
  rw [add_assoc, ← Finsupp.single_add]

/-- Symmetry factor `S_\mathbf{F}(\FGI) = 2`. -/
@[simp]
theorem symmFactorF_fgi : symmFactorF fgi = 2 := by
  rw [fgi_def, symmFactorF_mk, concreteFGI_def, concreteBanana_symmFactor]
  decide

/-- Symmetry factor `S_\mathbf{F}(\YII) = 4`. -/
@[simp]
theorem symmFactorF_yII : symmFactorF yII = 4 := by
  rw [yII_def, symmFactorF_mk, concreteYII_def, concreteBanana_symmFactor]
  decide

private def fg3pVPerm (φ : DiagramAut concreteFGIIIplus) : Equiv.Perm (Fin 3) :=
  Equiv.permCongr fg3pVEquiv (DiagramIso.vEquiv φ)

private def fg3pEPerm (φ : DiagramAut concreteFGIIIplus) : Equiv.Perm (Fin 5) :=
  Equiv.permCongr fg3pEEquiv (DiagramIso.eEquiv φ)

private theorem fg3pEPerm_symm (φ : DiagramAut concreteFGIIIplus) :
    fg3pEPerm φ.symm = (fg3pEPerm φ).symm := by
  refine Equiv.ext fun x ↦ ?_
  apply (fg3pEPerm φ).injective
  rw [Equiv.apply_symm_apply]
  simp [fg3pEPerm, Equiv.permCongr_apply, DiagramIso.eEquiv_symm]

private theorem fgIIIplus_vPerm_zero (φ : DiagramAut concreteFGIIIplus) :
    fg3pVPerm φ 0 = 0 := by
  have h := DiagramIso.arity_map φ (fg3pVEquiv.symm 0)
  have himg : DiagramIso.vEquiv φ (fg3pVEquiv.symm 0) = fg3pVEquiv.symm (fg3pVPerm φ 0) := by
    simp [fg3pVPerm, Equiv.permCongr_apply]
  rw [himg, concreteFGIIIplus_arity, concreteFGIIIplus_arity] at h
  simp only [↓reduceIte] at h
  by_contra hne
  simp [hne] at h

private theorem fgIIIplus_ePerm_lt_three (φ : DiagramAut concreteFGIIIplus) (i : Fin 3) :
    (fg3pEPerm φ ⟨i.1, by omega⟩).1 < 3 := by
  have h0 : fg3pVPerm φ 0 = 0 := fgIIIplus_vPerm_zero φ
  have hv1 : fg3pVPerm φ 1 ≠ 0 := fun h ↦ by
    have := (fg3pVPerm φ).injective (h.trans h0.symm); exact absurd this (by decide)
  have hv2 : fg3pVPerm φ 2 ≠ 0 := fun h ↦ by
    have := (fg3pVPerm φ).injective (h.trans h0.symm); exact absurd this (by decide)
  have hlink : concreteFGIIIplus.graph.IsLink (fg3pEEquiv.symm ⟨i.1, by omega⟩)
      (fg3pVEquiv.symm 1) (fg3pVEquiv.symm 2) := by
    rw [concreteFGIIIplus_isLink_iff]
    rcases i with ⟨k, hk⟩
    interval_cases k <;> exact Or.inl ⟨rfl, rfl⟩
  have hmap := (DiagramIso.map_isLink_fin_iff φ (fg3pEEquiv.symm ⟨i.1, by omega⟩)
    (fg3pVEquiv.symm 1) (fg3pVEquiv.symm 2)).mpr hlink
  have heqE : DiagramIso.eEquiv φ (fg3pEEquiv.symm ⟨i.1, by omega⟩) =
      fg3pEEquiv.symm (fg3pEPerm φ ⟨i.1, by omega⟩) := by
    simp [fg3pEPerm, Equiv.permCongr_apply]
  have heq1 : DiagramIso.vEquiv φ (fg3pVEquiv.symm 1) = fg3pVEquiv.symm (fg3pVPerm φ 1) := by
    simp [fg3pVPerm, Equiv.permCongr_apply]
  have heq2 : DiagramIso.vEquiv φ (fg3pVEquiv.symm 2) = fg3pVEquiv.symm (fg3pVPerm φ 2) := by
    simp [fg3pVPerm, Equiv.permCongr_apply]
  rw [heqE, heq1, heq2, concreteFGIIIplus_isLink_iff] at hmap
  have hne3 : fg3pEPerm φ ⟨i.1, by omega⟩ ≠ 3 := fun h3 ↦ by
    rw [h3] at hmap
    rcases hmap with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 hv1
    · exact absurd h2 hv2
  have hne4 : fg3pEPerm φ ⟨i.1, by omega⟩ ≠ 4 := fun h4 ↦ by
    rw [h4] at hmap
    rcases hmap with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 hv1
    · exact absurd h2 hv2
  have hlt := (fg3pEPerm φ ⟨i.1, by omega⟩).2
  have h3' : (fg3pEPerm φ ⟨i.1, by omega⟩).1 ≠ 3 := fun hv ↦ hne3 (Fin.ext hv)
  have h4' : (fg3pEPerm φ ⟨i.1, by omega⟩).1 ≠ 4 := fun hv ↦ hne4 (Fin.ext hv)
  omega

private noncomputable def fgIIIplusAutEquiv :
    DiagramAut concreteFGIIIplus ≃ Bool × Equiv.Perm (Fin 3) :=
  let permOf (φ : DiagramAut concreteFGIIIplus) : Fin 3 → Fin 3 :=
    fun i ↦ ⟨(fg3pEPerm φ ⟨i.1, by omega⟩).1, fgIIIplus_ePerm_lt_three φ i⟩
  let toE (σ : Equiv.Perm (Fin 3)) (b : Bool) : Equiv.Perm (Fin 5) :=
    let f : Fin 5 → Fin 5 := fun e ↦
      if h : e.1 < 3 then ⟨(σ ⟨e.1, h⟩).1, by omega⟩
      else if e = 3 then (if b then 4 else 3) else (if b then 3 else 4)
    let g : Fin 5 → Fin 5 := fun e ↦
      if h : e.1 < 3 then ⟨(σ.symm ⟨e.1, h⟩).1, by omega⟩
      else if e = 3 then (if b then 4 else 3) else (if b then 3 else 4)
    { toFun := f
      invFun := g
      left_inv := fun e ↦ by
        fin_cases e <;> first | (simp [f, g]; done) | (cases b <;> simp [f, g])
      right_inv := fun e ↦ by
        fin_cases e <;> first | (simp [f, g]; done) | (cases b <;> simp [f, g]) }
  { toFun := fun φ ↦
      (decide (fg3pVPerm φ 1 = 2),
        { toFun := permOf φ
          invFun := permOf φ.symm
          left_inv := fun i ↦ Fin.ext (by
            change (fg3pEPerm φ.symm ⟨(fg3pEPerm φ ⟨i.1, by omega⟩).1,
              by have := fgIIIplus_ePerm_lt_three φ i; omega⟩).1 = i.1
            have hfin : (⟨(fg3pEPerm φ ⟨i.1, by omega⟩).1,
                by have := fgIIIplus_ePerm_lt_three φ i; omega⟩ : Fin 5) =
                fg3pEPerm φ ⟨i.1, by omega⟩ := Fin.ext rfl
            rw [hfin, fg3pEPerm_symm, Equiv.symm_apply_apply])
          right_inv := fun i ↦ Fin.ext (by
            change (fg3pEPerm φ ⟨(fg3pEPerm φ.symm ⟨i.1, by omega⟩).1,
              by have := fgIIIplus_ePerm_lt_three φ.symm i; omega⟩).1 = i.1
            have hfin : (⟨(fg3pEPerm φ.symm ⟨i.1, by omega⟩).1,
                by have := fgIIIplus_ePerm_lt_three φ.symm i; omega⟩ : Fin 5) =
                fg3pEPerm φ.symm ⟨i.1, by omega⟩ := Fin.ext rfl
            rw [hfin, fg3pEPerm_symm, Equiv.apply_symm_apply]) })
    invFun := fun p ↦
      let vE : Equiv.Perm (Fin 3) := if p.1 then Equiv.swap 1 2 else Equiv.refl _
      let eE : Equiv.Perm (Fin 5) := toE p.2 p.1
      DiagramIso.mkFin (fg3pVEquiv.trans (vE.trans fg3pVEquiv.symm))
        (fg3pEEquiv.trans (eE.trans fg3pEEquiv.symm)) fun e x y ↦ by
          change ((x = fgIIIplusEndA e ∧ y = fgIIIplusEndB e) ∨
              (x = fgIIIplusEndB e ∧ y = fgIIIplusEndA e)) ↔
            ((vE x = fgIIIplusEndA (eE e) ∧ vE y = fgIIIplusEndB (eE e)) ∨
             (vE x = fgIIIplusEndB (eE e) ∧ vE y = fgIIIplusEndA (eE e)))
          have h012 : ∀ k : Fin 3, fgIIIplusEndA ⟨k.1, by omega⟩ = 1 ∧
              fgIIIplusEndB ⟨k.1, by omega⟩ = 2 := fun k ↦ by
            rcases k with ⟨m, hm⟩; interval_cases m <;> exact ⟨rfl, rfl⟩
          have hswap0 : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
            Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
          refine mkEnds_iso_of_pairs vE eE (fun e ↦ ?_) e x y
          rcases e with ⟨m, hm⟩
          by_cases hm3 : m < 3
          · have hmj : (⟨m, hm⟩ : Fin 5) = ⟨(⟨m, hm3⟩ : Fin 3).1, by omega⟩ := rfl
            have heE : eE ⟨(⟨m, hm3⟩ : Fin 3).1, by omega⟩ =
                ⟨(p.2 ⟨m, hm3⟩).1, by omega⟩ := by simp [eE, toE, hm3]
            rw [hmj, heE, (h012 (p.2 ⟨m, hm3⟩)).1, (h012 (p.2 ⟨m, hm3⟩)).2,
              (h012 ⟨m, hm3⟩).1, (h012 ⟨m, hm3⟩).2]
            cases hb : p.1
            · left; simp [vE, hb]
            · right; simp [vE, hb]
          · interval_cases m <;> cases hb : p.1 <;> left
            · simp [vE, eE, toE, hb, fgIIIplusEndA, fgIIIplusEndB]
            · simp [vE, eE, toE, hb, hswap0, fgIIIplusEndA, fgIIIplusEndB]
            · simp [vE, eE, toE, hb, fgIIIplusEndA, fgIIIplusEndB]
            · simp [vE, eE, toE, hb, hswap0, fgIIIplusEndA, fgIIIplusEndB]
    left_inv := fun φ ↦ by
      have h0 := fgIIIplus_vPerm_zero φ
      have hv1_ne : fg3pVPerm φ 1 ≠ 0 := fun h ↦ by
        have := (fg3pVPerm φ).injective (h.trans h0.symm); exact absurd this (by decide)
      have hv2_ne : fg3pVPerm φ 2 ≠ 0 := fun h ↦ by
        have := (fg3pVPerm φ).injective (h.trans h0.symm); exact absurd this (by decide)
      have hv12 : fg3pVPerm φ 1 ≠ fg3pVPerm φ 2 := fun h ↦ by
        have := (fg3pVPerm φ).injective h; exact absurd this (by decide)
      have hm3 := (DiagramIso.map_isLink_fin_iff φ (fg3pEEquiv.symm 3) (fg3pVEquiv.symm 0)
        (fg3pVEquiv.symm 1)).mpr (by rw [concreteFGIIIplus_isLink_iff]; left; decide)
      have hm4 := (DiagramIso.map_isLink_fin_iff φ (fg3pEEquiv.symm 4) (fg3pVEquiv.symm 0)
        (fg3pVEquiv.symm 2)).mpr (by rw [concreteFGIIIplus_isLink_iff]; left; decide)
      have hvEq : ∀ v : Fin 3, DiagramIso.vEquiv φ (fg3pVEquiv.symm v) =
          fg3pVEquiv.symm (fg3pVPerm φ v) := fun _ ↦ by simp [fg3pVPerm, Equiv.permCongr_apply]
      have heEq : ∀ e : Fin 5, DiagramIso.eEquiv φ (fg3pEEquiv.symm e) =
          fg3pEEquiv.symm (fg3pEPerm φ e) := fun _ ↦ by simp [fg3pEPerm, Equiv.permCongr_apply]
      rw [heEq 3, hvEq 0, hvEq 1, h0, concreteFGIIIplus_isLink_iff] at hm3
      rw [heEq 4, hvEq 0, hvEq 2, h0, concreteFGIIIplus_isLink_iff] at hm4
      have hcases : (fg3pVPerm φ 1 = 2 ∧ fg3pVPerm φ 2 = 1) ∨
          (fg3pVPerm φ 1 = 1 ∧ fg3pVPerm φ 2 = 2) := by
        rcases h1 : fg3pVPerm φ 1 with ⟨a, ha⟩
        rcases h2 : fg3pVPerm φ 2 with ⟨b, hb⟩
        have ha0 : a ≠ 0 := fun h ↦ hv1_ne (h1 ▸ Fin.ext h)
        have hb0 : b ≠ 0 := fun h ↦ hv2_ne (h2 ▸ Fin.ext h)
        have hab : a ≠ b := fun h ↦ hv12 (h1 ▸ h2 ▸ Fin.ext h)
        interval_cases a <;> interval_cases b <;> simp at ha0 hb0 hab ⊢
      have hswap0 : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      refine DiagramIso.ext_fin ?_ ?_
      · rw [DiagramIso.vEquiv_mkFin]
        apply Equiv.ext; intro x
        obtain ⟨k, rfl⟩ := fg3pVEquiv.symm.surjective x
        rw [hvEq k]
        apply congrArg fg3pVEquiv.symm
        rcases k with ⟨m, hm⟩
        rcases hcases with ⟨h12, h21⟩ | ⟨h11, h22⟩
        · interval_cases m <;> simp [h0, h12, h21, hswap0]
        · interval_cases m <;> simp [h0, h11, h22]
      · rw [DiagramIso.eEquiv_mkFin]
        apply Equiv.ext; intro e
        obtain ⟨k, rfl⟩ := fg3pEEquiv.symm.surjective e
        rw [heEq k]
        apply congrArg fg3pEEquiv.symm
        rcases k with ⟨m, hm⟩
        interval_cases m
        · rfl
        · rfl
        · rfl
        · rcases hcases with ⟨h12, _⟩ | ⟨h11, _⟩
          · rw [h12] at hm3
            have he3 : fg3pEPerm φ 3 = 4 := by
              rcases h3 : fg3pEPerm φ 3 with ⟨n, hn⟩; rw [h3] at hm3
              interval_cases n <;> simp [fgIIIplusEndA, fgIIIplusEndB] at hm3 ⊢
            simp [toE, h12, he3]
          · rw [h11] at hm3
            have he3 : fg3pEPerm φ 3 = 3 := by
              rcases h3 : fg3pEPerm φ 3 with ⟨n, hn⟩; rw [h3] at hm3
              interval_cases n <;> simp [fgIIIplusEndA, fgIIIplusEndB] at hm3 ⊢
            simp [toE, h11, he3]
        · rcases hcases with ⟨h12, h21⟩ | ⟨h11, h22⟩
          · rw [h21] at hm4
            have he4 : fg3pEPerm φ 4 = 3 := by
              rcases h4 : fg3pEPerm φ 4 with ⟨n, hn⟩; rw [h4] at hm4
              interval_cases n <;> simp [fgIIIplusEndA, fgIIIplusEndB] at hm4 ⊢
            simp [toE, h12, he4]
          · rw [h22] at hm4
            have he4 : fg3pEPerm φ 4 = 4 := by
              rcases h4 : fg3pEPerm φ 4 with ⟨n, hn⟩; rw [h4] at hm4
              interval_cases n <;> simp [fgIIIplusEndA, fgIIIplusEndB] at hm4 ⊢
            simp [toE, h11, he4]
    right_inv := fun ⟨b, σ⟩ ↦ by
      refine Prod.ext ?_ ?_
      · cases b <;> simp [fg3pVPerm, Equiv.permCongr_apply]
      · ext i
        fin_cases i <;>
          simp [permOf, fg3pEPerm, Equiv.permCongr_apply, toE] }

/-- Symmetry factor `S_\mathbf{F}(\FGIIIplus) = 12`. -/
@[simp]
theorem symmFactorF_fgIIIplus : symmFactorF fgIIIplus = 12 := by
  rw [fgIIIplus_def, symmFactorF_mk, concreteSymmFactor_def]
  let _ := DiagramAut.instFintypeDiagramAut concreteFGIIIplus
  rw [Fintype.card_congr fgIIIplusAutEquiv, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_perm, Fintype.card_fin]
  decide

/-- Degree of `\FGI` in `\Phi^4_3` (`d = 3`, `\ell = -1`) is `2`. -/
theorem diagramDeg_fgi_phi43 : diagramDeg 3 (-1) fgi = 2 := by
  rw [fgi_eq_mk_bananaLocal, diagramDeg_def, FeynmanDiagram.numEdges_mk,
    FeynmanDiagram.numVertices_mk]
  change (-1 : ℝ) * (1 : ℕ) + (3 : ℕ) * ((2 - 1 : ℕ) : ℝ) = 2
  norm_num

/-- Degree of `\YII` in `\Phi^4_3` (`d = 3`, `\ell = -1`) is `1`. -/
theorem diagramDeg_yII_phi43 : diagramDeg 3 (-1) yII = 1 := by
  rw [yII_eq_mk_bananaLocal, diagramDeg_def, FeynmanDiagram.numEdges_mk,
    FeynmanDiagram.numVertices_mk]
  change (-1 : ℝ) * (2 : ℕ) + (3 : ℕ) * ((2 - 1 : ℕ) : ℝ) = 1
  norm_num

/-- Degree of `\FGIII` in `\Phi^4_3` (`d = 3`, `\ell = -1`) is `0`. -/
theorem diagramDeg_fgIII_phi43 : diagramDeg 3 (-1) fgIII = 0 := by
  rw [diagramDeg_eq_multiDeg, multiDeg_def, countingMap_fgIII, multiEdgeSum_single,
    multiNorm_single]
  norm_num

/-- Degree of `\FGIIIplus` in `\Phi^4_3` (`d = 3`, `\ell = -1`) is `1`. -/
theorem diagramDeg_fgIIIplus_phi43 : diagramDeg 3 (-1) fgIIIplus = 1 := by
  rw [fgIIIplus_def, diagramDeg_def, FeynmanDiagram.numEdges_mk, FeynmanDiagram.numVertices_mk,
    concreteFGIIIplus_ne, concreteFGIIIplus_nv]
  norm_num

/-- `\FGIII` lies in the divergent class `\mathbf{F}_-` for `\Phi^4_3` (`d = 3`, `\ell = -1`). -/
theorem isNegDegDiagram_fgIII_phi43 : IsNegDegDiagram 3 (-1) fgIII := by
  rw [isNegDegDiagram_iff, diagramDeg_fgIII_phi43]

/-- `\FGI` does not lie in `\mathbf{F}_-` for `\Phi^4_3`. -/
theorem not_isNegDegDiagram_fgi_phi43 : ¬ IsNegDegDiagram 3 (-1) fgi := by
  rw [isNegDegDiagram_iff, diagramDeg_fgi_phi43]
  norm_num

/-- `\YII` does not lie in `\mathbf{F}_-` for `\Phi^4_3`. -/
theorem not_isNegDegDiagram_yII_phi43 : ¬ IsNegDegDiagram 3 (-1) yII := by
  rw [isNegDegDiagram_iff, diagramDeg_yII_phi43]
  norm_num

/-- `\FGIIIplus` does not lie in `\mathbf{F}_-` for `\Phi^4_3`. -/
theorem not_isNegDegDiagram_fgIIIplus_phi43 : ¬ IsNegDegDiagram 3 (-1) fgIIIplus := by
  rw [isNegDegDiagram_iff, diagramDeg_fgIIIplus_phi43]
  norm_num

/-! ### Exact Valuation Integrals and Divergence Degree (`prop:divergence_degree`) -/

private theorem piF_mkEndsDiagram {d nv ne : ℕ} (hnePos : 0 < ne)
    (endA endB : Fin ne → Fin nv) (hne : ∀ e, endA e ≠ endB e)
    (hconn : (mkEndsGraph endA endB).Connected)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : ∀ z, K (-z) = K z) :
    piF Λ K hK (mkEndsDiagram hnePos endA endB hne hconn).toFeynmanDiagram =
      ∫ x in Set.pi Set.univ (fun _ : Fin nv ↦ Λ),
        ∏ e : Fin ne, K (x (endA e) - x (endB e)) := by
  rw [piF_mk, concretePiF_eq_setIntegral_prod]
  change (∫ x in Set.pi Set.univ (fun _ : Fin nv ↦ Λ),
      ∏ e : Fin ne, edgeWeight K (mkEndsDiagram hnePos endA endB hne hconn) x e) =
    ∫ x in Set.pi Set.univ (fun _ : Fin nv ↦ Λ), ∏ e : Fin ne, K (x (endA e) - x (endB e))
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact Finset.prod_congr rfl fun e _ ↦ mkEndsDiagram_edgeWeight hK x e

/-- Exact valuation integral for `\FGIII` over `\Lambda^2`. -/
theorem piF_fgIII_eq {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) :
    piF Λ K hK fgIII =
      ∫ x in Set.pi Set.univ (fun _ : Fin 2 ↦ Λ), K (x 0 - x 1) ^ 3 := by
  rw [fgIII_eq_mk_bananaLocal, bananaLocal, piF_mkEndsDiagram]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Fin.prod_univ_three]
  ring

/-- Exact valuation integral for `\FGIII` over `\Lambda \times \Lambda`. -/
theorem piF_fgIII_eq_prod {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) :
    piF Λ K hK fgIII = ∫ p in Λ ×ˢ Λ, K (p.1 - p.2) ^ 3 := by
  rw [piF_fgIII_eq]
  let E := EuclideanSpace ℝ (Fin d)
  let Φ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ E)
  have hmp : MeasurePreserving Φ volume volume := volume_preserving_piFinTwo (fun _ : Fin 2 ↦ E)
  have hpre : Φ ⁻¹' (Λ ×ˢ Λ) = Set.pi Set.univ (fun _ : Fin 2 ↦ Λ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two, Φ, MeasurableEquiv.piFinTwo_apply]
  rw [← hmp.setIntegral_preimage_emb Φ.measurableEmbedding
    (fun p : E × E ↦ K (p.1 - p.2) ^ 3) (Λ ×ˢ Λ), hpre]
  rfl

/-- Exact valuation integral for `\FGIItwice` over `\Lambda^3`. -/
theorem piF_fgIItwice_eq {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) :
    piF Λ K hK fgIItwice =
      ∫ x in Set.pi Set.univ (fun _ : Fin 3 ↦ Λ), K (x 0 - x 1) ^ 2 * K (x 1 - x 2) ^ 2 := by
  rw [fgIItwice_def, concreteFGIItwice, piF_mkEndsDiagram]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Fin.prod_univ_four]
  change K (x 0 - x 1) * K (x 0 - x 1) * K (x 1 - x 2) * K (x 1 - x 2) = _
  ring

/-- Exact valuation integral for `\FGVI` over `\Lambda^3`. -/
theorem piF_fgVI_eq {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) :
    piF Λ K hK fgVI =
      ∫ x in Set.pi Set.univ (fun _ : Fin 3 ↦ Λ),
        K (x 0 - x 1) ^ 2 * K (x 1 - x 2) ^ 2 * K (x 2 - x 0) ^ 2 := by
  rw [fgVI_def, concreteFGVI, piF_mkEndsDiagram]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Fin.prod_univ_six]
  change K (x 0 - x 1) * K (x 0 - x 1) * K (x 1 - x 2) * K (x 1 - x 2) *
    K (x 0 - x 2) * K (x 0 - x 2) = _
  rw [show K (x 0 - x 2) = K (x 2 - x 0) from by rw [← hK (x 2 - x 0), neg_sub]]
  ring

/-- Exact valuation integral for `\FGIIIplus` over `\Lambda^3`. -/
theorem piF_fgIIIplus_eq {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) :
    piF Λ K hK fgIIIplus =
      ∫ x in Set.pi Set.univ (fun _ : Fin 3 ↦ Λ),
        K (x 0 - x 1) * K (x 1 - x 2) ^ 3 * K (x 2 - x 0) := by
  rw [fgIIIplus_def, concreteFGIIIplus, piF_mkEndsDiagram]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Fin.prod_univ_five]
  change K (x 1 - x 2) * K (x 1 - x 2) * K (x 1 - x 2) * K (x 0 - x 1) * K (x 0 - x 2) = _
  rw [show K (x 0 - x 2) = K (x 2 - x 0) from by rw [← hK (x 2 - x 0), neg_sub]]
  ring

/-- Positive subgraph degree certificate for `\YII` in `\Phi^4_3` (`d = 3`, `\ell = -1`). -/
theorem hasPosSubgraphDeg_yII_phi43 : yII.HasPosSubgraphDeg 3 (-1) := by
  rw [yII_eq_mk_bananaLocal, FeynmanDiagram.hasPosSubgraphDeg_mk,
    hasPosSubgraphDeg_iff_forall_nonempty]
  intro S hS
  rw [subgraphDeg_def]
  have hScard : S.card ≤ 2 :=
    (Finset.card_le_univ S).trans (by rw [Fintype.card_fin, bananaLocal_ne])
  have hVcard : 2 ≤ (activeVerts (bananaLocal 2 (by omega)) S).card :=
    two_le_card_activeVerts hS
  have hS_real : (S.card : ℝ) ≤ 2 := by exact_mod_cast hScard
  have hV_real : (1 : ℝ) ≤ (((activeVerts (bananaLocal 2 (by omega)) S).card - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ (activeVerts (bananaLocal 2 (by omega)) S).card - 1 by omega)
  norm_num
  linarith

/-- Boundedness of `\Pi_{\mathbf{F}}(\YII)` in `\Phi^4_3` via `prop:divergence_degree`. -/
theorem piF_yII_phi43_bounded {Λ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΛ_meas : MeasurableSet Λ) (hΛ_bdd : Bornology.IsBounded Λ)
    {K : EuclideanSpace ℝ (Fin 3) → ℝ} (hK_meas : Measurable K) (hK_symm : ∀ z, K (-z) = K z)
    {C : ℝ} (hC : 0 ≤ C)
    (hK_bound : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → |K (x - y)| ≤ C * ‖x - y‖ ^ (-1 : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ |piF Λ K hK_symm yII| ≤ B :=
  piF_bounded_of_hasPosSubgraphDeg (by omega) (-1) hΛ_meas hΛ_bdd hK_meas hK_symm hC hK_bound yII
    hasPosSubgraphDeg_yII_phi43

/-- Positive subgraph degree certificate for `\FGIItwice` in `\Phi^4_3` (`d = 3`, `\ell = -1`). -/
theorem hasPosSubgraphDeg_fgIItwice_phi43 : fgIItwice.HasPosSubgraphDeg 3 (-1) := by
  rw [fgIItwice_def, FeynmanDiagram.hasPosSubgraphDeg_mk, hasPosSubgraphDeg_iff_forall_nonempty]
  intro S hS
  rw [subgraphDeg_def]
  have hV_ge : 2 ≤ (activeVerts concreteFGIItwice S).card := two_le_card_activeVerts hS
  have hV_le : (activeVerts concreteFGIItwice S).card ≤ 3 := by
    simpa [concreteFGIItwice_nv] using Finset.card_le_univ (activeVerts concreteFGIItwice S)
  by_cases hV3 : (activeVerts concreteFGIItwice S).card = 3
  · have hScard : S.card ≤ 4 := by
      simpa [concreteFGIItwice_ne] using Finset.card_le_univ S
    have hS_real : (S.card : ℝ) ≤ 4 := by exact_mod_cast hScard
    have hV_real : (((activeVerts concreteFGIItwice S).card - 1 : ℕ) : ℝ) = 2 := by
      exact_mod_cast (by omega : (activeVerts concreteFGIItwice S).card - 1 = 2)
    norm_num
    linarith
  · have hV2 : (activeVerts concreteFGIItwice S).card = 2 := by omega
    let eV := finCongr concreteFGIItwice_nv
    let eE := finCongr concreteFGIItwice_ne
    have hv1 : eV.symm 1 ∈ activeVerts concreteFGIItwice S := by
      obtain ⟨e, he⟩ := hS
      refine mem_activeVerts.mpr ⟨e, he, ?_⟩
      obtain ⟨k, rfl⟩ := eE.symm.surjective e
      fin_cases k
      · exact ⟨eV.symm 0, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨eV.symm 0, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨eV.symm 2, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨eV.symm 2, Or.inl ⟨rfl, rfl⟩⟩
    have h0or2 : eV.symm 0 ∉ activeVerts concreteFGIItwice S ∨
        eV.symm 2 ∉ activeVerts concreteFGIItwice S := by
      by_contra hboth
      push Not at hboth
      have hsub : {eV.symm 0, eV.symm 1, eV.symm 2} ⊆ activeVerts concreteFGIItwice S := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hboth.1
        · exact hv1
        · exact hboth.2
      have hcard3 : ({eV.symm 0, eV.symm 1, eV.symm 2} :
          Finset (Fin concreteFGIItwice.nv)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact eV.symm.injective.ne (by decide)
        · simp [eV.symm.injective.eq_iff]
      have := Finset.card_le_card hsub
      omega
    have hS_le2 : S.card ≤ 2 := by
      rcases h0or2 with h0 | h2
      · have hsub : S ⊆ {eE.symm 2, eE.symm 3} := by
          intro e he
          obtain ⟨k, rfl⟩ := eE.symm.surjective e
          fin_cases k
          · exact absurd (mem_activeVerts.mpr ⟨eE.symm 0, he,
              ⟨eV.symm 1, Or.inl ⟨rfl, rfl⟩⟩⟩) h0
          · exact absurd (mem_activeVerts.mpr ⟨eE.symm 1, he,
              ⟨eV.symm 1, Or.inl ⟨rfl, rfl⟩⟩⟩) h0
          · simp
          · simp
        exact le_trans (Finset.card_le_card hsub) (Finset.card_pair (eE.symm.injective.ne
          (by decide))).le
      · have hsub : S ⊆ {eE.symm 0, eE.symm 1} := by
          intro e he
          obtain ⟨k, rfl⟩ := eE.symm.surjective e
          fin_cases k
          · simp
          · simp
          · exact absurd (mem_activeVerts.mpr ⟨eE.symm 2, he,
              ⟨eV.symm 1, Or.inr ⟨rfl, rfl⟩⟩⟩) h2
          · exact absurd (mem_activeVerts.mpr ⟨eE.symm 3, he,
              ⟨eV.symm 1, Or.inr ⟨rfl, rfl⟩⟩⟩) h2
        exact le_trans (Finset.card_le_card hsub) (Finset.card_pair (eE.symm.injective.ne
          (by decide))).le
    have hS_real : (S.card : ℝ) ≤ 2 := by exact_mod_cast hS_le2
    have hV_real : (1 : ℝ) ≤ (((activeVerts concreteFGIItwice S).card - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ (activeVerts concreteFGIItwice S).card - 1 by omega)
    norm_num
    linarith

/-- Boundedness of `\Pi_{\mathbf{F}}(\FGIItwice)` in `\Phi^4_3` via `prop:divergence_degree`. -/
theorem piF_fgIItwice_phi43_bounded {Λ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΛ_meas : MeasurableSet Λ) (hΛ_bdd : Bornology.IsBounded Λ)
    {K : EuclideanSpace ℝ (Fin 3) → ℝ} (hK_meas : Measurable K) (hK_symm : ∀ z, K (-z) = K z)
    {C : ℝ} (hC : 0 ≤ C)
    (hK_bound : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → |K (x - y)| ≤ C * ‖x - y‖ ^ (-1 : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ |piF Λ K hK_symm fgIItwice| ≤ B :=
  piF_bounded_of_hasPosSubgraphDeg (by omega) (-1) hΛ_meas hΛ_bdd hK_meas hK_symm hC hK_bound
    fgIItwice hasPosSubgraphDeg_fgIItwice_phi43

/-! ### Coproduct and Antipode Example on `\FGIIIplus` in `\Phi^4_3` -/

private def blockFGIIIplus : Finset (Fin concreteFGIIIplus.nv) :=
  {fg3pVEquiv.symm 1, fg3pVEquiv.symm 2}

private theorem blockFGIIIplus_card : blockFGIIIplus.card = 2 := by
  rw [blockFGIIIplus, Finset.card_pair (fg3pVEquiv.symm.injective.ne (by decide))]

private theorem mem_blockFGIIIplus_iff (v : Fin 3) :
    fg3pVEquiv.symm v ∈ blockFGIIIplus ↔ v = 1 ∨ v = 2 := by
  simp [blockFGIIIplus, fg3pVEquiv.symm.injective.eq_iff]

private theorem blockFGIIIplus_valid :
    IsConnectedVertexBlock concreteFGIIIplus blockFGIIIplus := by
  rw [isConnectedVertexBlock_iff]
  refine ⟨by rw [blockFGIIIplus_card], ?_⟩
  rw [Graph.connected_iff_forall_reachable]
  have hv1 : fg3pVEquiv.symm 1 ∈ (blockFGIIIplus : Set (Fin concreteFGIIIplus.nv)) :=
    Finset.mem_coe.mpr ((mem_blockFGIIIplus_iff 1).mpr (Or.inl rfl))
  have hv2 : fg3pVEquiv.symm 2 ∈ (blockFGIIIplus : Set (Fin concreteFGIIIplus.nv)) :=
    Finset.mem_coe.mpr ((mem_blockFGIIIplus_iff 2).mpr (Or.inr rfl))
  have h12 : (concreteFGIIIplus.graph.induce
      (blockFGIIIplus : Set (Fin concreteFGIIIplus.nv))).IsLink
      (fg3pEEquiv.symm 0) (fg3pVEquiv.symm 1) (fg3pVEquiv.symm 2) := by
    rw [Graph.induce_isLink]
    exact ⟨(concreteFGIIIplus_isLink_iff 0 1 2).mpr (Or.inl ⟨rfl, rfl⟩), hv1, hv2⟩
  refine ⟨⟨fg3pVEquiv.symm 1, by rw [Graph.vertexSet_induce]; exact hv1⟩, fun a b ha hb ↦ ?_⟩
  rw [Graph.vertexSet_induce] at ha hb
  obtain ⟨ka, rfl⟩ := fg3pVEquiv.symm.surjective a
  obtain ⟨kb, rfl⟩ := fg3pVEquiv.symm.surjective b
  have hka : ka = 1 ∨ ka = 2 := (mem_blockFGIIIplus_iff ka).mp (Finset.mem_coe.mp ha)
  have hkb : kb = 1 ∨ kb = 2 := (mem_blockFGIIIplus_iff kb).mp (Finset.mem_coe.mp hb)
  rcases hka with rfl | rfl <;> rcases hkb with rfl | rfl
  · exact Graph.Reachable.refl (by rw [Graph.vertexSet_induce]; exact hv1)
  · exact h12.reachable
  · exact h12.symm.reachable
  · exact Graph.Reachable.refl (by rw [Graph.vertexSet_induce]; exact hv2)

private def subforestFGIIIplus : AdmissibleSubforest concreteFGIIIplus where
  blocks := {blockFGIIIplus}
  blocks_nonempty := Finset.singleton_nonempty _
  blocks_valid := fun V hV ↦ (Finset.mem_singleton.mp hV) ▸ blockFGIIIplus_valid
  blocks_disjoint := by
    rw [Finset.coe_singleton]
    exact Set.pairwiseDisjoint_singleton _ _
  not_full := fun h ↦ by
    have hmem : fg3pVEquiv.symm 0 ∈ blockFGIIIplus := by
      have : blockFGIIIplus ∈ ({Finset.univ} : Finset (Finset (Fin concreteFGIIIplus.nv))) := by
        rw [← h]; exact Finset.mem_singleton_self _
      rw [Finset.mem_singleton.mp this]
      exact Finset.mem_univ _
    rw [mem_blockFGIIIplus_iff] at hmem
    rcases hmem with h0 | h0 <;> exact absurd h0 (by decide)

private theorem inducedEdges_blockFGIIIplus :
    inducedEdges concreteFGIIIplus blockFGIIIplus =
      {fg3pEEquiv.symm 0, fg3pEEquiv.symm 1, fg3pEEquiv.symm 2} := by
  ext e
  obtain ⟨k, rfl⟩ := fg3pEEquiv.symm.surjective e
  have hlink := (concreteFGIIIplus_isLink_iff k (fgIIIplusEndA k) (fgIIIplusEndB k)).mpr
    (Or.inl ⟨rfl, rfl⟩)
  rw [mem_inducedEdges_of_isLink hlink]
  simp only [Finset.mem_insert, Finset.mem_singleton, fg3pEEquiv.symm.injective.eq_iff,
    mem_blockFGIIIplus_iff]
  fin_cases k <;> decide

private theorem inducedEdges_blockFGIIIplus_card :
    (inducedEdges concreteFGIIIplus blockFGIIIplus).card = 3 := by
  rw [inducedEdges_blockFGIIIplus, Finset.card_insert_of_notMem, Finset.card_pair]
  · exact fg3pEEquiv.symm.injective.ne (by decide)
  · simp [fg3pEEquiv.symm.injective.eq_iff]

private theorem extractedForest_subforestFGIIIplus :
    subforestFGIIIplus.extractedForest = Finsupp.single fgIII 1 := by
  let _ : Unique subforestFGIIIplus.blocks :=
    ⟨⟨⟨blockFGIIIplus, by simp [subforestFGIIIplus]⟩⟩,
      fun ⟨V, hV⟩ ↦ Subtype.ext (by simpa [subforestFGIIIplus] using hV)⟩
  rw [AdmissibleSubforest.extractedForest_def, Fintype.sum_unique]
  change Finsupp.single (inducedSubdiagram concreteFGIIIplus blockFGIIIplus
    blockFGIIIplus_valid).toFeynmanDiagram 1 = Finsupp.single fgIII 1
  congr 1
  rw [fgIII_eq_mk_bananaLocal, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  exact iso_of_nv_two (by rw [inducedSubdiagram_nv, blockFGIIIplus_card]) rfl
    (by rw [inducedSubdiagram_ne, inducedEdges_blockFGIIIplus_card, bananaLocal_ne])

private theorem contractEdges_subforestFGIIIplus :
    contractEdges concreteFGIIIplus subforestFGIIIplus =
      {fg3pEEquiv.symm 3, fg3pEEquiv.symm 4} := by
  ext e
  obtain ⟨k, rfl⟩ := fg3pEEquiv.symm.surjective e
  have hlink := (concreteFGIIIplus_isLink_iff k (fgIIIplusEndA k) (fgIIIplusEndB k)).mpr
    (Or.inl ⟨rfl, rfl⟩)
  rw [mem_contractEdges_of_isLink hlink]
  simp only [subforestFGIIIplus, Finset.mem_singleton, forall_eq, mem_blockFGIIIplus_iff,
    Finset.mem_insert, fg3pEEquiv.symm.injective.eq_iff]
  fin_cases k <;> decide

private theorem contract_subforestFGIIIplus :
    (contract concreteFGIIIplus subforestFGIIIplus).toFeynmanDiagram = yII := by
  have hnv : (contract concreteFGIIIplus subforestFGIIIplus).nv = 2 := by
    have hge := (contract concreteFGIIIplus subforestFGIIIplus).two_le_nv
    have hlt := (contract_nv_lt concreteFGIIIplus subforestFGIIIplus).trans_eq
      concreteFGIIIplus_nv
    omega
  have hne : (contract concreteFGIIIplus subforestFGIIIplus).ne = 2 := by
    have hc := Fintype.card_congr (contract_edgeEquiv concreteFGIIIplus subforestFGIIIplus)
    rw [Fintype.card_fin, Fintype.card_coe, contractEdges_subforestFGIIIplus,
      Finset.card_pair (fg3pEEquiv.symm.injective.ne (by decide))] at hc
    exact hc
  rw [yII_eq_mk_bananaLocal, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  exact iso_of_nv_two hnv rfl (by rw [hne, bananaLocal_ne])

private theorem unique_negDegAdmissibleSubforest_fgIIIplus_phi43
    {S : AdmissibleSubforest concreteFGIIIplus}
    (hneg : IsNegDegForest 3 (-1) S.extractedForest) :
    S = subforestFGIIIplus := by
  obtain ⟨V, hV⟩ := S.blocks_nonempty
  have hV_ge : 2 ≤ V.card := (isConnectedVertexBlock_iff.mp (S.blocks_valid V hV)).1
  have hV_lt : V.card < 3 := (S.block_card_lt hV).trans_eq concreteFGIIIplus_nv
  have hV2 : V.card = 2 := by omega
  have hblocks : S.blocks = {V} := by
    ext W
    refine ⟨fun hW ↦ Finset.mem_singleton.mpr ?_, fun hW ↦ (Finset.mem_singleton.mp hW) ▸ hV⟩
    by_contra hne
    have hdisj : Disjoint W V := S.blocks_disjoint hW hV hne
    have hW_ge : 2 ≤ W.card := (isConnectedVertexBlock_iff.mp (S.blocks_valid W hW)).1
    have hunion : (W ∪ V).card ≤ 3 :=
      (Finset.card_le_univ (W ∪ V)).trans (by rw [Fintype.card_fin, concreteFGIIIplus_nv])
    rw [Finset.card_union_of_disjoint hdisj] at hunion
    omega
  have hdeg : IsNegDegDiagram 3 (-1)
      (inducedSubdiagram concreteFGIIIplus V (S.blocks_valid V hV)).toFeynmanDiagram :=
    (AdmissibleSubforest.isNegDegForest_extractedForest_iff 3 (-1) S).mp hneg V hV
  rw [isNegDegDiagram_iff, diagramDeg_def, FeynmanDiagram.numEdges_mk,
    FeynmanDiagram.numVertices_mk, inducedSubdiagram_ne, inducedSubdiagram_nv, hV2] at hdeg
  have hE_ge : 3 ≤ (inducedEdges concreteFGIIIplus V).card := by
    by_contra hlt
    push Not at hlt
    have hle : ((inducedEdges concreteFGIIIplus V).card : ℝ) ≤ 2 := by
      exact_mod_cast Nat.le_pred_of_lt hlt
    have hconst : ((3 : ℕ) : ℝ) * (((2 - 1 : ℕ) : ℝ)) = 3 := by norm_num
    rw [hconst] at hdeg
    linarith
  have h1 : fg3pVEquiv.symm 1 ∈ V := by
    by_contra hnot1
    have hsub : inducedEdges concreteFGIIIplus V ⊆ {fg3pEEquiv.symm 4} := by
      intro e he
      obtain ⟨k, rfl⟩ := fg3pEEquiv.symm.surjective e
      have hlink := (concreteFGIIIplus_isLink_iff k (fgIIIplusEndA k) (fgIIIplusEndB k)).mpr
        (Or.inl ⟨rfl, rfl⟩)
      rw [mem_inducedEdges_of_isLink hlink] at he
      fin_cases k
      · exact absurd he.1 hnot1
      · exact absurd he.1 hnot1
      · exact absurd he.1 hnot1
      · exact absurd he.2 hnot1
      · exact Finset.mem_singleton_self _
    have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    omega
  have h2 : fg3pVEquiv.symm 2 ∈ V := by
    by_contra hnot2
    have hsub : inducedEdges concreteFGIIIplus V ⊆ {fg3pEEquiv.symm 3} := by
      intro e he
      obtain ⟨k, rfl⟩ := fg3pEEquiv.symm.surjective e
      have hlink := (concreteFGIIIplus_isLink_iff k (fgIIIplusEndA k) (fgIIIplusEndB k)).mpr
        (Or.inl ⟨rfl, rfl⟩)
      rw [mem_inducedEdges_of_isLink hlink] at he
      fin_cases k
      · exact absurd he.2 hnot2
      · exact absurd he.2 hnot2
      · exact absurd he.2 hnot2
      · exact Finset.mem_singleton_self _
      · exact absurd he.2 hnot2
    have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    omega
  have hsubV : blockFGIIIplus ⊆ V := by
    intro x hx
    simp only [blockFGIIIplus, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hVeq : blockFGIIIplus = V :=
    Finset.eq_of_subset_of_card_le hsubV (by rw [blockFGIIIplus_card, hV2])
  exact AdmissibleSubforest.ext (hblocks.trans (by simp [subforestFGIIIplus, hVeq]))

/-- Reduced extraction-contraction coproduct of `\FGIIIplus` in `\Phi^4_3`. -/
theorem deltaF_fgIIIplus_phi43 :
    deltaF 3 (-1) fgIIIplus = MvPolynomial.X fgIII ⊗ₜ[ℝ] MvPolynomial.X yII := by
  classical
  have hsubNeg : IsNegDegForest 3 (-1) subforestFGIIIplus.extractedForest := by
    rw [extractedForest_subforestFGIIIplus, isNegDegForest_iff]
    refine ⟨Finsupp.single_ne_zero.mpr one_ne_zero, fun Γ hΓ ↦ ?_⟩
    exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hΓ)) ▸ isNegDegDiagram_fgIII_phi43
  rw [fgIIIplus_def, deltaF_mk, concreteDeltaF_def]
  rw [Finset.sum_eq_single subforestFGIIIplus
    (fun S _ hne ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (unique_negDegAdmissibleSubforest_fgIIIplus_phi43 h) hne)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hsubNeg hn, extractedForest_subforestFGIIIplus,
    forestMonomialF_single_one, contract_subforestFGIIIplus]

/-- Unprojected full coproduct `\Delta_\mathbf{F}^-` of `\FGIIIplus` in `\Phi^4_3`. -/
theorem deltaFMinusUnproj_fgIIIplus_phi43 :
    deltaFMinusUnproj 3 (-1) fgIIIplus =
      1 ⊗ₜ[ℝ] MvPolynomial.X fgIIIplus + MvPolynomial.X fgIIIplus ⊗ₜ[ℝ] 1 +
        MvPolynomial.X fgIII ⊗ₜ[ℝ] MvPolynomial.X yII := by
  rw [deltaFMinusUnproj_def, deltaF_fgIIIplus_phi43]

/-- Projected full coproduct `\Delta_\mathbf{F}^-` of `\FGIIIplus` in `\Phi^4_3` (where
`\pi_\mathbf{F}^-(\FGIIIplus) = 0`). -/
theorem deltaFMinus_fgIIIplus_phi43 :
    deltaFMinus 3 (-1) fgIIIplus =
      1 ⊗ₜ[ℝ] MvPolynomial.X fgIIIplus + MvPolynomial.X fgIII ⊗ₜ[ℝ] MvPolynomial.X yII := by
  rw [deltaFMinus_def, projNegF_X_of_not_negDeg not_isNegDegDiagram_fgIIIplus_phi43,
    TensorProduct.zero_tmul, add_zero, deltaF_fgIIIplus_phi43]

/-- Reduced coproduct `\Delta_\mathbf{F}(\FGIII) = 0` in `\Phi^4_3`. -/
theorem deltaF_fgIII_phi43 : deltaF 3 (-1) fgIII = 0 := by
  rw [fgIII_eq_mk_bananaLocal, deltaF_mk, concreteDeltaF_def]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  obtain ⟨V, hV⟩ := S.blocks_nonempty
  have h1 := (isConnectedVertexBlock_iff.mp (S.blocks_valid V hV)).1
  have h2 := (S.block_card_lt hV).trans_eq (bananaLocal_nv 3 (by omega))
  omega

/-- Twisted antipode `\mathcal{A}_\mathbf{F}(\FGIII) = -\FGIII` in `\Phi^4_3`. -/
theorem antipodeF_fgIII_phi43 :
    antipodeF 3 (-1) (MvPolynomial.X fgIII) = -MvPolynomial.X fgIII := by
  rw [antipodeF_X_of_negDeg isNegDegDiagram_fgIII_phi43, deltaF_fgIII_phi43, map_zero, map_zero,
    sub_zero]

/-- Twisted antipode `\mathcal{A}_\mathbf{F}(\FGIIIplus) = 0` in `\Phi^4_3` (since
`\deg \FGIIIplus = 1 > 0`, so `\FGIIIplus \notin \mathbf{F}_-`). -/
theorem antipodeF_fgIIIplus_phi43 :
    antipodeF 3 (-1) (MvPolynomial.X fgIIIplus) = 0 :=
  antipodeF_X_of_not_negDeg not_isNegDegDiagram_fgIIIplus_phi43

/-- Recursive antipode formula applied to `\FGIIIplus` in `\Phi^4_3` (`L1775`). -/
theorem antipodeF_rec_fgIIIplus_phi43 :
    -MvPolynomial.X fgIIIplus -
      mulF (Algebra.TensorProduct.map (antipodeF 3 (-1)) (AlgHom.id ℝ DiagramForestAlg)
        (deltaF 3 (-1) fgIIIplus)) =
      -MvPolynomial.X fgIIIplus + MvPolynomial.X fgIII * MvPolynomial.X yII := by
  rw [deltaF_fgIIIplus_phi43, Algebra.TensorProduct.map_tmul, antipodeF_fgIII_phi43,
    AlgHom.id_apply, TensorProduct.neg_tmul, map_neg, mulF_tmul]
  ring

/-- **Note 4 (`L1775`)**: in `\Phi^4_3`, `\FGIIIplus` has degree `+1 > 0`
(`not_isNegDegDiagram_fgIIIplus_phi43`), so `\mathcal{A}_\mathbf{F}(\FGIIIplus) = 0`, which
differs from `-\FGIIIplus + \FGIII \tilde{\bullet}_\mathbf{F} \YII` obtained by applying the
`\mathbf{F}_-` recursion of `eq:antipode1` outside `\mathbf{F}_-`. -/
theorem antipodeF_fgIIIplus_phi43_ne_rec :
    antipodeF 3 (-1) (MvPolynomial.X fgIIIplus) ≠
      -MvPolynomial.X fgIIIplus + MvPolynomial.X fgIII * MvPolynomial.X yII := by
  have h1 : fgIII ≠ fgIIIplus := fun h ↦ by
    have hd := congrArg (diagramDeg 3 (-1)) h
    rw [diagramDeg_fgIII_phi43, diagramDeg_fgIIIplus_phi43] at hd
    norm_num at hd
  have h2 : yII ≠ fgIIIplus := fun h ↦ by
    have hv := congrArg FeynmanDiagram.numVertices h
    rw [yII_eq_mk_bananaLocal, fgIIIplus_def, FeynmanDiagram.numVertices_mk,
      FeynmanDiagram.numVertices_mk, bananaLocal_nv, concreteFGIIIplus_nv] at hv
    omega
  intro heq
  classical
  have hev := congrArg (MvPolynomial.eval fun Γ ↦ if Γ = fgIIIplus then (1 : ℝ) else 0) heq
  rw [antipodeF_fgIIIplus_phi43, map_zero, map_add, map_neg, map_mul,
    MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X] at hev
  simp [h1, h2] at hev

/-! ### Rule Insertion Example (`\FGIII \triangleright_{\mathcal{R}} \YII = 4 \FGIIIplus`) -/

/-- `\YII` obeys the `\Phi^4_3` arity rule `R = \{2, 4\}`. -/
theorem isRuleDiagram_yII_phi43 : IsRuleDiagram ({2, 4} : Set ℕ) yII := by
  rw [yII_eq_mk_bananaLocal, isRuleDiagram_mk_iff]
  intro v
  have hv : (bananaLocal 2 (by omega)).arity v = 2 :=
    bananaLocal_arity 2 (by omega) ⟨v.1, v.2⟩
  rw [hv]
  simp

/-- `\FGIIIplus` obeys the `\Phi^4_3` arity rule `R = \{2, 4\}`. -/
theorem isRuleDiagram_fgIIIplus_phi43 : IsRuleDiagram ({2, 4} : Set ℕ) fgIIIplus := by
  rw [fgIIIplus_def, isRuleDiagram_mk_iff]
  intro v
  obtain ⟨k, rfl⟩ := fg3pVEquiv.symm.surjective v
  rw [concreteFGIIIplus_arity]
  fin_cases k <;> simp

private def fgIIIYIIEmb (v : Fin 2) : Fin 1 ↪ Fin (bananaLocal 2 (by omega)).nv :=
  ⟨fun _ ↦ ⟨v.1, v.2⟩, fun a b _ ↦ Subsingleton.elim a b⟩

private def fgIIIYIIAttach (v : Fin 2) (p : Fin 2 × Fin 2) :
    SimGraftAttach (fun _ : Fin 1 ↦ bananaLocal 3 (by omega))
      (bananaLocal 2 (by omega)) (fgIIIYIIEmb v) :=
  fun _ e ↦ if e.1.1 = 0 then ⟨p.1.1, p.1.2⟩ else ⟨p.2.1, p.2.2⟩

private theorem graft_fgIII_yII_iso_fgIIIplus (v : Fin 2) (p : Fin 2 × Fin 2) (hne : p.1 ≠ p.2) :
    (simGraft (fun _ : Fin 1 ↦ bananaLocal 3 (by omega)) (bananaLocal 2 (by omega))
      (fgIIIYIIEmb v) (fgIIIYIIAttach v p)).toFeynmanDiagram = fgIIIplus := by
  let G₃ := bananaLocal 3 (by omega)
  let G₂ := bananaLocal 2 (by omega)
  let emb := fgIIIYIIEmb v
  let φ := fgIIIYIIAttach v p
  let e3V : Fin G₃.nv ≃ Fin 2 := finCongr (bananaLocal_nv 3 (by omega))
  let e3E : Fin G₃.ne ≃ Fin 3 := finCongr (bananaLocal_ne 3 (by omega))
  let e2V : Fin G₂.nv ≃ Fin 2 := finCongr (bananaLocal_nv 2 (by omega))
  let e2E : Fin G₂.ne ≃ Fin 2 := finCongr (bananaLocal_ne 2 (by omega))
  let vbar : Fin 2 := ⟨1 - v.1, by omega⟩
  have hvbar : vbar ≠ v := fun h ↦ by
    have := congrArg Fin.val h; change 1 - v.1 = v.1 at this; omega
  have hv_pair : ∀ x y : Fin G₂.nv, x ≠ y →
      (x = e2V.symm v ∧ y = e2V.symm vbar) ∨ (x = e2V.symm vbar ∧ y = e2V.symm v) := by
    intro x y hxy
    have hxv : x = e2V.symm v ∨ x = e2V.symm vbar := by
      rcases x with ⟨a, ha⟩; rcases v with ⟨c, hc⟩; have ha2 : a < 2 := ha
      simp only [Fin.ext_iff, e2V, vbar, finCongr_symm_apply, Fin.cast_mk]; omega
    have hyv : y = e2V.symm v ∨ y = e2V.symm vbar := by
      rcases y with ⟨b, hb⟩; rcases v with ⟨c, hc⟩; have hb2 : b < 2 := hb
      simp only [Fin.ext_iff, e2V, vbar, finCongr_symm_apply, Fin.cast_mk]; omega
    rcases hxv with rfl | rfl <;> rcases hyv with rfl | rfl <;>
      first | exact absurd rfl hxy | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  have hnot_cut : ∀ i : Fin 1, e2V.symm vbar ≠ emb i := fun i h ↦ by
    rw [Subsingleton.elim i 0] at h
    exact hvbar (Fin.ext (congrArg Fin.val h))
  let vRaw : Fin 3 ≃ SimGraftVertex (fun _ : Fin 1 ↦ G₃) G₂ emb :=
    { toFun := fun k ↦ match k with
        | 0 => Sum.inr ⟨e2V.symm vbar, hnot_cut⟩
        | 1 => Sum.inl ⟨0, e3V.symm p.1⟩
        | 2 => Sum.inl ⟨0, e3V.symm p.2⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨_, u⟩ => if u.1 = p.1.1 then 1 else 2
        | Sum.inr _ => 0
      left_inv := fun k ↦ by
        fin_cases k
        · rfl
        · change (if (e3V.symm p.1).1 = p.1.1 then (1 : Fin 3) else 2) = 1
          simp [e3V]
        · change (if (e3V.symm p.2).1 = p.1.1 then (1 : Fin 3) else 2) = 2
          have hne' : (e3V.symm p.2).1 ≠ p.1.1 := fun h ↦ hne.symm (Fin.ext h)
          simp [hne']
      right_inv := fun s ↦ by
        cases s with
        | inl iu =>
          rcases iu with ⟨i, u⟩
          rw [Subsingleton.elim i 0]
          dsimp only
          by_cases hup : u.1 = p.1.1
          · have hu1 : u = e3V.symm p.1 := Fin.ext hup
            simp only [hup, ↓reduceIte]
            rw [hu1]
          · have hu2 : u = e3V.symm p.2 := by
              rcases u with ⟨a, ha⟩; rcases p with ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
              have ha2 : a < 2 := ha
              have hbc : b ≠ c := fun h ↦ hne (Fin.ext h)
              exact Fin.ext (by change a = c; simp only at hup; omega)
            simp only [hup, ↓reduceIte]
            rw [hu2]
        | inr w =>
          rcases w with ⟨w, hw⟩
          have hwv : w = e2V.symm vbar := by
            rcases w with ⟨a, ha⟩; rcases v with ⟨c, hc⟩
            have ha2 : a < 2 := ha
            have hw0 : a ≠ c := fun h ↦ hw 0 (Fin.ext h)
            exact Fin.ext (by change a = 1 - c; omega)
          subst hwv; rfl }
  let eRaw : Fin 5 ≃ SimGraftEdge (fun _ : Fin 1 ↦ G₃) G₂ :=
    { toFun := fun k ↦
        if hk : k.1 < 3 then Sum.inl ⟨0, e3E.symm ⟨k.1, hk⟩⟩
        else if k.1 = 3 then Sum.inr (e2E.symm 0) else Sum.inr (e2E.symm 1)
      invFun := fun s ↦ match s with
        | Sum.inl ⟨_, e₃⟩ =>
          ⟨e₃.1, (e₃.2.trans_eq (bananaLocal_ne 3 (by omega))).trans (by decide)⟩
        | Sum.inr e₂ => if e₂.1 = 0 then 3 else 4
      left_inv := fun k ↦ by rcases k with ⟨m, hm⟩; interval_cases m <;> rfl
      right_inv := fun s ↦ by
        cases s with
        | inl ie =>
          rcases ie with ⟨i, e₃⟩
          rw [Subsingleton.elim i 0]
          obtain ⟨k, rfl⟩ := e3E.symm.surjective e₃
          fin_cases k <;> rfl
        | inr e₂ =>
          obtain ⟨k, rfl⟩ := e2E.symm.surjective e₂
          fin_cases k <;> rfl }
  let vE : Fin concreteFGIIIplus.nv ≃ Fin (simGraft (fun _ : Fin 1 ↦ G₃) G₂ emb φ).nv :=
    fg3pVEquiv.trans (vRaw.trans (simGraft_vertexEquiv (fun _ : Fin 1 ↦ G₃) G₂ emb φ).symm)
  let eE : Fin concreteFGIIIplus.ne ≃ Fin (simGraft (fun _ : Fin 1 ↦ G₃) G₂ emb φ).ne :=
    fg3pEEquiv.trans (eRaw.trans (simGraft_edgeEquiv (fun _ : Fin 1 ↦ G₃) G₂ emb φ).symm)
  have hend_eq : ∀ {e₀ : Fin G₂.ne} {x' : Fin G₂.nv} (hx' : G₂.graph.Inc e₀ x')
      (_ : x' = e2V.symm v),
      simGraftEndpoint (fun _ : Fin 1 ↦ G₃) G₂ emb φ e₀ x' hx' =
        Sum.inl ⟨0, if e₀.1 = 0 then e3V.symm p.1 else e3V.symm p.2⟩ := by
    intro e₀ x' hx' hx
    have hxe : x' = emb 0 := hx.trans (Fin.ext rfl)
    subst hxe
    rw [simGraftEndpoint_of_eq hx']
    rfl
  have hend_ne : ∀ {e₀ : Fin G₂.ne} {y' : Fin G₂.nv} (hy' : G₂.graph.Inc e₀ y')
      (_ : y' = e2V.symm vbar),
      simGraftEndpoint (fun _ : Fin 1 ↦ G₃) G₂ emb φ e₀ y' hy' =
        Sum.inr ⟨e2V.symm vbar, hnot_cut⟩ := by
    rintro e₀ _ hy' rfl
    exact simGraftEndpoint_of_ne hy' hnot_cut
  rw [eq_comm, fgIIIplus_def, ConcreteDiagram.toFeynmanDiagram_eq_iff]
  refine ⟨DiagramIso.mkFin vE eE fun e a b ↦ ?_⟩
  obtain ⟨ke, rfl⟩ := fg3pEEquiv.symm.surjective e
  obtain ⟨ka, rfl⟩ := fg3pVEquiv.symm.surjective a
  obtain ⟨kb, rfl⟩ := fg3pVEquiv.symm.surjective b
  rw [concreteFGIIIplus_isLink_iff, simGraft_isLink_iff]
  have heEq : simGraft_edgeEquiv (fun _ : Fin 1 ↦ G₃) G₂ emb φ (eE (fg3pEEquiv.symm ke)) =
      eRaw ke := by simp [eE]
  have haEq : simGraft_vertexEquiv (fun _ : Fin 1 ↦ G₃) G₂ emb φ (vE (fg3pVEquiv.symm ka)) =
      vRaw ka := by simp [vE]
  have hbEq : simGraft_vertexEquiv (fun _ : Fin 1 ↦ G₃) G₂ emb φ (vE (fg3pVEquiv.symm kb)) =
      vRaw kb := by simp [vE]
  rw [heEq, haEq, hbEq]
  have hlink_in : ∀ (e₃ : Fin 3),
      ((ka = 1 ∧ kb = 2) ∨ (ka = 2 ∧ kb = 1)) ↔
        ∃ u w : Fin G₃.nv, G₃.graph.IsLink (e3E.symm e₃) u w ∧
          vRaw ka = Sum.inl ⟨0, u⟩ ∧ vRaw kb = Sum.inl ⟨0, w⟩ := by
    intro e₃
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨e3V.symm p.1, e3V.symm p.2,
          (isLink_iff_ne_of_nv_two (bananaLocal_nv 3 (by omega)) (e3E.symm e₃) _ _).mpr
            (fun h ↦ hne (e3V.symm.injective h)), rfl, rfl⟩
      · exact ⟨e3V.symm p.2, e3V.symm p.1,
          (isLink_iff_ne_of_nv_two (bananaLocal_nv 3 (by omega)) (e3E.symm e₃) _ _).mpr
            (fun h ↦ hne.symm (e3V.symm.injective h)), rfl, rfl⟩
    · rintro ⟨u, w, huw, ha, hb⟩
      have huv : u ≠ w := G₃.ne_of_isLink huw
      fin_cases ka
      · exact absurd ha (by simp [vRaw])
      · fin_cases kb
        · exact absurd hb (by simp [vRaw])
        · exact absurd (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (ha.symm.trans hb))).2) huv
        · exact Or.inl ⟨rfl, rfl⟩
      · fin_cases kb
        · exact absurd hb (by simp [vRaw])
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (ha.symm.trans hb))).2) huv
  have hlink_out : ∀ (e₂ : Fin 2) (k1 : Fin 3)
      (hp : vRaw k1 = Sum.inl ⟨0, if e₂.1 = 0 then e3V.symm p.1 else e3V.symm p.2⟩),
      ((ka = 0 ∧ kb = k1) ∨ (ka = k1 ∧ kb = 0)) ↔
        ∃ x y : Fin G₂.nv, ∃ hxy : G₂.graph.IsLink (e2E.symm e₂) x y,
          vRaw ka = simGraftEndpoint (fun _ : Fin 1 ↦ G₃) G₂ emb φ
            (e2E.symm e₂) x hxy.inc_left ∧
          vRaw kb = simGraftEndpoint (fun _ : Fin 1 ↦ G₃) G₂ emb φ
            (e2E.symm e₂) y hxy.inc_right := by
    intro e₂ k1 hp
    have hval : (e2E.symm e₂).1 = e₂.1 := by simp [e2E]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨e2V.symm vbar, e2V.symm v,
          (isLink_iff_ne_of_nv_two (bananaLocal_nv 2 (by omega)) _ _ _).mpr
            (fun h ↦ hvbar (e2V.symm.injective h)), ?_, ?_⟩
        · exact (hend_ne _ rfl).symm
        · exact hp.trans (by rw [hend_eq _ rfl, hval])
      · refine ⟨e2V.symm v, e2V.symm vbar,
          (isLink_iff_ne_of_nv_two (bananaLocal_nv 2 (by omega)) _ _ _).mpr
            (fun h ↦ hvbar.symm (e2V.symm.injective h)), ?_, ?_⟩
        · exact hp.trans (by rw [hend_eq _ rfl, hval])
        · exact (hend_ne _ rfl).symm
    · rintro ⟨x, y, hxy, ha, hb⟩
      rcases hv_pair x y (G₂.ne_of_isLink hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hend_eq hxy.inc_left rfl, hval, ← hp] at ha
        rw [hend_ne hxy.inc_right rfl] at hb
        exact Or.inr ⟨vRaw.injective ha, vRaw.injective hb⟩
      · rw [hend_ne hxy.inc_left rfl] at ha
        rw [hend_eq hxy.inc_right rfl, hval, ← hp] at hb
        exact Or.inl ⟨vRaw.injective ha, vRaw.injective hb⟩
  fin_cases ke
  · simpa [fgIIIplusEndA, fgIIIplusEndB, eRaw] using hlink_in 0
  · simpa [fgIIIplusEndA, fgIIIplusEndB, eRaw] using hlink_in 1
  · simpa [fgIIIplusEndA, fgIIIplusEndB, eRaw] using hlink_in 2
  · simpa [fgIIIplusEndA, fgIIIplusEndB, eRaw] using hlink_out 0 1 rfl
  · simpa [fgIIIplusEndA, fgIIIplusEndB, eRaw] using hlink_out 1 2 rfl

private theorem projRuleF_graft_fgIII_yII (v : Fin 2) :
    projRuleF ({2, 4} : Set ℕ)
      (graftTrunk (cutVertex (bananaLocal 2 (by omega)) ⟨v.1, v.2⟩)
        (bananaLocal 3 (by omega))) =
      (2 : ℝ) • MvPolynomial.X fgIIIplus := by
  let G₃ := bananaLocal 3 (by omega)
  let G₂ := bananaLocal 2 (by omega)
  let emb := fgIIIYIIEmb v
  let e3V : Fin G₃.nv ≃ Fin 2 := finCongr (bananaLocal_nv 3 (by omega))
  let e2V : Fin G₂.nv ≃ Fin 2 := finCongr (bananaLocal_nv 2 (by omega))
  let e2E : Fin G₂.ne ≃ Fin 2 := finCongr (bananaLocal_ne 2 (by omega))
  let vbar : Fin 2 := ⟨1 - v.1, by omega⟩
  have hvbar : vbar ≠ v := fun h ↦ by
    have := congrArg Fin.val h; change 1 - v.1 = v.1 at this; omega
  have hinc_all : ∀ e : Fin 2, e2E.symm e ∈ G₂.incEdges (emb 0) := fun e ↦
    G₂.mem_incEdges.mpr ⟨e2V.symm vbar,
      (isLink_iff_ne_of_nv_two (bananaLocal_nv 2 (by omega)) (e2E.symm e)
        (emb 0) (e2V.symm vbar)).mpr (fun h ↦ hvbar.symm (Fin.ext (congrArg Fin.val h)))⟩
  let attachEquiv : SimGraftAttach (fun _ : Fin 1 ↦ G₃) G₂ emb ≃ Fin 2 × Fin 2 :=
    { toFun := fun φ ↦
        (e3V (φ 0 ⟨e2E.symm 0, hinc_all 0⟩), e3V (φ 0 ⟨e2E.symm 1, hinc_all 1⟩))
      invFun := fun p ↦ fgIIIYIIAttach v p
      left_inv := fun φ ↦ by
        funext i e
        rw [Subsingleton.elim i 0]
        rcases e with ⟨e, he⟩
        obtain ⟨k, rfl⟩ := e2E.symm.surjective e
        fin_cases k <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ rfl }
  rw [cutVertex_def, graftTrunk_def, map_sum]
  change (∑ φ : SimGraftAttach (fun _ : Fin 1 ↦ G₃) G₂ emb,
    projRuleF ({2, 4} : Set ℕ)
      (MvPolynomial.X (simGraft (fun _ : Fin 1 ↦ G₃) G₂ emb φ).toFeynmanDiagram)) = _
  rw [Fintype.sum_equiv attachEquiv _ (fun p ↦ projRuleF ({2, 4} : Set ℕ)
    (MvPolynomial.X (simGraft (fun _ : Fin 1 ↦ G₃) G₂ emb
      (attachEquiv.symm p)).toFeynmanDiagram))
    fun φ ↦ by rw [Equiv.symm_apply_apply]]
  have hnot_rule : ∀ p : Fin 2 × Fin 2, p.1 = p.2 →
      projRuleF ({2, 4} : Set ℕ)
        (MvPolynomial.X (simGraft (fun _ : Fin 1 ↦ G₃) G₂ emb
          (attachEquiv.symm p)).toFeynmanDiagram) = 0 := by
    intro p hp
    classical
    rw [projRuleF_X, ite_eq_right_iff]
    intro hrule
    rw [isRuleDiagram_mk_iff] at hrule
    have hmem := hrule ((simGraft_vertexEquiv (fun _ : Fin 1 ↦ G₃) G₂ emb
      (attachEquiv.symm p)).symm (Sum.inl ⟨0, e3V.symm p.1⟩))
    have har := simGraft_arity_inl (fun _ : Fin 1 ↦ G₃) G₂ emb
      (attachEquiv.symm p) 0 (e3V.symm p.1)
    have h3 : G₃.arity (e3V.symm p.1) = 3 := bananaLocal_arity 3 (by omega) p.1
    have hfilt : (Finset.univ.filter fun e : G₂.incEdges (emb 0) ↦
        attachEquiv.symm p 0 e = e3V.symm p.1) = Finset.univ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, attachEquiv,
        Equiv.coe_fn_symm_mk, fgIIIYIIAttach]
      split_ifs
      · rfl
      · exact Fin.ext (congrArg Fin.val hp.symm)
    have h2 : (Finset.univ : Finset (G₂.incEdges (emb 0))).card = 2 := by
      rw [Finset.card_univ, Fintype.card_coe, ← G₂.arity_eq_card_incEdges (emb 0)]
      exact bananaLocal_arity 2 (by omega) v
    rw [har, h3, hfilt, h2] at hmem
    simp at hmem
  have hrule_ok : ∀ p : Fin 2 × Fin 2, p.1 ≠ p.2 →
      projRuleF ({2, 4} : Set ℕ)
        (MvPolynomial.X (simGraft (fun _ : Fin 1 ↦ G₃) G₂ emb
          (attachEquiv.symm p)).toFeynmanDiagram) = MvPolynomial.X fgIIIplus := by
    intro p hp
    classical
    change projRuleF ({2, 4} : Set ℕ)
      (MvPolynomial.X (simGraft (fun _ : Fin 1 ↦ G₃) G₂ (fgIIIYIIEmb v)
        (fgIIIYIIAttach v p)).toFeynmanDiagram) = _
    rw [graft_fgIII_yII_iso_fgIIIplus v p hp, projRuleF_X,
      ite_eq_left_iff.mpr fun h ↦ absurd isRuleDiagram_fgIIIplus_phi43 h]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hnot_rule (0, 0) rfl, hrule_ok (0, 1) (by decide), hrule_ok (1, 0) (by decide),
    hnot_rule (1, 1) rfl]
  rw [zero_add, add_zero, two_smul]

/-- `\Phi^4_3` rule insertion example `\FGIII \triangleright_{\mathcal{R}} \YII = 4 \FGIIIplus`
with rule `R = \{2, 4\}` (`L1829–1854`). -/
theorem insertFRule_fgIII_yII_phi43 :
    insertFRule ({2, 4} : Set ℕ) fgIII yII = (4 : ℝ) • MvPolynomial.X fgIIIplus := by
  classical
  rw [insertFRule_def, ite_eq_left_iff.mpr fun h ↦ absurd isRuleDiagram_yII_phi43 h,
    fgIII_eq_mk_bananaLocal, yII_eq_mk_bananaLocal, insertFFull_mk, concreteInsertF_def,
    map_sum]
  change ∑ v : Fin 2, projRuleF ({2, 4} : Set ℕ)
    (graftTrunk (cutVertex (bananaLocal 2 (by omega)) ⟨v.1, v.2⟩)
      (bananaLocal 3 (by omega))) = _
  rw [Fin.sum_univ_two, projRuleF_graft_fgIII_yII 0, projRuleF_graft_fgIII_yII 1, ← add_smul]
  norm_num

end

end Papers.arxiv_2501_08151
