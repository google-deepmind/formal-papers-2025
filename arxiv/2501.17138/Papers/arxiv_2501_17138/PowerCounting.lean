module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v3),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Data.Rat.Cast.Order
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Graph.CycleMatroid
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Section 5: Feynman Multigraph Power Counting and Renormalizability Threshold
Section 5 of Giovani Peruzzo's *Useful trick to compute correlation functions of composite
operators* (`arXiv:2501.17138v3`) on `Graph α β` multigraphs under standard Lean axioms. -/

public section
namespace Papers.arxiv_2501_17138
open Graph Set
universe u v w

/-! ### 1. Superficial Degree of Divergence and Shared Counting Helpers -/

/-- Superficial degree of divergence $\delta = d L - 2 I_\phi$. -/
def superficialDegree (d L Iphi : ℕ) : ℤ := (d : ℤ) * L - 2 * Iphi
/-- Definitional unfolding of `superficialDegree`. -/
theorem superficialDegree_def (d L Iphi : ℕ) :
    superficialDegree d L Iphi = (d : ℤ) * L - 2 * Iphi := by rw [superficialDegree]

private noncomputable def sumOnVerts {α : Type u} {β : Type v} (G : Graph α β)
    (hV : Finite V(G)) (f : V(G) → ℕ) : ℕ := have : Fintype V(G) := .ofFinite _; ∑ v, f v
private theorem sumOnVerts_eq_sum {α : Type u} {β : Type v} (G : Graph α β)
    (hV : Finite V(G)) [Fintype V(G)] (f : V(G) → ℕ) : sumOnVerts G hV f = ∑ v, f v := by
  rw [sumOnVerts, Subsingleton.elim (Fintype.ofFinite V(G)) ‹Fintype V(G)›]
private theorem card_kind_split {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)]
    (k : V(G) → Bool) :
    {v : V(G) | k v = true}.ncard + {v : V(G) | k v = false}.ncard = V(G).ncard := by
  rw [← ncard_union_eq (disjoint_left.mpr fun _ h1 h2 ↦ by simp_all) (toFinite _) (toFinite _),
    show {v : V(G) | k v = true} ∪ {v : V(G) | k v = false} = univ by ext x; cases k x <;> simp,
    ncard_univ, Nat.card_coe_set_eq]

private theorem handshaking_restrict {α : Type u} {β : Type v} (G : Graph α β) (F : Set β)
    [hV : Finite V(G)] [Finite E(G)] (k : V(G) → Bool) (ext : V(G) → ℕ) (a b : ℕ)
    (hval : ∀ v : V(G), (G.restrict F).degree v + ext v = if k v then a else b) :
    2 * E(G.restrict F).ncard + sumOnVerts G hV ext =
      a * {v : V(G) | k v = true}.ncard + b * {v : V(G) | k v = false}.ncard := by
  classical
  let _ : Fintype V(G) := .ofFinite _
  let eV : V(G) ≃ V(G.restrict F) :=
    ⟨fun v ↦ ⟨v.1, by simp [v.2]⟩, fun v ↦ ⟨v.1, by simpa using v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Fintype V(G.restrict F) := Fintype.ofEquiv V(G) eV
  have : Finite E(G.restrict F) :=
    ((toFinite E(G)).subset Graph.restrict_le.edgeSet_mono).to_subtype
  have hdeg : ∑ v : V(G), (G.restrict F).degree v = 2 * E(G.restrict F).ncard :=
    (Fintype.sum_equiv eV _ _ fun _ ↦ rfl).trans sum_degree_eq_two_mul_ncard_edgeSet
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V(G))) rfl fun v _ ↦ hval v
  rw [Finset.sum_add_distrib, hdeg, ← sumOnVerts_eq_sum G hV ext, Finset.sum_ite] at hsum
  have hc (q : Bool) : (Finset.univ.filter fun v : V(G) ↦ k v = q).card =
      {v : V(G) | k v = q}.ncard := by rw [← ncard_coe_finset]; congr 1; ext; simp
  simp only [Finset.sum_const, smul_eq_mul, Bool.not_eq_true] at hsum
  rw [hc true, hc false] at hsum; linarith

/-! ### 2. Composite-Operator Diagrams in $\lambda \phi^N$ Theory -/

/-- Connected $\lambda \phi^N$ multigraph with $\phi^n / n!$ (`true`) & $\phi^N$ (`false`). -/
structure CompositeDiagram (α : Type u) (β : Type v) where
  /-- Underlying connected finite multigraph of internal $\phi$-lines. -/ graph : Graph α β
  /-- Degree of the composite operator $\phi^n / n!$. -/ n : ℕ
  /-- Degree of the elementary interaction $\lambda \phi^N$. -/ N : ℕ
  /-- Finiteness of internal vertices. -/ finiteVerts : Finite V(graph)
  /-- Finiteness of internal $\phi$-edges. -/ finiteEdges : Finite E(graph)
  /-- Connectedness of the diagram. -/ connected : graph.Connected
  /-- Vertex partition (`true` for $\phi^n / n!$, `false` for $\phi^N$). -/ kind : V(graph) → Bool
  /-- External $\phi$-half-edge count at each vertex. -/ extPhi : V(graph) → ℕ
  /-- Valence conservation at every vertex. -/
  valence_eq : ∀ v : V(graph), graph.degree v + extPhi v = if kind v then n else N

namespace CompositeDiagram
variable {α : Type u} {β : Type v} (D : CompositeDiagram α β)
/-- Number of independent loops $L = \mathrm{cyclomaticNumber}(G)$. -/
noncomputable def loopCount : ℕ := D.graph.cyclomaticNumber
/-- Definitional characterization of `CompositeDiagram.loopCount`. -/
theorem loopCount_def : D.loopCount = D.graph.cyclomaticNumber := by rw [loopCount]
/-- Number of internal $\phi$-lines $I_\phi = |E(G)|$. -/
noncomputable def internalPhiCount : ℕ := E(D.graph).ncard
/-- Definitional characterization of `CompositeDiagram.internalPhiCount`. -/
theorem internalPhiCount_def : D.internalPhiCount = E(D.graph).ncard := by rw [internalPhiCount]
/-- Number of composite-operator insertions $E_{\phi^n}$. -/
noncomputable def compositeVertexCount : ℕ := {v : V(D.graph) | D.kind v = true}.ncard
/-- Definitional characterization of `CompositeDiagram.compositeVertexCount`. -/
theorem compositeVertexCount_def : D.compositeVertexCount =
    {v : V(D.graph) | D.kind v = true}.ncard := by rw [compositeVertexCount]
/-- Number of $\phi^N$-interaction vertices $V_{\phi^N}$. -/
noncomputable def phiNVertexCount : ℕ := {v : V(D.graph) | D.kind v = false}.ncard
/-- Definitional characterization of `CompositeDiagram.phiNVertexCount`. -/
theorem phiNVertexCount_def :
    D.phiNVertexCount = {v : V(D.graph) | D.kind v = false}.ncard := by rw [phiNVertexCount]
/-- Total number of external $\phi$-legs $E_\phi$. -/
noncomputable def externalPhiCount : ℕ := sumOnVerts D.graph D.finiteVerts D.extPhi
/-- Sum characterization of `CompositeDiagram.externalPhiCount`. -/
theorem externalPhiCount_eq_sum [Fintype V(D.graph)] : D.externalPhiCount =
    ∑ v : V(D.graph), D.extPhi v := by rw [externalPhiCount, sumOnVerts_eq_sum]
/-- Vertex partition identity $E_{\phi^n} + V_{\phi^N} = |V(G)|$. -/
theorem compositeVertexCount_add_phiNVertexCount :
    D.compositeVertexCount + D.phiNVertexCount = V(D.graph).ncard := by
  have := D.finiteVerts
  simpa [compositeVertexCount_def, phiNVertexCount_def] using card_kind_split D.graph D.kind
/-- Natural-number Euler loop identity: $E_{\phi^n} + V_{\phi^N} + L = I_\phi + 1$. -/
theorem vertexCounts_add_loopCount :
    D.compositeVertexCount + D.phiNVertexCount + D.loopCount = D.internalPhiCount + 1 := by
  have := D.finiteVerts; have := D.finiteEdges
  simpa [← loopCount_def, ← internalPhiCount_def, componentCount_eq_one_iff.mpr D.connected,
    ← D.compositeVertexCount_add_phiNVertexCount] using
    D.graph.ncard_vertexSet_add_cyclomaticNumber
/-- Integer Euler loop formula: $L = I_\phi - E_{\phi^n} - V_{\phi^N} + 1$. -/
theorem loopCount_eq_int : (D.loopCount : ℤ) = (D.internalPhiCount : ℤ) -
    D.compositeVertexCount - D.phiNVertexCount + 1 := by
  have := D.vertexCounts_add_loopCount; omega
/-- Natural-number handshaking identity: $2 I_\phi + E_\phi = n E_{\phi^n} + N V_{\phi^N}$. -/
theorem two_mul_internalPhiCount_add_externalPhiCount : 2 * D.internalPhiCount +
    D.externalPhiCount = D.n * D.compositeVertexCount + D.N * D.phiNVertexCount := by
  have := D.finiteVerts; have := D.finiteEdges
  have hs : D.graph.restrict univ = D.graph := (D.graph.restrict_eq_self_iff _).mpr (by simp)
  simpa [hs, internalPhiCount_def, compositeVertexCount_def, phiNVertexCount_def,
    externalPhiCount] using handshaking_restrict D.graph univ D.kind D.extPhi D.n D.N
      fun v ↦ hs.symm ▸ D.valence_eq v
/-- Integer handshaking formula: $2 I_\phi = n E_{\phi^n} + N V_{\phi^N} - E_\phi$. -/
theorem two_mul_internalPhiCount_eq_int : 2 * (D.internalPhiCount : ℤ) = (D.n : ℤ) *
    D.compositeVertexCount + (D.N : ℤ) * D.phiNVertexCount - D.externalPhiCount := by
  have := D.two_mul_internalPhiCount_add_externalPhiCount; omega
/-- Twice the superficial degree of divergence in dimension `d` for a `CompositeDiagram`. -/
theorem two_mul_superficialDegree_eq (d : ℕ) :
    2 * superficialDegree d D.loopCount D.internalPhiCount = 2 * (d : ℤ) -
      ((d : ℤ) - 2) * D.externalPhiCount + (((d : ℤ) - 2) * D.n - 2 * d) *
      D.compositeVertexCount + (((d : ℤ) - 2) * D.N - 2 * d) * D.phiNVertexCount := by
  rw [superficialDegree_def, D.loopCount_eq_int]
  have := D.two_mul_internalPhiCount_eq_int; nlinarith
/-- In $d = 4$, $\delta = 4 - E_\phi + (n - 4) E_{\phi^n} + (N - 4) V_{\phi^N}$. -/
theorem superficialDegree_four_eq :
    superficialDegree 4 D.loopCount D.internalPhiCount = 4 - (D.externalPhiCount : ℤ)
      + ((D.n : ℤ) - 4) * D.compositeVertexCount + ((D.N : ℤ) - 4) * D.phiNVertexCount := by
  have h := D.two_mul_superficialDegree_eq 4; push_cast at h; linarith
end CompositeDiagram

/-! ### 3. Auxiliary-Field Diagrams and All-Orders Equivalence -/

/-- Connected finite multigraph in $S_B$ with $\phi$/$B$ edges and $B\phi^n$/$\phi^N$ vertices. -/
structure AuxiliaryDiagram (α : Type u) (β : Type v) where
  /-- Underlying connected finite multigraph. -/ graph : Graph α β
  /-- Degree of $\phi$ in $B\phi^n$. -/ n : ℕ
  /-- Degree of the elementary $\lambda \phi^N$ vertex. -/ N : ℕ
  /-- Finiteness of internal vertices. -/ finiteVerts : Finite V(graph)
  /-- Finiteness of internal edges. -/ finiteEdges : Finite E(graph)
  /-- Connectedness of the diagram. -/ connected : graph.Connected
  /-- Edge-type partition (`true` for $B$-lines, `false` for $\phi$-lines). -/ isBEdge : β → Bool
  /-- Vertex partition (`true` for $B\phi^n$, `false` for $\phi^N$). -/ kind : V(graph) → Bool
  /-- External $\phi$-half-edge count at each vertex. -/ extPhi : V(graph) → ℕ
  /-- External $B$-half-edge count at each vertex. -/ extB : V(graph) → ℕ
  /-- Conservation of $\phi$-valence at every vertex. -/
  phi_valence_eq : ∀ v : V(graph),
    (graph.restrict {e | isBEdge e = false}).degree v + extPhi v = if kind v then n else N
  /-- Conservation of $B$-valence at every vertex. -/
  b_valence_eq : ∀ v : V(graph),
    (graph.restrict {e | isBEdge e = true}).degree v + extB v = if kind v then 1 else 0

namespace AuxiliaryDiagram
variable {α : Type u} {β : Type v} (D : AuxiliaryDiagram α β)
/-- Spanning subgraph of internal $\phi$-edges. -/
def phiSubgraph : Graph α β := D.graph.restrict {e | D.isBEdge e = false}
/-- Definitional characterization of `AuxiliaryDiagram.phiSubgraph`. -/
theorem phiSubgraph_def :
    D.phiSubgraph = D.graph.restrict {e | D.isBEdge e = false} := by rw [phiSubgraph]
/-- Spanning subgraph of internal $B$-edges. -/
def bSubgraph : Graph α β := D.graph.restrict {e | D.isBEdge e = true}
/-- Definitional characterization of `AuxiliaryDiagram.bSubgraph`. -/
theorem bSubgraph_def : D.bSubgraph = D.graph.restrict {e | D.isBEdge e = true} := by
  rw [bSubgraph]
/-- Vertex set of `phiSubgraph`. -/
@[simp] theorem vertexSet_phiSubgraph : V(D.phiSubgraph) = V(D.graph) := by simp [phiSubgraph_def]
/-- Vertex set of `bSubgraph`. -/
@[simp] theorem vertexSet_bSubgraph : V(D.bSubgraph) = V(D.graph) := by simp [bSubgraph_def]
/-- Edge set of `phiSubgraph`. -/
@[simp] theorem edgeSet_phiSubgraph : E(D.phiSubgraph) =
    E(D.graph) ∩ {e | D.isBEdge e = false} := by rw [phiSubgraph_def, Graph.edgeSet_restrict]
/-- Edge set of `bSubgraph`. -/
@[simp] theorem edgeSet_bSubgraph : E(D.bSubgraph) = E(D.graph) ∩ {e | D.isBEdge e = true} := by
  rw [bSubgraph_def, Graph.edgeSet_restrict]
/-- Number of independent loops $L = \mathrm{cyclomaticNumber}(G)$. -/
noncomputable def loopCount : ℕ := D.graph.cyclomaticNumber
/-- Definitional characterization of `AuxiliaryDiagram.loopCount`. -/
theorem loopCount_def : D.loopCount = D.graph.cyclomaticNumber := by rw [loopCount]
/-- Number of internal $\phi$-lines $I_\phi$. -/
noncomputable def internalPhiCount : ℕ := E(D.phiSubgraph).ncard
/-- Definitional characterization of `AuxiliaryDiagram.internalPhiCount`. -/
theorem internalPhiCount_def :
    D.internalPhiCount = E(D.phiSubgraph).ncard := by rw [internalPhiCount]
/-- Number of internal $B$-lines $I_B$. -/
noncomputable def internalBCount : ℕ := E(D.bSubgraph).ncard
/-- Definitional characterization of `AuxiliaryDiagram.internalBCount`. -/
theorem internalBCount_def : D.internalBCount = E(D.bSubgraph).ncard := by rw [internalBCount]
/-- Number of $B\phi^n$-vertices $V_{B\phi^n}$. -/
noncomputable def bVertexCount : ℕ := {v : V(D.graph) | D.kind v = true}.ncard
/-- Definitional characterization of `AuxiliaryDiagram.bVertexCount`. -/
theorem bVertexCount_def :
    D.bVertexCount = {v : V(D.graph) | D.kind v = true}.ncard := by rw [bVertexCount]
/-- Number of $\phi^N$-vertices $V_{\phi^N}$. -/
noncomputable def phiNVertexCount : ℕ := {v : V(D.graph) | D.kind v = false}.ncard
/-- Definitional characterization of `AuxiliaryDiagram.phiNVertexCount`. -/
theorem phiNVertexCount_def :
    D.phiNVertexCount = {v : V(D.graph) | D.kind v = false}.ncard := by rw [phiNVertexCount]
/-- Total number of external $\phi$-legs $E_\phi$. -/
noncomputable def externalPhiCount : ℕ := sumOnVerts D.graph D.finiteVerts D.extPhi
/-- Sum characterization of `AuxiliaryDiagram.externalPhiCount`. -/
theorem externalPhiCount_eq_sum [Fintype V(D.graph)] : D.externalPhiCount =
    ∑ v : V(D.graph), D.extPhi v := by rw [externalPhiCount, sumOnVerts_eq_sum]
/-- Total number of external $B$-legs $E_B$. -/
noncomputable def externalBCount : ℕ := sumOnVerts D.graph D.finiteVerts D.extB
/-- Sum characterization of `AuxiliaryDiagram.externalBCount`. -/
theorem externalBCount_eq_sum [Fintype V(D.graph)] :
    D.externalBCount = ∑ v : V(D.graph), D.extB v := by rw [externalBCount, sumOnVerts_eq_sum]
/-- Edge partition identity $I_\phi + I_B = |E(G)|$. -/
theorem internalPhiCount_add_internalBCount :
    D.internalPhiCount + D.internalBCount = E(D.graph).ncard := by
  have := D.finiteEdges; have hf := toFinite E(D.graph)
  rw [internalPhiCount_def, internalBCount_def, ← ncard_union_eq
    (disjoint_left.mpr fun _ h1 h2 ↦ by simp_all) (hf.subset (by simp)) (hf.subset (by simp)),
    show E(D.phiSubgraph) ∪ E(D.bSubgraph) = E(D.graph) by
      ext e; simp; cases D.isBEdge e <;> simp]
/-- Vertex partition identity $V_{B\phi^n} + V_{\phi^N} = |V(G)|$. -/
theorem bVertexCount_add_phiNVertexCount :
    D.bVertexCount + D.phiNVertexCount = V(D.graph).ncard := by
  have := D.finiteVerts
  simpa [bVertexCount_def, phiNVertexCount_def] using card_kind_split _ D.kind
/-- Natural-number Euler loop identity: $V_{B\phi^n} + V_{\phi^N} + L = I_\phi + I_B + 1$. -/
theorem vertexCounts_add_loopCount : D.bVertexCount + D.phiNVertexCount + D.loopCount =
    D.internalPhiCount + D.internalBCount + 1 := by
  have := D.finiteVerts; have := D.finiteEdges
  simpa [← loopCount_def, componentCount_eq_one_iff.mpr D.connected,
    ← D.bVertexCount_add_phiNVertexCount, ← D.internalPhiCount_add_internalBCount] using
    D.graph.ncard_vertexSet_add_cyclomaticNumber
/-- Integer Euler loop formula: $L = I_\phi + I_B - V_{B\phi^n} - V_{\phi^N} + 1$. -/
theorem loopCount_eq_int : (D.loopCount : ℤ) = (D.internalPhiCount : ℤ) + D.internalBCount -
    D.bVertexCount - D.phiNVertexCount + 1 := by have := D.vertexCounts_add_loopCount; omega
/-- $\phi$-handshaking identity: $2 I_\phi + E_\phi = n V_{B\phi^n} + N V_{\phi^N}$. -/
theorem two_mul_internalPhiCount_add_externalPhiCount : 2 * D.internalPhiCount +
    D.externalPhiCount = D.n * D.bVertexCount + D.N * D.phiNVertexCount := by
  have := D.finiteVerts; have := D.finiteEdges
  simpa [phiSubgraph_def, internalPhiCount_def, bVertexCount_def, phiNVertexCount_def,
    externalPhiCount] using handshaking_restrict _ _ D.kind D.extPhi D.n D.N D.phi_valence_eq
/-- Integer $\phi$-handshaking formula: $2 I_\phi = n V_{B\phi^n} + N V_{\phi^N} - E_\phi$. -/
theorem two_mul_internalPhiCount_eq_int : 2 * (D.internalPhiCount : ℤ) = (D.n : ℤ) *
    D.bVertexCount + (D.N : ℤ) * D.phiNVertexCount - D.externalPhiCount := by
  have := D.two_mul_internalPhiCount_add_externalPhiCount; omega
/-- Natural-number $B$-handshaking identity: $2 I_B + E_B = V_{B\phi^n}$. -/
theorem two_mul_internalBCount_add_externalBCount :
    2 * D.internalBCount + D.externalBCount = D.bVertexCount := by
  have := D.finiteVerts; have := D.finiteEdges
  simpa [bSubgraph_def, internalBCount_def, bVertexCount_def, externalBCount] using
    handshaking_restrict D.graph {e | D.isBEdge e = true} D.kind D.extB 1 0 D.b_valence_eq
/-- Integer $B$-handshaking formula: $2 I_B = V_{B\phi^n} - E_B$. -/
theorem two_mul_internalBCount_eq_int : 2 * (D.internalBCount : ℤ) =
    (D.bVertexCount : ℤ) - D.externalBCount := by
  have := D.two_mul_internalBCount_add_externalBCount; omega
/-- Twice the superficial degree of divergence in dimension `d` for an `AuxiliaryDiagram`. -/
theorem two_mul_superficialDegree_eq (d : ℕ) :
    2 * superficialDegree d D.loopCount D.internalPhiCount = 2 * (d : ℤ) -
      ((d : ℤ) - 2) * D.externalPhiCount - (d : ℤ) * D.externalBCount +
      (((d : ℤ) - 2) * D.n - d) * D.bVertexCount +
      (((d : ℤ) - 2) * D.N - 2 * d) * D.phiNVertexCount := by
  rw [superficialDegree_def, D.loopCount_eq_int]
  have := D.two_mul_internalPhiCount_eq_int; have := D.two_mul_internalBCount_eq_int; nlinarith
/-- When $V_{B\phi^n} = E_B$, then $I_B = 0$, `bSubgraph` is edgeless, and `phiSubgraph = G`. -/
theorem internalBCount_eq_zero_of_bVertexCount_eq (h : D.bVertexCount = D.externalBCount) :
    D.internalBCount = 0 ∧ E(D.bSubgraph) = ∅ ∧ D.phiSubgraph = D.graph := by
  have := D.finiteEdges; have := D.two_mul_internalBCount_add_externalBCount
  have hB : D.internalBCount = 0 := by omega
  have hEe : E(D.bSubgraph) = ∅ := (ncard_eq_zero ((toFinite E(D.graph)).subset
    (by simp))).mp (D.internalBCount_def.symm ▸ hB)
  refine ⟨hB, hEe, (D.phiSubgraph_def.symm ▸ D.graph.restrict_isSpanningSubgraph _).ext_of_edgeSet
    (by ext e; simp only [edgeSet_phiSubgraph, mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]
        intro he; cases hb : D.isBEdge e; · rfl
        exact absurd (by simp [he, hb] : e ∈ E(D.bSubgraph)) (by rw [hEe]; simp))⟩
/-- Convert an `AuxiliaryDiagram` with $V_{B\phi^n} = E_B$ into a `CompositeDiagram`. -/
def toCompositeDiagram (h : D.bVertexCount = D.externalBCount) : CompositeDiagram α β where
  graph := D.graph; n := D.n; N := D.N; finiteVerts := D.finiteVerts
  finiteEdges := D.finiteEdges; connected := D.connected; kind := D.kind; extPhi := D.extPhi
  valence_eq v := by simpa [← D.phiSubgraph_def,
    (D.internalBCount_eq_zero_of_bVertexCount_eq h).2.2] using D.phi_valence_eq v
/-- All-orders $I_\phi, L, \delta$ equivalence for $V_{B\phi^n} = E_B = E_{\phi^n}$. -/
theorem allOrders_powerCounting_equivalence {α' : Type*} {β' : Type*}
    (C : CompositeDiagram α' β') (d : ℕ) (hBE : D.bVertexCount = D.externalBCount)
    (hn : D.n = C.n) (hN : D.N = C.N) (hV : D.phiNVertexCount = C.phiNVertexCount)
    (hEphi : D.externalPhiCount = C.externalPhiCount)
    (hEB : D.externalBCount = C.compositeVertexCount) :
    D.internalBCount = 0 ∧ D.internalPhiCount = C.internalPhiCount ∧ D.loopCount = C.loopCount ∧
      superficialDegree d D.loopCount D.internalPhiCount =
        superficialDegree d C.loopCount C.internalPhiCount := by
  have h0 := (D.internalBCount_eq_zero_of_bVertexCount_eq hBE).1
  have hI1 := D.two_mul_internalPhiCount_add_externalPhiCount
  have := C.two_mul_internalPhiCount_add_externalPhiCount
  have hL1 := D.vertexCounts_add_loopCount; have := C.vertexCounts_add_loopCount
  rw [hn, hN, hV, hEphi, hBE, hEB] at hI1; rw [h0, hV, hBE, hEB] at hL1
  exact ⟨h0, by omega, by omega, congrArg₂ (superficialDegree d) (by omega) (by omega)⟩
end AuxiliaryDiagram

/-! ### 4. Internal $B$-Line Contraction Invariance -/

private theorem contractProj_singleton_eq_iff {α : Type u} {β : Type v} {G : Graph α β}
    {e : β} {u v x y : α} (he : G.IsLink e u v) (hx : x ∈ V(G)) :
    G.contractProj {e} x = G.contractProj {e} y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]; refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp h; clear h hx
    induction p with | nil => exact .inl rfl | @cons _ _ _ _ hab _ _ =>
      rw [Graph.restrict_isLink] at hab; rw [hab.1] at hab
      rcases he.isLink_iff.mp hab.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [.refl (by simpa using hx), ((G.restrict_isLink {e} e _ _).mpr ⟨rfl, he⟩).reachable,
      ((G.restrict_isLink {e} e _ _).mpr ⟨rfl, he.symm⟩).reachable]
private theorem walk_contractEdges_reachable {α : Type u} {β : Type v} {G : Graph α β}
    (C : Set β) {x y : α} (hx : x ∈ V(G)) (p : G.Walk x y) :
    (G.contractEdges C).Reachable (G.contractProj C x) (G.contractProj C y) := by
  induction p with
  | nil => exact .refl (G.vertexSet_contractEdges C ▸ ⟨_, hx, rfl⟩)
  | @cons x y z e h _ ih =>
    have ih' := ih h.right_mem; by_cases heC : e ∈ C
    · rw [(G.contractProj_eq_iff_reachable_restrict h.left_mem).mpr
        ((G.restrict_isLink C e x y).mpr ⟨heC, h⟩).reachable]; exact ih'
    · exact ((G.contractEdges_isLink C e _ _).mpr ⟨x, y, h, heC, rfl, rfl⟩).reachable.trans ih'
/-- Contracting any edge set `C` preserves connectedness of a multigraph `G`. -/
theorem connected_contractEdges {α : Type u} {β : Type v} {G : Graph α β} (C : Set β)
    (hG : G.Connected) : (G.contractEdges C).Connected := by
  rw [Graph.connected_iff_forall_reachable] at hG ⊢; obtain ⟨⟨x₀, hx₀⟩, hreach⟩ := hG
  refine ⟨⟨G.contractProj C x₀, G.vertexSet_contractEdges C ▸ ⟨x₀, hx₀, rfl⟩⟩, fun _ _ hu hv ↦ ?_⟩
  rw [Graph.vertexSet_contractEdges] at hu hv; obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv; exact (hreach hx hy).elim (walk_contractEdges_reachable C hx)
/-- Contracting a non-loop edge reduces the vertex count of a finite multigraph by `1`. -/
theorem ncard_vertexSet_contractEdges_singleton {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] {e : β} {u v : α} (he : G.IsLink e u v) (huv : u ≠ v) :
    V(G.contractEdges {e}).ncard + 1 = V(G).ncard := by
  have him : G.contractProj {e} '' (V(G) \ {v}) = V(G.contractEdges {e}) := by
    rw [Graph.vertexSet_contractEdges]; ext w
    simp only [mem_image, mem_sdiff, mem_singleton_iff]
    refine ⟨fun ⟨x, ⟨hx, _⟩, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ (eq_or_ne x v).elim
      (fun hxv ↦ ⟨u, ⟨he.left_mem, huv⟩, by rw [← h, hxv,
        (contractProj_singleton_eq_iff he he.left_mem).mpr (.inr (.inl ⟨rfl, rfl⟩))]⟩)
      (⟨x, ⟨hx, ·⟩, h⟩)⟩
  rw [← him, InjOn.ncard_image fun x hx y hy hxy ↦ by
    rw [contractProj_singleton_eq_iff he hx.1] at hxy; have := hx.2; have := hy.2; tauto]
  exact ncard_sdiff_singleton_add_one he.right_mem (toFinite _)
/-- Contracting a non-loop edge in a finite connected multigraph preserves cyclomatic number. -/
theorem cyclomaticNumber_contractEdges_singleton {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hG : G.Connected) {e : β} {u v : α} (he : G.IsLink e u v)
    (huv : u ≠ v) : (G.contractEdges {e}).cyclomaticNumber = G.cyclomaticNumber := by
  have : Finite V(G.contractEdges {e}) :=
    ((G.vertexSet_contractEdges {e}).symm ▸ (toFinite V(G)).image _).to_subtype
  have : Finite E(G.contractEdges {e}) :=
    ((G.edgeSet_contractEdges {e}).symm ▸ (toFinite E(G)).subset sdiff_subset).to_subtype
  have := (componentCount_eq_one_iff.mpr (connected_contractEdges {e} hG)) ▸
    (G.contractEdges {e}).ncard_vertexSet_add_cyclomaticNumber
  have := componentCount_eq_one_iff.mpr hG ▸ G.ncard_vertexSet_add_cyclomaticNumber
  have := (G.edgeSet_contractEdges {e}).symm ▸
    ncard_sdiff_singleton_add_one he.edge_mem (toFinite _)
  have := ncard_vertexSet_contractEdges_singleton he huv; omega
private theorem restrict_contractEdges_eq_map_restrict {α : Type u} {β : Type v} {G : Graph α β}
    {e : β} {F : Set β} (heF : e ∉ F) :
    (G.contractEdges {e}).restrict F = (G.restrict F).map (G.contractProj {e}) := by
  refine Graph.ext (by simp) fun f x' y' ↦ ?_
  simp only [Graph.restrict_isLink, Graph.contractEdges_isLink, Graph.map_isLink,
    Relation.map_apply, mem_singleton_iff]
  exact ⟨fun ⟨hfF, x, y, hxy, _, h1, h2⟩ ↦ ⟨x, y, ⟨hfF, hxy⟩, h1, h2⟩,
    fun ⟨x, y, ⟨hfF, hxy⟩, h1, h2⟩ ↦ ⟨hfF, x, y, hxy, fun hfe ↦ heF (hfe ▸ hfF), h1, h2⟩⟩
private theorem degree_map_merged {α : Type u} {α' : Type w} {β : Type v} (H : Graph α β)
    (hH : E(H).Finite) (f : α → α') {u v : α} (huv : u ≠ v)
    (hf : ∀ x ∈ V(H), f x = f u ↔ x = u ∨ x = v) :
    (H.map f).degree (f u) = H.degree u + H.degree v := by
  have hfu := hH.subset (H.incidenceSet_subset_edgeSet u)
  have hfv := hH.subset (H.incidenceSet_subset_edgeSet v)
  have hinc : (H.map f).incidenceSet (f u) = H.incidenceSet u ∪ H.incidenceSet v := by
    ext g; simp only [Graph.mem_incidenceSet, Graph.map_inc, mem_union]
    exact ⟨fun ⟨x, h, hx⟩ ↦ ((hf x h.vertex_mem).mp hx.symm).elim (· ▸ .inl h) (· ▸ .inr h),
      (·.elim (⟨u, ·, rfl⟩) fun h ↦ ⟨v, h, ((hf v h.vertex_mem).mpr (.inr rfl)).symm⟩)⟩
  have hloop : (H.map f).loopSet (f u) =
      (H.loopSet u ∪ H.loopSet v) ∪ (H.incidenceSet u ∩ H.incidenceSet v) := by
    ext g; simp only [Graph.mem_loopSet, Graph.map_isLoopAt, mem_union, mem_inter_iff,
      Graph.mem_incidenceSet]
    refine ⟨fun ⟨x, y, hxy, hfx, hfy⟩ ↦ ?_, ?_⟩
    · rcases (hf x hxy.left_mem).mp hfx with rfl | rfl <;>
        rcases (hf y hxy.right_mem).mp hfy with rfl | rfl
      exacts [.inl (.inl hxy), .inr ⟨hxy.inc_left, hxy.inc_right⟩,
        .inr ⟨hxy.inc_right, hxy.inc_left⟩, .inl (.inr hxy)]
    · rintro ((hl | hl) | ⟨⟨_, hw⟩, ⟨_, hz⟩⟩)
      exacts [⟨u, u, hl, rfl, rfl⟩, ⟨v, v, hl, (hf v hl.vertex_mem).mpr (.inr rfl),
        (hf v hl.vertex_mem).mpr (.inr rfl)⟩, (hz.left_eq_or_eq hw).elim (absurd · huv.symm)
        fun h ↦ ⟨u, v, h ▸ hw, rfl, (hf v hz.left_mem).mpr (.inr rfl)⟩]
  have hduv : Disjoint (H.loopSet u) (H.loopSet v) :=
    disjoint_left.mpr fun _ h1 h2 ↦ huv (h1.eq_of_inc h2.inc)
  have hdli : Disjoint (H.loopSet u ∪ H.loopSet v) (H.incidenceSet u ∩ H.incidenceSet v) :=
    disjoint_left.mpr fun _ hl ⟨h1, h2⟩ ↦
      hl.elim (fun ha ↦ huv (ha.eq_of_inc h2)) fun hb ↦ huv (hb.eq_of_inc h1).symm
  have hflu := hfu.subset (H.loopSet_subset_incidenceSet u)
  have hflv := hfv.subset (H.loopSet_subset_incidenceSet v)
  have hdm := (H.map f).degree_eq_ncard_add_ncard (hinc.symm ▸ hfu.union hfv)
  have := H.degree_eq_ncard_add_ncard hfu; have := H.degree_eq_ncard_add_ncard hfv
  have := ncard_union_add_ncard_inter (H.incidenceSet u) (H.incidenceSet v) hfu hfv
  rw [hinc, hloop, ncard_union_eq hdli (hflu.union hflv) (hfu.subset inter_subset_left),
    ncard_union_eq hduv hflu hflv] at hdm; omega
/-- Contracting non-loop $B$-edge `e` merges `u, v`, keeps $L, I_\phi$, drops $|V|, I_B$. -/
theorem AuxiliaryDiagram.contractBEdge_invariance {α : Type u} {β : Type v}
    (D : AuxiliaryDiagram α β) {e : β} {u v : V(D.graph)}
    (he : D.bSubgraph.IsLink e u.1 v.1) (huv : u ≠ v) :
    let G' := D.graph.contractEdges {e}; let phi' := G'.restrict {f | D.isBEdge f = false}
    let b' := G'.restrict {f | D.isBEdge f = true}; let w := D.graph.contractProj {e} u.1
    D.kind u = true ∧ D.kind v = true ∧ D.extB u = 0 ∧ D.extB v = 0 ∧ G'.Connected ∧
      V(G').ncard + 1 = V(D.graph).ncard ∧ E(b').ncard + 1 = D.internalBCount ∧
      E(phi').ncard = D.internalPhiCount ∧ G'.cyclomaticNumber = D.loopCount ∧
      phi'.degree w + (D.extPhi u + D.extPhi v) = 2 * D.n ∧
      b'.degree w + (D.extB u + D.extB v) = 0 := by
  have := D.finiteVerts; have := D.finiteEdges; have he_b := he
  rw [D.bSubgraph_def, Graph.restrict_isLink] at he; obtain ⟨heB, heG⟩ := he
  have huv1 : u.1 ≠ v.1 := mt Subtype.ext huv; have hfinG := toFinite E(D.graph)
  let G' := D.graph.contractEdges {e}
  have hpos (x : V(D.graph)) (hx : D.bSubgraph.Inc e x.1) :
      D.kind x = true ∧ D.extB x = 0 ∧ ∀ f, D.bSubgraph.Inc f x.1 → f = e := by
    have hfx := (hfinG.subset (by simp)).subset (D.bSubgraph.incidenceSet_subset_edgeSet x.1)
    have := (ncard_pos hfx).mpr ⟨e, hx⟩; have := D.bSubgraph.degree_eq_ncard_add_ncard hfx
    have hval := D.b_valence_eq x; rw [← D.bSubgraph_def] at hval
    cases hk : D.kind x <;> simp only [hk, Bool.false_eq_true, ↓reduceIte] at hval; · omega
    obtain ⟨a, ha⟩ := ncard_eq_one.mp (by omega : (D.bSubgraph.incidenceSet x.1).ncard = 1)
    exact ⟨rfl, by omega, fun f h ↦
      (ha ▸ h : f ∈ ({a} : Set β)).trans (ha ▸ hx : e ∈ ({a} : Set β)).symm⟩
  obtain ⟨hku, hextu, hfu⟩ := hpos u he_b.inc_left
  obtain ⟨hkv, hextv, hfv⟩ := hpos v he_b.inc_right
  have hphi_eq : G'.restrict {f | D.isBEdge f = false} =
      D.phiSubgraph.map (D.graph.contractProj {e}) :=
    D.phiSubgraph_def.symm ▸ restrict_contractEdges_eq_map_restrict (by simpa using heB)
  have hproj (x) (hx : x ∈ V(D.graph)) :
      D.graph.contractProj {e} x = D.graph.contractProj {e} u.1 ↔ x = u.1 ∨ x = v.1 := by
    rw [contractProj_singleton_eq_iff heG hx]; tauto
  have hdeg_phi : (G'.restrict {f | D.isBEdge f = false}).degree
      (D.graph.contractProj {e} u.1) = D.phiSubgraph.degree u.1 + D.phiSubgraph.degree v.1 := by
    rw [hphi_eq]; exact degree_map_merged _ (hfinG.subset (by simp)) _ huv1 fun x hx ↦
      hproj x (by simpa using hx)
  have hval_u := D.phi_valence_eq u; have hval_v := D.phi_valence_eq v
  simp only [← D.phiSubgraph_def, hku, hkv, ↓reduceIte] at hval_u hval_v
  have hinc_empty : (G'.restrict {f | D.isBEdge f = true}).incidenceSet
      (D.graph.contractProj {e} u.1) = ∅ := by
    ext f; simp only [Graph.mem_incidenceSet, Graph.restrict_inc, mem_ofPred_eq,
      mem_empty_iff_false, iff_false]
    rintro ⟨⟨w, hw⟩, hfb⟩; rw [Graph.contractEdges_isLink, mem_singleton_iff] at hw
    obtain ⟨x, y, hxy, hfe, hpx, -⟩ := hw
    have hf : D.bSubgraph.Inc f x :=
      ⟨y, by rw [D.bSubgraph_def, Graph.restrict_isLink]; exact ⟨hfb, hxy⟩⟩
    rcases (hproj x hxy.left_mem).mp hpx with rfl | rfl; exacts [hfe (hfu f hf), hfe (hfv f hf)]
  refine ⟨hku, hkv, hextu, hextv, connected_contractEdges {e} D.connected,
    ncard_vertexSet_contractEdges_singleton heG huv1, ?_,
    by rw [hphi_eq, Graph.edgeSet_map, D.internalPhiCount_def],
    cyclomaticNumber_contractEdges_singleton D.connected heG huv1, by rw [hdeg_phi]; omega,
    by rw [(Graph.degree_eq_zero_iff (by simp [hinc_empty])).mpr hinc_empty, hextu, hextv]⟩
  rw [show E(G'.restrict {f | D.isBEdge f = true}) = E(D.bSubgraph) \ {e} by
      ext f; simp [G', Graph.edgeSet_restrict, Graph.edgeSet_contractEdges]; tauto,
    D.internalBCount_def]
  exact ncard_sdiff_singleton_add_one he_b.edge_mem (hfinG.subset (by simp))

/-! ### 5. Renormalizability Dimension Threshold -/

/-- Mass dimension $d - n(d - 2)$ of the $\phi^{2n}$ coupling in $d$ spacetime dimensions. -/
def phi2nCouplingMassDim (d n : ℕ) : ℤ := (d : ℤ) - (n : ℤ) * ((d : ℤ) - 2)
/-- Definitional characterization of `phi2nCouplingMassDim`. -/
theorem phi2nCouplingMassDim_def (d n : ℕ) :
    phi2nCouplingMassDim d n = (d : ℤ) - (n : ℤ) * ((d : ℤ) - 2) := by rw [phi2nCouplingMassDim]
/-- Power-counting non-renormalizability condition: $d - n(d - 2) < 0 \iff d < n(d - 2)$. -/
theorem phi2nCouplingMassDim_lt_zero_iff (d n : ℕ) : phi2nCouplingMassDim d n < 0 ↔
    (d : ℤ) < (n : ℤ) * ((d : ℤ) - 2) := by rw [phi2nCouplingMassDim_def]; exact sub_lt_zero
/-- For $d > 2$, $\phi^{2n}$ is non-renormalizable iff $n > d / (d - 2)$. -/
theorem phi2nCouplingMassDim_lt_zero_iff_rat {d : ℕ} (hd : 2 < d) (n : ℕ) :
    phi2nCouplingMassDim d n < 0 ↔ (d : ℚ) / ((d : ℚ) - 2) < (n : ℚ) := by
  rw [phi2nCouplingMassDim_lt_zero_iff, div_lt_iff₀ (sub_pos.mpr (by exact_mod_cast hd))]
  norm_cast
/-- In $d = 4$, $\phi^{2n}$ is non-renormalizable iff $n > 2$ (matching $n > d / 2$). -/
theorem phi2nCouplingMassDim_four_lt_zero_iff (n : ℕ) :
    phi2nCouplingMassDim 4 n < 0 ↔ 2 < n := by rw [phi2nCouplingMassDim_lt_zero_iff]; omega
/-- Counterexample for $d = 6, n = 2$: $\neg (6 / 2 < 2)$, yet $6 - 2(6 - 2) = -2 < 0$. -/
theorem renormalizability_threshold_d6_n2_counterexample : ¬ ((6 : ℚ) / 2 < (2 : ℚ)) ∧
    phi2nCouplingMassDim 6 2 = -2 ∧ phi2nCouplingMassDim 6 2 < 0 := by
  norm_num [phi2nCouplingMassDim_def]
/-- Counterexample for $d = 3, n = 2$: $3 / 2 < 2$, yet $3 - 2(3 - 2) = 1 > 0$. -/
theorem renormalizability_threshold_d3_n2_counterexample : (3 : ℚ) / 2 < (2 : ℚ) ∧
    phi2nCouplingMassDim 3 2 = 1 ∧ 0 < phi2nCouplingMassDim 3 2 := by
  norm_num [phi2nCouplingMassDim_def]

/-! ### 6. Non-Vacuity Witnesses (Double-Bubble $\alpha^2$ and $\alpha^4$ Diagrams) -/

private def mkFinGraph {m k : ℕ} (ends : Fin k → Fin m × Fin m) : Graph (Fin m) (Fin k) where
  vertexSet := univ; edgeSet := univ; left_mem_of_isLink _ _ _ _ := mem_univ _
  IsLink e x y := (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨_, _, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ mem_univ e⟩
private theorem mkFinGraph_degree {m k : ℕ} (ends : Fin k → Fin m × Fin m)
    (P : Fin k → Prop) [DecidablePred P] (v : Fin m) :
    ((mkFinGraph ends).restrict {e | P e}).degree v =
      (Finset.univ.filter fun e : Fin k ↦ P e ∧ ((ends e).1 = v ∨ (ends e).2 = v)).card +
      (Finset.univ.filter fun e : Fin k ↦ P e ∧ (ends e).1 = v ∧ (ends e).2 = v).card := by
  classical
  rw [Graph.degree_eq_ncard_add_ncard (toFinite _), ← ncard_coe_finset, ← ncard_coe_finset]
  congr 1 <;> congr 1 <;> ext e
  · rw [Graph.mem_incidenceSet, Graph.restrict_inc]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
      Graph.Inc, mkFinGraph]
    exact ⟨fun ⟨⟨_, h⟩, hp⟩ ↦ ⟨hp, by tauto⟩, fun ⟨hp, h⟩ ↦
      ⟨h.elim (fun h1 ↦ ⟨_, .inl ⟨h1.symm, rfl⟩⟩) fun h2 ↦ ⟨_, .inr ⟨h2.symm, rfl⟩⟩, hp⟩⟩
  · rw [Graph.mem_loopSet, Graph.restrict_isLoopAt, ← Graph.isLink_self_iff]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
      mkFinGraph]; tauto
private theorem mkFinGraph_reach {m k : ℕ} (ends : Fin k → Fin m × Fin m) (e : Fin k) :
    (mkFinGraph ends).Reachable (ends e).1 (ends e).2 :=
  Graph.IsLink.reachable (.inl ⟨rfl, rfl⟩)
private def mkAuxDiagram {m k : ℕ} [NeZero m] (ends : Fin k → Fin m × Fin m) (n N : ℕ)
    (hreach : ∀ v : Fin m, (mkFinGraph ends).Reachable 0 v) (isB : Fin k → Bool)
    (q : Fin m → Bool) (ep eb : Fin m → ℕ)
    (hphi : ∀ v : Fin m, ((mkFinGraph ends).restrict {e | isB e = false}).degree v + ep v =
      if q v then n else N)
    (hb : ∀ v : Fin m, ((mkFinGraph ends).restrict {e | isB e = true}).degree v + eb v =
      if q v then 1 else 0) : AuxiliaryDiagram (Fin m) (Fin k) where
  graph := mkFinGraph ends; n := n; N := N; finiteVerts := inferInstance; kind v := q v.1
  finiteEdges := inferInstance; isBEdge := isB; extPhi v := ep v.1; extB v := eb v.1
  phi_valence_eq v := hphi v.1; b_valence_eq v := hb v.1
  connected := Graph.connected_iff_forall_reachable.mpr
    ⟨⟨0, mem_univ _⟩, fun x y _ _ ↦ (hreach x).symm.trans (hreach y)⟩
private theorem finAuxDiagram_counts {m k : ℕ} (D : AuxiliaryDiagram (Fin m) (Fin k))
    (hV : V(D.graph) = univ) (hE : E(D.graph) = univ) (bV eP eB iB : ℕ)
    (hbV : (Finset.univ.filter fun v : Fin m ↦ D.kind ⟨v, hV ▸ mem_univ _⟩ = true).card = bV)
    (heP : (∑ v : Fin m, D.extPhi ⟨v, hV ▸ mem_univ _⟩) = eP)
    (heB : (∑ v : Fin m, D.extB ⟨v, hV ▸ mem_univ _⟩) = eB) (hiB : 2 * iB + eB = bV) :
    V(D.graph).ncard = m ∧ D.bVertexCount = bV ∧ D.phiNVertexCount = m - bV ∧
      D.externalPhiCount = eP ∧ D.externalBCount = eB ∧ D.internalPhiCount = k - iB ∧
      D.internalBCount = iB ∧ D.loopCount = k + 1 - m := by
  have hVc : V(D.graph).ncard = m := by rw [hV, ncard_univ, Nat.card_fin]
  have := D.finiteVerts; let _ : Fintype V(D.graph) := .ofFinite _
  have hsum (f : V(D.graph) → ℕ) : ∑ v, f v = ∑ v : Fin m, f ⟨v, hV ▸ mem_univ _⟩ :=
    Fintype.sum_equiv ⟨Subtype.val, (⟨·, hV ▸ mem_univ _⟩), fun _ ↦ rfl, fun _ ↦ rfl⟩
      _ _ fun _ ↦ rfl
  have hB : D.bVertexCount = bV := by
    rw [AuxiliaryDiagram.bVertexCount_def, ← hbV, ← ncard_coe_finset]
    exact ncard_congr (fun v _ ↦ v.1) (fun _ h ↦ by simpa using h) (fun _ _ _ _ ↦ Subtype.ext)
      fun v hv ↦ ⟨⟨v, hV ▸ mem_univ _⟩, by simpa using hv, rfl⟩
  have hEB := D.externalBCount_eq_sum.trans ((hsum _).trans heB)
  have := D.bVertexCount_add_phiNVertexCount.trans hVc
  have := D.internalPhiCount_add_internalBCount.trans (by rw [hE, ncard_univ, Nat.card_fin])
  have := D.two_mul_internalBCount_add_externalBCount; have := D.vertexCounts_add_loopCount
  refine ⟨hVc, hB, by omega, D.externalPhiCount_eq_sum.trans ((hsum _).trans heP),
    hEB, by omega, by omega, by omega⟩
private def doubleBubbleEnds : Fin 4 → Fin 3 × Fin 3 := fun i ↦ if i.1 < 2 then (0, 1) else (1, 2)
/-- Non-vacuity witness for `AuxiliaryDiagram`: $\alpha^2$ double-bubble diagram in $S_B$. -/
def doubleBubbleAuxDiagram : AuxiliaryDiagram (Fin 3) (Fin 4) :=
  mkAuxDiagram doubleBubbleEnds 2 4 (fun v ↦ by
    let r := mkFinGraph_reach doubleBubbleEnds; fin_cases v
    exacts [.refl (mem_univ _), r 0, (r 0).trans (r 2)])
    (fun _ ↦ false) (fun x ↦ decide (x ≠ 1)) (fun _ ↦ 0) (fun x ↦ if x = 1 then 0 else 1)
    (fun v ↦ by rw [mkFinGraph_degree]; fin_cases v <;> decide)
    (fun v ↦ by rw [mkFinGraph_degree]; fin_cases v <;> decide)
/-- Verified invariants of `doubleBubbleAuxDiagram`. -/
theorem doubleBubbleAuxDiagram_invariants :
    doubleBubbleAuxDiagram.bVertexCount = 2 ∧ doubleBubbleAuxDiagram.phiNVertexCount = 1 ∧
      doubleBubbleAuxDiagram.externalPhiCount = 0 ∧ doubleBubbleAuxDiagram.externalBCount = 2 ∧
      doubleBubbleAuxDiagram.internalPhiCount = 4 ∧ doubleBubbleAuxDiagram.internalBCount = 0 ∧
      doubleBubbleAuxDiagram.loopCount = 2 ∧ superficialDegree 4
        doubleBubbleAuxDiagram.loopCount doubleBubbleAuxDiagram.internalPhiCount = 0 := by
  have ⟨_, hC, hV, hEp, hEB, hIp, hIb, hL⟩ := finAuxDiagram_counts doubleBubbleAuxDiagram rfl rfl
    2 0 2 0 (by simp only [doubleBubbleAuxDiagram, mkAuxDiagram]; decide)
    (by simp only [doubleBubbleAuxDiagram, mkAuxDiagram, Finset.sum_const_zero])
    (by simp only [doubleBubbleAuxDiagram, mkAuxDiagram]; decide) rfl
  exact ⟨hC, hV, hEp, hEB, hIp, hIb, hL, by rw [superficialDegree_def, hL, hIp]; norm_num⟩
/-- Non-vacuity witness for `CompositeDiagram`: 2-loop $\lambda\phi^4$ double-bubble diagram. -/
def doubleBubbleCompositeDiagram : CompositeDiagram (Fin 3) (Fin 4) :=
  doubleBubbleAuxDiagram.toCompositeDiagram (by have := doubleBubbleAuxDiagram_invariants; omega)
/-- Verified invariants of `doubleBubbleCompositeDiagram`. -/
theorem doubleBubbleCompositeDiagram_invariants :
    doubleBubbleCompositeDiagram.n = 2 ∧ doubleBubbleCompositeDiagram.N = 4 ∧
      doubleBubbleCompositeDiagram.compositeVertexCount = 2 ∧
      doubleBubbleCompositeDiagram.phiNVertexCount = 1 ∧
      doubleBubbleCompositeDiagram.externalPhiCount = 0 ∧
      doubleBubbleCompositeDiagram.internalPhiCount = 4 ∧
      doubleBubbleCompositeDiagram.loopCount = 2 ∧ superficialDegree 4
        doubleBubbleCompositeDiagram.loopCount
        doubleBubbleCompositeDiagram.internalPhiCount = 0 := by
  obtain ⟨hC, hV, hEp, -, hIp, hIb, hL, -⟩ := doubleBubbleAuxDiagram_invariants
  have hI : doubleBubbleCompositeDiagram.internalPhiCount = 4 :=
    doubleBubbleAuxDiagram.internalPhiCount_add_internalBCount.symm.trans (by omega)
  have hL' : doubleBubbleCompositeDiagram.loopCount = 2 := hL
  exact ⟨rfl, rfl, hC, hV, hEp, hI, hL, by rw [superficialDegree_def, hL', hI]; norm_num⟩
private def alpha4TwoBubbleEnds : Fin 5 → Fin 4 × Fin 4 :=
  fun i ↦ if i.1 < 2 then (0, 1) else if i.1 < 4 then (2, 3) else (1, 2)
/-- Non-vacuity witness for an $\alpha^4$-order `AuxiliaryDiagram` with an internal $B$-line. -/
def alpha4TwoBubbleAuxDiagram : AuxiliaryDiagram (Fin 4) (Fin 5) :=
  mkAuxDiagram alpha4TwoBubbleEnds 2 4 (fun v ↦ by
    let r := mkFinGraph_reach alpha4TwoBubbleEnds; fin_cases v
    exacts [.refl (mem_univ _), r 0, (r 0).trans (r 4), ((r 0).trans (r 4)).trans (r 2)])
    (fun e ↦ decide (e = 4)) (fun _ ↦ true) (fun _ ↦ 0) (fun x ↦ if x = 0 ∨ x = 3 then 1 else 0)
    (fun v ↦ by rw [mkFinGraph_degree]; fin_cases v <;> decide)
    (fun v ↦ by rw [mkFinGraph_degree]; fin_cases v <;> decide)
/-- Verified invariants & contraction of internal $B$-edge `4` on `alpha4TwoBubbleAuxDiagram`. -/
theorem alpha4TwoBubbleAuxDiagram_invariants :
    alpha4TwoBubbleAuxDiagram.bVertexCount = 4 ∧ alpha4TwoBubbleAuxDiagram.phiNVertexCount = 0 ∧
      alpha4TwoBubbleAuxDiagram.externalPhiCount = 0 ∧
      alpha4TwoBubbleAuxDiagram.externalBCount = 2 ∧
      alpha4TwoBubbleAuxDiagram.internalPhiCount = 4 ∧
      alpha4TwoBubbleAuxDiagram.internalBCount = 1 ∧ alpha4TwoBubbleAuxDiagram.loopCount = 2 ∧
      superficialDegree 4 alpha4TwoBubbleAuxDiagram.loopCount
        alpha4TwoBubbleAuxDiagram.internalPhiCount = 0 ∧
      (alpha4TwoBubbleAuxDiagram.graph.contractEdges {4}).cyclomaticNumber = 2 ∧
      V(alpha4TwoBubbleAuxDiagram.graph.contractEdges {4}).ncard = 3 ∧
      ((alpha4TwoBubbleAuxDiagram.graph.contractEdges {4}).restrict
          {f | alpha4TwoBubbleAuxDiagram.isBEdge f = false}).degree
          (alpha4TwoBubbleAuxDiagram.graph.contractProj {4} 1) = 4 := by
  have ⟨hVc, hC, hV, hEp, hEB, hIp, hIb, hL⟩ := finAuxDiagram_counts alpha4TwoBubbleAuxDiagram
    rfl rfl 4 0 2 1 (by simp only [alpha4TwoBubbleAuxDiagram, mkAuxDiagram]; decide)
    (by simp only [alpha4TwoBubbleAuxDiagram, mkAuxDiagram, Finset.sum_const_zero])
    (by simp only [alpha4TwoBubbleAuxDiagram, mkAuxDiagram]; decide) rfl
  have he4 : alpha4TwoBubbleAuxDiagram.bSubgraph.IsLink 4 (1 : Fin 4) (2 : Fin 4) := by
    rw [AuxiliaryDiagram.bSubgraph_def, Graph.restrict_isLink, alpha4TwoBubbleAuxDiagram,
      mkAuxDiagram]; exact ⟨by decide, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨_, _, _, _, _, hV', _, _, hL', hdeg_phi, _⟩ :=
    alpha4TwoBubbleAuxDiagram.contractBEdge_invariance (u := ⟨1, mem_univ _⟩)
      (v := ⟨2, mem_univ _⟩) he4 (mt (congrArg Subtype.val) (by decide))
  exact ⟨hC, hV, hEp, hEB, hIp, hIb, hL, by rw [superficialDegree_def, hL, hIp]; norm_num,
    by omega, by omega, by simpa [alpha4TwoBubbleAuxDiagram, mkAuxDiagram] using hdeg_phi⟩
end Papers.arxiv_2501_17138
