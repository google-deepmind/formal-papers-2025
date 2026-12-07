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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Incidence.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feynman Diagrams, Automorphism Groups, and Forest Algebras

Core combinatorial and algebraic structures for vacuum Feynman diagrams without self-loops or
decorations, following Bruned and Hou (`arXiv:2501.08151v3`, Sections 2.1, 2.2, and 4.1).

## Main declarations

- `ConcreteDiagram`: finite connected loopless multigraph on `Fin nv` vertices and `Fin ne` edges
  with `0 < ne`, built directly on Mathlib's `Graph`.
- `DiagramIso`, `DiagramAut`: graph isomorphisms and automorphism groups via `Graph.Iso`.
- `FeynmanDiagram`: quotient of `ConcreteDiagram` by graph isomorphism (`\mathbf{F}`).
- `diagramDeg`, `IsNegDegDiagram`: Feynman diagram degree (`eq:Fdeg`) and divergent set
  `\mathbf{F}_-`.
- `symmFactorF`, `forestSymmFactorF`: symmetry factors of connected diagrams and forests.
- `DiagramForest`, `DiagramSpan`, `DiagramForestAlg`: forests (`\mathcal{F}`) and linear spans
  `\langle \mathbf{F} \rangle`, `\langle \mathcal{F} \rangle` (realized as `MvPolynomial`).
- `innerF`, `forestInnerF`, `tensorInnerF`: symmetry-factor inner products and non-degeneracy.

## Source correspondence

- Definition of isomorphic Feynman diagrams (`multi_indices_QFT.tex`, Section 2.1, L1664–1668)
- Degree of a Feynman diagram (`eq:Fdeg`, L1695)
- Inner product of Feynman diagrams (`inner_product_diagram`, L2015)
- Automorphism group and symmetry factors (`def:auto_group`, L2271–2296)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

/-! ### Concrete Feynman Diagrams and Isomorphisms -/

@[expose] public section

/-- A concrete vacuum Feynman diagram: a finite connected loopless multigraph on `Fin nv` vertices
and `Fin ne` edges with at least one edge. -/
structure ConcreteDiagram where
  /-- Number of vertices. -/
  nv : ℕ
  /-- Number of edges. -/
  ne : ℕ
  /-- Underlying undirected multigraph on `Fin nv` and `Fin ne`. -/
  graph : Graph (Fin nv) (Fin ne)
  /-- All indices in `Fin nv` are vertices of `graph`. -/
  vertexSet_eq : graph.vertexSet = Set.univ
  /-- All indices in `Fin ne` are edges of `graph`. -/
  edgeSet_eq : graph.edgeSet = Set.univ
  /-- Self-loops are forbidden. -/
  loopless : graph.Loopless
  /-- The diagram is connected. -/
  connected : graph.Connected
  /-- Every vacuum diagram in the space has at least one edge. -/
  ne_pos : 0 < ne

/-- An isomorphism between two concrete Feynman diagrams is a `Graph.Iso` between their underlying
multigraphs. -/
abbrev DiagramIso (Γ₁ Γ₂ : ConcreteDiagram) := Graph.Iso Γ₁.graph Γ₂.graph

/-- The automorphism group of a concrete Feynman diagram: pairs of vertex and edge permutations
preserving edge-endpoint incidence (`def:auto_group`). -/
abbrev DiagramAut (Γ : ConcreteDiagram) := Graph.Iso Γ.graph Γ.graph

end

public section

namespace ConcreteDiagram

variable (Γ : ConcreteDiagram)

/-- Every `v : Fin Γ.nv` belongs to `Γ.graph.vertexSet`. -/
@[simp]
theorem mem_vertexSet (v : Fin Γ.nv) : v ∈ Γ.graph.vertexSet := by
  rw [Γ.vertexSet_eq]; trivial

/-- Every `e : Fin Γ.ne` belongs to `Γ.graph.edgeSet`. -/
@[simp]
theorem mem_edgeSet (e : Fin Γ.ne) : e ∈ Γ.graph.edgeSet := by
  rw [Γ.edgeSet_eq]; trivial

/-- Canonical equivalence `Γ.graph.vertexSet ≃ Fin Γ.nv`. -/
def vertexEquivFin : Γ.graph.vertexSet ≃ Fin Γ.nv where
  toFun v := v.1
  invFun v := ⟨v, Γ.mem_vertexSet v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence `Γ.graph.edgeSet ≃ Fin Γ.ne`. -/
def edgeEquivFin : Γ.graph.edgeSet ≃ Fin Γ.ne where
  toFun e := e.1
  invFun e := ⟨e, Γ.mem_edgeSet e⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem vertexEquivFin_apply (v : Γ.graph.vertexSet) : Γ.vertexEquivFin v = v.1 := by rfl

@[simp]
theorem vertexEquivFin_symm_apply (v : Fin Γ.nv) :
    (Γ.vertexEquivFin.symm v : Fin Γ.nv) = v := by rfl

@[simp]
theorem edgeEquivFin_apply (e : Γ.graph.edgeSet) : Γ.edgeEquivFin e = e.1 := by rfl

@[simp]
theorem edgeEquivFin_symm_apply (e : Fin Γ.ne) :
    (Γ.edgeEquivFin.symm e : Fin Γ.ne) = e := by rfl

/-- No edge of a concrete Feynman diagram is a self-loop. -/
theorem not_isLoopAt (e : Fin Γ.ne) (v : Fin Γ.nv) : ¬ Γ.graph.IsLoopAt e v :=
  Γ.loopless.not_isLoopAt e v

/-- Distinctness of the two endpoints of any edge. -/
theorem ne_of_isLink {e : Fin Γ.ne} {u v : Fin Γ.nv} (h : Γ.graph.IsLink e u v) : u ≠ v := by
  have := Γ.loopless
  exact h.ne

/-- Every edge has two distinct endpoints in `Fin Γ.nv`. -/
theorem exists_isLink (e : Fin Γ.ne) : ∃ u v : Fin Γ.nv, u ≠ v ∧ Γ.graph.IsLink e u v := by
  obtain ⟨u, v, huv⟩ := (Γ.graph.edge_mem_iff_exists_isLink e).mp (Γ.mem_edgeSet e)
  exact ⟨u, v, Γ.ne_of_isLink huv, huv⟩

/-- Every concrete Feynman diagram has at least two vertices. -/
theorem two_le_nv : 2 ≤ Γ.nv := by
  let e0 : Fin Γ.ne := ⟨0, Γ.ne_pos⟩
  obtain ⟨u, v, huv, _⟩ := Γ.exists_isLink e0
  have hcard : 2 ≤ Fintype.card (Fin Γ.nv) :=
    Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  simpa using hcard

/-- The finite set of edges incident to a vertex `v`. -/
noncomputable def incEdges (v : Fin Γ.nv) : Finset (Fin Γ.ne) := by
  classical
  exact Finset.univ.filter fun e ↦ Γ.graph.Inc e v

/-- Membership in `incEdges`. -/
@[simp]
theorem mem_incEdges {v : Fin Γ.nv} {e : Fin Γ.ne} : e ∈ Γ.incEdges v ↔ Γ.graph.Inc e v := by
  classical
  simp [incEdges]

/-- The arity (degree) of a vertex `v`, defined via `Graph.incidenceCount`. -/
noncomputable def arity (v : Fin Γ.nv) : ℕ :=
  Γ.graph.incidenceCount v

/-- Unfolding lemma for `arity`. -/
theorem arity_def (v : Fin Γ.nv) : Γ.arity v = Γ.graph.incidenceCount v := by rfl

/-- The arity of `v` equals the cardinality of `incEdges v`. -/
theorem arity_eq_card_incEdges (v : Fin Γ.nv) : Γ.arity v = (Γ.incEdges v).card := by
  classical
  rw [arity_def, Graph.incidenceCount_def]
  have hset : Γ.graph.incidenceSet v = (Γ.incEdges v : Set (Fin Γ.ne)) := by
    ext e
    simp [Graph.mem_incidenceSet, mem_incEdges]
  rw [hset, Set.ncard_coe_finset]

/-- Every vertex in a concrete Feynman diagram has at least one incident edge. -/
theorem one_le_arity (v : Fin Γ.nv) : 1 ≤ Γ.arity v := by
  classical
  rw [arity_eq_card_incEdges]
  obtain ⟨w, hvw⟩ : ∃ w : Fin Γ.nv, w ≠ v := by
    have : Nontrivial (Fin Γ.nv) :=
      Fintype.one_lt_card_iff_nontrivial.mp
        (by simpa using Nat.lt_of_lt_of_le (by omega) Γ.two_le_nv)
    exact exists_ne v
  have hreach : Γ.graph.Reachable v w :=
    Γ.connected.reachable (Γ.mem_vertexSet v) (Γ.mem_vertexSet w)
  rw [Graph.reachable_def] at hreach
  obtain ⟨_, ⟨p⟩⟩ := hreach
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ y _ e hlink _ =>
    exact Finset.card_pos.mpr ⟨e, Γ.mem_incEdges.mpr hlink.inc_left⟩

/-- Handshaking lemma for concrete Feynman diagrams: the sum of vertex arities equals `2 * ne`. -/
theorem sum_arity_eq_two_mul_ne : ∑ v : Fin Γ.nv, Γ.arity v = 2 * Γ.ne := by
  classical
  have h1 : ∑ v : Fin Γ.nv, Γ.arity v =
      ∑ v : Fin Γ.nv, ∑ e : Fin Γ.ne, if Γ.graph.Inc e v then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [arity_eq_card_incEdges]
    have hfilt : Γ.incEdges v = Finset.univ.filter (fun e ↦ Γ.graph.Inc e v) := by
      ext e; simp [mem_incEdges]
    rw [hfilt, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ e : Fin Γ.ne,
      (∑ v : Fin Γ.nv, if Γ.graph.Inc e v then (1 : ℕ) else 0) = 2 := by
    intro e
    obtain ⟨u, w, huw, hlink⟩ := Γ.exists_isLink e
    have hfilt : (Finset.univ.filter fun v : Fin Γ.nv ↦ Γ.graph.Inc e v) = {u, w} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hv
        exact hv.eq_or_eq_of_isLink hlink
      · rintro (rfl | rfl)
        · exact hlink.inc_left
        · exact hlink.inc_right
    rw [← Finset.card_filter, hfilt, Finset.card_pair huw]
  simp [h2, mul_comm]

end ConcreteDiagram

/-! ### Diagram Isomorphisms and Automorphism Group -/

namespace DiagramIso

variable {Γ₁ Γ₂ Γ₃ : ConcreteDiagram}

/-- Construct a `DiagramIso` from bijections on `Fin nv` and `Fin ne` preserving `IsLink`. -/
def mkFin (vEquiv : Fin Γ₁.nv ≃ Fin Γ₂.nv) (eEquiv : Fin Γ₁.ne ≃ Fin Γ₂.ne)
    (hlink : ∀ (e : Fin Γ₁.ne) (x y : Fin Γ₁.nv),
      Γ₁.graph.IsLink e x y ↔ Γ₂.graph.IsLink (eEquiv e) (vEquiv x) (vEquiv y)) :
    DiagramIso Γ₁ Γ₂ where
  vertexEquiv := Γ₁.vertexEquivFin.trans (vEquiv.trans Γ₂.vertexEquivFin.symm)
  edgeEquiv := Γ₁.edgeEquivFin.trans (eEquiv.trans Γ₂.edgeEquivFin.symm)
  map_isLink_iff e x y := (hlink e.1 x.1 y.1).symm

/-- Extract the underlying vertex bijection `Fin Γ₁.nv ≃ Fin Γ₂.nv`. -/
def vEquiv (φ : DiagramIso Γ₁ Γ₂) : Fin Γ₁.nv ≃ Fin Γ₂.nv :=
  Γ₁.vertexEquivFin.symm.trans (φ.vertexEquiv.trans Γ₂.vertexEquivFin)

/-- Extract the underlying edge bijection `Fin Γ₁.ne ≃ Fin Γ₂.ne`. -/
def eEquiv (φ : DiagramIso Γ₁ Γ₂) : Fin Γ₁.ne ≃ Fin Γ₂.ne :=
  Γ₁.edgeEquivFin.symm.trans (φ.edgeEquiv.trans Γ₂.edgeEquivFin)

@[simp]
theorem vEquiv_mkFin (vE : Fin Γ₁.nv ≃ Fin Γ₂.nv) (eE : Fin Γ₁.ne ≃ Fin Γ₂.ne) (h) :
    vEquiv (mkFin vE eE h) = vE := by
  ext x; rfl

@[simp]
theorem eEquiv_mkFin (vE : Fin Γ₁.nv ≃ Fin Γ₂.nv) (eE : Fin Γ₁.ne ≃ Fin Γ₂.ne) (h) :
    eEquiv (mkFin vE eE h) = eE := by
  ext e; rfl

@[simp]
theorem vEquiv_refl (Γ : ConcreteDiagram) :
    vEquiv (Γ₁ := Γ) (Γ₂ := Γ) (Graph.Iso.refl Γ.graph) = Equiv.refl _ := by
  ext x
  simp [vEquiv]

@[simp]
theorem eEquiv_refl (Γ : ConcreteDiagram) :
    eEquiv (Γ₁ := Γ) (Γ₂ := Γ) (Graph.Iso.refl Γ.graph) = Equiv.refl _ := by
  ext e
  simp [eEquiv]

@[simp]
theorem vEquiv_trans (φ : DiagramIso Γ₁ Γ₂) (ψ : DiagramIso Γ₂ Γ₃) :
    vEquiv (Γ₁ := Γ₁) (Γ₂ := Γ₃) (φ.trans ψ) = (vEquiv φ).trans (vEquiv ψ) := by
  ext x
  simp [vEquiv]
  congr 1

@[simp]
theorem eEquiv_trans (φ : DiagramIso Γ₁ Γ₂) (ψ : DiagramIso Γ₂ Γ₃) :
    eEquiv (Γ₁ := Γ₁) (Γ₂ := Γ₃) (φ.trans ψ) = (eEquiv φ).trans (eEquiv ψ) := by
  ext e
  simp [eEquiv]
  congr 1

@[simp]
theorem vEquiv_symm (φ : DiagramIso Γ₁ Γ₂) :
    vEquiv (Γ₁ := Γ₂) (Γ₂ := Γ₁) φ.symm = (vEquiv φ).symm := by
  ext x
  simp [vEquiv]

@[simp]
theorem eEquiv_symm (φ : DiagramIso Γ₁ Γ₂) :
    eEquiv (Γ₁ := Γ₂) (Γ₂ := Γ₁) φ.symm = (eEquiv φ).symm := by
  ext e
  simp [eEquiv]

/-- Incidence-link preservation in `Fin` coordinates. -/
theorem map_isLink_fin_iff (φ : DiagramIso Γ₁ Γ₂) (e : Fin Γ₁.ne) (x y : Fin Γ₁.nv) :
    Γ₂.graph.IsLink (eEquiv φ e) (vEquiv φ x) (vEquiv φ y) ↔ Γ₁.graph.IsLink e x y :=
  φ.map_isLink_iff ⟨e, Γ₁.mem_edgeSet e⟩ ⟨x, Γ₁.mem_vertexSet x⟩ ⟨y, Γ₁.mem_vertexSet y⟩

/-- Incidence preservation in `Fin` coordinates. -/
theorem map_inc_fin_iff (φ : DiagramIso Γ₁ Γ₂) (e : Fin Γ₁.ne) (x : Fin Γ₁.nv) :
    Γ₂.graph.Inc (eEquiv φ e) (vEquiv φ x) ↔ Γ₁.graph.Inc e x :=
  φ.map_inc_iff ⟨e, Γ₁.mem_edgeSet e⟩ ⟨x, Γ₁.mem_vertexSet x⟩

/-- Extensionality for `DiagramIso` via `vEquiv` and `eEquiv`. -/
theorem ext_fin {φ ψ : DiagramIso Γ₁ Γ₂}
    (hv : vEquiv φ = vEquiv ψ) (he : eEquiv φ = eEquiv ψ) : φ = ψ := by
  cases φ with | mk v₁ e₁ h₁ =>
  cases ψ with | mk v₂ e₂ h₂ =>
  have hv' : v₁ = v₂ := by
    ext x
    have hx := Equiv.congr_fun hv x.1
    have hsymm : Γ₁.vertexEquivFin.symm x.1 = x := Subtype.ext rfl
    exact congrArg Fin.val (by simpa [vEquiv, hsymm] using hx)
  have he' : e₁ = e₂ := by
    ext e
    have heq := Equiv.congr_fun he e.1
    have hsymm : Γ₁.edgeEquivFin.symm e.1 = e := Subtype.ext rfl
    exact congrArg Fin.val (by simpa [eEquiv, hsymm] using heq)
  subst hv'
  subst he'
  rfl

/-- Isomorphic diagrams have the same number of vertices. -/
theorem nv_eq (φ : DiagramIso Γ₁ Γ₂) : Γ₁.nv = Γ₂.nv := by
  have h := Fintype.card_congr (vEquiv φ)
  simpa using h

/-- Isomorphic diagrams have the same number of edges. -/
theorem ne_eq (φ : DiagramIso Γ₁ Γ₂) : Γ₁.ne = Γ₂.ne := by
  have h := Fintype.card_congr (eEquiv φ)
  simpa using h

/-- Isomorphic diagrams preserve vertex arities. -/
theorem arity_map (φ : DiagramIso Γ₁ Γ₂) (v : Fin Γ₁.nv) :
    Γ₂.arity (vEquiv φ v) = Γ₁.arity v := by
  classical
  rw [ConcreteDiagram.arity_eq_card_incEdges, ConcreteDiagram.arity_eq_card_incEdges]
  refine Finset.card_bij (fun e _ ↦ (eEquiv φ).symm e) ?_ ?_ ?_
  · intro e he
    rw [ConcreteDiagram.mem_incEdges] at he ⊢
    exact (map_inc_fin_iff φ ((eEquiv φ).symm e) v).mp (by simpa using he)
  · intro e₁ _ e₂ _ h
    exact (eEquiv φ).symm.injective h
  · intro e he
    refine ⟨eEquiv φ e, ?_, by simp⟩
    rw [ConcreteDiagram.mem_incEdges] at he ⊢
    exact (map_inc_fin_iff φ e v).mpr he

end DiagramIso

namespace DiagramAut

/-- Group structure on `DiagramAut Γ` under composition (left action on vertices and edges). -/
scoped instance instGroupDiagramAut (Γ : ConcreteDiagram) : Group (DiagramAut Γ) where
  one := Graph.Iso.refl Γ.graph
  mul φ ψ := ψ.trans φ
  inv φ := φ.symm
  mul_assoc φ ψ χ := (Graph.Iso.trans_assoc χ ψ φ).symm
  one_mul φ := Graph.Iso.trans_refl φ
  mul_one φ := Graph.Iso.refl_trans φ
  inv_mul_cancel φ := Graph.Iso.self_trans_symm φ

/-- Embedding of `DiagramAut Γ` into `Equiv.Perm (Fin Γ.nv) × Equiv.Perm (Fin Γ.ne)`. -/
def toPermProd (Γ : ConcreteDiagram) (φ : DiagramAut Γ) :
    Equiv.Perm (Fin Γ.nv) × Equiv.Perm (Fin Γ.ne) :=
  (DiagramIso.vEquiv φ, DiagramIso.eEquiv φ)

/-- `toPermProd` is injective. -/
theorem toPermProd_injective (Γ : ConcreteDiagram) : Function.Injective (toPermProd Γ) := by
  intro φ ψ h
  exact DiagramIso.ext_fin (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2

/-- `DiagramAut Γ` is finite. -/
noncomputable scoped instance instFintypeDiagramAut (Γ : ConcreteDiagram) :
    Fintype (DiagramAut Γ) :=
  Fintype.ofInjective (toPermProd Γ) (toPermProd_injective Γ)

/-- Conjugation equivalence `DiagramAut Γ₁ ≃ DiagramAut Γ₂` induced by an isomorphism. -/
def congrIso {Γ₁ Γ₂ : ConcreteDiagram} (ψ : DiagramIso Γ₁ Γ₂) :
    DiagramAut Γ₁ ≃ DiagramAut Γ₂ where
  toFun φ := (ψ.symm.trans φ).trans ψ
  invFun φ := (ψ.trans φ).trans ψ.symm
  left_inv φ := by
    apply DiagramIso.ext_fin <;> ext x <;> simp
  right_inv φ := by
    apply DiagramIso.ext_fin <;> ext x <;> simp

end DiagramAut

/-- The symmetry factor `S_F(Γ) = |Aut(Γ)|` of a concrete Feynman diagram. -/
noncomputable def concreteSymmFactor (Γ : ConcreteDiagram) : ℕ :=
  @Fintype.card (DiagramAut Γ) (DiagramAut.instFintypeDiagramAut Γ)

/-- Unfolding lemma for `concreteSymmFactor`. -/
theorem concreteSymmFactor_def (Γ : ConcreteDiagram) :
    concreteSymmFactor Γ = @Fintype.card (DiagramAut Γ) (DiagramAut.instFintypeDiagramAut Γ) := by
  rfl

/-- The symmetry factor of any concrete Feynman diagram is positive. -/
theorem concreteSymmFactor_pos (Γ : ConcreteDiagram) : 0 < concreteSymmFactor Γ := by
  let _ := DiagramAut.instFintypeDiagramAut Γ
  exact Fintype.card_pos_iff.mpr ⟨Graph.Iso.refl Γ.graph⟩

/-- Isomorphic concrete Feynman diagrams have equal symmetry factors. -/
theorem concreteSymmFactor_eq_of_iso {Γ₁ Γ₂ : ConcreteDiagram} (ψ : DiagramIso Γ₁ Γ₂) :
    concreteSymmFactor Γ₁ = concreteSymmFactor Γ₂ := by
  let _ := DiagramAut.instFintypeDiagramAut Γ₁
  let _ := DiagramAut.instFintypeDiagramAut Γ₂
  exact Fintype.card_congr (DiagramAut.congrIso ψ)

/-! ### Isomorphism Classes of Feynman Diagrams (`\mathbf{F}`) -/

/-- The equivalence relation of graph isomorphism on concrete Feynman diagrams. -/
def concreteDiagramSetoid : Setoid ConcreteDiagram where
  r Γ₁ Γ₂ := Nonempty (DiagramIso Γ₁ Γ₂)
  iseqv :=
    { refl := fun Γ ↦ ⟨Graph.Iso.refl Γ.graph⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ }

/-- The space `\mathbf{F}` of isomorphism classes of connected loopless vacuum Feynman diagrams. -/
def FeynmanDiagram : Type := Quotient concreteDiagramSetoid

/-- Canonical projection from a concrete diagram to its isomorphism class. -/
def ConcreteDiagram.toFeynmanDiagram (Γ : ConcreteDiagram) : FeynmanDiagram :=
  Quotient.mk concreteDiagramSetoid Γ

/-- Two concrete diagrams represent the same `FeynmanDiagram` iff they are isomorphic. -/
theorem ConcreteDiagram.toFeynmanDiagram_eq_iff {Γ₁ Γ₂ : ConcreteDiagram} :
    Γ₁.toFeynmanDiagram = Γ₂.toFeynmanDiagram ↔ Nonempty (DiagramIso Γ₁ Γ₂) :=
  Quotient.eq

/-- Lift a graph-isomorphism-invariant function from `ConcreteDiagram` to `FeynmanDiagram`. -/
def FeynmanDiagram.lift {α : Sort*} (f : ConcreteDiagram → α)
    (h : ∀ Γ₁ Γ₂ : ConcreteDiagram, Nonempty (DiagramIso Γ₁ Γ₂) → f Γ₁ = f Γ₂) :
    FeynmanDiagram → α :=
  Quotient.lift f h

@[simp]
theorem FeynmanDiagram.lift_mk {α : Sort*} (f : ConcreteDiagram → α)
    (h : ∀ Γ₁ Γ₂ : ConcreteDiagram, Nonempty (DiagramIso Γ₁ Γ₂) → f Γ₁ = f Γ₂)
    (Γ : ConcreteDiagram) :
    FeynmanDiagram.lift f h Γ.toFeynmanDiagram = f Γ := by rfl

/-- Induction principle on `FeynmanDiagram`. -/
theorem FeynmanDiagram.ind {p : FeynmanDiagram → Prop}
    (h : ∀ Γ : ConcreteDiagram, p Γ.toFeynmanDiagram) (Γ : FeynmanDiagram) : p Γ :=
  Quotient.inductionOn Γ h

/-- Choose a concrete representative of a `FeynmanDiagram`. -/
noncomputable def FeynmanDiagram.out (Γ : FeynmanDiagram) : ConcreteDiagram :=
  Quotient.out Γ

@[simp]
theorem FeynmanDiagram.out_eq (Γ : FeynmanDiagram) : Γ.out.toFeynmanDiagram = Γ :=
  Quotient.out_eq Γ

/-- Number of vertices of an isomorphism class of Feynman diagrams. -/
def FeynmanDiagram.numVertices : FeynmanDiagram → ℕ :=
  Quotient.lift (fun Γ ↦ Γ.nv) fun _ _ ⟨φ⟩ ↦ DiagramIso.nv_eq φ

/-- Number of edges of an isomorphism class of Feynman diagrams. -/
def FeynmanDiagram.numEdges : FeynmanDiagram → ℕ :=
  Quotient.lift (fun Γ ↦ Γ.ne) fun _ _ ⟨φ⟩ ↦ DiagramIso.ne_eq φ

@[simp]
theorem FeynmanDiagram.numVertices_mk (Γ : ConcreteDiagram) :
    Γ.toFeynmanDiagram.numVertices = Γ.nv := by rfl

@[simp]
theorem FeynmanDiagram.numEdges_mk (Γ : ConcreteDiagram) :
    Γ.toFeynmanDiagram.numEdges = Γ.ne := by rfl

/-- Every Feynman diagram in `\mathbf{F}` has at least two vertices. -/
theorem FeynmanDiagram.two_le_numVertices (Γ : FeynmanDiagram) : 2 ≤ Γ.numVertices :=
  Quotient.inductionOn Γ fun G ↦ G.two_le_nv

/-- Every Feynman diagram in `\mathbf{F}` has at least one edge. -/
theorem FeynmanDiagram.numEdges_pos (Γ : FeynmanDiagram) : 0 < Γ.numEdges :=
  Quotient.inductionOn Γ fun G ↦ G.ne_pos

/-- Degree of a Feynman diagram for space dimension `d` and kernel Hölder degree `ℓ`:
`\deg \Gamma = \ell |\mathcal{E}| + d (|\mathcal{V}| - 1)` (`eq:Fdeg`). -/
def diagramDeg (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) : ℝ :=
  ℓ * (Γ.numEdges : ℝ) + (d : ℝ) * ((Γ.numVertices - 1 : ℕ) : ℝ)

/-- Unfolding lemma for `diagramDeg`. -/
theorem diagramDeg_def (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) :
    diagramDeg d ℓ Γ = ℓ * (Γ.numEdges : ℝ) + (d : ℝ) * ((Γ.numVertices - 1 : ℕ) : ℝ) := by rfl

/-- Predicate characterizing divergent (non-positive degree) Feynman diagrams `\mathbf{F}_-`. -/
def IsNegDegDiagram (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) : Prop :=
  diagramDeg d ℓ Γ ≤ 0

@[simp]
theorem isNegDegDiagram_iff (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) :
    IsNegDegDiagram d ℓ Γ ↔ diagramDeg d ℓ Γ ≤ 0 := by rfl

/-- Symmetry factor `S_F(\Gamma) = |\mathrm{Aut}(\Gamma)|` on isomorphism classes. -/
noncomputable def symmFactorF : FeynmanDiagram → ℕ :=
  Quotient.lift concreteSymmFactor fun _ _ ⟨φ⟩ ↦ concreteSymmFactor_eq_of_iso φ

@[simp]
theorem symmFactorF_mk (Γ : ConcreteDiagram) :
    symmFactorF Γ.toFeynmanDiagram = concreteSymmFactor Γ := by rfl

/-- The symmetry factor `S_F(\Gamma)` is strictly positive for every `\Gamma \in \mathbf{F}`. -/
theorem symmFactorF_pos (Γ : FeynmanDiagram) : 0 < symmFactorF Γ :=
  Quotient.inductionOn Γ fun G ↦ concreteSymmFactor_pos G

/-! ### Forests, Linear Spans, and Symmetry-Factor Inner Products -/

end

@[expose] public section

/-- A forest of connected Feynman diagrams (`\mathcal{F}`), represented as a finitely supported
multiset `FeynmanDiagram →₀ ℕ` with empty forest `0` and forest product `+`. -/
abbrev DiagramForest := FeynmanDiagram →₀ ℕ

/-- The linear span `\langle \mathbf{F} \rangle` of connected Feynman diagrams over `ℝ`. -/
abbrev DiagramSpan := FeynmanDiagram →₀ ℝ

/-- The commutative symmetric algebra `\langle \mathcal{F} \rangle` of forests of Feynman diagrams
over `ℝ`, with unit `1` representing the empty forest `\emptyset_F` and multiplication `*`
representing the forest product `\tilde{\bullet}_F`. -/
abbrev DiagramForestAlg := MvPolynomial FeynmanDiagram ℝ

end

public section

/-- Non-empty forests of non-positive degree diagrams (`\mathcal{F}_-`). -/
def IsNegDegForest (d : ℕ) (ℓ : ℝ) (F : DiagramForest) : Prop :=
  F ≠ 0 ∧ ∀ Γ ∈ F.support, IsNegDegDiagram d ℓ Γ

@[simp]
theorem isNegDegForest_iff (d : ℕ) (ℓ : ℝ) (F : DiagramForest) :
    IsNegDegForest d ℓ F ↔ F ≠ 0 ∧ ∀ Γ ∈ F.support, IsNegDegDiagram d ℓ Γ := by rfl

/-- Forests (possibly empty) whose components all have non-positive degree
(`\mathcal{F}_- \cup \{\emptyset_F\}`). -/
def IsNegDegForestOrEmpty (d : ℕ) (ℓ : ℝ) (F : DiagramForest) : Prop :=
  ∀ Γ ∈ F.support, IsNegDegDiagram d ℓ Γ

@[simp]
theorem isNegDegForestOrEmpty_iff (d : ℕ) (ℓ : ℝ) (F : DiagramForest) :
    IsNegDegForestOrEmpty d ℓ F ↔ ∀ Γ ∈ F.support, IsNegDegDiagram d ℓ Γ := by rfl

/-- Forest symmetry factor `S_F(\prod \Gamma_i^{r_i}) = \prod r_i! S_F(\Gamma_i)^{r_i}`. -/
noncomputable def forestSymmFactorF (F : DiagramForest) : ℕ :=
  ∏ Γ ∈ F.support, (F Γ).factorial * (symmFactorF Γ) ^ (F Γ)

/-- Unfolding lemma for `forestSymmFactorF`. -/
theorem forestSymmFactorF_def (F : DiagramForest) :
    forestSymmFactorF F = ∏ Γ ∈ F.support, (F Γ).factorial * (symmFactorF Γ) ^ (F Γ) := by rfl

@[simp]
theorem forestSymmFactorF_zero : forestSymmFactorF 0 = 1 := by
  simp [forestSymmFactorF]

@[simp]
theorem forestSymmFactorF_single_one (Γ : FeynmanDiagram) :
    forestSymmFactorF (Finsupp.single Γ 1) = symmFactorF Γ := by
  classical
  simp [forestSymmFactorF]

/-- The forest symmetry factor is strictly positive. -/
theorem forestSymmFactorF_pos (F : DiagramForest) : 0 < forestSymmFactorF F := by
  rw [forestSymmFactorF_def]
  exact Finset.prod_pos fun Γ _ ↦
    Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (symmFactorF_pos Γ))

/-- Canonical embedding of a single forest `F` as a basis monomial in `DiagramForestAlg`. -/
noncomputable def forestMonomialF (F : DiagramForest) : DiagramForestAlg :=
  MvPolynomial.monomial F (1 : ℝ)

/-- Unfolding lemma for `forestMonomialF`. -/
theorem forestMonomialF_def (F : DiagramForest) :
    forestMonomialF F = MvPolynomial.monomial F (1 : ℝ) := by rfl

@[simp]
theorem forestMonomialF_zero : forestMonomialF 0 = 1 := by
  simp [forestMonomialF, MvPolynomial.monomial_zero']

@[simp]
theorem forestMonomialF_single_one (Γ : FeynmanDiagram) :
    forestMonomialF (Finsupp.single Γ 1) = MvPolynomial.X Γ := by
  simp [forestMonomialF, MvPolynomial.X]

@[simp]
theorem forestMonomialF_add (F₁ F₂ : DiagramForest) :
    forestMonomialF (F₁ + F₂) = forestMonomialF F₁ * forestMonomialF F₂ := by
  simp [forestMonomialF]

/-- Inner product on connected diagrams: `\langle \Gamma_1, \Gamma_2 \rangle = \delta S_F`. -/
noncomputable def innerF (x y : DiagramSpan) : ℝ :=
  x.sum fun Γ a ↦ a * y Γ * (symmFactorF Γ : ℝ)

/-- Unfolding lemma for `innerF`. -/
theorem innerF_def (x y : DiagramSpan) :
    innerF x y = x.sum fun Γ a ↦ a * y Γ * (symmFactorF Γ : ℝ) := by rfl

/-- Symmetry of `innerF`. -/
theorem innerF_comm (x y : DiagramSpan) : innerF x y = innerF y x := by
  classical
  simp only [innerF, Finsupp.sum]
  have hx : ∑ Γ ∈ x.support, x Γ * y Γ * (symmFactorF Γ : ℝ) =
      ∑ Γ ∈ x.support ∪ y.support, x Γ * y Γ * (symmFactorF Γ : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_left fun Γ _ hΓ ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hΓ]
  have hy : ∑ Γ ∈ y.support, y Γ * x Γ * (symmFactorF Γ : ℝ) =
      ∑ Γ ∈ x.support ∪ y.support, y Γ * x Γ * (symmFactorF Γ : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_right fun Γ _ hΓ ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hΓ]
  rw [hx, hy]
  refine Finset.sum_congr rfl fun Γ _ ↦ by ring

/-- `innerF` paired with a basis diagram extracts its coefficient times `S_F`. -/
@[simp]
theorem innerF_single_right (x : DiagramSpan) (Γ : FeynmanDiagram) :
    innerF x (Finsupp.single Γ 1) = x Γ * (symmFactorF Γ : ℝ) := by
  rw [innerF_comm, innerF_def, Finsupp.sum_single_index (by simp)]
  simp [mul_comm]

/-- `innerF` paired with a basis diagram on the left. -/
@[simp]
theorem innerF_single_left (Γ : FeynmanDiagram) (y : DiagramSpan) :
    innerF (Finsupp.single Γ 1) y = y Γ * (symmFactorF Γ : ℝ) := by
  rw [innerF_comm, innerF_single_right]

/-- Self inner product of a basis diagram equals `S_F(\Gamma)`. -/
theorem innerF_single_self (Γ : FeynmanDiagram) :
    innerF (Finsupp.single Γ 1) (Finsupp.single Γ 1) = (symmFactorF Γ : ℝ) := by
  rw [innerF_single_left, Finsupp.single_eq_same, one_mul]

/-- Distinct basis diagrams are orthogonal under `innerF`. -/
theorem innerF_single_ne {Γ₁ Γ₂ : FeynmanDiagram} (h : Γ₁ ≠ Γ₂) :
    innerF (Finsupp.single Γ₁ 1) (Finsupp.single Γ₂ 1) = 0 := by
  rw [innerF_single_left, Finsupp.single_eq_of_ne h, zero_mul]

/-- Non-degeneracy of `innerF`. -/
theorem eq_of_innerF_single_eq {x y : DiagramSpan}
    (h : ∀ Γ : FeynmanDiagram, innerF x (Finsupp.single Γ 1) = innerF y (Finsupp.single Γ 1)) :
    x = y := by
  ext Γ
  have hΓ := h Γ
  simp only [innerF_single_right] at hΓ
  have hpos : (symmFactorF Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (symmFactorF_pos Γ).ne'
  exact mul_right_cancel₀ hpos hΓ

/-- Inner product on the forest algebra `\langle \mathcal{F} \rangle`. -/
noncomputable def forestInnerF (x y : DiagramForestAlg) : ℝ :=
  ∑ F ∈ x.support, x.coeff F * y.coeff F * (forestSymmFactorF F : ℝ)

/-- Unfolding lemma for `forestInnerF`. -/
theorem forestInnerF_def (x y : DiagramForestAlg) :
    forestInnerF x y = ∑ F ∈ x.support, x.coeff F * y.coeff F * (forestSymmFactorF F : ℝ) := by
  rfl

/-- Symmetry of `forestInnerF`. -/
theorem forestInnerF_comm (x y : DiagramForestAlg) : forestInnerF x y = forestInnerF y x := by
  classical
  simp only [forestInnerF]
  have hx : ∑ F ∈ x.support, x.coeff F * y.coeff F * (forestSymmFactorF F : ℝ) =
      ∑ F ∈ x.support ∪ y.support, x.coeff F * y.coeff F * (forestSymmFactorF F : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_left fun F _ hF ↦ ?_
    have : x.coeff F = 0 := MvPolynomial.notMem_support_iff.mp hF
    simp [this]
  have hy : ∑ F ∈ y.support, y.coeff F * x.coeff F * (forestSymmFactorF F : ℝ) =
      ∑ F ∈ x.support ∪ y.support, y.coeff F * x.coeff F * (forestSymmFactorF F : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_right fun F _ hF ↦ ?_
    have : y.coeff F = 0 := MvPolynomial.notMem_support_iff.mp hF
    simp [this]
  rw [hx, hy]
  refine Finset.sum_congr rfl fun F _ ↦ by ring

@[simp]
theorem forestInnerF_monomial_right (x : DiagramForestAlg) (F : DiagramForest) :
    forestInnerF x (forestMonomialF F) = x.coeff F * (forestSymmFactorF F : ℝ) := by
  classical
  rw [forestInnerF_comm, forestInnerF_def, forestMonomialF_def]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

@[simp]
theorem forestInnerF_monomial_left (F : DiagramForest) (y : DiagramForestAlg) :
    forestInnerF (forestMonomialF F) y = y.coeff F * (forestSymmFactorF F : ℝ) := by
  rw [forestInnerF_comm, forestInnerF_monomial_right]

/-- Self inner product of a forest monomial equals `S_F(F)`. -/
theorem forestInnerF_monomial_self (F : DiagramForest) :
    forestInnerF (forestMonomialF F) (forestMonomialF F) = (forestSymmFactorF F : ℝ) := by
  classical
  rw [forestInnerF_monomial_left, forestMonomialF_def, MvPolynomial.coeff_monomial]
  simp

/-- Distinct forest monomials are orthogonal under `forestInnerF`. -/
theorem forestInnerF_monomial_ne {F₁ F₂ : DiagramForest} (h : F₁ ≠ F₂) :
    forestInnerF (forestMonomialF F₁) (forestMonomialF F₂) = 0 := by
  classical
  rw [forestInnerF_monomial_left, forestMonomialF_def, MvPolynomial.coeff_monomial]
  simp [h.symm]

private theorem forestInnerF_add_right (x y₁ y₂ : DiagramForestAlg) :
    forestInnerF x (y₁ + y₂) = forestInnerF x y₁ + forestInnerF x y₂ := by
  simp only [forestInnerF_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun F _ ↦ by ring

private theorem forestInnerF_smul_right (x : DiagramForestAlg) (r : ℝ) (y : DiagramForestAlg) :
    forestInnerF x (r • y) = r * forestInnerF x y := by
  simp only [forestInnerF_def, MvPolynomial.coeff_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ by ring

/-- Bilinearity of `forestInnerF` as an `ℝ`-bilinear map. -/
noncomputable def forestInnerFBilin : DiagramForestAlg →ₗ[ℝ] DiagramForestAlg →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ forestInnerF x y
      map_add' := fun y₁ y₂ ↦ forestInnerF_add_right x y₁ y₂
      map_smul' := fun r y ↦ by
        simpa [smul_eq_mul] using forestInnerF_smul_right x r y }
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    change forestInnerF (x₁ + x₂) y = forestInnerF x₁ y + forestInnerF x₂ y
    rw [forestInnerF_comm (x₁ + x₂) y, forestInnerF_comm x₁ y, forestInnerF_comm x₂ y]
    exact forestInnerF_add_right y x₁ x₂
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    change forestInnerF (r • x) y = r * forestInnerF x y
    rw [forestInnerF_comm (r • x) y, forestInnerF_comm x y]
    exact forestInnerF_smul_right y r x

@[simp]
theorem forestInnerFBilin_apply (x y : DiagramForestAlg) :
    forestInnerFBilin x y = forestInnerF x y := by rfl

/-- Tensor-product inner product on
`\langle \mathcal{F} \rangle \otimes \langle \mathcal{F} \rangle`. -/
noncomputable def tensorInnerF :
    (DiagramForestAlg ⊗[ℝ] DiagramForestAlg) →ₗ[ℝ]
      (DiagramForestAlg ⊗[ℝ] DiagramForestAlg) →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    { toFun := fun a₁ ↦
        { toFun := fun b₁ ↦
            TensorProduct.lift
              { toFun := fun a₂ ↦
                  { toFun := fun b₂ ↦ forestInnerF a₁ a₂ * forestInnerF b₁ b₂
                    map_add' := fun y₁ y₂ ↦ by
                      rw [forestInnerF_add_right, mul_add]
                    map_smul' := fun r y ↦ by
                      rw [forestInnerF_smul_right, RingHom.id_apply, smul_eq_mul]
                      ring }
                map_add' := fun x₁ x₂ ↦ by
                  apply LinearMap.ext
                  intro b₂
                  change forestInnerF a₁ (x₁ + x₂) * forestInnerF b₁ b₂ =
                    forestInnerF a₁ x₁ * forestInnerF b₁ b₂ +
                    forestInnerF a₁ x₂ * forestInnerF b₁ b₂
                  rw [forestInnerF_add_right, add_mul]
                map_smul' := fun r x ↦ by
                  apply LinearMap.ext
                  intro b₂
                  change forestInnerF a₁ (r • x) * forestInnerF b₁ b₂ =
                    r * (forestInnerF a₁ x * forestInnerF b₁ b₂)
                  rw [forestInnerF_smul_right]; ring }
          map_add' := fun b₁ b₁' ↦ by
            apply TensorProduct.ext'
            intro a₂ b₂
            change forestInnerF a₁ a₂ * forestInnerF (b₁ + b₁') b₂ =
              forestInnerF a₁ a₂ * forestInnerF b₁ b₂ + forestInnerF a₁ a₂ * forestInnerF b₁' b₂
            rw [forestInnerF_comm (b₁ + b₁'), forestInnerF_add_right,
              forestInnerF_comm b₂ b₁, forestInnerF_comm b₂ b₁', mul_add]
          map_smul' := fun r b₁ ↦ by
            apply TensorProduct.ext'
            intro a₂ b₂
            change forestInnerF a₁ a₂ * forestInnerF (r • b₁) b₂ =
              r * (forestInnerF a₁ a₂ * forestInnerF b₁ b₂)
            rw [forestInnerF_comm (r • b₁), forestInnerF_smul_right,
              forestInnerF_comm b₂ b₁]; ring }
      map_add' := fun a₁ a₁' ↦ by
        apply LinearMap.ext
        intro b₁
        apply TensorProduct.ext'
        intro a₂ b₂
        change forestInnerF (a₁ + a₁') a₂ * forestInnerF b₁ b₂ =
          forestInnerF a₁ a₂ * forestInnerF b₁ b₂ + forestInnerF a₁' a₂ * forestInnerF b₁ b₂
        rw [forestInnerF_comm (a₁ + a₁'), forestInnerF_add_right,
          forestInnerF_comm a₂ a₁, forestInnerF_comm a₂ a₁', add_mul]
      map_smul' := fun r a₁ ↦ by
        apply LinearMap.ext
        intro b₁
        apply TensorProduct.ext'
        intro a₂ b₂
        change forestInnerF (r • a₁) a₂ * forestInnerF b₁ b₂ =
          r * (forestInnerF a₁ a₂ * forestInnerF b₁ b₂)
        rw [forestInnerF_comm (r • a₁), forestInnerF_smul_right,
          forestInnerF_comm a₂ a₁]; ring }

@[simp]
theorem tensorInnerF_tmul (a₁ b₁ a₂ b₂ : DiagramForestAlg) :
    tensorInnerF (a₁ ⊗ₜ[ℝ] b₁) (a₂ ⊗ₜ[ℝ] b₂) = forestInnerF a₁ a₂ * forestInnerF b₁ b₂ := by rfl

/-- Non-degeneracy of `forestInnerF` on `DiagramForestAlg`. -/
theorem eq_of_forestInnerF_monomial_eq {x y : DiagramForestAlg}
    (h : ∀ F : DiagramForest,
      forestInnerF x (forestMonomialF F) = forestInnerF y (forestMonomialF F)) :
    x = y := by
  ext F
  have hF := h F
  simp only [forestInnerF_monomial_right] at hF
  have hpos : (forestSymmFactorF F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (forestSymmFactorF_pos F).ne'
  exact mul_right_cancel₀ hpos hF

/-- Non-degeneracy of `tensorInnerF` on `DiagramForestAlg ⊗[ℝ] DiagramForestAlg`. -/
theorem eq_of_tensorInnerF_monomial_eq {t₁ t₂ : DiagramForestAlg ⊗[ℝ] DiagramForestAlg}
    (h : ∀ F₁ F₂ : DiagramForest,
      tensorInnerF t₁ (forestMonomialF F₁ ⊗ₜ[ℝ] forestMonomialF F₂) =
        tensorInnerF t₂ (forestMonomialF F₁ ⊗ₜ[ℝ] forestMonomialF F₂)) :
    t₁ = t₂ := by
  classical
  have hdiff : ∀ F₁ F₂ : DiagramForest,
      tensorInnerF (t₁ - t₂) (forestMonomialF F₁ ⊗ₜ[ℝ] forestMonomialF F₂) = 0 := by
    intro F₁ F₂
    rw [map_sub, LinearMap.sub_apply, h F₁ F₂, sub_self]
  suffices hzero : t₁ - t₂ = 0 from sub_eq_zero.mp hzero
  set t := t₁ - t₂
  let b : Module.Basis DiagramForest ℝ DiagramForestAlg :=
    AddMonoidAlgebra.basis DiagramForest ℝ
  let c : DiagramForest × DiagramForest → ℝ := fun p ↦ ((b.tensorProduct b).repr t) p
  have hb : ∀ F : DiagramForest, b F = forestMonomialF F := by
    intro F
    rw [AddMonoidAlgebra.basis_apply]
    rfl
  have ht : t = ∑ p ∈ ((b.tensorProduct b).repr t).support,
      c p • (forestMonomialF p.1 ⊗ₜ[ℝ] forestMonomialF p.2) := by
    conv_lhs => rw [← (b.tensorProduct b).linearCombination_repr t]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun ⟨G₁, G₂⟩ _ ↦ ?_
    simp [c, Module.Basis.tensorProduct_apply, hb]
  have hc : ∀ p, c p = 0 := by
    intro ⟨F₁, F₂⟩
    have h0 := hdiff F₁ F₂
    rw [ht, map_sum, LinearMap.sum_apply] at h0
    have hterm : ∀ p ∈ ((b.tensorProduct b).repr t).support,
        tensorInnerF (c p • (forestMonomialF p.1 ⊗ₜ[ℝ] forestMonomialF p.2))
          (forestMonomialF F₁ ⊗ₜ[ℝ] forestMonomialF F₂) =
        if p = (F₁, F₂) then
          c (F₁, F₂) * ((forestSymmFactorF F₁ : ℝ) * (forestSymmFactorF F₂ : ℝ))
        else 0 := by
      intro ⟨G₁, G₂⟩ _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, tensorInnerF_tmul]
      by_cases h1 : G₁ = F₁ <;> by_cases h2 : G₂ = F₂
      · subst h1; subst h2
        rw [forestInnerF_monomial_self, forestInnerF_monomial_self]
        simp
      · simp [forestInnerF_monomial_ne h2, h2]
      · simp [forestInnerF_monomial_ne h1, h1]
      · simp [forestInnerF_monomial_ne h1, h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
    split_ifs at h0 with hmem
    · have hpos : (forestSymmFactorF F₁ : ℝ) * (forestSymmFactorF F₂ : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (forestSymmFactorF_pos F₁).ne')
          (Nat.cast_ne_zero.mpr (forestSymmFactorF_pos F₂).ne')
      exact (mul_eq_zero.mp h0).resolve_right hpos
    · exact Finsupp.notMem_support_iff.mp hmem
  rw [ht]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [hc p, zero_smul]

end

end Papers.arxiv_2501_08151
