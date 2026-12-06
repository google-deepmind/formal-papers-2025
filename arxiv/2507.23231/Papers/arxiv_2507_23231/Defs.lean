module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Perfecting the Line
   Graph", arXiv:2507.23231, https://arxiv.org/abs/2507.23231. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.InformationTheory.Hamming

import Mathlib.Tactic.FinCases

/-!
# Core Definitions: Ordered and Symmetric Edge-Stage Lifts

This module formalizes Section 2 of *Perfecting the Line Graph* (`arXiv:2507.23231`):
- **Definition 1 (`def:ordered-lift`)**: the bipartite graph $B_{\mathrm{HL}}(G, \phi)$ and the
  ordered lift $\mathrm{HL}_2(G, \phi) = L(B_{\mathrm{HL}}(G, \phi))$, together with its
  intrinsic ordered-edge realization.
- **Lemma 1 (`Lemma 1`)**: equivalence between bipartite endpoint-sharing, one-coordinate
  agreement on distinct ordered edges, and Hamming distance $1$ on ordered pairs.
- **Definition 2 (`def:symmetric-lift`)**: the bipartite double cover $B_{\mathrm{HL}'}(G) =
  G \otimes K_2$ (`SimpleGraph.bipartiteDoubleCover G`) and the symmetric lift
  $\mathrm{HL}'_2(G) = L(B_{\mathrm{HL}'}(G))$.
- **Proposition 1 (`prop:HLprime2-is-linegraph`)**: canonical isomorphism between the extrinsic
  line-graph model $\mathrm{HL}'_2(G) = L(B_{\mathrm{HL}'}(G))$ and the intrinsic ordered-edge
  model on $\{(u, v) : \{u, v\} \in E(G)\}$ with one-coordinate agreement.
- **Proposition 2 (`prop:HL2-induced-in-HLprime2`)**: for any labeling $\phi : V \to \mathbb{N}$,
  $\mathrm{HL}_2(G, \phi) \cong \mathrm{HL}'_2(G)[S_\phi]$.
- **Lemma 2 (`lem:ordered-lift-acyclic-orientation`)**: $\mathrm{HL}_2(G, \phi)$ depends only on
  the acyclic orientation induced by $\phi$, and the number of distinct ordered lifts obtainable
  from $G$ is at most the number of acyclic orientations of $G$.
- **Section 2.2.1 Examples**: explicit $3$-vertex path (`pathGraph 3`) labelings showing Case A
  disconnected and Case B connected.
-/

@[expose] public section

namespace Papers.arxiv_2507_23231

open SimpleGraph

/-! ### 1. Ordered Lift `HL₂(G, φ)` and Intrinsic Ordered-Edge Model (Definition 1 & Lemma 1) -/

section OrderedLift

variable {V : Type*}

/-- **Definition 1 (`\label{def:ordered-lift}`, bipartite cover $B_{\mathrm{HL}}(G)$)**:
Given a simple graph `G` and a vertex labeling `φ : V → ℕ`, `orderedBipartiteCover G φ` is the
bipartite graph on `V ⊕ V` (`V' ⊔ V''`) with an edge between `Sum.inl u` ($u'$) and `Sum.inr v`
($v''$) whenever `G.Adj u v` and `φ u < φ v`. -/
def orderedBipartiteCover (G : SimpleGraph V) (φ : V → ℕ) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inr v => G.Adj u v ∧ φ u < φ v
    | .inr v, .inl u => G.Adj u v ∧ φ u < φ v
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

@[simp]
theorem orderedBipartiteCover_adj_inl_inr (G : SimpleGraph V) (φ : V → ℕ) (u v : V) :
    (orderedBipartiteCover G φ).Adj (.inl u) (.inr v) ↔ G.Adj u v ∧ φ u < φ v :=
  Iff.rfl

@[simp]
theorem orderedBipartiteCover_adj_inr_inl (G : SimpleGraph V) (φ : V → ℕ) (v u : V) :
    (orderedBipartiteCover G φ).Adj (.inr v) (.inl u) ↔ G.Adj u v ∧ φ u < φ v :=
  Iff.rfl

@[simp]
theorem not_orderedBipartiteCover_adj_inl_inl (G : SimpleGraph V) (φ : V → ℕ) (u v : V) :
    ¬ (orderedBipartiteCover G φ).Adj (.inl u) (.inl v) :=
  id

@[simp]
theorem not_orderedBipartiteCover_adj_inr_inr (G : SimpleGraph V) (φ : V → ℕ) (u v : V) :
    ¬ (orderedBipartiteCover G φ).Adj (.inr u) (.inr v) :=
  id

/-- Scoped decidability instance for adjacency in `orderedBipartiteCover G φ`. -/
scoped instance instDecidableRelOrderedBipartiteCoverAdj (G : SimpleGraph V) (φ : V → ℕ)
    [DecidableRel G.Adj] : DecidableRel (orderedBipartiteCover G φ).Adj
  | .inl u, .inr v => inferInstanceAs (Decidable (G.Adj u v ∧ φ u < φ v))
  | .inr v, .inl u => inferInstanceAs (Decidable (G.Adj u v ∧ φ u < φ v))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- `orderedBipartiteCover G φ` is a subgraph of `G.bipartiteDoubleCover`. -/
theorem orderedBipartiteCover_le_bipartiteDoubleCover (G : SimpleGraph V) (φ : V → ℕ) :
    orderedBipartiteCover G φ ≤ G.bipartiteDoubleCover := by
  intro x y h
  cases x <;> cases y
  · exact False.elim h
  · exact h.1
  · exact h.1.symm
  · exact False.elim h

/-- `orderedBipartiteCover G φ` is bipartite, with parts `Sum.inl '' univ` and `Sum.inr '' univ`. -/
theorem isBipartite_orderedBipartiteCover (G : SimpleGraph V) (φ : V → ℕ) :
    (orderedBipartiteCover G φ).IsBipartite :=
  Colorable.mono_left (orderedBipartiteCover_le_bipartiteDoubleCover G φ)
    G.isBipartiteWith_bipartiteDoubleCover.isBipartite

/-- **Definition 1 (`\label{def:ordered-lift}`, ordered lift $\mathrm{HL}_2(G)$)**:
The ordered lift `orderedLift G φ` is the line graph `L(B_HL(G, φ))` of
`orderedBipartiteCover G φ`. -/
def orderedLift (G : SimpleGraph V) (φ : V → ℕ) :
    SimpleGraph (orderedBipartiteCover G φ).edgeSet :=
  (orderedBipartiteCover G φ).lineGraph

theorem orderedLift_def (G : SimpleGraph V) (φ : V → ℕ) :
    orderedLift G φ = (orderedBipartiteCover G φ).lineGraph :=
  rfl

/-- Intrinsic vertex carrier of the ordered lift $\mathrm{HL}_2(G, \phi)$: ordered pairs `(u, v)`
with `{u, v} ∈ E(G)` and `φ u < φ v`. -/
abbrev OrderedLiftVert (G : SimpleGraph V) (φ : V → ℕ) : Type _ :=
  {p : V × V // G.Adj p.1 p.2 ∧ φ p.1 < φ p.2}

/-- Intrinsic ordered-edge realization of $\mathrm{HL}_2(G, \phi)$ on `OrderedLiftVert G φ`:
distinct directed edges `(u, v)` and `(x, y)` are adjacent iff `u = x` (shared tail) or `v = y`
(shared head). -/
def orderedLiftIntrinsic (G : SimpleGraph V) (φ : V → ℕ) :
    SimpleGraph (OrderedLiftVert G φ) where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2)
  symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem orderedLiftIntrinsic_adj_iff (G : SimpleGraph V) (φ : V → ℕ)
    (e₁ e₂ : OrderedLiftVert G φ) :
    (orderedLiftIntrinsic G φ).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) :=
  Iff.rfl

/-- Scoped decidability instance for adjacency in `orderedLiftIntrinsic G φ`. -/
scoped instance instDecidableRelOrderedLiftIntrinsicAdj [DecidableEq V] (G : SimpleGraph V)
    (φ : V → ℕ) :
    DecidableRel (orderedLiftIntrinsic G φ).Adj :=
  fun e₁ e₂ ↦ inferInstanceAs (Decidable (e₁ ≠ e₂ ∧ (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2)))

/-- Encoding of an ordered pair `(u, v) : V × V` as a `Fin 2 → V` tuple for Hamming distance. -/
def pairVec (p : V × V) : Fin 2 → V :=
  ![p.1, p.2]

@[simp]
theorem pairVec_zero (p : V × V) : pairVec p 0 = p.1 :=
  rfl

@[simp]
theorem pairVec_one (p : V × V) : pairVec p 1 = p.2 :=
  rfl

/-- Two pairs in `V × V` have Hamming distance `1` iff they differ and agree in at least one
coordinate (equivalently, agree in one coordinate and differ in the other). -/
theorem hammingDist_pairVec_eq_one_iff [DecidableEq V] (p q : V × V) :
    hammingDist (pairVec p) (pairVec q) = 1 ↔ p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i; fin_cases i <;> simp
  rw [hammingDist, huniv, Finset.filter_insert, Finset.filter_singleton]
  rcases p with ⟨u, v⟩
  rcases q with ⟨x, y⟩
  by_cases h1 : u = x <;> by_cases h2 : v = y <;> simp [pairVec, h1, h2]

/-- Extracts `(u, v)` from a cross-part unordered pair `s(.inl u, .inr v) : Sym2 (V ⊕ V)`. -/
def decodeBipartiteSym2 (e : Sym2 (V ⊕ V)) : Option (V × V) :=
  Sym2.lift
    ⟨fun x y ↦ match x, y with
      | .inl u, .inr v => some (u, v)
      | .inr v, .inl u => some (u, v)
      | .inl _, .inl _ => none
      | .inr _, .inr _ => none,
     fun x y ↦ by cases x <;> cases y <;> rfl⟩ e

@[simp]
theorem decodeBipartiteSym2_inl_inr (u v : V) :
    decodeBipartiteSym2 s(.inl u, .inr v) = some (u, v) :=
  rfl

@[simp]
theorem decodeBipartiteSym2_inr_inl (v u : V) :
    decodeBipartiteSym2 s(.inr v, .inl u) = some (u, v) :=
  rfl

/-- Canonical bijection from `OrderedLiftVert G φ` to `(orderedBipartiteCover G φ).edgeSet`,
sending `(u, v)` with `φ u < φ v` to the bipartite edge `s(.inl u, .inr v)`. -/
def orderedLiftVertEquivEdgeSet (G : SimpleGraph V) (φ : V → ℕ) :
    OrderedLiftVert G φ ≃ (orderedBipartiteCover G φ).edgeSet where
  toFun p := ⟨s(.inl p.1.1, .inr p.1.2), p.2⟩
  invFun e := by
    refine ⟨(decodeBipartiteSym2 e.1).get ?_, ?_⟩
    · rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he
        cases x <;> cases y
        · exact False.elim he
        · rfl
        · rfl
        · exact False.elim he
    · rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he
        cases x <;> cases y
        · exact False.elim he
        · exact he
        · exact he
        · exact False.elim he
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨e, he⟩
    ext1
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at he
      cases x <;> cases y
      · exact False.elim he
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim he

@[simp]
theorem orderedLiftVertEquivEdgeSet_apply_val (G : SimpleGraph V) (φ : V → ℕ)
    (p : OrderedLiftVert G φ) :
    ((orderedLiftVertEquivEdgeSet G φ p : (orderedBipartiteCover G φ).edgeSet) : Sym2 (V ⊕ V)) =
      s(.inl p.1.1, .inr p.1.2) :=
  rfl

/-- **Lemma 1 (`Lemma 1`, `perfect_anew__18_.tex:L154-L161`, isomorphism form)**:
The ordered lift `orderedLift G φ = L(B_HL(G, φ))` is canonically isomorphic to the intrinsic
ordered-edge graph `orderedLiftIntrinsic G φ`. -/
def orderedLiftIsoIntrinsic (G : SimpleGraph V) (φ : V → ℕ) :
    orderedLiftIntrinsic G φ ≃g orderedLift G φ where
  toEquiv := orderedLiftVertEquivEdgeSet G φ
  map_rel_iff' := by
    intro e₁ e₂
    simp only [orderedLift, lineGraph_adj_iff_exists, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      orderedLiftIntrinsic_adj_iff, orderedLiftVertEquivEdgeSet_apply_val]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨z, hz₁, hz₂⟩
      simp only [Sym2.mem_iff] at hz₁ hz₂
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
      · exact Or.inl (Sum.inl.inj h)
      · cases h
      · cases h
      · exact Or.inr (Sum.inr.inj h)
    · rintro (hu | hv)
      · refine ⟨.inl e₁.1.1, Sym2.mem_mk_left _ _, ?_⟩
        rw [hu]
        exact Sym2.mem_mk_left _ _
      · refine ⟨.inr e₁.1.2, Sym2.mem_mk_right _ _, ?_⟩
        rw [hv]
        exact Sym2.mem_mk_right _ _

/-- **Lemma 1 (`Lemma 1`, `perfect_anew__18_.tex:L154-L161`, three-way equivalence)**:
For any vertices `e₁, e₂ : OrderedLiftVert G φ` of the ordered lift, the following are equivalent:
1. their bipartite edges `u'v''` and `x'y''` are adjacent in `orderedLift G φ` (share an endpoint
   in `orderedBipartiteCover G φ` and are distinct);
2. `e₁ ≠ e₂` and they agree in tail (`u = x`) or head (`v = y`);
3. the ordered pairs `(u, v)` and `(x, y)` have Hamming distance `1` in `V × V`. -/
theorem orderedLift_adj_tfae [DecidableEq V] (G : SimpleGraph V) (φ : V → ℕ)
    (e₁ e₂ : OrderedLiftVert G φ) :
    ((orderedLift G φ).Adj (orderedLiftVertEquivEdgeSet G φ e₁)
        (orderedLiftVertEquivEdgeSet G φ e₂) ↔
      (e₁ ≠ e₂ ∧ (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2))) ∧
    ((orderedLiftIntrinsic G φ).Adj e₁ e₂ ↔
      hammingDist (pairVec e₁.1) (pairVec e₂.1) = 1) := by
  refine ⟨?_, ?_⟩
  · exact (orderedLiftIsoIntrinsic G φ).map_rel_iff'
  · rw [orderedLiftIntrinsic_adj_iff, hammingDist_pairVec_eq_one_iff, ne_eq, Subtype.ext_iff]

end OrderedLift

/-! ### 2. Symmetric Lift `HL'₂(G)` and Intrinsic Ordered-Edge Model (Definition 2 & Prop. 1) -/

section SymmetricLift

variable {V : Type*}

/-- **Definition 2 (`\label{def:symmetric-lift}`, bipartite double cover $B_{\mathrm{HL}'}(G)$)**:
The bipartite graph $B_{\mathrm{HL}'}(G)$ on $V' \sqcup V''$ (`V ⊕ V`) with edges $u'v''$ and
$v'u''$ for each $\{u, v\} \in E(G)$, coinciding with Mathlib's canonical bipartite double cover
`G.bipartiteDoubleCover` ($G \otimes K_2$). -/
abbrev symmetricBipartiteCover (G : SimpleGraph V) : SimpleGraph (V ⊕ V) :=
  G.bipartiteDoubleCover

/-- **Definition 2 (`\label{def:symmetric-lift}`, symmetric lift $\mathrm{HL}'_2(G)$)**:
The symmetric lift `symmetricLift G` is the line graph `L(B_HL'(G))` of the canonical bipartite
double cover `G.bipartiteDoubleCover`. -/
def symmetricLift (G : SimpleGraph V) : SimpleGraph G.bipartiteDoubleCover.edgeSet :=
  G.bipartiteDoubleCover.lineGraph

theorem symmetricLift_def (G : SimpleGraph V) :
    symmetricLift G = G.bipartiteDoubleCover.lineGraph :=
  rfl

/-- Intrinsic vertex carrier $V(\mathrm{HL}'_2(G)) = \{(u, v) : \{u, v\} \in E(G)\}$ of ordered
edges of `G`. -/
abbrev SymLiftVert (G : SimpleGraph V) : Type _ :=
  {p : V × V // G.Adj p.1 p.2}

/-- Intrinsic ordered-edge realization of $\mathrm{HL}'_2(G)$ on `SymLiftVert G`: two distinct
ordered edges `(u, v)` and `(x, y)` are adjacent iff `u = x` (shared tail) or `v = y` (shared
head). -/
def symmetricLiftIntrinsic (G : SimpleGraph V) : SimpleGraph (SymLiftVert G) where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2)
  symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem symmetricLiftIntrinsic_adj_iff (G : SimpleGraph V) (e₁ e₂ : SymLiftVert G) :
    (symmetricLiftIntrinsic G).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) :=
  Iff.rfl

/-- Scoped decidability instance for adjacency in `symmetricLiftIntrinsic G`. -/
scoped instance instDecidableRelSymmetricLiftIntrinsicAdj [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel (symmetricLiftIntrinsic G).Adj :=
  fun e₁ e₂ ↦ inferInstanceAs (Decidable (e₁ ≠ e₂ ∧ (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2)))

/-- Hamming-distance-`1` characterization of adjacency in `symmetricLiftIntrinsic G`. -/
theorem symmetricLiftIntrinsic_adj_iff_hammingDist [DecidableEq V] (G : SimpleGraph V)
    (e₁ e₂ : SymLiftVert G) :
    (symmetricLiftIntrinsic G).Adj e₁ e₂ ↔ hammingDist (pairVec e₁.1) (pairVec e₂.1) = 1 := by
  rw [symmetricLiftIntrinsic_adj_iff, hammingDist_pairVec_eq_one_iff, ne_eq, Subtype.ext_iff]

/-- Canonical bijection between ordered edges `SymLiftVert G` and edges of the bipartite double
cover `G.bipartiteDoubleCover.edgeSet`, sending `(u, v)` to `s(.inl u, .inr v)`. -/
def symLiftVertEquivEdgeSet (G : SimpleGraph V) :
    SymLiftVert G ≃ G.bipartiteDoubleCover.edgeSet where
  toFun p := ⟨s(.inl p.1.1, .inr p.1.2), p.2⟩
  invFun e := by
    refine ⟨(decodeBipartiteSym2 e.1).get ?_, ?_⟩
    · rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he
        cases x <;> cases y
        · exact False.elim he
        · rfl
        · rfl
        · exact False.elim he
    · rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he
        cases x <;> cases y
        · exact False.elim he
        · exact he
        · exact he.symm
        · exact False.elim he
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨e, he⟩
    ext1
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at he
      cases x <;> cases y
      · exact False.elim he
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim he

theorem symLiftVertEquivEdgeSet_apply_val (G : SimpleGraph V) (p : SymLiftVert G) :
    ((symLiftVertEquivEdgeSet G p : G.bipartiteDoubleCover.edgeSet) : Sym2 (V ⊕ V)) =
      s(.inl p.1.1, .inr p.1.2) :=
  rfl

/-- **Proposition 1**:
For every simple graph `G`, the symmetric lift `symmetricLift G = L(B_HL'(G))` is canonically
isomorphic to the intrinsic ordered-edge graph `symmetricLiftIntrinsic G` on
`{(u, v) : G.Adj u v}` with adjacency given by distinct one-coordinate agreement (`u = x ∨ v = y`).
-/
def symmetricLiftIsoIntrinsic (G : SimpleGraph V) :
    symmetricLift G ≃g symmetricLiftIntrinsic G where
  toEquiv := (symLiftVertEquivEdgeSet G).symm
  map_rel_iff' := by
    intro e₁ e₂
    obtain ⟨p₁, rfl⟩ := (symLiftVertEquivEdgeSet G).surjective e₁
    obtain ⟨p₂, rfl⟩ := (symLiftVertEquivEdgeSet G).surjective e₂
    simp only [Equiv.symm_apply_apply, symmetricLiftIntrinsic_adj_iff, symmetricLift,
      lineGraph_adj_iff_exists, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      symLiftVertEquivEdgeSet_apply_val]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro (hu | hv)
      · refine ⟨.inl p₁.1.1, Sym2.mem_mk_left _ _, ?_⟩
        rw [hu]
        exact Sym2.mem_mk_left _ _
      · refine ⟨.inr p₁.1.2, Sym2.mem_mk_right _ _, ?_⟩
        rw [hv]
        exact Sym2.mem_mk_right _ _
    · rintro ⟨z, hz₁, hz₂⟩
      simp only [Sym2.mem_iff] at hz₁ hz₂
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
      · exact Or.inl (Sum.inl.inj h)
      · cases h
      · cases h
      · exact Or.inr (Sum.inr.inj h)

theorem symmetricLiftIsoIntrinsic_apply (G : SimpleGraph V)
    (e : G.bipartiteDoubleCover.edgeSet) :
    symmetricLiftIsoIntrinsic G e = (symLiftVertEquivEdgeSet G).symm e :=
  rfl

theorem symmetricLiftIsoIntrinsic_symm_apply (G : SimpleGraph V) (p : SymLiftVert G) :
    (symmetricLiftIsoIntrinsic G).symm p = symLiftVertEquivEdgeSet G p :=
  rfl

/-- Scoped decidability instance for adjacency in `symmetricLift G`. -/
scoped instance instDecidableRelSymmetricLiftAdj [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel (symmetricLift G).Adj :=
  fun _ _ ↦ decidable_of_iff _ (symmetricLiftIsoIntrinsic G).map_rel_iff'

/-- Vertex cardinality of `symmetricLift G`: `2 * #G.edgeFinset`. -/
theorem card_symmetricLift_vert [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card G.bipartiteDoubleCover.edgeSet = 2 * G.edgeFinset.card := by
  classical
  rw [← G.bipartiteDoubleCover.edgeFinset_card, G.card_edgeFinset_bipartiteDoubleCover]

/-- Graph isomorphisms of base graphs induce canonical graph isomorphisms of their symmetric
lifts. -/
def symmetricLiftCongr {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    symmetricLift G ≃g symmetricLift H :=
  let mid : symmetricLiftIntrinsic G ≃g symmetricLiftIntrinsic H :=
    { toEquiv :=
        { toFun := fun p ↦ ⟨(f p.1.1, f p.1.2), f.map_adj_iff.mpr p.2⟩
          invFun := fun q ↦ ⟨(f.symm q.1.1, f.symm q.1.2), f.symm.map_adj_iff.mpr q.2⟩
          left_inv := fun _ ↦ by ext <;> simp
          right_inv := fun _ ↦ by ext <;> simp }
      map_rel_iff' := by
        intro p₁ p₂
        simp [Subtype.ext_iff, Prod.ext_iff, f.injective.eq_iff] }
  (symmetricLiftIsoIntrinsic G).trans (mid.trans (symmetricLiftIsoIntrinsic H).symm)

end SymmetricLift

/-! ### 3. Sheet Selection & Acyclic Orientations (Proposition 2 & Lemma 2) -/

section SheetAndOrientation

variable {V : Type*}

/-- The sheet subset $S_\phi \subseteq V(\mathrm{HL}'_2(G))$ of Proposition 2, in the intrinsic
ordered-edge model. -/
def orderedSheetIntrinsic (G : SimpleGraph V) (φ : V → ℕ) : Set (SymLiftVert G) :=
  {p : SymLiftVert G | φ p.1.1 < φ p.1.2}

/-- The sheet subset $S_\phi \subseteq V(\mathrm{HL}'_2(G))$ in `G.bipartiteDoubleCover.edgeSet`. -/
def orderedSheet (G : SimpleGraph V) (φ : V → ℕ) : Set G.bipartiteDoubleCover.edgeSet :=
  symLiftVertEquivEdgeSet G '' orderedSheetIntrinsic G φ

/-- **Proposition 2 (`\label{prop:HL2-induced-in-HLprime2}`, intrinsic carrier)**:
For any graph `G` and labeling `φ : V → ℕ`, `orderedLiftIntrinsic G φ` is isomorphic to the
induced subgraph `(symmetricLiftIntrinsic G).induce (orderedSheetIntrinsic G φ)`. -/
def orderedLiftIntrinsicIsoInduce (G : SimpleGraph V) (φ : V → ℕ) :
    orderedLiftIntrinsic G φ ≃g
      (symmetricLiftIntrinsic G).induce (orderedSheetIntrinsic G φ) where
  toEquiv :=
    { toFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      invFun := fun q ↦ ⟨q.1.1, q.1.2, q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro p₁ p₂
    simp [Subtype.ext_iff]

/-- **Proposition 2**:
For any graph `G` and labeling `φ : V → ℕ`, the ordered lift $\mathrm{HL}_2(G, \phi)$ is
isomorphic to the induced subgraph $\mathrm{HL}'_2(G)[S_\phi]$. -/
def orderedLiftIsoInduceSymmetricLift (G : SimpleGraph V) (φ : V → ℕ) :
    orderedLift G φ ≃g (symmetricLift G).induce (orderedSheet G φ) := by
  let sheetIso :
      (symmetricLiftIntrinsic G).induce (orderedSheetIntrinsic G φ) ≃g
        (symmetricLift G).induce (orderedSheet G φ) :=
    { toEquiv :=
        { toFun := fun q ↦ ⟨symLiftVertEquivEdgeSet G q.1, ⟨q.1, q.2, rfl⟩⟩
          invFun := fun r ↦
            ⟨(symLiftVertEquivEdgeSet G).symm r.1, by
              obtain ⟨p, hp, hpeq⟩ := r.2
              rw [← hpeq, Equiv.symm_apply_apply]
              exact hp⟩
          left_inv := fun _ ↦ Subtype.ext ((symLiftVertEquivEdgeSet G).symm_apply_apply _)
          right_inv := fun _ ↦ Subtype.ext ((symLiftVertEquivEdgeSet G).apply_symm_apply _) }
      map_rel_iff' := by
        intro q₁ q₂
        change (symmetricLift G).Adj (symLiftVertEquivEdgeSet G q₁.1)
            (symLiftVertEquivEdgeSet G q₂.1) ↔
          (symmetricLiftIntrinsic G).Adj q₁.1 q₂.1
        exact (symmetricLiftIsoIntrinsic G).symm.map_rel_iff' }
  exact (orderedLiftIsoIntrinsic G φ).symm.trans
    ((orderedLiftIntrinsicIsoInduce G φ).trans sheetIso)

/-- The acyclic orientation of `G` induced by an injective labeling `φ : V → ℕ`, orienting each
edge from smaller label to larger label. -/
def acyclicOrientationOfLabeling (G : SimpleGraph V) (φ : V → ℕ) (hφ : Function.Injective φ) :
    G.AcyclicOrientation :=
  AcyclicOrientation.ofHeight G φ fun ⦃_ _⦄ hadj ↦
    lt_or_gt_of_ne (hφ.ne (G.ne_of_adj hadj))

@[simp]
theorem acyclicOrientationOfLabeling_adj_iff (G : SimpleGraph V) (φ : V → ℕ)
    (hφ : Function.Injective φ) (u v : V) :
    (acyclicOrientationOfLabeling G φ hφ).toDigraph.Adj u v ↔ G.Adj u v ∧ φ u < φ v :=
  AcyclicOrientation.ofHeight_adj_iff G φ _ u v

/-- Bipartite cover $B_\rho(G)$ associated directly to an acyclic orientation
`ρ : G.AcyclicOrientation`. -/
def orientedBipartiteCover (G : SimpleGraph V) (ρ : G.AcyclicOrientation) :
    SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inr v => ρ.toDigraph.Adj u v
    | .inr v, .inl u => ρ.toDigraph.Adj u v
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Line-graph lift $L(B_\rho(G))$ associated directly to an acyclic orientation `ρ`. -/
def orientedLift (G : SimpleGraph V) (ρ : G.AcyclicOrientation) :
    SimpleGraph (orientedBipartiteCover G ρ).edgeSet :=
  (orientedBipartiteCover G ρ).lineGraph

/-- `orderedBipartiteCover G φ` coincides on the nose with `orientedBipartiteCover` for
`acyclicOrientationOfLabeling G φ hφ`. -/
theorem orderedBipartiteCover_eq_orientedBipartiteCover (G : SimpleGraph V) (φ : V → ℕ)
    (hφ : Function.Injective φ) :
    orderedBipartiteCover G φ =
      orientedBipartiteCover G (acyclicOrientationOfLabeling G φ hφ) := by
  ext x y
  cases x <;> cases y <;> rfl

/-- Canonical realization of `orientedLift G ρ` as a simple graph on `G.edgeSet`, where two
distinct undirected edges are adjacent iff their `ρ`-oriented arcs share tail or share head. -/
def orientedEdgeLift (G : SimpleGraph V) (ρ : G.AcyclicOrientation) :
    SimpleGraph G.edgeSet where
  Adj e₁ e₂ :=
    e₁ ≠ e₂ ∧
      ∃ u v x y : V,
        e₁.1 = s(u, v) ∧ ρ.toDigraph.Adj u v ∧
        e₂.1 = s(x, y) ∧ ρ.toDigraph.Adj x y ∧
        (u = x ∨ v = y)
  symm := ⟨by
    rintro e₁ e₂ ⟨hne, u, v, x, y, he₁, h₁, he₂, h₂, hor⟩
    exact ⟨hne.symm, x, y, u, v, he₂, h₂, he₁, h₁, hor.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- `orientedLift G ρ` is canonically isomorphic to `orientedEdgeLift G ρ` on the fixed vertex
type `G.edgeSet`. -/
noncomputable def orientedLiftIsoOrientedEdgeLift (G : SimpleGraph V)
    (ρ : G.AcyclicOrientation) :
    orientedLift G ρ ≃g orientedEdgeLift G ρ := by
  have hextract : ∀ (e : (orientedBipartiteCover G ρ).edgeSet),
      ∃ a b : V, e.1 = s(.inl a, .inr b) ∧ ρ.toDigraph.Adj a b := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ p q =>
      rw [mem_edgeSet] at he
      cases p <;> cases q
      · exact False.elim he
      · exact ⟨_, _, rfl, he⟩
      · exact ⟨_, _, Sym2.eq_swap, he⟩
      · exact False.elim he
  let proj : (orientedBipartiteCover G ρ).edgeSet → G.edgeSet := fun e ↦
    ⟨Sym2.map (Sum.elim id id) e.1, by
      obtain ⟨a, b, heq, hab⟩ := hextract e
      rw [heq]
      exact ρ.adj_of_toDigraph_adj hab⟩
  have hbij : Function.Bijective proj := by
    refine ⟨fun e₁ e₂ hmap ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · obtain ⟨u, v, he₁, h₁⟩ := hextract e₁
      obtain ⟨x, y, he₂, h₂⟩ := hextract e₂
      have hm : Sym2.map (Sum.elim id id) e₁.1 = Sym2.map (Sum.elim id id) e₂.1 :=
        congrArg Subtype.val hmap
      rw [he₁, he₂] at hm
      change s(u, v) = s(x, y) at hm
      rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Subtype.ext (he₁.trans he₂.symm)
      · exact False.elim (ρ.not_adj_symm h₁ h₂)
    · induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet] at he
        rcases ρ.adj_iff_or_rev.mp he with huv | hvu
        · exact ⟨⟨s(.inl u, .inr v), huv⟩, Subtype.ext rfl⟩
        · exact ⟨⟨s(.inl v, .inr u), hvu⟩, Subtype.ext Sym2.eq_swap⟩
  refine
    { toEquiv := Equiv.ofBijective proj hbij
      map_rel_iff' := fun {e₁ e₂} ↦ ?_ }
  simp only [Equiv.ofBijective_apply]
  constructor
  · rintro ⟨hne, u, v, x, y, he₁, h₁, he₂, h₂, hor⟩
    refine lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hne (congrArg proj h), ?_⟩
    have hlift : ∀ (e : (orientedBipartiteCover G ρ).edgeSet) (a b : V),
        Sym2.map (Sum.elim id id) e.1 = s(a, b) → ρ.toDigraph.Adj a b →
        e.1 = s(.inl a, .inr b) := by
      intro e a b hmap hab
      obtain ⟨p, q, heq, hpq⟩ := hextract e
      rw [heq] at hmap ⊢
      change s(p, q) = s(a, b) at hmap
      rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (ρ.not_adj_symm hab hpq)
    have h1' := hlift e₁ u v he₁ h₁
    have h2' := hlift e₂ x y he₂ h₂
    rcases hor with rfl | rfl
    · exact ⟨.inl u, h1' ▸ Sym2.mem_mk_left _ _, h2' ▸ Sym2.mem_mk_left _ _⟩
    · exact ⟨.inr v, h1' ▸ Sym2.mem_mk_right _ _, h2' ▸ Sym2.mem_mk_right _ _⟩
  · intro hadj
    obtain ⟨hne, z, hz₁, hz₂⟩ := lineGraph_adj_iff_exists.mp hadj
    obtain ⟨u, v, he₁, h₁⟩ := hextract e₁
    obtain ⟨x, y, he₂, h₂⟩ := hextract e₂
    have hor : u = x ∨ v = y := by
      rw [he₁, Sym2.mem_iff] at hz₁
      rw [he₂, Sym2.mem_iff] at hz₂
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
      · exact Or.inl (Sum.inl.inj h)
      · cases h
      · cases h
      · exact Or.inr (Sum.inr.inj h)
    refine ⟨hbij.1.ne hne, u, v, x, y, ?_, h₁, ?_, h₂, hor⟩
    · simp [proj, he₁]
    · simp [proj, he₂]

/-- **Lemma 2 (`\label{lem:ordered-lift-acyclic-orientation}`, part 1)**:
If two injective labelings `φ₁, φ₂ : V → ℕ` induce the same acyclic orientation of `G`, then
`orderedLift G φ₁` is canonically isomorphic to `orderedLift G φ₂`. -/
def orderedLiftIsoOfSameOrientation (G : SimpleGraph V) {φ₁ φ₂ : V → ℕ}
    (hφ₁ : Function.Injective φ₁) (hφ₂ : Function.Injective φ₂)
    (horient : acyclicOrientationOfLabeling G φ₁ hφ₁ =
      acyclicOrientationOfLabeling G φ₂ hφ₂) :
    orderedLift G φ₁ ≃g orderedLift G φ₂ := by
  have hadj_iff : ∀ u v : V, (G.Adj u v ∧ φ₁ u < φ₁ v) ↔ (G.Adj u v ∧ φ₂ u < φ₂ v) := by
    intro u v
    rw [← acyclicOrientationOfLabeling_adj_iff G φ₁ hφ₁ u v, horient,
      acyclicOrientationOfLabeling_adj_iff G φ₂ hφ₂ u v]
  let mid : orderedLiftIntrinsic G φ₁ ≃g orderedLiftIntrinsic G φ₂ :=
    { toEquiv :=
        { toFun := fun p ↦ ⟨p.1, (hadj_iff p.1.1 p.1.2).mp p.2⟩
          invFun := fun q ↦ ⟨q.1, (hadj_iff q.1.1 q.1.2).mpr q.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := by
        intro p₁ p₂
        simp [Subtype.ext_iff] }
  exact (orderedLiftIsoIntrinsic G φ₁).symm.trans (mid.trans (orderedLiftIsoIntrinsic G φ₂))

/-- **Lemma 2 (`\label{lem:ordered-lift-acyclic-orientation}`, part 2)**:
On a finite simple graph `G`, the number of distinct ordered lifts obtainable from injective
labelings `φ : V → ℕ` (realized canonically on `G.edgeSet` via `orientedEdgeLift`, and a fortiori
up to graph isomorphism) is at most `G.acyclicOrientationCount`. -/
theorem natCard_orderedLifts_le_acyclicOrientationCount [Finite V] (G : SimpleGraph V) :
    Nat.card {H : SimpleGraph G.edgeSet |
        ∃ (φ : V → ℕ) (hφ : Function.Injective φ),
          H = orientedEdgeLift G (acyclicOrientationOfLabeling G φ hφ)} ≤
      G.acyclicOrientationCount := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype (SimpleGraph G.edgeSet) := Fintype.ofFinite _
  let S : Set (SimpleGraph G.edgeSet) :=
    {H : SimpleGraph G.edgeSet |
      ∃ (φ : V → ℕ) (hφ : Function.Injective φ),
        H = orientedEdgeLift G (acyclicOrientationOfLabeling G φ hφ)}
  have hsub : S ⊆ Set.range (orientedEdgeLift G) := by
    rintro H ⟨φ, hφ, rfl⟩
    exact ⟨acyclicOrientationOfLabeling G φ hφ, rfl⟩
  calc
    Nat.card S ≤ Nat.card (Set.range (orientedEdgeLift G)) :=
      Nat.card_mono (Set.toFinite _) hsub
    _ = Fintype.card (Set.range (orientedEdgeLift G)) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card G.AcyclicOrientation := Fintype.card_range_le (orientedEdgeLift G)
    _ = G.acyclicOrientationCount := G.acyclicOrientationCount_eq_fintype_card.symm

end SheetAndOrientation

/-! ### 4. Section 2.2.1 Example: The Path on Three Vertices (`pathGraph 3`) -/

section PathThreeExample

/-- Labeling for Case A (`a ↦ 0, b ↦ 1, c ↦ 2`) on `pathGraph 3`. -/
def pathThreeLabelCaseA : Fin 3 → ℕ := ![0, 1, 2]

/-- Labeling for Case B (`a ↦ 1, b ↦ 0, c ↦ 2`) on `pathGraph 3`. -/
def pathThreeLabelCaseB : Fin 3 → ℕ := ![1, 0, 2]

theorem injective_pathThreeLabelCaseA : Function.Injective pathThreeLabelCaseA := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [pathThreeLabelCaseA] at hij ⊢

theorem injective_pathThreeLabelCaseB : Function.Injective pathThreeLabelCaseB := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [pathThreeLabelCaseB] at hij ⊢

/-- **Section 2.2.1 Case A (`perfect_anew__18_.tex:L358-L370`)**:
For `pathGraph 3` under `pathThreeLabelCaseA` (`0 < 1 < 2`), the ordered lift `HL₂(P₃)` is
disconnected (its two directed edges `(0, 1)` and `(1, 2)` are non-adjacent). -/
theorem not_connected_orderedLift_pathThree_caseA :
    ¬ (orderedLift (pathGraph 3) pathThreeLabelCaseA).Connected := by
  let iso := orderedLiftIsoIntrinsic (pathGraph 3) pathThreeLabelCaseA
  let e₁ : OrderedLiftVert (pathGraph 3) pathThreeLabelCaseA := ⟨(0, 1), by decide⟩
  let e₂ : OrderedLiftVert (pathGraph 3) pathThreeLabelCaseA := ⟨(1, 2), by decide⟩
  intro hconn
  obtain ⟨p⟩ := hconn.preconnected (iso e₁) (iso e₂)
  let q : (orderedLiftIntrinsic (pathGraph 3) pathThreeLabelCaseA).Walk e₁ e₂ :=
    (p.map iso.symm.toHom).copy (by simp) (by simp)
  have hno_adj : ∀ x : OrderedLiftVert (pathGraph 3) pathThreeLabelCaseA,
      ¬ (orderedLiftIntrinsic (pathGraph 3) pathThreeLabelCaseA).Adj e₁ x := by
    rintro ⟨⟨u, v⟩, hp⟩ hadjL
    revert hp hadjL
    fin_cases u <;> fin_cases v <;> decide
  have hne : e₁ ≠ e₂ := by decide
  exact q.recOn (motive := fun {a b} _ ↦ a = e₁ → b = e₂ → False)
    (fun h1 h2 ↦ hne (h1.symm.trans h2))
    (fun {_ b _} hab _ _ h1 _ ↦ hno_adj b (h1 ▸ hab))
    rfl rfl

/-- **Section 2.2.1 Case B (`perfect_anew__18_.tex:L371-L384`)**:
For `pathGraph 3` under `pathThreeLabelCaseB` (`b ↦ 0, a ↦ 1, c ↦ 2`), the ordered lift `HL₂(P₃)`
is connected (its two directed edges `(1, 0) → 0'1''` and `(1, 2) → 0'2''` share tail `b = 1`). -/
theorem connected_orderedLift_pathThree_caseB :
    (orderedLift (pathGraph 3) pathThreeLabelCaseB).Connected := by
  let iso := orderedLiftIsoIntrinsic (pathGraph 3) pathThreeLabelCaseB
  let e₁ : OrderedLiftVert (pathGraph 3) pathThreeLabelCaseB := ⟨(1, 0), by decide⟩
  let e₂ : OrderedLiftVert (pathGraph 3) pathThreeLabelCaseB := ⟨(1, 2), by decide⟩
  have hadj : (orderedLiftIntrinsic (pathGraph 3) pathThreeLabelCaseB).Adj e₁ e₂ := by decide
  have huniv : ∀ x : OrderedLiftVert (pathGraph 3) pathThreeLabelCaseB, x = e₁ ∨ x = e₂ := by
    rintro ⟨⟨u, v⟩, hp⟩
    revert hp
    fin_cases u <;> fin_cases v <;> intro hp
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact Or.inl rfl
    · exact absurd hp (by decide)
    · exact Or.inr rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  refine
    { preconnected := fun x y ↦ ?_
      nonempty := ⟨iso e₁⟩ }
  obtain ⟨x', rfl⟩ := iso.surjective x
  obtain ⟨y', rfl⟩ := iso.surjective y
  have hadj' : (orderedLift (pathGraph 3) pathThreeLabelCaseB).Adj (iso e₁) (iso e₂) :=
    iso.map_adj_iff.mpr hadj
  rcases huniv x' with rfl | rfl <;> rcases huniv y' with rfl | rfl
  · exact Reachable.refl _
  · exact hadj'.reachable
  · exact hadj'.symm.reachable
  · exact Reachable.refl _

end PathThreeExample

end Papers.arxiv_2507_23231
