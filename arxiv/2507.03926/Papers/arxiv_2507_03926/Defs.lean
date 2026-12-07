module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taizo Sadahiro, "A quotient-lifting
   approach to the Hamiltonicity of the cylindrical 5-puzzle graph", arXiv:2507.03926,
   https://arxiv.org/abs/2507.03926v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.SlidingPuzzle.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Preliminaries and Cayley Graph Representation of the Cylindrical 5-Puzzle

This module formalizes Sections 1–3 of Taizo Sadahiro's
*"A quotient-lifting approach to the Hamiltonicity of the cylindrical 5-puzzle graph"*
(`arXiv:2507.03926v3`, `hamiltonrevise.tex`):

1. **General sliding-block puzzle state graph (Section 2)**:
   `puzGraph Γ blank` on configurations `V ≃ T` of a simple graph `Γ : SimpleGraph V` with
   distinguished blank tile `blank : T`, defined via `SimpleGraph.IsSlidingStep` and proved
   equivalent to the transposition move relation $g = f \circ (v, w)$ across an edge $\{v, w\}$
   incident to the blank vertex.
2. **Word evaluation and Cayley walks (Section 2 & Section 4)**:
   `wordProd` ($\phi_H(w_1, \dots, w_k) = w_1 \cdots w_k$), `wordPrefixes`, and constructors
   lifting generator words to walks in `SimpleGraph.mulCayley S` and directed walks in
   `Digraph.cayley H S`.
3. **Cylindrical $2 \times 3$ grid $\Gamma_{2,3}$ and state-space isomorphism
   (Section 1, Section 3, Figure 1)**:
   `cylindricalGrid2x3` on $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ (proved
   non-bipartite in `not_isBipartite_cylindricalGrid2x3`), the move alphabet `Move`
   ($\mathtt{L}, \mathtt{R}, \mathtt{V}$), the permutations $\mathtt{L} = (1,2)(3,5,4)$,
   $\mathtt{R} = (1,2)(3,4,5)$, $\mathtt{V} = (1,4)(2,5)$ in $S_5$, their lifted generators
   $\hat{\mathtt{L}}, \hat{\mathtt{R}}, \hat{\mathtt{V}}$ in
   $G = S_5 \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$, the explicit position
   encoding `posEquivG : ((ZMod 2 × ZMod 3) ≃ Fin 6) ≃ PuzzleGroup`, the undirected and directed
   Cayley graph isomorphisms `puzGraphIsoMulCayley` and `puzGraphToDigraphIsoCayley`, and
   $3$-regularity (cubicity) on $720$ vertices (`isRegularOfDegree_puzGraph_cylindricalGrid2x3`,
   `card_puzGraphVerts`).

## Main declarations

- `Papers.arxiv_2507_03926.puzGraph`, `Papers.arxiv_2507_03926.puzGraph_adj_iff_transposition`
- `Papers.arxiv_2507_03926.wordProd`, `Papers.arxiv_2507_03926.wordPrefixes`,
  `Papers.arxiv_2507_03926.mulCayleyWalkOfWord`,
  `Papers.arxiv_2507_03926.IsDigraphCayleyWalk`,
  `Papers.arxiv_2507_03926.isDigraphCayleyWalk_wordPrefixes`
- `Papers.arxiv_2507_03926.cylindricalGrid2x3`,
  `Papers.arxiv_2507_03926.not_isBipartite_cylindricalGrid2x3`,
  `Papers.arxiv_2507_03926.Move`, `Papers.arxiv_2507_03926.PuzzleGroup`,
  `Papers.arxiv_2507_03926.permL`, `Papers.arxiv_2507_03926.permR`,
  `Papers.arxiv_2507_03926.permV`, `Papers.arxiv_2507_03926.genL`,
  `Papers.arxiv_2507_03926.genR`, `Papers.arxiv_2507_03926.genV`,
  `Papers.arxiv_2507_03926.genSetS5`, `Papers.arxiv_2507_03926.genSetG`
- `Papers.arxiv_2507_03926.s5Part`, `Papers.arxiv_2507_03926.posEquivG`,
  `Papers.arxiv_2507_03926.puzGraphIsoMulCayley`,
  `Papers.arxiv_2507_03926.puzGraphToDigraphIsoCayley`,
  `Papers.arxiv_2507_03926.isRegularOfDegree_puzGraph_cylindricalGrid2x3`,
  `Papers.arxiv_2507_03926.card_puzzleGroup`, `Papers.arxiv_2507_03926.card_puzGraphVerts`

## Source correspondence

- `hamiltonrevise.tex` lines 48–50 (Section 1, cubic graph on 720
  vertices): `isRegularOfDegree_puzGraph_cylindricalGrid2x3`, `card_puzGraphVerts`,
  `card_puzzleGroup`.
- `hamiltonrevise.tex` lines 88–124 (Section 2, Preliminaries):
  `puzGraph`, `puzGraph_adj_iff_transposition`.
- `hamiltonrevise.tex` lines 126–237 (Section 3, State graph as a
  Cayley graph, and Figure 1): `cylindricalGrid2x3`, `cylindricalGrid2x3_adj_iff_pm`,
  `not_isBipartite_cylindricalGrid2x3`, `Move`, `PuzzleGroup`, `permL`, `permR`, `permV`,
  `genL`, `genR`, `genV`, `posEquivG`, `puzGraphIsoMulCayley`, `puzGraphToDigraphIsoCayley`.
- `hamiltonrevise.tex` lines 247–253 (Section 4 word product
  $\phi_H$): `wordProd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_03926

/-! ### General Sliding-Block Puzzle State Graph -/

section SlidingPuzzleGraph

variable {V T : Type*}

/-- The undirected state graph $\mathrm{puz}(\Gamma)$ of the sliding-block puzzle on a simple graph
`Γ : SimpleGraph V` with blank tile `blank : T`: vertices are configurations `V ≃ T` and edges are
single legal sliding moves. -/
def puzGraph (Γ : SimpleGraph V) (blank : T) : SimpleGraph (V ≃ T) where
  Adj f g := Γ.IsSlidingStep blank f g
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ SimpleGraph.not_isSlidingStep_self h⟩

lemma puzGraph_def (Γ : SimpleGraph V) (blank : T) :
    puzGraph Γ blank =
      { Adj := fun f g ↦ Γ.IsSlidingStep blank f g
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ SimpleGraph.not_isSlidingStep_self h⟩ } :=
  rfl

@[simp]
lemma puzGraph_adj (Γ : SimpleGraph V) (blank : T) (f g : V ≃ T) :
    (puzGraph Γ blank).Adj f g ↔ Γ.IsSlidingStep blank f g :=
  Iff.rfl

/-- Equivalence between adjacency in `puzGraph Γ blank` and the paper's move definition: there
exist adjacent vertices `v, w` in `Γ` such that `v` or `w` is blank in `f` and
`g = f ∘ Equiv.swap v w`. -/
theorem puzGraph_adj_iff_transposition [DecidableEq V] (Γ : SimpleGraph V) (blank : T)
    (f g : V ≃ T) :
    (puzGraph Γ blank).Adj f g ↔
      ∃ v w : V, Γ.Adj v w ∧ (f v = blank ∨ f w = blank) ∧ g = (Equiv.swap v w).trans f := by
  rw [puzGraph_adj, SimpleGraph.isSlidingStep_iff_swap_trans]
  constructor
  · rintro ⟨v, w, hadj, hv, hg⟩
    exact ⟨v, w, hadj, Or.inl hv, hg⟩
  · rintro ⟨v, w, hadj, hv | hw, hg⟩
    · exact ⟨v, w, hadj, hv, hg⟩
    · exact ⟨w, v, hadj.symm, hw, by rw [Equiv.swap_comm]; exact hg⟩

end SlidingPuzzleGraph

/-! ### Word Products and Cayley Graph Walks -/

section WordProd

variable {H : Type*} [Group H]

/-- Group word product $\phi_H(w_1, \dots, w_k) = w_1 w_2 \cdots w_k \in H$. -/
def wordProd (w : List H) : H := w.prod

lemma wordProd_def (w : List H) : wordProd w = w.prod := rfl

@[simp]
lemma wordProd_nil : wordProd ([] : List H) = 1 := rfl

@[simp]
lemma wordProd_cons (a : H) (w : List H) : wordProd (a :: w) = a * wordProd w :=
  List.prod_cons

@[simp]
lemma wordProd_append (w₁ w₂ : List H) : wordProd (w₁ ++ w₂) = wordProd w₁ * wordProd w₂ :=
  List.prod_append

/-- Prefix products `[1, w₁, w₁ w₂, ..., w₁ ⋯ wₖ]` traced by a word `w` starting from `1`. -/
def wordPrefixes : List H → List H
  | [] => [1]
  | a :: w => 1 :: (wordPrefixes w).map (a * ·)

@[simp]
lemma wordPrefixes_nil : wordPrefixes ([] : List H) = [1] := rfl

@[simp]
lemma wordPrefixes_cons (a : H) (w : List H) :
    wordPrefixes (a :: w) = 1 :: (wordPrefixes w).map (a * ·) := rfl

@[simp]
lemma length_wordPrefixes (w : List H) : (wordPrefixes w).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- Lift a word `w` over `S` to an undirected walk in `SimpleGraph.mulCayley S` starting at `x`
and ending at `x * wordProd w`, provided every letter in `w` belongs to `S` and is nontrivial. -/
def mulCayleyWalkOfWord {S : Set H} :
    ∀ (x : H) (w : List H), (∀ a ∈ w, a ∈ S ∧ a ≠ 1) →
      (SimpleGraph.mulCayley S).Walk x (x * wordProd w)
  | x, [], _ => SimpleGraph.Walk.nil.copy rfl (mul_one x).symm
  | x, a :: w, hw =>
    have ha := hw a List.mem_cons_self
    have hadj : (SimpleGraph.mulCayley S).Adj x (x * a) := by
      rw [SimpleGraph.mulCayley_adj']
      exact ⟨fun h ↦ ha.2 (mul_left_cancel ((mul_one x).trans h)).symm, a, ha.1, Or.inl rfl⟩
    have rest := mulCayleyWalkOfWord (x * a) w (fun b hb ↦ hw b (List.mem_cons_of_mem a hb))
    (SimpleGraph.Walk.cons hadj rest).copy rfl (by rw [wordProd_cons, mul_assoc])

@[simp]
lemma length_mulCayleyWalkOfWord {S : Set H} (x : H) (w : List H)
    (hw : ∀ a ∈ w, a ∈ S ∧ a ≠ 1) :
    (mulCayleyWalkOfWord x w hw).length = w.length := by
  induction w generalizing x with
  | nil => simp [mulCayleyWalkOfWord]
  | cons a w ih => simp [mulCayleyWalkOfWord, ih]

lemma support_mulCayleyWalkOfWord {S : Set H} (x : H) (w : List H)
    (hw : ∀ a ∈ w, a ∈ S ∧ a ≠ 1) :
    (mulCayleyWalkOfWord x w hw).support = (wordPrefixes w).map (x * ·) := by
  induction w generalizing x with
  | nil => simp [mulCayleyWalkOfWord]
  | cons a w ih =>
    simp only [mulCayleyWalkOfWord, wordPrefixes_cons, List.map_cons, mul_one,
      SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, List.map_map,
      Function.comp_def, ← mul_assoc]
    rw [ih]

/-- Predicate asserting that `vs : List H` forms a directed walk in `Digraph.cayley H S`. -/
def IsDigraphCayleyWalk (S : Set H) : List H → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => (Digraph.cayley H S).Adj x y ∧ IsDigraphCayleyWalk S (y :: rest)

/-- Every word `w` with letters in `S` traces a directed walk `(wordPrefixes w).map (x * ·)` in
`Digraph.cayley H S`. -/
theorem isDigraphCayleyWalk_wordPrefixes {S : Set H} (x : H) (w : List H)
    (hw : ∀ a ∈ w, a ∈ S) :
    IsDigraphCayleyWalk S ((wordPrefixes w).map (x * ·)) := by
  induction w generalizing x with
  | nil => trivial
  | cons a w ih =>
    cases w with
    | nil =>
      simp only [wordPrefixes_cons, wordPrefixes_nil, List.map_cons, List.map_nil, mul_one,
        IsDigraphCayleyWalk, Digraph.cayley_adj, inv_mul_cancel_left, and_true]
      exact hw a List.mem_cons_self
    | cons b w' =>
      have ha : a ∈ S := hw a List.mem_cons_self
      have ih' := ih (x * a) (fun c hc ↦ hw c (List.mem_cons_of_mem a hc))
      simp only [wordPrefixes_cons, List.map_cons, mul_one, List.map_map, Function.comp_def,
        ← mul_assoc] at ih' ⊢
      exact ⟨by simpa [Digraph.cayley_adj] using ha, ih'⟩

end WordProd

/-! ### Cylindrical 2 × 3 Grid and State Space Isomorphism -/

section CylindricalFivePuzzle

open scoped Pointwise

/-- Vertex type $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ of the cylindrical
$2 \times 3$ grid $\Gamma_{2,3}$. -/
abbrev GridVert := ZMod 2 × ZMod 3

/-- The cylindrical $2 \times 3$ grid graph $\Gamma_{2,3}$ on
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$, where $v \sim w$ iff
$v - w \in \{\pm(1,0), \pm(0,1)\}$. -/
def cylindricalGrid2x3 : SimpleGraph GridVert where
  Adj v w := v - w = (1, 0) ∨ v - w = (0, 1) ∨ v - w = (0, 2)
  symm := ⟨by
    intro v w h
    have hneg : w - v = -(v - w) := (neg_sub v w).symm
    rw [hneg]
    rcases h with h | h | h <;> rw [h] <;> decide⟩
  loopless := ⟨by
    intro v h
    rw [sub_self] at h
    rcases h with h | h | h <;> exact absurd h (by decide)⟩

lemma cylindricalGrid2x3_adj (v w : GridVert) :
    cylindricalGrid2x3.Adj v w ↔ v - w = (1, 0) ∨ v - w = (0, 1) ∨ v - w = (0, 2) :=
  Iff.rfl

/-- Characterization of adjacency in $\Gamma_{2,3}$ via $v - w \in \{\pm(1, 0), \pm(0, 1)\}$. -/
theorem cylindricalGrid2x3_adj_iff_pm (v w : GridVert) :
    cylindricalGrid2x3.Adj v w ↔
      v - w ∈ ({(1, 0), -(1, 0), (0, 1), -(0, 1)} : Set GridVert) := by
  have hneg1 : (-(1, 0) : GridVert) = (1, 0) := by decide
  have hneg2 : (-(0, 1) : GridVert) = (0, 2) := by decide
  rw [cylindricalGrid2x3_adj, hneg1, hneg2]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← or_assoc, or_self]

/-- The cylindrical $2 \times 3$ grid $\Gamma_{2,3}$ is non-bipartite because its horizontal
wraparound rows form $3$-cycles. -/
theorem not_isBipartite_cylindricalGrid2x3 : ¬ cylindricalGrid2x3.IsBipartite := by
  rintro ⟨f, hf⟩
  have h01 : cylindricalGrid2x3.Adj (0, 0) (0, 1) := by rw [cylindricalGrid2x3_adj]; decide
  have h12 : cylindricalGrid2x3.Adj (0, 1) (0, 2) := by rw [cylindricalGrid2x3_adj]; decide
  have h02 : cylindricalGrid2x3.Adj (0, 0) (0, 2) := by rw [cylindricalGrid2x3_adj]; decide
  have c01 := hf h01
  have c12 := hf h12
  have c02 := hf h02
  revert c01 c12 c02
  generalize f (0, 0) = a, f (0, 1) = b, f (0, 2) = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- The symbolic move alphabet $\{\mathtt{L}, \mathtt{R}, \mathtt{V}\}$ for left, right, and
vertical shifts of the blank tile. -/
inductive Move : Type
  | L : Move
  | R : Move
  | V : Move
  deriving DecidableEq, Repr

/-- The state-space group $G = S_5 \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$
of the cylindrical 5-puzzle, with multiplicative tags on $\mathbb{Z}/2\mathbb{Z}$ and
$\mathbb{Z}/3\mathbb{Z}$. -/
abbrev PuzzleGroup := Equiv.Perm (Fin 5) × Multiplicative (ZMod 2) × Multiplicative (ZMod 3)

/-- Cardinality $|G| = 5! \cdot 2 \cdot 3 = 720$. -/
theorem card_puzzleGroup : Fintype.card PuzzleGroup = 720 := by
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_multiplicative,
    ZMod.card]
  decide

/-- Permutation $\mathtt{L} = (1,2)(3,5,4) \in S_5$ (0-indexed: `(0 1)(2 4 3)` on `Fin 5`). -/
def permL : Equiv.Perm (Fin 5) := c[0, 1] * c[2, 4, 3]

/-- Permutation $\mathtt{R} = (1,2)(3,4,5) \in S_5$ (0-indexed: `(0 1)(2 3 4)` on `Fin 5`). -/
def permR : Equiv.Perm (Fin 5) := c[0, 1] * c[2, 3, 4]

/-- Permutation $\mathtt{V} = (1,4)(2,5) \in S_5$ (0-indexed: `(0 3)(1 4)` on `Fin 5`). -/
def permV : Equiv.Perm (Fin 5) := c[0, 3] * c[1, 4]

/-- Interpret a symbolic move in $S_5$. -/
def Move.toPerm : Move → Equiv.Perm (Fin 5)
  | .L => permL
  | .R => permR
  | .V => permV

@[simp] lemma Move.toPerm_L : Move.L.toPerm = permL := rfl
@[simp] lemma Move.toPerm_R : Move.R.toPerm = permR := rfl
@[simp] lemma Move.toPerm_V : Move.V.toPerm = permV := rfl

/-- Lifted generator $\hat{\mathtt{L}} = (\mathtt{L}, 0, 2) \in G$. -/
def genL : PuzzleGroup := (permL, Multiplicative.ofAdd 0, Multiplicative.ofAdd 2)

/-- Lifted generator $\hat{\mathtt{R}} = (\mathtt{R}, 0, 1) \in G$. -/
def genR : PuzzleGroup := (permR, Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)

/-- Lifted generator $\hat{\mathtt{V}} = (\mathtt{V}, 1, 0) \in G$. -/
def genV : PuzzleGroup := (permV, Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)

/-- Interpret a symbolic move in
$G = S_5 \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$. -/
def Move.toGen : Move → PuzzleGroup
  | .L => genL
  | .R => genR
  | .V => genV

@[simp] lemma Move.toGen_L : Move.L.toGen = genL := rfl
@[simp] lemma Move.toGen_R : Move.R.toGen = genR := rfl
@[simp] lemma Move.toGen_V : Move.V.toGen = genV := rfl

/-- Generating set $\{\mathtt{L}, \mathtt{R}, \mathtt{V}\} \subset S_5$. -/
def genSetS5 : Set (Equiv.Perm (Fin 5)) := {permL, permR, permV}
lemma genSetS5_def : genSetS5 = {permL, permR, permV} := rfl

/-- Generating set $\{\hat{\mathtt{L}}, \hat{\mathtt{R}}, \hat{\mathtt{V}}\} \subset G$. -/
def genSetG : Set PuzzleGroup := {genL, genR, genV}
lemma genSetG_def : genSetG = {genL, genR, genV} := rfl

lemma inv_permL : permL⁻¹ = permR := by decide
lemma inv_permR : permR⁻¹ = permL := by decide
lemma inv_permV : permV⁻¹ = permV := by decide
lemma inv_genL : genL⁻¹ = genR := by decide
lemma inv_genR : genR⁻¹ = genL := by decide
lemma inv_genV : genV⁻¹ = genV := by decide

lemma genSetS5_inv : genSetS5⁻¹ = genSetS5 := by
  ext x
  simp only [Set.mem_inv, genSetS5, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl (by simpa [inv_permL] using congrArg Inv.inv h))
    · exact Or.inl (by simpa [inv_permR] using congrArg Inv.inv h)
    · exact Or.inr (Or.inr (by simpa [inv_permV] using congrArg Inv.inv h))
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl inv_permL)
    · exact Or.inl inv_permR
    · exact Or.inr (Or.inr inv_permV)

lemma genSetG_inv : genSetG⁻¹ = genSetG := by
  ext x
  simp only [Set.mem_inv, genSetG, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl (by simpa [inv_genL] using congrArg Inv.inv h))
    · exact Or.inl (by simpa [inv_genR] using congrArg Inv.inv h)
    · exact Or.inr (Or.inr (by simpa [inv_genV] using congrArg Inv.inv h))
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl inv_genL)
    · exact Or.inl inv_genR
    · exact Or.inr (Or.inr inv_genV)

/-- The five fixed non-zero relative offsets from the blank cell in $\Gamma_{2,3}$:
`0 ↦ (0,1)`, `1 ↦ (0,2)`, `2 ↦ (1,0)`, `3 ↦ (1,1)`, `4 ↦ (1,2)`. -/
def relOffset : Fin 5 → GridVert
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 0)
  | 3 => (1, 1)
  | 4 => (1, 2)

private lemma relOffset_injective : Function.Injective relOffset := by decide

private lemma relOffset_ne_zero (i : Fin 5) : relOffset i ≠ (0, 0) := by
  fin_cases i <;> decide

private lemma eq_zero_or_exists_relOffset (v : GridVert) :
    v = (0, 0) ∨ ∃ i : Fin 5, relOffset i = v := by
  rcases v with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

private lemma f_relOffset_ne_zero (f : GridVert ≃ Fin 6) (i : Fin 5) :
    f (relOffset i + f.symm 0) ≠ 0 := by
  intro h0
  have h1 : relOffset i + f.symm 0 = (0, 0) + f.symm 0 := by
    change relOffset i + f.symm 0 = (0 : GridVert) + f.symm 0
    rw [zero_add]
    exact f.injective (h0.trans (f.apply_symm_apply 0).symm)
  exact relOffset_ne_zero i (add_right_cancel h1)

/-- Extract the $S_5$-part $\sigma_f \in S_5$ of a cylindrical 5-puzzle position
`f : GridVert ≃ Fin 6` (with blank tile `0`), sending $i \in \{1,\dots,5\}$ (0-indexed `Fin 5`) to
$f(\mathrm{relOffset}(i) + f^{-1}(0)) - 1$. -/
noncomputable def s5Part (f : GridVert ≃ Fin 6) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective
    (fun i : Fin 5 ↦
      ⟨(f (relOffset i + f.symm 0)).val - 1, by
        have hpos : 0 < (f (relOffset i + f.symm 0)).val :=
          Nat.pos_of_ne_zero (fun hv ↦ f_relOffset_ne_zero f i (Fin.ext hv))
        omega⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j hij ↦ ?_, rfl⟩
      have hval : (f (relOffset i + f.symm 0)).val - 1 = (f (relOffset j + f.symm 0)).val - 1 :=
        congrArg Fin.val hij
      have hposi : 0 < (f (relOffset i + f.symm 0)).val :=
        Nat.pos_of_ne_zero (fun hv ↦ f_relOffset_ne_zero f i (Fin.ext hv))
      have hposj : 0 < (f (relOffset j + f.symm 0)).val :=
        Nat.pos_of_ne_zero (fun hv ↦ f_relOffset_ne_zero f j (Fin.ext hv))
      have heq : f (relOffset i + f.symm 0) = f (relOffset j + f.symm 0) :=
        Fin.ext (by omega)
      exact relOffset_injective (add_right_cancel (f.injective heq)))

@[simp]
lemma s5Part_apply_val (f : GridVert ≃ Fin 6) (i : Fin 5) :
    (s5Part f i).val + 1 = (f (relOffset i + f.symm 0)).val := by
  simp only [s5Part, Equiv.ofBijective_apply]
  have hpos : 0 < (f (relOffset i + f.symm 0)).val :=
    Nat.pos_of_ne_zero (fun hv ↦ f_relOffset_ne_zero f i (Fin.ext hv))
  omega

/-- Reconstruct the unique position `GridVert ≃ Fin 6` from `(σ, x, y) ∈ PuzzleGroup`. -/
def decodeFun (g : PuzzleGroup) (v : GridVert) : Fin 6 :=
  let b : GridVert := (Multiplicative.toAdd g.2.1, Multiplicative.toAdd g.2.2)
  let d : GridVert := v - b
  if d = (0, 1) then ⟨(g.1 0).val + 1, by omega⟩
  else if d = (0, 2) then ⟨(g.1 1).val + 1, by omega⟩
  else if d = (1, 0) then ⟨(g.1 2).val + 1, by omega⟩
  else if d = (1, 1) then ⟨(g.1 3).val + 1, by omega⟩
  else if d = (1, 2) then ⟨(g.1 4).val + 1, by omega⟩
  else 0

private lemma decodeFun_blank (g : PuzzleGroup) :
    decodeFun g (Multiplicative.toAdd g.2.1, Multiplicative.toAdd g.2.2) = 0 := by
  simp only [decodeFun, sub_self]
  have h01 : ((0 : GridVert) = (0, 1)) = False := by decide
  have h02 : ((0 : GridVert) = (0, 2)) = False := by decide
  have h10 : ((0 : GridVert) = (1, 0)) = False := by decide
  have h11 : ((0 : GridVert) = (1, 1)) = False := by decide
  have h12 : ((0 : GridVert) = (1, 2)) = False := by decide
  simp only [h01, h02, h10, h11, h12, ↓reduceIte]

private lemma decodeFun_relOffset (g : PuzzleGroup) (i : Fin 5) :
    decodeFun g (relOffset i + (Multiplicative.toAdd g.2.1, Multiplicative.toAdd g.2.2)) =
      ⟨(g.1 i).val + 1, by omega⟩ := by
  simp only [decodeFun, add_sub_cancel_right]
  fin_cases i <;> simp only [relOffset] <;> split_ifs <;>
    first | rfl | exact absurd ‹_› (by decide)

lemma decodeFun_bijective (g : PuzzleGroup) : Function.Bijective (decodeFun g) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun u v huv ↦ ?_, by decide⟩
  let b : GridVert := (Multiplicative.toAdd g.2.1, Multiplicative.toAdd g.2.2)
  rcases eq_zero_or_exists_relOffset (u - b) with hu | ⟨i, hi⟩ <;>
    rcases eq_zero_or_exists_relOffset (v - b) with hv | ⟨j, hj⟩
  · exact (sub_eq_zero.mp hu).trans (sub_eq_zero.mp hv).symm
  · have hu' : u = b := sub_eq_zero.mp hu
    have hv' : v = relOffset j + b := eq_add_of_sub_eq hj.symm
    rw [hu', hv', decodeFun_blank, decodeFun_relOffset] at huv
    exact absurd (congrArg Fin.val huv) (by simp)
  · have hu' : u = relOffset i + b := eq_add_of_sub_eq hi.symm
    have hv' : v = b := sub_eq_zero.mp hv
    rw [hu', hv', decodeFun_relOffset, decodeFun_blank] at huv
    exact absurd (congrArg Fin.val huv) (by simp)
  · have hu' : u = relOffset i + b := eq_add_of_sub_eq hi.symm
    have hv' : v = relOffset j + b := eq_add_of_sub_eq hj.symm
    rw [hu', hv', decodeFun_relOffset, decodeFun_relOffset] at huv
    have hij : i = j := g.1.injective (Fin.ext (by
      have := congrArg Fin.val huv
      simp only at this
      omega))
    rw [hu', hv', hij]

/-- Explicit bijection `posEquivG : (GridVert ≃ Fin 6) ≃ PuzzleGroup` encoding every position $f$
as $(\sigma_f, x_f, y_f) \in S_5 \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$. -/
noncomputable def posEquivG : (GridVert ≃ Fin 6) ≃ PuzzleGroup where
  toFun f := (s5Part f, Multiplicative.ofAdd (f.symm 0).1, Multiplicative.ofAdd (f.symm 0).2)
  invFun g := Equiv.ofBijective (decodeFun g) (decodeFun_bijective g)
  left_inv f := by
    ext v
    simp only [Equiv.ofBijective_apply]
    rcases eq_zero_or_exists_relOffset (v - f.symm 0) with hv | ⟨i, hi⟩
    · have hvb : v = f.symm 0 := sub_eq_zero.mp hv
      rw [hvb]
      have h0 := decodeFun_blank
        (s5Part f, Multiplicative.ofAdd (f.symm 0).1, Multiplicative.ofAdd (f.symm 0).2)
      simp only [toAdd_ofAdd] at h0
      rw [h0, Equiv.apply_symm_apply]
    · have hvb : v = relOffset i + f.symm 0 := eq_add_of_sub_eq hi.symm
      rw [hvb]
      have hi' := decodeFun_relOffset
        (s5Part f, Multiplicative.ofAdd (f.symm 0).1, Multiplicative.ofAdd (f.symm 0).2) i
      simp only [toAdd_ofAdd] at hi'
      rw [hi']
      exact s5Part_apply_val f i
  right_inv g := by
    obtain ⟨σ, x, y⟩ := g
    let f' := Equiv.ofBijective (decodeFun (σ, x, y)) (decodeFun_bijective (σ, x, y))
    have hsymm : f'.symm 0 = (Multiplicative.toAdd x, Multiplicative.toAdd y) := by
      rw [Equiv.symm_apply_eq]
      exact (decodeFun_blank (σ, x, y)).symm
    change (s5Part f', Multiplicative.ofAdd (f'.symm 0).1, Multiplicative.ofAdd (f'.symm 0).2) =
      (σ, x, y)
    refine Prod.ext ?_ (Prod.ext (congrArg (Multiplicative.ofAdd ∘ Prod.fst) hsymm)
      (congrArg (Multiplicative.ofAdd ∘ Prod.snd) hsymm))
    ext i
    have hval := s5Part_apply_val f' i
    rw [hsymm] at hval
    have hdec : f' (relOffset i + (Multiplicative.toAdd x, Multiplicative.toAdd y)) =
        ⟨(σ i).val + 1, by omega⟩ :=
      decodeFun_relOffset (σ, x, y) i
    rw [hdec] at hval
    dsimp only at *
    omega

@[simp]
lemma posEquivG_apply (f : GridVert ≃ Fin 6) :
    posEquivG f =
      (s5Part f, Multiplicative.ofAdd (f.symm 0).1, Multiplicative.ofAdd (f.symm 0).2) :=
  rfl

private lemma s5Part_swap_blank_of_relOffset (f : GridVert ≃ Fin 6) (i₀ : Fin 5)
    (π : Equiv.Perm (Fin 5))
    (hstep : ∀ i : Fin 5, relOffset i + relOffset i₀ =
      if π i = i₀ then (0, 0) else relOffset (π i)) :
    s5Part ((Equiv.swap (f.symm 0) (f.symm 0 + relOffset i₀)).trans f) = s5Part f * π := by
  let f' := (Equiv.swap (f.symm 0) (f.symm 0 + relOffset i₀)).trans f
  have hsymm' : f'.symm 0 = f.symm 0 + relOffset i₀ := by
    rw [Equiv.symm_apply_eq]; simp [f']
  change s5Part f' = s5Part f * π
  ext i
  have hv' := s5Part_apply_val f' i
  rw [hsymm'] at hv'
  have hassoc : relOffset i + (f.symm 0 + relOffset i₀) =
      (relOffset i + relOffset i₀) + f.symm 0 := by abel
  rw [hassoc, hstep i] at hv'
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  have hpi := s5Part_apply_val f (π i)
  by_cases hhit : π i = i₀
  · simp only [hhit, ↓reduceIte] at hv'
    have hzero : ((0, 0) : GridVert) + f.symm 0 = f.symm 0 := zero_add _
    rw [hzero] at hv'
    have hf' : f' (f.symm 0) = f (relOffset i₀ + f.symm 0) := by
      simp [f', add_comm]
    rw [hf', ← hhit] at hv'
    omega
  · simp only [hhit, ↓reduceIte] at hv'
    have hne0 : relOffset (π i) + f.symm 0 ≠ f.symm 0 := by
      intro h
      have h' : relOffset (π i) + f.symm 0 = (0 : GridVert) + f.symm 0 := by
        rw [zero_add]; exact h
      exact relOffset_ne_zero (π i) (add_right_cancel h')
    have hne1 : relOffset (π i) + f.symm 0 ≠ f.symm 0 + relOffset i₀ := by
      intro h
      rw [add_comm (f.symm 0)] at h
      exact hhit (relOffset_injective (add_right_cancel h))
    have hf' : f' (relOffset (π i) + f.symm 0) = f (relOffset (π i) + f.symm 0) := by
      simp [f', Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    rw [hf'] at hv'
    omega

/-- Right blank move corresponds to right multiplication by `genR` in `PuzzleGroup`. -/
theorem posEquivG_swap_blank_right (f : GridVert ≃ Fin 6) :
    posEquivG ((Equiv.swap (f.symm 0) (f.symm 0 + (0, 1))).trans f) = posEquivG f * genR := by
  let f' := (Equiv.swap (f.symm 0) (f.symm 0 + (0, 1))).trans f
  have hsymm' : f'.symm 0 = f.symm 0 + (0, 1) := by
    rw [Equiv.symm_apply_eq]; simp [f']
  have hperm : s5Part f' = s5Part f * permR :=
    s5Part_swap_blank_of_relOffset f 0 permR (fun i ↦ by fin_cases i <;> decide)
  change (s5Part f', Multiplicative.ofAdd (f'.symm 0).1, Multiplicative.ofAdd (f'.symm 0).2) = _
  rw [hsymm', hperm]
  simp only [posEquivG_apply, Prod.fst_add, Prod.snd_add, ofAdd_add, genR, Prod.mk_mul_mk]

/-- Left blank move corresponds to right multiplication by `genL` in `PuzzleGroup`. -/
theorem posEquivG_swap_blank_left (f : GridVert ≃ Fin 6) :
    posEquivG ((Equiv.swap (f.symm 0) (f.symm 0 + (0, 2))).trans f) = posEquivG f * genL := by
  let f' := (Equiv.swap (f.symm 0) (f.symm 0 + (0, 2))).trans f
  have hsymm' : f'.symm 0 = f.symm 0 + (0, 2) := by
    rw [Equiv.symm_apply_eq]; simp [f']
  have hperm : s5Part f' = s5Part f * permL :=
    s5Part_swap_blank_of_relOffset f 1 permL (fun i ↦ by fin_cases i <;> decide)
  change (s5Part f', Multiplicative.ofAdd (f'.symm 0).1, Multiplicative.ofAdd (f'.symm 0).2) = _
  rw [hsymm', hperm]
  simp only [posEquivG_apply, Prod.fst_add, Prod.snd_add, ofAdd_add, genL, Prod.mk_mul_mk]

/-- Vertical blank move corresponds to right multiplication by `genV` in `PuzzleGroup`. -/
theorem posEquivG_swap_blank_vert (f : GridVert ≃ Fin 6) :
    posEquivG ((Equiv.swap (f.symm 0) (f.symm 0 + (1, 0))).trans f) = posEquivG f * genV := by
  let f' := (Equiv.swap (f.symm 0) (f.symm 0 + (1, 0))).trans f
  have hsymm' : f'.symm 0 = f.symm 0 + (1, 0) := by
    rw [Equiv.symm_apply_eq]; simp [f']
  have hperm : s5Part f' = s5Part f * permV :=
    s5Part_swap_blank_of_relOffset f 2 permV (fun i ↦ by fin_cases i <;> decide)
  change (s5Part f', Multiplicative.ofAdd (f'.symm 0).1, Multiplicative.ofAdd (f'.symm 0).2) = _
  rw [hsymm', hperm]
  simp only [posEquivG_apply, Prod.fst_add, Prod.snd_add, ofAdd_add, genV, Prod.mk_mul_mk]

/-- Graph isomorphism from the cylindrical 5-puzzle state graph `puzGraph cylindricalGrid2x3 0`
onto `SimpleGraph.mulCayley genSetG` induced by `posEquivG`. -/
noncomputable def puzGraphIsoMulCayley :
    puzGraph cylindricalGrid2x3 (0 : Fin 6) ≃g SimpleGraph.mulCayley genSetG where
  toEquiv := posEquivG
  map_rel_iff' {f g} := by
    symm
    change cylindricalGrid2x3.IsSlidingStep (0 : Fin 6) f g ↔
      (SimpleGraph.mulCayley genSetG).Adj (posEquivG f) (posEquivG g)
    rw [SimpleGraph.isSlidingStep_iff_adj_symm_blank, cylindricalGrid2x3_adj,
      SimpleGraph.mulCayley_adj']
    constructor
    · rintro ⟨hadj, hg⟩
      have hne : posEquivG f ≠ posEquivG g := by
        intro heq
        have hfg := posEquivG.injective heq
        have hsub : f.symm 0 - g.symm 0 = (0 : GridVert) := by rw [hfg, sub_self]
        rcases hadj with h | h | h <;> rw [h] at hsub <;> exact absurd hsub (by decide)
      refine ⟨hne, ?_⟩
      rcases hadj with h | h | h
      · have hv : g.symm 0 = f.symm 0 + (1, 0) := by
          have : g.symm 0 - f.symm 0 = (1, 0) := by
            have hneg := neg_sub (f.symm 0) (g.symm 0)
            rw [h] at hneg
            exact hneg.symm.trans (by decide)
          exact (eq_add_of_sub_eq this).trans (add_comm _ _)
        rw [hv] at hg
        refine ⟨genV, Or.inr (Or.inr rfl), Or.inl ?_⟩
        rw [hg, posEquivG_swap_blank_vert]
      · have hv : g.symm 0 = f.symm 0 + (0, 2) := by
          have : g.symm 0 - f.symm 0 = (0, 2) := by
            have hneg := neg_sub (f.symm 0) (g.symm 0)
            rw [h] at hneg
            exact hneg.symm.trans (by decide)
          exact (eq_add_of_sub_eq this).trans (add_comm _ _)
        rw [hv] at hg
        refine ⟨genL, Or.inl rfl, Or.inl ?_⟩
        rw [hg, posEquivG_swap_blank_left]
      · have hv : g.symm 0 = f.symm 0 + (0, 1) := by
          have : g.symm 0 - f.symm 0 = (0, 1) := by
            have hneg := neg_sub (f.symm 0) (g.symm 0)
            rw [h] at hneg
            exact hneg.symm.trans (by decide)
          exact (eq_add_of_sub_eq this).trans (add_comm _ _)
        rw [hv] at hg
        refine ⟨genR, Or.inr (Or.inl rfl), Or.inl ?_⟩
        rw [hg, posEquivG_swap_blank_right]
    · have hstep_of_mul : ∀ {s : PuzzleGroup}, s ∈ genSetG →
          posEquivG f * s = posEquivG g →
          (f.symm 0 - g.symm 0 = (1, 0) ∨ f.symm 0 - g.symm 0 = (0, 1) ∨
            f.symm 0 - g.symm 0 = (0, 2)) ∧
          g = (Equiv.swap (f.symm 0) (g.symm 0)).trans f := by
        rintro s (rfl | rfl | rfl) hmul
        · have hg : g = (Equiv.swap (f.symm 0) (f.symm 0 + (0, 2))).trans f :=
            posEquivG.injective (hmul.symm.trans (posEquivG_swap_blank_left f).symm)
          have hsymm : g.symm 0 = f.symm 0 + (0, 2) := by rw [hg, Equiv.symm_apply_eq]; simp
          exact ⟨by rw [hsymm, sub_add_cancel_left]; right; left; decide, by rw [hsymm]; exact hg⟩
        · have hg : g = (Equiv.swap (f.symm 0) (f.symm 0 + (0, 1))).trans f :=
            posEquivG.injective (hmul.symm.trans (posEquivG_swap_blank_right f).symm)
          have hsymm : g.symm 0 = f.symm 0 + (0, 1) := by rw [hg, Equiv.symm_apply_eq]; simp
          exact ⟨by rw [hsymm, sub_add_cancel_left]; right; right; decide, by rw [hsymm]; exact hg⟩
        · have hg : g = (Equiv.swap (f.symm 0) (f.symm 0 + (1, 0))).trans f :=
            posEquivG.injective (hmul.symm.trans (posEquivG_swap_blank_vert f).symm)
          have hsymm : g.symm 0 = f.symm 0 + (1, 0) := by rw [hg, Equiv.symm_apply_eq]; simp
          exact ⟨by rw [hsymm, sub_add_cancel_left]; left; decide, by rw [hsymm]; exact hg⟩
      rintro ⟨_, s, hs, hmul | hmul⟩
      · exact hstep_of_mul hs hmul
      · have hs_inv : s⁻¹ ∈ genSetG := genSetG_inv ▸ Set.inv_mem_inv.mpr (by simpa using hs)
        exact hstep_of_mul hs_inv (by rw [hmul, mul_inv_cancel_right])

/-- Cardinality of the configuration space `GridVert ≃ Fin 6` is $6! = 720$. -/
theorem card_puzGraphVerts : Fintype.card (GridVert ≃ Fin 6) = 720 :=
  (Fintype.card_congr posEquivG).trans card_puzzleGroup

private lemma one_not_mem_genSetG : (1 : PuzzleGroup) ∉ genSetG := by
  rintro (h | h | h)
  · exact absurd (congrArg (fun g : PuzzleGroup ↦ g.2.2) h) (by decide)
  · exact absurd (congrArg (fun g : PuzzleGroup ↦ g.2.2) h) (by decide)
  · exact absurd (congrArg (fun g : PuzzleGroup ↦ g.2.1) h) (by decide)

/-- Directed Cayley graph isomorphism between `(puzGraph cylindricalGrid2x3 0).toDigraph` and
`Digraph.cayley PuzzleGroup genSetG`. -/
noncomputable def puzGraphToDigraphIsoCayley :
    ((puzGraph cylindricalGrid2x3 (0 : Fin 6)).toDigraph).Iso
      (Digraph.cayley PuzzleGroup genSetG) where
  toEquiv := posEquivG
  map_rel_iff' {f g} := by
    symm
    rw [SimpleGraph.toDigraph_adj]
    change (puzGraph cylindricalGrid2x3 (0 : Fin 6)).Adj f g ↔
      (Digraph.cayley PuzzleGroup genSetG).Adj (puzGraphIsoMulCayley f) (puzGraphIsoMulCayley g)
    rw [← puzGraphIsoMulCayley.map_adj_iff, SimpleGraph.mulCayley_adj, Digraph.cayley_adj]
    constructor
    · intro h
      rcases h.2 with h1 | h2
      · exact h1
      · have hinv : ((puzGraphIsoMulCayley g)⁻¹ * puzGraphIsoMulCayley f)⁻¹ ∈ genSetG⁻¹ :=
          Set.inv_mem_inv.mpr h2
        rw [mul_inv_rev, inv_inv, genSetG_inv] at hinv
        exact hinv
    · intro h
      refine ⟨?_, Or.inl h⟩
      intro heq
      rw [heq, inv_mul_cancel] at h
      exact one_not_mem_genSetG h

/-- Local finiteness of the finite 720-vertex state graph `puzGraph cylindricalGrid2x3 0`. -/
noncomputable scoped instance instLocallyFinitePuzGraphCylindrical :
    (puzGraph cylindricalGrid2x3 (0 : Fin 6)).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

/-- The state graph `puzGraph cylindricalGrid2x3 0` of the cylindrical 5-puzzle is cubic
($3$-regular). -/
theorem isRegularOfDegree_puzGraph_cylindricalGrid2x3 :
    (puzGraph cylindricalGrid2x3 (0 : Fin 6)).IsRegularOfDegree 3 := by
  intro f
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  have hbij : Function.Bijective (fun m : Move ↦
      (⟨puzGraphIsoMulCayley.symm (puzGraphIsoMulCayley f * m.toGen), by
        rw [SimpleGraph.mem_neighborSet, ← puzGraphIsoMulCayley.map_adj_iff,
          puzGraphIsoMulCayley.apply_symm_apply, SimpleGraph.mulCayley_adj]
        have hm : m.toGen ∈ genSetG := by
          cases m
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        refine ⟨?_, Or.inl (by simp [hm])⟩
        intro heq
        have h1 : (1 : PuzzleGroup) = m.toGen :=
          mul_left_cancel ((mul_one (puzGraphIsoMulCayley f)).trans heq)
        exact one_not_mem_genSetG (h1.symm ▸ hm)⟩ :
      (puzGraph cylindricalGrid2x3 (0 : Fin 6)).neighborSet f)) := by
    refine ⟨fun m₁ m₂ hm ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · have heq := congrArg (puzGraphIsoMulCayley ∘ Subtype.val) hm
      simp only [Function.comp_apply, puzGraphIsoMulCayley.apply_symm_apply] at heq
      have hm_eq : m₁.toGen = m₂.toGen := mul_left_cancel heq
      cases m₁ <;> cases m₂ <;> first | rfl |
        exact absurd (congrArg (fun x : PuzzleGroup ↦ (x.2.1, x.2.2)) hm_eq) (by decide)
    · rw [SimpleGraph.mem_neighborSet, ← puzGraphIsoMulCayley.map_adj_iff,
        SimpleGraph.mulCayley_adj] at hg
      have hs : (puzGraphIsoMulCayley f)⁻¹ * puzGraphIsoMulCayley g ∈ genSetG := by
        rcases hg.2 with h1 | h2
        · exact h1
        · have hinv : ((puzGraphIsoMulCayley g)⁻¹ * puzGraphIsoMulCayley f)⁻¹ ∈ genSetG⁻¹ :=
            Set.inv_mem_inv.mpr h2
          rw [mul_inv_rev, inv_inv, genSetG_inv] at hinv
          exact hinv
      rcases hs with hL | hR | hV
      · refine ⟨.L, Subtype.ext ?_⟩
        apply puzGraphIsoMulCayley.injective
        rw [puzGraphIsoMulCayley.apply_symm_apply, Move.toGen_L, ← hL, mul_inv_cancel_left]
      · refine ⟨.R, Subtype.ext ?_⟩
        apply puzGraphIsoMulCayley.injective
        rw [puzGraphIsoMulCayley.apply_symm_apply, Move.toGen_R, ← hR, mul_inv_cancel_left]
      · refine ⟨.V, Subtype.ext ?_⟩
        apply puzGraphIsoMulCayley.injective
        rw [puzGraphIsoMulCayley.apply_symm_apply, Move.toGen_V, ← hV, mul_inv_cancel_left]
  have hcard : Nat.card Move = 3 := by
    have heqv : Move ≃ Fin 3 :=
      { toFun := fun | .L => 0 | .R => 1 | .V => 2
        invFun := fun | 0 => .L | 1 => .R | 2 => .V
        left_inv := fun m ↦ by cases m <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    rw [Nat.card_congr heqv, Nat.card_fin]
  rw [← Nat.card_eq_of_bijective _ hbij, hcard]

end CylindricalFivePuzzle

end Papers.arxiv_2507_03926
