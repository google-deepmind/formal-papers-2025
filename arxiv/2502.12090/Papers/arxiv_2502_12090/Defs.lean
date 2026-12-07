module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shohei Satake, "On cyclotomic
   nearly-doubly-regular tournaments", arXiv:2502.12090v2, https://arxiv.org/abs/2502.12090v2.
   Original paper copyright (c) 2025 Shohei Satake, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Preliminaries for Cyclotomic Nearly-Doubly-Regular Tournaments

This module formalizes the foundational definitions and basic properties from Sections 1 and 2 of
Shohei Satake, *On cyclotomic nearly-doubly-regular tournaments* (`arXiv:2502.12090v2`):

1. **Tournament regularity classes** (`main.tex:48-53`):
   - `IsRegularTournament`: regular tournament of odd order $n$ with out-degree $(n - 1) / 2$ at
     every vertex.
   - `IsNearRegularTournament`: near-regular tournament of even order $n$ with out-degree $n / 2$
     or $n / 2 - 1$ at every vertex.
   - `IsDoublyRegularTournament` ($DR_n$): regular tournament of order $n \equiv 3 \pmod 4$ in
     which the out-neighborhood and in-neighborhood of every vertex induce regular tournaments.
   - `IsNearlyDoublyRegularTournament` ($NDR_n$): regular tournament of order $n \equiv 1 \pmod 4$
     in which the out-neighborhood and in-neighborhood of every vertex induce near-regular
     tournaments.
   - `commonOutNeighborCount` ($N_T^-(u, v)$ in `main.tex:172`): cardinality of the common
     out-neighborhood $N_T^+(u) \cap N_T^+(v)$ and its connection to induced degrees in
     $T[N_T^+(u)]$ and $T[N_T^-(u)]$.
2. **Almost difference sets** (Definition 4 `\label{def-ADS}`, `main.tex:148-158`):
   - `almostDiffBaseSet` ($S_D$ in `main.tex:242`): the subset of non-zero group elements $a \in G$
     with $\mathrm{addDiffCount}(D, D, a) = \lambda$.
   - `IsAlmostDifferenceSet`: $(n, k, \lambda)$-almost difference set of a finite abelian group $G$
     of odd order $n$.
3. **Cayley digraphs and skew partitions** (Definition 5, `main.tex:162-165`):
   - `IsSkewPartition`: subset $D \subseteq G \setminus \{0\}$ such that $(D, -D)$ partitions
     $G \setminus \{0\}$.
   - `cayleyDigraph`: the additive Cayley digraph $\mathrm{Cay}(G, D)$ on $G$ with arc relation
     $x - y \in D$, bridged to `Digraph.cayley`, shown to be a regular tournament under
     `IsSkewPartition D`, with `commonOutNeighborCount (cayleyDigraph G D) u v =
     Finset.addDiffCount D D (u - v)`.
4. **Cyclotomic cosets and cyclotomic tournaments $CT_q$** (`main.tex:60-66`):
   - `IsPrimitiveElement`: generator $g$ of the multiplicative group $\mathbb{F}_q^\times$.
   - `cyclotomicSubgroup` ($C_0^{(e)}$), `cyclotomicCoset` ($C_i^{(e)} = g^i C_0^{(e)}$),
     `cyclotomicConnSet` ($D = \bigcup_{i=0}^{2^{\ell-1}-1} C_i^{(2^\ell)}$), and
     `cyclotomicTournament` ($CT_q = \mathrm{Cay}(\mathbb{F}_q^+, D)$).
-/

public section

open Finset Function
open scoped Pointwise

namespace Papers.arxiv_2502_12090

/-! ### 1. Regular, Near-Regular, Doubly-Regular, and Nearly-Doubly-Regular Tournaments -/

section Tournaments

variable {V W : Type*}

/-- A tournament `T : Digraph V` on a finite vertex set `V` of odd order `n = Fintype.card V` is
*regular* (`main.tex:49`) if every vertex has out-degree `(n - 1) / 2`. -/
def IsRegularTournament [Fintype V] (T : Digraph V) : Prop :=
  T.IsTournament ∧ Odd (Fintype.card V) ∧ ∀ v : V, T.outDegree v = (Fintype.card V - 1) / 2

lemma isRegularTournament_def [Fintype V] (T : Digraph V) :
    IsRegularTournament T =
      (T.IsTournament ∧ Odd (Fintype.card V) ∧
        ∀ v : V, T.outDegree v = (Fintype.card V - 1) / 2) := by
  rfl

@[simp, grind =]
theorem isRegularTournament_iff [Fintype V] {T : Digraph V} :
    IsRegularTournament T ↔
      T.IsTournament ∧ Odd (Fintype.card V) ∧
        ∀ v : V, T.outDegree v = (Fintype.card V - 1) / 2 := by
  rfl

theorem IsRegularTournament.isTournament [Fintype V] {T : Digraph V}
    (h : IsRegularTournament T) : T.IsTournament :=
  h.1

theorem IsRegularTournament.odd_card [Fintype V] {T : Digraph V}
    (h : IsRegularTournament T) : Odd (Fintype.card V) :=
  h.2.1

theorem IsRegularTournament.outDegree_eq [Fintype V] {T : Digraph V}
    (h : IsRegularTournament T) (v : V) :
    T.outDegree v = (Fintype.card V - 1) / 2 :=
  h.2.2 v

/-- In a regular tournament of order `n`, every vertex also has in-degree `(n - 1) / 2`. -/
theorem IsRegularTournament.inDegree_eq [Fintype V] {T : Digraph V}
    (h : IsRegularTournament T) (v : V) :
    T.inDegree v = (Fintype.card V - 1) / 2 := by
  have hsum := h.isTournament.outDegree_add_inDegree v
  have hout := h.outDegree_eq v
  rcases h.odd_card with ⟨k, hk⟩
  omega

/-- Every regular tournament of order `n` is `(n - 1) / 2`-regular (`Digraph.IsRegularOfDegree`). -/
theorem IsRegularTournament.isRegularOfDegree [Fintype V] {T : Digraph V}
    (h : IsRegularTournament T) :
    T.IsRegularOfDegree ((Fintype.card V - 1) / 2) :=
  fun v ↦ ⟨h.outDegree_eq v, h.inDegree_eq v⟩

/-- Digraph isomorphisms preserve and reflect `IsRegularTournament`. -/
theorem IsRegularTournament.iso_iff [Fintype V] [Fintype W] {T : Digraph V} {E : Digraph W}
    (φ : T.Iso E) : IsRegularTournament T ↔ IsRegularTournament E := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  simp only [isRegularTournament_iff, φ.isTournament_iff, hcard]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    rw [φ.outDegree_eq v, h v]
  · rw [← φ.outDegree_eq v, h (φ v)]

/-- A tournament `T : Digraph V` on a finite vertex set `V` of even order `n = Fintype.card V` is
*near-regular* (`main.tex:50`) if every vertex has out-degree `n / 2` or `n / 2 - 1`. -/
def IsNearRegularTournament [Fintype V] (T : Digraph V) : Prop :=
  T.IsTournament ∧ Even (Fintype.card V) ∧
    ∀ v : V, T.outDegree v = Fintype.card V / 2 ∨ T.outDegree v = Fintype.card V / 2 - 1

lemma isNearRegularTournament_def [Fintype V] (T : Digraph V) :
    IsNearRegularTournament T =
      (T.IsTournament ∧ Even (Fintype.card V) ∧
        ∀ v : V, T.outDegree v = Fintype.card V / 2 ∨ T.outDegree v = Fintype.card V / 2 - 1) := by
  rfl

@[simp, grind =]
theorem isNearRegularTournament_iff [Fintype V] {T : Digraph V} :
    IsNearRegularTournament T ↔
      T.IsTournament ∧ Even (Fintype.card V) ∧
        ∀ v : V, T.outDegree v = Fintype.card V / 2 ∨ T.outDegree v = Fintype.card V / 2 - 1 := by
  rfl

theorem IsNearRegularTournament.isTournament [Fintype V] {T : Digraph V}
    (h : IsNearRegularTournament T) : T.IsTournament :=
  h.1

theorem IsNearRegularTournament.even_card [Fintype V] {T : Digraph V}
    (h : IsNearRegularTournament T) : Even (Fintype.card V) :=
  h.2.1

theorem IsNearRegularTournament.outDegree_eq_or [Fintype V] {T : Digraph V}
    (h : IsNearRegularTournament T) (v : V) :
    T.outDegree v = Fintype.card V / 2 ∨ T.outDegree v = Fintype.card V / 2 - 1 :=
  h.2.2 v

/-- Digraph isomorphisms preserve and reflect `IsNearRegularTournament`. -/
theorem IsNearRegularTournament.iso_iff [Fintype V] [Fintype W] {T : Digraph V} {E : Digraph W}
    (φ : T.Iso E) : IsNearRegularTournament T ↔ IsNearRegularTournament E := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  simp only [isNearRegularTournament_iff, φ.isTournament_iff, hcard]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    rw [φ.outDegree_eq v]
    exact h v
  · rw [← φ.outDegree_eq v]
    exact h (φ v)

/-- A regular tournament `T : Digraph V` on `n = Fintype.card V` vertices is a
*doubly-regular tournament* ($DR_n$, `main.tex:51`) if `n % 4 = 3` and the out-neighborhood and
in-neighborhood of every vertex induce regular tournaments. -/
def IsDoublyRegularTournament [Fintype V] (T : Digraph V) : Prop :=
  have : ∀ v : V, Fintype (T.outNeighborSet v) := fun _ ↦ Fintype.ofFinite _
  have : ∀ v : V, Fintype (T.inNeighborSet v) := fun _ ↦ Fintype.ofFinite _
  IsRegularTournament T ∧ Fintype.card V % 4 = 3 ∧
    ∀ v : V,
      IsRegularTournament (T.induce (T.outNeighborSet v)) ∧
        IsRegularTournament (T.induce (T.inNeighborSet v))

theorem isDoublyRegularTournament_iff [Fintype V] (T : Digraph V)
    [∀ v : V, Fintype (T.outNeighborSet v)] [∀ v : V, Fintype (T.inNeighborSet v)] :
    IsDoublyRegularTournament T ↔
      IsRegularTournament T ∧ Fintype.card V % 4 = 3 ∧
        ∀ v : V,
          IsRegularTournament (T.induce (T.outNeighborSet v)) ∧
            IsRegularTournament (T.induce (T.inNeighborSet v)) := by
  unfold IsDoublyRegularTournament
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  congr!

/-- A regular tournament `T : Digraph V` on `n = Fintype.card V` vertices is a
*nearly-doubly-regular tournament* ($NDR_n$, `main.tex:52`) if `n % 4 = 1` and the
out-neighborhood and in-neighborhood of every vertex induce near-regular tournaments. -/
def IsNearlyDoublyRegularTournament [Fintype V] (T : Digraph V) : Prop :=
  have : ∀ v : V, Fintype (T.outNeighborSet v) := fun _ ↦ Fintype.ofFinite _
  have : ∀ v : V, Fintype (T.inNeighborSet v) := fun _ ↦ Fintype.ofFinite _
  IsRegularTournament T ∧ Fintype.card V % 4 = 1 ∧
    ∀ v : V,
      IsNearRegularTournament (T.induce (T.outNeighborSet v)) ∧
        IsNearRegularTournament (T.induce (T.inNeighborSet v))

theorem isNearlyDoublyRegularTournament_iff [Fintype V] (T : Digraph V)
    [∀ v : V, Fintype (T.outNeighborSet v)] [∀ v : V, Fintype (T.inNeighborSet v)] :
    IsNearlyDoublyRegularTournament T ↔
      IsRegularTournament T ∧ Fintype.card V % 4 = 1 ∧
        ∀ v : V,
          IsNearRegularTournament (T.induce (T.outNeighborSet v)) ∧
            IsNearRegularTournament (T.induce (T.inNeighborSet v)) := by
  unfold IsNearlyDoublyRegularTournament
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  congr!

theorem IsNearlyDoublyRegularTournament.isRegularTournament [Fintype V] {T : Digraph V}
    (h : IsNearlyDoublyRegularTournament T) : IsRegularTournament T :=
  h.1

theorem IsNearlyDoublyRegularTournament.card_mod_four [Fintype V] {T : Digraph V}
    (h : IsNearlyDoublyRegularTournament T) : Fintype.card V % 4 = 1 :=
  h.2.1

/-- Size of the common out-neighborhood `T.outNeighborSet u ∩ T.outNeighborSet v` of two vertices
`u` and `v` in `T` (denoted $N_T^-(u, v)$ in Lemma 6, `main.tex:172`). -/
noncomputable def commonOutNeighborCount (T : Digraph V) (u v : V) : ℕ :=
  (T.outNeighborSet u ∩ T.outNeighborSet v).ncard

lemma commonOutNeighborCount_def (T : Digraph V) (u v : V) :
    commonOutNeighborCount T u v = (T.outNeighborSet u ∩ T.outNeighborSet v).ncard := by
  rfl

theorem commonOutNeighborCount_comm (T : Digraph V) (u v : V) :
    commonOutNeighborCount T u v = commonOutNeighborCount T v u := by
  rw [commonOutNeighborCount_def, commonOutNeighborCount_def, Set.inter_comm]

theorem commonOutNeighborCount_eq_card_filter [Fintype V] (T : Digraph V) [DecidableRel T.Adj]
    (u v : V) :
    commonOutNeighborCount T u v = #(univ.filter fun w : V ↦ T.Adj u w ∧ T.Adj v w) := by
  rw [commonOutNeighborCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

/-- For any vertex `v` in `T.outNeighborSet u`, the out-degree of `v` in the induced subtournament
`T.induce (T.outNeighborSet u)` equals `commonOutNeighborCount T u v`. -/
theorem outDegree_induce_outNeighborSet [Finite V] (T : Digraph V) (u : V)
    [Fintype (T.outNeighborSet u)] (v : T.outNeighborSet u) :
    (T.induce (T.outNeighborSet u)).outDegree v = commonOutNeighborCount T u v.1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Digraph.outDegree_eq_card_filter, commonOutNeighborCount_eq_card_filter]
  refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
  · rintro ⟨w, hw⟩ hmem
    rw [mem_filter, Digraph.induce_adj] at hmem
    rw [mem_filter]
    exact ⟨mem_univ w, hw, hmem.2⟩
  · rintro ⟨w₁, _⟩ _ ⟨w₂, _⟩ _ h
    exact Subtype.ext h
  · intro w hw
    rw [mem_filter] at hw
    refine ⟨⟨w, hw.2.1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    rw [Digraph.induce_adj]
    exact hw.2.2

/-- In a tournament `T`, for any vertex `v` in `T.inNeighborSet u` (so `T.Adj v u`), the out-degree
of `v` in `T` splits into the arc `v → u`, the common out-neighbors of `u` and `v`, and the
out-neighbors of `v` in `T.induce (T.inNeighborSet u)`. -/
theorem outDegree_induce_inNeighborSet_add_commonOutNeighborCount [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (u : V) [Fintype (T.inNeighborSet u)] (v : T.inNeighborSet u) :
    (T.induce (T.inNeighborSet u)).outDegree v + 1 + commonOutNeighborCount T u v.1 =
      T.outDegree v.1 := by
  classical
  have hvu : T.Adj v.1 u := v.2
  have hind :
      (T.induce (T.inNeighborSet u)).outDegree v =
        #(univ.filter fun w : V ↦ T.Adj w u ∧ T.Adj v.1 w) := by
    rw [Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · rintro ⟨w, hw⟩ hmem
      rw [mem_filter, Digraph.induce_adj] at hmem
      rw [mem_filter]
      exact ⟨mem_univ w, hw, hmem.2⟩
    · rintro ⟨w₁, _⟩ _ ⟨w₂, _⟩ _ h
      exact Subtype.ext h
    · intro w hw
      rw [mem_filter] at hw
      refine ⟨⟨w, hw.2.1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [Digraph.induce_adj]
      exact hw.2.2
  rw [hind, commonOutNeighborCount_eq_card_filter, T.outDegree_eq_card_filter]
  set A := univ.filter (fun w : V ↦ T.Adj v.1 w)
  set B := univ.filter (fun w : V ↦ T.Adj w u ∧ T.Adj v.1 w)
  set C := univ.filter (fun w : V ↦ T.Adj u w ∧ T.Adj v.1 w)
  have hdisj_BC : Disjoint B C := by
    rw [Finset.disjoint_filter]
    intro w _ ⟨hwu, _⟩ ⟨huw, _⟩
    exact Digraph.isOriented_iff.mp hT.isOriented huw hwu
  have hu_notMem_BC : u ∉ B ∪ C := by
    simp only [B, C, mem_union, mem_filter, mem_univ, true_and, not_or, not_and]
    exact ⟨fun huu _ ↦ hT.isLoopless.not_adj_self u huu,
      fun huu _ ↦ hT.isLoopless.not_adj_self u huu⟩
  have hpart : insert u (B ∪ C) = A := by
    ext w
    simp only [A, B, C, mem_insert, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, hvw⟩ | ⟨_, hvw⟩)
      · exact hvu
      · exact hvw
      · exact hvw
    · intro hvw
      by_cases hwu : w = u
      · exact Or.inl hwu
      · rcases hT.adj_or_adj hwu with h1 | h2
        · exact Or.inr (Or.inl ⟨h1, hvw⟩)
        · exact Or.inr (Or.inr ⟨h2, hvw⟩)
  have hcard := congrArg Finset.card hpart
  rw [card_insert_of_notMem hu_notMem_BC, card_union_of_disjoint hdisj_BC] at hcard
  omega

end Tournaments

/-! ### 2. Almost Difference Sets (Definition 4) -/

section AlmostDifferenceSet

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The subset $S_D \subseteq G \setminus \{0\}$ (`main.tex:242`) of non-zero elements `a ∈ G` for
which the equation `x - y = a` has `l` solutions `(x, y) ∈ D × D`. -/
def almostDiffBaseSet (l : ℕ) (D : Finset G) : Finset G :=
  ((univ : Finset G).erase 0).filter fun a ↦ Finset.addDiffCount D D a = l

lemma almostDiffBaseSet_def (l : ℕ) (D : Finset G) :
    almostDiffBaseSet l D =
      ((univ : Finset G).erase 0).filter fun a ↦ Finset.addDiffCount D D a = l := by
  rfl

@[simp, grind =]
theorem mem_almostDiffBaseSet_iff {l : ℕ} {D : Finset G} {a : G} :
    a ∈ almostDiffBaseSet l D ↔ a ≠ 0 ∧ Finset.addDiffCount D D a = l := by
  simp [almostDiffBaseSet_def]

theorem zero_notMem_almostDiffBaseSet (l : ℕ) (D : Finset G) :
    (0 : G) ∉ almostDiffBaseSet l D := by
  simp

/-- Definition 4 (`\label{def-ADS}`, `main.tex:148-158`): a subset `D ⊆ G \ {0}` of size `k` in a
finite abelian group `G` of odd order `n` is an *(n, k, l)-almost difference set* of `G` if
for `(n - 1) / 2` non-zero elements `a ∈ G` the equation `x - y = a` has `l` solutions in `D × D`,
and for the remaining `(n - 1) / 2` non-zero elements it has `l + 1` solutions in `D × D`. -/
def IsAlmostDifferenceSet (n k l : ℕ) (D : Finset G) : Prop :=
  Fintype.card G = n ∧ Odd n ∧ #D = k ∧ (0 : G) ∉ D ∧
    #(almostDiffBaseSet l D) = (n - 1) / 2 ∧
    ∀ a : G, a ≠ 0 → Finset.addDiffCount D D a = l ∨ Finset.addDiffCount D D a = l + 1

lemma isAlmostDifferenceSet_def (n k l : ℕ) (D : Finset G) :
    IsAlmostDifferenceSet n k l D =
      (Fintype.card G = n ∧ Odd n ∧ #D = k ∧ (0 : G) ∉ D ∧
        #(almostDiffBaseSet l D) = (n - 1) / 2 ∧
        ∀ a : G, a ≠ 0 →
          Finset.addDiffCount D D a = l ∨ Finset.addDiffCount D D a = l + 1) := by
  rfl

@[simp, grind =]
theorem isAlmostDifferenceSet_iff {n k l : ℕ} {D : Finset G} :
    IsAlmostDifferenceSet n k l D ↔
      Fintype.card G = n ∧ Odd n ∧ #D = k ∧ (0 : G) ∉ D ∧
        #(almostDiffBaseSet l D) = (n - 1) / 2 ∧
        ∀ a : G, a ≠ 0 →
          Finset.addDiffCount D D a = l ∨ Finset.addDiffCount D D a = l + 1 := by
  rfl

theorem IsAlmostDifferenceSet.card_group {n k l : ℕ} {D : Finset G}
    (h : IsAlmostDifferenceSet n k l D) : Fintype.card G = n :=
  h.1

theorem IsAlmostDifferenceSet.odd_card {n k l : ℕ} {D : Finset G}
    (h : IsAlmostDifferenceSet n k l D) : Odd n :=
  h.2.1

theorem IsAlmostDifferenceSet.card_eq {n k l : ℕ} {D : Finset G}
    (h : IsAlmostDifferenceSet n k l D) : #D = k :=
  h.2.2.1

theorem IsAlmostDifferenceSet.zero_notMem {n k l : ℕ} {D : Finset G}
    (h : IsAlmostDifferenceSet n k l D) : (0 : G) ∉ D :=
  h.2.2.2.1

theorem IsAlmostDifferenceSet.card_almostDiffBaseSet {n k l : ℕ} {D : Finset G}
    (h : IsAlmostDifferenceSet n k l D) : #(almostDiffBaseSet l D) = (n - 1) / 2 :=
  h.2.2.2.2.1

theorem IsAlmostDifferenceSet.addDiffCount_eq_or {n k l : ℕ} {D : Finset G}
    (h : IsAlmostDifferenceSet n k l D) {a : G} (ha : a ≠ 0) :
    Finset.addDiffCount D D a = l ∨ Finset.addDiffCount D D a = l + 1 :=
  h.2.2.2.2.2 a ha

theorem IsAlmostDifferenceSet.addDiffCount_eq_of_mem {n k l : ℕ} {D : Finset G}
    (_ : IsAlmostDifferenceSet n k l D) {a : G} (ha : a ∈ almostDiffBaseSet l D) :
    Finset.addDiffCount D D a = l :=
  (mem_almostDiffBaseSet_iff.mp ha).2

theorem IsAlmostDifferenceSet.addDiffCount_eq_of_notMem {n k l : ℕ} {D : Finset G}
    (h : IsAlmostDifferenceSet n k l D) {a : G} (ha0 : a ≠ 0)
    (ha : a ∉ almostDiffBaseSet l D) :
    Finset.addDiffCount D D a = l + 1 := by
  rcases h.addDiffCount_eq_or ha0 with h1 | h2
  · exact False.elim (ha (mem_almostDiffBaseSet_iff.mpr ⟨ha0, h1⟩))
  · exact h2

/-- When `Fintype.card G = n`, `n % 4 = 1`, `#D = (n - 1) / 2`, and every non-zero `a ∈ G` has
`addDiffCount D D a ∈ {(n - 5) / 4, (n - 1) / 4}`, the counting identity
`∑_{a ≠ 0} addDiffCount D D a = #D * (#D - 1)` automatically forces `#(almostDiffBaseSet l D) =
(n - 1) / 2` where `l = (n - 5) / 4`. -/
theorem isAlmostDifferenceSet_of_addDiffCount_eq_or {n : ℕ} {D : Finset G}
    (hcard : Fintype.card G = n) (hmod : n % 4 = 1) (hD : #D = (n - 1) / 2)
    (h0 : (0 : G) ∉ D)
    (hdiff : ∀ a : G, a ≠ 0 →
      Finset.addDiffCount D D a = (n - 5) / 4 ∨ Finset.addDiffCount D D a = (n - 1) / 4) :
    IsAlmostDifferenceSet n ((n - 1) / 2) ((n - 5) / 4) D := by
  have hpos : 0 < n := hcard ▸ Fintype.card_pos
  have hodd : Odd n := ⟨n / 2, by omega⟩
  rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
  · have hn1 : n = 1 := h1.symm
    subst hn1
    have hD0 : #D = 0 := by simpa using hD
    refine ⟨hcard, hodd, hD, h0, ?_, fun a ha ↦ ?_⟩
    · have hU : (univ : Finset G).erase 0 = ∅ := by
        rw [← card_eq_zero, card_erase_of_mem (mem_univ 0), card_univ, hcard]
      simp [almostDiffBaseSet_def, hU]
    · exfalso
      have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ha (Subsingleton.elim a 0)
  have hn5 : 5 ≤ n := by omega
  have hl1 : (n - 1) / 4 = (n - 5) / 4 + 1 := by omega
  have hdiff' : ∀ a : G, a ≠ 0 →
      Finset.addDiffCount D D a = (n - 5) / 4 ∨ Finset.addDiffCount D D a = (n - 5) / 4 + 1 := by
    intro a ha
    rw [← hl1]
    exact hdiff a ha
  refine ⟨hcard, hodd, hD, h0, ?_, hdiff'⟩
  set l := (n - 5) / 4
  set S := almostDiffBaseSet l D
  set U := (univ : Finset G).erase 0
  have hSU : S ⊆ U := filter_subset _ _
  have hU_card : #U = n - 1 := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, hcard]
  have hsum_total : ∑ a ∈ U, Finset.addDiffCount D D a = #D * (#D - 1) :=
    Finset.sum_addDiffCount_erase_zero D
  have hsplit :
      ∑ a ∈ U, Finset.addDiffCount D D a =
        ∑ a ∈ S, Finset.addDiffCount D D a + ∑ a ∈ U \ S, Finset.addDiffCount D D a := by
    rw [← sum_sdiff hSU, add_comm]
  have hsum_S : ∑ a ∈ S, Finset.addDiffCount D D a = #S * l := by
    rw [Finset.sum_const_nat fun a ha ↦ (mem_almostDiffBaseSet_iff.mp ha).2]
  have hsum_compl : ∑ a ∈ U \ S, Finset.addDiffCount D D a = #(U \ S) * (l + 1) := by
    refine Finset.sum_const_nat fun a ha ↦ ?_
    rw [mem_sdiff] at ha
    have ha0 : a ≠ 0 := (mem_erase.mp ha.1).1
    rcases hdiff' a ha0 with h1 | h2
    · exact False.elim (ha.2 (mem_almostDiffBaseSet_iff.mpr ⟨ha0, h1⟩))
    · exact h2
  have hcard_compl : #(U \ S) = (n - 1) - #S := by
    rw [card_sdiff_of_subset hSU, hU_card]
  have hle : #S ≤ n - 1 := hU_card ▸ card_le_card hSU
  have hn_eq : n - 1 = 4 * l + 4 := by omega
  have hD_eq : (n - 1) / 2 = 2 * l + 2 := by omega
  have hD_sub : 2 * l + 2 - 1 = 2 * l + 1 := by omega
  rw [hsplit, hsum_S, hsum_compl, hcard_compl, hD, hD_eq, hD_sub, hn_eq] at hsum_total
  have hle' : #S ≤ 4 * l + 4 := by omega
  zify [hle'] at hsum_total
  have hS_int : (#S : ℤ) = 2 * (l : ℤ) + 2 := by nlinarith
  have : #S = 2 * l + 2 := by exact_mod_cast hS_int
  omega

/-- Transport of `IsAlmostDifferenceSet` along an additive group isomorphism `e : G ≃+ H`. -/
theorem isAlmostDifferenceSet_map_addEquiv {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] (e : G ≃+ H) {n k l : ℕ} {D : Finset G} :
    IsAlmostDifferenceSet n k l (D.map e.toEmbedding) ↔ IsAlmostDifferenceSet n k l D := by
  have hcardG : Fintype.card H = Fintype.card G := Fintype.card_congr e.symm.toEquiv
  have hbase :
      almostDiffBaseSet l (D.map e.toEmbedding) =
        (almostDiffBaseSet l D).map e.toEmbedding := by
    ext b
    simp only [mem_almostDiffBaseSet_iff, mem_map, Embedding.coeFn_mk]
    constructor
    · rintro ⟨hb0, hcnt⟩
      refine ⟨e.symm b, ⟨?_, ?_⟩, e.apply_symm_apply b⟩
      · intro h0
        apply hb0
        rw [← e.apply_symm_apply b, h0, map_zero]
      · rw [← Finset.addDiffCount_map_addEquiv e D D (e.symm b), e.apply_symm_apply]
        exact hcnt
    · rintro ⟨a, ⟨ha0, hcnt⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro h0
        exact ha0 (e.injective (by simpa using h0))
      · simpa using (Finset.addDiffCount_map_addEquiv e D D a).trans hcnt
  simp only [isAlmostDifferenceSet_iff, hcardG, card_map, hbase]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have h0 : (0 : H) ∈ D.map e.toEmbedding ↔ (0 : G) ∈ D := by
    rw [← map_zero e, mem_map_equiv]
    simp
  rw [h0]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h a ha ↦ ?_, fun h b hb ↦ ?_⟩
  · have hea : e a ≠ 0 := fun h0 ↦ ha (e.injective (by simpa using h0))
    have h1 := h (e a) hea
    rwa [Finset.addDiffCount_map_addEquiv e D D a] at h1
  · have hsymm : e.symm b ≠ 0 := fun h0 ↦ hb (by rw [← e.apply_symm_apply b, h0, map_zero])
    have h1 := h (e.symm b) hsymm
    rwa [← Finset.addDiffCount_map_addEquiv e D D (e.symm b), e.apply_symm_apply] at h1

end AlmostDifferenceSet

/-! ### 3. Cayley Digraphs and Skew Partitions (Definition 5) -/

section CayleyDigraph

variable {G : Type*} [AddCommGroup G]

/-- A subset `D : Finset G` of a finite abelian group `G` forms a *skew partition* of `G \ {0}`
(`main.tex:65, 163`) if `0 ∉ D` and `(D, -D)` is a partition of `G \ {0}`. -/
def IsSkewPartition [Fintype G] [DecidableEq G] (D : Finset G) : Prop :=
  (0 : G) ∉ D ∧ Disjoint D (-D) ∧ D ∪ -D = (univ : Finset G).erase 0

lemma isSkewPartition_def [Fintype G] [DecidableEq G] (D : Finset G) :
    IsSkewPartition D =
      ((0 : G) ∉ D ∧ Disjoint D (-D) ∧ D ∪ -D = (univ : Finset G).erase 0) := by
  rfl

@[simp, grind =]
theorem isSkewPartition_iff [Fintype G] [DecidableEq G] {D : Finset G} :
    IsSkewPartition D ↔
      (0 : G) ∉ D ∧ Disjoint D (-D) ∧ D ∪ -D = (univ : Finset G).erase 0 := by
  rfl

theorem IsSkewPartition.zero_notMem [Fintype G] [DecidableEq G] {D : Finset G}
    (h : IsSkewPartition D) : (0 : G) ∉ D :=
  h.1

theorem IsSkewPartition.disjoint_neg [Fintype G] [DecidableEq G] {D : Finset G}
    (h : IsSkewPartition D) : Disjoint D (-D) :=
  h.2.1

theorem IsSkewPartition.union_neg [Fintype G] [DecidableEq G] {D : Finset G}
    (h : IsSkewPartition D) : D ∪ -D = (univ : Finset G).erase 0 :=
  h.2.2

theorem IsSkewPartition.two_mul_card [Fintype G] [DecidableEq G] {D : Finset G}
    (h : IsSkewPartition D) : 2 * #D = Fintype.card G - 1 := by
  have hcard := congrArg Finset.card h.union_neg
  rw [card_union_of_disjoint h.disjoint_neg, card_neg, card_erase_of_mem (mem_univ 0),
    card_univ, ← two_mul] at hcard
  exact hcard

theorem IsSkewPartition.card_eq [Fintype G] [DecidableEq G] {D : Finset G}
    (h : IsSkewPartition D) : #D = (Fintype.card G - 1) / 2 := by
  have := h.two_mul_card
  omega

theorem IsSkewPartition.odd_card [Fintype G] [DecidableEq G] {D : Finset G}
    (h : IsSkewPartition D) : Odd (Fintype.card G) := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have := h.two_mul_card
  exact ⟨#D, by omega⟩

theorem IsSkewPartition.mem_iff_neg_notMem_of_ne_zero [Fintype G] [DecidableEq G] {D : Finset G}
    (h : IsSkewPartition D) {x : G} (hx : x ≠ 0) :
    x ∈ D ↔ -x ∉ D := by
  have hmem : x ∈ D ∪ -D := by
    rw [h.union_neg, mem_erase]
    exact ⟨hx, mem_univ x⟩
  rw [mem_union, mem_neg'] at hmem
  constructor
  · intro hxD hnxD
    have hnx : x ∈ -D := mem_neg'.mpr hnxD
    exact Finset.disjoint_left.mp h.disjoint_neg hxD hnx
  · intro hnxD
    exact hmem.resolve_right hnxD

variable (G) in
/-- Definition 5 (`main.tex:162-165`): the Cayley digraph $\mathrm{Cay}(G, D)$ on an additive
abelian group `G` with connection set `D : Finset G`, in which there is a directed arc from `x` to
`y` if and only if `x - y ∈ D`. -/
def cayleyDigraph (D : Finset G) : Digraph G where
  Adj x y := x - y ∈ D

variable (G) in
lemma cayleyDigraph_def (D : Finset G) :
    cayleyDigraph G D = ⟨fun x y ↦ x - y ∈ D⟩ := by
  rfl

@[simp, grind =]
theorem cayleyDigraph_adj (D : Finset G) (x y : G) :
    (cayleyDigraph G D).Adj x y ↔ x - y ∈ D := by
  rfl

variable (G) in
/-- Bridge from `cayleyDigraph G D` to the canonical multiplicative carrier `Digraph.cayley` on
`Multiplicative G` via `x ↦ Multiplicative.ofAdd (-x)`. -/
def cayleyDigraphIsoCayley (D : Finset G) :
    (cayleyDigraph G D).Iso
      (Digraph.cayley (Multiplicative G) (Multiplicative.ofAdd '' (D : Set G))) where
  toFun x := Multiplicative.ofAdd (-x)
  invFun y := -Multiplicative.toAdd y
  left_inv x := neg_neg x
  right_inv y := by simp
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, Digraph.cayley_adj, Set.mem_image, SetLike.mem_coe,
      cayleyDigraph_adj]
    constructor
    · rintro ⟨d, hd, hEq⟩
      have hadd : x + -y = d := by
        simpa [sub_eq_add_neg] using congrArg Multiplicative.toAdd hEq.symm
      rwa [sub_eq_add_neg, hadd]
    · intro hxy
      refine ⟨x - y, hxy, ?_⟩
      apply Multiplicative.toAdd.injective
      simp [sub_eq_add_neg]

/-- When `(D, -D)` is a skew partition of `G \ {0}`, `cayleyDigraph G D` is a tournament. -/
theorem IsSkewPartition.isTournament_cayleyDigraph [Fintype G] [DecidableEq G] {D : Finset G}
    (hD : IsSkewPartition D) : (cayleyDigraph G D).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨?_, ?_⟩
  · rw [Digraph.isLoopless_iff]
    intro v
    simp [hD.zero_notMem]
  · intro u v huv
    simp only [cayleyDigraph_adj]
    have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hneg : -(u - v) = v - u := neg_sub u v
    rw [← hneg]
    exact hD.mem_iff_neg_notMem_of_ne_zero hne

/-- The out-degree of every vertex `u` in `cayleyDigraph G D` equals `#D`. -/
@[simp]
theorem outDegree_cayleyDigraph [Fintype G] (D : Finset G) (u : G) :
    (cayleyDigraph G D).outDegree u = #D := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun v _ ↦ u - v) ?_ ?_ ?_
  · intro v hv
    rw [mem_filter] at hv
    exact hv.2
  · intro v₁ _ v₂ _ h
    exact sub_right_inj.mp h
  · intro d hd
    exact ⟨u - d, mem_filter.mpr ⟨mem_univ _, by simp [hd]⟩, by abel⟩

/-- When `(D, -D)` is a skew partition of `G \ {0}`, `cayleyDigraph G D` is a regular tournament. -/
theorem IsSkewPartition.isRegularTournament_cayleyDigraph [Fintype G] [DecidableEq G]
    {D : Finset G} (hD : IsSkewPartition D) :
    IsRegularTournament (cayleyDigraph G D) :=
  ⟨hD.isTournament_cayleyDigraph, hD.odd_card,
    fun v ↦ by rw [outDegree_cayleyDigraph, hD.card_eq]⟩

/-- An additive group automorphism `e : G ≃+ H` induces an isomorphism of Cayley digraphs
`cayleyDigraph G D ≃r cayleyDigraph H (D.map e.toEmbedding)`. -/
def cayleyDigraphIsoOfAddEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H) (D : Finset G) :
    (cayleyDigraph G D).Iso (cayleyDigraph H (D.map e.toEmbedding)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    rw [cayleyDigraph_adj, cayleyDigraph_adj]
    have hsub : e.toEquiv x - e.toEquiv y = e (x - y) := (map_sub e x y).symm
    rw [hsub, mem_map_equiv]
    exact ⟨fun h ↦ by simpa using h, fun h ↦ by simpa using h⟩

/-- As proved in Lemma 7 (`\label{lem-ND2}`, `main.tex:188-190`), the number of common
out-neighbors of `u` and `v` in `cayleyDigraph G D` equals the number of solutions
`(x, y) ∈ D × D` to `x - y = u - v`, i.e., `Finset.addDiffCount D D (u - v)`. -/
theorem commonOutNeighborCount_cayleyDigraph [Finite G] [DecidableEq G] (D : Finset G)
    (u v : G) :
    commonOutNeighborCount (cayleyDigraph G D) u v = Finset.addDiffCount D D (u - v) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [commonOutNeighborCount_eq_card_filter, Finset.addDiffCount_eq_card_filter_sub]
  refine Finset.card_bij (fun w _ ↦ (u - w, v - w)) ?_ ?_ ?_
  · intro w hw
    rw [mem_filter, cayleyDigraph_adj, cayleyDigraph_adj] at hw
    rw [mem_filter, mem_product]
    exact ⟨⟨hw.2.1, hw.2.2⟩, sub_sub_sub_cancel_right u v w⟩
  · intro w₁ _ w₂ _ h
    have h1 : u - w₁ = u - w₂ := congrArg Prod.fst h
    exact sub_right_inj.mp h1
  · rintro ⟨d₁, d₂⟩ hd
    rw [mem_filter, mem_product] at hd
    dsimp only at hd
    have hvw : v - (u - d₁) = d₂ := by
      calc
        v - (u - d₁) = (d₁ - d₂) - (u - v) + d₂ := by abel
        _ = (u - v) - (u - v) + d₂ := by rw [hd.2]
        _ = d₂ := by abel
    refine ⟨u - d₁, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · simp [hd.1.1]
    · rw [cayleyDigraph_adj, hvw]
      exact hd.1.2
    · exact Prod.ext (sub_sub_cancel u d₁) hvw

end CayleyDigraph

/-! ### 4. Cyclotomic Cosets and Cyclotomic Tournaments $CT_q$ -/

section CyclotomicTournament

variable {F : Type*} [Field F] [Fintype F]

/-- An element `g : F` of a finite field `F` is a *primitive element* (`main.tex:63`) if `g ≠ 0`
and `g` generates the multiplicative group `Fˣ`, i.e., `orderOf g = Fintype.card F - 1`. -/
def IsPrimitiveElement (g : F) : Prop :=
  g ≠ 0 ∧ orderOf g = Fintype.card F - 1

lemma isPrimitiveElement_def (g : F) :
    IsPrimitiveElement g = (g ≠ 0 ∧ orderOf g = Fintype.card F - 1) := by
  rfl

@[simp, grind =]
theorem isPrimitiveElement_iff {g : F} :
    IsPrimitiveElement g ↔ g ≠ 0 ∧ orderOf g = Fintype.card F - 1 := by
  rfl

theorem IsPrimitiveElement.ne_zero {g : F} (hg : IsPrimitiveElement g) : g ≠ 0 :=
  hg.1

theorem IsPrimitiveElement.orderOf_eq {g : F} (hg : IsPrimitiveElement g) :
    orderOf g = Fintype.card F - 1 :=
  hg.2

/-- Every finite field `F` admits a primitive element `g : F`. -/
theorem exists_isPrimitiveElement : ∃ g : F, IsPrimitiveElement g := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨(u : F), u.ne_zero, ?_⟩
  have hord_u : orderOf u = Nat.card Fˣ :=
    orderOf_eq_card_of_forall_mem_zpowers hu
  rw [orderOf_units, hord_u, Nat.card_eq_fintype_card, Fintype.card_units]

variable [DecidableEq F]

/-- For a primitive element `g : F`, the power map `k ↦ g ^ k` is a bijection from
`Finset.range (Fintype.card F - 1)` onto `(Finset.univ : Finset F).erase 0`. -/
theorem IsPrimitiveElement.image_pow_range {g : F} (hg : IsPrimitiveElement g) :
    (Finset.range (Fintype.card F - 1)).image (fun k : ℕ ↦ g ^ k) =
      (univ : Finset F).erase 0 := by
  have hsub :
      (Finset.range (Fintype.card F - 1)).image (fun k : ℕ ↦ g ^ k) ⊆
        (univ : Finset F).erase 0 := by
    intro x hx
    rcases mem_image.mp hx with ⟨k, _, rfl⟩
    exact mem_erase.mpr ⟨pow_ne_zero k hg.ne_zero, mem_univ _⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [card_erase_of_mem (mem_univ 0), card_univ, card_image_of_injOn]
  · rw [card_range]
  · intro i hi j hj hij
    rw [coe_range, Set.mem_Iio, ← hg.orderOf_eq] at hi hj
    exact pow_injOn_Iio_orderOf hi hj hij

omit [DecidableEq F] in
/-- Every non-zero element `x ∈ F` can be written as `g ^ k` for some `k < Fintype.card F - 1`. -/
theorem IsPrimitiveElement.exists_pow_eq {g : F} (hg : IsPrimitiveElement g) {x : F}
    (hx : x ≠ 0) : ∃ k < Fintype.card F - 1, g ^ k = x := by
  classical
  have hmem : x ∈ (Finset.range (Fintype.card F - 1)).image (fun k : ℕ ↦ g ^ k) := by
    rw [hg.image_pow_range]
    exact mem_erase.mpr ⟨hx, mem_univ x⟩
  rcases mem_image.mp hmem with ⟨k, hk, rfl⟩
  exact ⟨k, mem_range.mp hk, rfl⟩

variable (F) in
/-- The multiplicative subgroup $C_0^{(e)} = \{y^e \mid y \in \mathbb{F}_q^\times\}$ of index $e$
in $\mathbb{F}_q^\times$ (`main.tex:63`). -/
def cyclotomicSubgroup (e : ℕ) : Finset F :=
  ((univ : Finset F).erase 0).image (fun y : F ↦ y ^ e)

variable (F) in
lemma cyclotomicSubgroup_def (e : ℕ) :
    cyclotomicSubgroup F e = ((univ : Finset F).erase 0).image (fun y : F ↦ y ^ e) := by
  rfl

@[simp, grind =]
theorem mem_cyclotomicSubgroup_iff {e : ℕ} {x : F} :
    x ∈ cyclotomicSubgroup F e ↔ ∃ y : F, y ≠ 0 ∧ y ^ e = x := by
  simp [cyclotomicSubgroup_def]

theorem zero_notMem_cyclotomicSubgroup (e : ℕ) : (0 : F) ∉ cyclotomicSubgroup F e := by
  rw [mem_cyclotomicSubgroup_iff]
  rintro ⟨y, hy, hpow⟩
  exact pow_ne_zero e hy hpow

theorem one_mem_cyclotomicSubgroup (e : ℕ) : (1 : F) ∈ cyclotomicSubgroup F e :=
  mem_cyclotomicSubgroup_iff.mpr ⟨1, one_ne_zero, one_pow e⟩

/-- The `i`-th cyclotomic coset $C_i^{(e)} = g^i C_0^{(e)}$ of index $e$ (`main.tex:203, 253`). -/
def cyclotomicCoset (g : F) (e i : ℕ) : Finset F :=
  (cyclotomicSubgroup F e).image (fun x : F ↦ g ^ i * x)

lemma cyclotomicCoset_def (g : F) (e i : ℕ) :
    cyclotomicCoset g e i = (cyclotomicSubgroup F e).image (fun x : F ↦ g ^ i * x) := by
  rfl

@[simp, grind =]
theorem mem_cyclotomicCoset_iff {g : F} {e i : ℕ} {x : F} :
    x ∈ cyclotomicCoset g e i ↔ ∃ y ∈ cyclotomicSubgroup F e, g ^ i * y = x := by
  simp [cyclotomicCoset_def]

@[simp]
theorem cyclotomicCoset_zero (g : F) (e : ℕ) :
    cyclotomicCoset g e 0 = cyclotomicSubgroup F e := by
  ext x
  simp [cyclotomicCoset_def]

theorem zero_notMem_cyclotomicCoset {g : F} (hg : g ≠ 0) (e i : ℕ) :
    (0 : F) ∉ cyclotomicCoset g e i := by
  rw [mem_cyclotomicCoset_iff]
  rintro ⟨y, hy, hmul⟩
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact pow_ne_zero i hg h1
  · exact zero_notMem_cyclotomicSubgroup e (h2 ▸ hy)

theorem card_cyclotomicCoset {g : F} (hg : g ≠ 0) (e i : ℕ) :
    #(cyclotomicCoset g e i) = #(cyclotomicSubgroup F e) :=
  card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero i hg))

/-- The connection set $D = \bigcup_{i=0}^{2^{\ell-1}-1} C_i^{(2^\ell)}$ of the cyclotomic
tournament $CT_q$ (`main.tex:64-65`). -/
def cyclotomicConnSet (g : F) (l : ℕ) : Finset F :=
  (Finset.range (2 ^ (l - 1))).biUnion (fun i ↦ cyclotomicCoset g (2 ^ l) i)

lemma cyclotomicConnSet_def (g : F) (l : ℕ) :
    cyclotomicConnSet g l =
      (Finset.range (2 ^ (l - 1))).biUnion (fun i ↦ cyclotomicCoset g (2 ^ l) i) := by
  rfl

/-- For $\ell = 2$ (corresponding to $q \equiv 5 \pmod 8$), the connection set of $CT_q$ is
$C_0^{(4)} \cup C_1^{(4)}$ (`main.tex:211, 252`). -/
theorem cyclotomicConnSet_two (g : F) :
    cyclotomicConnSet g 2 = cyclotomicCoset g 4 0 ∪ cyclotomicCoset g 4 1 := by
  have hr : Finset.range (2 ^ (2 - 1)) = {0, 1} := by decide
  rw [cyclotomicConnSet_def, hr]
  ext x
  simp

/-- The cyclotomic tournament $CT_q = \mathrm{Cay}(\mathbb{F}_q^+, D)$ introduced by
Astié-Vidal (`main.tex:64, 212`). -/
def cyclotomicTournament (g : F) (l : ℕ) : Digraph F :=
  cayleyDigraph F (cyclotomicConnSet g l)

lemma cyclotomicTournament_def (g : F) (l : ℕ) :
    cyclotomicTournament g l = cayleyDigraph F (cyclotomicConnSet g l) := by
  rfl

@[simp, grind =]
theorem cyclotomicTournament_adj (g : F) (l : ℕ) (x y : F) :
    (cyclotomicTournament g l).Adj x y ↔ x - y ∈ cyclotomicConnSet g l := by
  simp [cyclotomicTournament_def]

end CyclotomicTournament

end Papers.arxiv_2502_12090
