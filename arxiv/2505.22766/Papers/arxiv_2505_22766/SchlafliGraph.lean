module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula M. S. Fialho, Aldo Procacci, "On the
   independent set polynomial of graphs and claw-free graphs", arXiv:2505.22766 (v2),
   https://arxiv.org/abs/2505.22766. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.FernandezProcacci
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2505_22766.ClawFreeBounds
public import Papers.arxiv_2505_22766.LeakeRyder

import PaperLib.Combinatorics.ErdosHajnal.KleitmanWinston
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Schläfli Graph, Comparative Root Bounds, and Disjoint-Union Counterexample

This module constructs the 27-vertex Schläfli graph `G_sch` via the double-six incidences of the
27 lines on a cubic surface and proves its invariants, exact independence polynomial
`1 + 27 x + 135 x² + 45 x³`, root bracket `-0.048706 < λ₁ < -0.048705`, comparative zero-free
bounds, and the disconnected counterexample `G_sch ⊕g K₂` from Fialho–Procacci
(`arXiv:2505.22766v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_22766

open SimpleGraph

/-! ## Construction of the 27-Vertex Schläfli Graph -/

/-- The 27 vertices of the Schläfli graph (`a₀..a₅`, `b₀..b₅`, and `c_{i,j}` for `i < j`). -/
inductive SchlafliVertex : Type
  | a : Fin 6 → SchlafliVertex
  | b : Fin 6 → SchlafliVertex
  | c : {p : Fin 6 × Fin 6 // p.1 < p.2} → SchlafliVertex
  deriving DecidableEq

/-- Explicit equivalence between `SchlafliVertex` and its 27-element sum presentation. -/
def schlafliVertexEquiv :
    SchlafliVertex ≃ Fin 6 ⊕ Fin 6 ⊕ {p : Fin 6 × Fin 6 // p.1 < p.2} where
  toFun
    | .a i => Sum.inl i
    | .b i => Sum.inr (Sum.inl i)
    | .c p => Sum.inr (Sum.inr p)
  invFun
    | Sum.inl i => .a i
    | Sum.inr (Sum.inl i) => .b i
    | Sum.inr (Sum.inr p) => .c p
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with i | (i | p) <;> rfl

/-- Finite enumeration of the 27 vertices of the Schläfli graph. -/
instance instFintypeSchlafliVertex : Fintype SchlafliVertex :=
  Fintype.ofEquiv _ schlafliVertexEquiv.symm

/-- Nonemptiness of the vertex type `SchlafliVertex`. -/
instance instNonemptySchlafliVertex : Nonempty SchlafliVertex := ⟨.a 0⟩

/-- The Schläfli graph has `27` vertices. -/
theorem card_schlafliVertex : Fintype.card SchlafliVertex = 27 := by
  rw [Fintype.card_congr schlafliVertexEquiv]
  decide

/-- The meeting relation on the 27 lines of a cubic surface (`srg(27, 10, 1, 5)`). -/
def schlafliMeet : SchlafliVertex → SchlafliVertex → Prop
  | .a i, .b j => i ≠ j
  | .b i, .a j => i ≠ j
  | .a i, .c p => i = p.1.1 ∨ i = p.1.2
  | .c p, .a i => i = p.1.1 ∨ i = p.1.2
  | .b i, .c p => i = p.1.1 ∨ i = p.1.2
  | .c p, .b i => i = p.1.1 ∨ i = p.1.2
  | .c p, .c q => p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2
  | _, _ => False

@[simp] theorem schlafliMeet_a_a (i j : Fin 6) : schlafliMeet (.a i) (.a j) ↔ False := by rfl
@[simp] theorem schlafliMeet_b_b (i j : Fin 6) : schlafliMeet (.b i) (.b j) ↔ False := by rfl
@[simp] theorem schlafliMeet_a_b (i j : Fin 6) : schlafliMeet (.a i) (.b j) ↔ i ≠ j := by rfl
@[simp] theorem schlafliMeet_b_a (i j : Fin 6) : schlafliMeet (.b i) (.a j) ↔ i ≠ j := by rfl
@[simp] theorem schlafliMeet_a_c (i : Fin 6) (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) :
    schlafliMeet (.a i) (.c p) ↔ i = p.1.1 ∨ i = p.1.2 := by rfl
@[simp] theorem schlafliMeet_c_a (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) (i : Fin 6) :
    schlafliMeet (.c p) (.a i) ↔ i = p.1.1 ∨ i = p.1.2 := by rfl
@[simp] theorem schlafliMeet_b_c (i : Fin 6) (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) :
    schlafliMeet (.b i) (.c p) ↔ i = p.1.1 ∨ i = p.1.2 := by rfl
@[simp] theorem schlafliMeet_c_b (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) (i : Fin 6) :
    schlafliMeet (.c p) (.b i) ↔ i = p.1.1 ∨ i = p.1.2 := by rfl
@[simp] theorem schlafliMeet_c_c (p q : {p : Fin 6 × Fin 6 // p.1 < p.2}) :
    schlafliMeet (.c p) (.c q) ↔
      p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2 := by rfl

/-- Decidability of the meeting relation `schlafliMeet`. -/
instance instDecidableRelSchlafliMeet : DecidableRel schlafliMeet
  | .a i, .a j => isFalse (schlafliMeet_a_a i j).mp
  | .a i, .b j => decidable_of_iff (i ≠ j) (schlafliMeet_a_b i j).symm
  | .a i, .c p => decidable_of_iff (i = p.1.1 ∨ i = p.1.2) (schlafliMeet_a_c i p).symm
  | .b i, .a j => decidable_of_iff (i ≠ j) (schlafliMeet_b_a i j).symm
  | .b i, .b j => isFalse (schlafliMeet_b_b i j).mp
  | .b i, .c p => decidable_of_iff (i = p.1.1 ∨ i = p.1.2) (schlafliMeet_b_c i p).symm
  | .c p, .a i => decidable_of_iff (i = p.1.1 ∨ i = p.1.2) (schlafliMeet_c_a p i).symm
  | .c p, .b i => decidable_of_iff (i = p.1.1 ∨ i = p.1.2) (schlafliMeet_c_b p i).symm
  | .c p, .c q =>
      decidable_of_iff (p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2)
        (schlafliMeet_c_c p q).symm

/-- The meeting relation on the 27 lines is symmetric. -/
theorem schlafliMeet_symm {u v : SchlafliVertex} (h : schlafliMeet u v) : schlafliMeet v u := by
  cases u <;> cases v <;> simp only [schlafliMeet_a_a, schlafliMeet_b_b, schlafliMeet_a_b,
    schlafliMeet_b_a, schlafliMeet_a_c, schlafliMeet_c_a, schlafliMeet_b_c, schlafliMeet_c_b,
    schlafliMeet_c_c] at h ⊢ <;> tauto

/-- The meeting relation on the 27 lines is irreflexive. -/
theorem schlafliMeet_irrefl (v : SchlafliVertex) : ¬ schlafliMeet v v := by
  cases v <;> simp

/-- The 27-vertex Schläfli graph `G_sch`: distinct vertices are adjacent iff they do not meet. -/
def schlafliGraph : SimpleGraph SchlafliVertex where
  Adj u v := u ≠ v ∧ ¬ schlafliMeet u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hm ↦ h.2 (schlafliMeet_symm hm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `schlafliGraph`. -/
@[simp]
theorem schlafliGraph_adj_iff (u v : SchlafliVertex) :
    schlafliGraph.Adj u v ↔ u ≠ v ∧ ¬ schlafliMeet u v := by rfl

/-- Decidability of adjacency in `schlafliGraph`. -/
instance instDecidableRelSchlafliGraphAdj : DecidableRel schlafliGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ¬ schlafliMeet u v) (schlafliGraph_adj_iff u v).symm

/-- Two vertices meet iff they are distinct and nonadjacent in `schlafliGraph`. -/
theorem schlafliMeet_iff_ne_and_not_adj (u v : SchlafliVertex) :
    schlafliMeet u v ↔ u ≠ v ∧ ¬ schlafliGraph.Adj u v := by
  rw [schlafliGraph_adj_iff]
  exact ⟨fun h ↦ ⟨fun heq ↦ schlafliMeet_irrefl u (heq ▸ h), fun ha ↦ ha.2 h⟩,
    fun ⟨hne, hna⟩ ↦ by by_contra hnm; exact hna ⟨hne, hnm⟩⟩

/-! ### Pair Sets and Computable 27-Element Enumeration -/

private def pairSet (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) : Finset (Fin 6) := {p.1.1, p.1.2}

private lemma pairSet_injective : Function.Injective pairSet := fun p q h ↦ by
  have hmem : ∀ x : Fin 6, (x = p.1.1 ∨ x = p.1.2) ↔ (x = q.1.1 ∨ x = q.1.2) := fun x ↦ by
    simpa [pairSet] using congrArg (x ∈ ·) h
  have hp1 := (hmem p.1.1).mp (Or.inl rfl)
  have hp2 := (hmem p.1.2).mp (Or.inr rfl)
  have hq1 := (hmem q.1.1).mpr (Or.inl rfl)
  have := p.2; have := q.2
  exact Subtype.ext (Prod.ext (by rcases hp1 with _ | _ <;> rcases hq1 with _ | _ <;> omega)
    (by rcases hp1 with _ | _ <;> rcases hp2 with _ | _ <;> omega))

private lemma schlafliMeet_c_c_iff_disjoint (p q : {p : Fin 6 × Fin 6 // p.1 < p.2}) :
    schlafliMeet (.c p) (.c q) ↔ Disjoint (pairSet p) (pairSet q) := by
  simp only [schlafliMeet_c_c, pairSet, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  tauto

private def pairs6 : List {p : Fin 6 × Fin 6 // p.1 < p.2} :=
  (List.finRange 6).flatMap fun i ↦ (List.finRange 6).filterMap fun j ↦
    if h : i < j then some ⟨(i, j), h⟩ else none

private def allSchlafli : List SchlafliVertex :=
  (List.finRange 6).map .a ++ (List.finRange 6).map .b ++ pairs6.map .c

private def meetB : SchlafliVertex → SchlafliVertex → Bool
  | .a i, .b j => i != j
  | .b i, .a j => i != j
  | .a i, .c p => i == p.1.1 || i == p.1.2
  | .c p, .a i => i == p.1.1 || i == p.1.2
  | .b i, .c p => i == p.1.1 || i == p.1.2
  | .c p, .b i => i == p.1.1 || i == p.1.2
  | .c p, .c q => p.1.1 != q.1.1 && p.1.1 != q.1.2 && p.1.2 != q.1.1 && p.1.2 != q.1.2
  | _, _ => false

private def adjB (u v : SchlafliVertex) : Bool := (u != v) && !meetB u v

private lemma schlafliMeet_iff_meetB (u v : SchlafliVertex) :
    schlafliMeet u v ↔ meetB u v = true := by
  cases u <;> cases v <;> simp [schlafliMeet, meetB, and_assoc]

private lemma schlafliGraph_adj_iff_adjB (u v : SchlafliVertex) :
    schlafliGraph.Adj u v ↔ adjB u v = true := by
  rw [schlafliGraph_adj_iff, schlafliMeet_iff_meetB]; simp [adjB]

private lemma mem_allSchlafli (v : SchlafliVertex) : v ∈ allSchlafli := by
  cases v with
  | a i =>
    exact List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)))
  | b i =>
    exact List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))
  | c p =>
    refine List.mem_append_right _ (List.mem_map_of_mem ?_)
    rw [pairs6, List.mem_flatMap]
    exact ⟨p.1.1, List.mem_finRange _, List.mem_filterMap.mpr
      ⟨p.1.2, List.mem_finRange _, by simp [p.2]⟩⟩

private lemma allSchlafli_length : allSchlafli.length = 27 := by decide

private lemma allSchlafli_nodup : allSchlafli.Nodup := by
  have huniv : allSchlafli.toFinset = Finset.univ := Finset.ext fun v ↦ by simp [mem_allSchlafli v]
  have hlen : allSchlafli.dedup.length = allSchlafli.length := by
    rw [← List.card_toFinset, huniv, Finset.card_univ, card_schlafliVertex, allSchlafli_length]
  exact (allSchlafli.dedup_sublist.eq_of_length hlen) ▸ allSchlafli.nodup_dedup

private def vertAt (i : Fin 27) : SchlafliVertex :=
  allSchlafli[i.1]'(by rw [allSchlafli_length]; exact i.2)

private lemma exists_vertAt (u : SchlafliVertex) : ∃ i : Fin 27, vertAt i = u := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (mem_allSchlafli u)
  exact ⟨⟨k, allSchlafli_length ▸ hk⟩, rfl⟩

private lemma card_filter_eq_allSchlafli (p : SchlafliVertex → Bool) :
    (Finset.univ.filter fun v : SchlafliVertex ↦ p v = true).card =
      (allSchlafli.filter p).length := by
  have huniv : (Finset.univ : Finset SchlafliVertex) = allSchlafli.toFinset :=
    Finset.ext fun v ↦ by simp [mem_allSchlafli v]
  rw [huniv, ← List.toFinset_filter, List.toFinset_card_of_nodup (allSchlafli_nodup.filter p)]

/-! ## Automorphisms and Vertex-Transitivity -/

private def mkPair (i j : Fin 6) (h : i ≠ j) : {p : Fin 6 × Fin 6 // p.1 < p.2} :=
  if hij : i < j then ⟨(i, j), hij⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) h.symm⟩

private lemma pairSet_mkPair (i j : Fin 6) (h : i ≠ j) : pairSet (mkPair i j h) = {i, j} := by
  unfold mkPair pairSet; split_ifs
  · rfl
  · exact Finset.pair_comm j i

private def schlafliPermFun (σ : Equiv.Perm (Fin 6)) : SchlafliVertex → SchlafliVertex
  | .a i => .a (σ i)
  | .b i => .b (σ i)
  | .c p => .c (mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne))

private lemma pairSet_perm (σ : Equiv.Perm (Fin 6)) (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) :
    pairSet (mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne)) = (pairSet p).image σ := by
  rw [pairSet_mkPair, pairSet, Finset.image_insert, Finset.image_singleton]

private lemma schlafliPermFun_inv (σ : Equiv.Perm (Fin 6)) (v : SchlafliVertex) :
    schlafliPermFun σ⁻¹ (schlafliPermFun σ v) = v := by
  cases v with
  | a _ | b _ => simp [schlafliPermFun]
  | c p =>
    simp only [schlafliPermFun, SchlafliVertex.c.injEq]
    exact pairSet_injective (by rw [pairSet_perm, pairSet_perm, Finset.image_image]; ext x; simp)

private lemma schlafliMeet_perm (σ : Equiv.Perm (Fin 6)) (u v : SchlafliVertex) :
    schlafliMeet (schlafliPermFun σ u) (schlafliPermFun σ v) ↔ schlafliMeet u v := by
  have hc : ∀ (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) (i : Fin 6),
      σ i ∈ pairSet (mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne)) ↔ i ∈ pairSet p :=
    fun p i ↦ by simp [pairSet_perm, σ.injective.eq_iff]
  have hm : ∀ (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) (i : Fin 6),
      (i = p.1.1 ∨ i = p.1.2) ↔ i ∈ pairSet p := fun p i ↦ by simp [pairSet]
  cases u <;> cases v
  case c.c p q =>
    simp only [schlafliPermFun, schlafliMeet_c_c_iff_disjoint, pairSet_perm,
      Finset.disjoint_left, Finset.mem_image]
    exact ⟨fun h x hxp hxq ↦ h (a := σ x) ⟨x, hxp, rfl⟩ ⟨x, hxq, rfl⟩,
      fun h _ ⟨x, hxp, hxy⟩ ⟨y, hyq, hyx⟩ ↦ h hxp (σ.injective (hyx.trans hxy.symm) ▸ hyq)⟩
  all_goals simp only [schlafliPermFun, schlafliMeet_a_a, schlafliMeet_b_b, schlafliMeet_a_b,
    schlafliMeet_b_a, schlafliMeet_a_c, schlafliMeet_b_c, schlafliMeet_c_a, schlafliMeet_c_b,
    σ.injective.ne_iff, hm, hc]

/-- Automorphism of `schlafliGraph` induced by a permutation `σ` of `Fin 6`. -/
def schlafliPerm (σ : Equiv.Perm (Fin 6)) : schlafliGraph ≃g schlafliGraph where
  toFun := schlafliPermFun σ
  invFun := schlafliPermFun σ⁻¹
  left_inv := schlafliPermFun_inv σ
  right_inv v := by have h := schlafliPermFun_inv σ⁻¹ v; rwa [inv_inv] at h
  map_rel_iff' {u v} := by
    change schlafliGraph.Adj (schlafliPermFun σ u) (schlafliPermFun σ v) ↔ schlafliGraph.Adj u v
    rw [schlafliGraph_adj_iff, schlafliGraph_adj_iff, schlafliMeet_perm,
      (Function.LeftInverse.injective (schlafliPermFun_inv σ)).ne_iff]

@[simp] theorem schlafliPerm_apply_a (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    schlafliPerm σ (.a i) = .a (σ i) := by rfl
@[simp] theorem schlafliPerm_apply_b (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    schlafliPerm σ (.b i) = .b (σ i) := by rfl

private def swapABFun : SchlafliVertex → SchlafliVertex
  | .a i => .b i
  | .b i => .a i
  | .c p => .c p

/-- Automorphism of `schlafliGraph` swapping the two halves `aᵢ ↔ bᵢ` of the double six. -/
def schlafliSwapAB : schlafliGraph ≃g schlafliGraph where
  toFun := swapABFun
  invFun := swapABFun
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl
  map_rel_iff' {u v} := by
    change schlafliGraph.Adj (swapABFun u) (swapABFun v) ↔ schlafliGraph.Adj u v
    cases u <;> cases v <;> simp [swapABFun]

@[simp] theorem schlafliSwapAB_apply_a (i : Fin 6) : schlafliSwapAB (.a i) = .b i := by rfl
@[simp] theorem schlafliSwapAB_apply_b (i : Fin 6) : schlafliSwapAB (.b i) = .a i := by rfl
@[simp] theorem schlafliSwapAB_apply_c (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) :
    schlafliSwapAB (.c p) = .c p := by rfl

private def doubleSixInvFun : SchlafliVertex → SchlafliVertex
  | .a 0 => .c ⟨(1, 2), by decide⟩
  | .a 1 => .c ⟨(0, 2), by decide⟩
  | .a 2 => .c ⟨(0, 1), by decide⟩
  | .b 3 => .c ⟨(4, 5), by decide⟩
  | .b 4 => .c ⟨(3, 5), by decide⟩
  | .b 5 => .c ⟨(3, 4), by decide⟩
  | .c ⟨(1, 2), _⟩ => .a 0
  | .c ⟨(0, 2), _⟩ => .a 1
  | .c ⟨(0, 1), _⟩ => .a 2
  | .c ⟨(4, 5), _⟩ => .b 3
  | .c ⟨(3, 5), _⟩ => .b 4
  | .c ⟨(3, 4), _⟩ => .b 5
  | v => v

private lemma doubleSixInvFun_involutive : Function.Involutive doubleSixInvFun := fun v ↦ by
  have hall :
      (allSchlafli.all fun w ↦ decide (doubleSixInvFun (doubleSixInvFun w) = w)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall v (mem_allSchlafli v))

private lemma schlafliMeet_doubleSixInvFun (u v : SchlafliVertex) :
    schlafliMeet (doubleSixInvFun u) (doubleSixInvFun v) ↔ schlafliMeet u v := by
  rw [schlafliMeet_iff_meetB, schlafliMeet_iff_meetB]
  suffices h : meetB (doubleSixInvFun u) (doubleSixInvFun v) = meetB u v by rw [h]
  obtain ⟨i, rfl⟩ := exists_vertAt u
  have hall : (allSchlafli.all fun w ↦
      meetB (doubleSixInvFun (vertAt i)) (doubleSixInvFun w) == meetB (vertAt i) w) = true := by
    fin_cases i <;> decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hall v (mem_allSchlafli v))

/-- The Cremona involution on `schlafliGraph` exchanging `{a₀, a₁, a₂}` with
`{c₁₂, c₀₂, c₀₁}` and `{b₃, b₄, b₅}` with `{c₄₅, c₃₅, c₃₄}`. -/
def schlafliDoubleSixInv : schlafliGraph ≃g schlafliGraph where
  toFun := doubleSixInvFun
  invFun := doubleSixInvFun
  left_inv := doubleSixInvFun_involutive
  right_inv := doubleSixInvFun_involutive
  map_rel_iff' {u v} := by
    change schlafliGraph.Adj (doubleSixInvFun u) (doubleSixInvFun v) ↔ schlafliGraph.Adj u v
    rw [schlafliGraph_adj_iff, schlafliGraph_adj_iff, schlafliMeet_doubleSixInvFun,
      doubleSixInvFun_involutive.injective.ne_iff]

@[simp] theorem schlafliDoubleSixInv_apply_a_zero :
    schlafliDoubleSixInv (.a 0) = .c ⟨(1, 2), by decide⟩ := by rfl

/-- The Schläfli graph is vertex-transitive: every vertex is the image of `a 0` under an
automorphism of `schlafliGraph`. -/
theorem schlafliGraph_vertexTransitive (v : SchlafliVertex) :
    ∃ e : schlafliGraph ≃g schlafliGraph, e (.a 0) = v := by
  cases v with
  | a i => exact ⟨schlafliPerm (Equiv.swap 0 i), by simp⟩
  | b i => exact ⟨schlafliSwapAB.trans (schlafliPerm (Equiv.swap 0 i)), by simp⟩
  | c p =>
    rcases p with ⟨⟨i, j⟩, hij⟩
    let σ₁ : Equiv.Perm (Fin 6) := Equiv.swap 1 i
    let k : Fin 6 := σ₁⁻¹ j
    let σ : Equiv.Perm (Fin 6) := σ₁ * Equiv.swap 2 k
    have hk1 : k ≠ 1 := fun h ↦
      hij.ne ((by simpa [k] using congrArg σ₁ h : j = σ₁ 1).trans (Equiv.swap_apply_left 1 i)).symm
    have hσ1 : σ 1 = i := by
      change σ₁ (Equiv.swap 2 k 1) = i
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) hk1.symm, Equiv.swap_apply_left]
    have hσ2 : σ 2 = j := by
      change σ₁ (Equiv.swap 2 k 2) = j
      rw [Equiv.swap_apply_left]; exact Equiv.apply_symm_apply σ₁ j
    refine ⟨schlafliDoubleSixInv.trans (schlafliPerm σ), ?_⟩
    change schlafliPermFun σ (.c ⟨(1, 2), by decide⟩) = .c ⟨(i, j), hij⟩
    simp only [schlafliPermFun, SchlafliVertex.c.injEq]
    exact pairSet_injective (by rw [pairSet_mkPair, hσ1, hσ2]; rfl)

/-! ## Regularity, Degrees, and Connectedness -/

private lemma schlafliGraph_degree_a0 : schlafliGraph.degree (.a 0) = 16 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : schlafliGraph.neighborFinset (.a 0) =
      Finset.univ.filter fun v : SchlafliVertex ↦ adjB (.a 0) v = true := by
    ext v; rw [SimpleGraph.mem_neighborFinset, schlafliGraph_adj_iff_adjB, Finset.mem_filter]; simp
  rw [heq, card_filter_eq_allSchlafli]; decide

/-- Every vertex of the Schläfli graph has degree `16`. -/
theorem schlafliGraph_degree (v : SchlafliVertex) : schlafliGraph.degree v = 16 := by
  obtain ⟨e, rfl⟩ := schlafliGraph_vertexTransitive v
  rw [e.degree_eq (.a 0), schlafliGraph_degree_a0]

/-- The Schläfli graph is `16`-regular. -/
theorem schlafliGraph_isRegularOfDegree : schlafliGraph.IsRegularOfDegree 16 :=
  schlafliGraph_degree

/-- The maximum degree of the Schläfli graph is `16`. -/
theorem schlafliGraph_maxDegree : schlafliGraph.maxDegree = 16 :=
  schlafliGraph_isRegularOfDegree.maxDegree_eq

/-- The minimum degree of the Schläfli graph is `16`. -/
theorem schlafliGraph_minDegree : schlafliGraph.minDegree = 16 :=
  schlafliGraph_isRegularOfDegree.minDegree_eq

/-- The Schläfli graph is connected (in fact of diameter `2`). -/
theorem schlafliGraph_connected : schlafliGraph.Connected := by
  have hreach : ∀ v : SchlafliVertex, schlafliGraph.Reachable (.a 0) v := fun v ↦ by
    cases v with
    | a i =>
      by_cases hi : i = 0
      · subst hi; exact Reachable.refl _
      · exact Adj.reachable ⟨by simp [Ne.symm hi], by simp⟩
    | b i =>
      by_cases hi : i = 0
      · subst hi; exact Adj.reachable ⟨by simp, by simp⟩
      · exact (Adj.reachable ⟨by simp [Ne.symm hi], by simp⟩ :
          schlafliGraph.Reachable (.a 0) (.a i)).trans (Adj.reachable ⟨by simp, by simp⟩)
    | c p =>
      rcases p with ⟨⟨i, j⟩, hij⟩
      by_cases hi : i = 0
      · subst hi
        let k : Fin 6 := if j = 1 then 2 else 1
        have hk0 : k ≠ 0 := by simp only [k]; split_ifs <;> decide
        have hkj : k ≠ j := by
          simp only [k]; split_ifs with h1
          · subst h1; decide
          · exact Ne.symm h1
        exact (Adj.reachable ⟨by simp [Ne.symm hk0], by simp⟩ :
          schlafliGraph.Reachable (.a 0) (.a k)).trans
            (Adj.reachable ⟨by simp, by simp [hk0, hkj]⟩)
      · have hj : j ≠ 0 := fun h ↦ Fin.not_lt_zero i (h ▸ hij)
        exact Adj.reachable ⟨by simp, by simp [Ne.symm hi, Ne.symm hj]⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-! ## Complement Triangles, Claw-Freeness, and Exact Independence Polynomial -/

private lemma schlafliMeet_a0_cases {u : SchlafliVertex} (hu : schlafliMeet (.a 0) u) :
    (∃ i : Fin 6, 0 < i ∧ u = .b i) ∨
      (∃ (i : Fin 6) (hi : 0 < i), u = .c ⟨(0, i), hi⟩) := by
  cases u with
  | a _ => exact False.elim hu
  | b i => exact Or.inl ⟨i, Fin.pos_of_ne_zero (Ne.symm hu), rfl⟩
  | c p =>
    rcases p with ⟨⟨j, k⟩, hjk⟩
    rcases hu with rfl | h0k
    · exact Or.inr ⟨k, hjk, rfl⟩
    · exact False.elim (Fin.not_lt_zero j (h0k ▸ hjk))

private lemma schlafliMeet_a0_triangle {u v : SchlafliVertex}
    (hu : schlafliMeet (.a 0) u) (hv : schlafliMeet (.a 0) v) (huv : schlafliMeet u v) :
    ∃ (i : Fin 6) (hi : 0 < i),
      (u = .b i ∧ v = .c ⟨(0, i), hi⟩) ∨ (u = .c ⟨(0, i), hi⟩ ∧ v = .b i) := by
  rcases schlafliMeet_a0_cases hu with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
    rcases schlafliMeet_a0_cases hv with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact False.elim huv
  · rcases huv with h0 | hij
    · exact False.elim (hi.ne' h0)
    · subst hij; exact ⟨i, hj, Or.inl ⟨rfl, rfl⟩⟩
  · rcases huv with h0 | hji
    · exact False.elim (hj.ne' h0)
    · subst hji; exact ⟨j, hi, Or.inr ⟨rfl, rfl⟩⟩
  · exact False.elim (huv.1 rfl)

private lemma not_all_adj_a0_triangle {i : Fin 6} (hi : 0 < i) (v : SchlafliVertex)
    (h1 : schlafliGraph.Adj v (.a 0)) (h2 : schlafliGraph.Adj v (.b i))
    (h3 : schlafliGraph.Adj v (.c ⟨(0, i), hi⟩)) : False := by
  cases v with
  | a j =>
    have hji : j = i := by by_contra hne; exact h2.2 hne
    subst hji; exact h3.2 (Or.inr rfl)
  | b j =>
    have hj0 : j = 0 := by by_contra hne; exact h1.2 hne
    subst hj0; exact h3.2 (Or.inl rfl)
  | c p =>
    rcases p with ⟨⟨j, k⟩, _⟩
    exact h3.2 ⟨fun h ↦ h1.2 (Or.inl h.symm), fun h ↦ h2.2 (Or.inl h.symm),
      fun h ↦ h1.2 (Or.inr h.symm), fun h ↦ h2.2 (Or.inr h.symm)⟩

/-- The Schläfli graph is claw-free (`K_{1,3}`-free). -/
theorem schlafliGraph_isClawFree : schlafliGraph.IsClawFree := by
  rw [SimpleGraph.isClawFree_iff]
  intro v t ht h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3.2
  obtain ⟨e, he⟩ := schlafliGraph_vertexTransitive x
  let f : schlafliGraph ≃g schlafliGraph := e.symm
  have hfx : f x = .a 0 := by rw [← he]; exact e.symm_apply_apply (.a 0)
  have hm : ∀ a b, a ∈ ({x, y, z} : Finset SchlafliVertex) →
      b ∈ ({x, y, z} : Finset SchlafliVertex) → a ≠ b → schlafliMeet (f a) (f b) :=
    fun a b ha hb hab ↦ (schlafliMeet_iff_ne_and_not_adj _ _).mpr
      ⟨f.injective.ne hab, fun hadj ↦ h3.1 ha hb hab (f.map_rel_iff.mp hadj)⟩
  obtain ⟨i, hi, hpair⟩ := schlafliMeet_a0_triangle
    (hfx ▸ hm x y (by simp) (by simp) hxy) (hfx ▸ hm x z (by simp) (by simp) hxz)
    (hm y z (by simp) (by simp) hyz)
  have hvx : schlafliGraph.Adj (f v) (.a 0) := hfx ▸ f.map_rel_iff.mpr (ht (by simp))
  have hvy : schlafliGraph.Adj (f v) (f y) := f.map_rel_iff.mpr (ht (by simp))
  have hvz : schlafliGraph.Adj (f v) (f z) := f.map_rel_iff.mpr (ht (by simp))
  rcases hpair with ⟨hy, hz⟩ | ⟨hy, hz⟩
  · exact not_all_adj_a0_triangle hi (f v) hvx (hy ▸ hvy) (hz ▸ hvz)
  · exact not_all_adj_a0_triangle hi (f v) hvx (hz ▸ hvz) (hy ▸ hvy)

/-- Every independent set of the Schläfli graph has size at most `3`. -/
theorem schlafliGraph_card_le_three_of_isIndepSet {I : Finset SchlafliVertex}
    (hI : schlafliGraph.IsIndepSet (I : Set SchlafliVertex)) : I.card ≤ 3 := by
  by_contra hgt; push Not at hgt
  obtain ⟨t, htI, ht4⟩ := Finset.exists_subset_card_eq hgt
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  obtain ⟨e, he⟩ := schlafliGraph_vertexTransitive x
  let f : schlafliGraph ≃g schlafliGraph := e.symm
  let t' : Finset SchlafliVertex := t.map f.toEquiv.toEmbedding
  have ha0 : .a 0 ∈ t' := Finset.mem_map.mpr ⟨x, hx, by rw [← he]; exact e.symm_apply_apply _⟩
  obtain ⟨u, v, w, huv, huw, hvw, herase⟩ :=
    Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem ha0, Finset.card_map, ht4])
  have hmem : ∀ y ∈ ({u, v, w} : Finset SchlafliVertex), y ∈ t' ∧ y ≠ .a 0 := fun y hy ↦ by
    rw [← herase] at hy; exact ⟨Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩
  have hmeet : ∀ a ∈ t', ∀ b ∈ t', a ≠ b → schlafliMeet a b := fun a ha b hb hab ↦ by
    rw [Finset.mem_map] at ha hb
    rcases ha with ⟨a₀, ha₀, rfl⟩; rcases hb with ⟨b₀, hb₀, rfl⟩
    exact (schlafliMeet_iff_ne_and_not_adj _ _).mpr ⟨hab, fun hadj ↦
      hI (htI ha₀) (htI hb₀) (fun h ↦ hab (by simp [h])) (f.map_rel_iff.mp hadj)⟩
  have hu := hmem u (by simp); have hv := hmem v (by simp); have hw := hmem w (by simp)
  obtain ⟨i, _, hp1⟩ := schlafliMeet_a0_triangle
    (hmeet _ ha0 u hu.1 hu.2.symm) (hmeet _ ha0 v hv.1 hv.2.symm) (hmeet u hu.1 v hv.1 huv)
  obtain ⟨j, _, hp2⟩ := schlafliMeet_a0_triangle
    (hmeet _ ha0 u hu.1 hu.2.symm) (hmeet _ ha0 w hw.1 hw.2.symm) (hmeet u hu.1 w hw.1 huw)
  rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    cases h1 <;> exact hvw rfl

private lemma map_isIndepSet_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    H.IsIndepSet ((I.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
  intro x hx y hy hxy hadj
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
  exact hI ha hb (fun h ↦ hxy (by simp [h])) (e.map_rel_iff.mp hadj)

private lemma map_iso_symm_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : Finset W) :
    (T.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = T := by
  rw [Finset.map_map]; convert Finset.map_refl; ext x; exact e.apply_symm_apply x

private lemma card_mul_eq_sum_filter_mem {α : Type*} [DecidableEq α]
    (U : Finset α) (ℱ : Finset (Finset α)) (k : ℕ)
    (hcard : ∀ S ∈ ℱ, S.card = k) (hsub : ∀ S ∈ ℱ, S ⊆ U) :
    k * ℱ.card = ∑ u ∈ U, (ℱ.filter (u ∈ ·)).card := by
  calc k * ℱ.card = ∑ S ∈ ℱ, S.card := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ S ∈ ℱ, ∑ u ∈ U, if u ∈ S then 1 else 0 := Finset.sum_congr rfl fun S hS ↦ by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub S hS)]
        simp
    _ = ∑ u ∈ U, (ℱ.filter (u ∈ ·)).card := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_boole]

private lemma card_pairs_containing (A : Finset SchlafliVertex) {u : SchlafliVertex} (hu : u ∈ A)
    [DecidablePred fun S : Finset SchlafliVertex ↦
      schlafliGraph.IsIndepSet (S : Set SchlafliVertex)] :
    (((A.powersetCard 2).filter
        fun S : Finset SchlafliVertex ↦ schlafliGraph.IsIndepSet (S : Set SchlafliVertex)).filter
      fun S ↦ u ∈ S).card = (A.filter (schlafliMeet u)).card := by
  classical
  symm
  refine Finset.card_bij (fun w _ ↦ ({u, w} : Finset SchlafliVertex)) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hwA, hm⟩ := Finset.mem_filter.mp hw
    obtain ⟨hne, hnadj⟩ := (schlafliMeet_iff_ne_and_not_adj u w).mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hwA⟩,
        Finset.card_pair hne⟩, fun x hx y hy hxy hadj ↦ ?_⟩, by simp⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact hxy rfl | exact hnadj hadj | exact hnadj hadj.symm
  · intro w₁ hw₁ w₂ _ heq
    have hne₁ := ((schlafliMeet_iff_ne_and_not_adj _ _).mp (Finset.mem_filter.mp hw₁).2).1
    exact Finset.mem_singleton.mp
      ((Finset.mem_insert.mp (heq ▸ by simp : w₁ ∈ ({u, w₂} : Finset SchlafliVertex))).resolve_left
        hne₁.symm)
  · intro S hS
    obtain ⟨hSf, huS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSp, hind⟩ := Finset.mem_filter.mp hSf
    obtain ⟨hSA, hcard⟩ := Finset.mem_powersetCard.mp hSp
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    simp only [Finset.mem_insert, Finset.mem_singleton] at huS
    rcases huS with rfl | rfl
    · exact ⟨y, Finset.mem_filter.mpr ⟨hSA (by simp), (schlafliMeet_iff_ne_and_not_adj _ _).mpr
        ⟨hxy, hind (by simp) (by simp) hxy⟩⟩, rfl⟩
    · exact ⟨x, Finset.mem_filter.mpr ⟨hSA (by simp), (schlafliMeet_iff_ne_and_not_adj _ _).mpr
        ⟨hxy.symm, hind (by simp) (by simp) hxy.symm⟩⟩, Finset.pair_comm u x⟩

private lemma schlafliGraph_indepSetCount_eq_card (k : ℕ) :
    schlafliGraph.indepSetCount k =
      (schlafliGraph.indepFinsets.filter fun I : Finset SchlafliVertex ↦ I.card = k).card := by
  classical
  let Sk := schlafliGraph.indepFinsets.filter fun I : Finset SchlafliVertex ↦ I.card = k
  rw [SimpleGraph.indepSetCount_def, Nat.card_eq_fintype_card, ← Fintype.card_coe Sk]
  refine Fintype.card_of_bijective
    (f := fun x : {I : Finset SchlafliVertex // schlafliGraph.IsNIndepSet k I} ↦
      (⟨x.1, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_indepFinsets _ _).mpr x.2.1, x.2.2⟩⟩ : Sk))
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Sk → Finset SchlafliVertex) h), fun ⟨I, hI⟩ ↦
      by rw [Finset.mem_filter, SimpleGraph.mem_indepFinsets] at hI; exact ⟨⟨I, hI.1, hI.2⟩, rfl⟩⟩

private lemma schlafliGraph_mul_indepSetCount_eq (k : ℕ) :
    k * schlafliGraph.indepSetCount k =
      27 * ((schlafliGraph.indepFinsets.filter fun I ↦ I.card = k).filter
        fun I ↦ .a 0 ∈ I).card := by
  classical
  let Sk := schlafliGraph.indepFinsets.filter fun I : Finset SchlafliVertex ↦ I.card = k
  rw [schlafliGraph_indepSetCount_eq_card k, card_mul_eq_sum_filter_mem Finset.univ Sk k
    (fun _ h ↦ (Finset.mem_filter.mp h).2) (fun _ _ ↦ Finset.subset_univ _)]
  have h2 : ∀ v : SchlafliVertex,
      (Sk.filter (v ∈ ·)).card = (Sk.filter (.a 0 ∈ ·)).card := fun v ↦ by
    obtain ⟨e, he⟩ := schlafliGraph_vertexTransitive v; symm
    refine Finset.card_bij (fun I _ ↦ I.map e.toEquiv.toEmbedding) (fun I hI ↦ ?_)
      (fun _ _ _ _ h ↦ Function.LeftInverse.injective (map_iso_symm_map e.symm) h) (fun J hJ ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_indepFinsets] at hI ⊢
      exact ⟨⟨map_isIndepSet_iso e hI.1.1, by rw [Finset.card_map, hI.1.2]⟩,
        Finset.mem_map.mpr ⟨.a 0, hI.2, he⟩⟩
    · rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_indepFinsets] at hJ
      refine ⟨J.map e.symm.toEquiv.toEmbedding, ?_, map_iso_symm_map e J⟩
      rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_indepFinsets]
      exact ⟨⟨map_isIndepSet_iso e.symm hJ.1.1, by rw [Finset.card_map, hJ.1.2]⟩,
        Finset.mem_map.mpr ⟨v, hJ.2, by rw [← he]; exact e.symm_apply_apply (.a 0)⟩⟩
  rw [Finset.sum_congr rfl fun v _ ↦ h2 v, Finset.sum_const, Finset.card_univ,
    card_schlafliVertex, smul_eq_mul]

/-- The Schläfli graph has `27` independent sets of size `1`. -/
theorem schlafliGraph_indepSetCount_one : schlafliGraph.indepSetCount 1 = 27 := by
  classical
  have h := schlafliGraph_mul_indepSetCount_eq 1
  have h1 : ((schlafliGraph.indepFinsets.filter fun I ↦ I.card = 1).filter
      fun I ↦ .a 0 ∈ I) = {{.a 0}} := Finset.ext fun I ↦ by
    rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_indepFinsets, Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, hc⟩, hm⟩ ↦ ?_, by rintro rfl; simp [SimpleGraph.isIndepSet_iff]⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc; rw [Finset.mem_singleton.mp hm]
  rw [h1, Finset.card_singleton] at h; omega

/-- The Schläfli graph has `135` independent sets of size `2`. -/
theorem schlafliGraph_indepSetCount_two : schlafliGraph.indepSetCount 2 = 135 := by
  classical
  have hmul := schlafliGraph_mul_indepSetCount_eq 2
  have heq : (schlafliGraph.indepFinsets.filter fun I ↦ I.card = 2) =
      ((Finset.univ : Finset SchlafliVertex).powersetCard 2).filter
        fun S : Finset SchlafliVertex ↦ schlafliGraph.IsIndepSet (S : Set SchlafliVertex) :=
    Finset.ext fun S ↦ by simp [SimpleGraph.mem_indepFinsets, Finset.mem_powersetCard, and_comm]
  have h10 : ((Finset.univ : Finset SchlafliVertex).filter (schlafliMeet (.a 0))).card = 10 := by
    have hf : (Finset.univ : Finset SchlafliVertex).filter (schlafliMeet (.a 0)) =
        Finset.univ.filter fun w ↦ meetB (.a 0) w = true :=
      Finset.ext fun w ↦ by simp [schlafliMeet_iff_meetB]
    rw [hf, card_filter_eq_allSchlafli]; decide
  rw [heq, card_pairs_containing Finset.univ (Finset.mem_univ _), h10] at hmul; omega

/-- The Schläfli graph has `45` independent sets of size `3`. -/
theorem schlafliGraph_indepSetCount_three : schlafliGraph.indepSetCount 3 = 45 := by
  classical
  have hmul := schlafliGraph_mul_indepSetCount_eq 3
  let T : Finset (Finset SchlafliVertex) := (Finset.univ : Finset {i : Fin 6 // 0 < i}).image
    fun i ↦ ({.a 0, .b i.1, .c ⟨(0, i.1), i.2⟩} : Finset SchlafliVertex)
  have hset : ((schlafliGraph.indepFinsets.filter fun I ↦ I.card = 3).filter
      fun I ↦ .a 0 ∈ I) = T := Finset.ext fun I ↦ by
    rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_indepFinsets, Finset.mem_image]
    constructor
    · rintro ⟨⟨hIind, hI3⟩, ha0I⟩
      obtain ⟨u, w, huw, hpair⟩ :=
        Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem ha0I, hI3])
      have huI := Finset.mem_erase.mp (hpair.symm ▸ Finset.mem_insert_self u {w})
      have hwI := Finset.mem_erase.mp
        (hpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      obtain ⟨i, hi, hcases⟩ := schlafliMeet_a0_triangle
        ((schlafliMeet_iff_ne_and_not_adj _ _).mpr ⟨huI.1.symm, hIind ha0I huI.2 huI.1.symm⟩)
        ((schlafliMeet_iff_ne_and_not_adj _ _).mpr ⟨hwI.1.symm, hIind ha0I hwI.2 hwI.1.symm⟩)
        ((schlafliMeet_iff_ne_and_not_adj _ _).mpr ⟨huw, hIind huI.2 hwI.2 huw⟩)
      refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
      rw [← Finset.insert_erase ha0I, hpair]
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [Finset.pair_comm]
    · rintro ⟨i, _, rfl⟩
      refine ⟨⟨fun x hx y hy hxy hadj ↦ ?_,
        by rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]⟩, by simp⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact hxy rfl | exact hadj.2 i.2.ne | exact hadj.2 i.2.ne'
              | exact hadj.2 (Or.inl rfl) | exact hadj.2 (Or.inr rfl)
  have h5 : T.card = 5 := by
    rw [Finset.card_image_of_injective _ fun i j heq ↦ by
      have hm : SchlafliVertex.b i.1 ∈
          ({.a 0, .b j.1, .c ⟨(0, j.1), j.2⟩} : Finset SchlafliVertex) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        SchlafliVertex.b.injEq, false_or, or_false] at hm
      exact Subtype.ext hm]
    decide
  rw [hset, h5] at hmul; omega

/-- The Schläfli graph has no independent sets of size `k ≥ 4`. -/
theorem schlafliGraph_indepSetCount_eq_zero_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    schlafliGraph.indepSetCount k = 0 := by
  classical
  rw [schlafliGraph_indepSetCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro I hI; rw [Finset.mem_filter, SimpleGraph.mem_indepFinsets] at hI
  have := schlafliGraph_card_le_three_of_isIndepSet hI.1; omega

/-- Exact independence polynomial of the Schläfli graph:
`Z_{G_sch}(x) = 1 + 27 x + 135 x² + 45 x³`. -/
theorem schlafliGraph_independencePolynomial :
    schlafliGraph.independencePolynomial =
      1 + 27 * Polynomial.X + 135 * Polynomial.X ^ 2 + 45 * Polynomial.X ^ 3 := by
  rw [SimpleGraph.independencePolynomial_eq_sum_indepSetCount, card_schlafliVertex,
    ← Finset.sum_subset (by decide : ({0, 1, 2, 3} : Finset ℕ) ⊆ Finset.range 28)]
  · simp [Finset.sum_insert, schlafliGraph.indepSetCount_zero, schlafliGraph_indepSetCount_one,
      schlafliGraph_indepSetCount_two, schlafliGraph_indepSetCount_three]
    ring
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [schlafliGraph_indepSetCount_eq_zero_of_four_le (by omega)]; simp

/-! ## Neighborhood Independent Pairs and Fernández–Procacci Sum -/

private lemma Iso.indepPairCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    indepPairCount G v = indepPairCount H (e v) := by
  classical
  rw [indepPairCount_def, indepPairCount_def]
  refine Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding) (fun S hS ↦ ?_)
    (fun _ _ _ _ h ↦ Function.LeftInverse.injective (map_iso_symm_map e.symm) h) (fun T hT ↦ ?_)
  · obtain ⟨hsub, hcard, hind⟩ := (mem_neighborIndepPairs G v S).mp hS
    refine (mem_neighborIndepPairs H (e v) _).mpr ⟨fun w hw ↦ ?_,
      by rw [Finset.card_map, hcard], map_isIndepSet_iso e hind⟩
    rw [Finset.mem_coe, Finset.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩; exact e.map_rel_iff.mpr (hsub hu)
  · obtain ⟨hsub, hcard, hind⟩ := (mem_neighborIndepPairs H (e v) T).mp hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, (mem_neighborIndepPairs G v _).mpr ⟨fun u hu ↦ ?_,
      by rw [Finset.card_map, hcard], map_isIndepSet_iso e.symm hind⟩, map_iso_symm_map e T⟩
    rw [Finset.mem_coe, Finset.mem_map] at hu
    rcases hu with ⟨w, hw, rfl⟩; simpa using e.symm.map_rel_iff.mpr (hsub hw)

private lemma schlafliGraph_neighbor_meet_card (u : SchlafliVertex)
    (hu : u ∈ schlafliGraph.neighborFinset (.a 0)) :
    ((schlafliGraph.neighborFinset (.a 0)).filter (schlafliMeet u)).card = 5 := by
  have heq : (schlafliGraph.neighborFinset (.a 0)).filter (schlafliMeet u) =
      Finset.univ.filter fun w : SchlafliVertex ↦ (adjB (.a 0) w && meetB u w) = true := by
    ext w
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, schlafliGraph_adj_iff_adjB,
      schlafliMeet_iff_meetB, Finset.mem_filter, Bool.and_eq_true]; simp
  rw [heq, card_filter_eq_allSchlafli]
  have hadj : adjB (.a 0) u = true :=
    (schlafliGraph_adj_iff_adjB (.a 0) u).mp ((schlafliGraph.mem_neighborFinset _ _).mp hu)
  obtain ⟨i, rfl⟩ := exists_vertAt u
  revert hadj; fin_cases i <;> decide

private lemma schlafliGraph_indepPairCount_a0 :
    indepPairCount schlafliGraph (.a 0) = 40 := by
  classical
  let N := schlafliGraph.neighborFinset (.a 0)
  let P := neighborIndepPairs schlafliGraph (.a 0)
  have hsum : 2 * indepPairCount schlafliGraph (.a 0) = 80 := by
    rw [indepPairCount_def, card_mul_eq_sum_filter_mem N P 2
      (fun S hS ↦ ((mem_neighborIndepPairs _ _ S).mp hS).2.1)
      (fun S hS u hu ↦ (schlafliGraph.mem_neighborFinset _ _).mpr
        (((mem_neighborIndepPairs _ _ S).mp hS).1 hu))]
    calc ∑ u ∈ N, (P.filter (u ∈ ·)).card
        = ∑ u ∈ N, (N.filter (schlafliMeet u)).card := Finset.sum_congr rfl fun u hu ↦ by
            dsimp only [P]; rw [neighborIndepPairs_def, card_pairs_containing N hu]
      _ = ∑ _u ∈ N, 5 := Finset.sum_congr rfl fun u hu ↦ schlafliGraph_neighbor_meet_card u hu
      _ = 80 := by
            rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
              schlafliGraph_degree_a0]
  omega

/-- Every vertex of the Schläfli graph has `s_v = 40` independent pairs in its open neighborhood. -/
theorem schlafliGraph_indepPairCount (v : SchlafliVertex) :
    indepPairCount schlafliGraph v = 40 := by
  obtain ⟨e, rfl⟩ := schlafliGraph_vertexTransitive v
  rw [← Iso.indepPairCount_eq e (.a 0), schlafliGraph_indepPairCount_a0]

/-- The maximum neighborhood independent-pair count of the Schläfli graph is `Φ = 40`. -/
theorem schlafliGraph_maxNeighborIndepPairs : maxNeighborIndepPairs schlafliGraph = 40 := by
  rw [maxNeighborIndepPairs_def]
  have hfn : indepPairCount schlafliGraph = fun _ ↦ 40 := funext schlafliGraph_indepPairCount
  rw [hfn, Finset.sup_const Finset.univ_nonempty]

/-- Exact constant-weight Fernández–Procacci neighborhood sum on the Schläfli graph:
`φ_v(μ) = 1 + 16 μ + 40 μ²` (note that `1 + 17 μ + 40 μ²` is `μ + φ_v(μ)`). -/
theorem schlafliGraph_fpNeighborhoodSum_eq (v : SchlafliVertex) (μ : ℝ) :
    schlafliGraph.fpNeighborhoodSum (fun _ ↦ μ) v = 1 + 16 * μ + 40 * μ ^ 2 := by
  rw [fpNeighborhoodSum_const_eq_of_isClawFree schlafliGraph_isClawFree μ v,
    schlafliGraph_degree v, schlafliGraph_indepPairCount v]
  norm_num

/-- Exact Fernández–Procacci denominator on the Schläfli graph:
`μ + φ_v(μ) = 1 + 17 μ + 40 μ²`. -/
theorem schlafliGraph_add_fpNeighborhoodSum_eq (v : SchlafliVertex) (μ : ℝ) :
    μ + schlafliGraph.fpNeighborhoodSum (fun _ ↦ μ) v = 1 + 17 * μ + 40 * μ ^ 2 := by
  rw [schlafliGraph_fpNeighborhoodSum_eq]; ring

/-! ## Clique Number and Non-Simpliciality -/

private lemma card_pairwise_intersecting_pairs {S : Finset (Fin 6)}
    {F : Finset (Finset (Fin 6))} (hsub : ∀ e ∈ F, e ⊆ S ∧ e.card = 2)
    (hint : ∀ e₁ ∈ F, ∀ e₂ ∈ F, (e₁ ∩ e₂).Nonempty) :
    F.card ≤ S.card.choose 2 ∧ (4 ≤ S.card → F.card ≤ S.card - 1) := by
  classical
  refine ⟨(Finset.card_le_card fun e he ↦ Finset.mem_powersetCard.mpr (hsub e he)).trans_eq
    (Finset.card_powersetCard 2 S), fun hS4 ↦ ?_⟩
  by_cases hF : F = ∅
  · subst hF; simp
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF
  obtain ⟨x, y, hxy, he₀eq⟩ := Finset.card_eq_two.mp (hsub e₀ he₀).2
  have hstar : ∀ a ∈ S, (∀ e ∈ F, a ∈ e) → F.card ≤ S.card - 1 := fun a ha hall ↦ by
    have hsub' : F ⊆ (S.erase a).image fun b ↦ ({a, b} : Finset (Fin 6)) := fun e he ↦ by
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem (hall e he),
        (hsub e he).2])
      have hb' : b ∈ e.erase a := hb ▸ Finset.mem_singleton_self b
      exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hb').1, (hsub e he).1 (Finset.mem_erase.mp hb').2⟩,
        by rw [← hb, Finset.insert_erase (hall e he)]⟩
    exact (Finset.card_le_card hsub').trans
      (Finset.card_image_le.trans_eq (Finset.card_erase_of_mem ha))
  by_cases hallx : ∀ e ∈ F, x ∈ e
  · exact hstar x ((hsub e₀ he₀).1 (he₀eq ▸ by simp)) hallx
  by_cases hally : ∀ e ∈ F, y ∈ e
  · exact hstar y ((hsub e₀ he₀).1 (he₀eq ▸ by simp)) hally
  push Not at hallx hally
  obtain ⟨e₁, he₁, hx1⟩ := hallx; obtain ⟨e₂, he₂, hy2⟩ := hally
  have hy1 : y ∈ e₁ := by
    obtain ⟨u, hu⟩ := hint e₁ he₁ e₀ he₀
    rw [Finset.mem_inter, he₀eq, Finset.mem_insert, Finset.mem_singleton] at hu
    exact (hu.2.resolve_left fun h ↦ hx1 (h ▸ hu.1)) ▸ hu.1
  have hx2 : x ∈ e₂ := by
    obtain ⟨u, hu⟩ := hint e₂ he₂ e₀ he₀
    rw [Finset.mem_inter, he₀eq, Finset.mem_insert, Finset.mem_singleton] at hu
    exact (hu.2.resolve_right fun h ↦ hy2 (h ▸ hu.1)) ▸ hu.1
  obtain ⟨z, hz⟩ := hint e₁ he₁ e₂ he₂; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
  have hzx : z ≠ x := fun h ↦ hx1 (h ▸ hz1)
  have hzy : z ≠ y := fun h ↦ hy2 (h ▸ hz2)
  have hpair_eq : ∀ {e} {a b : Fin 6}, e ∈ F → a ∈ e → b ∈ e → a ≠ b → e = {a, b} :=
    fun he ha hb hab ↦ (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
      (by rw [(hsub _ he).2, Finset.card_pair hab])).symm
  have he1eq : e₁ = {y, z} := hpair_eq he₁ hy1 hz1 hzy.symm
  have he2eq : e₂ = {x, z} := hpair_eq he₂ hx2 hz2 hzx.symm
  have htri : F ⊆ ({{x, y}, {y, z}, {x, z}} : Finset (Finset (Fin 6))) := fun e he ↦ by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hsub e he).2
    have hmem : ∀ u ∈ ({a, b} : Finset (Fin 6)), u ∈ ({x, y, z} : Finset (Fin 6)) := fun u hu ↦ by
      by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu,
        Finset.card_pair hab])
      have hpair : ({a, b} : Finset (Fin 6)) = {u, v} := by rw [← Finset.insert_erase hu, hv]
      have hit : ∀ {p q : Fin 6}, {p, q} ∈ F → u ≠ p → u ≠ q → v = p ∨ v = q :=
        fun hpq hup huq ↦ by
          obtain ⟨t, ht⟩ := hint _ he _ hpq
          rw [Finset.mem_inter, hpair, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht.1 with rfl | rfl
          · exact absurd ht.2 (by rintro (rfl | rfl) <;> first | exact hup rfl | exact huq rfl)
          · exact ht.2
      have h1 := hit (he₀eq ▸ he₀) hnot.1 hnot.2.1
      have h2 := hit (he1eq ▸ he₁) hnot.2.1 hnot.2.2
      have h3 := hit (he2eq ▸ he₂) hnot.1 hnot.2.2
      rcases h1 with rfl | rfl <;> rcases h2 with h' | h' <;> rcases h3 with h'' | h'' <;>
        first | exact hxy h' | exact hzx.symm h' | exact hxy.symm h'' | exact hzy.symm h''
    have ha := hmem a (by simp); have hb := hmem b (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr rfl) | exact Or.inl (Finset.pair_comm _ _)
            | exact Or.inr (Or.inl (Finset.pair_comm _ _))
            | exact Or.inr (Or.inr (Finset.pair_comm _ _))
  have hle := (Finset.card_le_card htri).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
  simp only [Finset.card_singleton] at hle; omega

private lemma schlafliGraph_card_clique_a0_le_six {K : Finset SchlafliVertex}
    (hK : schlafliGraph.IsClique (K : Set SchlafliVertex)) (ha0 : .a 0 ∈ K) : K.card ≤ 6 := by
  classical
  let pos : Finset (Fin 6) := Finset.univ.erase 0
  let A : Finset (Fin 6) := pos.filter fun i ↦ .a i ∈ K
  let C : Finset {p : Fin 6 × Fin 6 // p.1 < p.2} := Finset.univ.filter fun p ↦ .c p ∈ K
  let B : Finset SchlafliVertex := if .b 0 ∈ K then {.b 0} else ∅
  have hcover : K ⊆ insert (.a 0) (A.image .a ∪ (B ∪ C.image .c)) := fun v hv ↦ by
    cases v with
    | a i =>
      by_cases hi : i = 0
      · subst hi; simp
      · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, A, pos,
          Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact Or.inr (Or.inl ⟨i, ⟨hi, hv⟩, rfl⟩)
    | b i =>
      have hi : i = 0 := by by_contra hne; exact (hK ha0 hv (by simp)).2 (Ne.symm hne)
      subst hi; simp [B, hv]
    | c p =>
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, C,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr ⟨p, hv, rfl⟩))
  have hKcard : K.card ≤ 1 + A.card + B.card + C.card := by
    have := Finset.card_le_card hcover
    have := Finset.card_insert_le (.a 0) (A.image .a ∪ (B ∪ C.image .c))
    have := Finset.card_union_le (A.image .a) (B ∪ C.image .c)
    have := Finset.card_union_le B (C.image .c)
    have := Finset.card_image_le (s := A) (f := SchlafliVertex.a)
    have := Finset.card_image_le (s := C) (f := SchlafliVertex.c)
    omega
  let S : Finset (Fin 6) := pos \ A
  let F : Finset (Finset (Fin 6)) := C.image pairSet
  have hFsub : ∀ e ∈ F, e ⊆ S ∧ e.card = 2 := fun e he ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hpK : .c p ∈ K := (Finset.mem_filter.mp hp).2
    refine ⟨fun x hx ↦ ?_, Finset.card_pair p.2.ne⟩
    have hx' : x = p.1.1 ∨ x = p.1.2 := by simpa [pairSet] using hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨fun hx0 ↦ (hK ha0 hpK (by simp)).2 (hx0 ▸ hx'), Finset.mem_univ _⟩,
      fun hxA ↦ (hK (Finset.mem_filter.mp hxA).2 hpK (by simp)).2 hx'⟩
  have hFint : ∀ e₁ ∈ F, ∀ e₂ ∈ F, (e₁ ∩ e₂).Nonempty := fun e₁ h1 e₂ h2 ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.disjoint_iff_inter_eq_empty,
      ← schlafliMeet_c_c_iff_disjoint]
    by_cases hpq : p = q
    · subst hpq; exact schlafliMeet_irrefl _
    · exact (hK (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 (by simp [hpq])).2
  obtain ⟨hCch, hC4⟩ := card_pairwise_intersecting_pairs hFsub hFint
  rw [Finset.card_image_of_injective C pairSet_injective] at hCch hC4
  have hpos_card : pos.card = 5 := by decide
  have hA_sub : A ⊆ pos := Finset.filter_subset _ _
  have hScard : S.card = 5 - A.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub, hpos_card]
  have hAle5 : A.card ≤ 5 := (Finset.card_le_card hA_sub).trans_eq hpos_card
  by_cases hb0 : .b 0 ∈ K
  · have hA0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      (hK (Finset.mem_filter.mp hi).2 hb0 (by simp)).2
        (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
    have hB1 : B.card = 1 := by simp [B, hb0]
    rw [hA0, Finset.card_empty] at hKcard hScard; have := hC4 (by omega); omega
  · have hB0 : B.card = 0 := by simp [B, hb0]
    by_cases hS4 : 4 ≤ S.card
    · have := hC4 hS4; omega
    · have hS3 : S.card ≤ 3 := by omega
      have hch_le : S.card.choose 2 ≤ S.card := by interval_cases S.card <;> decide
      omega

/-- The clique number of the Schläfli graph is `ω(G_sch) = 6`. -/
theorem schlafliGraph_cliqueNum : schlafliGraph.cliqueNum = 6 := by
  apply le_antisymm
  · obtain ⟨K, hKcl, hKcard⟩ := schlafliGraph.exists_isNClique_cliqueNum
    by_cases hK : K = ∅
    · subst hK; rw [Finset.card_empty] at hKcard; omega
    obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hK
    obtain ⟨e, he⟩ := schlafliGraph_vertexTransitive v₀
    let K' : Finset SchlafliVertex := K.map e.symm.toEquiv.toEmbedding
    have hK'cl : schlafliGraph.IsClique (K' : Set SchlafliVertex) := fun x hx y hy hxy ↦ by
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
      exact e.symm.map_rel_iff.mpr (hKcl ha hb fun h ↦ hxy (by simp [h]))
    have hle := schlafliGraph_card_clique_a0_le_six hK'cl
      (Finset.mem_map.mpr ⟨v₀, hv₀, by rw [← he]; exact e.symm_apply_apply (.a 0)⟩)
    rwa [Finset.card_map, hKcard] at hle
  · have hcl : schlafliGraph.IsClique ((Finset.univ.image SchlafliVertex.a : Finset _) : Set _) :=
      fun x hx y hy hxy ↦ by
        rw [Finset.mem_coe, Finset.mem_image] at hx hy
        rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩; exact ⟨hxy, by simp⟩
    have hle := hcl.card_le_cliqueNum
    rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ SchlafliVertex.a.inj h),
      Finset.card_univ, Fintype.card_fin] at hle

/-- The Schläfli graph contains no simplicial clique: for any vertex `v` of a clique `K`,
`|N(v) \ K| ≥ 16 - 5 = 11 > 6 = ω(G_sch)`, so `N(v) \ K` cannot be a clique. -/
theorem schlafliGraph_not_exists_isSimplicialClique :
    ¬ ∃ K : Finset SchlafliVertex, IsSimplicialClique schlafliGraph K := by
  rintro ⟨K, hK⟩
  obtain ⟨⟨v, hvK⟩, hKcl, hKext⟩ := (isSimplicialClique_iff _ _).mp hK
  have hKcard : K.card ≤ 6 := schlafliGraph_cliqueNum ▸ hKcl.card_le_cliqueNum
  let Nv := schlafliGraph.neighborFinset v
  have hNext_card : (Nv \ K).card ≤ 6 := schlafliGraph_cliqueNum ▸
    ((hKext v hvK).subset fun w hw ↦ by
      rw [Finset.mem_coe, Finset.mem_sdiff] at hw
      exact ⟨(schlafliGraph.mem_neighborFinset v w).mp hw.1, hw.2⟩).card_le_cliqueNum
  have hsub : Nv ⊆ (Nv \ K) ∪ K.erase v := fun w hw ↦ by
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
    by_cases hwK : w ∈ K
    · exact Or.inr ⟨((schlafliGraph.mem_neighborFinset v w).mp hw).ne', hwK⟩
    · exact Or.inl ⟨hw, hwK⟩
  have h16 : 16 ≤ (Nv \ K).card + (K.erase v).card :=
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, schlafliGraph_degree v] : 16 = Nv.card) ▸
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have herase : (K.erase v).card = K.card - 1 := Finset.card_erase_of_mem hvK
  omega

/-- The Schläfli graph is not a simplicial graph. -/
theorem schlafliGraph_not_isSimplicialGraph : ¬ IsSimplicialGraph schlafliGraph := by
  rw [isSimplicialGraph_iff_exists_isSimplicialClique schlafliGraph_connected]
  exact fun ⟨_, h⟩ ↦ schlafliGraph_not_exists_isSimplicialClique h

/-! ## Root Bracket and Comparative Bounds -/

/-- Evaluation formula for the independence polynomial of the Schläfli graph over `ℝ`. -/
theorem aeval_schlafliGraph_independencePolynomial (x : ℝ) :
    Polynomial.aeval x schlafliGraph.independencePolynomial =
      1 + 27 * x + 135 * x ^ 2 + 45 * x ^ 3 := by
  rw [schlafliGraph_independencePolynomial]
  simp only [map_add, map_mul, map_one, map_ofNat, map_pow, Polynomial.aeval_X]

/-- Tight bracket on the smallest (in modulus) negative real root of `Z_{G_sch}`:
`-0.048706 < λ₁(G_sch) < -0.048705`. -/
theorem schlafliGraph_smallestRealIndepRoot_bounds :
    -(0.048706 : ℝ) < schlafliGraph.smallestRealIndepRoot ∧
      schlafliGraph.smallestRealIndepRoot < -(0.048705 : ℝ) := by
  set a : ℝ := -(0.048706 : ℝ); set b : ℝ := -(0.048705 : ℝ)
  have ha_neg : Polynomial.aeval a schlafliGraph.independencePolynomial < 0 := by
    rw [aeval_schlafliGraph_independencePolynomial]; norm_num [a]
  have hb_pos : 0 < Polynomial.aeval b schlafliGraph.independencePolynomial := by
    rw [aeval_schlafliGraph_independencePolynomial]; norm_num [b]
  have hcont :
      Continuous (fun x : ℝ ↦ Polynomial.aeval x schlafliGraph.independencePolynomial) := by
    rw [show (fun x : ℝ ↦ Polynomial.aeval x schlafliGraph.independencePolynomial) =
      fun x : ℝ ↦ 1 + 27 * x + 135 * x ^ 2 + 45 * x ^ 3 from
      funext aeval_schlafliGraph_independencePolynomial]
    fun_prop
  refine ⟨?_, ?_⟩
  · obtain ⟨r, ⟨har, _⟩, hr0⟩ := intermediate_value_Icc (by norm_num [a, b] : a ≤ b)
      hcont.continuousOn ⟨ha_neg.le, hb_pos.le⟩
    exact lt_of_lt_of_le (lt_of_le_of_ne har fun h ↦ by rw [← h] at hr0; linarith)
      (SimpleGraph.le_smallestRealIndepRoot_of_aeval_eq_zero schlafliGraph hr0)
  · by_contra hge; push Not at hge
    set x : ℝ := schlafliGraph.smallestRealIndepRoot; set t : ℝ := x - b
    have ht : 0 ≤ t := sub_nonneg.mpr hge
    have hpoly : 1 + 27 * x + 135 * x ^ 2 + 45 * x ^ 3 =
        (1 + 27 * b + 135 * b ^ 2 + 45 * b ^ 3) + (27 + 270 * b + 135 * b ^ 2) * t +
        (135 + 135 * b) * t ^ 2 + 45 * t ^ 3 := by simp only [t]; ring
    have c0 : 0 < 1 + 27 * b + 135 * b ^ 2 + 45 * b ^ 3 := by norm_num [b]
    have c1 : 0 < 27 + 270 * b + 135 * b ^ 2 := by norm_num [b]
    have c2 : 0 < 135 + 135 * b := by norm_num [b]
    have hpos : 0 < Polynomial.aeval x schlafliGraph.independencePolynomial := by
      rw [aeval_schlafliGraph_independencePolynomial, hpoly]; positivity
    linarith [SimpleGraph.aeval_smallestRealIndepRoot_eq_zero schlafliGraph]

/-- The simplicial bound `-1 / (4 (ω - 1)) = -1/20` fails on the non-simplicial Schläfli graph:
`-1/20 < λ₁(G_sch)`. -/
theorem schlafliGraph_smallestRealIndepRoot_gt_neg_inv_20 :
    -(1 / 20 : ℝ) < schlafliGraph.smallestRealIndepRoot := by
  linarith [schlafliGraph_smallestRealIndepRoot_bounds.1]

/-- Neighborhood-pair smallest-root bound on the Schläfli graph:
`λ₁(G_sch) ≤ -(1 / (17 + 2 √40))`. -/
theorem schlafliGraph_theorem_clawteo_bound :
    schlafliGraph.smallestRealIndepRoot ≤ -(1 / (17 + 2 * Real.sqrt 40)) := by
  have h := clawFree_smallestRealIndepRoot_le schlafliGraph_isClawFree
  rw [schlafliGraph_maxDegree, schlafliGraph_maxNeighborIndepPairs] at h
  norm_num at h; simpa [one_div] using h

/-- Maximum-degree smallest-root bound on the Schläfli graph: `λ₁(G_sch) ≤ -(1 / 33)`. -/
theorem schlafliGraph_corollary_clawcoro_bound :
    schlafliGraph.smallestRealIndepRoot ≤ -(1 / 33 : ℝ) := by
  have h := clawFree_smallestRealIndepRoot_le_inv_two_mul_maxDegree_add_one
    schlafliGraph_isClawFree
  rw [schlafliGraph_maxDegree] at h; norm_num at h; exact h

/-- Connected claw-free Leake–Ryder bound on the Schläfli graph: `λ₁(G_sch) < -(1 / 64)`. -/
theorem schlafliGraph_proposition_proplery_bound :
    schlafliGraph.smallestRealIndepRoot < -(1 / 64 : ℝ) := by
  have h := clawFree_connected_smallestRealIndepRoot_lt schlafliGraph
    schlafliGraph_isClawFree schlafliGraph_connected (by rw [card_schlafliVertex]; omega)
  rw [schlafliGraph_cliqueNum, schlafliGraph_minDegree] at h; norm_num at h; exact h

/-! ## Disconnected Counterexample (`G_sch ⊕g K₂`) -/

/-- Disjoint union of the Schläfli graph and a single edge `K₂`, witnessing why connectedness (or
componentwise simpliciality) is essential in the Leake–Ryder bounds. -/
def schlafliDisjointK2 : SimpleGraph (SchlafliVertex ⊕ Fin 2) :=
  schlafliGraph ⊕g (⊤ : SimpleGraph (Fin 2))

/-- Definitional unfolding of `schlafliDisjointK2`. -/
theorem schlafliDisjointK2_def :
    schlafliDisjointK2 = schlafliGraph ⊕g (⊤ : SimpleGraph (Fin 2)) := by rfl

@[simp]
theorem schlafliDisjointK2_adj_iff (u v : SchlafliVertex ⊕ Fin 2) :
    schlafliDisjointK2.Adj u v ↔
      (schlafliGraph ⊕g (⊤ : SimpleGraph (Fin 2))).Adj u v := by rfl

/-- Decidability of adjacency in the disjoint union `schlafliDisjointK2`. -/
instance instDecidableRelSchlafliDisjointK2Adj : DecidableRel schlafliDisjointK2.Adj :=
  fun u v ↦ match u, v with
  | .inl x, .inl y => decidable_of_iff (schlafliGraph.Adj x y) (by simp)
  | .inr i, .inr j => decidable_of_iff (i ≠ j) (by simp)
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

private lemma not_claw_of_inj_closed {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (hGA : GA.IsClawFree) (f : A → B) (hf : Function.Injective f)
    (hfadj : ∀ a b, GB.Adj (f a) b → ∃ a', b = f a' ∧ GA.Adj a a')
    (hfrel : ∀ a₁ a₂, GA.Adj a₁ a₂ → GB.Adj (f a₁) (f a₂))
    (x : A) (t : Finset B) (ht : (t : Set B) ⊆ GB.neighborSet (f x)) :
    ¬ GB.IsNIndepSet 3 t := by
  classical
  intro h3
  let t' : Finset A := t.preimage f (fun _ _ _ _ h ↦ hf h)
  have himg : t'.image f = t := Finset.ext fun z ↦ by
    rw [Finset.mem_image]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ Finset.mem_preimage.mp hy, fun hz ↦ by
      obtain ⟨y, rfl, _⟩ := hfadj x z (ht hz); exact ⟨y, Finset.mem_preimage.mpr hz, rfl⟩⟩
  refine (SimpleGraph.isClawFree_iff GA).mp hGA x t'
    (fun y hy ↦ by obtain ⟨y', hy', h⟩ := hfadj x (f y) (ht (Finset.mem_preimage.mp hy))
                   exact hf hy' ▸ h)
    ⟨fun a ha b hb hab h ↦ h3.1 (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)
      (hf.ne hab) (hfrel a b h), by rw [← h3.2, ← himg, Finset.card_image_of_injective _ hf]⟩

/-- The disjoint union `G_sch ⊕g K₂` is claw-free. -/
theorem schlafliDisjointK2_isClawFree : schlafliDisjointK2.IsClawFree := by
  rw [schlafliDisjointK2_def, SimpleGraph.isClawFree_iff]
  intro v t ht
  cases v with
  | inl x =>
    exact not_claw_of_inj_closed schlafliGraph_isClawFree Sum.inl Sum.inl_injective
      (fun _ b h ↦ by cases b with | inl y => exact ⟨y, rfl, by simpa using h⟩ | inr _ => simp at h)
      (fun _ _ h ↦ by simpa using h) x t ht
  | inr x =>
    exact not_claw_of_inj_closed top_fin_two_clawFree_closed_disk_counterexample.1 Sum.inr
      Sum.inr_injective
      (fun _ b h ↦ by cases b with | inl _ => simp at h | inr y => exact ⟨y, rfl, by simpa using h⟩)
      (fun _ _ h ↦ by simpa using h) x t ht

/-- The clique number of `G_sch ⊕g K₂` is `6`. -/
theorem schlafliDisjointK2_cliqueNum : schlafliDisjointK2.cliqueNum = 6 := by
  classical
  apply le_antisymm
  · obtain ⟨K, hKcl, hKcard⟩ := schlafliDisjointK2.exists_isNClique_cliqueNum
    by_cases hK : K = ∅
    · subst hK; rw [Finset.card_empty] at hKcard; omega
    obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hK
    cases v₀ with
    | inl _ =>
      let K' : Finset SchlafliVertex := K.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
      have hK'cl : schlafliGraph.IsClique (K' : Set SchlafliVertex) := fun a ha b hb hab ↦ by
        simpa using hKcl (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)
          (Sum.inl_injective.ne hab)
      have himg : K'.image Sum.inl = K := Finset.ext fun z ↦ by
        rw [Finset.mem_image]
        exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ Finset.mem_preimage.mp hx, fun hz ↦ by
          cases z with
          | inl x => exact ⟨x, Finset.mem_preimage.mpr hz, rfl⟩
          | inr _ => exact absurd (hKcl hv₀ hz (by simp)) (by simp)⟩
      have hle := hK'cl.card_le_cliqueNum
      rwa [← Finset.card_image_of_injective K' (Sum.inl_injective (β := Fin 2)), himg, hKcard,
        schlafliGraph_cliqueNum] at hle
    | inr _ =>
      have hsub : K ⊆ (Finset.univ : Finset (Fin 2)).image Sum.inr := fun z hz ↦ by
        cases z with
        | inl _ => exact absurd (hKcl hv₀ hz (by simp)) (by simp)
        | inr i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
  · obtain ⟨K, hKcl, hKcard⟩ := schlafliGraph.exists_isNClique_cliqueNum
    have hK'cl : schlafliDisjointK2.IsClique
        ((K.image (Sum.inl : SchlafliVertex → SchlafliVertex ⊕ Fin 2) : Finset _) : Set _) :=
      fun x hx y hy hxy ↦ by
        rw [Finset.mem_coe, Finset.mem_image] at hx hy
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        simpa using hKcl ha hb (fun h ↦ hxy (by rw [h]))
    have hle := hK'cl.card_le_cliqueNum
    rwa [Finset.card_image_of_injective _ Sum.inl_injective, hKcard, schlafliGraph_cliqueNum] at hle

/-- The minimum degree of `G_sch ⊕g K₂` is `1`. -/
theorem schlafliDisjointK2_minDegree : schlafliDisjointK2.minDegree = 1 := by
  have hdeg_inr : schlafliDisjointK2.degree (Sum.inr 0) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : schlafliDisjointK2.neighborFinset (Sum.inr 0) = {Sum.inr 1} := Finset.ext fun z ↦ by
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases z with | inl _ => simp | inr j => fin_cases j <;> simp
    rw [heq, Finset.card_singleton]
  apply le_antisymm ((schlafliDisjointK2.minDegree_le_degree (Sum.inr 0)).trans_eq hdeg_inr)
  obtain ⟨v, hv⟩ := schlafliDisjointK2.exists_minimal_degree_vertex
  rw [hv, ← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | inl x =>
    obtain ⟨y, hy⟩ := Finset.card_pos.mp
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, schlafliGraph_degree x]; omega :
        0 < (schlafliGraph.neighborFinset x).card)
    exact Finset.one_le_card.mpr ⟨Sum.inl y, (schlafliDisjointK2.mem_neighborFinset _ _).mpr
      (by simpa using (schlafliGraph.mem_neighborFinset x y).mp hy)⟩
  | inr i =>
    exact Finset.one_le_card.mpr ⟨Sum.inr (1 - i), (schlafliDisjointK2.mem_neighborFinset _ _).mpr
      (by fin_cases i <;> simp)⟩

/-- The `K₂` component `{Sum.inr 0, Sum.inr 1}` is a simplicial clique in `G_sch ⊕g K₂`. -/
theorem schlafliDisjointK2_exists_isSimplicialClique :
    ∃ K : Finset (SchlafliVertex ⊕ Fin 2), IsSimplicialClique schlafliDisjointK2 K := by
  refine ⟨{Sum.inr 0, Sum.inr 1}, (isSimplicialClique_iff _ _).mpr ⟨by simp, ?_, ?_⟩⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | simp
  · intro v hv w ⟨hadj, hnotK⟩
    exfalso; rw [SimpleGraph.mem_neighborSet, schlafliDisjointK2_adj_iff] at hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> cases w with
    | inl _ => simp at hadj
    | inr j => fin_cases j <;> exact hnotK (by simp)

/-- `G_sch ⊕g K₂` is not a simplicial graph because its `G_sch` component contains no simplicial
clique. -/
theorem schlafliDisjointK2_not_isSimplicialGraph : ¬ IsSimplicialGraph schlafliDisjointK2 := by
  intro hS
  obtain ⟨K, hKC, hK⟩ := ((isSimplicialGraph_iff _).mp hS).2
    (schlafliDisjointK2.connectedComponentMk (Sum.inl (.a 0)))
  have hreach_inl : ∀ z w : SchlafliVertex ⊕ Fin 2,
      schlafliDisjointK2.Reachable z w → (∃ y, w = Sum.inl y) → ∃ x, z = Sum.inl x := by
    intro z w ⟨p⟩
    induction p with
    | nil => exact id
    | @cons u _ _ hadj _ ih =>
      intro hw; obtain ⟨_, rfl⟩ := ih hw
      cases u with | inl x => exact ⟨x, rfl⟩ | inr _ => simp at hadj
  let K' : Finset SchlafliVertex := K.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
  obtain ⟨⟨z₀, hz₀⟩, hKcl, hKext⟩ := (isSimplicialClique_iff _ _).mp hK
  obtain ⟨x₀, rfl⟩ := hreach_inl z₀ _ (ConnectedComponent.eq.mp (hKC z₀ hz₀)) ⟨.a 0, rfl⟩
  refine schlafliGraph_not_exists_isSimplicialClique
    ⟨K', (isSimplicialClique_iff _ _).mpr ⟨⟨x₀, Finset.mem_preimage.mpr hz₀⟩,
      fun a ha b hb hab ↦ by
        simpa using hKcl (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)
          (Sum.inl_injective.ne hab),
      fun v hv a ha b hb hab ↦ by
        have hmem : ∀ u ∈ schlafliGraph.neighborSet v \ (K' : Set SchlafliVertex),
            Sum.inl u ∈ schlafliDisjointK2.neighborSet (Sum.inl v) \
              (K : Set (SchlafliVertex ⊕ Fin 2)) := fun u hu ↦
          ⟨by simpa using hu.1,
            fun h ↦ hu.2 (Finset.mem_coe.mpr (Finset.mem_preimage.mpr (Finset.mem_coe.mp h)))⟩
        simpa using hKext (Sum.inl v) (Finset.mem_preimage.mp hv) (hmem a ha) (hmem b hb)
          (Sum.inl_injective.ne hab)⟩⟩

/-- The smallest negative real root of `G_sch ⊕g K₂` coincides with `λ₁(G_sch)`. -/
theorem schlafliDisjointK2_smallestRealIndepRoot :
    schlafliDisjointK2.smallestRealIndepRoot = schlafliGraph.smallestRealIndepRoot := by
  rw [schlafliDisjointK2_def, SimpleGraph.smallestRealIndepRoot_sum,
    SimpleGraph.smallestRealIndepRoot_top_fin_two]
  exact max_eq_left (by linarith [schlafliGraph_smallestRealIndepRoot_bounds.1])

/-- Counterexample showing connectedness cannot be omitted from the claw-free Leake–Ryder bound:
`G_sch ⊕g K₂` is claw-free with `ω = 6` and `δ = 1`, yet `λ₁ > -1 / (4 max(ω - 1, δ)) = -1/20`. -/
theorem schlafliDisjointK2_counterexample_proplery :
    -(1 / (4 * (max (schlafliDisjointK2.cliqueNum - 1) schlafliDisjointK2.minDegree : ℝ))) <
      schlafliDisjointK2.smallestRealIndepRoot := by
  rw [schlafliDisjointK2_cliqueNum, schlafliDisjointK2_minDegree,
    schlafliDisjointK2_smallestRealIndepRoot]
  have h := schlafliGraph_smallestRealIndepRoot_gt_neg_inv_20
  norm_num; exact h

/-- Counterexample showing a single simplicial clique does not suffice for the simplicial-graph
bound on disconnected graphs: `G_sch ⊕g K₂` is claw-free and contains a simplicial clique (`K₂`),
yet `λ₁ > -1 / (4 (ω - 1)) = -1/20`. -/
theorem schlafliDisjointK2_counterexample_corolery2 :
    -(1 / (4 * ((schlafliDisjointK2.cliqueNum : ℝ) - 1))) <
      schlafliDisjointK2.smallestRealIndepRoot := by
  rw [schlafliDisjointK2_cliqueNum, schlafliDisjointK2_smallestRealIndepRoot]
  have h := schlafliGraph_smallestRealIndepRoot_gt_neg_inv_20
  norm_num; exact h

end Papers.arxiv_2505_22766
