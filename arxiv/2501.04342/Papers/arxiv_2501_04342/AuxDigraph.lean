module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   common independent set", arXiv:2501.04342v3, https://arxiv.org/abs/2501.04342v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04342.KeyLemma

import Mathlib.Tactic.TautoSet

/-!
# Auxiliary Digraph and Single-Path Base Exchange

This module formalizes Section 2.2 (`Digraphs`) and Claims 3.6–3.7 of Section 3.3
(`A new auxiliary digraph`) of Attila Joó, *Hindrance from a wasteful common independent set*
(`arXiv:2501.04342v3`):

* **Auxiliary digraphs**: `auxDigraph`, `revDigraph`, `pairDigraph`, `outNeighbors`,
  `inNeighbors`, `induceDigraph`, and local finiteness of fundamental-circuit neighborhoods
  (`outNeighbors_auxDigraph_finite`, `inNeighbors_revDigraph_auxDigraph_finite`).
* **Directed paths, shortcuts, and escorting circuits**: `listVertices`, `listArcs`, `pathIn`,
  `pathTer`, `IsDirPath`, `ShortcutFree`, shortening along shortcuts
  (`exists_shortcutFree_subpath`), path reversal (`IsDirPath.reverse`, `ShortcutFree.reverse`),
  and escorting-circuit unions (`arcEscortUnion`, `pathEscortUnion`, `pathEscortUnion_finite`).
* **Finite exchange sequences and single-path base exchange**: iterated base exchange
  (`IsExchangeSeq`, `applyExchangeSeq`, `exchangeSeqCircuits`, `exchangeSeqCircuitSet`) and
  simultaneous exchange along a shortcut-free directed path (`applyArcsLeft`, `applyArcsRight`,
  `exists_isExchangeSeq_of_shortcutFree_path`, `exists_isExchangeSeq_right_of_shortcutFree_path`,
  `isBase_applyArcsLeft_path`, `isBase_applyArcsRight_path`, `induceDigraph_applyArcsLeft_eq`,
  `induceDigraph_applyArcsRight_eq`).

## Main declarations

* `Papers.arxiv_2501_04342.auxDigraph`, `Papers.arxiv_2501_04342.revDigraph`,
  `Papers.arxiv_2501_04342.pairDigraph`
* `Papers.arxiv_2501_04342.outNeighbors`, `Papers.arxiv_2501_04342.inNeighbors`,
  `Papers.arxiv_2501_04342.induceDigraph`
* `Papers.arxiv_2501_04342.IsDirPath`, `Papers.arxiv_2501_04342.ShortcutFree`,
  `Papers.arxiv_2501_04342.exists_shortcutFree_subpath`
* `Papers.arxiv_2501_04342.arcEscortUnion`, `Papers.arxiv_2501_04342.pathEscortUnion`,
  `Papers.arxiv_2501_04342.pathEscortUnion_finite`
* `Papers.arxiv_2501_04342.IsExchangeSeq`, `Papers.arxiv_2501_04342.applyExchangeSeq`,
  `Papers.arxiv_2501_04342.exchangeSeqCircuits`, `Papers.arxiv_2501_04342.exchangeSeqCircuitSet`
* `Papers.arxiv_2501_04342.applyArcsLeft`, `Papers.arxiv_2501_04342.applyArcsRight`,
  `Papers.arxiv_2501_04342.exists_isExchangeSeq_of_shortcutFree_path`,
  `Papers.arxiv_2501_04342.exists_isExchangeSeq_right_of_shortcutFree_path`,
  `Papers.arxiv_2501_04342.isBase_applyArcsLeft_path`,
  `Papers.arxiv_2501_04342.isBase_applyArcsRight_path`,
  `Papers.arxiv_2501_04342.induceDigraph_applyArcsLeft_eq`,
  `Papers.arxiv_2501_04342.induceDigraph_applyArcsRight_eq`

## Source correspondence

* `quasi_hindrance.tex`:
  * Section 2.2 (`Digraphs`): `outNeighbors`, `inNeighbors`, `pathIn`, `pathTer`, `IsDirPath`.
  * Section 3.3 (`\label{subs: aux digraph}`, `A new auxiliary digraph`): `auxDigraph`,
    `revDigraph`, `pairDigraph`, `induceDigraph`, `ShortcutFree`, `exists_shortcutFree_subpath`,
    `arcEscortUnion`, `pathEscortUnion`, `applyArcsLeft`, `applyArcsRight`.
  * Claim 3.6: `exists_isExchangeSeq_of_shortcutFree_path`,
    `exists_isExchangeSeq_right_of_shortcutFree_path`, `isBase_applyArcsLeft_path`,
    `isBase_applyArcsRight_path`, `isBase_applyArcs_path`.
  * Claim 3.7: `induceDigraph_applyArcsLeft_eq`,
    `induceDigraph_applyArcsRight_eq`, `induceDigraph_applyArcs_eq`,
    `fundCircuit_applyArcsLeft_sdiff_subset`, `fundCircuit_applyArcsRight_sdiff_subset`.

## Formalization Notes

* Claim 3.6 (`\label{clm: base exchange path}`, `arXiv:2501.04342v3`, `quasi_hindrance.tex:536`):
  The parenthetical remark says "(applying $D(B_N)$ instead of $D(B_M)$)", whereas its proof
  (`quasi_hindrance.tex:546`), Section 3.3 (`quasi_hindrance.tex:522-523`), and Claims
  4.14/4.17 require applying $D^{-1}(B_N)$ (adding heads and deleting tails along
  $A(P) \cap D^{-1}(B_N)$, modeled here by `applyArcsRight N B_N`). See
  `Papers.arxiv_2501_04342.lemma38_literal_counterexample` in `TransfiniteExchange.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

open Cardinal Ordinal Set
open scoped Matroid

namespace Papers.arxiv_2501_04342

/-! ### 1. Digraph Primitives and Local Finiteness -/

section DigraphPrimitives

variable {α : Type*} {M N : Matroid α} {B B_M B_N F S T : Set α}
  {D D₁ D₂ : Set (α × α)} {e : α}

/-- The auxiliary fundamental-circuit digraph `D_M(B)` associated with matroid `M` and set `B`:
`(e, f)` is an arc iff `e ∈ M.E \ B` and `f ∈ M.fundCircuit e B \ {e}`. -/
def auxDigraph (M : Matroid α) (B : Set α) : Set (α × α) :=
  {p | p.1 ∈ M.E \ B ∧ p.2 ∈ M.fundCircuit p.1 B \ {p.1}}

lemma auxDigraph_def (M : Matroid α) (B : Set α) :
    auxDigraph M B = {p | p.1 ∈ M.E \ B ∧ p.2 ∈ M.fundCircuit p.1 B \ {p.1}} := rfl

@[simp, grind =]
lemma mem_auxDigraph_iff {p : α × α} :
    p ∈ auxDigraph M B ↔ p.1 ∈ M.E \ B ∧ p.2 ∈ M.fundCircuit p.1 B \ {p.1} := Iff.rfl

/-- Reversal `D⁻¹` of a digraph `D`, obtained by reversing every arc. -/
def revDigraph (D : Set (α × α)) : Set (α × α) := Prod.swap ⁻¹' D

lemma revDigraph_def (D : Set (α × α)) : revDigraph D = Prod.swap ⁻¹' D := rfl

@[simp, grind =]
lemma mem_revDigraph_iff {p : α × α} : p ∈ revDigraph D ↔ p.swap ∈ D := Iff.rfl

@[simp]
lemma revDigraph_revDigraph (D : Set (α × α)) : revDigraph (revDigraph D) = D := by
  ext ⟨x, y⟩; simp

lemma revDigraph_union (D₁ D₂ : Set (α × α)) :
    revDigraph (D₁ ∪ D₂) = revDigraph D₁ ∪ revDigraph D₂ := rfl

lemma revDigraph_iUnion {ι : Type*} (f : ι → Set (α × α)) :
    revDigraph (⋃ i, f i) = ⋃ i, revDigraph (f i) := Set.preimage_iUnion

/-- The combined auxiliary digraph `D_{(M, N)}(B_M, B_N) := D_M(B_M) ∪ D_N⁻¹(B_N)`. -/
def pairDigraph (M N : Matroid α) (B_M B_N : Set α) : Set (α × α) :=
  auxDigraph M B_M ∪ revDigraph (auxDigraph N B_N)

lemma pairDigraph_def (M N : Matroid α) (B_M B_N : Set α) :
    pairDigraph M N B_M B_N = auxDigraph M B_M ∪ revDigraph (auxDigraph N B_N) := rfl

@[simp, grind =]
lemma mem_pairDigraph_iff {p : α × α} :
    p ∈ pairDigraph M N B_M B_N ↔
      (p.1 ∈ M.E \ B_M ∧ p.2 ∈ M.fundCircuit p.1 B_M \ {p.1}) ∨
        (p.2 ∈ N.E \ B_N ∧ p.1 ∈ N.fundCircuit p.2 B_N \ {p.2}) := Iff.rfl

lemma mem_pairDigraph_iff_mem {p : α × α} :
    p ∈ pairDigraph M N B_M B_N ↔
      p ∈ auxDigraph M B_M ∨ p ∈ revDigraph (auxDigraph N B_N) := Iff.rfl

lemma revDigraph_pairDigraph (M N : Matroid α) (B_M B_N : Set α) :
    revDigraph (pairDigraph M N B_M B_N) = pairDigraph N M B_N B_M := by
  ext ⟨u, v⟩; simp only [mem_revDigraph_iff, Prod.swap_prod_mk, mem_pairDigraph_iff, or_comm]

/-- Out-neighborhood `out_D(F)` of a vertex set `F` in digraph `D`. -/
def outNeighbors (D : Set (α × α)) (F : Set α) : Set α :=
  {f | f ∉ F ∧ ∃ e ∈ F, (e, f) ∈ D}

lemma outNeighbors_def (D : Set (α × α)) (F : Set α) :
    outNeighbors D F = {f | f ∉ F ∧ ∃ e ∈ F, (e, f) ∈ D} := rfl

@[simp, grind =]
lemma mem_outNeighbors_iff {f : α} :
    f ∈ outNeighbors D F ↔ f ∉ F ∧ ∃ e ∈ F, (e, f) ∈ D := Iff.rfl

/-- In-neighborhood `in_D(F)` of a vertex set `F` in digraph `D`. -/
def inNeighbors (D : Set (α × α)) (F : Set α) : Set α :=
  {e | e ∉ F ∧ ∃ f ∈ F, (e, f) ∈ D}

lemma inNeighbors_def (D : Set (α × α)) (F : Set α) :
    inNeighbors D F = {e | e ∉ F ∧ ∃ f ∈ F, (e, f) ∈ D} := rfl

@[simp, grind =]
lemma mem_inNeighbors_iff {e : α} :
    e ∈ inNeighbors D F ↔ e ∉ F ∧ ∃ f ∈ F, (e, f) ∈ D := Iff.rfl

lemma inNeighbors_revDigraph (D : Set (α × α)) (F : Set α) :
    inNeighbors (revDigraph D) F = outNeighbors D F := by ext x; simp

/-- Induced subdigraph `D[S]` consisting of arcs of `D` with both endpoints in `S`. -/
def induceDigraph (D : Set (α × α)) (S : Set α) : Set (α × α) :=
  {p ∈ D | p.1 ∈ S ∧ p.2 ∈ S}

lemma induceDigraph_def (D : Set (α × α)) (S : Set α) :
    induceDigraph D S = {p ∈ D | p.1 ∈ S ∧ p.2 ∈ S} := rfl

@[simp, grind =]
lemma mem_induceDigraph_iff {p : α × α} :
    p ∈ induceDigraph D S ↔ p ∈ D ∧ p.1 ∈ S ∧ p.2 ∈ S := Iff.rfl

lemma induceDigraph_eq_of_subset (h : induceDigraph D₁ S = induceDigraph D₂ S) (hTS : T ⊆ S) :
    induceDigraph D₁ T = induceDigraph D₂ T := by
  ext p; simp only [mem_induceDigraph_iff]
  refine ⟨fun ⟨hp, h1, h2⟩ ↦ ?_, fun ⟨hp, h1, h2⟩ ↦ ?_⟩
  · have hpS : p ∈ induceDigraph D₁ S := ⟨hp, hTS h1, hTS h2⟩
    rw [h] at hpS; exact ⟨hpS.1, h1, h2⟩
  · have hpS : p ∈ induceDigraph D₂ S := ⟨hp, hTS h1, hTS h2⟩
    rw [← h] at hpS; exact ⟨hpS.1, h1, h2⟩

/-- For `e ∈ M.E \ B`, the out-neighbors of `{e}` in `auxDigraph M B` are
`M.fundCircuit e B \ {e}`. -/
lemma outNeighbors_auxDigraph_singleton (he : e ∈ M.E \ B) :
    outNeighbors (auxDigraph M B) {e} = M.fundCircuit e B \ {e} := by
  ext f; simp only [mem_outNeighbors_iff, mem_singleton_iff, mem_auxDigraph_iff, mem_sdiff]
  exact ⟨fun ⟨hfne, _, hx, _, hfC, _⟩ ↦ ⟨hx ▸ hfC, hfne⟩,
    fun ⟨hfC, hfne⟩ ↦ ⟨hfne, e, rfl, he, hfC, hfne⟩⟩

/-- In a finitary matroid `M` with base `B`, every finite set `F` has finite out-neighborhood in
`auxDigraph M B`. -/
theorem outNeighbors_auxDigraph_finite [M.Finitary] (hB : M.IsBase B) (hF : F.Finite) :
    (outNeighbors (auxDigraph M B) F).Finite := by
  have hsub : outNeighbors (auxDigraph M B) F ⊆ ⋃ x ∈ F ∩ (M.E \ B), M.fundCircuit x B := by
    intro f hf; obtain ⟨-, x, hxF, hxMB, hfC, -⟩ := mem_outNeighbors_iff.mp hf
    exact mem_biUnion ⟨hxF, hxMB⟩ hfC
  exact Finite.subset ((hF.inter_of_left (M.E \ B)).biUnion fun x hx ↦
    (hB.fundCircuit_isCircuit hx.2.1 hx.2.2).finite) hsub

/-- In a finitary matroid `N` with base `B_N`, every finite set `F` has finite in-neighborhood in
`revDigraph (auxDigraph N B_N)`. -/
theorem inNeighbors_revDigraph_auxDigraph_finite [N.Finitary] (hBN : N.IsBase B_N)
    (hF : F.Finite) :
    (inNeighbors (revDigraph (auxDigraph N B_N)) F).Finite := by
  rw [inNeighbors_revDigraph]; exact outNeighbors_auxDigraph_finite hBN hF

end DigraphPrimitives

/-! ### 2. Directed Paths, Shortcuts, and Escorting Circuits -/

section DirectedPaths

variable {α : Type*} {M N : Matroid α} {B_M B_N : Set α} {D : Set (α × α)} {P : List α}

/-- The vertex set `E(P)` of a list `P : List α`. -/
def listVertices (P : List α) : Set α := {x | x ∈ P}
lemma listVertices_def (P : List α) : listVertices P = {x | x ∈ P} := rfl
@[simp, grind =] lemma mem_listVertices_iff {x : α} : x ∈ listVertices P ↔ x ∈ P := Iff.rfl
@[simp] lemma listVertices_reverse (P : List α) : listVertices P.reverse = listVertices P := by
  ext x; simp

/-- The arc set `A(P)` of consecutive pairs `(P[i], P[i + 1])` along a list `P`. -/
def listArcs (P : List α) : Set (α × α) := {a | a ∈ P.zip P.tail}
lemma listArcs_def (P : List α) : listArcs P = {a | a ∈ P.zip P.tail} := rfl
@[simp, grind =] lemma mem_listArcs_iff {a : α × α} : a ∈ listArcs P ↔ a ∈ P.zip P.tail := Iff.rfl

lemma mem_zip_tail_iff {a : α × α} :
    a ∈ P.zip P.tail ↔ ∃ (i : ℕ) (hi : i + 1 < P.length), a = (P[i], P[i + 1]) := by
  cases P with
  | nil => simp
  | cons x xs =>
    simp only [List.tail_cons, List.length_cons, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, hget⟩
      have hi' : i < xs.length := by
        simpa [List.length_zip, Nat.min_eq_right (Nat.le_succ _)] using hi
      refine ⟨i, Nat.succ_lt_succ hi', ?_⟩; rw [← hget, List.getElem_zip]; rfl
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, by simp [List.length_zip]; omega, ?_⟩; rw [List.getElem_zip]; rfl

lemma mem_listArcs_iff_exists_index {a : α × α} :
    a ∈ listArcs P ↔ ∃ (i : ℕ) (hi : i + 1 < P.length), a = (P[i], P[i + 1]) := mem_zip_tail_iff

lemma listArcs_subset_vertices {a : α × α} (ha : a ∈ listArcs P) :
    a.1 ∈ listVertices P ∧ a.2 ∈ listVertices P := by
  obtain ⟨i, hi, rfl⟩ := mem_listArcs_iff_exists_index.mp ha
  exact ⟨List.getElem_mem _, List.getElem_mem _⟩

lemma listArcs_reverse (P : List α) : listArcs P.reverse = revDigraph (listArcs P) := by
  ext ⟨u, v⟩
  rw [mem_revDigraph_iff, Prod.swap_prod_mk, mem_listArcs_iff_exists_index,
    mem_listArcs_iff_exists_index]
  constructor
  · rintro ⟨k, hk, huv⟩; rw [List.length_reverse] at hk
    refine ⟨P.length - 1 - (k + 1), by omega, ?_⟩
    rw [Prod.mk.injEq] at huv ⊢; simp only [List.getElem_reverse] at huv
    exact ⟨huv.2, by rw [huv.1]; congr 1; omega⟩
  · rintro ⟨i, hi, hvu⟩
    refine ⟨P.length - 2 - i, by rw [List.length_reverse]; omega, ?_⟩
    rw [Prod.mk.injEq] at hvu ⊢; simp only [List.getElem_reverse]
    exact ⟨by rw [hvu.2]; congr 1; omega, by rw [hvu.1]; congr 1; omega⟩

/-- The set of initial vertices `in(S)` of a family `S` of paths. -/
def pathIn (S : Set (List α)) : Set α := {e | ∃ P ∈ S, P.head? = some e}
lemma pathIn_def (S : Set (List α)) : pathIn S = {e | ∃ P ∈ S, P.head? = some e} := rfl
@[simp, grind =] lemma mem_pathIn_iff {S : Set (List α)} {e : α} :
    e ∈ pathIn S ↔ ∃ P ∈ S, P.head? = some e := Iff.rfl

/-- The set of terminal vertices `ter(S)` of a family `S` of paths. -/
def pathTer (S : Set (List α)) : Set α := {e | ∃ P ∈ S, P.getLast? = some e}
lemma pathTer_def (S : Set (List α)) : pathTer S = {e | ∃ P ∈ S, P.getLast? = some e} := rfl
@[simp, grind =] lemma mem_pathTer_iff {S : Set (List α)} {e : α} :
    e ∈ pathTer S ↔ ∃ P ∈ S, P.getLast? = some e := Iff.rfl

/-- A list `P : List α` is a finite directed simple path in `D` if it is nonempty, has no duplicate
vertices, and every consecutive pair lies in `D`. -/
def IsDirPath (D : Set (α × α)) (P : List α) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ ∀ a ∈ P.zip P.tail, a ∈ D

lemma isDirPath_def (D : Set (α × α)) (P : List α) :
    IsDirPath D P = (P ≠ [] ∧ P.Nodup ∧ ∀ a ∈ P.zip P.tail, a ∈ D) := rfl
lemma IsDirPath.nonempty (h : IsDirPath D P) : P ≠ [] := h.1
lemma IsDirPath.nodup (h : IsDirPath D P) : P.Nodup := h.2.1
lemma IsDirPath.arc_mem (h : IsDirPath D P) {a : α × α} (ha : a ∈ listArcs P) : a ∈ D := h.2.2 a ha

lemma IsDirPath.tail {u : α} {rest : List α} (hrest : rest ≠ [])
    (h : IsDirPath D (u :: rest)) : IsDirPath D rest := by
  refine ⟨hrest, h.nodup.of_cons, fun a ha ↦ h.2.2 a ?_⟩
  cases rest with | nil => exact (hrest rfl).elim | cons v vs => exact List.mem_cons_of_mem _ ha

lemma IsDirPath.reverse (h : IsDirPath D P) : IsDirPath (revDigraph D) P.reverse := by
  refine ⟨by simpa using h.nonempty, by simpa using h.nodup, fun a ha ↦ ?_⟩
  have ha' : a ∈ listArcs P.reverse := ha
  rw [listArcs_reverse, mem_revDigraph_iff] at ha'; exact h.2.2 a.swap ha'

/-- A list `P` is shortcut-free in `D` if there is no arc `(P[i], P[j]) ∈ D` with `i + 1 < j`. -/
def ShortcutFree (D : Set (α × α)) (P : List α) : Prop :=
  ∀ (i j : Fin P.length), (i : ℕ) + 1 < j → (P[i], P[j]) ∉ D

lemma shortcutFree_def (D : Set (α × α)) (P : List α) :
    ShortcutFree D P =
      (∀ (i j : Fin P.length), (i : ℕ) + 1 < j → (P[i], P[j]) ∉ D) := rfl

lemma ShortcutFree.tail {u : α} {rest : List α} (h : ShortcutFree D (u :: rest)) :
    ShortcutFree D rest := fun i j hij ↦ h i.succ j.succ (by simp only [Fin.val_succ]; omega)

lemma ShortcutFree.reverse (h : ShortcutFree D P) : ShortcutFree (revDigraph D) P.reverse := by
  intro i' j' hij harc; rw [mem_revDigraph_iff, Prod.swap_prod_mk] at harc
  have hlen : P.reverse.length = P.length := List.length_reverse
  let i : Fin P.length := ⟨P.length - 1 - (j' : ℕ), by omega⟩
  let j : Fin P.length := ⟨P.length - 1 - (i' : ℕ), by omega⟩
  refine h i j (by dsimp [i, j]; omega) ?_
  have hi : P[i] = P.reverse[j'] := by simp [i, List.getElem_reverse]
  have hj : P[j] = P.reverse[i'] := by simp [j, List.getElem_reverse]
  rwa [hi, hj]

/-- Every directed path `P` in `D` contains a shortcut-free directed path `Q` with the same
initial and terminal vertices and `listVertices Q ⊆ listVertices P`. -/
theorem exists_shortcutFree_subpath (hP : IsDirPath D P) :
    ∃ Q, IsDirPath D Q ∧ ShortcutFree D Q ∧ Q.head? = P.head? ∧ Q.getLast? = P.getLast? ∧
      listVertices Q ⊆ listVertices P := by
  classical
  suffices h : ∀ n : ℕ, ∀ R : List α, R.length ≤ n → IsDirPath D R →
      ∃ Q, IsDirPath D Q ∧ ShortcutFree D Q ∧ Q.head? = R.head? ∧ Q.getLast? = R.getLast? ∧
        listVertices Q ⊆ listVertices R from h P.length P le_rfl hP
  intro n; induction n with
  | zero => intro R hlen hR
            exact (hR.nonempty (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen))).elim
  | succ n ih =>
    intro R hlen hR
    by_cases hsf : ShortcutFree D R
    · exact ⟨R, hR, hsf, rfl, rfl, Subset.rfl⟩
    · simp only [ShortcutFree, not_forall, not_not] at hsf
      obtain ⟨i, j, hij, harc⟩ := hsf
      let A := R.take ((i : ℕ) + 1); let B := R.drop (j : ℕ); let R' := A ++ B
      have hA_len : A.length = (i : ℕ) + 1 := List.length_take_of_le (by omega)
      have hB_len : B.length = R.length - (j : ℕ) := List.length_drop
      have hj_lt : (j : ℕ) < R.length := j.isLt
      have hij_lt : (i : ℕ) + 1 < (j : ℕ) := hij
      have hR'_len : R'.length = (i : ℕ) + 1 + (R.length - (j : ℕ)) := by
        simp [R', hA_len, hB_len]
      have hA_ne : A ≠ [] := by rw [← List.length_pos_iff_ne_nil, hA_len]; omega
      have hsub : List.Sublist R' R := by
        have h1 : List.Sublist A (R.take (j : ℕ)) := by
          have htake : A = (R.take (j : ℕ)).take ((i : ℕ) + 1) := by
            dsimp [A]; rw [List.take_take, Nat.min_eq_left hij_lt.le]
          rw [htake]; exact List.take_sublist _ _
        simpa [R', B, List.take_append_drop] using h1.append_right B
      have hR'_dir : IsDirPath D R' := by
        refine ⟨by simp [R', hA_ne], hR.nodup.sublist hsub, fun a ha ↦ ?_⟩
        obtain ⟨k, hk, rfl⟩ := mem_zip_tail_iff.mp ha
        rw [List.length_append] at hk
        by_cases hk1 : k + 1 < A.length
        · have e1 : R'[k] = R[k] := by
            dsimp [R']; rw [List.getElem_append_left (by omega)]; exact List.getElem_take
          have e2 : R'[k + 1] = R[k + 1] := by
            dsimp [R']; rw [List.getElem_append_left hk1]; exact List.getElem_take
          rw [e1, e2]; exact hR.2.2 _ (mem_zip_tail_iff.mpr ⟨k, by omega, rfl⟩)
        · by_cases hk2 : k + 1 = A.length
          · have e1 : R'[k] = R[i] := by
              dsimp [R']; rw [List.getElem_append_left (by omega)]
              dsimp [A]; rw [List.getElem_take]; congr 1; omega
            have e2 : R'[k + 1] = R[j] := by
              dsimp [R']; rw [List.getElem_append_right (by omega)]; simp [B, hk2]
            rwa [e1, e2]
          · have e1 : R'[k] = R[(j : ℕ) + (k - A.length)] := by
              dsimp [R']; rw [List.getElem_append_right (by omega)]; simp [B]
            have e2 : R'[k + 1] = R[(j : ℕ) + (k - A.length) + 1] := by
              dsimp [R']; rw [List.getElem_append_right (by omega)]
              dsimp [B]; rw [List.getElem_drop]; congr 1; omega
            rw [e1, e2]
            exact hR.2.2 _ (mem_zip_tail_iff.mpr ⟨(j : ℕ) + (k - A.length), by omega, rfl⟩)
      have hhead : R'.head? = R.head? := by
        rw [List.head?_eq_some_head hR'_dir.nonempty, List.head?_eq_some_head hR.nonempty,
          List.head_eq_getElem, List.head_eq_getElem]
        congr 1; dsimp [R', A]
        rw [List.getElem_append_left (by rw [hA_len]; omega), List.getElem_take]
      have hlast : R'.getLast? = R.getLast? := by
        rw [List.getLast?_eq_some_getLast hR'_dir.nonempty,
          List.getLast?_eq_some_getLast hR.nonempty,
          List.getLast_eq_getElem, List.getLast_eq_getElem]
        congr 1; dsimp [R', B]
        rw [List.getElem_append_right (by rw [hR'_len, hA_len]; omega), List.getElem_drop]
        congr 1; rw [hR'_len, hA_len]; omega
      obtain ⟨Q, hQdir, hQsf, hQhead, hQlast, hQsub⟩ := ih R' (by rw [hR'_len]; omega) hR'_dir
      exact ⟨Q, hQdir, hQsf, hQhead.trans hhead, hQlast.trans hlast,
        hQsub.trans fun _ hx ↦ hsub.subset hx⟩

/-- Union of the escorting circuit(s) of a directed arc `a : α × α` with respect to `(M, N)` and
`(B_M, B_N)`. -/
def arcEscortUnion (M N : Matroid α) (B_M B_N : Set α) (a : α × α) : Set α :=
  (⋃ (_ : a ∈ auxDigraph M B_M), M.fundCircuit a.1 B_M) ∪
    (⋃ (_ : a ∈ revDigraph (auxDigraph N B_N)), N.fundCircuit a.2 B_N)

lemma arcEscortUnion_def (M N : Matroid α) (B_M B_N : Set α) (a : α × α) :
    arcEscortUnion M N B_M B_N a =
      (⋃ (_ : a ∈ auxDigraph M B_M), M.fundCircuit a.1 B_M) ∪
        (⋃ (_ : a ∈ revDigraph (auxDigraph N B_N)), N.fundCircuit a.2 B_N) := rfl

@[simp, grind =]
lemma mem_arcEscortUnion_iff {x : α} {a : α × α} :
    x ∈ arcEscortUnion M N B_M B_N a ↔
      (a ∈ auxDigraph M B_M ∧ x ∈ M.fundCircuit a.1 B_M) ∨
        (a ∈ revDigraph (auxDigraph N B_N) ∧ x ∈ N.fundCircuit a.2 B_N) := by
  simp [arcEscortUnion]

lemma arcEscortUnion_eq_ite (M N : Matroid α) (B_M B_N : Set α) (a : α × α)
    [Decidable (a ∈ auxDigraph M B_M)] [Decidable (a ∈ revDigraph (auxDigraph N B_N))] :
    arcEscortUnion M N B_M B_N a =
      (if a ∈ auxDigraph M B_M then M.fundCircuit a.1 B_M else ∅) ∪
        (if a ∈ revDigraph (auxDigraph N B_N) then N.fundCircuit a.2 B_N else ∅) := by
  ext x; simp

lemma arcEscortUnion_swap (M N : Matroid α) (B_M B_N : Set α) (a : α × α) :
    arcEscortUnion N M B_N B_M a.swap = arcEscortUnion M N B_M B_N a := by
  ext x; simp only [mem_arcEscortUnion_iff, Prod.fst_swap, Prod.snd_swap, mem_revDigraph_iff,
    Prod.swap_swap, or_comm]

lemma endpoints_mem_arcEscortUnion {a : α × α} (ha : a ∈ pairDigraph M N B_M B_N) :
    a.1 ∈ arcEscortUnion M N B_M B_N a ∧ a.2 ∈ arcEscortUnion M N B_M B_N a := by
  rcases mem_pairDigraph_iff_mem.mp ha with haM | haN
  · exact ⟨mem_arcEscortUnion_iff.mpr (Or.inl ⟨haM, M.mem_fundCircuit a.1 B_M⟩),
      mem_arcEscortUnion_iff.mpr (Or.inl ⟨haM, haM.2.1⟩)⟩
  · exact ⟨mem_arcEscortUnion_iff.mpr (Or.inr ⟨haN, haN.2.1⟩),
      mem_arcEscortUnion_iff.mpr (Or.inr ⟨haN, N.mem_fundCircuit a.2 B_N⟩)⟩

/-- Union of all escorting circuits along the arcs of a path `P`. -/
def pathEscortUnion (M N : Matroid α) (B_M B_N : Set α) (P : List α) : Set α :=
  ⋃ a ∈ listArcs P, arcEscortUnion M N B_M B_N a

lemma pathEscortUnion_def (M N : Matroid α) (B_M B_N : Set α) (P : List α) :
    pathEscortUnion M N B_M B_N P = ⋃ a ∈ listArcs P, arcEscortUnion M N B_M B_N a := rfl

@[simp, grind =]
lemma mem_pathEscortUnion_iff {x : α} :
    x ∈ pathEscortUnion M N B_M B_N P ↔
      ∃ a ∈ listArcs P, x ∈ arcEscortUnion M N B_M B_N a := by
  simp [pathEscortUnion]

lemma pathEscortUnion_reverse (M N : Matroid α) (B_M B_N : Set α) (P : List α) :
    pathEscortUnion N M B_N B_M P.reverse = pathEscortUnion M N B_M B_N P := by
  ext x; simp only [mem_pathEscortUnion_iff, listArcs_reverse, mem_revDigraph_iff]
  exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨a.swap, ha, by rwa [← arcEscortUnion_swap]⟩,
    fun ⟨a, ha, hx⟩ ↦ ⟨a.swap, by simpa using ha, by simpa [arcEscortUnion_swap] using hx⟩⟩

/-- For finitary `M, N` and bases `B_M, B_N`, the escorting-circuit union of any list `P` is
finite. -/
theorem pathEscortUnion_finite [M.Finitary] [N.Finitary]
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) (P : List α) :
    (pathEscortUnion M N B_M B_N P).Finite := by
  refine (P.zip P.tail).finite_toSet.biUnion fun a _ ↦ Finite.union ?_ ?_
  · by_cases ha : a ∈ auxDigraph M B_M
    · have heq : (⋃ (_ : a ∈ auxDigraph M B_M), M.fundCircuit a.1 B_M) = M.fundCircuit a.1 B_M := by
        ext x; simp [ha]
      rw [heq]; exact (hBM.fundCircuit_isCircuit ha.1.1 ha.1.2).finite
    · simp [ha]
  · by_cases ha : a ∈ revDigraph (auxDigraph N B_N)
    · have heq : (⋃ (_ : a ∈ revDigraph (auxDigraph N B_N)), N.fundCircuit a.2 B_N) =
          N.fundCircuit a.2 B_N := by ext x; simp [ha]
      rw [heq]; exact (hBN.fundCircuit_isCircuit ha.1.1 ha.1.2).finite
    · simp [ha]

end DirectedPaths

/-! ### 3. Finite Base Exchange Sequences and Single-Path Base Exchange -/

section BaseExchangeSeq

variable {α : Type*} {M : Matroid α} {B C : Set α} {e f x : α}

/-- Single base-exchange step replacing `p.2` with `p.1`. -/
def applySingleExchange (B : Set α) (p : α × α) : Set α := insert p.1 (B \ {p.2})
lemma applySingleExchange_def (B : Set α) (p : α × α) :
    applySingleExchange B p = insert p.1 (B \ {p.2}) := rfl

/-- Iterated base exchange along a finite list `L` of `(added, removed)` pairs. -/
def applyExchangeSeq (B : Set α) (L : List (α × α)) : Set α := L.foldl applySingleExchange B
lemma applyExchangeSeq_def (B : Set α) (L : List (α × α)) :
    applyExchangeSeq B L = L.foldl applySingleExchange B := rfl
@[simp] lemma applyExchangeSeq_nil (B : Set α) : applyExchangeSeq B [] = B := rfl
@[simp] lemma applyExchangeSeq_cons (B : Set α) (e f : α) (L : List (α × α)) :
    applyExchangeSeq B ((e, f) :: L) = applyExchangeSeq (insert e (B \ {f})) L := rfl
lemma applyExchangeSeq_append (B : Set α) (L₁ L₂ : List (α × α)) :
    applyExchangeSeq B (L₁ ++ L₂) = applyExchangeSeq (applyExchangeSeq B L₁) L₂ := List.foldl_append

/-- Validity predicate for a finite sequence `L` of fundamental-circuit exchanges starting from
`B`: at each step `(e, f)`, `e ∈ M.E \ B_i` and `f ∈ M.fundCircuit e B_i \ {e}`. -/
def IsExchangeSeq (M : Matroid α) : List (α × α) → Set α → Prop
  | [], _ => True
  | (e, f) :: L, B =>
    e ∈ M.E \ B ∧ f ∈ M.fundCircuit e B \ {e} ∧ IsExchangeSeq M L (insert e (B \ {f}))

/-- Union of the fundamental circuits used at each step of a finite exchange sequence `L` starting
from `B`. -/
def exchangeSeqCircuits (M : Matroid α) : List (α × α) → Set α → Set α
  | [], _ => ∅
  | (e, f) :: L, B => M.fundCircuit e B ∪ exchangeSeqCircuits M L (insert e (B \ {f}))

/-- Family of fundamental circuits used at each step of a finite exchange sequence `L` starting
from `B`. -/
def exchangeSeqCircuitSet (M : Matroid α) : List (α × α) → Set α → Set (Set α)
  | [], _ => ∅
  | (e, f) :: L, B => insert (M.fundCircuit e B) (exchangeSeqCircuitSet M L (insert e (B \ {f})))

@[simp] lemma isExchangeSeq_nil (M : Matroid α) (B : Set α) :
    IsExchangeSeq M [] B ↔ True := Iff.rfl
@[simp] lemma isExchangeSeq_cons (M : Matroid α) (e f : α) (L : List (α × α)) (B : Set α) :
    IsExchangeSeq M ((e, f) :: L) B ↔
      e ∈ M.E \ B ∧ f ∈ M.fundCircuit e B \ {e} ∧ IsExchangeSeq M L (insert e (B \ {f})) := Iff.rfl
@[simp] lemma exchangeSeqCircuits_nil (M : Matroid α) (B : Set α) :
    exchangeSeqCircuits M [] B = ∅ := rfl
@[simp] lemma exchangeSeqCircuits_cons (M : Matroid α) (e f : α) (L : List (α × α)) (B : Set α) :
    exchangeSeqCircuits M ((e, f) :: L) B =
      M.fundCircuit e B ∪ exchangeSeqCircuits M L (insert e (B \ {f})) := rfl
@[simp] lemma exchangeSeqCircuitSet_nil (M : Matroid α) (B : Set α) :
    exchangeSeqCircuitSet M [] B = ∅ := rfl
@[simp] lemma exchangeSeqCircuitSet_cons (M : Matroid α) (e f : α) (L : List (α × α))
    (B : Set α) :
    exchangeSeqCircuitSet M ((e, f) :: L) B =
      insert (M.fundCircuit e B) (exchangeSeqCircuitSet M L (insert e (B \ {f}))) := rfl

lemma IsExchangeSeq.append {L₁ L₂ : List (α × α)} {B : Set α}
    (h₁ : IsExchangeSeq M L₁ B) (h₂ : IsExchangeSeq M L₂ (applyExchangeSeq B L₁)) :
    IsExchangeSeq M (L₁ ++ L₂) B := by
  induction L₁ generalizing B with
  | nil => exact h₂
  | cons p L₁ ih => rcases p with ⟨e, f⟩; exact ⟨h₁.1, h₁.2.1, ih h₁.2.2 h₂⟩

lemma exchangeSeqCircuits_append (M : Matroid α) (L₁ L₂ : List (α × α)) (B : Set α) :
    exchangeSeqCircuits M (L₁ ++ L₂) B =
      exchangeSeqCircuits M L₁ B ∪ exchangeSeqCircuits M L₂ (applyExchangeSeq B L₁) := by
  induction L₁ generalizing B with
  | nil => simp
  | cons p L₁ ih => rcases p with ⟨e, f⟩; simp [ih, union_assoc]

lemma exchangeSeqCircuitSet_append (M : Matroid α) (L₁ L₂ : List (α × α)) (B : Set α) :
    exchangeSeqCircuitSet M (L₁ ++ L₂) B =
      exchangeSeqCircuitSet M L₁ B ∪ exchangeSeqCircuitSet M L₂ (applyExchangeSeq B L₁) := by
  induction L₁ generalizing B with
  | nil => simp
  | cons p L₁ ih => rcases p with ⟨e, f⟩; simp [ih, insert_union]

lemma sUnion_exchangeSeqCircuitSet (M : Matroid α) (L : List (α × α)) (B : Set α) :
    ⋃₀ exchangeSeqCircuitSet M L B = exchangeSeqCircuits M L B := by
  induction L generalizing B with
  | nil => simp
  | cons p L ih => rcases p with ⟨e, f⟩; simp [ih]

private lemma sdiff_union_eq_sdiff_sdiff (S A₁ A₂ : Set α) : S \ (A₁ ∪ A₂) = (S \ A₁) \ A₂ := by
  ext z; simp only [mem_sdiff, mem_union]; tauto

private lemma isBase_single_exchange (hB : M.IsBase B) (he : e ∈ M.E \ B)
    (hf : f ∈ M.fundCircuit e B \ {e}) : M.IsBase (insert e (B \ {f})) := by
  have hne : f ≠ e := hf.2
  have hfB : f ∈ B := (M.fundCircuit_subset_insert e B hf.1).resolve_left hne
  have hind : M.Indep (insert e B \ {f}) :=
    (hB.indep.mem_fundCircuit_iff (hB.closure_eq ▸ he.1) he.2).mp hf.1
  rw [insert_sdiff_singleton_comm hne.symm]
  exact hB.exchange_isBase_of_indep' hfB he.2 hind

private lemma single_exchange_sdiff_eq (he : e ∈ M.fundCircuit e B)
    (hf : f ∈ M.fundCircuit e B) :
    insert e (B \ {f}) \ M.fundCircuit e B = B \ M.fundCircuit e B := by
  ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨hz, hzC⟩ ↦ ⟨hz.elim (fun h ↦ (hzC (h ▸ he)).elim) And.left, hzC⟩,
    fun ⟨hzB, hzC⟩ ↦ ⟨Or.inr ⟨hzB, fun hzf ↦ hzC (hzf ▸ hf)⟩, hzC⟩⟩

private lemma fundCircuit_single_exchange_removed (hB : M.IsBase B) (he : e ∈ M.E \ B)
    (hf : f ∈ M.fundCircuit e B \ {e}) :
    M.fundCircuit f (insert e (B \ {f})) = M.fundCircuit e B := by
  have hB' := isBase_single_exchange hB he hf
  refine ((hB.fundCircuit_isCircuit he.1 he.2).eq_fundCircuit_of_subset
    hB'.indep fun z hz ↦ ?_).symm
  rcases M.fundCircuit_subset_insert e B hz with hze | hzB
  · rw [hze]; exact mem_insert_of_mem f (mem_insert e _)
  · by_cases hzf : z = f
    · rw [hzf]; exact mem_insert f _
    · exact mem_insert_of_mem f (mem_insert_of_mem e ⟨hzB, hzf⟩)

private lemma fundCircuit_single_exchange_sdiff_eq (hB : M.IsBase B) (he : e ∈ M.E \ B)
    (hf : f ∈ M.fundCircuit e B \ {e}) (x : α) :
    M.fundCircuit x (insert e (B \ {f})) \ M.fundCircuit e B =
      M.fundCircuit x B \ M.fundCircuit e B := by
  have hfB : f ∈ B := (M.fundCircuit_subset_insert e B hf.1).resolve_left hf.2
  have hB' : M.IsBase (insert e (B \ {f})) := isBase_single_exchange hB he hf
  by_cases hxe : x = e
  · rw [hxe, Matroid.fundCircuit_eq_of_mem (mem_insert e _)]
    ext z; simp only [mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hz, hzC⟩ ↦ (hzC (hz ▸ M.mem_fundCircuit e B)).elim, fun ⟨_, hzC⟩ ↦ (hzC ‹_›).elim⟩
  · by_cases hxf : x = f
    · rw [hxf, fundCircuit_single_exchange_removed hB he hf, Matroid.fundCircuit_eq_of_mem hfB,
        Set.sdiff_self]
      ext z; simp only [mem_empty_iff_false, mem_sdiff, mem_singleton_iff, false_iff, not_and]
      rintro rfl; exact fun h ↦ h hf.1
    · by_cases hxB : x ∈ B
      · rw [Matroid.fundCircuit_eq_of_mem hxB, Matroid.fundCircuit_eq_of_mem (Or.inr ⟨hxB, hxf⟩)]
      · by_cases hxE : x ∈ M.E
        · by_cases hfx : f ∈ M.fundCircuit x B
          · obtain ⟨-, hsymm, hsub⟩ :=
              fundCircuit_exchange hB he.1 he.2 hxE hxB (Ne.symm hxe) hf.1 hfx
            ext z; simp only [mem_sdiff]
            exact ⟨fun ⟨hz, hzC₀⟩ ↦ ⟨(hsub hz).1.elim (fun h ↦ (hzC₀ h).elim) id, hzC₀⟩,
              fun ⟨hz, hzC₀⟩ ↦ ⟨hsymm (Or.inr ⟨hz, hzC₀⟩), hzC₀⟩⟩
          · have hC_sub : M.fundCircuit x B ⊆ insert x (insert e (B \ {f})) := fun z hz ↦ by
              rcases M.fundCircuit_subset_insert x B hz with hzx | hzB
              · rw [hzx]; exact mem_insert x _
              · exact mem_insert_of_mem x (Or.inr ⟨hzB, fun hzf ↦ hfx (hzf ▸ hz)⟩)
            rw [(hB.fundCircuit_isCircuit hxE hxB).eq_fundCircuit_of_subset hB'.indep hC_sub]
        · rw [Matroid.fundCircuit_eq_of_notMem_ground hxE,
            Matroid.fundCircuit_eq_of_notMem_ground hxE]

/-- Executing a valid exchange sequence starting from a base yields a base. -/
theorem IsExchangeSeq.isBase {L : List (α × α)} (hB : M.IsBase B)
    (hL : IsExchangeSeq M L B) : M.IsBase (applyExchangeSeq B L) := by
  induction L generalizing B with
  | nil => exact hB
  | cons p L ih => rcases p with ⟨e, f⟩; exact ih (isBase_single_exchange hB hL.1 hL.2.1) hL.2.2

/-- Outside the union of the exchange circuits, `applyExchangeSeq B L` agrees with `B`. -/
theorem IsExchangeSeq.applyExchangeSeq_sdiff_eq {L : List (α × α)} (hL : IsExchangeSeq M L B) :
    applyExchangeSeq B L \ exchangeSeqCircuits M L B = B \ exchangeSeqCircuits M L B := by
  induction L generalizing B with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨e, f⟩
    rw [applyExchangeSeq_cons, exchangeSeqCircuits_cons, sdiff_union_eq_sdiff_sdiff,
      sdiff_union_eq_sdiff_sdiff, sdiff_right_comm _ (M.fundCircuit e B), ih hL.2.2,
      sdiff_right_comm, single_exchange_sdiff_eq (M.mem_fundCircuit e B) hL.2.1.1]

/-- Outside the union of the exchange circuits, every fundamental circuit with respect to
`applyExchangeSeq B L` agrees with the fundamental circuit with respect to `B`. -/
theorem IsExchangeSeq.fundCircuit_sdiff_eq {L : List (α × α)} (hB : M.IsBase B)
    (hL : IsExchangeSeq M L B) (x : α) :
    M.fundCircuit x (applyExchangeSeq B L) \ exchangeSeqCircuits M L B =
      M.fundCircuit x B \ exchangeSeqCircuits M L B := by
  induction L generalizing B with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨e, f⟩
    have hih := ih (isBase_single_exchange hB hL.1 hL.2.1) hL.2.2
    rw [applyExchangeSeq_cons, exchangeSeqCircuits_cons, sdiff_union_eq_sdiff_sdiff,
      sdiff_union_eq_sdiff_sdiff, sdiff_right_comm _ (M.fundCircuit e B), hih,
      sdiff_right_comm, fundCircuit_single_exchange_sdiff_eq hB hL.1 hL.2.1 x]

/-- Any newly gained element in `M.fundCircuit x (applyExchangeSeq B L) \ M.fundCircuit x B`
lies in `exchangeSeqCircuits M L B`. -/
theorem IsExchangeSeq.fundCircuit_sdiff_subset {L : List (α × α)} (hB : M.IsBase B)
    (hL : IsExchangeSeq M L B) (x : α) :
    M.fundCircuit x (applyExchangeSeq B L) \ M.fundCircuit x B ⊆ exchangeSeqCircuits M L B := by
  intro z ⟨hz1, hz2⟩; by_contra hzn
  have hmem : z ∈ M.fundCircuit x (applyExchangeSeq B L) \ exchangeSeqCircuits M L B := ⟨hz1, hzn⟩
  rw [hL.fundCircuit_sdiff_eq hB x] at hmem; exact hz2 hmem.1

/-- An element removed at some step of `L` has its final fundamental circuit contained in
`exchangeSeqCircuits M L B`. -/
theorem IsExchangeSeq.fundCircuit_subset_of_mem_snd {L : List (α × α)} (hB : M.IsBase B)
    (hL : IsExchangeSeq M L B) {e f : α} (hef : (e, f) ∈ L) :
    M.fundCircuit f (applyExchangeSeq B L) ⊆ exchangeSeqCircuits M L B := by
  induction L generalizing B with
  | nil => simp at hef
  | cons p L ih =>
    rcases p with ⟨e₀, f₀⟩
    have hB' := isBase_single_exchange hB hL.1 hL.2.1
    rw [applyExchangeSeq_cons, exchangeSeqCircuits_cons]
    rcases List.mem_cons.mp hef with hhead | htail
    · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
      intro z hz
      by_cases hzn : z ∈ exchangeSeqCircuits M L (insert e (B \ {f}))
      · exact Or.inr hzn
      · have hmem : z ∈ M.fundCircuit f (applyExchangeSeq (insert e (B \ {f})) L) \
            exchangeSeqCircuits M L (insert e (B \ {f})) := ⟨hz, hzn⟩
        rw [hL.2.2.fundCircuit_sdiff_eq hB' f,
          fundCircuit_single_exchange_removed hB hL.1 hL.2.1] at hmem
        exact Or.inl hmem.1
    · exact (ih hB' hL.2.2 htail).trans subset_union_right

/-- Outside `exchangeSeqCircuits M L B`, the auxiliary digraph is preserved by
`applyExchangeSeq B L`. -/
theorem IsExchangeSeq.induceDigraph_eq {L : List (α × α)} (hB : M.IsBase B)
    (hL : IsExchangeSeq M L B) :
    induceDigraph (auxDigraph M (applyExchangeSeq B L)) (M.E \ exchangeSeqCircuits M L B) =
      induceDigraph (auxDigraph M B) (M.E \ exchangeSeqCircuits M L B) := by
  let U := exchangeSeqCircuits M L B; let B' := applyExchangeSeq B L
  have hB_iff : ∀ z ∉ U, z ∈ B' ↔ z ∈ B := fun z hzU ↦
    ⟨fun hz ↦ (hL.applyExchangeSeq_sdiff_eq.subset ⟨hz, hzU⟩).1,
      fun hz ↦ (hL.applyExchangeSeq_sdiff_eq.symm.subset ⟨hz, hzU⟩).1⟩
  ext ⟨u, v⟩; simp only [mem_induceDigraph_iff, mem_auxDigraph_iff, mem_sdiff]; constructor
  · rintro ⟨⟨⟨huE, huB'⟩, hvC', hvu⟩, ⟨-, huU⟩, hvE, hvU⟩
    have hm : v ∈ M.fundCircuit u B' \ U := ⟨hvC', hvU⟩
    rw [hL.fundCircuit_sdiff_eq hB u] at hm
    exact ⟨⟨⟨huE, (hB_iff u huU).not.mp huB'⟩, hm.1, hvu⟩, ⟨huE, huU⟩, hvE, hvU⟩
  · rintro ⟨⟨⟨huE, huB⟩, hvC, hvu⟩, ⟨-, huU⟩, hvE, hvU⟩
    have hm : v ∈ M.fundCircuit u B \ U := ⟨hvC, hvU⟩
    rw [← hL.fundCircuit_sdiff_eq hB u] at hm
    exact ⟨⟨⟨huE, (hB_iff u huU).not.mpr huB⟩, hm.1, hvu⟩, ⟨huE, huU⟩, hvE, hvU⟩

/-- When added and removed elements along `L` are disjoint, `applyExchangeSeq B L` equals the
simultaneous removal and addition of those elements. -/
lemma applyExchangeSeq_eq_of_disjoint (B : Set α) (L : List (α × α))
    (hdj : ∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2) :
    applyExchangeSeq B L = (B \ Prod.snd '' {p | p ∈ L}) ∪ Prod.fst '' {p | p ∈ L} := by
  induction L generalizing B with
  | nil => simp
  | cons p L ih =>
    rcases p with ⟨e, f⟩
    have hdj' : ∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2 :=
      fun p hp q hq ↦ hdj p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    rw [applyExchangeSeq_cons, ih (insert e (B \ {f})) hdj']
    ext z; simp only [mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_image,
      mem_ofPred_eq, List.mem_cons]
    by_cases hze : z = e
    · subst hze
      have he_ns : z ∉ Prod.snd '' {q | q ∈ L} := fun ⟨q, hq, hqe⟩ ↦
        hdj (z, f) (List.mem_cons_self ..) q (List.mem_cons_of_mem _ hq) hqe.symm
      exact iff_of_true (Or.inl ⟨Or.inl rfl, fun ⟨q, hq, hqz⟩ ↦ he_ns ⟨q, hq, hqz⟩⟩)
        (Or.inr ⟨(z, f), Or.inl rfl, rfl⟩)
    · constructor
      · rintro (⟨rfl | ⟨hzB, hzf⟩, h2⟩ | ⟨q, hq, hqz⟩)
        · exact (hze rfl).elim
        · exact Or.inl ⟨hzB, fun ⟨q, hq, hqz⟩ ↦
            hq.elim (fun heq ↦ hzf (hqz ▸ congrArg Prod.snd heq)) (fun hqL ↦ h2 ⟨q, hqL, hqz⟩)⟩
        · exact Or.inr ⟨q, Or.inr hq, hqz⟩
      · rintro (⟨hzB, hnsnd⟩ | ⟨q, hq, hqz⟩)
        · exact Or.inl ⟨Or.inr ⟨hzB, fun hzf ↦ hnsnd ⟨(e, f), Or.inl rfl, hzf.symm⟩⟩,
            fun ⟨q, hqL, hqz⟩ ↦ hnsnd ⟨q, Or.inr hqL, hqz⟩⟩
        · exact Or.inr ⟨q, hq.elim (fun heq ↦ (hze (hqz ▸ congrArg Prod.fst heq)).elim) id, hqz⟩

end BaseExchangeSeq

section SinglePathExchange

variable {α : Type*} {M N : Matroid α} {B_M B_N : Set α} {A : Set (α × α)} {P : List α} {e : α}

/-- Simultaneous base exchange `B_M ∘_L A` along arcs `A ∩ auxDigraph M B_M`: remove the heads
and add the tails. -/
def applyArcsLeft (M : Matroid α) (B_M : Set α) (A : Set (α × α)) : Set α :=
  (B_M \ Prod.snd '' (A ∩ auxDigraph M B_M)) ∪ Prod.fst '' (A ∩ auxDigraph M B_M)

lemma applyArcsLeft_def (M : Matroid α) (B_M : Set α) (A : Set (α × α)) :
    applyArcsLeft M B_M A =
      (B_M \ Prod.snd '' (A ∩ auxDigraph M B_M)) ∪ Prod.fst '' (A ∩ auxDigraph M B_M) := rfl

/-- Simultaneous base exchange `B_N ∘_R A` along arcs `A ∩ revDigraph (auxDigraph N B_N)`:
remove the tails and add the heads (equivalently `applyArcsLeft N B_N (revDigraph A)`). -/
def applyArcsRight (N : Matroid α) (B_N : Set α) (A : Set (α × α)) : Set α :=
  applyArcsLeft N B_N (revDigraph A)

lemma applyArcsRight_def (N : Matroid α) (B_N : Set α) (A : Set (α × α)) :
    applyArcsRight N B_N A = applyArcsLeft N B_N (revDigraph A) := rfl

lemma applyArcsRight_listArcs (N : Matroid α) (B_N : Set α) (P : List α) :
    applyArcsRight N B_N (listArcs P) = applyArcsLeft N B_N (listArcs P.reverse) := by
  rw [applyArcsRight_def, listArcs_reverse]

private lemma isDirPath_pairDigraph_reverse (hP : IsDirPath (pairDigraph M N B_M B_N) P) :
    IsDirPath (pairDigraph N M B_N B_M) P.reverse :=
  revDigraph_pairDigraph M N B_M B_N ▸ hP.reverse

private lemma shortcutFree_pairDigraph_reverse (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) :
    ShortcutFree (pairDigraph N M B_N B_M) P.reverse :=
  revDigraph_pairDigraph M N B_M B_N ▸ hsf.reverse

/-- For a shortcut-free directed path `P` in `pairDigraph M N B_M B_N`, the arcs of `P` in
`auxDigraph M B_M` ordered in reverse path-order form a valid `IsExchangeSeq` producing
`applyArcsLeft M B_M (listArcs P)`, whose step fundamental circuits `exchangeSeqCircuitSet M L B_M`
are literally `(fun a ↦ M.fundCircuit a.1 B_M) '' (listArcs P ∩ auxDigraph M B_M)`. -/
theorem exists_isExchangeSeq_of_shortcutFree_path (hBM : M.IsBase B_M)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) :
    ∃ L : List (α × α),
      {p | p ∈ L} = listArcs P ∩ auxDigraph M B_M ∧
      IsExchangeSeq M L B_M ∧
      applyExchangeSeq B_M L = applyArcsLeft M B_M (listArcs P) ∧
      exchangeSeqCircuitSet M L B_M =
        (fun a : α × α ↦ M.fundCircuit a.1 B_M) '' (listArcs P ∩ auxDigraph M B_M) ∧
      exchangeSeqCircuits M L B_M =
        ⋃ a ∈ listArcs P ∩ auxDigraph M B_M, M.fundCircuit a.1 B_M := by
  classical
  cases P with
  | nil => exact (hP.nonempty rfl).elim
  | cons u rest =>
    induction rest generalizing u with
    | nil => refine ⟨[], ?_, trivial, ?_, ?_, ?_⟩ <;> simp [applyArcsLeft, listArcs]
    | cons v vs ih =>
      have hP' := hP.tail (List.cons_ne_nil v vs)
      obtain ⟨L', hL'set, hL'seq, hL'app, hL'cset, hL'circ⟩ := ih v hP' hsf.tail
      have hL'_mem : ∀ p ∈ L', p ∈ listArcs (v :: vs) ∩ auxDigraph M B_M := fun p hp ↦ by
        rw [← hL'set]; exact hp
      have hL'_dj : ∀ p ∈ L', ∀ q ∈ L', p.1 ≠ q.2 := fun p hp q hq hpeq ↦
        (hL'_mem p hp).2.1.2 (hpeq ▸ (M.fundCircuit_subset_insert q.1 B_M
          (hL'_mem q hq).2.2.1).resolve_left (hL'_mem q hq).2.2.2)
      by_cases huv : (u, v) ∈ auxDigraph M B_M
      · let B'' := applyExchangeSeq B_M L'
        have hB'' : M.IsBase B'' := hL'seq.isBase hBM
        have hu_not_B'' : u ∉ B'' := by
          dsimp [B'']; rw [applyExchangeSeq_eq_of_disjoint B_M L' hL'_dj]
          rintro (⟨huB, -⟩ | ⟨p, hp, hpu⟩)
          · exact huv.1.2 huB
          · exact (List.nodup_cons.mp hP.nodup).1
              (hpu ▸ (listArcs_subset_vertices (hL'_mem p hp).1).1)
        have hC_eq : M.fundCircuit u B'' = M.fundCircuit u B_M := by
          refine ((hBM.fundCircuit_isCircuit huv.1.1 huv.1.2).eq_fundCircuit_of_subset
            hB''.indep fun z hz ↦ ?_).symm
          rcases M.fundCircuit_subset_insert u B_M hz with hzu | hzB
          · rw [hzu]; exact mem_insert u _
          · refine mem_insert_of_mem u ?_
            dsimp [B'']; rw [applyExchangeSeq_eq_of_disjoint B_M L' hL'_dj]
            refine Or.inl ⟨hzB, ?_⟩
            rintro ⟨q, hq, hqz⟩
            obtain ⟨k, hk, hqk⟩ := mem_listArcs_iff_exists_index.mp (hL'_mem q hq).1
            have hk2 : k + 2 < (u :: v :: vs).length := by simp at hk ⊢; omega
            have harc : ((u :: v :: vs)[0], (u :: v :: vs)[k + 2]'hk2) ∈
                pairDigraph M N B_M B_N := by
              rw [show (u :: v :: vs)[k + 2]'hk2 = z by rw [← hqz, hqk]; rfl]
              exact mem_pairDigraph_iff_mem.mpr (Or.inl ⟨huv.1, hz, fun h ↦ huv.1.2 (h ▸ hzB)⟩)
            exact hsf ⟨0, by simp⟩ ⟨k + 2, hk2⟩ (by simp) harc
        let L := L' ++ [(u, v)]
        have hLset : {p | p ∈ L} = listArcs (u :: v :: vs) ∩ auxDigraph M B_M := by
          ext p; simp only [L, mem_ofPred_eq, List.mem_append, mem_inter_iff, mem_listArcs_iff,
            List.tail_cons, List.zip_cons_cons, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun h ↦ h.elim (fun hp ↦ ⟨Or.inr (hL'_mem p hp).1, (hL'_mem p hp).2⟩)
              (fun hp ↦ by rw [hp]; exact ⟨Or.inl rfl, huv⟩),
            fun ⟨hp, hpM⟩ ↦ hp.elim (fun h ↦ Or.inr h) fun h ↦
              Or.inl (by change p ∈ {q | q ∈ L'}; rw [hL'set]; exact ⟨h, hpM⟩)⟩
        have hL_dj : ∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2 := fun p hp q hq hpeq ↦ by
          have hpM : p ∈ auxDigraph M B_M :=
            (show p ∈ listArcs (u :: v :: vs) ∩ auxDigraph M B_M by rw [← hLset]; exact hp).2
          have hqM : q ∈ auxDigraph M B_M :=
            (show q ∈ listArcs (u :: v :: vs) ∩ auxDigraph M B_M by rw [← hLset]; exact hq).2
          exact hpM.1.2 (hpeq ▸ (M.fundCircuit_subset_insert q.1 B_M hqM.2.1).resolve_left hqM.2.2)
        refine ⟨L, hLset, hL'seq.append ⟨⟨huv.1.1, hu_not_B''⟩, hC_eq ▸ huv.2, trivial⟩,
          ?_, ?_, ?_⟩
        · rw [applyExchangeSeq_eq_of_disjoint B_M L hL_dj, hLset, applyArcsLeft_def]
        · rw [exchangeSeqCircuitSet_append, hL'cset]
          change (fun a : α × α ↦ M.fundCircuit a.1 B_M) ''
              (listArcs (v :: vs) ∩ auxDigraph M B_M) ∪
              insert (M.fundCircuit u B'') ∅ =
            (fun a : α × α ↦ M.fundCircuit a.1 B_M) ''
              (listArcs (u :: v :: vs) ∩ auxDigraph M B_M)
          rw [hC_eq]; ext C
          simp only [mem_union, mem_image, mem_inter_iff, mem_listArcs_iff, List.tail_cons,
            List.zip_cons_cons, List.mem_cons, mem_insert_iff, mem_empty_iff_false, or_false]
          exact ⟨fun h ↦ h.elim (fun ⟨a, ⟨h1, h2⟩, hC⟩ ↦ ⟨a, ⟨Or.inr h1, h2⟩, hC⟩)
              fun hC ↦ ⟨(u, v), ⟨Or.inl rfl, huv⟩, hC.symm⟩,
            fun ⟨a, ⟨h1, h2⟩, hC⟩ ↦ h1.elim
              (fun heq ↦ Or.inr (by rw [← hC, heq]))
              fun ha ↦ Or.inl ⟨a, ⟨ha, h2⟩, hC⟩⟩
        · rw [exchangeSeqCircuits_append, hL'circ]
          change (⋃ a ∈ listArcs (v :: vs) ∩ auxDigraph M B_M, M.fundCircuit a.1 B_M) ∪
              (M.fundCircuit u B'' ∪ ∅) =
            ⋃ a ∈ listArcs (u :: v :: vs) ∩ auxDigraph M B_M, M.fundCircuit a.1 B_M
          rw [hC_eq, union_empty]; ext z
          simp only [mem_union, mem_iUnion, mem_inter_iff, mem_listArcs_iff, List.tail_cons,
            List.zip_cons_cons, List.mem_cons]
          exact ⟨fun h ↦ h.elim (fun ⟨a, ⟨h1, h2⟩, hz⟩ ↦ ⟨a, ⟨Or.inr h1, h2⟩, hz⟩)
              fun hz ↦ ⟨(u, v), ⟨Or.inl rfl, huv⟩, hz⟩,
            fun ⟨a, ⟨h1, h2⟩, hz⟩ ↦ h1.elim (fun heq ↦ Or.inr (by rw [heq] at hz; exact hz))
              fun ha ↦ Or.inl ⟨a, ⟨ha, h2⟩, hz⟩⟩
      · have hset : listArcs (u :: v :: vs) ∩ auxDigraph M B_M =
            listArcs (v :: vs) ∩ auxDigraph M B_M := by
          ext a; simp only [mem_inter_iff, mem_listArcs_iff, List.tail_cons, List.zip_cons_cons,
            List.mem_cons]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.elim (fun heq ↦ (huv (heq ▸ h2)).elim) id, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
        refine ⟨L', hL'set.trans hset.symm, hL'seq, ?_, ?_, ?_⟩
        · rw [hL'app, applyArcsLeft_def, applyArcsLeft_def, hset]
        · rw [hL'cset, hset]
        · rw [hL'circ, hset]

/-- Right-side exchange-sequence realization along a shortcut-free directed path `P` in
`pairDigraph M N B_M B_N`: the reversed arcs of `listArcs P ∩ revDigraph (auxDigraph N B_N)`
ordered in path-order form a valid `IsExchangeSeq` in `N` producing
`applyArcsRight N B_N (listArcs P)` whose step fundamental circuits are literally the `N`-escorting
circuits `(fun a ↦ N.fundCircuit a.2 B_N) '' (listArcs P ∩ revDigraph (auxDigraph N B_N))`. -/
theorem exists_isExchangeSeq_right_of_shortcutFree_path (hBN : N.IsBase B_N)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) :
    ∃ L : List (α × α),
      {p | p ∈ L} = Prod.swap '' (listArcs P ∩ revDigraph (auxDigraph N B_N)) ∧
      IsExchangeSeq N L B_N ∧
      applyExchangeSeq B_N L = applyArcsRight N B_N (listArcs P) ∧
      exchangeSeqCircuitSet N L B_N =
        (fun a : α × α ↦ N.fundCircuit a.2 B_N) ''
          (listArcs P ∩ revDigraph (auxDigraph N B_N)) ∧
      exchangeSeqCircuits N L B_N =
        ⋃ a ∈ listArcs P ∩ revDigraph (auxDigraph N B_N), N.fundCircuit a.2 B_N := by
  obtain ⟨L, hLset, hseq, happ, hcset, hcirc⟩ :=
    exists_isExchangeSeq_of_shortcutFree_path hBN (isDirPath_pairDigraph_reverse hP)
      (shortcutFree_pairDigraph_reverse hsf)
  have hswap_eq : listArcs P.reverse ∩ auxDigraph N B_N =
      Prod.swap '' (listArcs P ∩ revDigraph (auxDigraph N B_N)) := by
    ext ⟨u, v⟩
    simp only [mem_inter_iff, listArcs_reverse, mem_revDigraph_iff, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨v, u, ⟨h1, h2⟩, rfl, rfl⟩,
      fun ⟨a, b, ⟨h1, h2⟩, ha, hb⟩ ↦ ⟨ha ▸ hb ▸ h1, ha ▸ hb ▸ h2⟩⟩
  refine ⟨L, hLset.trans hswap_eq, hseq, ?_, ?_, ?_⟩
  · rw [happ, applyArcsRight_listArcs]
  · rw [hcset, hswap_eq, image_image]
    rfl
  · rw [hcirc, hswap_eq, biUnion_image]
    rfl

/-- Base preservation on the left along a shortcut-free directed path. -/
theorem isBase_applyArcsLeft_path (hBM : M.IsBase B_M)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) :
    M.IsBase (applyArcsLeft M B_M (listArcs P)) := by
  obtain ⟨L, -, hseq, happ, -, -⟩ := exists_isExchangeSeq_of_shortcutFree_path hBM hP hsf
  rw [← happ]; exact hseq.isBase hBM

/-- Base preservation on the right along a shortcut-free directed path. -/
theorem isBase_applyArcsRight_path (hBN : N.IsBase B_N)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) :
    N.IsBase (applyArcsRight N B_N (listArcs P)) := by
  rw [applyArcsRight_listArcs]
  exact isBase_applyArcsLeft_path hBN (isDirPath_pairDigraph_reverse hP)
    (shortcutFree_pairDigraph_reverse hsf)

/-- Simultaneous base preservation on both sides along a shortcut-free directed path. -/
theorem isBase_applyArcs_path (hBM : M.IsBase B_M) (hBN : N.IsBase B_N)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) :
    M.IsBase (applyArcsLeft M B_M (listArcs P)) ∧
      N.IsBase (applyArcsRight N B_N (listArcs P)) :=
  ⟨isBase_applyArcsLeft_path hBM hP hsf, isBase_applyArcsRight_path hBN hP hsf⟩

/-- Fundamental-circuit gain bound on the left after exchanging along a shortcut-free path. -/
theorem fundCircuit_applyArcsLeft_sdiff_subset (hBM : M.IsBase B_M)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) (e : α) :
    M.fundCircuit e (applyArcsLeft M B_M (listArcs P)) \ M.fundCircuit e B_M ⊆
      pathEscortUnion M N B_M B_N P := by
  obtain ⟨L, -, hseq, happ, -, hcirc⟩ := exists_isExchangeSeq_of_shortcutFree_path hBM hP hsf
  rw [← happ]
  refine (hseq.fundCircuit_sdiff_subset hBM e).trans ?_
  rw [hcirc]; intro x hx; obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
  exact mem_pathEscortUnion_iff.mpr ⟨a, ha.1, mem_arcEscortUnion_iff.mpr (Or.inl ⟨ha.2, hxa⟩)⟩

/-- Fundamental-circuit gain bound on the right after exchanging along a shortcut-free path. -/
theorem fundCircuit_applyArcsRight_sdiff_subset (hBN : N.IsBase B_N)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) (e : α) :
    N.fundCircuit e (applyArcsRight N B_N (listArcs P)) \ N.fundCircuit e B_N ⊆
      pathEscortUnion M N B_M B_N P := by
  rw [applyArcsRight_listArcs, ← pathEscortUnion_reverse]
  exact fundCircuit_applyArcsLeft_sdiff_subset hBN (isDirPath_pairDigraph_reverse hP)
    (shortcutFree_pairDigraph_reverse hsf) e

/-- Every deleted element `e ∈ B_M \ applyArcsLeft M B_M (listArcs P)` has its new fundamental
circuit contained in `pathEscortUnion M N B_M B_N P`. -/
theorem fundCircuit_applyArcsLeft_subset_of_deleted (hBM : M.IsBase B_M)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P)
    (he : e ∈ B_M \ applyArcsLeft M B_M (listArcs P)) :
    M.fundCircuit e (applyArcsLeft M B_M (listArcs P)) ⊆ pathEscortUnion M N B_M B_N P := by
  obtain ⟨L, hLset, hseq, happ, -, hcirc⟩ := exists_isExchangeSeq_of_shortcutFree_path hBM hP hsf
  have he_del : e ∈ Prod.snd '' (listArcs P ∩ auxDigraph M B_M) := by
    by_contra hnot; exact he.2 (Or.inl ⟨he.1, hnot⟩)
  obtain ⟨a, ha, rfl⟩ := he_del
  have haL : a ∈ L := by change a ∈ {p | p ∈ L}; rw [hLset]; exact ha
  rw [← happ]
  refine (hseq.fundCircuit_subset_of_mem_snd hBM haL).trans ?_
  rw [hcirc]; intro x hx; obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
  exact mem_pathEscortUnion_iff.mpr ⟨b, hb.1, mem_arcEscortUnion_iff.mpr (Or.inl ⟨hb.2, hxb⟩)⟩

/-- Every deleted element `e ∈ B_N \ applyArcsRight N B_N (listArcs P)` has its new fundamental
circuit contained in `pathEscortUnion M N B_M B_N P`. -/
theorem fundCircuit_applyArcsRight_subset_of_deleted (hBN : N.IsBase B_N)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P)
    (he : e ∈ B_N \ applyArcsRight N B_N (listArcs P)) :
    N.fundCircuit e (applyArcsRight N B_N (listArcs P)) ⊆ pathEscortUnion M N B_M B_N P := by
  rw [applyArcsRight_listArcs, ← pathEscortUnion_reverse]
  exact fundCircuit_applyArcsLeft_subset_of_deleted hBN (isDirPath_pairDigraph_reverse hP)
    (shortcutFree_pairDigraph_reverse hsf) (by rw [← applyArcsRight_listArcs]; exact he)

/-- Auxiliary-digraph preservation on the left outside `pathEscortUnion M N B_M B_N P`. -/
theorem induceDigraph_applyArcsLeft_eq (hBM : M.IsBase B_M)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) :
    induceDigraph (auxDigraph M (applyArcsLeft M B_M (listArcs P)))
        (M.E \ pathEscortUnion M N B_M B_N P) =
      induceDigraph (auxDigraph M B_M) (M.E \ pathEscortUnion M N B_M B_N P) := by
  obtain ⟨L, -, hseq, happ, -, hcirc⟩ := exists_isExchangeSeq_of_shortcutFree_path hBM hP hsf
  have hcirc_sub : exchangeSeqCircuits M L B_M ⊆ pathEscortUnion M N B_M B_N P := by
    rw [hcirc]; intro x hx; obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    exact mem_pathEscortUnion_iff.mpr ⟨a, ha.1, mem_arcEscortUnion_iff.mpr (Or.inl ⟨ha.2, hxa⟩)⟩
  rw [← happ]
  exact induceDigraph_eq_of_subset (hseq.induceDigraph_eq hBM) (sdiff_subset_sdiff_right hcirc_sub)

/-- Auxiliary-digraph preservation on the right outside `pathEscortUnion M N B_M B_N P`. -/
theorem induceDigraph_applyArcsRight_eq (hBN : N.IsBase B_N)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) :
    induceDigraph (auxDigraph N (applyArcsRight N B_N (listArcs P)))
        (N.E \ pathEscortUnion M N B_M B_N P) =
      induceDigraph (auxDigraph N B_N) (N.E \ pathEscortUnion M N B_M B_N P) := by
  rw [applyArcsRight_listArcs, ← pathEscortUnion_reverse]
  exact induceDigraph_applyArcsLeft_eq hBN (isDirPath_pairDigraph_reverse hP)
    (shortcutFree_pairDigraph_reverse hsf)

/-- Auxiliary-digraph preservation on both sides outside `pathEscortUnion M N B_M B_N P`. -/
theorem induceDigraph_applyArcs_eq (hBM : M.IsBase B_M) (hBN : N.IsBase B_N)
    (hP : IsDirPath (pairDigraph M N B_M B_N) P)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) :
    induceDigraph (auxDigraph M (applyArcsLeft M B_M (listArcs P)))
        (M.E \ pathEscortUnion M N B_M B_N P) =
      induceDigraph (auxDigraph M B_M) (M.E \ pathEscortUnion M N B_M B_N P) ∧
    induceDigraph (auxDigraph N (applyArcsRight N B_N (listArcs P)))
        (N.E \ pathEscortUnion M N B_M B_N P) =
      induceDigraph (auxDigraph N B_N) (N.E \ pathEscortUnion M N B_M B_N P) :=
  ⟨induceDigraph_applyArcsLeft_eq hBM hP hsf, induceDigraph_applyArcsRight_eq hBN hP hsf⟩

end SinglePathExchange

end Papers.arxiv_2501_04342
