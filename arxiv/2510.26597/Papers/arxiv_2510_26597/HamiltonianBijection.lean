module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Bijections Between
   Smirnov Words and Hamiltonian Cycles in Complete Multipartite Graphs", arXiv:2510.26597,
   https://arxiv.org/abs/2510.26597v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26597.AdmissibleWords
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bijections Between Admissible Words and Hamiltonian Cycles

Formalization of Section 4 and Section 6 (`th:bij`, `cor:Hm`, `th:K-nonuniform`, Remark 1 for
`K_{p,q,r}`, and `cor:directed`) of El-Mehdi Mehiri, *Bijections Between Smirnov Words and
Hamiltonian Cycles in Complete Multipartite Graphs* (`arXiv:2510.26597v2`).

## Main declarations

- **Canonical graph carriers & Mathlib bridges**:
  `Papers.arxiv_2510_26597.HamiltonianPathDistinctParts`,
  `Papers.arxiv_2510_26597.DirectedHamiltonianCycle`,
  `Papers.arxiv_2510_26597.UndirectedHamiltonianCycle`,
  `Papers.arxiv_2510_26597.directedHamiltonianCycleEquivWalkQuotient`,
  `Papers.arxiv_2510_26597.undirectedHamiltonianCycleEquivWalkEdgeSet`,
  `Papers.arxiv_2510_26597.directedCycleEquivBoolProdUndirectedCycle`.
- **Cycle counts**: `Papers.arxiv_2510_26597.HNonuniform`, `Papers.arxiv_2510_26597.H`,
  `Papers.arxiv_2510_26597.HDirNonuniform`, `Papers.arxiv_2510_26597.HDir`,
  `Papers.arxiv_2510_26597.H_eq_HNonuniform`,
  `Papers.arxiv_2510_26597.HDir_eq_HDirNonuniform`.
- **Theorem 2 (`th:bij`)**:
  `Papers.arxiv_2510_26597.admissibleWordNonuniformEquivHamiltonianPath`,
  `Papers.arxiv_2510_26597.admissibleWordEquivHamiltonianPath`.
- **Exact enumeration formulas**:
  `Papers.arxiv_2510_26597.admissibleWordNonuniformEquivProdDirectedCycle`,
  `Papers.arxiv_2510_26597.HDirNonuniform_eq_two_mul_HNonuniform`,
  `Papers.arxiv_2510_26597.HDirNonuniform_mul_sum_eq`,
  `Papers.arxiv_2510_26597.HDirNonuniform_eq_div`,
  `Papers.arxiv_2510_26597.HNonuniform_mul_eq`,
  `Papers.arxiv_2510_26597.HNonuniform_eq_div`,
  `Papers.arxiv_2510_26597.H_eq_W_div`,
  `Papers.arxiv_2510_26597.H_eq_S_mul_factorial_pow_div`,
  `Papers.arxiv_2510_26597.H_tripartite_eq`.
- **Small cases & `N = 2` boundary counterexamples**:
  `Papers.arxiv_2510_26597.H_two_one_eq_zero`, `Papers.arxiv_2510_26597.HDir_two_one_eq_zero`,
  `Papers.arxiv_2510_26597.cor_Hm_two_one_counterexample`,
  `Papers.arxiv_2510_26597.cor_directed_two_one_counterexample`,
  `Papers.arxiv_2510_26597.S_two`, `Papers.arxiv_2510_26597.H_two_eq`,
  `Papers.arxiv_2510_26597.H_two_two`.

## Source correspondence

- `main.tex`: Section 4 and Section 6 (`\label{th:K-nonuniform}`, Remark 1).

## Formalization Notes

In `arXiv:2510.26597v2`, Corollary 1 (`eq:Hm`), Theorem 3 (`eq:H-nonuniform`), and Corollary 3
(`cor:directed`) omit the `N ≥ 3` condition (when `m ≥ 2` and `n_i ≥ 1`): for `K_{1,1}`
(`m = 2, n = 1`), `S_2(1) = 2` while `H_2(1) = H^\rightarrow(1,1) = 0`, contradicting `1/2`
and `1` given by those formulas (`cor_Hm_two_one_counterexample`,
`cor_directed_two_one_counterexample`).
-/

public section

namespace Papers.arxiv_2510_26597

section WalkHelpers

private def walkOfFn {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ (a l : ℕ), (∀ i, i < l → G.Adj (f (a + i)) (f (a + i + 1))) →
      G.Walk (f a) (f (a + l))
  | _, 0, _ => SimpleGraph.Walk.nil
  | a, l + 1, hadj =>
    SimpleGraph.Walk.cons (hadj 0 (Nat.succ_pos l))
      ((walkOfFn f (a + 1) l fun i hi ↦ by
        have h := hadj (i + 1) (Nat.succ_lt_succ hi)
        rwa [show a + 1 + i = a + (i + 1) by omega]).copy rfl (by congr 1; omega))

private lemma walkOfFn_length {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (a l : ℕ) (hadj : ∀ i, i < l → G.Adj (f (a + i)) (f (a + i + 1))) :
    (walkOfFn f a l hadj).length = l := by
  induction l generalizing a <;> simp [walkOfFn, *]

private lemma walkOfFn_getVert {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (a l : ℕ) (hadj : ∀ i, i < l → G.Adj (f (a + i)) (f (a + i + 1)))
    {j : ℕ} (hj : j ≤ l) :
    (walkOfFn f a l hadj).getVert j = f (a + j) := by
  induction l generalizing a j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [walkOfFn]
  | succ l ih =>
    cases j with
    | zero => simp [walkOfFn]
    | succ j =>
      simp only [walkOfFn, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_copy]
      rw [ih (a + 1) _ (by omega)]; congr 1; omega

private noncomputable def finStepPerm (N : ℕ) [NeZero N] : Equiv.Perm (Fin N) :=
  ⟨fun j ↦ j + 1, fun j ↦ j - 1, fun j ↦ add_sub_cancel_right j 1, fun j ↦ sub_add_cancel j 1⟩

private lemma finStepPerm_pow_apply {N : ℕ} [NeZero N] (j : Fin N) (r : ℕ) :
    (((finStepPerm N) ^ r) j).1 = (j.1 + r) % N := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((finStepPerm N ^ r) j) + 1).1 = (j.1 + (r + 1)) % N
    rw [Fin.val_add, ih, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

private lemma stepPermConj_pow {N : ℕ} [NeZero N] {V : Type*} (e : Fin N ≃ V)
    (r : ℕ) (i : Fin N) :
    ((e.symm.trans ((finStepPerm N).trans e)) ^ r) (e i) = e (((finStepPerm N) ^ r) i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    simp [Equiv.symm_apply_apply]

end WalkHelpers

section CanonicalGraphCarriers

/-- A Hamiltonian path in `G` whose endpoints lie in distinct parts under `part : V → ι`. -/
structure HamiltonianPathDistinctParts {V ι : Type*} [DecidableEq V]
    (part : V → ι) (G : SimpleGraph V) : Type _ where
  /-- The starting vertex of the Hamiltonian path. -/
  fst : V
  /-- The ending vertex of the Hamiltonian path. -/
  snd : V
  /-- The underlying Hamiltonian walk from `fst` to `snd`. -/
  walk : G.Walk fst snd
  /-- The walk visits every vertex of `G` exactly once. -/
  isHamiltonian : walk.IsHamiltonian
  /-- The starting and ending vertices lie in distinct parts. -/
  distinctParts : part fst ≠ part snd

/-- Two `HamiltonianPathDistinctParts` with equal walk supports are equal. -/
@[ext]
theorem HamiltonianPathDistinctParts.ext {V ι : Type*} [DecidableEq V] {part : V → ι}
    {G : SimpleGraph V} {p q : HamiltonianPathDistinctParts part G}
    (h : p.walk.support = q.walk.support) : p = q := by
  have hfst : p.fst = q.fst := by rw [← p.walk.head_support, ← q.walk.head_support]; simp [h]
  have hsnd : p.snd = q.snd := by
    rw [← p.walk.getLast_support, ← q.walk.getLast_support]; simp [h]
  rcases p with ⟨u₁, v₁, w₁, hw₁, hd₁⟩
  rcases q with ⟨u₂, v₂, w₂, hw₂, hd₂⟩
  dsimp only at hfst hsnd h
  subst hfst; subst hsnd; congr 1
  exact SimpleGraph.Walk.ext_support h

/-- Decidable equality on `HamiltonianPathDistinctParts` via walk support equality. -/
instance {V ι : Type*} [DecidableEq V] (part : V → ι) (G : SimpleGraph V) :
    DecidableEq (HamiltonianPathDistinctParts part G) := fun p q ↦
  decidable_of_iff (p.walk.support = q.walk.support)
    ⟨HamiltonianPathDistinctParts.ext, fun h ↦ congrArg (fun x ↦ x.walk.support) h⟩

/-- Fintype instance on `HamiltonianPathDistinctParts` when `V` is finite. -/
noncomputable instance {V ι : Type*} [DecidableEq V] [Fintype V]
    (part : V → ι) (G : SimpleGraph V) : Fintype (HamiltonianPathDistinctParts part G) :=
  @Fintype.ofFinite _ <| Finite.of_injective
    (fun (p : HamiltonianPathDistinctParts part G) (k : Fin (Fintype.card V)) ↦
      p.walk.getVert k.1)
    fun p q hpq ↦ HamiltonianPathDistinctParts.ext <| List.ext_getElem
      (by rw [p.isHamiltonian.length_support, q.isHamiltonian.length_support])
      fun i hi₁ _ ↦ by
        rw [p.isHamiltonian.length_support] at hi₁
        rw [SimpleGraph.Walk.support_getElem_eq_getVert,
          SimpleGraph.Walk.support_getElem_eq_getVert]
        exact congrFun hpq ⟨i, hi₁⟩

/-- Transport `HamiltonianPathDistinctParts` along a part-compatible graph isomorphism. -/
def HamiltonianPathDistinctParts.congr {V₁ V₂ ι₁ ι₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {part₁ : V₁ → ι₁} {part₂ : V₂ → ι₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (hpart : ∀ u v : V₁, part₁ u ≠ part₁ v ↔ part₂ (e u) ≠ part₂ (e v)) :
    HamiltonianPathDistinctParts part₁ G₁ ≃ HamiltonianPathDistinctParts part₂ G₂ where
  toFun p :=
    { fst := e p.fst, snd := e p.snd, walk := p.walk.map e.toHom
      isHamiltonian := p.isHamiltonian.map e.bijective
      distinctParts := (hpart p.fst p.snd).1 p.distinctParts }
  invFun q :=
    { fst := e.symm q.fst, snd := e.symm q.snd, walk := q.walk.map e.symm.toHom
      isHamiltonian := q.isHamiltonian.map e.symm.bijective
      distinctParts := (hpart (e.symm q.fst) (e.symm q.snd)).2 <| by simpa using q.distinctParts }
  left_inv p := by
    apply HamiltonianPathDistinctParts.ext; dsimp only
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]; simp [Function.comp_def]
  right_inv q := by
    apply HamiltonianPathDistinctParts.ext; dsimp only
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]; simp [Function.comp_def]

/-- A directed Hamiltonian cycle in `G`, represented by its cyclic successor permutation `next`
on a finite vertex set of size at least `3`. -/
@[ext]
structure DirectedHamiltonianCycle {V : Type*} (G : SimpleGraph V) : Type _ where
  /-- The cyclic successor permutation sending each vertex to the next vertex along the cycle. -/
  next : Equiv.Perm V
  /-- Every cycle has at least three vertices. -/
  three_le_card : 3 ≤ Nat.card V
  /-- Each vertex is adjacent in `G` to its successor. -/
  adj_next : ∀ v : V, G.Adj v (next v)
  /-- Iterating `next` traverses all vertices in a single orbit. -/
  single_orbit : ∀ u v : V, ∃ k : ℕ, (next ^ k) u = v

/-- Fintype instance on `DirectedHamiltonianCycle` when `V` is finite. -/
noncomputable instance {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (DirectedHamiltonianCycle G) := by
  classical
  exact @Fintype.ofFinite _ (Finite.of_injective DirectedHamiltonianCycle.next
    fun _ _ h ↦ DirectedHamiltonianCycle.ext h)

/-- Reverse the orientation of a directed Hamiltonian cycle. -/
def DirectedHamiltonianCycle.reverse {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) : DirectedHamiltonianCycle G where
  next := d.next.symm
  three_le_card := d.three_le_card
  adj_next v := by
    have h := d.adj_next (d.next.symm v)
    simp only [Equiv.apply_symm_apply] at h; exact h.symm
  single_orbit u v := by
    obtain ⟨k, hk⟩ := d.single_orbit v u
    refine ⟨k, ?_⟩
    have hinv : d.next.symm = d.next⁻¹ := rfl
    rw [hinv, inv_pow, ← hk, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-- Reversal of a directed Hamiltonian cycle is an involution. -/
@[simp]
theorem DirectedHamiltonianCycle.reverse_reverse {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) : d.reverse.reverse = d :=
  DirectedHamiltonianCycle.ext (Equiv.symm_symm d.next)

private def DirectedHamiltonianCycle.mapIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (d : DirectedHamiltonianCycle G₁) :
    DirectedHamiltonianCycle G₂ where
  next := e.symm.toEquiv.trans (d.next.trans e.toEquiv)
  three_le_card := by simpa [Nat.card_congr e.toEquiv] using d.three_le_card
  adj_next v := by
    change G₂.Adj v (e (d.next (e.symm v)))
    have h := d.adj_next (e.symm v)
    rwa [← e.map_adj_iff, e.apply_symm_apply] at h
  single_orbit u v := by
    have hconj : ∀ k : ℕ, (e.symm.toEquiv.trans (d.next.trans e.toEquiv) ^ k) u =
        e ((d.next ^ k) (e.symm u)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; simp
    obtain ⟨k, hk⟩ := d.single_orbit (e.symm u) (e.symm v)
    exact ⟨k, by rw [hconj k, hk, e.apply_symm_apply]⟩

/-- Transport a directed Hamiltonian cycle along a graph isomorphism. -/
def DirectedHamiltonianCycle.congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : DirectedHamiltonianCycle G₁ ≃ DirectedHamiltonianCycle G₂ where
  toFun := DirectedHamiltonianCycle.mapIso e
  invFun := DirectedHamiltonianCycle.mapIso e.symm
  left_inv d := by ext v; simp [DirectedHamiltonianCycle.mapIso]
  right_inv d := by ext v; simp [DirectedHamiltonianCycle.mapIso]

/-- No directed Hamiltonian cycle exists when `Fintype.card V < 3`. -/
theorem DirectedHamiltonianCycle.isEmpty_of_card_lt_three {V : Type*} [Fintype V]
    (h : Fintype.card V < 3) (G : SimpleGraph V) : IsEmpty (DirectedHamiltonianCycle G) :=
  ⟨fun d ↦ by have := d.three_le_card; rw [Nat.card_eq_fintype_card] at this; omega⟩

private lemma DirectedHamiltonianCycle.finite {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) : Finite V :=
  Nat.finite_of_card_ne_zero (by have := d.three_le_card; omega)

private lemma DirectedHamiltonianCycle.nonempty {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) : Nonempty V :=
  (Nat.card_pos_iff.mp (by have := d.three_le_card; omega)).1

private lemma DirectedHamiltonianCycle.isCycleOn_univ {V : Type*} [Fintype V]
    {G : SimpleGraph V} (d : DirectedHamiltonianCycle G) :
    d.next.IsCycleOn ((Finset.univ : Finset V) : Set V) := by
  refine ⟨d.next.bijOn (fun _ ↦ by simp), fun x _ y _ ↦ ?_⟩
  obtain ⟨k, hk⟩ := d.single_orbit x y
  exact ⟨(k : ℤ), by simpa using hk⟩

private lemma DirectedHamiltonianCycle.pow_card_apply {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) (v : V) : (d.next ^ Nat.card V) v = v := by
  have := d.finite; have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]; exact d.isCycleOn_univ.pow_card_apply (Finset.mem_univ v)

private lemma DirectedHamiltonianCycle.injOn_pow_apply {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) (v : V) :
    Set.InjOn (fun k : ℕ ↦ (d.next ^ k) v) (Set.Iio (Nat.card V)) := by
  have := d.finite; have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]; exact d.isCycleOn_univ.injOn_pow_apply (Finset.mem_univ v)

private lemma DirectedHamiltonianCycle.next_ne_symm {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) (v : V) : d.next v ≠ d.next.symm v := by
  intro h
  have h2 : (d.next ^ 2) v = v := by rw [pow_two, Equiv.Perm.mul_apply, h, Equiv.apply_symm_apply]
  have h0 : (d.next ^ 0) v = v := by simp
  have := d.three_le_card
  have h02 := d.injOn_pow_apply v (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega))
    (h0.trans h2.symm)
  omega

private lemma DirectedHamiltonianCycle.ne_reverse {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) : d ≠ d.reverse := fun h ↦
  let ⟨v⟩ := d.nonempty
  d.next_ne_symm v (congrArg (fun x ↦ x.next v) h)

private noncomputable def DirectedHamiltonianCycle.toWalk {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) (v : V) : G.Walk v v :=
  (walkOfFn (fun i ↦ (d.next ^ i) v) 0 (Nat.card V) fun i _ ↦ by
    simpa [pow_succ', Equiv.Perm.mul_apply] using d.adj_next ((d.next ^ i) v)).copy
    (show (d.next ^ 0) v = v by simp) (by simpa using d.pow_card_apply v)

private lemma DirectedHamiltonianCycle.length_toWalk {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) (v : V) : (d.toWalk v).length = Nat.card V := by
  simp only [DirectedHamiltonianCycle.toWalk, SimpleGraph.Walk.length_copy, walkOfFn_length]

private lemma DirectedHamiltonianCycle.getVert_toWalk {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) (v : V) {i : ℕ} (hi : i ≤ Nat.card V) :
    (d.toWalk v).getVert i = (d.next ^ i) v := by
  simp only [DirectedHamiltonianCycle.toWalk, SimpleGraph.Walk.getVert_copy,
    walkOfFn_getVert _ _ _ _ hi, zero_add]

private lemma DirectedHamiltonianCycle.toWalk_isHamiltonianCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (d : DirectedHamiltonianCycle G) (v : V) :
    (d.toWalk v).IsHamiltonianCycle := by
  have hlen : (d.toWalk v).length = Nat.card V := d.length_toWalk v
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq_natCard]
  refine ⟨?_, hlen⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length]
  refine ⟨?_, hlen ▸ d.three_le_card⟩
  rw [← SimpleGraph.Walk.IsPath.getVert_injOn_iff]
  intro i hi j hj hij
  simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_dropLast, hlen] at hi hj
  have hlt_i : i < Nat.card V := by have := d.three_le_card; omega
  have hlt_j : j < Nat.card V := by have := d.three_le_card; omega
  rw [SimpleGraph.Walk.getVert_dropLast (hlen ▸ hlt_i),
    SimpleGraph.Walk.getVert_dropLast (hlen ▸ hlt_j),
    d.getVert_toWalk v hlt_i.le, d.getVert_toWalk v hlt_j.le] at hij
  exact d.injOn_pow_apply v hlt_i hlt_j hij

private lemma idxOf_lt_length_of_isHamiltonianCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsHamiltonianCycle) (x : V) :
    p.support.idxOf x < p.length := by
  have hx : x ∈ p.support := hp.mem_support x
  have hlt : p.support.idxOf x < p.support.length := List.idxOf_lt_length_of_mem hx
  rw [p.length_support] at hlt
  rcases eq_or_ne x u with rfl | hne
  · have hidx : p.support.idxOf x = 0 := by
      cases hsup : p.support with
      | nil => exact (p.support_ne_nil hsup).elim
      | cons a l =>
        have hhead := p.head_support
        simp only [hsup, List.head_cons] at hhead
        subst hhead; simp
    rw [hidx]; exact Nat.lt_of_lt_of_le (by omega) hp.isCycle.three_le_length
  · have hne_len : p.support.idxOf x ≠ p.length := fun heq ↦ by
      have hget := p.getVert_support_idxOf hx
      rw [heq, p.getVert_length] at hget; exact hne hget.symm
    omega

private lemma getVert_rotate_of_isHamiltonianCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsHamiltonianCycle)
    (x : V) (k : ℕ) (hk : k ≤ p.length) :
    (p.rotate x (hp.mem_support x)).getVert k =
      p.getVert ((p.support.idxOf x + k) % p.length) := by
  have hx := hp.mem_support x
  set i := p.support.idxOf x
  have hi : i < p.length := idxOf_lt_length_of_isHamiltonianCycle hp x
  rw [SimpleGraph.Walk.rotate, SimpleGraph.Walk.getVert_append, SimpleGraph.Walk.length_dropUntil]
  change (if k < p.length - i then (p.dropUntil x hx).getVert k
    else (p.takeUntil x hx).getVert (k - (p.length - i))) = p.getVert ((i + k) % p.length)
  split_ifs with hlt
  · rw [SimpleGraph.Walk.dropUntil_eq_drop, SimpleGraph.Walk.getVert_copy,
      SimpleGraph.Walk.drop_getVert, Nat.mod_eq_of_lt (by omega)]
  · have hle_take : k - (p.length - i) ≤ (p.takeUntil x hx).length := by
      rw [SimpleGraph.Walk.length_takeUntil]; omega
    rw [SimpleGraph.Walk.getVert_takeUntil hx hle_take]
    rcases hk.lt_or_eq with hk_lt | rfl
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; congr 1; omega
    · simp [Nat.mod_eq_of_lt hi, show p.length - (p.length - i) = i by omega]

private lemma idxOf_getVert_of_isHamiltonianCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsHamiltonianCycle)
    {j : ℕ} (hj : j < p.length) : p.support.idxOf (p.getVert j) = j := by
  have hi_lt := idxOf_lt_length_of_isHamiltonianCycle hp (p.getVert j)
  exact hp.isCycle.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
    (by simp only [Set.mem_ofPred_eq]; omega)
    (p.getVert_support_idxOf (hp.mem_support (p.getVert j)))

private noncomputable def walkVertEquivFin {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {p : G.Walk u u} (hp : p.IsHamiltonianCycle) : Fin p.length ≃ V :=
  have := hp.finite; have := Fintype.ofFinite V
  Equiv.ofBijective (fun j : Fin p.length ↦ p.getVert j.1)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h ↦ Fin.ext (hp.isCycle.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) h),
        by rw [Fintype.card_fin, hp.length_eq]⟩)

private noncomputable def directedCycleOfWalkPerm {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (p : G.Walk u u) (hp : p.IsHamiltonianCycle) : Equiv.Perm V :=
  have : NeZero p.length := ⟨by have := hp.isCycle.three_le_length; omega⟩
  (walkVertEquivFin hp).symm.trans ((finStepPerm p.length).trans (walkVertEquivFin hp))

private lemma directedCycleOfWalkPerm_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (p : G.Walk u u) (hp : p.IsHamiltonianCycle) (x : V) :
    directedCycleOfWalkPerm p hp x = (p.rotate x (hp.mem_support x)).snd := by
  have : NeZero p.length := ⟨by have := hp.isCycle.three_le_length; omega⟩
  let e := walkVertEquivFin hp
  obtain ⟨j, rfl⟩ := e.surjective x
  have h1_lt : 1 < p.length := by have := hp.isCycle.three_le_length; omega
  have hj_idx : p.support.idxOf (e j) = j.1 := idxOf_getVert_of_isHamiltonianCycle hp j.isLt
  have hrot := getVert_rotate_of_isHamiltonianCycle hp (e j) 1 h1_lt.le
  rw [hj_idx] at hrot
  have hstep : directedCycleOfWalkPerm p hp (e j) = e (j + 1) := by
    simp [directedCycleOfWalkPerm, finStepPerm, e]
  rw [hstep]
  change p.getVert (j + 1).1 = (p.rotate (e j) (hp.mem_support (e j))).getVert 1
  rw [show (j + 1).1 = (j.1 + 1) % p.length by simp [Fin.val_add], ← hrot]

private noncomputable def directedCycleOfWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (p : G.Walk u u) (hp : p.IsHamiltonianCycle) : DirectedHamiltonianCycle G :=
  have := hp.finite; have := Fintype.ofFinite V
  have : NeZero p.length := ⟨by have := hp.isCycle.three_le_length; omega⟩
  let e := walkVertEquivFin hp
  { next := directedCycleOfWalkPerm p hp
    three_le_card := by
      rw [Nat.card_eq_fintype_card, ← hp.length_eq]; exact hp.isCycle.three_le_length
    adj_next := fun x ↦ by
      rw [directedCycleOfWalkPerm_apply]
      exact (p.rotate x (hp.mem_support x)).adj_snd
        ((SimpleGraph.Walk.isHamiltonianCycle_rotate (hp.mem_support x)).2 hp).not_nil
    single_orbit := fun x y ↦ by
      obtain ⟨i, rfl⟩ := e.surjective x
      obtain ⟨j, rfl⟩ := e.surjective y
      refine ⟨(j - i).1, ?_⟩
      change ((e.symm.trans ((finStepPerm p.length).trans e)) ^ (j - i).1) (e i) = e j
      rw [stepPermConj_pow]
      congr 1; apply Fin.ext; rw [finStepPerm_pow_apply]
      have h : (i + (j - i)).1 = j.1 := congrArg Fin.val (add_sub_cancel i j)
      rwa [Fin.val_add] at h }

private lemma directedCycleOfWalk_pow_eq_getVert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (p : G.Walk u u) (hp : p.IsHamiltonianCycle) (x : V) (k : ℕ) (hk : k ≤ p.length) :
    ((directedCycleOfWalk p hp).next ^ k) x = (p.rotate x (hp.mem_support x)).getVert k := by
  have : NeZero p.length := ⟨by have := hp.isCycle.three_le_length; omega⟩
  let e := walkVertEquivFin hp
  obtain ⟨j, rfl⟩ := e.surjective x
  have hj_idx : p.support.idxOf (e j) = j.1 := idxOf_getVert_of_isHamiltonianCycle hp j.isLt
  rw [getVert_rotate_of_isHamiltonianCycle hp (e j) k hk, hj_idx]
  change ((e.symm.trans ((finStepPerm p.length).trans e)) ^ k) (e j) =
    p.getVert ((j.1 + k) % p.length)
  rw [stepPermConj_pow]
  change p.getVert (((finStepPerm p.length ^ k) j).1) = _
  rw [finStepPerm_pow_apply]

private lemma directedCycleOfWalk_rotate {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u u) (hp : p.IsHamiltonianCycle) (hv : v ∈ p.support) :
    directedCycleOfWalk (p.rotate v hv)
        ((SimpleGraph.Walk.isHamiltonianCycle_rotate hv).2 hp) =
      directedCycleOfWalk p hp := by
  ext x
  let q := p.rotate v hv
  have hq : q.IsHamiltonianCycle := (SimpleGraph.Walk.isHamiltonianCycle_rotate hv).2 hp
  have hlen : q.length = p.length := SimpleGraph.Walk.length_rotate p v hv
  have hlen_pos : 0 < p.length := by have := hp.isCycle.three_le_length; omega
  have h1_lt_p : 1 < p.length := by have := hp.isCycle.three_le_length; omega
  let iv := p.support.idxOf v
  let ix := p.support.idxOf x
  let j := q.support.idxOf x
  have hj_lt : j < p.length := hlen ▸ idxOf_lt_length_of_isHamiltonianCycle hq x
  have hix_lt : ix < p.length := idxOf_lt_length_of_isHamiltonianCycle hp x
  have hq_j : q.getVert j = p.getVert ((iv + j) % p.length) :=
    getVert_rotate_of_isHamiltonianCycle hp v j hj_lt.le
  have hidx_eq : ix = (iv + j) % p.length :=
    hp.isCycle.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; exact Nat.le_sub_one_of_lt (Nat.mod_lt _ hlen_pos))
      ((p.getVert_support_idxOf (hp.mem_support x)).trans
        ((q.getVert_support_idxOf (hq.mem_support x)).symm.trans hq_j))
  change directedCycleOfWalkPerm q hq x = directedCycleOfWalkPerm p hp x
  rw [directedCycleOfWalkPerm_apply, directedCycleOfWalkPerm_apply]
  change (q.rotate x (hq.mem_support x)).getVert 1 = (p.rotate x (hp.mem_support x)).getVert 1
  rw [getVert_rotate_of_isHamiltonianCycle hq x 1 (hlen ▸ h1_lt_p).le,
    getVert_rotate_of_isHamiltonianCycle hp x 1 h1_lt_p.le, hlen,
    getVert_rotate_of_isHamiltonianCycle hp v ((j + 1) % p.length) (Nat.mod_lt _ hlen_pos).le]
  congr 1
  rw [show p.support.idxOf x = ix from rfl, hidx_eq, Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

private lemma rotate_start_eq_self {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} (q : G.Walk v v) (hq : q.IsHamiltonianCycle) :
    q.rotate v (hq.mem_support v) = q := by
  rw [SimpleGraph.Walk.rotate, SimpleGraph.Walk.dropUntil_first,
    SimpleGraph.Walk.takeUntil_first, SimpleGraph.Walk.append_nil]

private lemma rotate_eq_iff_directedCycleOfWalk_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u u) (hp : p.IsHamiltonianCycle)
    (q : G.Walk v v) (hq : q.IsHamiltonianCycle) :
    p.rotate v (hp.mem_support v) = q ↔
      directedCycleOfWalk p hp = directedCycleOfWalk q hq := by
  constructor
  · rintro rfl; exact (directedCycleOfWalk_rotate p hp (hp.mem_support v)).symm
  · intro h
    have hlen : (p.rotate v (hp.mem_support v)).length = q.length := by
      rw [SimpleGraph.Walk.length_rotate]
      rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq_natCard] at hp hq
      rw [hp.2, hq.2]
    refine SimpleGraph.Walk.ext_getVert_le_length hlen fun k hk ↦ ?_
    have hk_p : k ≤ p.length := by simpa [SimpleGraph.Walk.length_rotate] using hk
    rw [← directedCycleOfWalk_pow_eq_getVert p hp v k hk_p, h,
      directedCycleOfWalk_pow_eq_getVert q hq v k (hlen ▸ hk), rotate_start_eq_self q hq]

/-- Cyclic rotation equivalence relation on Hamiltonian cycle walks in `G`. -/
def hamiltonianWalkRotationSetoid {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Setoid {p : Σ v : V, G.Walk v v // p.2.IsHamiltonianCycle} where
  r p q := p.1.2.rotate q.1.1 (p.2.mem_support q.1.1) = q.1.2
  iseqv :=
    { refl := fun p ↦ rotate_start_eq_self p.1.2 p.2
      symm := fun {p q} h ↦
        (rotate_eq_iff_directedCycleOfWalk_eq q.1.2 q.2 p.1.2 p.2).2
          ((rotate_eq_iff_directedCycleOfWalk_eq p.1.2 p.2 q.1.2 q.2).1 h).symm
      trans := fun {p q r} hpq hqr ↦
        (rotate_eq_iff_directedCycleOfWalk_eq p.1.2 p.2 r.1.2 r.2).2
          (((rotate_eq_iff_directedCycleOfWalk_eq p.1.2 p.2 q.1.2 q.2).1 hpq).trans
            ((rotate_eq_iff_directedCycleOfWalk_eq q.1.2 q.2 r.1.2 r.2).1 hqr)) }

/-- Two Hamiltonian cycle walks are rotation-equivalent iff rotating the first to the base vertex
of the second yields the second. -/
@[simp]
theorem hamiltonianWalkRotationSetoid_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (p q : {p : Σ v : V, G.Walk v v // p.2.IsHamiltonianCycle}) :
    hamiltonianWalkRotationSetoid G p q ↔
      p.1.2.rotate q.1.1 (p.2.mem_support q.1.1) = q.1.2 := by rfl

private lemma directedCycleOfWalk_toWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) (v : V) :
    directedCycleOfWalk (d.toWalk v) (d.toWalk_isHamiltonianCycle v) = d := by
  ext x
  have := d.finite; have := Fintype.ofFinite V
  let N := Nat.card V
  have hN_pos : 0 < N := by have := d.three_le_card; omega
  have hbij : Function.Bijective (fun i : Fin N ↦ (d.next ^ i.1) v) :=
    (Fintype.bijective_iff_injective_and_card (fun i : Fin N ↦ (d.next ^ i.1) v)).2
      ⟨fun a b hij ↦ Fin.ext (d.injOn_pow_apply v (Set.mem_Iio.mpr a.isLt)
        (Set.mem_Iio.mpr b.isLt) hij), by rw [Fintype.card_fin]; exact Nat.card_eq_fintype_card⟩
  obtain ⟨i, rfl⟩ := hbij.surjective x
  dsimp only
  have hlen : (d.toWalk v).length = N := d.length_toWalk v
  have hx_vert : (d.toWalk v).getVert i.1 = (d.next ^ i.1) v := d.getVert_toWalk v i.isLt.le
  rw [← hx_vert]
  change directedCycleOfWalkPerm (d.toWalk v) _ ((d.toWalk v).getVert i.1) = _
  rw [directedCycleOfWalkPerm_apply]
  change ((d.toWalk v).rotate ((d.toWalk v).getVert i.1) _).getVert 1 = _
  have h1_lt : 1 < (d.toWalk v).length := by rw [hlen]; have := d.three_le_card; omega
  have hidx := idxOf_getVert_of_isHamiltonianCycle (d.toWalk_isHamiltonianCycle v)
    (by rw [hlen]; exact i.isLt)
  rw [getVert_rotate_of_isHamiltonianCycle (d.toWalk_isHamiltonianCycle v) _ 1 h1_lt.le,
    hidx, hlen, d.getVert_toWalk v (Nat.mod_lt _ hN_pos).le, hx_vert]
  rcases Nat.lt_or_ge (i.1 + 1) N with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
  · have heq : i.1 + 1 = Nat.card V := by dsimp [N] at hge; omega
    rw [show (i.1 + 1) % N = 0 by dsimp [N]; rw [heq, Nat.mod_self], pow_zero,
      Equiv.Perm.one_apply]
    conv_lhs => rw [← d.pow_card_apply v, ← heq, pow_succ', Equiv.Perm.mul_apply]

/-- Bijection between `DirectedHamiltonianCycle G` and cyclic rotation classes of Mathlib's
`SimpleGraph.Walk.IsHamiltonianCycle`. -/
noncomputable def directedHamiltonianCycleEquivWalkQuotient {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) :
    DirectedHamiltonianCycle G ≃ Quotient (hamiltonianWalkRotationSetoid G) where
  toFun d :=
    let v := Classical.choice d.nonempty
    Quotient.mk (hamiltonianWalkRotationSetoid G) ⟨⟨v, d.toWalk v⟩, d.toWalk_isHamiltonianCycle v⟩
  invFun := Quotient.lift (fun p ↦ directedCycleOfWalk p.1.2 p.2)
    (fun p q h ↦ (rotate_eq_iff_directedCycleOfWalk_eq p.1.2 p.2 q.1.2 q.2).1 h)
  left_inv d := directedCycleOfWalk_toWalk d (Classical.choice d.nonempty)
  right_inv q := Quotient.inductionOn q fun p ↦ Quotient.sound <| by
    let d := directedCycleOfWalk p.1.2 p.2
    let v := Classical.choice d.nonempty
    change (d.toWalk v).rotate p.1.1 _ = p.1.2
    rw [rotate_eq_iff_directedCycleOfWalk_eq]
    exact directedCycleOfWalk_toWalk d v

/-- An undirected Hamiltonian cycle in `G`, represented as a spanning `2`-regular connected
subgraph of `G`. -/
@[ext]
structure UndirectedHamiltonianCycle {V : Type*} (G : SimpleGraph V) : Type _ where
  /-- The underlying spanning 2-regular connected subgraph of `G`. -/
  graph : SimpleGraph V
  /-- Every edge of the cycle belongs to `G`. -/
  le_graph : graph ≤ G
  /-- The cycle subgraph is connected across all vertices of `V`. -/
  connected : graph.Connected
  /-- Every vertex has degree `2` in the cycle subgraph. -/
  ncard_neighborSet_eq_two : ∀ v : V, (graph.neighborSet v).ncard = 2

/-- Fintype instance on `UndirectedHamiltonianCycle` when `V` is finite. -/
noncomputable instance {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (UndirectedHamiltonianCycle G) := by
  classical
  exact @Fintype.ofFinite _ (Finite.of_injective UndirectedHamiltonianCycle.graph
    fun _ _ h ↦ UndirectedHamiltonianCycle.ext h)

private def UndirectedHamiltonianCycle.mapIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (c : UndirectedHamiltonianCycle G₁) :
    UndirectedHamiltonianCycle G₂ where
  graph := c.graph.map e.toEquiv
  le_graph x y h := by
    rw [SimpleGraph.map_adj'] at h
    obtain ⟨_, u, v, huv, rfl, rfl⟩ := h
    exact e.map_adj_iff.mpr (c.le_graph huv)
  connected :=
    { preconnected := fun x y ↦ by
        obtain ⟨u, rfl⟩ := e.surjective x
        obtain ⟨v, rfl⟩ := e.surjective y
        obtain ⟨w⟩ := c.connected.preconnected u v
        exact ⟨w.map ⟨e, fun h ↦ by
          rw [SimpleGraph.map_adj']; exact ⟨e.injective.ne h.ne, _, _, h, rfl, rfl⟩⟩⟩
      nonempty := ⟨e (Classical.choice c.connected.nonempty)⟩ }
  ncard_neighborSet_eq_two w := by
    obtain ⟨v, rfl⟩ := e.surjective w
    have himg : (c.graph.map e.toEquiv).neighborSet (e v) = e '' c.graph.neighborSet v := by
      ext z; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj', Set.mem_image]
      constructor
      · rintro ⟨_, u', z', huz, hu', hz'⟩; obtain rfl := e.injective hu'; exact ⟨z', huz, hz'⟩
      · rintro ⟨z', hvz, rfl⟩; exact ⟨e.injective.ne hvz.ne, v, z', hvz, rfl, rfl⟩
    rw [himg, Set.ncard_image_of_injective _ e.injective]; exact c.ncard_neighborSet_eq_two v

private lemma UndirectedHamiltonianCycle.mapIso_symm_self {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (c : UndirectedHamiltonianCycle G₁) :
    UndirectedHamiltonianCycle.mapIso e.symm (UndirectedHamiltonianCycle.mapIso e c) = c := by
  ext x y
  change (SimpleGraph.map e.symm (c.graph.map e)).Adj x y ↔ c.graph.Adj x y
  simp only [SimpleGraph.map_map, SimpleGraph.map_adj']
  refine ⟨fun ⟨_, u, v, huv, hu, hv⟩ ↦ ?_, fun hxy ↦ ⟨hxy.ne, x, y, hxy, by simp, by simp⟩⟩
  have ha : u = x := by simpa using hu
  have hb : v = y := by simpa using hv
  subst ha; subst hb; exact huv

/-- Transport an undirected Hamiltonian cycle along a graph isomorphism. -/
def UndirectedHamiltonianCycle.congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : UndirectedHamiltonianCycle G₁ ≃ UndirectedHamiltonianCycle G₂ where
  toFun := UndirectedHamiltonianCycle.mapIso e
  invFun := UndirectedHamiltonianCycle.mapIso e.symm
  left_inv := UndirectedHamiltonianCycle.mapIso_symm_self e
  right_inv := UndirectedHamiltonianCycle.mapIso_symm_self e.symm

/-- No undirected Hamiltonian cycle exists when `Fintype.card V < 3`. -/
theorem UndirectedHamiltonianCycle.isEmpty_of_card_lt_three {V : Type*} [Fintype V]
    (h : Fintype.card V < 3) (G : SimpleGraph V) : IsEmpty (UndirectedHamiltonianCycle G) :=
  ⟨fun c ↦ by
    classical
    obtain ⟨v⟩ := c.connected.nonempty
    have hsub : c.graph.neighborSet v ⊆ ({v}ᶜ : Set V) := fun w hw heq ↦ by
      simp only [Set.mem_singleton_iff] at heq; rw [heq] at hw; exact c.graph.irrefl hw
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [c.ncard_neighborSet_eq_two v] at hle
    have heq : ({v}ᶜ : Set V) = ((Finset.univ.erase v : Finset V) : Set V) := by ext x; simp
    rw [heq, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ] at hle
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega⟩

private lemma fromEdgeSet_walk_edgeSet_eq_spanningCoe {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    SimpleGraph.fromEdgeSet p.edgeSet = p.toSubgraph.spanningCoe := by
  ext x y
  simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.Walk.mem_edgeSet,
    SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges,
    and_iff_left_iff_imp]
  exact fun hxy ↦
    (p.toSubgraph.adj_sub (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hxy)).ne

/-- Bijection between `UndirectedHamiltonianCycle G` and edge sets of Mathlib's
`SimpleGraph.Walk.IsHamiltonianCycle`, matching dihedral classes of Hamiltonian cycle walks. -/
noncomputable def undirectedHamiltonianCycleEquivWalkEdgeSet {V : Type*} [Finite V]
    [DecidableEq V] (G : SimpleGraph V) :
    UndirectedHamiltonianCycle G ≃
      {s : Set (Sym2 V) // ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle ∧ p.edgeSet = s} where
  toFun c := by
    classical
    have : Fintype V := Fintype.ofFinite V
    refine ⟨c.graph.edgeSet, ?_⟩
    have hcyc : c.graph.IsCycles := fun w _ ↦ c.ncard_neighborSet_eq_two w
    obtain ⟨v⟩ := c.connected.nonempty
    have hv_ne : (c.graph.neighborSet v).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [c.ncard_neighborSet_eq_two v]; omega)
    obtain ⟨p₀, hp₀_cyc, hp₀_verts⟩ :=
      hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
        (c := c.graph.connectedComponentMk v) (by simp) hv_ne
    have hsupp_univ : (c.graph.connectedComponentMk v).supp = Set.univ := by
      ext w; simp [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, c.connected.preconnected w v]
    have hp₀_verts_univ : p₀.toSubgraph.verts = Set.univ := hp₀_verts.trans hsupp_univ
    have hp₀_ham : p₀.IsHamiltonianCycle :=
      SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.2
        ⟨hp₀_cyc, fun w ↦ by
          rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hp₀_verts_univ]; trivial⟩
    have hsub_eq : ∀ x y, p₀.toSubgraph.Adj x y ↔ c.graph.Adj x y := fun x y ↦
      hp₀_cyc.adj_toSubgraph_iff_of_isCycles hcyc (by rw [hp₀_verts_univ]; trivial) y
    refine ⟨v, p₀.map (SimpleGraph.Hom.ofLE c.le_graph), hp₀_ham.map Function.bijective_id, ?_⟩
    ext e; induction e with
    | h x y =>
      simp only [SimpleGraph.Walk.mem_edgeSet, SimpleGraph.Walk.edges_map, List.mem_map,
        SimpleGraph.mem_edgeSet]
      rw [← hsub_eq x y, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
      refine ⟨fun ⟨e', he', heq⟩ ↦ ?_, fun hxy ↦ ⟨s(x, y), hxy, by simp [SimpleGraph.Hom.ofLE]⟩⟩
      induction e' with | h a b => simpa [SimpleGraph.Hom.ofLE] using heq ▸ he'
  invFun s :=
    { graph := SimpleGraph.fromEdgeSet s.1
      le_graph := fun x y h ↦ by
        obtain ⟨v, p, hp, hpe⟩ := s.2
        rw [← hpe, fromEdgeSet_walk_edgeSet_eq_spanningCoe,
          SimpleGraph.Subgraph.spanningCoe_adj] at h
        exact p.toSubgraph.adj_sub h
      connected := by
        obtain ⟨v, p, hp, hpe⟩ := s.2
        rw [← hpe, fromEdgeSet_walk_edgeSet_eq_spanningCoe]
        exact
          { preconnected := fun x y ↦ by
              obtain ⟨w⟩ := p.toSubgraph_connected.preconnected
                ⟨x, p.mem_verts_toSubgraph.mpr (hp.mem_support x)⟩
                ⟨y, p.mem_verts_toSubgraph.mpr (hp.mem_support y)⟩
              exact ⟨w.map ⟨Subtype.val, fun h ↦ h⟩⟩
            nonempty := ⟨v⟩ }
      ncard_neighborSet_eq_two := fun x ↦ by
        obtain ⟨v, p, hp, hpe⟩ := s.2
        rw [← hpe, fromEdgeSet_walk_edgeSet_eq_spanningCoe]
        exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support x) }
  left_inv c := by
    ext x y
    simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.mem_edgeSet, and_iff_left_iff_imp]
    exact fun h ↦ h.ne
  right_inv s := by
    apply Subtype.ext; obtain ⟨v, p, hp, hpe⟩ := s.2; ext e; induction e with
    | h x y =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj,
        SimpleGraph.Walk.mem_edgeSet, ← hpe]
      exact ⟨fun h ↦ h.1, fun h ↦
        ⟨h, (p.toSubgraph.adj_sub (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr h)).ne⟩⟩

private def DirectedHamiltonianCycle.toUndirected {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) : UndirectedHamiltonianCycle G where
  graph :=
    { Adj := fun u v ↦ d.next u = v ∨ d.next v = u
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun v h ↦ by
        rcases h with h | h <;>
          exact d.next_ne_symm v (h.trans (d.next.symm_apply_eq.mpr h.symm).symm)⟩ }
  le_graph u v h := h.elim (fun h ↦ h ▸ d.adj_next u) (fun h ↦ h ▸ (d.adj_next v).symm)
  connected :=
    { preconnected := fun u v ↦ by
        obtain ⟨k, rfl⟩ := d.single_orbit u v
        induction k with
        | zero => exact ⟨SimpleGraph.Walk.nil⟩
        | succ k ih =>
          obtain ⟨w⟩ := ih
          exact ⟨w.append (SimpleGraph.Adj.toWalk
            (Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply])))⟩
      nonempty := d.nonempty }
  ncard_neighborSet_eq_two v := by
    have hset : {w : V | d.next v = w ∨ d.next w = v} = {d.next v, d.next.symm v} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by simp [← h])),
        fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by simp [h]))⟩
    change ({w : V | d.next v = w ∨ d.next w = v} : Set V).ncard = 2
    rw [hset, Set.ncard_pair (d.next_ne_symm v)]

private lemma DirectedHamiltonianCycle.toUndirected_reverse {V : Type*} {G : SimpleGraph V}
    (d : DirectedHamiltonianCycle G) : d.reverse.toUndirected = d.toUndirected := by
  ext u v
  change (d.next.symm u = v ∨ d.next.symm v = u) ↔ (d.next u = v ∨ d.next v = u)
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, eq_comm (a := u) (b := d.next v),
    eq_comm (a := v) (b := d.next u), or_comm]

private lemma DirectedHamiltonianCycle.exists_of_undirected {V : Type*} [Finite V]
    {G : SimpleGraph V} (c : UndirectedHamiltonianCycle G) :
    ∃ d : DirectedHamiltonianCycle G, d.toUndirected = c := by
  classical
  obtain ⟨v, p, hp, hp_edge⟩ := (undirectedHamiltonianCycleEquivWalkEdgeSet G c).2
  let d := directedCycleOfWalk p hp
  refine ⟨d, ?_⟩
  ext x y
  have hadj_iff : c.graph.Adj x y ↔ s(x, y) ∈ p.edges := by
    have hset : c.graph.edgeSet = (undirectedHamiltonianCycleEquivWalkEdgeSet G c).1 := rfl
    rw [← SimpleGraph.mem_edgeSet, hset, ← hp_edge, SimpleGraph.Walk.mem_edgeSet]
  rw [hadj_iff]
  change (d.next x = y ∨ d.next y = x) ↔ s(x, y) ∈ p.edges
  constructor
  · rintro (rfl | rfl)
    · change s(x, directedCycleOfWalkPerm p hp x) ∈ p.edges
      rw [directedCycleOfWalkPerm_apply]; have hx := hp.mem_support x
      exact (p.rotate_edges x hx).mem_iff.mp (SimpleGraph.Walk.mk_start_snd_mem_edges
        ((SimpleGraph.Walk.isHamiltonianCycle_rotate hx).2 hp).not_nil)
    · change s(directedCycleOfWalkPerm p hp y, y) ∈ p.edges
      rw [directedCycleOfWalkPerm_apply, Sym2.eq_swap]; have hy := hp.mem_support y
      exact (p.rotate_edges y hy).mem_iff.mp (SimpleGraph.Walk.mk_start_snd_mem_edges
        ((SimpleGraph.Walk.isHamiltonianCycle_rotate hy).2 hp).not_nil)
  · intro hxy
    have hx := hp.mem_support x
    let q := p.rotate x hx
    have hq : q.IsHamiltonianCycle := (SimpleGraph.Walk.isHamiltonianCycle_rotate hx).2 hp
    have hq_mem : s(x, y) ∈ q.edges := (p.rotate_edges x hx).mem_iff.mpr hxy
    rcases SimpleGraph.Walk.IsPath.eq_snd_or_eq_penultimate_of_end_mem_edges
        hq.isCycle.isPath_tail hq_mem with rfl | rfl
    · exact Or.inl (directedCycleOfWalkPerm_apply p hp x)
    · right
      have hrot_d : directedCycleOfWalk q hq = d := directedCycleOfWalk_rotate p hp hx
      rw [← hrot_d]
      change directedCycleOfWalkPerm q hq q.penultimate = x
      rw [directedCycleOfWalkPerm_apply]
      have h1_lt : 1 < q.length := by have := hq.isCycle.three_le_length; omega
      have hidx : q.support.idxOf q.penultimate = q.length - 1 :=
        idxOf_getVert_of_isHamiltonianCycle hq (by omega)
      have hrot_pen := getVert_rotate_of_isHamiltonianCycle hq q.penultimate 1 h1_lt.le
      rw [hidx, show q.length - 1 + 1 = q.length by omega, Nat.mod_self,
        SimpleGraph.Walk.getVert_zero] at hrot_pen
      exact hrot_pen

private lemma DirectedHamiltonianCycle.eq_of_next_eq_at {V : Type*} {G : SimpleGraph V}
    {d₁ d₂ : DirectedHamiltonianCycle G} (h : d₁.toUndirected = d₂.toUndirected)
    {u₀ : V} (hu₀ : d₂.next u₀ = d₁.next u₀) : d₂ = d₁ := by
  ext x
  have hind : ∀ k : ℕ, d₂.next ((d₁.next ^ k) u₀) = d₁.next ((d₁.next ^ k) u₀) := by
    intro k; induction k with
    | zero => simpa using hu₀
    | succ k ih =>
      let w := d₁.next ((d₁.next ^ k) u₀)
      rw [show (d₁.next ^ (k + 1)) u₀ = w by rw [pow_succ', Equiv.Perm.mul_apply]]
      have hadj : d₂.toUndirected.graph.Adj w (d₂.next w) := Or.inl rfl
      rw [← h] at hadj
      exact hadj.elim (fun h1 ↦ h1.symm) fun h2 ↦ absurd
        ((d₁.next.injective h2).trans (d₂.next.symm_apply_eq.mpr ih.symm).symm)
        (d₂.next_ne_symm w)
  obtain ⟨k, rfl⟩ := d₁.single_orbit u₀ x; exact hind k

private lemma DirectedHamiltonianCycle.eq_or_reverse_of_toUndirected_eq {V : Type*}
    {G : SimpleGraph V} {d₁ d₂ : DirectedHamiltonianCycle G}
    (h : d₁.toUndirected = d₂.toUndirected) : d₂ = d₁ ∨ d₂ = d₁.reverse := by
  obtain ⟨u₀⟩ := d₁.nonempty
  have hadj : d₂.toUndirected.graph.Adj u₀ (d₂.next u₀) := Or.inl rfl
  rw [← h] at hadj
  rcases hadj with h1 | h2
  · exact Or.inl (DirectedHamiltonianCycle.eq_of_next_eq_at h h1.symm)
  · right
    exact DirectedHamiltonianCycle.eq_of_next_eq_at (by rw [d₁.toUndirected_reverse, h])
      (d₁.next.symm_apply_eq.mpr h2.symm).symm

/-- 2-to-1 orientation equivalence between directed and undirected Hamiltonian cycles. -/
noncomputable def directedCycleEquivBoolProdUndirectedCycle {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    DirectedHamiltonianCycle G ≃ Bool × UndirectedHamiltonianCycle G :=
  let base (c : UndirectedHamiltonianCycle G) : DirectedHamiltonianCycle G :=
    Classical.choose (DirectedHamiltonianCycle.exists_of_undirected c)
  have hbase : ∀ c, (base c).toUndirected = c :=
    fun c ↦ Classical.choose_spec (DirectedHamiltonianCycle.exists_of_undirected c)
  { toFun := fun d ↦
      (by
        classical
        exact if d = base d.toUndirected then false else true,
       d.toUndirected)
    invFun := fun p ↦ if p.1 then (base p.2).reverse else base p.2
    left_inv := fun d ↦ by
      classical
      dsimp only
      by_cases hd : d = base d.toUndirected
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h]
        simp only [Bool.false_eq_true, ↓reduceIte]; exact hd.symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]; simp only [↓reduceIte]
        exact (DirectedHamiltonianCycle.eq_or_reverse_of_toUndirected_eq
          (hbase d.toUndirected)).elim (fun h1 ↦ absurd h1 hd) (·.symm)
    right_inv := fun ⟨b, c⟩ ↦ by
      classical
      cases b with
      | false => dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, hbase c]
      | true =>
        dsimp only
        simp only [↓reduceIte, DirectedHamiltonianCycle.toUndirected_reverse, hbase c,
          Prod.mk.injEq, and_true]
        exact ite_eq_right_iff.mpr fun h ↦ ((base c).ne_reverse.symm h).elim }

/-- Number of undirected Hamiltonian cycles in `K_{n_1, ..., n_m}`. -/
noncomputable def HNonuniform {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  Fintype.card (UndirectedHamiltonianCycle
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin m ↦ Fin (n i))))

/-- Definitional unfolding of `HNonuniform`. -/
theorem HNonuniform_def {m : ℕ} (n : Fin m → ℕ) :
    HNonuniform n = Fintype.card (UndirectedHamiltonianCycle
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin m ↦ Fin (n i)))) := by rfl

/-- Number of undirected Hamiltonian cycles in `K_{n, ..., n}` (`m` parts of size `n`). -/
noncomputable def H (m n : ℕ) : ℕ :=
  Fintype.card (UndirectedHamiltonianCycle (SimpleGraph.completeEquipartiteGraph m n))

/-- Definitional unfolding of `H`. -/
theorem H_def (m n : ℕ) :
    H m n = Fintype.card (UndirectedHamiltonianCycle
      (SimpleGraph.completeEquipartiteGraph m n)) := by rfl

/-- Number of directed Hamiltonian cycles in `K_{n_1, ..., n_m}`. -/
noncomputable def HDirNonuniform {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  Fintype.card (DirectedHamiltonianCycle
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin m ↦ Fin (n i))))

/-- Definitional unfolding of `HDirNonuniform`. -/
theorem HDirNonuniform_def {m : ℕ} (n : Fin m → ℕ) :
    HDirNonuniform n = Fintype.card (DirectedHamiltonianCycle
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin m ↦ Fin (n i)))) := by rfl

/-- Number of directed Hamiltonian cycles in `K_{n, ..., n}` (`m` parts of size `n`). -/
noncomputable def HDir (m n : ℕ) : ℕ :=
  Fintype.card (DirectedHamiltonianCycle (SimpleGraph.completeEquipartiteGraph m n))

/-- Definitional unfolding of `HDir`. -/
theorem HDir_def (m n : ℕ) :
    HDir m n = Fintype.card (DirectedHamiltonianCycle
      (SimpleGraph.completeEquipartiteGraph m n)) := by rfl

/-- Bridge identifying balanced undirected cycle count `H m n` with `HNonuniform`. -/
theorem H_eq_HNonuniform (m n : ℕ) : H m n = HNonuniform (m := m) (fun _ ↦ n) := by
  rw [H_def, HNonuniform_def]
  exact Fintype.card_congr
    (UndirectedHamiltonianCycle.congr
      SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph)

/-- Bridge identifying balanced directed cycle count `HDir m n` with `HDirNonuniform`. -/
theorem HDir_eq_HDirNonuniform (m n : ℕ) : HDir m n = HDirNonuniform (m := m) (fun _ ↦ n) := by
  rw [HDir_def, HDirNonuniform_def]
  exact Fintype.card_congr
    (DirectedHamiltonianCycle.congr
      SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph)

end CanonicalGraphCarriers

section TheoremTwoBijection

private def wordSeq {m : ℕ} {n : Fin m → ℕ} (hN : 0 < ∑ i, n i)
    (w : AdmissibleWordNonuniform n) (k : ℕ) : (i : Fin m) × Fin (n i) :=
  if hk : k < ∑ i, n i then w.word ⟨k, hk⟩ else w.word ⟨0, hN⟩

private lemma wordSeq_of_lt {m : ℕ} {n : Fin m → ℕ} (hN : 0 < ∑ i, n i)
    (w : AdmissibleWordNonuniform n) {k : ℕ} (hk : k < ∑ i, n i) :
    wordSeq hN w k = w.word ⟨k, hk⟩ := by
  simp only [wordSeq, hk, ↓reduceDIte]

private lemma wordSeq_hadj {m : ℕ} {n : Fin m → ℕ} (hN : 0 < ∑ i, n i)
    (w : AdmissibleWordNonuniform n) (i : ℕ) (hi : i < ∑ j, n j - 1) :
    (SimpleGraph.completeMultipartiteGraph (fun j : Fin m ↦ Fin (n j))).Adj
      (wordSeq hN w (0 + i)) (wordSeq hN w (0 + i + 1)) := by
  have hi1 : i < ∑ j, n j := by omega
  have hi2 : i + 1 < ∑ j, n j := by omega
  rw [zero_add, wordSeq_of_lt hN w hi1, wordSeq_of_lt hN w hi2]
  simp only [SimpleGraph.comap_adj, SimpleGraph.top_adj]
  exact (isSmirnov_def _).mp w.smirnov i hi2

/-- Bijection between nonuniform admissible words and Hamiltonian paths in the complete
multipartite graph `K_{n_1, ..., n_m}` whose first and last vertices lie in distinct parts. -/
def admissibleWordNonuniformEquivHamiltonianPath {m : ℕ} (n : Fin m → ℕ) (hN : 0 < ∑ i, n i) :
    AdmissibleWordNonuniform n ≃
      HamiltonianPathDistinctParts Sigma.fst
        (SimpleGraph.completeMultipartiteGraph (fun i : Fin m ↦ Fin (n i))) where
  toFun w :=
    let N := ∑ i, n i
    let walk := (walkOfFn (wordSeq hN w) 0 (N - 1) (wordSeq_hadj hN w)).copy
      (wordSeq_of_lt hN w hN) (by rw [zero_add, wordSeq_of_lt hN w (Nat.sub_lt hN zero_lt_one)])
    { fst := w.word ⟨0, hN⟩
      snd := w.word ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      walk := walk
      isHamiltonian := by
        rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq]
        refine ⟨?_, ?_⟩
        · rw [← SimpleGraph.Walk.IsPath.getVert_injOn_iff]
          intro i hi j hj hij
          simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_copy, walkOfFn_length,
            walk] at hi hj hij ⊢
          rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_copy,
            walkOfFn_getVert _ 0 (N - 1) _ hi, walkOfFn_getVert _ 0 (N - 1) _ hj] at hij
          rw [zero_add, zero_add, wordSeq_of_lt hN w (by omega),
            wordSeq_of_lt hN w (by omega)] at hij
          simpa [Fin.ext_iff] using w.bijective.injective hij
        · simp [walk, walkOfFn_length, Fintype.card_sigma, Fintype.card_fin, N]
      distinctParts := (hasDistinctEndpoints_def _).mp w.distinctEndpoints hN }
  invFun p :=
    let N := ∑ i, n i
    have hcard : Fintype.card ((i : Fin m) × Fin (n i)) = N := by simp [Fintype.card_sigma, N]
    have hlen : p.walk.length = N - 1 := by rw [p.isHamiltonian.length_eq, hcard]
    have hsup_len : p.walk.support.length = N := by rw [p.isHamiltonian.length_support, hcard]
    { word := fun k ↦ p.walk.getVert k.1
      bijective := by
        have hcomp : (fun k : Fin N ↦ p.walk.getVert k.1) =
            p.isHamiltonian.getVertEquiv ∘ Fin.cast hsup_len.symm := rfl
        rw [hcomp]
        exact p.isHamiltonian.getVertEquiv.bijective.comp (finCongr hsup_len.symm).bijective
      smirnov := (isSmirnov_def _).mpr fun i hi ↦ by
        have hadj := p.walk.adj_getVert_succ (by omega : i < p.walk.length)
        simpa only [SimpleGraph.comap_adj, SimpleGraph.top_adj] using hadj
      distinctEndpoints := (hasDistinctEndpoints_def _).mpr fun _ ↦ by
        have h0 : p.walk.getVert 0 = p.fst := p.walk.getVert_zero
        have hlast : p.walk.getVert (N - 1) = p.snd := by rw [← hlen, p.walk.getVert_length]
        rw [h0, hlast]; exact p.distinctParts }
  left_inv w := by
    apply AdmissibleWordNonuniform.ext; funext k
    simp only [SimpleGraph.Walk.getVert_copy]
    rw [walkOfFn_getVert _ 0 (∑ i, n i - 1) _ (by omega), zero_add, wordSeq_of_lt hN w k.isLt]
  right_inv p := by
    apply HamiltonianPathDistinctParts.ext
    refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
    · simp only [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, walkOfFn_length,
        p.isHamiltonian.length_support, Fintype.card_sigma, Fintype.card_fin]
      omega
    · rw [SimpleGraph.Walk.support_getElem_eq_getVert,
        SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.getVert_copy]
      have hi' : i ≤ ∑ i, n i - 1 := by
        rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, walkOfFn_length] at hi₁
        omega
      rw [walkOfFn_getVert _ 0 (∑ i, n i - 1) _ hi', zero_add, wordSeq_of_lt hN _ (by omega)]

/-- Accessing the `k`-th vertex along `admissibleWordNonuniformEquivHamiltonianPath n hN w`
recovers the `k`-th letter `w.word k`. -/
@[simp]
theorem admissibleWordNonuniformEquivHamiltonianPath_apply_getVert {m : ℕ} (n : Fin m → ℕ)
    (hN : 0 < ∑ i, n i) (w : AdmissibleWordNonuniform n) (k : Fin (∑ i, n i)) :
    (admissibleWordNonuniformEquivHamiltonianPath n hN w).walk.getVert k.1 = w.word k := by
  simp only [admissibleWordNonuniformEquivHamiltonianPath, Equiv.coe_fn_mk,
    SimpleGraph.Walk.getVert_copy]
  rw [walkOfFn_getVert _ 0 (∑ i, n i - 1) _ (by omega), zero_add, wordSeq_of_lt hN w k.isLt]

/-- Accessing the `k`-th letter of `(admissibleWordNonuniformEquivHamiltonianPath n hN).symm p`
returns the `k`-th vertex `p.walk.getVert k.1` of `p`. -/
@[simp]
theorem admissibleWordNonuniformEquivHamiltonianPath_symm_apply_word {m : ℕ} (n : Fin m → ℕ)
    (hN : 0 < ∑ i, n i)
    (p : HamiltonianPathDistinctParts Sigma.fst
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin m ↦ Fin (n i))))
    (k : Fin (∑ i, n i)) :
    ((admissibleWordNonuniformEquivHamiltonianPath n hN).symm p).word k =
      p.walk.getVert k.1 := by rfl

/-- Bijection between balanced admissible words `AdmissibleWord m n` and Hamiltonian paths in the
complete equipartite graph `SimpleGraph.completeEquipartiteGraph m n` whose endpoints lie in
distinct parts. -/
def admissibleWordEquivHamiltonianPath {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    AdmissibleWord m n ≃
      HamiltonianPathDistinctParts Prod.fst (SimpleGraph.completeEquipartiteGraph m n) :=
  have hsum : (∑ _ : Fin m, n) = m * n := by simp [Finset.sum_const, smul_eq_mul]
  have hN : 0 < ∑ _ : Fin m, n := by rw [hsum]; exact Nat.mul_pos hm hn
  let eG : SimpleGraph.completeMultipartiteGraph (fun _ : Fin m ↦ Fin n) ≃g
      SimpleGraph.completeEquipartiteGraph m n :=
    SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph.symm
  (admissibleWordEquivNonuniform m n).trans
    ((admissibleWordNonuniformEquivHamiltonianPath (fun _ ↦ n) hN).trans
      (HamiltonianPathDistinctParts.congr eG fun _ _ ↦ Iff.rfl))

end TheoremTwoBijection

section EnumerationFormulas

private lemma wordOfDirectedCycle_bijective {m : ℕ} (n : Fin m → ℕ)
    (v₀ : (i : Fin m) × Fin (n i))
    (d : DirectedHamiltonianCycle
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin m ↦ Fin (n i)))) :
    Function.Bijective (fun k : Fin (∑ i, n i) ↦ (d.next ^ k.1) v₀) := by
  have hcard : Nat.card ((i : Fin m) × Fin (n i)) = ∑ i, n i := by
    simp [Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun k₁ k₂ hk ↦ Fin.ext ?_, by
    simp [Fintype.card_sigma]⟩
  exact d.injOn_pow_apply v₀ (Set.mem_Iio.mpr (by rw [hcard]; exact k₁.isLt))
    (Set.mem_Iio.mpr (by rw [hcard]; exact k₂.isLt)) hk

/-- Bijection between nonuniform admissible words and pairs `(startVertex, directedCycle)` when
`3 ≤ ∑ i, n i`. -/
noncomputable def admissibleWordNonuniformEquivProdDirectedCycle {m : ℕ} (n : Fin m → ℕ)
    (hN : 3 ≤ ∑ i, n i) :
    AdmissibleWordNonuniform n ≃
      ((i : Fin m) × Fin (n i)) ×
        DirectedHamiltonianCycle
          (SimpleGraph.completeMultipartiteGraph (fun i : Fin m ↦ Fin (n i))) :=
  let N := ∑ i, n i
  let V := (i : Fin m) × Fin (n i)
  have hN_pos : 0 < N := by omega
  have hcard : Nat.card V = N := by simp [Nat.card_eq_fintype_card, Fintype.card_sigma, V, N]
  have : NeZero N := ⟨hN_pos.ne'⟩
  { toFun := fun w ↦
      let e : Fin N ≃ V := Equiv.ofBijective w.word w.bijective
      let next : Equiv.Perm V := e.symm.trans ((finStepPerm N).trans e)
      have hnext_apply : ∀ k : Fin N, next (w.word k) = w.word (k + 1) := fun k ↦ by
        change (e.symm.trans ((finStepPerm N).trans e)) (e k) = e (k + 1)
        simp [finStepPerm, Equiv.symm_apply_apply]
      (w.word ⟨0, hN_pos⟩,
        { next := next
          three_le_card := hcard ▸ hN
          adj_next := fun x ↦ by
            obtain ⟨k, rfl⟩ := e.surjective x
            change (w.word k).1 ≠ (next (w.word k)).1
            rw [hnext_apply k]
            rcases Nat.lt_or_ge (k.1 + 1) N with hlt | hge
            · rw [show k + 1 = ⟨k.1 + 1, hlt⟩ from
                Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hlt])]
              exact (isSmirnov_def _).mp w.smirnov k.1 hlt
            · have hk_lt := k.isLt
              rw [show k + 1 = ⟨0, hN_pos⟩ from
                  Fin.ext (by simp [Fin.val_add, show k.1 + 1 = N by omega]),
                show k = ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩ from Fin.ext (by dsimp; omega)]
              exact ((hasDistinctEndpoints_def _).mp w.distinctEndpoints hN_pos).symm
          single_orbit := fun x y ↦ by
            obtain ⟨i, rfl⟩ := e.surjective x
            obtain ⟨j, rfl⟩ := e.surjective y
            refine ⟨(j - i).1, ?_⟩
            rw [stepPermConj_pow]
            congr 1; apply Fin.ext; rw [finStepPerm_pow_apply]
            have h : (i + (j - i)).1 = j.1 := congrArg Fin.val (add_sub_cancel i j)
            rwa [Fin.val_add] at h })
    invFun := fun p ↦
      let v₀ := p.1
      let d := p.2
      let word : Fin N → V := fun k ↦ (d.next ^ k.1) v₀
      { word := word
        bijective := wordOfDirectedCycle_bijective n v₀ d
        smirnov := (isSmirnov_def _).mpr fun i hi ↦ by
          change (word ⟨i, by omega⟩).1 ≠ (word ⟨i + 1, hi⟩).1
          have hpow : (d.next ^ (i + 1)) v₀ = d.next ((d.next ^ i) v₀) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          have hadj := d.adj_next ((d.next ^ i) v₀)
          simp only [SimpleGraph.comap_adj, SimpleGraph.top_adj] at hadj
          simpa [word, hpow] using hadj
        distinctEndpoints := (hasDistinctEndpoints_def _).mpr fun _ ↦ by
          have hadj := d.adj_next ((d.next ^ (N - 1)) v₀)
          have hpowN : d.next ((d.next ^ (N - 1)) v₀) = v₀ := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hN_pos,
              ← hcard, d.pow_card_apply v₀]
          rw [hpowN] at hadj
          simp only [SimpleGraph.comap_adj, SimpleGraph.top_adj] at hadj
          exact hadj.symm }
    left_inv := fun w ↦ by
      apply AdmissibleWordNonuniform.ext; funext k; dsimp only
      let e : Fin N ≃ V := Equiv.ofBijective w.word w.bijective
      change ((e.symm.trans ((finStepPerm N).trans e)) ^ k.1) (e ⟨0, hN_pos⟩) = e k
      rw [stepPermConj_pow]
      congr 1; apply Fin.ext; rw [finStepPerm_pow_apply, zero_add]
      exact Nat.mod_eq_of_lt k.isLt
    right_inv := fun p ↦ by
      rcases p with ⟨v₀, d⟩
      apply Prod.ext
      · simp
      · apply DirectedHamiltonianCycle.ext; apply Equiv.Perm.ext; intro x; dsimp only
        let word : Fin N → V := fun k ↦ (d.next ^ k.1) v₀
        let e : Fin N ≃ V := Equiv.ofBijective word (wordOfDirectedCycle_bijective n v₀ d)
        obtain ⟨k, rfl⟩ := e.surjective x
        have he_next : (e.symm.trans ((finStepPerm N).trans e)) (e k) = e (k + 1) := by
          simp [finStepPerm, Equiv.symm_apply_apply]
        rw [he_next, Equiv.ofBijective_apply, Equiv.ofBijective_apply]
        dsimp only [word]
        rcases Nat.lt_or_ge (k.1 + 1) N with hlt | hge
        · rw [show (k + 1).1 = k.1 + 1 by simp [Fin.val_add, Nat.mod_eq_of_lt hlt],
            pow_succ', Equiv.Perm.mul_apply]
        · have hk_lt := k.isLt
          have hk1 : k.1 + 1 = N := by omega
          rw [show (k + 1).1 = 0 by simp [Fin.val_add, hk1], pow_zero, Equiv.Perm.one_apply,
            ← Equiv.Perm.mul_apply, ← pow_succ', hk1, ← hcard, d.pow_card_apply v₀] }

/-- Every undirected Hamiltonian cycle in `K_{n_1, ..., n_m}` admits two opposite orientations,
giving `HDirNonuniform n = 2 * HNonuniform n`. -/
theorem HDirNonuniform_eq_two_mul_HNonuniform {m : ℕ} (n : Fin m → ℕ) :
    HDirNonuniform n = 2 * HNonuniform n := by
  rw [HDirNonuniform_def, HNonuniform_def,
    Fintype.card_congr (directedCycleEquivBoolProdUndirectedCycle _),
    Fintype.card_prod, Fintype.card_bool]

/-- Balanced orientation factor: `HDir m n = 2 * H m n`. -/
theorem HDir_eq_two_mul_H (m n : ℕ) : HDir m n = 2 * H m n := by
  rw [HDir_eq_HDirNonuniform, H_eq_HNonuniform, HDirNonuniform_eq_two_mul_HNonuniform]

/-- Degenerate `m ≤ 1` multipartite graphs admit no directed Hamiltonian cycles. -/
theorem HDirNonuniform_eq_zero_of_le_one {m : ℕ} (hm : m ≤ 1) (n : Fin m → ℕ) :
    HDirNonuniform n = 0 := by
  rw [HDirNonuniform_def, Fintype.card_eq_zero_iff]
  refine ⟨fun d ↦ ?_⟩
  obtain ⟨v⟩ := d.nonempty
  have hadj := d.adj_next v
  simp only [SimpleGraph.comap_adj, SimpleGraph.top_adj] at hadj
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact v.1.elim0
  · exact hadj (Subsingleton.elim v.1 (d.next v).1)

/-- Degenerate `m ≤ 1` multipartite graphs admit no undirected Hamiltonian cycles. -/
theorem HNonuniform_eq_zero_of_le_one {m : ℕ} (hm : m ≤ 1) (n : Fin m → ℕ) :
    HNonuniform n = 0 := by
  have h := HDirNonuniform_eq_two_mul_HNonuniform n
  rw [HDirNonuniform_eq_zero_of_le_one hm n] at h; omega

/-- Single-part nonempty alphabets admit no admissible words. -/
theorem WNonuniform_eq_zero_of_m_eq_one (n : Fin 1 → ℕ) (hn : 1 ≤ n 0) : WNonuniform n = 0 := by
  rw [WNonuniform_def, Fintype.card_eq_zero_iff]
  refine ⟨fun w ↦ ?_⟩
  have hsum : (∑ i : Fin 1, n i) = n 0 := by simp
  exact (hasDistinctEndpoints_def _).mp w.distinctEndpoints (by omega) (Subsingleton.elim _ _)

/-- Directed Hamiltonian cycle count identity: `(∑ i, n i) * HDirNonuniform n = WNonuniform n`
when `3 ≤ ∑ i, n i ∨ m ≤ 1` and `0 < ∑ i, n i`. -/
theorem HDirNonuniform_mul_sum_eq {m : ℕ} (n : Fin m → ℕ) (hpos : 0 < ∑ i, n i)
    (hN : 3 ≤ ∑ i, n i ∨ m ≤ 1) : (∑ i, n i) * HDirNonuniform n = WNonuniform n := by
  rcases hN with h3 | hm
  · rw [WNonuniform_def, HDirNonuniform_def,
      Fintype.card_congr (admissibleWordNonuniformEquivProdDirectedCycle n h3),
      Fintype.card_prod, Fintype.card_sigma]
    simp [Fintype.card_fin]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp at hpos
    · have hn0 : 1 ≤ n 0 := Nat.succ_le_of_lt (by simpa using hpos)
      rw [HDirNonuniform_eq_zero_of_le_one (by omega) n, WNonuniform_eq_zero_of_m_eq_one n hn0]
      simp

/-- Exact natural-number division formula for the directed Hamiltonian cycle count
`HDirNonuniform n` in `K_{n_1, ..., n_m}` when `0 < ∑ i, n i` and `3 ≤ ∑ i, n i ∨ m ≤ 1`. -/
theorem HDirNonuniform_eq_div_nat {m : ℕ} (n : Fin m → ℕ) (hpos : 0 < ∑ i, n i)
    (hN : 3 ≤ ∑ i, n i ∨ m ≤ 1) :
    HDirNonuniform n = ((∏ i, (n i).factorial) * SNonuniform n) / (∑ i, n i) := by
  have hmul := HDirNonuniform_mul_sum_eq n hpos hN
  rw [WNonuniform_eq_SNonuniform_mul_prod_factorial, mul_comm (SNonuniform n)] at hmul
  rw [← hmul, Nat.mul_div_cancel_left _ hpos]

/-- Rational formula for the directed Hamiltonian cycle count `HDirNonuniform n` in terms of
`SNonuniform n` when `0 < ∑ i, n i` and `3 ≤ ∑ i, n i ∨ m ≤ 1`. -/
theorem HDirNonuniform_eq_div {m : ℕ} (n : Fin m → ℕ) (hpos : 0 < ∑ i, n i)
    (hN : 3 ≤ ∑ i, n i ∨ m ≤ 1) :
    (HDirNonuniform n : ℚ) =
      ((∏ i, ((n i).factorial : ℚ)) / (∑ i, (n i : ℚ))) * (SNonuniform n : ℚ) := by
  have hmul := HDirNonuniform_mul_sum_eq n hpos hN
  rw [WNonuniform_eq_SNonuniform_mul_prod_factorial, mul_comm (SNonuniform n),
    mul_comm (∑ i, n i)] at hmul
  have hq : (HDirNonuniform n : ℚ) * (∑ i, (n i : ℚ)) =
      (∏ i, ((n i).factorial : ℚ)) * (SNonuniform n : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_prod] using congrArg (Nat.cast (R := ℚ)) hmul
  rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hpos.ne')]; exact hq

/-- Multiplicative identity `2 * (∑ i, n i) * HNonuniform n = WNonuniform n` relating undirected
Hamiltonian cycles in `K_{n_1, ..., n_m}` to nonuniform admissible words when `0 < ∑ i, n i` and
`3 ≤ ∑ i, n i ∨ m ≤ 1`. -/
theorem HNonuniform_mul_eq {m : ℕ} (n : Fin m → ℕ) (hpos : 0 < ∑ i, n i)
    (hN : 3 ≤ ∑ i, n i ∨ m ≤ 1) : 2 * (∑ i, n i) * HNonuniform n = WNonuniform n := by
  calc 2 * (∑ i, n i) * HNonuniform n = (∑ i, n i) * (2 * HNonuniform n) := by ring
    _ = (∑ i, n i) * HDirNonuniform n := by rw [← HDirNonuniform_eq_two_mul_HNonuniform]
    _ = WNonuniform n := HDirNonuniform_mul_sum_eq n hpos hN

/-- Exact natural-number division formula for the undirected Hamiltonian cycle count
`HNonuniform n` in `K_{n_1, ..., n_m}` when `0 < ∑ i, n i` and `3 ≤ ∑ i, n i ∨ m ≤ 1`. -/
theorem HNonuniform_eq_div_nat {m : ℕ} (n : Fin m → ℕ) (hpos : 0 < ∑ i, n i)
    (hN : 3 ≤ ∑ i, n i ∨ m ≤ 1) :
    HNonuniform n = ((∏ i, (n i).factorial) * SNonuniform n) / (2 * ∑ i, n i) := by
  have hmul := HNonuniform_mul_eq n hpos hN
  rw [WNonuniform_eq_SNonuniform_mul_prod_factorial, mul_comm (SNonuniform n)] at hmul
  rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]

/-- Rational formula for the undirected Hamiltonian cycle count `HNonuniform n` in terms of
`SNonuniform n` when `0 < ∑ i, n i` and `3 ≤ ∑ i, n i ∨ m ≤ 1`. -/
theorem HNonuniform_eq_div {m : ℕ} (n : Fin m → ℕ) (hpos : 0 < ∑ i, n i)
    (hN : 3 ≤ ∑ i, n i ∨ m ≤ 1) :
    (HNonuniform n : ℚ) =
      ((∏ i, ((n i).factorial : ℚ)) / (2 * ∑ i, (n i : ℚ))) * (SNonuniform n : ℚ) := by
  have hmul := HNonuniform_mul_eq n hpos hN
  rw [WNonuniform_eq_SNonuniform_mul_prod_factorial, mul_comm (SNonuniform n),
    mul_comm (2 * ∑ i, n i)] at hmul
  have hq : (HNonuniform n : ℚ) * (2 * ∑ i, (n i : ℚ)) =
      (∏ i, ((n i).factorial : ℚ)) * (SNonuniform n : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_prod, Nat.cast_ofNat] using
      congrArg (Nat.cast (R := ℚ)) hmul
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero (by exact_mod_cast hpos.ne'))]
  exact hq

/-- Multiplicative identity `2 * (m * n) * H m n = W m n` for undirected Hamiltonian cycles in
`SimpleGraph.completeEquipartiteGraph m n` when `1 ≤ m`, `1 ≤ n`, and `3 ≤ m * n ∨ m ≤ 1`. -/
theorem H_mul_eq (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 3 ≤ m * n ∨ m ≤ 1) :
    2 * (m * n) * H m n = W m n := by
  have hsum : (∑ _ : Fin m, n) = m * n := by simp [Finset.sum_const, smul_eq_mul]
  rw [H_eq_HNonuniform, W_eq_WNonuniform]
  simpa only [hsum] using HNonuniform_mul_eq (m := m) (fun _ ↦ n)
    (by rw [hsum]; exact Nat.mul_pos hm hn) (by rwa [hsum])

/-- Exact natural-number division identity `H m n = W m n / (2 * m * n)` when `1 ≤ m`, `1 ≤ n`,
and `3 ≤ m * n ∨ m ≤ 1`. -/
theorem H_eq_W_div_nat (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 3 ≤ m * n ∨ m ≤ 1) :
    H m n = W m n / (2 * m * n) := by
  have hmul := H_mul_eq m n hm hn hN
  rw [← hmul, show 2 * (m * n) = 2 * m * n by ring,
    Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.mul_pos (by omega) hm) hn)]

/-- Rational identity `(H m n : ℚ) = (W m n : ℚ) / (2 * m * n)` when `1 ≤ m`, `1 ≤ n`, and
`3 ≤ m * n ∨ m ≤ 1`. -/
theorem H_eq_W_div (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 3 ≤ m * n ∨ m ≤ 1) :
    (H m n : ℚ) = (W m n : ℚ) / (2 * m * n) := by
  have hmul := H_mul_eq m n hm hn hN
  rw [show 2 * (m * n) = 2 * m * n by ring, mul_comm (2 * m * n)] at hmul
  have hq : (H m n : ℚ) * (2 * m * n) = (W m n : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := ℚ)) hmul
  exact (eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero
    (by exact_mod_cast (by omega : m ≠ 0))) (by exact_mod_cast (by omega : n ≠ 0)))).mpr hq

/-- Exact natural-number division formula `H m n = (n! ^ m * S m n) / (2 * m * n)` when `1 ≤ m`,
`1 ≤ n`, and `3 ≤ m * n ∨ m ≤ 1`. -/
theorem H_eq_S_mul_factorial_pow_div_nat (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hN : 3 ≤ m * n ∨ m ≤ 1) : H m n = (n.factorial ^ m * S m n) / (2 * m * n) := by
  rw [H_eq_W_div_nat m n hm hn hN, W_eq_S_mul_factorial_pow m n hm hn, mul_comm]

/-- Rational formula `(H m n : ℚ) = (n! : ℚ) ^ m / (2 * m * n) * (S m n : ℚ)` when `1 ≤ m`,
`1 ≤ n`, and `3 ≤ m * n ∨ m ≤ 1`. -/
theorem H_eq_S_mul_factorial_pow_div (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hN : 3 ≤ m * n ∨ m ≤ 1) :
    (H m n : ℚ) = (n.factorial : ℚ) ^ m / (2 * m * n) * (S m n : ℚ) := by
  rw [H_eq_W_div m n hm hn hN, W_eq_S_mul_factorial_pow m n hm hn]; push_cast; ring

/-- Exact natural-number division formula for the undirected Hamiltonian cycle count of the
complete tripartite graph `K_{p,q,r}` (`p, q, r ≥ 1`):
`H(p,q,r) = (p! * q! * r! * S(p,q,r)) / (2 * (p + q + r))`. -/
theorem H_tripartite_eq_nat {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    HNonuniform ![p, q, r] =
      (p.factorial * q.factorial * r.factorial * SNonuniform ![p, q, r]) / (2 * (p + q + r)) := by
  have hsum : (∑ i : Fin 3, ![p, q, r] i) = p + q + r := by simp [Fin.sum_univ_three, add_assoc]
  have hprod : (∏ i : Fin 3, (![p, q, r] i).factorial) =
      p.factorial * q.factorial * r.factorial := by simp [Fin.prod_univ_three, mul_assoc]
  rw [HNonuniform_eq_div_nat ![p, q, r] (by rw [hsum]; omega) (Or.inl (by rw [hsum]; omega)),
    hsum, hprod]

/-- Rational formula for the undirected Hamiltonian cycle count of the complete tripartite graph
`K_{p,q,r}` (`p, q, r ≥ 1`): `H(p,q,r) = (p! q! r!) / (2 * (p + q + r)) * S(p,q,r)`. -/
theorem H_tripartite_eq {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    (HNonuniform ![p, q, r] : ℚ) =
      (p.factorial * q.factorial * r.factorial : ℚ) / (2 * (p + q + r)) *
        (SNonuniform ![p, q, r] : ℚ) := by
  have hsum : (∑ i : Fin 3, ![p, q, r] i) = p + q + r := by simp [Fin.sum_univ_three, add_assoc]
  have hprod : (∏ i : Fin 3, ((![p, q, r] i).factorial : ℚ)) =
      (p.factorial * q.factorial * r.factorial : ℚ) := by simp [Fin.prod_univ_three, mul_assoc]
  have hrat := HNonuniform_eq_div ![p, q, r] (by rw [hsum]; omega) (Or.inl (by rw [hsum]; omega))
  have hsum_q : (∑ i : Fin 3, (![p, q, r] i : ℚ)) = (p + q + r : ℚ) := by
    simp [Fin.sum_univ_three, add_assoc]
  rw [hrat, hprod, hsum_q]

end EnumerationFormulas

section SmallCasesAndErrata

/-- There are no undirected Hamiltonian cycles in `K_{1,1}` (`2 < 3` vertices). -/
theorem H_two_one_eq_zero : H 2 1 = 0 := by
  rw [H_def]
  have : IsEmpty (UndirectedHamiltonianCycle (SimpleGraph.completeEquipartiteGraph 2 1)) :=
    UndirectedHamiltonianCycle.isEmpty_of_card_lt_three (by simp) _
  exact Fintype.card_eq_zero

/-- There are no directed Hamiltonian cycles in `K_{1,1}` (`2 < 3` vertices). -/
theorem HDir_two_one_eq_zero : HDir 2 1 = 0 := by
  rw [HDir_def]
  have : IsEmpty (DirectedHamiltonianCycle (SimpleGraph.completeEquipartiteGraph 2 1)) :=
    DirectedHamiltonianCycle.isEmpty_of_card_lt_three (by simp) _
  exact Fintype.card_eq_zero

/-- Exact nonuniform color-word count `S(1,1) = 2`. -/
theorem SNonuniform_one_one : SNonuniform ![1, 1] = 2 := by
  have h : (![1, 1] : Fin 2 → ℕ) = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
  rw [SNonuniform_def, h, ← S_def, S_one (by omega)]; decide

/-- Boundary counterexample at `(m, n) = (2, 1)` (`K_{1,1}`, `N = 2 < 3` vertices) showing the
unconditional `1 / (2 N)` quotient formula fails without `3 ≤ N`:
`H 2 1 = 0 ≠ 1 / 2 = (1!)^2 / (2 * 2 * 1) * S 2 1`. -/
theorem cor_Hm_two_one_counterexample :
    (H 2 1 : ℚ) ≠ ((1 : ℕ).factorial : ℚ) ^ 2 / (2 * 2 * 1) * (S 2 1 : ℚ) := by
  have hS : S 2 1 = 2 := by rw [S_one (by omega)]; decide
  rw [H_two_one_eq_zero, hS]; norm_num

/-- Boundary counterexample at `K_{1,1}` (`N = 2 < 3` vertices) showing the unconditional `1 / N`
directed-cycle quotient formula fails without `3 ≤ N`:
`HDir 2 1 = 0 ≠ 1 = (1! * 1!) / 2 * S(1,1)`. -/
theorem cor_directed_two_one_counterexample :
    (HDir 2 1 : ℚ) ≠
      ((1 : ℕ).factorial * (1 : ℕ).factorial : ℚ) / 2 * (SNonuniform ![1, 1] : ℚ) := by
  rw [HDir_two_one_eq_zero, SNonuniform_one_one]; norm_num

/-- For `m = 2` and `1 ≤ n`, every binary circular Smirnov word alternates (`S 2 n = 2`). -/
theorem S_two (n : ℕ) (hn : 1 ≤ n) : S 2 n = 2 := by
  classical
  have hsum : (∑ _ : Fin 2, n) = 2 * n := by simp [Finset.sum_const, smul_eq_mul]
  have hpos : 0 < ∑ _ : Fin 2, n := by rw [hsum]; omega
  let e : CircularSmirnovWord (m := 2) (fun _ ↦ n) ≃ Fin 2 :=
    { toFun := fun w ↦ w.word ⟨0, hpos⟩
      invFun := fun c ↦
        let f : Fin (∑ _ : Fin 2, n) → Fin 2 := fun k ↦ ⟨(c.1 + k.1) % 2, Nat.mod_lt _ (by omega)⟩
        { word := f
          occCount_eq := fun i ↦ by
            rw [Function.occCount_def, Nat.card_eq_fintype_card]
            let g : {k : Fin (∑ _ : Fin 2, n) // f k = i} ≃ Fin n :=
              { toFun := fun k ↦
                  ⟨k.1.1 / 2, by have hlt : (k.1 : ℕ) < 2 * n := hsum ▸ k.1.isLt; omega⟩
                invFun := fun j ↦ ⟨⟨2 * j.1 + ((i.1 + 2 - c.1) % 2), by rw [hsum]; omega⟩,
                  Fin.ext (by dsimp only [f]; omega)⟩
                left_inv := fun k ↦ Subtype.ext (Fin.ext (by
                  have hki : (c.1 + k.1.1) % 2 = i.1 := congrArg Fin.val k.2
                  dsimp only; omega))
                right_inv := fun j ↦ Fin.ext (by dsimp only; omega) }
            simpa using Fintype.card_congr g
          smirnov := (isSmirnov_def _).mpr fun i hi h ↦ by
            have hval := congrArg Fin.val h; dsimp only [f] at hval; omega
          distinctEndpoints := (hasDistinctEndpoints_def _).mpr fun _ h ↦ by
            have hval := congrArg Fin.val h; dsimp only [f] at hval; rw [hsum] at hval; omega }
      left_inv := fun w ↦ by
        apply CircularSmirnovWord.ext; funext k
        have hstep : ∀ (j : ℕ) (hj : j < ∑ _ : Fin 2, n),
            (w.word ⟨j, hj⟩).1 = ((w.word ⟨0, hpos⟩).1 + j) % 2 := by
          intro j
          induction j with
          | zero => intro _; simp [Nat.mod_eq_of_lt (w.word ⟨0, hpos⟩).isLt]
          | succ j ih =>
            intro hj
            have hne : (w.word ⟨j, by omega⟩).1 ≠ (w.word ⟨j + 1, hj⟩).1 :=
              fun h ↦ (isSmirnov_def _).mp w.smirnov j hj (Fin.ext h)
            have hj_eq := ih (by omega)
            have hb1 : (w.word ⟨j, by omega⟩).1 < 2 := (w.word ⟨j, by omega⟩).isLt
            have hb2 : (w.word ⟨j + 1, hj⟩).1 < 2 := (w.word ⟨j + 1, hj⟩).isLt
            omega
        exact Fin.ext (hstep k.1 k.isLt).symm
      right_inv := fun c ↦ Fin.ext (by simp [Nat.mod_eq_of_lt c.isLt]) }
  rw [S_def, Fintype.card_congr e, Fintype.card_fin]

/-- Exact formula for `K_{n,n}` (`n ≥ 2`) over `ℕ`: `H 2 n = (n!)^2 / (2 * n)`. -/
theorem H_two_eq_nat (n : ℕ) (hn : 2 ≤ n) : H 2 n = n.factorial ^ 2 / (2 * n) := by
  have hdiv := H_eq_S_mul_factorial_pow_div_nat 2 n (by omega) (by omega) (Or.inl (by omega))
  rw [S_two n (by omega), show 2 * 2 * n = (2 * n) * 2 by ring,
    Nat.mul_div_mul_right (n.factorial ^ 2) (2 * n) (by omega)] at hdiv
  exact hdiv

/-- Classical formula for `K_{n,n}` (`n ≥ 2`) over `ℚ`: `H_2(n) = (n!)^2 / (2n)`. -/
theorem H_two_eq (n : ℕ) (hn : 2 ≤ n) : (H 2 n : ℚ) = (n.factorial : ℚ) ^ 2 / (2 * n) := by
  have hdiv := H_eq_S_mul_factorial_pow_div 2 n (by omega) (by omega) (Or.inl (by omega))
  rw [S_two n (by omega)] at hdiv; rw [hdiv]; ring

/-- Concrete small case `H 2 2 = 1`: `K_{2,2} ≃ C_4` has a unique undirected Hamiltonian cycle. -/
theorem H_two_two : H 2 2 = 1 := by rw [H_two_eq_nat 2 (by omega)]; decide

/-- Single-part balanced complete equipartite graphs admit no Hamiltonian cycles. -/
theorem H_one_eq_zero (n : ℕ) : H 1 n = 0 := by
  rw [H_eq_HNonuniform]; exact HNonuniform_eq_zero_of_le_one (by omega) _

/-- Concrete small case `H 3 1 = 1`: `K_{1,1,1} = K_3` has a unique undirected Hamiltonian
cycle. -/
theorem H_three_one : H 3 1 = 1 := by
  rw [H_eq_S_mul_factorial_pow_div_nat 3 1 (by omega) (by omega) (Or.inl (by omega)), S_three_one]
  decide

end SmallCasesAndErrata

end Papers.arxiv_2510_26597
