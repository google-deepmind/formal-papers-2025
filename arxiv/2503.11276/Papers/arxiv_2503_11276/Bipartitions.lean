module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Permutation
   Equivariant Neural Networks for Symmetric Tensors", arXiv:2503.11276 (v2),
   https://arxiv.org/abs/2503.11276v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Sym.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.Data.Sym.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Sym.Card

/-!
# $(k,l)$-Bipartitions, Coarsening Order, and $S_n$-Orbit Correspondence

This module formalizes $(k,l)$-bipartitions (multisets of nonzero pairs in `ℕ × ℕ` summing
to `(k, l)`), their block-count enumeration functions $p_n(k,l)$ and $p(k,l)$, the coarsening
partial order $\preceq$, and Proposition `\ref{orbitsdiags}` of `arXiv:2503.11276` (`v1`),
identifying the orbits of `Equiv.Perm (Fin n)` acting on `Sym (Fin n) l × Sym (Fin n) k`
with $(k,l)$-bipartitions having at most `n` blocks.

## Main definitions

- `Papers.arxiv_2503_11276.Bipartition`: $(k,l)$-bipartitions as multisets of nonzero `ℕ × ℕ`
  pairs (allowing repeated blocks) summing to `k` and `l`.
- `Papers.arxiv_2503_11276.pBounded`, `Papers.arxiv_2503_11276.pTotal`: counts $p_n(k,l)$
  and $p(k,l)$.
- `Papers.arxiv_2503_11276.Bipartition.Refines`: coarsening partial order $\pi \preceq \theta$.
- `Papers.arxiv_2503_11276.symPermMulAction`: the $S_n$-action on `Sym (Fin n) k` (registered
  as a `scoped` `MulAction` instance inside `namespace Papers.arxiv_2503_11276`).
- `Papers.arxiv_2503_11276.orbitBipartition`: the $(k,l)$-bipartition associated with an element
  of `Sym (Fin n) l × Sym (Fin n) k`.
- `Papers.arxiv_2503_11276.orbitQuotientEquivBipartition`: bijection between
  `MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Sym (Fin n) l × Sym (Fin n) k)` and
  `{π : Bipartition k l // π.parts.card ≤ n}` (Proposition `\ref{orbitsdiags}`).

## Main results

- `Papers.arxiv_2503_11276.pBounded_comm`, `Papers.arxiv_2503_11276.pTotal_comm`,
  `Papers.arxiv_2503_11276.pTotal_eq_pBounded_add`,
  `Papers.arxiv_2503_11276.pTotal_zero_right`: symmetry and boundary identities for $p_n$ and
  $p$.
- `Papers.arxiv_2503_11276.Bipartition.instPartialOrder`: `PartialOrder (Bipartition k l)`.
- `Papers.arxiv_2503_11276.card_orbitQuotient_eq_pBounded`: cardinality of the orbit space equals
  $p_n(k,l)$.
-/

@[expose] public section

namespace Papers.arxiv_2503_11276

private theorem multiset_map_le_sum {α : Type*} (M : Multiset α) (f g : α → ℕ)
    (h : ∀ a ∈ M, f a ≤ g a) : (M.map f).sum ≤ (M.map g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact Nat.add_le_add (h a (Multiset.mem_cons_self a M))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private theorem finset_univ_val_map_eq_ofFn {t : ℕ} {α : Type*} (f : Fin t → α) :
    (Finset.univ : Finset (Fin t)).val.map f = ↑(List.ofFn f) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, List.ofFn_succ, ← Multiset.cons_coe]
    congr 1
    rw [Finset.map_val, Multiset.map_map]
    exact ih (f ∘ Fin.succ)

/-! ### $(k,l)$-Bipartitions -/

/-- A `(k, l)`-bipartition is a multiset of nonzero pairs `(x, y) : ℕ × ℕ` (with repeated blocks
allowed) whose first coordinates sum to `k` and second coordinates sum to `l`. -/
@[ext]
structure Bipartition (k l : ℕ) where
  /-- The multiset of blocks `[x_i, y_i]` of the bipartition. -/
  parts : Multiset (ℕ × ℕ)
  /-- Every block has at least one nonzero entry. -/
  parts_ne_zero : ∀ {p}, p ∈ parts → p ≠ (0, 0)
  /-- The first coordinates (input wires) sum to `k`. -/
  sum_fst : (parts.map Prod.fst).sum = k
  /-- The second coordinates (output wires) sum to `l`. -/
  sum_snd : (parts.map Prod.snd).sum = l
  deriving DecidableEq

namespace Bipartition

variable {k l : ℕ}

/-- Every block `[x, y]` of a `(k, l)`-bipartition has positive wire total `0 < x + y`. -/
theorem pos_add_of_mem {π : Bipartition k l} {p : ℕ × ℕ} (hp : p ∈ π.parts) :
    0 < p.1 + p.2 := by
  have hne := π.parts_ne_zero hp
  rcases p with ⟨x, y⟩
  exact Nat.pos_of_ne_zero fun h => hne (Prod.ext (Nat.eq_zero_of_add_eq_zero_right h)
    (Nat.eq_zero_of_add_eq_zero_left h))

/-- Every block `[x, y]` of a `(k, l)`-bipartition satisfies `x ≤ k`. -/
theorem fst_le_of_mem {π : Bipartition k l} {p : ℕ × ℕ} (hp : p ∈ π.parts) : p.1 ≤ k := by
  rw [← π.sum_fst]
  exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)

/-- Every block `[x, y]` of a `(k, l)`-bipartition satisfies `y ≤ l`. -/
theorem snd_le_of_mem {π : Bipartition k l} {p : ℕ × ℕ} (hp : p ∈ π.parts) : p.2 ≤ l := by
  rw [← π.sum_snd]
  exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.snd hp)

/-- Total wire count `(parts.map (fun p => p.1 + p.2)).sum` equals `k + l`. -/
theorem sum_add_eq (π : Bipartition k l) :
    (π.parts.map (fun p : ℕ × ℕ => p.1 + p.2)).sum = k + l := by
  have hsum (M : Multiset (ℕ × ℕ)) :
      (M.map (fun p : ℕ × ℕ => p.1 + p.2)).sum = (M.map Prod.fst).sum + (M.map Prod.snd).sum := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons p M ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      omega
  rw [hsum, π.sum_fst, π.sum_snd]

/-- Every `(k, l)`-bipartition has at most `k + l` blocks. -/
theorem card_parts_le (π : Bipartition k l) : π.parts.card ≤ k + l := by
  calc
    π.parts.card = (π.parts.map (fun _ : ℕ × ℕ => (1 : ℕ))).sum := by simp
    _ ≤ (π.parts.map (fun p : ℕ × ℕ => p.1 + p.2)).sum :=
      multiset_map_le_sum π.parts _ _ fun p hp => pos_add_of_mem hp
    _ = k + l := π.sum_add_eq

/-- Number of blocks `t` in a `(k, l)`-bipartition. -/
def numBlocks (π : Bipartition k l) : ℕ := π.parts.card

@[simp]
theorem numBlocks_def (π : Bipartition k l) : π.numBlocks = π.parts.card := rfl

/-- Bounded multiset encoding of `π.parts`. -/
def toSym (π : Bipartition k l) :
    Sym (Fin (k + 1) × Fin (l + 1)) π.parts.card :=
  ⟨π.parts.attach.map fun p =>
      (⟨p.1.1, Nat.lt_succ_of_le (fst_le_of_mem p.2)⟩,
       ⟨p.1.2, Nat.lt_succ_of_le (snd_le_of_mem p.2)⟩), by
    simp⟩

private theorem sym_val_heq {α : Type*} {m₁ m₂ : ℕ} {s₁ : Sym α m₁} {s₂ : Sym α m₂}
    (hm : m₁ = m₂) (hs : HEq s₁ s₂) : (s₁ : Multiset α) = (s₂ : Multiset α) := by
  subst hm
  rw [eq_of_heq hs]

/-- Injection of `Bipartition k l` into a finite sigma type of bounded multisets. -/
def toSigma (π : Bipartition k l) :
    Σ m : Fin (k + l + 1), Sym (Fin (k + 1) × Fin (l + 1)) m :=
  ⟨⟨π.parts.card, Nat.lt_succ_of_le (card_parts_le π)⟩, toSym π⟩

/-- Injectivity of `toSigma`. -/
theorem toSigma_injective : Function.Injective (toSigma (k := k) (l := l)) := by
  intro π₁ π₂ h
  have hm : π₁.parts.card = π₂.parts.card :=
    congrArg Fin.val (congrArg Sigma.fst h)
  have hval := sym_val_heq hm (Sigma.ext_iff.mp h).2
  have hmap := congrArg (Multiset.map fun q : Fin (k + 1) × Fin (l + 1) => (q.1.1, q.2.1)) hval
  exact Bipartition.ext (by simpa [toSigma, toSym, Multiset.map_map] using hmap)

noncomputable instance instFintype (k l : ℕ) : Fintype (Bipartition k l) :=
  Fintype.ofInjective toSigma toSigma_injective

/-- Swapping the two coordinates gives a bijection `Bipartition k l ≃ Bipartition l k`. -/
def swapEquiv (k l : ℕ) : Bipartition k l ≃ Bipartition l k where
  toFun π :=
    { parts := π.parts.map Prod.swap
      parts_ne_zero := by
        intro p hp
        rcases Multiset.mem_map.mp hp with ⟨q, hq, rfl⟩
        intro h
        exact π.parts_ne_zero hq (by cases q; simp_all)
      sum_fst := by simpa [Multiset.map_map] using π.sum_snd
      sum_snd := by simpa [Multiset.map_map] using π.sum_fst }
  invFun π :=
    { parts := π.parts.map Prod.swap
      parts_ne_zero := by
        intro p hp
        rcases Multiset.mem_map.mp hp with ⟨q, hq, rfl⟩
        intro h
        exact π.parts_ne_zero hq (by cases q; simp_all)
      sum_fst := by simpa [Multiset.map_map] using π.sum_snd
      sum_snd := by simpa [Multiset.map_map] using π.sum_fst }
  left_inv π := by
    ext1
    simp [Multiset.map_map]
  right_inv π := by
    ext1
    simp [Multiset.map_map]

@[simp]
theorem card_parts_swapEquiv (π : Bipartition k l) :
    (swapEquiv k l π).parts.card = π.parts.card := by
  simp [swapEquiv]

/-- Equivalence between `(k, 0)`-bipartitions and integer partitions `Nat.Partition k`. -/
def equivNatPartition (k : ℕ) : Bipartition k 0 ≃ Nat.Partition k where
  toFun π :=
    { parts := π.parts.map Prod.fst
      parts_pos := by
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
        have hsnd0 : p.2 = 0 := by
          have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.snd hp)
          rw [π.sum_snd] at hle
          exact Nat.eq_zero_of_le_zero hle
        have hpne := π.parts_ne_zero hp
        rcases p with ⟨a, b⟩
        simp only at hsnd0 hpne ⊢
        subst hsnd0
        exact Nat.pos_of_ne_zero fun ha => hpne (Prod.ext ha rfl)
      parts_sum := by simpa [Multiset.map_map] using π.sum_fst }
  invFun μ :=
    { parts := μ.parts.map (fun x => (x, 0))
      parts_ne_zero := by
        intro p hp
        rcases Multiset.mem_map.mp hp with ⟨x, hx, rfl⟩
        intro h
        exact (μ.parts_pos hx).ne' (congrArg Prod.fst h)
      sum_fst := by simpa [Multiset.map_map] using μ.parts_sum
      sum_snd := by simp [Multiset.map_map] }
  left_inv π := by
    ext1
    simp only [Multiset.map_map, Function.comp_def]
    conv_rhs => rw [← Multiset.map_id' π.parts]
    refine Multiset.map_congr rfl fun p hp => ?_
    have hsnd0 : p.2 = 0 := by
      have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.snd hp)
      rw [π.sum_snd] at hle
      exact Nat.eq_zero_of_le_zero hle
    exact Prod.ext rfl hsnd0.symm
  right_inv μ := by
    ext1
    simp [Multiset.map_map]

/-- Canonical 1-block `(k, l)`-bipartition when `(k, l) ≠ (0, 0)`, and empty when `(0, 0)`. -/
def indiscrete (k l : ℕ) : Bipartition k l :=
  if h : k = 0 ∧ l = 0 then
    { parts := 0
      parts_ne_zero := by simp
      sum_fst := by simp [h.1]
      sum_snd := by simp [h.2] }
  else
    { parts := {(k, l)}
      parts_ne_zero := by
        intro p hp
        rw [Multiset.mem_singleton] at hp
        subst hp
        intro h0
        exact h ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
      sum_fst := by simp
      sum_snd := by simp }

end Bipartition

/-! ### Partition Enumeration Functions $p_n(k, l)$ and $p(k, l)$ -/

/-- Number $p_n(k, l)$ of `(k, l)`-bipartitions having at most `n` blocks. -/
noncomputable def pBounded (n k l : ℕ) : ℕ :=
  Fintype.card {π : Bipartition k l // π.parts.card ≤ n}

/-- Total number $p(k, l)$ of `(k, l)`-bipartitions (with arbitrary number of blocks). -/
noncomputable def pTotal (k l : ℕ) : ℕ :=
  Fintype.card (Bipartition k l)

/-- Symmetry $p_n(k, l) = p_n(l, k)$. -/
theorem pBounded_comm (n k l : ℕ) : pBounded n k l = pBounded n l k := by
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨π, hπ⟩ => ⟨Bipartition.swapEquiv k l π, by simpa using hπ⟩
      invFun := fun ⟨π, hπ⟩ =>
        ⟨(Bipartition.swapEquiv k l).symm π, by simp [Bipartition.swapEquiv, hπ]⟩
      left_inv := fun ⟨π, _⟩ => Subtype.ext ((Bipartition.swapEquiv k l).left_inv π)
      right_inv := fun ⟨π, _⟩ => Subtype.ext ((Bipartition.swapEquiv k l).right_inv π) }

/-- Symmetry $p(k, l) = p(l, k)$. -/
theorem pTotal_comm (k l : ℕ) : pTotal k l = pTotal l k :=
  Fintype.card_congr (Bipartition.swapEquiv k l)

/-- Whenever `k + l ≤ n`, every `(k, l)`-bipartition has at most `n` blocks,
so $p_n(k, l) = p(k, l)$. -/
theorem pBounded_eq_pTotal {n k l : ℕ} (h : k + l ≤ n) : pBounded n k l = pTotal k l := by
  refine Fintype.card_congr ?_
  exact
    { toFun := Subtype.val
      invFun := fun π => ⟨π, π.card_parts_le.trans h⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

/-- Identity $p(k, l) = p_{k+l}(k, l)$ (Appendix B). -/
theorem pTotal_eq_pBounded_add (k l : ℕ) : pTotal k l = pBounded (k + l) k l :=
  (pBounded_eq_pTotal le_rfl).symm

/-- `pTotal k 0` equals the number of integer partitions of `k`. -/
theorem pTotal_zero_right (k : ℕ) : pTotal k 0 = Fintype.card (Nat.Partition k) :=
  Fintype.card_congr (Bipartition.equivNatPartition k)

/-- `pTotal 0 l` equals the number of integer partitions of `l`. -/
theorem pTotal_zero_left (l : ℕ) : pTotal 0 l = Fintype.card (Nat.Partition l) := by
  rw [pTotal_comm, pTotal_zero_right]

/-! ### Coarsening Partial Order $\preceq$ on $(k,l)$-Bipartitions -/

namespace Bipartition

variable {k l : ℕ}

private theorem multiset_map_add_split {α β : Type*} (f : α → β) (N : Multiset α)
    (A B : Multiset β) (h : N.map f = A + B) :
    ∃ N₁ N₂ : Multiset α, N = N₁ + N₂ ∧ N₁.map f = A ∧ N₂.map f = B := by
  induction N using Multiset.induction_on generalizing A B with
  | empty =>
    simp only [Multiset.map_zero, eq_comm, add_eq_zero] at h
    exact ⟨0, 0, rfl, by simp [h.1], by simp [h.2]⟩
  | cons a N ih =>
    rw [Multiset.map_cons] at h
    have hmem : f a ∈ A + B := h ▸ Multiset.mem_cons_self (f a) (N.map f)
    rcases Multiset.mem_add.mp hmem with ha | ha
    · obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.cons_add, Multiset.cons_inj_right] at h
      obtain ⟨N₁, N₂, rfl, h1, h2⟩ := ih A' B h
      exact ⟨a ::ₘ N₁, N₂, (Multiset.cons_add a N₁ N₂).symm,
        by rw [Multiset.map_cons, h1], h2⟩
    · obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.add_cons, Multiset.cons_inj_right] at h
      obtain ⟨N₁, N₂, rfl, h1, h2⟩ := ih A B' h
      exact ⟨N₁, a ::ₘ N₂, (Multiset.add_cons a N₁ N₂).symm, h1,
        by rw [Multiset.map_cons, h2]⟩

private theorem multiset_map_listSum_split {α β : Type*} (f : α → β) (N : Multiset α)
    (L : List (Multiset β)) (h : N.map f = (L : Multiset (Multiset β)).sum) :
    ∃ K : List (Multiset α),
      K.length = L.length ∧ (K : Multiset (Multiset α)).sum = N ∧
      ∀ (i : ℕ) (hiK : i < K.length) (hiL : i < L.length), K[i].map f = L[i] := by
  induction L generalizing N with
  | nil =>
    simp only [Multiset.coe_nil, Multiset.sum_zero, Multiset.map_eq_zero] at h
    subst h
    exact ⟨[], rfl, rfl, fun i _ hiL => (Nat.not_lt_zero i hiL).elim⟩
  | cons B L ih =>
    simp only [← Multiset.cons_coe, Multiset.sum_cons] at h
    obtain ⟨N₁, N₂, rfl, h1, h2⟩ := multiset_map_add_split f N B (L : Multiset _).sum h
    obtain ⟨K, hlen, hsum, hget⟩ := ih N₂ h2
    refine ⟨N₁ :: K, by simp [hlen], ?_, fun i hiK hiL => ?_⟩
    · simp only [← Multiset.cons_coe, Multiset.sum_cons, hsum]
    · cases i with
      | zero => simpa using h1
      | succ j => exact hget j (Nat.lt_of_succ_lt_succ hiK) (Nat.lt_of_succ_lt_succ hiL)

/-- Coarsening relation $\pi \preceq \theta$ on `(k, l)`-bipartitions: `θ.parts` is obtained by
partitioning `π.parts` into nonempty submultisets and summing each submultiset coordinatewise. -/
def Refines (π θ : Bipartition k l) : Prop :=
  ∃ M : Multiset (Multiset (ℕ × ℕ)),
    (∀ g ∈ M, g ≠ 0) ∧ M.sum = π.parts ∧ M.map Multiset.sum = θ.parts

/-- Reflexivity of `Refines`. -/
theorem refines_refl (π : Bipartition k l) : Refines π π := by
  refine ⟨π.parts.map (fun p => {p}), ?_, ?_, ?_⟩
  · intro g hg
    rcases Multiset.mem_map.mp hg with ⟨p, _, rfl⟩
    exact Multiset.singleton_ne_zero p
  · simp
  · simp [Multiset.map_map]

/-- Coarsening cannot increase the number of blocks (`θ.parts.card ≤ π.parts.card`). -/
theorem card_le_of_refines {π θ : Bipartition k l} (h : Refines π θ) :
    θ.parts.card ≤ π.parts.card := by
  rcases h with ⟨M, hne, hsum, hmap⟩
  calc
    θ.parts.card = M.card := by rw [← hmap, Multiset.card_map]
    _ = (M.map (fun _ : Multiset (ℕ × ℕ) => (1 : ℕ))).sum := by simp
    _ ≤ (M.map Multiset.card).sum :=
      multiset_map_le_sum M _ _ fun g hg =>
        Nat.pos_of_ne_zero fun hc => hne g hg (Multiset.card_eq_zero.mp hc)
    _ = π.parts.card := by
      rw [← hsum]
      clear hne hsum hmap
      induction M using Multiset.induction_on with
      | empty => simp
      | cons g M ih => simp [ih]

/-- Antisymmetry of `Refines`. -/
theorem refines_antisymm {π θ : Bipartition k l} (h1 : Refines π θ) (h2 : Refines θ π) :
    π = θ := by
  have hcard : θ.parts.card = π.parts.card :=
    le_antisymm (card_le_of_refines h1) (card_le_of_refines h2)
  rcases h1 with ⟨M, hne, hsum, hmap⟩
  have hsum_card : (M.map Multiset.card).sum = π.parts.card := by
    rw [← hsum]
    clear hne hsum hmap h2 hcard
    induction M using Multiset.induction_on with
    | empty => simp
    | cons g M ih => simp [ih]
  have hM_card : M.card = (M.map Multiset.card).sum := by
    rw [hsum_card, ← hcard, ← hmap, Multiset.card_map]
  have hcard_one : ∀ g ∈ M, g.card = 1 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨g₀, hg₀, hne1⟩
    have hge1 : ∀ g ∈ M, 1 ≤ g.card := fun g hg =>
      Nat.pos_of_ne_zero fun hc => hne g hg (Multiset.card_eq_zero.mp hc)
    have hlt : 1 < g₀.card := lt_of_le_of_ne (hge1 g₀ hg₀) (Ne.symm hne1)
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hg₀
    have hle_rest : M'.card ≤ (M'.map Multiset.card).sum := by
      calc
        M'.card = (M'.map (fun _ => (1 : ℕ))).sum := by simp
        _ ≤ (M'.map Multiset.card).sum :=
          multiset_map_le_sum M' _ _ fun g hg => hge1 g (Multiset.mem_cons_of_mem hg)
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at hM_card
    omega
  have hsing : M.map (fun g => ({g.sum} : Multiset (ℕ × ℕ))) = M := by
    conv_rhs => rw [← Multiset.map_id' M]
    refine Multiset.map_congr rfl fun g hg => ?_
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (hcard_one g hg)
    simp [ha]
  have hπθ : π.parts = θ.parts := by
    calc
      π.parts = M.sum := hsum.symm
      _ = (M.map (fun g => ({g.sum} : Multiset (ℕ × ℕ)))).sum := by rw [hsing]
      _ = ((M.map Multiset.sum).map (fun a => ({a} : Multiset (ℕ × ℕ)))).sum := by
        simp [Multiset.map_map]
      _ = (θ.parts.map (fun a => ({a} : Multiset (ℕ × ℕ)))).sum := by rw [hmap]
      _ = θ.parts := by simp
  exact Bipartition.ext hπθ

/-- Transitivity of `Refines`. -/
theorem refines_trans {π θ η : Bipartition k l} (h1 : Refines π θ) (h2 : Refines θ η) :
    Refines π η := by
  rcases h1 with ⟨M₁, hne1, hsum1, hmap1⟩
  rcases h2 with ⟨M₂, hne2, hsum2, hmap2⟩
  obtain ⟨L, hL⟩ : ∃ L : List (Multiset (ℕ × ℕ)), (L : Multiset _) = M₂ :=
    ⟨M₂.toList, Multiset.coe_toList M₂⟩
  have hsplit_eq : M₁.map Multiset.sum = (L : Multiset _).sum := by
    rw [hmap1, hL, hsum2]
  obtain ⟨K, hlen, hKsum, hKget⟩ := multiset_map_listSum_split Multiset.sum M₁ L hsplit_eq
  refine ⟨((K.map Multiset.sum : List (Multiset (ℕ × ℕ))) : Multiset _), ?_, ?_, ?_⟩
  · intro g hg
    simp only [Multiset.mem_coe, List.mem_map] at hg
    rcases hg with ⟨m, hm, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hiL : i < L.length := hlen ▸ hi
    have hm_ne : K[i] ≠ 0 := by
      intro hm0
      have hLi := hKget i hi hiL
      rw [hm0, Multiset.map_zero] at hLi
      exact hne2 L[i] (by rw [← hL]; exact Multiset.mem_coe.mpr (List.getElem_mem hiL)) hLi.symm
    obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hm_ne
    have huM₁ : u ∈ M₁ := by
      have : K[i] ≤ M₁ := by
        rw [← hKsum]
        exact Multiset.le_sum_of_mem (Multiset.mem_coe.mpr (List.getElem_mem hi))
      exact Multiset.mem_of_le this hu
    have hune := hne1 u huM₁
    intro h0
    apply hune
    refine Multiset.eq_zero_iff_forall_notMem.mpr fun a ha => ?_
    have ha_sum : a ∈ K[i].sum := Multiset.mem_of_le (Multiset.le_sum_of_mem hu) ha
    rw [h0] at ha_sum
    exact Multiset.notMem_zero a ha_sum
  · have hsum_fold (m : Multiset (Multiset (Multiset (ℕ × ℕ)))) :
        (m.map Multiset.sum).sum = m.sum.sum := by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons u m ih => simp [ih]
    rw [← Multiset.map_coe, hsum_fold, hKsum, hsum1]
  · rw [← hmap2, ← hL]
    rw [Multiset.map_coe, Multiset.map_coe, List.map_map]
    congr 1
    refine List.ext_getElem (by simpa using hlen) fun i h1' h2' => ?_
    have hiK : i < K.length := by simpa using h1'
    have hiL : i < L.length := by simpa using h2'
    simp only [List.getElem_map, Function.comp_def]
    have hsum_fold (m : Multiset (Multiset (ℕ × ℕ))) :
        m.sum.sum = (m.map Multiset.sum).sum := by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons u m ih => simp [ih]
    rw [hsum_fold, hKget i hiK hiL]

instance instPartialOrder (k l : ℕ) : PartialOrder (Bipartition k l) where
  le := Refines
  le_refl := refines_refl
  le_trans _ _ _ := refines_trans
  le_antisymm _ _ := refines_antisymm

noncomputable instance instDecidableLE (k l : ℕ) :
    DecidableRel (· ≤ · : Bipartition k l → Bipartition k l → Prop) :=
  Classical.decRel _

noncomputable instance instDecidableLT (k l : ℕ) :
    DecidableRel (· < · : Bipartition k l → Bipartition k l → Prop) :=
  Classical.decRel _

theorem le_iff_refines (π θ : Bipartition k l) : π ≤ θ ↔ Refines π θ := Iff.rfl

/-- Given a block tuple `f : Fin t → ℕ × ℕ` representing `π.parts` and any spider labeling
`v : Fin t → α`, fusing spiders with equal labels produces a coarsened bipartition. -/
def fuseBipartition {t : ℕ} {α : Type*} [DecidableEq α] (π : Bipartition k l)
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t → α) : Bipartition k l where
  parts := (Finset.univ.image v).val.map fun c =>
    (Finset.univ.filter (fun i => v i = c)).sum f
  parts_ne_zero := by
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨c, hc, rfl⟩
    have hc' : c ∈ Finset.univ.image v := hc
    rcases Finset.mem_image.mp hc' with ⟨i, _, rfl⟩
    have hfi : f i ∈ π.parts := by
      rw [← hf]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hne := π.parts_ne_zero hfi
    intro hsum0
    have hi_mem : i ∈ Finset.univ.filter (fun j => v j = v i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have hfst : (f i).1 ≤ ((Finset.univ.filter (fun j => v j = v i)).sum f).1 := by
      simpa [Prod.fst_sum] using
        Finset.single_le_sum (f := fun j => (f j).1) (fun _ _ => Nat.zero_le _) hi_mem
    have hsnd : (f i).2 ≤ ((Finset.univ.filter (fun j => v j = v i)).sum f).2 := by
      simpa [Prod.snd_sum] using
        Finset.single_le_sum (f := fun j => (f j).2) (fun _ _ => Nat.zero_le _) hi_mem
    have hsum1 : ((Finset.univ.filter (fun j => v j = v i)).sum f).1 = 0 := congrArg Prod.fst hsum0
    have hsum2 : ((Finset.univ.filter (fun j => v j = v i)).sum f).2 = 0 := congrArg Prod.snd hsum0
    exact hne (Prod.ext (Nat.eq_zero_of_le_zero (hsum1 ▸ hfst))
      (Nat.eq_zero_of_le_zero (hsum2 ▸ hsnd)))
  sum_fst := by
    have hsum_pi := π.sum_fst
    rw [← hf, Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn] at hsum_pi
    rw [← hsum_pi, Multiset.map_map]
    simp only [Function.comp_def, Prod.fst_sum]
    change (∑ c ∈ (Finset.univ : Finset (Fin t)).image v,
      ∑ i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => v i = c), (f i).1) =
      ∑ i : Fin t, (f i).1
    exact Finset.sum_fiberwise_of_maps_to
      (fun _ h => Finset.mem_image_of_mem v h) (fun i => (f i).1)
  sum_snd := by
    have hsum_pi := π.sum_snd
    rw [← hf, Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn] at hsum_pi
    rw [← hsum_pi, Multiset.map_map]
    simp only [Function.comp_def, Prod.snd_sum]
    change (∑ c ∈ (Finset.univ : Finset (Fin t)).image v,
      ∑ i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => v i = c), (f i).2) =
      ∑ i : Fin t, (f i).2
    exact Finset.sum_fiberwise_of_maps_to
      (fun _ h => Finset.mem_image_of_mem v h) (fun i => (f i).2)

/-- Fusing blocks along any labeling `v` produces a coarsening `π ≤ fuseBipartition π f hf v`. -/
theorem le_fuseBipartition {t : ℕ} {α : Type*} [DecidableEq α] (π : Bipartition k l)
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts) (v : Fin t → α) :
    π ≤ fuseBipartition π f hf v := by
  let M : Multiset (Multiset (ℕ × ℕ)) :=
    (Finset.univ.image v).val.map fun c =>
      (Finset.univ.filter (fun i => v i = c)).val.map f
  refine ⟨M, ?_, ?_, ?_⟩
  · intro g hg
    rcases Multiset.mem_map.mp hg with ⟨c, hc, rfl⟩
    have hc' : c ∈ Finset.univ.image v := hc
    rcases Finset.mem_image.mp hc' with ⟨i, _, rfl⟩
    intro h0
    have hmem : f i ∈ (Finset.univ.filter (fun j => v j = v i)).val.map f :=
      Multiset.mem_map_of_mem f
        (Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))
    rw [h0] at hmem
    exact Multiset.notMem_zero (f i) hmem
  · rw [← hf]
    have hsumM : M.sum = ∑ c ∈ Finset.univ.image v,
        (Finset.univ.filter (fun i => v i = c)).val.map f := rfl
    have hpart :
        (∑ c ∈ Finset.univ.image v, (Finset.univ.filter (fun i => v i = c)).val) =
          (Finset.univ : Finset (Fin t)).val := by
      ext i
      have hcnt_sum (S : Finset α) (g : α → Multiset (Fin t)) :
          Multiset.count i (∑ c ∈ S, g c) = ∑ c ∈ S, Multiset.count i (g c) := by
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => simp [ha, ih, Multiset.count_add]
      rw [hcnt_sum]
      have hcount : Multiset.count i (Finset.univ : Finset (Fin t)).val = 1 :=
        Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin t)).nodup (Finset.mem_univ i)
      rw [hcount, Finset.sum_eq_single (v i)]
      · exact Multiset.count_eq_one_of_mem
          ((Finset.univ : Finset (Fin t)).filter (fun j => v j = v i)).nodup
          (Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))
      · intro c _ hne
        exact Multiset.count_eq_zero_of_notMem fun hm =>
          hne (Finset.mem_filter.mp (Finset.mem_val.mp hm)).2.symm
      · intro hvi
        exact absurd (Finset.mem_image_of_mem v (Finset.mem_univ i)) hvi
    have hmap_sum :
        (∑ c ∈ Finset.univ.image v,
            (Finset.univ.filter (fun i => v i = c)).val.map f) =
          (∑ c ∈ Finset.univ.image v,
            (Finset.univ.filter (fun i => v i = c)).val).map f := by
      have hgen (S : Finset α) (g : α → Multiset (Fin t)) :
          (∑ c ∈ S, (g c).map f) = (∑ c ∈ S, g c).map f := by
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => simp [ha, ih, Multiset.map_add]
      exact hgen _ _
    rw [hsumM, hmap_sum, hpart, finset_univ_val_map_eq_ofFn]
  · simp only [M, fuseBipartition, Multiset.map_map, Function.comp_def]
    refine Multiset.map_congr rfl fun c _ => ?_
    rfl

/-- Any fusion with colors in `Fin n` has at most `n` blocks. -/
theorem fuseBipartition_card_le {t n : ℕ} (π : Bipartition k l)
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t → Fin n) :
    (fuseBipartition π f hf v).parts.card ≤ n := by
  simp only [fuseBipartition, Multiset.card_map]
  calc
    (Finset.univ.image v).val.card = (Finset.univ.image v).card := rfl
    _ ≤ Finset.card (Finset.univ : Finset (Fin n)) := Finset.card_le_univ _
    _ = n := Finset.card_fin n

end Bipartition

/-! ### Action of $S_n$ on `Sym (Fin n) k` and Orbit–Bipartition Bijection -/

/-- Action of `Equiv.Perm (Fin n)` on `Sym (Fin n) k` by mapping permutations over entries. -/
@[instance_reducible]
def symPermMulAction (n k : ℕ) : MulAction (Equiv.Perm (Fin n)) (Sym (Fin n) k) where
  smul σ s := s.map σ
  one_smul s := Sym.map_id' s
  mul_smul σ τ s := by
    ext1
    change s.1.map (fun x => (σ * τ) x) = (s.1.map (⇑τ)).map (⇑σ)
    rw [Multiset.map_map]
    rfl

/-- Scoped $S_n$-action on unordered tuples `Sym (Fin n) k` via `symPermMulAction`. -/
scoped instance instMulActionSymPerm {n k : ℕ} :
    MulAction (Equiv.Perm (Fin n)) (Sym (Fin n) k) :=
  symPermMulAction n k

@[simp]
theorem sym_smul_eq_map {n k : ℕ} (σ : Equiv.Perm (Fin n)) (s : Sym (Fin n) k) :
    σ • s = s.map σ := rfl

section Orbits

variable {n k l : ℕ}

/-- Full multiplicity profile `(count c J, count c I)` at coordinate `c : Fin n`. -/
def fullProfile (I : Sym (Fin n) l) (J : Sym (Fin n) k) (c : Fin n) : ℕ × ℕ :=
  (Multiset.count c J.1, Multiset.count c I.1)

theorem fullProfile_apply (I : Sym (Fin n) l) (J : Sym (Fin n) k) (c : Fin n) :
    fullProfile I J c = (Multiset.count c J.1, Multiset.count c I.1) := rfl

/-- The active colors appearing in either `I` or `J`. -/
def activeColors (I : Sym (Fin n) l) (J : Sym (Fin n) k) : Finset (Fin n) :=
  J.1.toFinset ∪ I.1.toFinset

theorem activeColors_def (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    activeColors I J = J.1.toFinset ∪ I.1.toFinset := rfl

theorem mem_activeColors_iff (I : Sym (Fin n) l) (J : Sym (Fin n) k) (c : Fin n) :
    c ∈ activeColors I J ↔ fullProfile I J c ≠ (0, 0) := by
  simp only [activeColors, Finset.mem_union, Multiset.mem_toFinset, fullProfile, ne_eq,
    Prod.ext_iff, Multiset.count_eq_zero, not_and_or, Sym.val_eq_coe]
  tauto

/-- The `(k, l)`-bipartition associated with an element `(I, J) : Sym (Fin n) l × Sym (Fin n) k`. -/
def orbitBipartition (p : Sym (Fin n) l × Sym (Fin n) k) : Bipartition k l where
  parts := (activeColors p.1 p.2).val.map (fullProfile p.1 p.2)
  parts_ne_zero := by
    intro b hb
    rcases Multiset.mem_map.mp hb with ⟨c, hc, rfl⟩
    exact (mem_activeColors_iff p.1 p.2 c).mp hc
  sum_fst := by
    have hsum : ∑ c ∈ activeColors p.1 p.2, Multiset.count c p.2.1 =
        ∑ c : Fin n, Multiset.count c p.2.1 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      have hne := (mem_activeColors_iff p.1 p.2 c).not.mp hc
      push Not at hne
      simpa [fullProfile] using congrArg Prod.fst hne
    rw [Multiset.map_map]
    simp only [Function.comp_def, fullProfile]
    change (∑ c ∈ activeColors p.1 p.2, Multiset.count c p.2.1) = k
    rw [hsum]
    calc
      ∑ c : Fin n, Multiset.count c p.2.1
          = ∑ c ∈ p.2.1.toFinset, Multiset.count c p.2.1 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
        exact Multiset.count_eq_zero.mpr (by simpa using hc)
      _ = p.2.1.card := Multiset.toFinset_sum_count_eq _
      _ = k := p.2.2
  sum_snd := by
    have hsum : ∑ c ∈ activeColors p.1 p.2, Multiset.count c p.1.1 =
        ∑ c : Fin n, Multiset.count c p.1.1 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      have hne := (mem_activeColors_iff p.1 p.2 c).not.mp hc
      push Not at hne
      simpa [fullProfile] using congrArg Prod.snd hne
    rw [Multiset.map_map]
    simp only [Function.comp_def, fullProfile]
    change (∑ c ∈ activeColors p.1 p.2, Multiset.count c p.1.1) = l
    rw [hsum]
    calc
      ∑ c : Fin n, Multiset.count c p.1.1
          = ∑ c ∈ p.1.1.toFinset, Multiset.count c p.1.1 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
        exact Multiset.count_eq_zero.mpr (by simpa using hc)
      _ = p.1.1.card := Multiset.toFinset_sum_count_eq _
      _ = l := p.1.2

theorem orbitBipartition_parts (p : Sym (Fin n) l × Sym (Fin n) k) :
    (orbitBipartition p).parts = (activeColors p.1 p.2).val.map (fullProfile p.1 p.2) := rfl

/-- Every `orbitBipartition p` has at most `n` blocks. -/
theorem card_orbitBipartition_le (p : Sym (Fin n) l × Sym (Fin n) k) :
    (orbitBipartition p).parts.card ≤ n := by
  simp only [orbitBipartition, Multiset.card_map]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- `orbitBipartition` is invariant under the diagonal $S_n$-action on
`Sym (Fin n) l × Sym (Fin n) k`. -/
theorem orbitBipartition_smul (σ : Equiv.Perm (Fin n)) (p : Sym (Fin n) l × Sym (Fin n) k) :
    orbitBipartition (σ • p) = orbitBipartition p := by
  ext1
  rcases p with ⟨I, J⟩
  have hact : activeColors (σ • I) (σ • J) = (activeColors I J).image σ := by
    ext c
    simp only [mem_activeColors_iff, Finset.mem_image, fullProfile, sym_smul_eq_map,
      Sym.val_eq_coe, Sym.coe_map]
    constructor
    · intro h
      refine ⟨σ.symm c, ?_, σ.apply_symm_apply c⟩
      intro h0
      apply h
      rw [← σ.apply_symm_apply c]
      simp only [Multiset.count_map_eq_count' σ _ σ.injective]
      exact h0
    · rintro ⟨a, ha, rfl⟩
      simpa [Multiset.count_map_eq_count' σ _ σ.injective] using ha
  simp only [orbitBipartition, Prod.smul_fst, Prod.smul_snd, hact]
  rw [Finset.image_val_of_injOn (σ.injective.injOn), Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ => ?_
  simp [fullProfile, sym_smul_eq_map, Sym.coe_map, Multiset.count_map_eq_count' σ _ σ.injective]

theorem orbitBipartition_eq_iff_mem_orbit (p₁ p₂ : Sym (Fin n) l × Sym (Fin n) k) :
    orbitBipartition p₁ = orbitBipartition p₂ ↔
      ∃ σ : Equiv.Perm (Fin n), σ • p₂ = p₁ := by
  constructor
  · intro heq
    rcases p₁ with ⟨I₁, J₁⟩
    rcases p₂ with ⟨I₂, J₂⟩
    have hparts : (orbitBipartition (I₁, J₁)).parts = (orbitBipartition (I₂, J₂)).parts :=
      congrArg Bipartition.parts heq
    have hcard_act : (activeColors I₁ J₁).card = (activeColors I₂ J₂).card := by
      have := congrArg Multiset.card hparts
      simpa [orbitBipartition] using this
    have huniv_map :
        (Finset.univ : Finset (Fin n)).val.map (fullProfile I₁ J₁) =
          (Finset.univ : Finset (Fin n)).val.map (fullProfile I₂ J₂) := by
      have hsplit (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
          (Finset.univ : Finset (Fin n)).val.map (fullProfile I J) =
            (orbitBipartition (I, J)).parts +
              Multiset.replicate (n - (activeColors I J).card) (0, 0) := by
        have hpart : (Finset.univ : Finset (Fin n)).val =
            (activeColors I J).val + (Finset.univ \ activeColors I J).val := by
          ext c
          rw [Multiset.count_add]
          by_cases hc : c ∈ activeColors I J
          · have h1 := Multiset.count_eq_one_of_mem (activeColors I J).nodup hc
            have h2 : Multiset.count c (Finset.univ \ activeColors I J).val = 0 :=
              Multiset.count_eq_zero_of_notMem fun h =>
                (Finset.mem_sdiff.mp (Finset.mem_val.mp h)).2 hc
            have h3 := Multiset.count_eq_one_of_mem
              (Finset.univ : Finset (Fin n)).nodup (Finset.mem_univ c)
            omega
          · have h1 := Multiset.count_eq_zero_of_notMem hc
            have h2 := Multiset.count_eq_one_of_mem (Finset.univ \ activeColors I J).nodup
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
            have h3 := Multiset.count_eq_one_of_mem
              (Finset.univ : Finset (Fin n)).nodup (Finset.mem_univ c)
            omega
        rw [hpart, Multiset.map_add]
        congr 1
        have hzero : (Finset.univ \ activeColors I J).val.map (fullProfile I J) =
            Multiset.replicate ((Finset.univ \ activeColors I J).card) (0, 0) := by
          refine Multiset.eq_replicate.mpr
            ⟨by rw [Multiset.card_map, Finset.card_val], fun b hb => ?_⟩
          rcases Multiset.mem_map.mp hb with ⟨c, hc, rfl⟩
          have hc' : c ∉ activeColors I J :=
            (Finset.mem_sdiff.mp (Finset.mem_val.mp hc)).2
          have := (mem_activeColors_iff I J c).not.mp hc'
          push Not at this
          exact this
        have hcard_sdiff : (Finset.univ \ activeColors I J).card = n - (activeColors I J).card := by
          rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
        rw [hzero, hcard_sdiff]
      rw [hsplit I₁ J₁, hsplit I₂ J₂, hparts, hcard_act]
    have hfib : ∀ b : ℕ × ℕ,
        Fintype.card {c : Fin n // fullProfile I₂ J₂ c = b} =
          Fintype.card {c : Fin n // fullProfile I₁ J₁ c = b} := by
      intro b
      have hc (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
          Fintype.card {c : Fin n // fullProfile I J c = b} =
            Multiset.count b ((Finset.univ : Finset (Fin n)).val.map (fullProfile I J)) := by
        rw [Fintype.card_subtype, Multiset.count_map]
        have hfilt : (Finset.univ.filter fun c => fullProfile I J c = b).val =
            (Finset.univ : Finset (Fin n)).val.filter fun c => b = fullProfile I J c := by
          rw [Finset.filter_val]
          congr 1
          ext c
          exact eq_comm
        rw [Finset.card_def, hfilt]
      rw [hc I₁ J₁, hc I₂ J₂, huniv_map]
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (hfib b)
    refine ⟨σ, ?_⟩
    have hprof : ∀ c : Fin n, fullProfile I₁ J₁ (σ c) = fullProfile I₂ J₂ c := by
      intro c
      exact Equiv.ofFiberEquiv_map (fun b => Fintype.equivOfCardEq (hfib b)) c
    ext c
    · simp only [Prod.smul_fst, sym_smul_eq_map, Sym.coe_map]
      rw [← σ.apply_symm_apply c]
      change Multiset.count (σ (σ.symm c)) (I₂.1.map σ) = Multiset.count (σ (σ.symm c)) I₁.1
      rw [Multiset.count_map_eq_count' σ _ σ.injective]
      exact (Prod.ext_iff.mp (hprof (σ.symm c))).2.symm
    · simp only [Prod.smul_snd, sym_smul_eq_map, Sym.coe_map]
      rw [← σ.apply_symm_apply c]
      change Multiset.count (σ (σ.symm c)) (J₂.1.map σ) = Multiset.count (σ (σ.symm c)) J₁.1
      rw [Multiset.count_map_eq_count' σ _ σ.injective]
      exact (Prod.ext_iff.mp (hprof (σ.symm c))).1.symm
  · rintro ⟨σ, rfl⟩
    exact orbitBipartition_smul σ p₂

/-- Every `(k, l)`-bipartition with at most `n` blocks arises from some pair `(I, J)`. -/
theorem orbitBipartition_surjective :
    ∀ π : Bipartition k l, π.parts.card ≤ n →
      ∃ p : Sym (Fin n) l × Sym (Fin n) k, orbitBipartition p = π := by
  intro π hπ
  obtain ⟨L, hL⟩ : ∃ L : List (ℕ × ℕ), (L : Multiset (ℕ × ℕ)) = π.parts :=
    ⟨π.parts.toList, Multiset.coe_toList π.parts⟩
  have hLlen : L.length ≤ n := by
    simpa [← hL] using hπ
  let f : Fin L.length → Fin n := Fin.castLE hLlen
  have hf_inj : Function.Injective f := Fin.castLE_injective hLlen
  let mJ : Multiset (Fin n) :=
    (Finset.univ : Finset (Fin L.length)).val.bind fun i =>
      Multiset.replicate (L[i].1) (f i)
  let mI : Multiset (Fin n) :=
    (Finset.univ : Finset (Fin L.length)).val.bind fun i =>
      Multiset.replicate (L[i].2) (f i)
  have hmJ_card : mJ.card = k := by
    have hsum_pi := π.sum_fst
    rw [← hL, ← List.ofFn_getElem (xs := L), Multiset.map_coe, List.map_ofFn,
      Multiset.sum_coe, List.sum_ofFn] at hsum_pi
    simp only [mJ, Multiset.card_bind, Function.comp_def, Multiset.card_replicate]
    exact hsum_pi
  have hmI_card : mI.card = l := by
    have hsum_pi := π.sum_snd
    rw [← hL, ← List.ofFn_getElem (xs := L), Multiset.map_coe, List.map_ofFn,
      Multiset.sum_coe, List.sum_ofFn] at hsum_pi
    simp only [mI, Multiset.card_bind, Function.comp_def, Multiset.card_replicate]
    exact hsum_pi
  let I : Sym (Fin n) l := ⟨mI, hmI_card⟩
  let J : Sym (Fin n) k := ⟨mJ, hmJ_card⟩
  refine ⟨(I, J), ?_⟩
  have hcntJ (i : Fin L.length) : Multiset.count (f i) mJ = L[i].1 := by
    simp only [mJ, Multiset.count_bind, Multiset.count_replicate]
    change (∑ j : Fin L.length, if f j = f i then L[j].1 else 0) = L[i].1
    have hite : ∀ j : Fin L.length, (if f j = f i then L[j].1 else 0) =
        if j = i then L[j].1 else 0 := fun j => by simp [hf_inj.eq_iff]
    simp_rw [hite]
    simp
  have hcntI (i : Fin L.length) : Multiset.count (f i) mI = L[i].2 := by
    simp only [mI, Multiset.count_bind, Multiset.count_replicate]
    change (∑ j : Fin L.length, if f j = f i then L[j].2 else 0) = L[i].2
    have hite : ∀ j : Fin L.length, (if f j = f i then L[j].2 else 0) =
        if j = i then L[j].2 else 0 := fun j => by simp [hf_inj.eq_iff]
    simp_rw [hite]
    simp
  have hcnt_not_mem (c : Fin n) (hc : c ∉ Set.range f) :
      Multiset.count c mJ = 0 ∧ Multiset.count c mI = 0 := by
    constructor
    · simp only [mJ, Multiset.count_bind, Multiset.count_replicate]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : f j = c
      · exact False.elim (hc ⟨j, h⟩)
      · simp [h]
    · simp only [mI, Multiset.count_bind, Multiset.count_replicate]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : f j = c
      · exact False.elim (hc ⟨j, h⟩)
      · simp [h]
  have hact : activeColors I J = Finset.univ.image f := by
    ext c
    rw [mem_activeColors_iff, Finset.mem_image]
    constructor
    · intro h
      by_contra hnot
      have hc : c ∉ Set.range f := fun ⟨j, hj⟩ => hnot ⟨j, Finset.mem_univ j, hj⟩
      rcases hcnt_not_mem c hc with ⟨hJ0, hI0⟩
      exact h (Prod.ext hJ0 hI0)
    · rintro ⟨j, _, rfl⟩
      have hmem : L[j] ∈ π.parts := by
        rw [← hL]
        exact Multiset.mem_coe.mpr (List.getElem_mem j.2)
      have hne := π.parts_ne_zero hmem
      intro h0
      apply hne
      simpa [fullProfile, I, J, hcntJ j, hcntI j] using h0
  ext1
  simp only [orbitBipartition, hact]
  rw [Finset.image_val_of_injOn (hf_inj.injOn), Multiset.map_map]
  have hmapf :
      (Finset.univ : Finset (Fin L.length)).val.map ((fullProfile I J) ∘ f) =
        (Finset.univ : Finset (Fin L.length)).val.map fun i => L[i] := by
    refine Multiset.map_congr rfl fun i _ => ?_
    change fullProfile I J (f i) = L[i]
    simp [fullProfile, I, J, hcntJ i, hcntI i]
  rw [hmapf, ← hL, finset_univ_val_map_eq_ofFn]
  congr 1
  exact List.ofFn_getElem

/-- **Proposition `\ref{orbitsdiags}`**: bijection between `S_n`-orbits on
`Sym (Fin n) l × Sym (Fin n) k` and `(k, l)`-bipartitions with at most `n` blocks. -/
noncomputable def orbitQuotientEquivBipartition (n k l : ℕ) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Sym (Fin n) l × Sym (Fin n) k) ≃
      {π : Bipartition k l // π.parts.card ≤ n} := by
  classical
  let toFun : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
      (Sym (Fin n) l × Sym (Fin n) k) → {π : Bipartition k l // π.parts.card ≤ n} :=
    Quotient.lift (fun p => ⟨orbitBipartition p, card_orbitBipartition_le p⟩) fun p₁ p₂ h => by
      rcases MulAction.orbitRel_apply.mp h with ⟨σ, hσ⟩
      rw [← hσ]
      exact Subtype.ext (orbitBipartition_smul σ p₂)
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | h x₁ =>
    induction q₂ using Quotient.inductionOn with | h x₂ =>
    refine Quotient.sound ?_
    have heq : orbitBipartition x₁ = orbitBipartition x₂ := congrArg Subtype.val h
    exact MulAction.orbitRel_apply.mpr ((orbitBipartition_eq_iff_mem_orbit x₁ x₂).mp heq)
  · rintro ⟨π, hπ⟩
    obtain ⟨p, hp⟩ := orbitBipartition_surjective π hπ
    exact ⟨Quotient.mk'' p, Subtype.ext hp⟩

@[simp]
theorem orbitQuotientEquivBipartition_mk (p : Sym (Fin n) l × Sym (Fin n) k) :
    (orbitQuotientEquivBipartition n k l (Quotient.mk'' p) : Bipartition k l) =
      orbitBipartition p := rfl

/-- Scoped `Fintype` instance on `S_n`-orbits of `Sym (Fin n) l × Sym (Fin n) k` via
`orbitQuotientEquivBipartition`. -/
noncomputable scoped instance instFintypeOrbitQuotient (n k l : ℕ) :
    Fintype (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Sym (Fin n) l × Sym (Fin n) k)) :=
  Fintype.ofEquiv _ (orbitQuotientEquivBipartition n k l).symm

/-- The number of $S_n$-orbits on `Sym (Fin n) l × Sym (Fin n) k` equals $p_n(k, l)$. -/
theorem card_orbitQuotient_eq_pBounded (n k l : ℕ) :
    Fintype.card
        (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Sym (Fin n) l × Sym (Fin n) k)) =
      pBounded n k l :=
  Fintype.card_congr (orbitQuotientEquivBipartition n k l)

end Orbits

end Papers.arxiv_2503_11276
