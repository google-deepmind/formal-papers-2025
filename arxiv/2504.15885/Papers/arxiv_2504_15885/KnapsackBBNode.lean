module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koppány István Encz, Monaldo Mastrolilli,
   Eleonora Vercesi, "Branch-and-Bound Algorithms as Polynomial-time Approximation Schemes",
   arXiv:2504.15885 (v3), https://arxiv.org/abs/2504.15885. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2504_15885.KnapsackModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Knapsack Branch-and-Bound Item Ordering and Subproblem Nodes

Formalization in Lean with standard axioms of the unit-profit item ordering, subproblem node
representation, local and global Dantzig bounds, and branching child invariants for the
multi-knapsack branch-and-bound algorithm $A^{\mathrm{knap}}_\alpha$ from Encz, Mastrolilli,
and Vercesi (`arXiv:2504.15885v3`, Section 2.2 and Appendix B).

## Main declarations

- **Unit-profit item ordering**: `knapItemRank`, `knapItemLe`, `sortedKnapItems`.
- **Subproblem accounting and node structure**: `fixedItems`, `usedCap`, `fixedProfitNat`,
  `lookupInc?`, `lookupSub?`, `nodeSol`, `KnapNode`, `mkKnapNode`.
- **Validity, consistency, and bounding API**: `ValidKnapNode`, `ConsistentWithKnap`,
  `isIntKnapsackSol_of_validKnapNode`, `knapsackProfit_sol_eq_lb`,
  `consistentWithKnap_sol_of_validKnapNode`, `knapsackProfit_le_ub_of_consistent`,
  `branchItem?_spec_of_lb_lt_ub`, `validKnapNode_leftChild`, `validKnapNode_rightChild`,
  `subUB_leftChild_le`, `subUB_rightChild_le`.
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Unit-Profit Ordering and Subproblem Node Representation -/

section ItemOrdering

/-- Unit-profit tier rank of item `j`: `0` when `w j = 0` and `p j > 0`, `1` when `w j > 0`, and
`2` when `w j = 0` and `p j = 0`. -/
def knapItemRank {n : ℕ} (w p : Fin n → ℕ) (j : Fin n) : ℕ :=
  if w j = 0 then if 0 < p j then 0 else 2 else 1

/-- Decidable total linear order sorting items by nonincreasing unit profit `p j / w j`, with
zero-weight positive-profit items first, zero-weight zero-profit items last, and index tie-break.
-/
def knapItemLe {n : ℕ} (w p : Fin n → ℕ) (j₁ j₂ : Fin n) : Bool :=
  let r₁ := knapItemRank w p j₁
  let r₂ := knapItemRank w p j₂
  if r₁ ≠ r₂ then decide (r₁ < r₂)
  else if r₁ = 1 then
    if p j₂ * w j₁ ≠ p j₁ * w j₂ then decide (p j₂ * w j₁ < p j₁ * w j₂)
    else decide (j₁.1 ≤ j₂.1)
  else decide (j₁.1 ≤ j₂.1)

private lemma knapItemLe_trans {n : ℕ} (w p : Fin n → ℕ) (a b c : Fin n)
    (hab : knapItemLe w p a b = true) (hbc : knapItemLe w p b c = true) :
    knapItemLe w p a c = true := by
  dsimp only [knapItemLe] at hab hbc ⊢
  have h1 : knapItemRank w p a ≤ knapItemRank w p b := by
    split_ifs at hab <;> simp_all; omega
  have h2 : knapItemRank w p b ≤ knapItemRank w p c := by
    split_ifs at hbc <;> simp_all; omega
  split_ifs with hac hr hne
  · exact decide_eq_true (by omega)
  · have hrc : knapItemRank w p a = knapItemRank w p c := not_ne_iff.mp hac
    have hrb : knapItemRank w p b = knapItemRank w p a := by omega
    have hwb : 0 < w b := Nat.pos_of_ne_zero fun h ↦ by
      rw [← hrb] at hr; simp only [knapItemRank, h, ↓reduceIte] at hr; split_ifs at hr; omega
    simp only [hrb, hrc.symm, hr, ne_eq, not_true_eq_false, ↓reduceIte] at hab hbc
    have hpab : p b * w a ≤ p a * w b := by split_ifs at hab <;> simp_all; omega
    have hpbc : p c * w b ≤ p b * w c := by split_ifs at hbc <;> simp_all; omega
    have hpac : p c * w a ≤ p a * w c :=
      Nat.le_of_mul_le_mul_right (by nlinarith) hwb
    exact decide_eq_true (by omega)
  · have hrc : knapItemRank w p a = knapItemRank w p c := not_ne_iff.mp hac
    have hrb : knapItemRank w p b = knapItemRank w p a := by omega
    have hwa : 0 < w a := Nat.pos_of_ne_zero fun h ↦ by
      simp only [knapItemRank, h, ↓reduceIte] at hr; split_ifs at hr; omega
    have hwc : 0 < w c := Nat.pos_of_ne_zero fun h ↦ by
      rw [hrc] at hr; simp only [knapItemRank, h, ↓reduceIte] at hr; split_ifs at hr; omega
    simp only [hrb, hrc.symm, hr, ne_eq, not_true_eq_false, ↓reduceIte] at hab hbc
    have hpab : p b * w a ≤ p a * w b := by split_ifs at hab <;> simp_all; omega
    have hpbc : p c * w b ≤ p b * w c := by split_ifs at hbc <;> simp_all; omega
    have heq : p c * w a = p a * w c := not_ne_iff.mp hne
    have hbc_eq : p c * w b = p b * w c := Nat.mul_right_cancel hwa (by nlinarith)
    have hab_eq : p b * w a = p a * w b := Nat.mul_right_cancel hwc (by nlinarith)
    simp only [hab_eq, hbc_eq, not_true_eq_false, ↓reduceIte, decide_eq_true_eq] at hab hbc
    exact decide_eq_true (by omega)
  · have hrc : knapItemRank w p a = knapItemRank w p c := not_ne_iff.mp hac
    have hrb : knapItemRank w p b = knapItemRank w p a := by omega
    simp only [hrb, hrc.symm, hr, ne_eq, not_true_eq_false, ↓reduceIte,
      decide_eq_true_eq] at hab hbc
    exact decide_eq_true (by omega)

private lemma knapItemLe_total {n : ℕ} (w p : Fin n → ℕ) (a b : Fin n) :
    (knapItemLe w p a b || knapItemLe w p b a) = true := by
  dsimp only [knapItemLe]
  rcases Nat.lt_trichotomy (knapItemRank w p a) (knapItemRank w p b) with hlt | heq | hgt
  · have hne : knapItemRank w p a ≠ knapItemRank w p b := hlt.ne
    simp [hne, hlt]
  · rw [heq]
    by_cases hr1 : knapItemRank w p b = 1
    · rcases Nat.lt_trichotomy (p b * w a) (p a * w b) with hp1 | hp2 | hp3
      · simp [hr1, hp1.ne, hp1]
      · rw [hp2]; simp only [hr1, ne_eq, not_true_eq_false, ↓reduceIte, Bool.or_eq_true,
          decide_eq_true_eq]; exact le_total a.1 b.1
      · simp [hr1, hp3.ne, hp3.ne.symm, hp3]
    · simp only [hr1, ne_eq, not_true_eq_false, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total a.1 b.1
  · have hne : knapItemRank w p b ≠ knapItemRank w p a := hgt.ne
    simp [hne, hgt]

private lemma knapItemLe_unitProfit {n : ℕ} (w p : Fin n → ℕ) {a b : Fin n}
    (h : knapItemLe w p a b = true) :
    (p b : ℝ) * (w a : ℝ) ≤ (p a : ℝ) * (w b : ℝ) := by
  dsimp only [knapItemLe] at h
  set ra := knapItemRank w p a; set rb := knapItemRank w p b
  have hle : ra ≤ rb := by split_ifs at h <;> simp_all; omega
  by_cases hr1 : ra = 1 ∧ rb = 1
  · simp only [hr1.1, hr1.2, ne_eq, not_true_eq_false, ↓reduceIte] at h
    have hnat : p b * w a ≤ p a * w b := by split_ifs at h <;> simp_all; omega
    exact_mod_cast hnat
  · by_cases hwa : w a = 0
    · simp only [hwa, Nat.cast_zero, mul_zero]; positivity
    · have hra : ra = 1 := by simp [ra, knapItemRank, hwa]
      have hwb : w b = 0 := by
        by_contra hwb0
        exact hr1 ⟨hra, by simp [rb, knapItemRank, hwb0]⟩
      have hrb_gt : 1 < rb := by omega
      have hpb : p b = 0 := by
        by_contra hpb0
        have : 0 < p b := Nat.pos_of_ne_zero hpb0
        simp [rb, knapItemRank, hwb, this] at hrb_gt
      simp [hwb, hpb]

/-- Canonical list of all items `0, ..., n - 1` sorted in nonincreasing unit-profit order. -/
def sortedKnapItems {n : ℕ} (w p : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).mergeSort (knapItemLe w p)

private lemma sortedKnapItems_nodup {n : ℕ} (w p : Fin n → ℕ) :
    (sortedKnapItems w p).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange n)

private lemma sortedKnapItems_pairwise {n : ℕ} (w p : Fin n → ℕ) :
    (sortedKnapItems w p).Pairwise (fun a b ↦ knapItemLe w p a b = true) :=
  List.pairwise_mergeSort (knapItemLe_trans w p) (knapItemLe_total w p) _

end ItemOrdering

section SubproblemNode

/-- Finset of items fixed into knapsacks along an inclusion list `inc`. -/
def fixedItems {n m : ℕ} (inc : List (Fin n × Fin m)) : Finset (Fin n) :=
  (inc.map Prod.fst).toFinset

/-- Definitional characterization of `fixedItems`. -/
theorem fixedItems_def {n m : ℕ} (inc : List (Fin n × Fin m)) :
    fixedItems inc = (inc.map Prod.fst).toFinset := by rfl

/-- `fixedItems` of the empty inclusion list is `∅`. -/
@[simp] theorem fixedItems_nil {n m : ℕ} : fixedItems (n := n) (m := m) [] = ∅ := by
  simp [fixedItems]

/-- `fixedItems` inserts the newly fixed item on list cons. -/
@[simp] theorem fixedItems_cons {n m : ℕ} (j : Fin n) (i : Fin m)
    (rest : List (Fin n × Fin m)) :
    fixedItems ((j, i) :: rest) = insert j (fixedItems rest) := by
  simp [fixedItems]

/-- Total weight assigned to knapsack `i` by fixed item-knapsack inclusions `inc`. -/
def usedCap {n m : ℕ} (w : Fin n → ℕ) : List (Fin n × Fin m) → Fin m → ℕ
  | [], _ => 0
  | (j, i') :: rest, i => (if i' = i then w j else 0) + usedCap w rest i

/-- `usedCap` for the empty inclusion list is `0`. -/
@[simp] theorem usedCap_nil {n m : ℕ} (w : Fin n → ℕ) (i : Fin m) : usedCap w [] i = 0 := by rfl

/-- `usedCap` adds `w j` on knapsack `i'` when prepending `(j, i')`. -/
@[simp] theorem usedCap_cons {n m : ℕ} (w : Fin n → ℕ) (j : Fin n) (i' : Fin m)
    (rest : List (Fin n × Fin m)) (i : Fin m) :
    usedCap w ((j, i') :: rest) i = (if i' = i then w j else 0) + usedCap w rest i := by rfl

/-- Total profit of items fixed in `inc`. -/
def fixedProfitNat {n m : ℕ} (p : Fin n → ℕ) : List (Fin n × Fin m) → ℕ
  | [] => 0
  | (j, _) :: rest => p j + fixedProfitNat p rest

/-- `fixedProfitNat` for the empty inclusion list is `0`. -/
@[simp] theorem fixedProfitNat_nil {n m : ℕ} (p : Fin n → ℕ) :
    fixedProfitNat p (m := m) [] = 0 := by rfl

/-- `fixedProfitNat` adds `p j` when prepending `(j, i)`. -/
@[simp] theorem fixedProfitNat_cons {n m : ℕ} (p : Fin n → ℕ) (j : Fin n) (i : Fin m)
    (rest : List (Fin n × Fin m)) :
    fixedProfitNat p ((j, i) :: rest) = p j + fixedProfitNat p rest := by rfl

/-- Lookup the assigned knapsack of item `j` in `inc`, if fixed. -/
def lookupInc? {n m : ℕ} : List (Fin n × Fin m) → Fin n → Option (Fin m)
  | [], _ => none
  | (j', i') :: rest, j => if j' = j then some i' else lookupInc? rest j

/-- Lookup the subproblem index of item `j` in `L`, if present. -/
def lookupSub? {n : ℕ} : (L : List (Fin n)) → Fin n → Option (Fin L.length)
  | [], _ => none
  | a :: rest, j =>
    if a = j then some ⟨0, Nat.zero_lt_succ _⟩
    else (lookupSub? rest j).map Fin.succ

private lemma mem_of_lookupInc?_eq_some {n m : ℕ} {inc : List (Fin n × Fin m)}
    {j : Fin n} {i : Fin m} (h : lookupInc? inc j = some i) :
    (j, i) ∈ inc := by
  induction inc with
  | nil => simp [lookupInc?] at h
  | cons pair rest ih =>
    simp only [lookupInc?] at h
    split_ifs at h with hp
    · obtain rfl := Option.some.inj h; subst hp; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private lemma lookupInc?_eq_none_of_notMem {n m : ℕ} {inc : List (Fin n × Fin m)}
    {j : Fin n} (hj : j ∉ fixedItems inc) :
    lookupInc? inc j = none := by
  induction inc with
  | nil => rfl
  | cons pair rest ih =>
    simp only [fixedItems, List.map_cons, List.toFinset_cons, Finset.mem_insert, not_or] at hj
    simp [lookupInc?, Ne.symm hj.1, ih (by simpa [fixedItems] using hj.2)]

private lemma lookupInc?_ne_none_of_mem {n m : ℕ} (inc : List (Fin n × Fin m)) {j : Fin n}
    (hj : j ∈ fixedItems inc) : lookupInc? inc j ≠ none := by
  induction inc with
  | nil => simp [fixedItems] at hj
  | cons pair rest ih =>
    simp only [fixedItems, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hj
    simp only [lookupInc?]
    split_ifs with hp
    · simp
    · exact ih (by simpa [fixedItems] using hj.resolve_left (Ne.symm hp))

private lemma lookupInc?_eq_some_of_mem {n m : ℕ} {inc : List (Fin n × Fin m)}
    (hnodup : (inc.map Prod.fst).Nodup) {j : Fin n} {i₀ : Fin m} (hmem : (j, i₀) ∈ inc) :
    lookupInc? inc j = some i₀ := by
  induction inc with
  | nil => simp at hmem
  | cons pair rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [lookupInc?]
    · have hne : pair.1 ≠ j := fun heq ↦
        hnodup.1 (heq ▸ List.mem_map.mpr ⟨(j, i₀), hrest, rfl⟩)
      simp [lookupInc?, hne, ih hnodup.2 hrest]

private lemma lookupSub?_eq_some_getElem {n : ℕ} {L : List (Fin n)} {j : Fin n}
    {idx : Fin L.length} (h : lookupSub? L j = some idx) :
    L[idx.1] = j := by
  induction L with
  | nil => exact Fin.elim0 idx
  | cons a rest ih =>
    simp only [lookupSub?] at h
    split_ifs at h with ha
    · obtain rfl := Option.some.inj h; simp [ha]
    · obtain ⟨idx', hidx', rfl⟩ := Option.map_eq_some_iff.mp h; simp [ih hidx']

private lemma lookupSub?_getElem {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (k : ℕ) (hk : k < L.length) :
    lookupSub? L L[k] = some ⟨k, hk⟩ := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    simp only [List.nodup_cons] at hL
    cases k with
    | zero => simp [lookupSub?]
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have hne : a ≠ rest[k'] := fun heq ↦ hL.1 (heq ▸ List.getElem_mem hk')
      simp [lookupSub?, hne, ih hL.2 k' hk']

private lemma lookupSub?_eq_none_of_notMem {n : ℕ} {L : List (Fin n)} {j : Fin n}
    (hj : j ∉ L) : lookupSub? L j = none := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at hj
    simp [lookupSub?, Ne.symm hj.1, ih hj.2]

private noncomputable def incSum {n m : ℕ} (g : Fin n → Fin m → ℝ) :
    List (Fin n × Fin m) → ℝ
  | [] => 0
  | (j, i) :: rest => g j i + incSum g rest

private lemma incSum_usedCap {n m : ℕ} (w : Fin n → ℕ) (inc : List (Fin n × Fin m)) (i : Fin m) :
    incSum (fun j i' ↦ if i' = i then (w j : ℝ) else 0) inc = (usedCap w inc i : ℝ) := by
  induction inc with
  | nil => simp [incSum, usedCap]
  | cons pair rest ih =>
    rcases pair with ⟨j, i'⟩
    simp only [incSum, usedCap, Nat.cast_add, ih]
    split_ifs <;> simp

private lemma sum_lookupInc?_eq {n m : ℕ} (inc : List (Fin n × Fin m))
    (hnodup : (inc.map Prod.fst).Nodup) (g : Fin n → Fin m → ℝ) :
    ∑ j : Fin n, (match lookupInc? inc j with | some i₀ => g j i₀ | none => 0) =
      incSum g inc := by
  induction inc with
  | nil => simp [lookupInc?, incSum]
  | cons pair rest ih =>
    rcases pair with ⟨j₀, i₀⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hj₀_not, hrest_nodup⟩ := hnodup
    have hj₀_none : lookupInc? rest j₀ = none :=
      lookupInc?_eq_none_of_notMem (by simpa [fixedItems] using hj₀_not)
    have hsplit : ∀ j : Fin n,
        (match lookupInc? ((j₀, i₀) :: rest) j with | some i' => g j i' | none => 0) =
          (if j = j₀ then g j₀ i₀ else 0) +
            (match lookupInc? rest j with | some i' => g j i' | none => 0) := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simp [lookupInc?, hj₀_none]
      · simp [lookupInc?, Ne.symm hj, hj]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ih hrest_nodup]
    rfl

private lemma sum_fin_cons {α : Type*} (a : α) (rest : List α) (h : Fin (a :: rest).length → ℝ) :
    ∑ idx : Fin (a :: rest).length, h idx =
      h ⟨0, Nat.zero_lt_succ _⟩ + ∑ idx : Fin rest.length, h idx.succ :=
  Fin.sum_univ_succ (fun idx : Fin (rest.length + 1) ↦ h idx)

private lemma sum_lookupSub?_eq {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (h : Fin L.length → ℝ) :
    ∑ j : Fin n, (match lookupSub? L j with | some idx => h idx | none => 0) =
      ∑ idx : Fin L.length, h idx := by
  induction L with
  | nil => simp [lookupSub?]
  | cons a rest ih =>
    simp only [List.nodup_cons] at hL
    obtain ⟨ha_not, hrest_nodup⟩ := hL
    have ha_none : lookupSub? rest a = none := lookupSub?_eq_none_of_notMem ha_not
    trans ∑ j : Fin n, ((if j = a then h ⟨0, Nat.zero_lt_succ _⟩ else 0) +
        (match lookupSub? rest j with | some idx => h idx.succ | none => 0))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = a
      · subst hj; simp [lookupSub?, ha_none]
      · simp only [lookupSub?, Ne.symm hj, ↓reduceIte, hj, zero_add]
        cases lookupSub? rest j <;> rfl
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ih hrest_nodup (fun idx ↦ h idx.succ)]
      exact (sum_fin_cons a rest h).symm

private lemma sum_subItems_eq_sum_ite {n : ℕ} (L : List (Fin n)) (hL : L.Nodup) (g : Fin n → ℝ) :
    ∑ idx : Fin L.length, g L[idx.1] = ∑ j : Fin n, if j ∈ L then g j else 0 := by
  rw [← sum_lookupSub?_eq L hL (fun idx ↦ g L[idx.1])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ L
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
    rw [lookupSub?_getElem L hL k hk]
    simp [List.getElem_mem hk]
  · simp [lookupSub?_eq_none_of_notMem hj, hj]

/-- Complete multi-knapsack assignment `Fin n → Fin m → ℝ` assembled from fixed inclusions `inc`,
capacity-filtered subproblem items `subItems`, and subproblem assignment `xSub`. -/
def nodeSol {n m : ℕ} (inc : List (Fin n × Fin m)) (subItems : List (Fin n))
    (xSub : Fin subItems.length → Fin m → ℝ) : Fin n → Fin m → ℝ :=
  fun j i ↦
    match lookupInc? inc j with
    | some i₀ => if i = i₀ then 1 else 0
    | none =>
      match lookupSub? subItems j with
      | some idx => xSub idx i
      | none => 0

/-- A node of the branch-and-bound search tree for the `0`-`1` multi-knapsack problem. -/
structure KnapNode (n m : ℕ) where
  /-- Chronologically prepended list of fixed `(item, knapsack)` inclusions from the root. -/
  inc : List (Fin n × Fin m)
  /-- Set of excluded items along the path from the root. -/
  exc : Finset (Fin n)
  /-- Remaining knapsack capacities `C_v i = C i - ∑_{(j, i) ∈ inc} w j`. -/
  remCap : Fin m → ℕ
  /-- Capacity-filtered unfixed items sorted by nonincreasing unit profit. -/
  subItems : List (Fin n)
  /-- Subproblem Dantzig fractional upper bound `SUB(v)`. -/
  subUB : ℝ
  /-- Subproblem Dantzig rounded integer lower bound `SLB(v)`. -/
  subLB : ℝ
  /-- Global fractional upper bound `UB(v) = SUB(v) + fixedProfit`. -/
  ub : ℝ
  /-- Global integer lower bound `LB(v) = SLB(v) + fixedProfit`. -/
  lb : ℝ
  /-- Complete integer feasible solution to `MK_m(C, w, p)` associated with this node. -/
  sol : Fin n → Fin m → ℝ
  /-- Best critical item `j*` in `subItems` for branching, or `none` if none exists. -/
  branchItem? : Option (Fin n)

/-- Canonical constructor of a `KnapNode` from fixed inclusions `inc` and excluded items `exc`. -/
noncomputable def mkKnapNode {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) : KnapNode n m :=
  let rem : Fin m → ℕ := fun i ↦ C i - usedCap w inc i
  let items : List (Fin n) :=
    (sortedKnapItems w p).filter
      (fun j ↦ decide (j ∉ fixedItems inc ∧ j ∉ exc ∧ ∃ i : Fin m, w j ≤ rem i))
  let wSub : Fin items.length → ℕ := fun idx ↦ w items[idx.1]
  let pSub : Fin items.length → ℕ := fun idx ↦ p items[idx.1]
  let xFrac := dantzigGreedySol rem wSub pSub
  let xInt := dantzigRoundedSol rem wSub pSub
  let sUB := knapsackProfit pSub xFrac
  let sLB := knapsackProfit pSub xInt
  let fProf : ℝ := (fixedProfitNat p inc : ℝ)
  { inc := inc
    exc := exc
    remCap := rem
    subItems := items
    subUB := sUB
    subLB := sLB
    ub := sUB + fProf
    lb := sLB + fProf
    sol := nodeSol inc items xInt
    branchItem? := (bestCriticalItem? rem wSub pSub).map (fun idx ↦ items[idx.1]) }

/-- Inclusion list projection of `mkKnapNode C w p inc exc`. -/
@[simp] theorem mkKnapNode_inc {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    (mkKnapNode C w p inc exc).inc = inc := by rfl

/-- Exclusion finset projection of `mkKnapNode C w p inc exc`. -/
@[simp] theorem mkKnapNode_exc {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    (mkKnapNode C w p inc exc).exc = exc := by rfl

/-- Remaining capacity of knapsack `i` at `mkKnapNode C w p inc exc`. -/
@[simp] theorem mkKnapNode_remCap {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) (i : Fin m) :
    (mkKnapNode C w p inc exc).remCap i = C i - usedCap w inc i := by rfl

/-- Filtered subproblem item list of `mkKnapNode C w p inc exc`. -/
theorem mkKnapNode_subItems {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    (mkKnapNode C w p inc exc).subItems =
      (sortedKnapItems w p).filter (fun j ↦ decide (j ∉ fixedItems inc ∧ j ∉ exc ∧
        ∃ i : Fin m, w j ≤ C i - usedCap w inc i)) := by rfl

/-- Local Dantzig fractional upper bound `subUB` of `mkKnapNode C w p inc exc`. -/
theorem mkKnapNode_subUB {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    (mkKnapNode C w p inc exc).subUB =
      let v := mkKnapNode C w p inc exc
      knapsackProfit (fun idx : Fin v.subItems.length ↦ p v.subItems[idx.1])
        (dantzigGreedySol v.remCap (fun idx : Fin v.subItems.length ↦ w v.subItems[idx.1])
          (fun idx : Fin v.subItems.length ↦ p v.subItems[idx.1])) := by rfl

/-- Local Dantzig integer lower bound `subLB` of `mkKnapNode C w p inc exc`. -/
theorem mkKnapNode_subLB {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    (mkKnapNode C w p inc exc).subLB =
      let v := mkKnapNode C w p inc exc
      knapsackProfit (fun idx : Fin v.subItems.length ↦ p v.subItems[idx.1])
        (dantzigRoundedSol v.remCap (fun idx : Fin v.subItems.length ↦ w v.subItems[idx.1])
          (fun idx : Fin v.subItems.length ↦ p v.subItems[idx.1])) := by rfl

/-- Global fractional upper bound `ub` of `mkKnapNode C w p inc exc`. -/
@[simp] theorem mkKnapNode_ub {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    (mkKnapNode C w p inc exc).ub =
      (mkKnapNode C w p inc exc).subUB + (fixedProfitNat p inc : ℝ) := by rfl

/-- Global integer lower bound `lb` of `mkKnapNode C w p inc exc`. -/
@[simp] theorem mkKnapNode_lb {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    (mkKnapNode C w p inc exc).lb =
      (mkKnapNode C w p inc exc).subLB + (fixedProfitNat p inc : ℝ) := by rfl

/-- Branching critical item `branchItem?` of `mkKnapNode C w p inc exc`. -/
theorem mkKnapNode_branchItem? {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    (mkKnapNode C w p inc exc).branchItem? =
      let v := mkKnapNode C w p inc exc
      (bestCriticalItem? v.remCap (fun idx : Fin v.subItems.length ↦ w v.subItems[idx.1])
        (fun idx : Fin v.subItems.length ↦ p v.subItems[idx.1])).map
          (fun idx ↦ v.subItems[idx.1]) := by rfl

/-- Structural validity invariant for a `KnapNode` in `MK_m(C, w, p)`. -/
def ValidKnapNode {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (v : KnapNode n m) : Prop :=
  v = mkKnapNode C w p v.inc v.exc ∧ (v.inc.map Prod.fst).Nodup ∧
  Disjoint (fixedItems v.inc) v.exc ∧ ∀ i : Fin m, usedCap w v.inc i ≤ C i

/-- Definitional equality for `ValidKnapNode`. -/
theorem validKnapNode_def {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (v : KnapNode n m) :
    ValidKnapNode C w p v = (v = mkKnapNode C w p v.inc v.exc ∧ (v.inc.map Prod.fst).Nodup ∧
      Disjoint (fixedItems v.inc) v.exc ∧ ∀ i : Fin m, usedCap w v.inc i ≤ C i) := by rfl

/-- Equivalence characterizing `ValidKnapNode`. -/
theorem validKnapNode_iff {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (v : KnapNode n m) :
    ValidKnapNode C w p v ↔ v = mkKnapNode C w p v.inc v.exc ∧ (v.inc.map Prod.fst).Nodup ∧
      Disjoint (fixedItems v.inc) v.exc ∧ ∀ i : Fin m, usedCap w v.inc i ≤ C i := by rfl

/-- Consistency predicate stating that assignment `x` respects all fixed inclusions `inc` and
exclusions `exc`. -/
def ConsistentWithKnap {n m : ℕ} (x : Fin n → Fin m → ℝ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) : Prop :=
  (∀ pair ∈ inc, x pair.1 pair.2 = 1) ∧ (∀ e ∈ exc, ∀ i : Fin m, x e i = 0)

/-- Definitional equality for `ConsistentWithKnap`. -/
theorem consistentWithKnap_def {n m : ℕ} (x : Fin n → Fin m → ℝ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    ConsistentWithKnap x inc exc =
      ((∀ pair ∈ inc, x pair.1 pair.2 = 1) ∧ (∀ e ∈ exc, ∀ i : Fin m, x e i = 0)) := by rfl

/-- Equivalence characterizing `ConsistentWithKnap`. -/
theorem consistentWithKnap_iff {n m : ℕ} (x : Fin n → Fin m → ℝ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    ConsistentWithKnap x inc exc ↔
      (∀ pair ∈ inc, x pair.1 pair.2 = 1) ∧ (∀ e ∈ exc, ∀ i : Fin m, x e i = 0) := by rfl

private lemma subItems_nodup {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    (mkKnapNode C w p inc exc).subItems.Nodup :=
  (sortedKnapItems_nodup w p).filter _

/-- Membership characterization for `(mkKnapNode C w p inc exc).subItems`. -/
theorem mem_subItems_iff {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) (j : Fin n) :
    j ∈ (mkKnapNode C w p inc exc).subItems ↔
      j ∉ fixedItems inc ∧ j ∉ exc ∧
        ∃ i : Fin m, w j ≤ (mkKnapNode C w p inc exc).remCap i := by
  simp [mkKnapNode, List.mem_filter, sortedKnapItems, List.mem_mergeSort]

private lemma subItems_sorted {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    let items := (mkKnapNode C w p inc exc).subItems
    ∀ idx₁ idx₂ : Fin items.length, idx₁ ≤ idx₂ →
      (p items[idx₂.1] : ℝ) * (w items[idx₁.1] : ℝ) ≤
        (p items[idx₁.1] : ℝ) * (w items[idx₂.1] : ℝ) := by
  intro items idx₁ idx₂ hle
  have hpair : items.Pairwise (fun a b ↦ knapItemLe w p a b = true) :=
    (sortedKnapItems_pairwise w p).filter _
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact knapItemLe_unitProfit w p ((List.pairwise_iff_getElem.mp hpair) idx₁.1 idx₂.1
      idx₁.isLt idx₂.isLt hlt)

private lemma subItems_fit {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) :
    let v := mkKnapNode C w p inc exc
    ∀ idx : Fin v.subItems.length, ∃ i : Fin m, w v.subItems[idx.1] ≤ v.remCap i := by
  intro v idx
  exact ((mem_subItems_iff C w p inc exc v.subItems[idx.1]).mp
    (List.getElem_mem idx.isLt)).2.2

private lemma sum_mul_nodeSol_mk {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) (hnodup : (inc.map Prod.fst).Nodup)
    (xSub : Fin (mkKnapNode C w p inc exc).subItems.length → Fin m → ℝ)
    (f : Fin n → ℝ) (i : Fin m) :
    ∑ j : Fin n, f j * nodeSol inc (mkKnapNode C w p inc exc).subItems xSub j i =
      incSum (fun j i₀ ↦ if i = i₀ then f j else 0) inc +
        ∑ idx : Fin (mkKnapNode C w p inc exc).subItems.length,
          f (mkKnapNode C w p inc exc).subItems[idx.1] * xSub idx i := by
  let items := (mkKnapNode C w p inc exc).subItems
  have hsub_nd : items.Nodup := subItems_nodup C w p inc exc
  have hterm : ∀ j : Fin n,
      f j * nodeSol inc items xSub j i =
        (match lookupInc? inc j with
          | some i₀ => if i = i₀ then f j else 0
          | none => 0) +
        (match lookupSub? items j with
          | some idx => f items[idx.1] * xSub idx i
          | none => 0) := by
    intro j
    cases hinc_j : lookupInc? inc j with
    | some i₀ =>
      have hj_fix : j ∈ fixedItems inc :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(j, i₀), mem_of_lookupInc?_eq_some hinc_j, rfl⟩)
      have hj_not_sub : j ∉ items := by rw [mem_subItems_iff]; exact fun h ↦ h.1 hj_fix
      dsimp only [nodeSol]
      rw [hinc_j, lookupSub?_eq_none_of_notMem hj_not_sub]
      dsimp only
      split_ifs <;> ring
    | none =>
      dsimp only [nodeSol]
      rw [hinc_j]
      dsimp only
      cases hsub_j : lookupSub? items j with
      | some idx =>
        dsimp only
        rw [lookupSub?_eq_some_getElem hsub_j, zero_add]
      | none => simp
  have hsum_eq :
      (∑ j : Fin n, f j * nodeSol inc items xSub j i) =
        ∑ j : Fin n,
          ((match lookupInc? inc j with | some i₀ => if i = i₀ then f j else 0 | none => 0) +
           (match lookupSub? items j with
             | some idx => f items[idx.1] * xSub idx i
             | none => 0)) :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  change (∑ j : Fin n, f j * nodeSol inc items xSub j i) = _
  rw [hsum_eq, Finset.sum_add_distrib, sum_lookupInc?_eq inc hnodup,
    sum_lookupSub?_eq items hsub_nd]

private lemma sum_incSum_profit {n m : ℕ} (p : Fin n → ℕ) (inc : List (Fin n × Fin m)) :
    (∑ i : Fin m, incSum (fun j i₀ ↦ if i = i₀ then (p j : ℝ) else 0) inc) =
      (fixedProfitNat p inc : ℝ) := by
  induction inc with
  | nil => simp [incSum, fixedProfitNat]
  | cons pair rest ih =>
    rcases pair with ⟨j, i₀⟩
    simp only [incSum, Finset.sum_add_distrib, fixedProfitNat, Nat.cast_add]
    rw [ih, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · simp

private lemma knapsackProfit_nodeSol_mk {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n)) (hnodup : (inc.map Prod.fst).Nodup)
    (xSub : Fin (mkKnapNode C w p inc exc).subItems.length → Fin m → ℝ) :
    knapsackProfit p (nodeSol inc (mkKnapNode C w p inc exc).subItems xSub) =
      knapsackProfit (fun idx : Fin (mkKnapNode C w p inc exc).subItems.length ↦
        p (mkKnapNode C w p inc exc).subItems[idx.1]) xSub + (fixedProfitNat p inc : ℝ) := by
  rw [knapsackProfit_def, Finset.sum_comm]
  simp_rw [sum_mul_nodeSol_mk C w p inc exc hnodup xSub (fun j ↦ (p j : ℝ))]
  rw [Finset.sum_add_distrib, sum_incSum_profit p inc, knapsackProfit_def, Finset.sum_comm,
    add_comm]

/-- A valid `KnapNode` carries an integer feasible solution `v.sol` to `MK_m(C, w, p)`. -/
theorem isIntKnapsackSol_of_validKnapNode {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} (hv : ValidKnapNode C w p v) :
    IsIntKnapsackSol C w v.sol := by
  obtain ⟨hv_eq, hnodup, _, hcap⟩ := hv
  rw [hv_eq]
  set v' := mkKnapNode C w p v.inc v.exc
  set xInt := dantzigRoundedSol v'.remCap
    (fun idx : Fin v'.subItems.length ↦ w v'.subItems[idx.1])
    (fun idx : Fin v'.subItems.length ↦ p v'.subItems[idx.1])
  have hxInt : IsIntKnapsackSol v'.remCap
      (fun idx : Fin v'.subItems.length ↦ w v'.subItems[idx.1]) xInt :=
    isIntKnapsackSol_dantzigRoundedSol _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change ∑ j : Fin n, (w j : ℝ) * nodeSol v.inc v'.subItems xInt j i ≤ (C i : ℝ)
    rw [sum_mul_nodeSol_mk C w p v.inc v.exc hnodup xInt (fun j ↦ (w j : ℝ)) i]
    have h1 : incSum (fun j i₀ ↦ if i = i₀ then (w j : ℝ) else 0) v.inc =
        (usedCap w v.inc i : ℝ) := by
      have heq : (fun j i₀ ↦ if i = i₀ then (w j : ℝ) else 0) =
          (fun j i₀ ↦ if i₀ = i then (w j : ℝ) else 0) := by ext j i₀; simp only [eq_comm]
      rw [heq]; exact incSum_usedCap w v.inc i
    have h2 : ∑ idx : Fin v'.subItems.length, (w v'.subItems[idx.1] : ℝ) * xInt idx i ≤
        (v'.remCap i : ℝ) := hxInt.1 i
    have h3 : (usedCap w v.inc i : ℝ) + (v'.remCap i : ℝ) = (C i : ℝ) := by
      change (usedCap w v.inc i : ℝ) + ((C i - usedCap w v.inc i : ℕ) : ℝ) = (C i : ℝ)
      exact_mod_cast Nat.add_sub_cancel' (hcap i)
    linarith
  · intro j
    change ∑ i : Fin m, nodeSol v.inc v'.subItems xInt j i ≤ 1
    dsimp only [nodeSol]
    cases lookupInc? v.inc j with
    | some i₀ =>
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    | none =>
      cases lookupSub? v'.subItems j with
      | some idx => exact hxInt.2.1 idx
      | none => simp
  · intro j i
    change nodeSol v.inc v'.subItems xInt j i = 0 ∨ nodeSol v.inc v'.subItems xInt j i = 1
    dsimp only [nodeSol]
    cases lookupInc? v.inc j with
    | some i₀ => dsimp only; split_ifs <;> simp
    | none =>
      cases lookupSub? v'.subItems j with
      | some idx => exact hxInt.2.2 idx i
      | none => simp

/-- The profit of the node solution `v.sol` equals `v.lb` for any valid node `v`. -/
theorem knapsackProfit_sol_eq_lb {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} (hv : ValidKnapNode C w p v) :
    knapsackProfit p v.sol = v.lb := by
  obtain ⟨hv_eq, hnodup, _, _⟩ := hv
  rw [hv_eq]
  exact knapsackProfit_nodeSol_mk C w p v.inc v.exc hnodup _

/-- The node solution `v.sol` is consistent with `v.inc` and `v.exc`. -/
theorem consistentWithKnap_sol_of_validKnapNode {n m : ℕ} (C : Fin m → ℕ)
    (w p : Fin n → ℕ) {v : KnapNode n m} (hv : ValidKnapNode C w p v) :
    ConsistentWithKnap v.sol v.inc v.exc := by
  obtain ⟨hv_eq, hnodup, hdisj, _⟩ := hv
  rw [hv_eq]
  set v' := mkKnapNode C w p v.inc v.exc
  set xInt := dantzigRoundedSol v'.remCap
    (fun idx : Fin v'.subItems.length ↦ w v'.subItems[idx.1])
    (fun idx : Fin v'.subItems.length ↦ p v'.subItems[idx.1])
  refine ⟨?_, ?_⟩
  · rintro ⟨j, i₀⟩ hmem
    have hlook : lookupInc? v.inc j = some i₀ := lookupInc?_eq_some_of_mem hnodup hmem
    change nodeSol v.inc v'.subItems xInt j i₀ = 1
    simp [nodeSol, hlook]
  · intro e he i
    have he_not_fix : e ∉ fixedItems v.inc := Finset.disjoint_right.mp hdisj he
    have he_not_sub : e ∉ v'.subItems := by rw [mem_subItems_iff]; exact fun h ↦ h.2.1 he
    change nodeSol v.inc v'.subItems xInt e i = 0
    simp [nodeSol, lookupInc?_eq_none_of_notMem he_not_fix,
      lookupSub?_eq_none_of_notMem he_not_sub]

/-- Any integer feasible solution fixing `inc` and assigning unfixed `j` to `i` respects
remaining capacity: `w j + usedCap w inc i ≤ C i`. -/
theorem weight_add_usedCap_le_of_consistent {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (hnodup : (inc.map Prod.fst).Nodup)
    {x : Fin n → Fin m → ℝ} (hx : IsIntKnapsackSol C w x)
    (hinc : ∀ pair ∈ inc, x pair.1 pair.2 = 1)
    {j : Fin n} (hj_not_fix : j ∉ fixedItems inc) {i : Fin m} (hxji : x j i = 1) :
    w j + usedCap w inc i ≤ C i := by
  have hfixed_wt :
      (∑ j' : Fin n, if j' ∈ fixedItems inc then (w j' : ℝ) * x j' i else 0) =
        (usedCap w inc i : ℝ) := by
    clear hj_not_fix hxji j
    induction inc with
    | nil => simp [fixedItems, usedCap]
    | cons pair rest ih =>
      rcases pair with ⟨j₀, i₀⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hj₀_not : j₀ ∉ fixedItems rest := by simpa [fixedItems] using hnodup.1
      have hsplit : ∀ j' : Fin n,
          (if j' ∈ fixedItems ((j₀, i₀) :: rest) then (w j' : ℝ) * x j' i else 0) =
            (if j' = j₀ then (w j₀ : ℝ) * x j₀ i else 0) +
              (if j' ∈ fixedItems rest then (w j' : ℝ) * x j' i else 0) := by
        intro j'
        by_cases hj' : j' = j₀
        · subst hj'; simp [hj₀_not]
        · simp [hj']
      have hx_term : (w j₀ : ℝ) * x j₀ i = ((if i₀ = i then w j₀ else 0 : ℕ) : ℝ) := by
        have hx1 : x j₀ i₀ = 1 := hinc (j₀, i₀) List.mem_cons_self
        by_cases hi : i₀ = i
        · subst hi; simp [hx1]
        · have hpair : x j₀ i₀ + x j₀ i ≤ ∑ i' : Fin m, x j₀ i' := by
            have hsub : ({i₀, i} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
            have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun i' _ _ ↦ hx.toFrac.2.2 j₀ i')
            rwa [Finset.sum_pair hi] at hs
          have hx0 : x j₀ i = 0 := by linarith [hx.2.1 j₀, hx.toFrac.2.2 j₀ i]
          simp [hi, hx0]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ih hnodup.2 (fun p hp ↦ hinc p (List.mem_cons_of_mem _ hp)), hx_term]
      dsimp only [usedCap]
      push_cast
      ring
  have hle_sum : (w j : ℝ) + (usedCap w inc i : ℝ) ≤ ∑ j' : Fin n, (w j' : ℝ) * x j' i := by
    rw [← hfixed_wt]
    have h1 : (w j : ℝ) +
        (∑ j' : Fin n, if j' ∈ fixedItems inc then (w j' : ℝ) * x j' i else 0) =
        ∑ j' : Fin n,
          if j' = j ∨ j' ∈ fixedItems inc then (w j' : ℝ) * x j' i else 0 := by
      have hterm : ∀ j' : Fin n,
          (if j' = j ∨ j' ∈ fixedItems inc then (w j' : ℝ) * x j' i else 0) =
            (if j' = j then (w j : ℝ) else 0) +
              (if j' ∈ fixedItems inc then (w j' : ℝ) * x j' i else 0) := by
        intro j'
        by_cases hj' : j' = j
        · subst hj'; simp [hj_not_fix, hxji]
        · simp [hj']
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1]
    refine Finset.sum_le_sum fun j' _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (hx.toFrac.2.2 j' i)
  exact Nat.cast_le.mp (by push_cast; exact le_trans hle_sum (hx.1 i))

/-- Upper bound validity: every integer feasible solution consistent with `v` has profit at most
`v.ub`. -/
theorem knapsackProfit_le_ub_of_consistent {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ) {v : KnapNode n m} (hv : ValidKnapNode C w p v)
    {x : Fin n → Fin m → ℝ} (hx : IsIntKnapsackSol C w x)
    (hcons : ConsistentWithKnap x v.inc v.exc) :
    knapsackProfit p x ≤ v.ub := by
  obtain ⟨hv_eq, hnodup, _, hcap⟩ := hv
  rw [hv_eq]
  set v' := mkKnapNode C w p v.inc v.exc
  let xSub : Fin v'.subItems.length → Fin m → ℝ := fun idx i ↦ x v'.subItems[idx.1] i
  have hsub_nd := subItems_nodup C w p v.inc v.exc
  have hx_eq : x = nodeSol v.inc v'.subItems xSub := by
    ext j i
    dsimp only [nodeSol]
    cases hinc_j : lookupInc? v.inc j with
    | some i₀ =>
      dsimp only
      have hi₀ : x j i₀ = 1 := hcons.1 (j, i₀) (mem_of_lookupInc?_eq_some hinc_j)
      split_ifs with hi
      · rw [hi, hi₀]
      · have hpair : x j i₀ + x j i ≤ ∑ i' : Fin m, x j i' := by
          have hsub : ({i₀, i} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun i' _ _ ↦ hx.toFrac.2.2 j i')
          rwa [Finset.sum_pair (Ne.symm hi)] at hs
        linarith [hx.2.1 j, hx.toFrac.2.2 j i]
    | none =>
      cases hsub_j : lookupSub? v'.subItems j with
      | some idx => simp [xSub, lookupSub?_eq_some_getElem hsub_j]
      | none =>
        rcases hx.2.2 j i with h0 | h1
        · exact h0
        · exfalso
          have hj_not_sub : j ∉ v'.subItems := by
            intro hm_sub
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm_sub
            have hsome := lookupSub?_getElem v'.subItems hsub_nd k hk
            rw [hsub_j] at hsome; contradiction
          have hj_not_fix : j ∉ fixedItems v.inc :=
            fun hfix ↦ lookupInc?_ne_none_of_mem v.inc hfix hinc_j
          rw [mem_subItems_iff] at hj_not_sub
          push Not at hj_not_sub
          by_cases hj_exc : j ∈ v.exc
          · exact absurd (hcons.2 j hj_exc i ▸ h1) zero_ne_one
          · have hlt_cap : v'.remCap i < w j := hj_not_sub hj_not_fix hj_exc i
            have hle_cap := weight_add_usedCap_le_of_consistent C w v.inc hnodup hx hcons.1
              hj_not_fix h1
            have hrem_def : v'.remCap i = C i - usedCap w v.inc i := rfl
            omega
  have hxSub : IsIntKnapsackSol v'.remCap
      (fun idx : Fin v'.subItems.length ↦ w v'.subItems[idx.1]) xSub := by
    refine ⟨?_, fun idx ↦ hx.2.1 _, fun idx i ↦ hx.2.2 _ i⟩
    intro i
    have h1 := sum_mul_nodeSol_mk C w p v.inc v.exc hnodup xSub (fun j ↦ (w j : ℝ)) i
    rw [← hx_eq] at h1
    have h2 : incSum (fun j i₀ ↦ if i = i₀ then (w j : ℝ) else 0) v.inc =
        (usedCap w v.inc i : ℝ) := by
      have heq : (fun j i₀ ↦ if i = i₀ then (w j : ℝ) else 0) =
          (fun j i₀ ↦ if i₀ = i then (w j : ℝ) else 0) := by ext j i₀; simp only [eq_comm]
      rw [heq]; exact incSum_usedCap w v.inc i
    have h3 : (usedCap w v.inc i : ℝ) + (v'.remCap i : ℝ) = (C i : ℝ) := by
      change (usedCap w v.inc i : ℝ) + ((C i - usedCap w v.inc i : ℕ) : ℝ) = (C i : ℝ)
      exact_mod_cast Nat.add_sub_cancel' (hcap i)
    linarith [hx.1 i]
  have hprof_eq : knapsackProfit p x =
      knapsackProfit (fun idx : Fin v'.subItems.length ↦ p v'.subItems[idx.1]) xSub +
        (fixedProfitNat p v.inc : ℝ) := by
    rw [hx_eq]; exact knapsackProfit_nodeSol_mk C w p v.inc v.exc hnodup xSub
  have hopt1 := knapsackProfit_le_knapsackOptProfit
    (fun idx : Fin v'.subItems.length ↦ p v'.subItems[idx.1]) hxSub
  have hopt2 := knapsackOptProfit_le_dantzigGreedySol hm v'.remCap
    (fun idx : Fin v'.subItems.length ↦ w v'.subItems[idx.1])
    (fun idx : Fin v'.subItems.length ↦ p v'.subItems[idx.1])
    (subItems_sorted C w p v.inc v.exc)
  have hv_subUB : v'.subUB =
      knapsackProfit (fun idx : Fin v'.subItems.length ↦ p v'.subItems[idx.1])
        (dantzigGreedySol v'.remCap (fun idx : Fin v'.subItems.length ↦ w v'.subItems[idx.1])
          (fun idx : Fin v'.subItems.length ↦ p v'.subItems[idx.1])) := rfl
  change knapsackProfit p x ≤ v'.subUB + (fixedProfitNat p v.inc : ℝ)
  linarith

/-- Lower bound is at most upper bound (`v.lb ≤ v.ub`) for any valid node `v`. -/
theorem lb_le_ub_of_validKnapNode {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ) {v : KnapNode n m} (hv : ValidKnapNode C w p v) :
    v.lb ≤ v.ub := by
  rw [← knapsackProfit_sol_eq_lb C w p hv]
  exact knapsackProfit_le_ub_of_consistent hm C w p hv
    (isIntKnapsackSol_of_validKnapNode C w p hv)
    (consistentWithKnap_sol_of_validKnapNode C w p hv)

/-- Lower bound `v.lb` is nonnegative for any valid node `v`. -/
theorem lb_nonneg_of_validKnapNode {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} (hv : ValidKnapNode C w p v) : 0 ≤ v.lb := by
  rw [← knapsackProfit_sol_eq_lb C w p hv]
  exact knapsackProfit_nonneg p (isIntKnapsackSol_of_validKnapNode C w p hv).toFrac.2.2

private lemma mkKnapNode_branchItem?_spec {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (inc : List (Fin n × Fin m)) (exc : Finset (Fin n))
    (hlt : (mkKnapNode C w p inc exc).lb < (mkKnapNode C w p inc exc).ub) :
    let v' := mkKnapNode C w p inc exc
    ∃ jStar : Fin n, v'.branchItem? = some jStar ∧ jStar ∈ v'.subItems ∧
      0 < v'.subUB ∧ 1 / ((m : ℝ) + 1) ≤ v'.subLB / v'.subUB ∧
      (p jStar : ℝ) / v'.subUB ≥
        min (1 / ((m : ℝ) + 1)) ((1 / (m : ℝ)) * (1 - v'.subLB / v'.subUB)) := by
  intro v'
  have hsub_lt : v'.subLB < v'.subUB := by
    have hub_eq : v'.ub = v'.subUB + (fixedProfitNat p inc : ℝ) := rfl
    have hlb_eq : v'.lb = v'.subLB + (fixedProfitNat p inc : ℝ) := rfl
    linarith
  have hsubLB_nn : 0 ≤ v'.subLB :=
    knapsackProfit_nonneg _ (isIntKnapsackSol_dantzigRoundedSol _ _ _).toFrac.2.2
  have hsubUB_pos : 0 < v'.subUB := lt_of_le_of_lt hsubLB_nn hsub_lt
  have hfit := subItems_fit C w p inc exc
  obtain ⟨idx, hbest, hratio⟩ := criticalItem_profit_ratio_ge_of_lt v'.remCap
    (fun idx : Fin v'.subItems.length ↦ w v'.subItems[idx.1])
    (fun idx : Fin v'.subItems.length ↦ p v'.subItems[idx.1]) hfit hsub_lt
  have hge := knapsackProfit_dantzigRoundedSol_ge v'.remCap
    (fun idx : Fin v'.subItems.length ↦ w v'.subItems[idx.1])
    (fun idx : Fin v'.subItems.length ↦ p v'.subItems[idx.1]) hfit
  change ((m : ℝ) + 1) * v'.subLB ≥ v'.subUB at hge
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hr_ge : 1 / ((m : ℝ) + 1) ≤ v'.subLB / v'.subUB := by
    rw [div_le_div_iff₀ hm_pos hsubUB_pos]
    linarith
  refine ⟨v'.subItems[idx.1], ?_, List.getElem_mem idx.isLt, hsubUB_pos, hr_ge, hratio⟩
  change (bestCriticalItem? v'.remCap
    (fun idx : Fin v'.subItems.length ↦ w v'.subItems[idx.1])
    (fun idx : Fin v'.subItems.length ↦ p v'.subItems[idx.1])).map
      (fun idx ↦ v'.subItems[idx.1]) = some v'.subItems[idx.1]
  rw [hbest]
  rfl

/-- Whenever `v.lb < v.ub`, a critical branching item `jStar ∈ v.subItems` exists with the
paper's profit-ratio lower bound. -/
theorem branchItem?_spec_of_lb_lt_ub {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} (hv : ValidKnapNode C w p v) (hlt : v.lb < v.ub) :
    ∃ jStar : Fin n, v.branchItem? = some jStar ∧ jStar ∈ v.subItems ∧
      0 < v.subUB ∧ 1 / ((m : ℝ) + 1) ≤ v.subLB / v.subUB ∧
      (p jStar : ℝ) / v.subUB ≥
        min (1 / ((m : ℝ) + 1)) ((1 / (m : ℝ)) * (1 - v.subLB / v.subUB)) := by
  rw [hv.1] at hlt ⊢
  exact mkKnapNode_branchItem?_spec C w p v.inc v.exc hlt

/-- Any item returned by `v.branchItem?` belongs to `v.subItems`. -/
theorem mem_subItems_of_branchItem? {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} (hv : ValidKnapNode C w p v) {jStar : Fin n}
    (hbr : v.branchItem? = some jStar) : jStar ∈ v.subItems := by
  rw [hv.1] at hbr ⊢
  obtain ⟨idx, _, hget⟩ := Option.map_eq_some_iff.mp hbr
  rw [← hget]
  exact List.getElem_mem idx.isLt

/-- Left-turn child preserving `ValidKnapNode` when assigning `jStar ∈ v.subItems` to a knapsack
`i₀` with `w jStar ≤ v.remCap i₀`. -/
theorem validKnapNode_leftChild {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} (hv : ValidKnapNode C w p v) {jStar : Fin n}
    (hj_sub : jStar ∈ v.subItems) (i₀ : Fin m) (hfit : w jStar ≤ v.remCap i₀) :
    ValidKnapNode C w p (mkKnapNode C w p ((jStar, i₀) :: v.inc) v.exc) := by
  obtain ⟨hv_eq, hnodup, hdisj, hcap⟩ := hv
  have hj_mem : jStar ∉ fixedItems v.inc ∧ jStar ∉ v.exc := by
    have h := (mem_subItems_iff C w p v.inc v.exc jStar).mp (hv_eq ▸ hj_sub)
    exact ⟨h.1, h.2.1⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have hj_not_list : jStar ∉ v.inc.map Prod.fst := by simpa [fixedItems] using hj_mem.1
    simpa using List.nodup_cons.mpr ⟨hj_not_list, hnodup⟩
  · change Disjoint (fixedItems ((jStar, i₀) :: v.inc)) v.exc
    have hfix : fixedItems ((jStar, i₀) :: v.inc) = insert jStar (fixedItems v.inc) := by
      simp [fixedItems]
    rw [hfix, Finset.disjoint_insert_left]
    exact ⟨hj_mem.2, hdisj⟩
  · intro i
    simp only [mkKnapNode_inc, usedCap]
    split_ifs with hi
    · subst hi
      have hrem : v.remCap i₀ = C i₀ - usedCap w v.inc i₀ := by rw [hv_eq]; rfl
      have hle := hcap i₀
      omega
    · have hle := hcap i; omega

/-- Right-turn child preserving `ValidKnapNode` when excluding `jStar ∈ v.subItems`. -/
theorem validKnapNode_rightChild {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} (hv : ValidKnapNode C w p v) {jStar : Fin n}
    (hj_sub : jStar ∈ v.subItems) :
    ValidKnapNode C w p (mkKnapNode C w p v.inc (insert jStar v.exc)) := by
  obtain ⟨hv_eq, hnodup, hdisj, hcap⟩ := hv
  have hj_not_fix : jStar ∉ fixedItems v.inc :=
    ((mem_subItems_iff C w p v.inc v.exc jStar).mp (hv_eq ▸ hj_sub)).1
  refine ⟨rfl, hnodup, Finset.disjoint_insert_right.mpr ⟨hj_not_fix, hdisj⟩, hcap⟩

private lemma mkKnapNode_subUB_le {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (incC : List (Fin n × Fin m)) (excC : Finset (Fin n))
    (incV : List (Fin n × Fin m)) (excV : Finset (Fin n))
    (hsub : ∀ j ∈ (mkKnapNode C w p incC excC).subItems,
      j ∈ (mkKnapNode C w p incV excV).subItems)
    (hcap : ∑ i : Fin m, (mkKnapNode C w p incC excC).remCap i ≤
      ∑ i : Fin m, (mkKnapNode C w p incV excV).remCap i) :
    (mkKnapNode C w p incC excC).subUB ≤ (mkKnapNode C w p incV excV).subUB := by
  set c := mkKnapNode C w p incC excC
  set v := mkKnapNode C w p incV excV
  have hc_nd : c.subItems.Nodup := subItems_nodup C w p incC excC
  have hv_nd : v.subItems.Nodup := subItems_nodup C w p incV excV
  let wSubC : Fin c.subItems.length → ℕ := fun idx ↦ w c.subItems[idx.1]
  let pSubC : Fin c.subItems.length → ℕ := fun idx ↦ p c.subItems[idx.1]
  let wSubV : Fin v.subItems.length → ℕ := fun idx ↦ w v.subItems[idx.1]
  let pSubV : Fin v.subItems.length → ℕ := fun idx ↦ p v.subItems[idx.1]
  let xFracC := dantzigGreedySol c.remCap wSubC pSubC
  have hxFracC := isFracKnapsackSol_dantzigGreedySol c.remCap wSubC pSubC
  let yN : Fin n → ℝ := fun j ↦
    match lookupSub? c.subItems j with
    | some idxC => ∑ i : Fin m, xFracC idxC i
    | none => 0
  let yV : Fin v.subItems.length → ℝ := fun idxV ↦ yN v.subItems[idxV.1]
  have hyN_bounds : ∀ j : Fin n, 0 ≤ yN j ∧ yN j ≤ 1 := by
    intro j
    dsimp only [yN]
    cases lookupSub? c.subItems j with
    | none => exact ⟨le_rfl, zero_le_one⟩
    | some idxC => exact ⟨Finset.sum_nonneg fun i _ ↦ hxFracC.2.2 idxC i, hxFracC.2.1 idxC⟩
  have hsum_lift : ∀ g : Fin n → ℝ,
      ∑ idxV : Fin v.subItems.length, g v.subItems[idxV.1] * yV idxV =
        ∑ idxC : Fin c.subItems.length, g c.subItems[idxC.1] * (∑ i : Fin m, xFracC idxC i) := by
    intro g
    rw [sum_subItems_eq_sum_ite v.subItems hv_nd (fun j ↦ g j * yN j)]
    have heq : (∑ j : Fin n, if j ∈ v.subItems then g j * yN j else 0) =
        ∑ j : Fin n, if j ∈ c.subItems then g j * yN j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjc : j ∈ c.subItems
      · simp [hjc, hsub j hjc]
      · simp [hjc, yN, lookupSub?_eq_none_of_notMem hjc]
    rw [heq, ← sum_subItems_eq_sum_ite c.subItems hc_nd (fun j ↦ g j * yN j)]
    refine Finset.sum_congr rfl fun idxC _ ↦ ?_
    simp [yN, lookupSub?_getElem c.subItems hc_nd idxC.1 idxC.isLt]
  have hyV_surr : IsSurrogateSol v.remCap wSubV yV := by
    refine ⟨fun idxV ↦ hyN_bounds _, ?_⟩
    change ∑ idxV : Fin v.subItems.length, (w v.subItems[idxV.1] : ℝ) * yV idxV ≤
      ∑ i : Fin m, (v.remCap i : ℝ)
    rw [hsum_lift (fun j ↦ (w j : ℝ))]
    have hagg := (surrogateSol_of_fracKnapsackSol hxFracC).2
    have hcap_r : ∑ i : Fin m, (c.remCap i : ℝ) ≤ ∑ i : Fin m, (v.remCap i : ℝ) := by
      exact_mod_cast hcap
    exact le_trans hagg hcap_r
  have hprof_eq : surrogateProfit pSubV yV = c.subUB := by
    change ∑ idxV : Fin v.subItems.length, (p v.subItems[idxV.1] : ℝ) * yV idxV = c.subUB
    rw [hsum_lift (fun j ↦ (p j : ℝ))]
    have hagg := surrogateProfit_sum_eq_knapsackProfit pSubC xFracC
    change surrogateProfit pSubC (fun idxC ↦ ∑ i : Fin m, xFracC idxC i) = c.subUB at hagg
    exact hagg
  have hopt := surrogateProfit_le_dantzigGreedySol hm v.remCap wSubV pSubV
    (subItems_sorted C w p incV excV) hyV_surr
  change surrogateProfit pSubV yV ≤ v.subUB at hopt
  linarith

/-- Monotonicity of `subUB` for a left-turn child. -/
theorem subUB_leftChild_le {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} (hv : ValidKnapNode C w p v) {jStar : Fin n}
    (_hj_sub : jStar ∈ v.subItems) (i₀ : Fin m) (_hfit : w jStar ≤ v.remCap i₀) :
    (mkKnapNode C w p ((jStar, i₀) :: v.inc) v.exc).subUB ≤ v.subUB := by
  have hrem_le : ∀ i : Fin m,
      (mkKnapNode C w p ((jStar, i₀) :: v.inc) v.exc).remCap i ≤
        (mkKnapNode C w p v.inc v.exc).remCap i := by
    intro i
    change C i - usedCap w ((jStar, i₀) :: v.inc) i ≤ C i - usedCap w v.inc i
    rw [usedCap]; split_ifs <;> omega
  rw [hv.1]
  refine mkKnapNode_subUB_le hm C w p ((jStar, i₀) :: v.inc) v.exc v.inc v.exc ?_
    (Finset.sum_le_sum fun i _ ↦ hrem_le i)
  intro j hj
  rw [mem_subItems_iff] at hj ⊢
  have hj_not_fix : j ∉ fixedItems v.inc := fun h ↦ hj.1 (by
    simp only [fixedItems, List.map_cons, List.toFinset_cons]
    exact Finset.mem_insert_of_mem h)
  obtain ⟨i, hi⟩ := hj.2.2
  exact ⟨hj_not_fix, hj.2.1, i, le_trans hi (hrem_le i)⟩

/-- Monotonicity of `subUB` for a right-turn child. -/
theorem subUB_rightChild_le {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} (hv : ValidKnapNode C w p v) (jStar : Fin n) :
    (mkKnapNode C w p v.inc (insert jStar v.exc)).subUB ≤ v.subUB := by
  have hrem_eq : ∀ i : Fin m,
      (mkKnapNode C w p v.inc (insert jStar v.exc)).remCap i =
        (mkKnapNode C w p v.inc v.exc).remCap i := fun _ ↦ rfl
  rw [hv.1]
  refine mkKnapNode_subUB_le hm C w p v.inc (insert jStar v.exc) v.inc v.exc ?_
    (Finset.sum_le_sum fun i _ ↦ (hrem_eq i).le)
  intro j hj
  rw [mem_subItems_iff] at hj ⊢
  obtain ⟨i, hi⟩ := hj.2.2
  exact ⟨hj.1, fun h ↦ hj.2.1 (Finset.mem_insert_of_mem h), i, le_trans hi (hrem_eq i).le⟩

end SubproblemNode

end Papers.arxiv_2504_15885
