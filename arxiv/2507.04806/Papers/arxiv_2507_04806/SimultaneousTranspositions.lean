module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Gennian Ge, "On the Maximum Size of
   Codes Under the Damerau-Levenshtein Metric", arXiv:2507.04806 (v1),
   https://arxiv.org/abs/2507.04806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04806.FrameworkAndRuns

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Transpositions and Lower Bound on $|\mathcal{T}_t'(\mathbf{x})|$

This module formalizes the simultaneous-transposition injectivity and sphere lower-bound results
from Subsection III.C (Lemma III.6 and Lemma III.7) of Zuo Ye and Gennian Ge, "On the Maximum Size
of Codes Under the Damerau-Levenshtein Metric" (`arXiv:2507.04806v1`), together with run-boundary
decomposition lemmas used for multi-deletion multi-transposition ball bounds, under standard
Lean axioms.

## Main declarations

- **Injectivity of simultaneous transpositions (Lemma III.6)**:
  `length_simulTranspose`, `simulTranspose_injOn`, `simulTranspose_ne_of_ne`,
  `simulTranspose_injOn_strict`, `simulTranspose_ne_of_ne_strict`, `card_simulTransSphere_eq`.
- **Run-list decomposition and run-boundary positions**:
  `IsRunList`, `isRunList_def`, `isRunList_runs`, `isRunList_take`, `isRunList_drop`,
  `runs_flatten_of_isRunList`, `run_length_pos`, `runs_getD_eq`, `runCount_flatten_take_runs`,
  `runCount_flatten_drop_runs`, `runStart`, `runStart_def`, `runStart_succ`, `runStart_le_of_le`,
  `runStart_le_length`, `runCount_le_length`.
- **Lower bound on $|\mathcal{T}_t'(\mathbf{x})|$ (Lemma III.7)**:
  `simulTransBinomSum`, `simulTransBinomSum_def`, `simulTransBinomSum_mono`,
  `choose_le_simulTransBinomSum`, `choose_pow_le_real`, `sublist_range_of_pairwise_lt`,
  `card_simulTransSphere_ge`, `card_simulTransSphere_le_card_transSphere`,
  `card_simulTransSphere_real_ge`.

## Source correspondence

- Subsection III.C (lines 485–513):
  - Lemma III.6 (`\label{lem_transdistinct}`, line 488): `simulTranspose_injOn`,
    `simulTranspose_ne_of_ne`, `simulTranspose_injOn_strict`, `simulTranspose_ne_of_ne_strict`.
  - Lemma III.7 (`\label{lem_lowerboundttransposition}`, line 498): `card_simulTransSphere_ge`,
    `card_simulTransSphere_le_card_transSphere`, `card_simulTransSphere_real_ge`.
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-! ### Section 1: Lemma III.6 — Distinctness of Simultaneous Transpositions -/

@[simp, grind =]
theorem length_simulTranspose {α : Type*} (x : List α) (ks : List ℕ) :
    (simulTranspose x ks).length = x.length := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih => exact (ih (transpose0 x k)).trans (length_transpose0 x k)

private theorem getElem_simulTranspose_of_notMem {α : Type*} (x : List α) (ks : List ℕ) {j : ℕ}
    (hj : j < x.length) (hnot : ∀ k ∈ ks, j ≠ k ∧ j ≠ k + 1) :
    (simulTranspose x ks)[j]'(by simp [hj]) = x[j] := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    have hk := hnot k List.mem_cons_self
    simp only [simulTranspose_def, List.foldl_cons] at ih ⊢
    rw [ih (transpose0 x k) (by simp [hj])
      fun k' hk' ↦ hnot k' (List.mem_cons_of_mem k hk'),
      getElem_transpose0_of_ne x k hj hk.1 hk.2]

private theorem getElem_simulTranspose_of_mem_left {α : Type*} (x : List α) (ks : List ℕ)
    (hpw : ks.Pairwise (fun a b ↦ a + 2 ≤ b)) (hval : ∀ k ∈ ks, CanTranspose0 x k)
    {k : ℕ} (hk : k ∈ ks) :
    (simulTranspose x ks)[k]'(by have := (hval k hk).1; simp; omega) =
      x[k + 1]'(hval k hk).1 := by
  induction ks generalizing x with
  | nil => cases hk
  | cons k₀ ks ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hk₀_all, hpw'⟩
    have hlen_t : (transpose0 x k₀).length = x.length := length_transpose0 x k₀
    have hval' : ∀ j ∈ ks, CanTranspose0 (transpose0 x k₀) j := fun j hj ↦
      canTranspose0_transpose0_of_disjoint (Or.inl (hk₀_all j hj))
        (hval j (List.mem_cons_of_mem k₀ hj))
    simp only [simulTranspose_def, List.foldl_cons]
    rcases List.mem_cons.mp hk with (rfl | hk')
    · have hkt := (hval k List.mem_cons_self).1
      exact (getElem_simulTranspose_of_notMem (transpose0 x k) ks (by omega)
        fun j hj ↦ by have := hk₀_all j hj; omega).trans (getElem_transpose0_left x hkt)
    · have hk_lt := (hval k hk).1
      have := hk₀_all k hk'
      exact (ih (transpose0 x k₀) hpw' hval' hk').trans
        (getElem_transpose0_of_ne x k₀ (by omega) (by omega) (by omega))

private theorem mem_of_simulTranspose_eq_aux {α : Type*} {x : List α} {ks ls : List ℕ}
    (hpw_k : ks.Pairwise (fun a b ↦ a + 2 ≤ b)) (hval_k : ∀ k ∈ ks, CanTranspose0 x k)
    (hEq : simulTranspose x ks = simulTranspose x ls)
    {k : ℕ} (ih : ∀ m < k, m ∈ ks ↔ m ∈ ls) (hk : k ∈ ks) : k ∈ ls := by
  by_contra hnot_kl
  have hk_val := hval_k k hk
  have hk_len : k < x.length := by have := hk_val.1; omega
  have hneq_k : (simulTranspose x ks)[k]'(by simp [hk_len]) ≠ x[k]'hk_len := by
    rw [getElem_simulTranspose_of_mem_left x ks hpw_k hval_k hk]
    exact hk_val.2.symm
  have hneq_kl : (simulTranspose x ls)[k]'(by simp [hk_len]) ≠ x[k]'hk_len := fun hsame ↦
    hneq_k (by simp only [hEq]; exact hsame)
  have hex_l : ¬∀ l ∈ ls, k ≠ l ∧ k ≠ l + 1 :=
    fun hall ↦ hneq_kl (getElem_simulTranspose_of_notMem x ls hk_len hall)
  push Not at hex_l
  rcases hex_l with ⟨l, hl, hrel⟩
  have hkl1 : k = l + 1 :=
    if hkl : k = l then False.elim (hnot_kl (hkl ▸ hl)) else hrel hkl
  have hl_ks : l ∈ ks := (ih l (by omega)).mpr hl
  have hgap := List.pairwise_iff_getElem.mp hpw_k
  rcases List.getElem_of_mem hl_ks with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem hk with ⟨j, hj, rfl⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := hgap i j hi hj hij; omega
  · omega
  · have := hgap j i hj hi hji; omega

private theorem eq_of_pairwise_lt_of_mem_iff :
    ∀ {ks ls : List ℕ}, ks.Pairwise (· < ·) → ls.Pairwise (· < ·) →
      (∀ a, a ∈ ks ↔ a ∈ ls) → ks = ls
  | [], [], _, _, _ => rfl
  | [], l :: _, _, _, hmem => by cases (hmem l).mpr List.mem_cons_self
  | k :: _, [], _, _, hmem => by cases (hmem k).mp List.mem_cons_self
  | k :: ks, l :: ls, hpw_k, hpw_l, hmem => by
    rcases List.pairwise_cons.mp hpw_k with ⟨hk_lt, hpw_k'⟩
    rcases List.pairwise_cons.mp hpw_l with ⟨hl_lt, hpw_l'⟩
    have hkl : k = l := by
      rcases List.mem_cons.mp ((hmem k).mp List.mem_cons_self) with (rfl | hk_ls)
      · rfl
      · rcases List.mem_cons.mp ((hmem l).mpr List.mem_cons_self) with (rfl | hl_ks)
        · rfl
        · have := hl_lt k hk_ls; have := hk_lt l hl_ks; omega
    subst hkl
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff hpw_k' hpw_l' fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · rcases List.mem_cons.mp ((hmem a).mp (List.mem_cons_of_mem k ha)) with (rfl | ha_ls)
      · exact False.elim (Nat.lt_irrefl a (hk_lt a ha))
      · exact ha_ls
    · rcases List.mem_cons.mp ((hmem a).mpr (List.mem_cons_of_mem k ha)) with (rfl | ha_ks)
      · exact False.elim (Nat.lt_irrefl a (hl_lt a ha))
      · exact ha_ks

/-- Lemma III.6 (`\label{lem_transdistinct}`, non-overlapping simultaneous transpositions):
if `ks` and `ls` are valid lists of non-overlapping active transposition positions
(`a + 2 ≤ b`) and `simulTranspose x ks = simulTranspose x ls`, then `ks = ls`. -/
theorem simulTranspose_injOn {α : Type*} {x : List α} {ks ls : List ℕ}
    (hpw_k : ks.Pairwise (fun a b ↦ a + 2 ≤ b)) (hval_k : ∀ k ∈ ks, CanTranspose0 x k)
    (hpw_l : ls.Pairwise (fun a b ↦ a + 2 ≤ b)) (hval_l : ∀ l ∈ ls, CanTranspose0 x l)
    (hEq : simulTranspose x ks = simulTranspose x ls) : ks = ls := by
  have hmem : ∀ k, k ∈ ks ↔ k ∈ ls := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      exact ⟨mem_of_simulTranspose_eq_aux hpw_k hval_k hEq ih,
        mem_of_simulTranspose_eq_aux hpw_l hval_l hEq.symm fun m hm ↦ (ih m hm).symm⟩
  exact eq_of_pairwise_lt_of_mem_iff (hpw_k.imp fun h ↦ by omega)
    (hpw_l.imp fun h ↦ by omega) hmem

/-- Lemma III.6 (`\label{lem_transdistinct}`): distinct valid non-overlapping simultaneous
transposition lists yield distinct sequences $T_{k_1,\ldots,k_t}(\mathbf{x}) \ne
T_{l_1,\ldots,l_t}(\mathbf{x})$. -/
theorem simulTranspose_ne_of_ne {α : Type*} {x : List α} {ks ls : List ℕ}
    (hpw_k : ks.Pairwise (fun a b ↦ a + 2 ≤ b)) (hval_k : ∀ k ∈ ks, CanTranspose0 x k)
    (hpw_l : ls.Pairwise (fun a b ↦ a + 2 ≤ b)) (hval_l : ∀ l ∈ ls, CanTranspose0 x l)
    (hne : ks ≠ ls) : simulTranspose x ks ≠ simulTranspose x ls :=
  fun hEq ↦ hne (simulTranspose_injOn hpw_k hval_k hpw_l hval_l hEq)

/-- Lemma III.6 (`\label{lem_transdistinct}`, strict-gap version $k_{i+1} - k_i > 2$):
injectivity of `simulTranspose x` on strictly separated (`a + 2 < b`) index lists. -/
theorem simulTranspose_injOn_strict {α : Type*} {x : List α} {ks ls : List ℕ}
    (hpw_k : ks.Pairwise (fun a b ↦ a + 2 < b)) (hval_k : ∀ k ∈ ks, CanTranspose0 x k)
    (hpw_l : ls.Pairwise (fun a b ↦ a + 2 < b)) (hval_l : ∀ l ∈ ls, CanTranspose0 x l)
    (hEq : simulTranspose x ks = simulTranspose x ls) : ks = ls :=
  simulTranspose_injOn (hpw_k.imp fun h ↦ Nat.le_of_lt h) hval_k
    (hpw_l.imp fun h ↦ Nat.le_of_lt h) hval_l hEq

/-- Lemma III.6 (`\label{lem_transdistinct}`, strict-gap version $k_{i+1} - k_i > 2$):
distinct valid strictly-separated simultaneous transposition lists produce distinct words. -/
theorem simulTranspose_ne_of_ne_strict {α : Type*} {x : List α} {ks ls : List ℕ}
    (hpw_k : ks.Pairwise (fun a b ↦ a + 2 < b)) (hval_k : ∀ k ∈ ks, CanTranspose0 x k)
    (hpw_l : ls.Pairwise (fun a b ↦ a + 2 < b)) (hval_l : ∀ l ∈ ls, CanTranspose0 x l)
    (hne : ks ≠ ls) : simulTranspose x ks ≠ simulTranspose x ls :=
  fun hEq ↦ hne (simulTranspose_injOn_strict hpw_k hval_k hpw_l hval_l hEq)

/-- Exact cardinality of `simulTransSphere t x` as the number of valid non-overlapping
$t$-element index sublists of `List.range (x.length - 1)`. -/
theorem card_simulTransSphere_eq {α : Type*} [DecidableEq α] (t : ℕ) (x : List α) :
    #(simulTransSphere t x) =
      ((List.range (x.length - 1)).sublists.filter (fun ks ↦
        ks.length = t ∧ ks.Pairwise (fun a b ↦ a + 2 ≤ b) ∧
          ∀ k ∈ ks, CanTranspose0 x k)).length := by
  let L := (List.range (x.length - 1)).sublists.filter (fun ks ↦
    ks.length = t ∧ ks.Pairwise (fun a b ↦ a + 2 ≤ b) ∧ ∀ k ∈ ks, CanTranspose0 x k)
  have hnodup_map : (L.map (simulTranspose x)).Nodup := by
    refine (List.Nodup.filter _ (List.nodup_sublists.mpr List.nodup_range)).map_on
      fun ks hks ls hls hEq ↦ ?_
    simp only [L, List.mem_filter, decide_eq_true_eq] at hks hls
    exact simulTranspose_injOn hks.2.2.1 hks.2.2.2 hls.2.2.1 hls.2.2.2 hEq
  rw [simulTransSphere_def, List.toFinset_card_of_nodup hnodup_map, List.length_map]

/-! ### Section 2: Run Decomposition and Odd-Run Boundary Positions -/

/-- A list of blocks `L` is a canonical run decomposition if every block is non-empty and constant,
and adjacent blocks have distinct leading symbols. -/
def IsRunList {α : Type*} (L : List (List α)) : Prop :=
  (∀ r ∈ L, r ≠ [] ∧ ∀ a ∈ r, ∀ b ∈ r, a = b) ∧
    ∀ i (hi : i + 1 < L.length), L[i].head? ≠ L[i + 1].head?

/-- Definitional unfolding of `IsRunList`. -/
theorem isRunList_def {α : Type*} (L : List (List α)) :
    IsRunList L ↔
      (∀ r ∈ L, r ≠ [] ∧ ∀ a ∈ r, ∀ b ∈ r, a = b) ∧
        ∀ i (hi : i + 1 < L.length), L[i].head? ≠ L[i + 1].head? := Iff.rfl

/-- `runs x` is a canonical run decomposition for every word `x`. -/
theorem isRunList_runs {α : Type*} [DecidableEq α] (x : List α) : IsRunList (runs x) := by
  induction x using List.twoStepInduction with
  | nil => simp [IsRunList, runs_def]
  | singleton a => simp [IsRunList]
  | cons_cons a b t _ ih =>
    rcases ih b with ⟨ih_blocks, ih_adj⟩
    rcases List.exists_cons_of_ne_nil (by simp : runs (b :: t) ≠ []) with ⟨r₀, rs, hrs⟩
    rcases ih_blocks r₀ (hrs ▸ List.mem_cons_self) with ⟨hr₀_ne, hr₀_const⟩
    have hflat : (r₀ :: rs).flatten = b :: t := by rw [← hrs, flatten_runs]
    have hr₀_head : r₀.head? = some b := by
      cases r₀ with
      | nil => exact False.elim (hr₀_ne rfl)
      | cons c cs =>
        simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
        rw [List.head?_cons, hflat.1]
    rw [runs_cons_cons]
    split_ifs with hab
    · subst hab
      rw [hrs]
      refine ⟨fun r hr ↦ ?_, fun i hi ↦ ?_⟩
      · rcases List.mem_cons.mp hr with (rfl | hrs_mem)
        · refine ⟨by simp, fun u hu v hv ↦ ?_⟩
          rcases List.mem_cons.mp hu with (rfl | hu') <;>
            rcases List.mem_cons.mp hv with (rfl | hv')
          · rfl
          · exact hr₀_const _ (List.mem_of_head? hr₀_head) v hv'
          · exact hr₀_const u hu' _ (List.mem_of_head? hr₀_head)
          · exact hr₀_const u hu' v hv'
        · exact ih_blocks r (hrs ▸ List.mem_cons_of_mem r₀ hrs_mem)
      · have hlen_eq : (r₀ :: rs).length = (runs (a :: t)).length := congrArg List.length hrs.symm
        cases i with
        | zero =>
          simpa [hrs, hr₀_head] using
            ih_adj 0 (by simp only [List.length_cons] at hi hlen_eq ⊢; omega)
        | succ m =>
          simpa [hrs] using
            ih_adj (m + 1) (by simp only [List.length_cons] at hi hlen_eq ⊢; omega)
    · refine ⟨fun r hr ↦ ?_, fun i hi ↦ ?_⟩
      · rcases List.mem_cons.mp hr with (rfl | hr')
        · exact ⟨by simp, fun _ hu _ hv ↦ by
            simp only [List.mem_singleton] at hu hv
            rw [hu, hv]⟩
        · exact ih_blocks r hr'
      · cases i with
        | zero =>
          have hrs_len : 0 < (runs (b :: t)).length := by simp [hrs]
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.head?_cons]
          have h0 : (runs (b :: t))[0]'hrs_len = r₀ := by simp [hrs]
          rw [h0, hr₀_head]
          exact fun hEq ↦ hab (Option.some.inj hEq)
        | succ m => exact ih_adj m (by simp at hi; omega)

/-- Taking a prefix of a run decomposition preserves `IsRunList`. -/
theorem isRunList_take {α : Type*} {L : List (List α)} (hL : IsRunList L) (k : ℕ) :
    IsRunList (L.take k) := by
  refine ⟨fun r hr ↦ hL.1 r (List.mem_of_mem_take hr), fun i hi ↦ ?_⟩
  simp only [List.length_take, Nat.lt_min] at hi
  rw [List.getElem_take, List.getElem_take]
  exact hL.2 i hi.2

/-- Dropping a prefix of a run decomposition preserves `IsRunList`. -/
theorem isRunList_drop {α : Type*} {L : List (List α)} (hL : IsRunList L) (k : ℕ) :
    IsRunList (L.drop k) := by
  refine ⟨fun r hr ↦ hL.1 r (List.mem_of_mem_drop hr), fun i hi ↦ ?_⟩
  simp only [List.length_drop] at hi
  simp only [List.getElem_drop]
  simpa [Nat.add_assoc] using hL.2 (k + i) (by omega)

/-- `runs` is left inverse to `List.flatten` on any canonical run decomposition `L`. -/
theorem runs_flatten_of_isRunList {α : Type*} [DecidableEq α] :
    ∀ {L : List (List α)}, IsRunList L → runs L.flatten = L
  | [], _ => rfl
  | [r], hL => by
    rcases hL.1 r List.mem_cons_self with ⟨hr_ne, hr_const⟩
    induction r with
    | nil => exact False.elim (hr_ne rfl)
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b t' =>
        have hab := hr_const a List.mem_cons_self b (List.mem_cons_of_mem a List.mem_cons_self)
        subst hab
        have hsub : IsRunList [a :: t'] := by
          refine ⟨fun w hw ↦ ?_, fun _ hi ↦ by simp at hi⟩
          rcases List.mem_cons.mp hw with (rfl | h_nil)
          · exact ⟨by simp, fun x hx y hy ↦
              hr_const x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
          · cases h_nil
        have hrec := ih hsub (fun h ↦ by cases h) (fun x hx y hy ↦
          hr_const x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hrec ⊢
        rw [runs_cons_cons]
        simp only [↓reduceIte, hrec]
  | r₁ :: r₂ :: rs, hL => by
    rcases hL.1 r₁ List.mem_cons_self with ⟨hr₁_ne, hr₁_const⟩
    rcases hL.1 r₂ (List.mem_cons_of_mem r₁ List.mem_cons_self) with ⟨hr₂_ne, _⟩
    have hadj0 : r₁.head? ≠ r₂.head? := hL.2 0 (by simp)
    have hrec := runs_flatten_of_isRunList (by simpa using isRunList_drop hL 1)
    cases r₁ with
    | nil => exact False.elim (hr₁_ne rfl)
    | cons a t₁ =>
      cases t₁ with
      | nil =>
        cases r₂ with
        | nil => exact False.elim (hr₂_ne rfl)
        | cons b t₂ =>
          have hab : a ≠ b := fun h ↦ hadj0 (by simp [h])
          simp only [List.flatten_cons, List.cons_append, List.nil_append] at hrec ⊢
          rw [runs_cons_cons]
          simp only [hab, ↓reduceIte, hrec]
      | cons a' t₁ =>
        have haa' :=
          hr₁_const a List.mem_cons_self a' (List.mem_cons_of_mem a List.mem_cons_self)
        subst haa'
        have hsub1 : IsRunList ((a :: t₁) :: r₂ :: rs) := by
          refine ⟨fun u hu ↦ ?_, fun i hi ↦ ?_⟩
          · rcases List.mem_cons.mp hu with (rfl | hu')
            · exact ⟨by simp, fun x hx y hy ↦
                hr₁_const x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
            · exact hL.1 u (List.mem_cons_of_mem (a :: a :: t₁) hu')
          · cases i with
            | zero => exact hadj0
            | succ i => exact hL.2 (i + 1) (by simp at hi ⊢; omega)
        have hrec1 := runs_flatten_of_isRunList hsub1
        simp only [List.flatten_cons, List.cons_append] at hrec1 ⊢
        rw [runs_cons_cons]
        simp only [↓reduceIte, hrec1]

/-- Every run of `x` has strictly positive length. -/
theorem run_length_pos {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk : k < runCount x) : 0 < ((runs x)[k]'hk).length :=
  List.length_pos_of_ne_nil ((isRunList_runs x).1 _ (List.getElem_mem hk)).1

/-- `(runs x).getD k []` coincides with `(runs x)[k]` for `k < runCount x`. -/
theorem runs_getD_eq {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk : k < runCount x) : (runs x).getD k [] = (runs x)[k]'hk := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- Taking the first `k` runs of `x` yields a word with `min k (runCount x)` runs. -/
theorem runCount_flatten_take_runs {α : Type*} [DecidableEq α] (x : List α) (k : ℕ) :
    runCount ((runs x).take k).flatten = min k (runCount x) := by
  simp [runCount_def, runs_flatten_of_isRunList (isRunList_take (isRunList_runs x) k)]

/-- Dropping the first `k` runs of `x` yields a word with `runCount x - k` runs. -/
theorem runCount_flatten_drop_runs {α : Type*} [DecidableEq α] (x : List α) (k : ℕ) :
    runCount ((runs x).drop k).flatten = runCount x - k := by
  simp [runCount_def, runs_flatten_of_isRunList (isRunList_drop (isRunList_runs x) k)]

private theorem list_head?_eq_some_getElem_zero {α : Type*} :
    ∀ (r : List α) (hpos : 0 < r.length), r.head? = some (r[0]'hpos)
  | [], hpos => by simp at hpos
  | _ :: _, _ => rfl

private theorem getElem_zero_eq_of_head?_eq {α : Type*} {r₁ r₂ : List α}
    {h₁ : 0 < r₁.length} {h₂ : 0 < r₂.length} (h : r₁[0]'h₁ = r₂[0]'h₂) :
    r₁.head? = r₂.head? := by
  rw [list_head?_eq_some_getElem_zero r₁ h₁, list_head?_eq_some_getElem_zero r₂ h₂, h]

/-- The 0-indexed starting position `l₁ + ... + l_k` of the `k`-th run in `x`. -/
def runStart {α : Type*} [DecidableEq α] (x : List α) (k : ℕ) : ℕ :=
  ((runs x).take k).flatten.length

/-- Definitional unfolding of `runStart`. -/
theorem runStart_def {α : Type*} [DecidableEq α] (x : List α) (k : ℕ) :
    runStart x k = ((runs x).take k).flatten.length := rfl

/-- Step relation `runStart x (k + 1) = runStart x k + |(runs x)[k]|`. -/
theorem runStart_succ {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk : k < runCount x) : runStart x (k + 1) = runStart x k + ((runs x)[k]'hk).length := by
  rw [runStart_def, runStart_def, List.take_add_one, List.getElem?_eq_getElem hk,
    Option.toList_some, List.flatten_append, List.length_append, List.flatten_singleton]

/-- Monotonicity of `runStart x` in the run index. -/
theorem runStart_le_of_le {α : Type*} [DecidableEq α] (x : List α) {i j : ℕ}
    (hij : i ≤ j) : runStart x i ≤ runStart x j :=
  (List.Sublist.flatten (List.take_sublist_take_left hij)).length_le

private theorem runStart_add_two_le {α : Type*} [DecidableEq α] (x : List α) {i j : ℕ}
    (hij : i + 2 ≤ j) (hj : j ≤ runCount x) : runStart x i + 2 ≤ runStart x j := by
  have hi_lt : i < runCount x := by omega
  have hi1_lt : i + 1 < runCount x := by omega
  have := run_length_pos x hi_lt
  have := run_length_pos x hi1_lt
  have hs1 := runStart_succ x hi_lt
  have hs2 := runStart_succ x hi1_lt
  rw [show i + 1 + 1 = i + 2 by omega] at hs2
  have := runStart_le_of_le x hij
  omega

private theorem pred_runStart_add_two_le {α : Type*} [DecidableEq α] (x : List α) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a + 2 ≤ b) (hb : b ≤ runCount x) :
    (runStart x a - 1) + 2 ≤ runStart x b - 1 := by
  have ha1 : a - 1 < runCount x := by omega
  have h1 := runStart_add_two_le x hab hb
  have h2 := runStart_succ x ha1
  have := run_length_pos x ha1
  rw [show a - 1 + 1 = a by omega] at h2
  omega

/-- Every run starting index is at most `x.length`. -/
theorem runStart_le_length {α : Type*} [DecidableEq α] (x : List α) (k : ℕ) :
    runStart x k ≤ x.length := by
  calc
    ((runs x).take k).flatten.length ≤ (runs x).flatten.length :=
      (List.Sublist.flatten (List.take_sublist k (runs x))).length_le
    _ = x.length := by rw [flatten_runs]

/-- The number of runs of `x` is at most `x.length`. -/
theorem runCount_le_length {α : Type*} [DecidableEq α] (x : List α) :
    runCount x ≤ x.length := by
  have hk_le : ∀ k ≤ runCount x, k ≤ runStart x k := fun k hk ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk_lt : k < runCount x := by omega
      have := runStart_succ x hk_lt
      have := run_length_pos x hk_lt
      have := ih (by omega)
      omega
  exact (hk_le (runCount x) le_rfl).trans (runStart_le_length x (runCount x))

private theorem runStart_lt_length {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk : k < runCount x) : runStart x k < x.length := by
  have := runStart_succ x hk
  have := run_length_pos x hk
  have := runStart_le_length x (k + 1)
  omega

private theorem runStart_pred_lt_length {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk0 : 0 < k) (hk : k ≤ runCount x) : runStart x k - 1 < x.length := by
  have hk1 : k - 1 < runCount x := by omega
  have hs := runStart_succ x hk1
  rw [show k - 1 + 1 = k by omega] at hs
  have := run_length_pos x hk1
  have := runStart_le_length x k
  omega

private theorem getElem_runStart_eq {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk : k < runCount x) :
    x[runStart x k]'(runStart_lt_length x hk) = ((runs x)[k]'hk)[0]'(run_length_pos x hk) := by
  have hsplit : x = ((runs x).take k).flatten ++ ((runs x)[k]'hk ++
      ((runs x).drop (k + 1)).flatten) := by
    have h1 : runs x = (runs x).take k ++ (runs x)[k]'hk :: (runs x).drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k (runs x), List.drop_eq_getElem_cons hk]
    conv_lhs => rw [← flatten_runs x, h1]; simp
  have hpos := run_length_pos x hk
  calc
    x[runStart x k]'(runStart_lt_length x hk)
      = (((runs x).take k).flatten ++ ((runs x)[k]'hk ++ ((runs x).drop (k + 1)).flatten))[
          ((runs x).take k).flatten.length]'(by rw [← hsplit]; exact runStart_lt_length x hk) := by
          simp only [← hsplit, runStart]
    _ = ((runs x)[k]'hk ++ ((runs x).drop (k + 1)).flatten)[0]'(by simp [hpos]) := by
          rw [List.getElem_append_right le_rfl]; simp
    _ = ((runs x)[k]'hk)[0]'hpos := List.getElem_append_left hpos

private theorem getElem_pred_runStart_eq {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk0 : 0 < k) (hk : k ≤ runCount x) :
    x[runStart x k - 1]'(runStart_pred_lt_length x hk0 hk) =
      ((runs x)[k - 1]'(by change k ≤ (runs x).length at hk; omega))[0]'(
        run_length_pos x (show k - 1 < runCount x by omega)) := by
  have hk1 : k - 1 < runCount x := by omega
  have hk_eq : k - 1 + 1 = k := by omega
  have hsplit : x = ((runs x).take (k - 1)).flatten ++ ((runs x)[k - 1]'hk1 ++
      ((runs x).drop k).flatten) := by
    have h1 : runs x = (runs x).take (k - 1) ++ (runs x)[k - 1]'hk1 :: (runs x).drop k := by
      conv_lhs =>
        rw [← List.take_append_drop (k - 1) (runs x), List.drop_eq_getElem_cons hk1, hk_eq]
    conv_lhs => rw [← flatten_runs x, h1]; simp
  have hs := runStart_succ x hk1
  rw [hk_eq] at hs
  have hpos := run_length_pos x hk1
  have hidx : runStart x k - 1 - runStart x (k - 1) = ((runs x)[k - 1]'hk1).length - 1 := by omega
  calc
    x[runStart x k - 1]'(runStart_pred_lt_length x hk0 hk)
      = (((runs x).take (k - 1)).flatten ++
          ((runs x)[k - 1]'hk1 ++ ((runs x).drop k).flatten))[runStart x k - 1]'(by
          rw [← hsplit]; exact runStart_pred_lt_length x hk0 hk) := by simp only [← hsplit]
    _ = ((runs x)[k - 1]'hk1 ++ ((runs x).drop k).flatten)[
          runStart x k - 1 - runStart x (k - 1)]'(by simp only [List.length_append]; omega) := by
          rw [List.getElem_append_right (by change runStart x (k - 1) ≤ runStart x k - 1; omega)]
          rfl
    _ = ((runs x)[k - 1]'hk1)[((runs x)[k - 1]'hk1).length - 1]'(by omega) := by
          simp only [hidx]; exact List.getElem_append_left (by omega)
    _ = ((runs x)[k - 1]'hk1)[0]'hpos :=
          ((isRunList_runs x).1 _ (List.getElem_mem hk1)).2 _ (List.getElem_mem (by omega)) _
            (List.getElem_mem hpos)

private theorem canTranspose0_pred_runStart {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk0 : 0 < k) (hk : k < runCount x) : CanTranspose0 x (runStart x k - 1) := by
  have hk1 : k - 1 < runCount x := by omega
  have hk_eq : k - 1 + 1 = k := by omega
  have hk1' : k - 1 + 1 < runCount x := hk_eq.symm ▸ hk
  have hs := runStart_succ x hk1
  rw [hk_eq] at hs
  have := run_length_pos x hk1
  refine ⟨by have := runStart_lt_length x hk; omega, ?_⟩
  rw [getElem_pred_runStart_eq x hk0 (Nat.le_of_lt hk)]
  simp only [show runStart x k - 1 + 1 = runStart x k by omega, getElem_runStart_eq x hk]
  intro hEq
  exact (isRunList_runs x).2 (k - 1) hk1' (getElem_zero_eq_of_head?_eq
    (h₁ := run_length_pos x hk1) (h₂ := run_length_pos x hk1')
    (hEq.trans (by simp only [hk_eq]; rfl)))

private def oddRightPos {α : Type*} [DecidableEq α] (x : List α) (m : ℕ) : ℕ :=
  runStart x (2 * m + 1) - 1

private def oddLeftPos {α : Type*} [DecidableEq α] (x : List α) (m : ℕ) : ℕ :=
  runStart x (2 * m) - 1

private theorem canTranspose0_oddRightPos {α : Type*} [DecidableEq α] (x : List α) {m : ℕ}
    (hm : m < runCount x / 2) : CanTranspose0 x (oddRightPos x m) :=
  canTranspose0_pred_runStart x (by omega) (by omega)

private theorem canTranspose0_oddLeftPos {α : Type*} [DecidableEq α] (x : List α) {m : ℕ}
    (hm0 : 1 ≤ m) (hm : m < runCount x / 2) : CanTranspose0 x (oddLeftPos x m) :=
  canTranspose0_pred_runStart x (by omega) (by omega)

private theorem oddRightPos_add_two_le {α : Type*} [DecidableEq α] (x : List α) {m₁ m₂ : ℕ}
    (hlt : m₁ < m₂) (hm₂ : m₂ < runCount x / 2) : oddRightPos x m₁ + 2 ≤ oddRightPos x m₂ :=
  pred_runStart_add_two_le x (by omega) (by omega) (by omega)

private theorem oddLeftPos_add_two_le {α : Type*} [DecidableEq α] (x : List α) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂) (hm₂ : m₂ < runCount x / 2) :
    oddLeftPos x m₁ + 2 ≤ oddLeftPos x m₂ :=
  pred_runStart_add_two_le x (by omega) (by omega) (by omega)

private theorem oddRightPos_add_two_le_oddLeftPos {α : Type*} [DecidableEq α] (x : List α)
    {m₁ m₂ : ℕ} (hgap : m₁ + 2 ≤ m₂) (hm₂ : m₂ < runCount x / 2) :
    oddRightPos x m₁ + 2 ≤ oddLeftPos x m₂ :=
  pred_runStart_add_two_le x (by omega) (by omega) (by omega)

private theorem oddLeftPos_add_two_le_oddRightPos {α : Type*} [DecidableEq α] (x : List α)
    {m₁ m₂ : ℕ} (hm₂ : 1 ≤ m₂) (hlt : m₂ < m₁) (hm₁ : m₁ < runCount x / 2) :
    oddLeftPos x m₂ + 2 ≤ oddRightPos x m₁ :=
  pred_runStart_add_two_le x (by omega) (by omega) (by omega)

private theorem oddRightPos_ne_oddLeftPos {α : Type*} [DecidableEq α] (x : List α)
    {m₁ m₂ : ℕ} (hm₁ : m₁ < runCount x / 2) (hm₂0 : 1 ≤ m₂) (hm₂ : m₂ < runCount x / 2) :
    oddRightPos x m₁ ≠ oddLeftPos x m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · unfold oddRightPos oddLeftPos
    have h2m₁ : 2 * m₁ < runCount x := by omega
    have h2m₂ : 2 * m₂ - 1 < runCount x := by omega
    have := runStart_le_of_le x (i := 2 * m₁ + 1) (j := 2 * m₂ - 1) (by omega)
    have h2 := runStart_succ x h2m₂
    have := runStart_succ x h2m₁
    have := run_length_pos x h2m₁
    have := run_length_pos x h2m₂
    rw [show 2 * m₂ - 1 + 1 = 2 * m₂ by omega] at h2
    omega
  · unfold oddRightPos oddLeftPos
    have h2m₁ : 2 * m₁ < runCount x := by omega
    have h2m₁' : 2 * m₁ - 1 < runCount x := by omega
    have := runStart_succ x h2m₁
    have h3 := runStart_succ x h2m₁'
    have := run_length_pos x h2m₁
    have := run_length_pos x h2m₁'
    rw [show 2 * m₁ - 1 + 1 = 2 * m₁ by omega] at h3
    omega
  · have := oddLeftPos_add_two_le_oddRightPos x hm₂0 hgt hm₁
    omega

/-! ### Section 3: Lemma III.7 — Lower Bound on $|\mathcal{T}_t'(\mathbf{x})|$ -/

/-- The binomial sum $\sum_{i=0}^{t} \binom{m}{i}\binom{m - 2i - 1}{t - i}$ appearing in
Lemma III.7 and Theorem III.3. -/
def simulTransBinomSum (m t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (t + 1), Nat.choose m i * Nat.choose (m - 2 * i - 1) (t - i)

/-- Definitional unfolding of `simulTransBinomSum`. -/
theorem simulTransBinomSum_def (m t : ℕ) :
    simulTransBinomSum m t =
      ∑ i ∈ Finset.range (t + 1), Nat.choose m i * Nat.choose (m - 2 * i - 1) (t - i) := rfl

/-- Monotonicity of `simulTransBinomSum` in its first argument `m`. -/
theorem simulTransBinomSum_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (t : ℕ) :
    simulTransBinomSum m₁ t ≤ simulTransBinomSum m₂ t :=
  Finset.sum_le_sum fun i _ ↦
    Nat.mul_le_mul (Nat.choose_le_choose i hm) (Nat.choose_le_choose (t - i) (by omega))

/-- The $i = t$ summand $\binom{m}{t}$ bounds `simulTransBinomSum m t` from below. -/
theorem choose_le_simulTransBinomSum (m t : ℕ) :
    Nat.choose m t ≤ simulTransBinomSum m t := by
  calc
    Nat.choose m t = Nat.choose m t * Nat.choose (m - 2 * t - 1) (t - t) := by simp
    _ ≤ simulTransBinomSum m t :=
      Finset.single_le_sum (f := fun i ↦ Nat.choose m i * Nat.choose (m - 2 * i - 1) (t - i))
        (fun i _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self t))

/-- Standard binomial lower bound $(m/k)^k \le \binom{m}{k}$ for $1 \le k \le m$. -/
theorem choose_pow_le_real {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((m : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose m k : ℝ) := by
  have hnat : m ^ k ≤ k ^ k * Nat.choose m k := by
    have hfact : k.factorial * m ^ k ≤ k.factorial * (k ^ k * Nat.choose m k) := by
      have hprod1 : k.factorial * m ^ k = ∏ j ∈ Finset.range k, ((k - j) * m) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        congr 1
        have hrefl := Finset.prod_range_reflect (fun j ↦ j + 1) k
        rw [Finset.prod_range_add_one_eq_factorial] at hrefl
        rw [← hrefl]
        exact Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega
      have hprod2 : k ^ k * m.descFactorial k = ∏ j ∈ Finset.range k, (k * (m - j)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          Nat.descFactorial_eq_prod_range]
      have hdesc : k.factorial * (k ^ k * m.choose k) = k ^ k * m.descFactorial k := by
        rw [Nat.mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      rw [hprod1, hdesc, hprod2]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      have hjlt := Finset.mem_range.mp hj
      have hkj : k * j ≤ j * m := by rw [Nat.mul_comm j m]; exact Nat.mul_le_mul_right j hkm
      calc
        (k - j) * m = k * m - j * m := Nat.sub_mul k j m
        _ ≤ k * m - k * j := Nat.sub_le_sub_left hkj (k * m)
        _ = k * (m - j) := (Nat.mul_sub k m j).symm
    exact Nat.le_of_mul_le_mul_left hfact (Nat.factorial_pos k)
  have hreal : (m : ℝ) ^ k ≤ (k : ℝ) ^ k * (Nat.choose m k : ℝ) := by exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  rw [div_pow, div_le_iff₀ hk_pos]
  linarith

private theorem pairwise_lt_map_sub_one {l : List ℕ} (hl : l.Pairwise (· < ·))
    (h1 : ∀ a ∈ l, 1 ≤ a) : (l.map (· - 1)).Pairwise (· < ·) := by
  induction hl with
  | nil => exact List.Pairwise.nil
  | @cons x xs hx _ ih =>
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, ih fun a ha ↦ h1 a (List.mem_cons_of_mem x ha)⟩
    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    exact Nat.sub_lt_sub_right (h1 x List.mem_cons_self) (hx z hz)

private theorem shift_sublist_range_succ {N : ℕ} {l : List ℕ}
    (hpos : ∀ a ∈ l, 1 ≤ a ∧ a < N + 1)
    (hrec : (l.map (· - 1)) <+ List.range N) : l <+ (List.range N).map (· + 1) := by
  have hmap := hrec.map (· + 1)
  have heq : (l.map (· - 1)).map (· + 1) = l := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun a ha ↦ by have := (hpos a ha).1; dsimp; omega
  rwa [heq] at hmap

/-- Any strictly increasing list of natural numbers bounded by `N` is a sublist of
`List.range N`. -/
theorem sublist_range_of_pairwise_lt :
    ∀ {N : ℕ} {ks : List ℕ}, ks.Pairwise (· < ·) → (∀ k ∈ ks, k < N) → ks <+ List.range N
  | _, [], _, _ => List.nil_sublist _
  | 0, k :: _, _, hlt => by have := hlt k List.mem_cons_self; omega
  | N + 1, k :: ks, hpw, hlt => by
    rcases List.pairwise_cons.mp hpw with ⟨hk_lt, hpw'⟩
    cases k with
    | zero =>
      have hpos : ∀ b ∈ ks, 1 ≤ b ∧ b < N + 1 := fun b hb ↦
        ⟨by have := hk_lt b hb; omega, hlt b (List.mem_cons_of_mem 0 hb)⟩
      have hrec := sublist_range_of_pairwise_lt (N := N) (ks := ks.map (· - 1))
        (pairwise_lt_map_sub_one hpw' fun b hb ↦ (hpos b hb).1) fun b hb ↦ by
          rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
          have := hpos a ha
          omega
      rw [List.range_succ_eq_map]
      exact (shift_sublist_range_succ hpos hrec).cons_cons 0
    | succ k =>
      have hkN' : k + 1 < N + 1 := hlt (k + 1) List.mem_cons_self
      have hpos : ∀ a ∈ (k + 1) :: ks, 1 ≤ a ∧ a < N + 1 := fun a ha ↦ by
        rcases List.mem_cons.mp ha with (rfl | ha')
        · exact ⟨by omega, hkN'⟩
        · have := hk_lt a ha'; have := hlt a (List.mem_cons_of_mem (k + 1) ha'); omega
      have hrec := sublist_range_of_pairwise_lt (N := N) (ks := ((k + 1) :: ks).map (· - 1))
        (pairwise_lt_map_sub_one hpw fun a ha ↦ (hpos a ha).1) fun b hb ↦ by
          rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
          have := hpos a ha
          omega
      rw [List.range_succ_eq_map]
      exact (shift_sublist_range_succ hpos hrec).trans (List.sublist_cons_self _ _)

private theorem sort_pairwise_gap_of_finset {P : Finset ℕ}
    (hgap : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ < p₂ → p₁ + 2 ≤ p₂) :
    (P.sort (· ≤ ·)).Pairwise (fun a b ↦ a + 2 ≤ b) := by
  have hnodup : (P.sort (· ≤ ·)).Nodup := Finset.sort_nodup P (· ≤ ·)
  have hsorted : (P.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort P (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hsorted ⊢
  intro i j hi hj hij
  have hle := hsorted i j hi hj hij
  have hne : (P.sort (· ≤ ·))[i] ≠ (P.sort (· ≤ ·))[j] :=
    hnodup.getElem_inj_iff.not.mpr (by omega)
  exact hgap _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)) _
    ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)) (by omega)

private theorem simulTranspose_sort_mem_simulTransSphere {α : Type*} [DecidableEq α]
    (x : List α) (P : Finset ℕ)
    (hgap : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ < p₂ → p₁ + 2 ≤ p₂)
    (hval : ∀ p ∈ P, CanTranspose0 x p) :
    simulTranspose x (P.sort (· ≤ ·)) ∈ simulTransSphere (#P) x := by
  let ks := P.sort (· ≤ ·)
  have hpw_gap := sort_pairwise_gap_of_finset hgap
  have hval_ks : ∀ k ∈ ks, CanTranspose0 x k :=
    fun k hk ↦ hval k ((Finset.mem_sort (· ≤ ·)).mp hk)
  have hsub : ks <+ List.range (x.length - 1) :=
    sublist_range_of_pairwise_lt (hpw_gap.imp fun h ↦ by omega) fun k hk ↦ by
      have := (hval_ks k hk).1; omega
  simp only [simulTransSphere_def, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨ks, ⟨List.mem_sublists.mpr hsub, Finset.length_sort (· ≤ ·), hpw_gap, hval_ks⟩, rfl⟩

private theorem simulTranspose_sort_injOn {α : Type*} {x : List α} {P₁ P₂ : Finset ℕ}
    (hgap₁ : ∀ p₁ ∈ P₁, ∀ p₂ ∈ P₁, p₁ < p₂ → p₁ + 2 ≤ p₂)
    (hval₁ : ∀ p ∈ P₁, CanTranspose0 x p)
    (hgap₂ : ∀ p₁ ∈ P₂, ∀ p₂ ∈ P₂, p₁ < p₂ → p₁ + 2 ≤ p₂)
    (hval₂ : ∀ p ∈ P₂, CanTranspose0 x p)
    (hEq : simulTranspose x (P₁.sort (· ≤ ·)) = simulTranspose x (P₂.sort (· ≤ ·))) :
    P₁ = P₂ := by
  have hks := simulTranspose_injOn (sort_pairwise_gap_of_finset hgap₁)
    (fun k hk ↦ hval₁ k ((Finset.mem_sort (· ≤ ·)).mp hk))
    (sort_pairwise_gap_of_finset hgap₂)
    (fun k hk ↦ hval₂ k ((Finset.mem_sort (· ≤ ·)).mp hk)) hEq
  ext a
  rw [← Finset.mem_sort (· ≤ ·), hks, Finset.mem_sort]

/-- Lemma III.7 (`\label{lem_lowerboundttransposition}`, binomial lower bound): for any word
$\mathbf{x}$ with $r \ge 2t + 1$ runs,
$|\mathcal{T}_t'(\mathbf{x})| \ge \sum_{i=0}^t \binom{\lfloor r/2 \rfloor}{i}
\binom{\lfloor r/2 \rfloor - 2i - 1}{t - i}$. -/
theorem card_simulTransSphere_ge {α : Type*} [DecidableEq α] (x : List α) {t : ℕ} :
    simulTransBinomSum (runCount x / 2) t ≤ #(simulTransSphere t x) := by
  let m₀ := runCount x / 2
  let forbid : Finset ℕ → Finset ℕ := fun A ↦ A ∪ A.image (· + 1) ∪ {0}
  let validPairs : ℕ → Finset (Finset ℕ × Finset ℕ) := fun i ↦
    ((Finset.range m₀).powersetCard i).biUnion fun A ↦
      (((Finset.range m₀) \ forbid A).powersetCard (t - i)).image fun B ↦ (A, B)
  let allTriples : Finset (ℕ × Finset ℕ × Finset ℕ) :=
    (Finset.range (t + 1)).biUnion fun i ↦ (validPairs i).image fun p ↦ (i, p)
  have hmem_triples : ∀ {i : ℕ} {A B : Finset ℕ}, (i, A, B) ∈ allTriples →
      i ≤ t ∧ A ∈ (Finset.range m₀).powersetCard i ∧
        B ∈ ((Finset.range m₀) \ forbid A).powersetCard (t - i) := by
    intro i A B hp
    simp only [allTriples, validPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq] at hp
    obtain ⟨i', hi', ⟨A', B'⟩, ⟨A'', hA, B'', hB, rfl, rfl⟩, rfl, rfl, rfl⟩ := hp
    exact ⟨Nat.lt_succ_iff.mp hi', hA, hB⟩
  have hB_props : ∀ {A B : Finset ℕ}, B ⊆ (Finset.range m₀) \ forbid A →
      ∀ b ∈ B, 1 ≤ b ∧ b < m₀ ∧ ∀ a ∈ A, b ≠ a ∧ b ≠ a + 1 := by
    intro A B hB_sub b hb
    have hb_mem := Finset.mem_sdiff.mp (hB_sub hb)
    have hb_not : b ∉ forbid A := hb_mem.2
    dsimp only [forbid] at hb_not
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or,
      not_exists, not_and] at hb_not
    refine ⟨by omega, Finset.mem_range.mp hb_mem.1,
      fun a ha ↦ ⟨fun h ↦ hb_not.1.1 (h ▸ ha), fun h ↦ hb_not.1.2 a ha h.symm⟩⟩
  have hcard_triples : simulTransBinomSum m₀ t ≤ #allTriples := by
    rw [simulTransBinomSum_def, Finset.card_biUnion]
    · refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_biUnion]
      · have hinner : ∀ A ∈ (Finset.range m₀).powersetCard i,
            Nat.choose (m₀ - 2 * i - 1) (t - i) ≤
              #((((Finset.range m₀) \ forbid A).powersetCard (t - i)).image fun B ↦ (A, B)) := by
          intro A hA
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
            Finset.card_powersetCard]
          rcases Finset.mem_powersetCard.mp hA with ⟨_, hA_card⟩
          have hforbid_le : #(forbid A) ≤ 2 * i + 1 := by
            dsimp only [forbid]
            have := Finset.card_union_le (A ∪ A.image (· + 1)) {0}
            have := Finset.card_union_le A (A.image (· + 1))
            have : #(A.image (· + 1)) ≤ #A := Finset.card_image_le
            simp only [Finset.card_singleton] at *
            omega
          have hdiff_ge : m₀ - 2 * i - 1 ≤ #((Finset.range m₀) \ forbid A) := by
            have := Finset.le_card_sdiff (forbid A) (Finset.range m₀)
            rw [Finset.card_range] at this
            omega
          exact Nat.choose_le_choose (t - i) hdiff_ge
        calc
          Nat.choose m₀ i * Nat.choose (m₀ - 2 * i - 1) (t - i)
            = ∑ _A ∈ (Finset.range m₀).powersetCard i, Nat.choose (m₀ - 2 * i - 1) (t - i) := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, smul_eq_mul]
          _ ≤ ∑ A ∈ (Finset.range m₀).powersetCard i,
                #((((Finset.range m₀) \ forbid A).powersetCard (t - i)).image fun B ↦ (A, B)) :=
                Finset.sum_le_sum hinner
      · intro A₁ _ A₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    · intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  let mkSet : ℕ × Finset ℕ × Finset ℕ → Finset ℕ := fun p ↦
    p.2.1.image (oddRightPos x) ∪ p.2.2.image (oddLeftPos x)
  let f : ℕ × Finset ℕ × Finset ℕ → List α := fun p ↦ simulTranspose x ((mkSet p).sort (· ≤ ·))
  have hvalid_set : ∀ p ∈ allTriples, #(mkSet p) = t ∧
      (∀ p₁ ∈ mkSet p, ∀ p₂ ∈ mkSet p, p₁ < p₂ → p₁ + 2 ≤ p₂) ∧
      (∀ q ∈ mkSet p, CanTranspose0 x q) := by
    rintro ⟨i, A, B⟩ hp
    rcases hmem_triples hp with ⟨hit, hA, hB⟩
    rcases Finset.mem_powersetCard.mp hA with ⟨hA_sub, hA_card⟩
    rcases Finset.mem_powersetCard.mp hB with ⟨hB_sub, hB_card⟩
    have hA_m₀ : ∀ a ∈ A, a < m₀ := fun a ha ↦ Finset.mem_range.mp (hA_sub ha)
    have hdisj : Disjoint (A.image (oddRightPos x)) (B.image (oddLeftPos x)) := by
      rw [Finset.disjoint_left]
      intro pos hposA hposB
      rcases Finset.mem_image.mp hposA with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hposB with ⟨b, hb, hEq⟩
      rcases hB_props hB_sub b hb with ⟨hb1, hb_lt, _⟩
      exact oddRightPos_ne_oddLeftPos x (hA_m₀ a ha) hb1 hb_lt hEq.symm
    have hR_inj : Set.InjOn (oddRightPos x) (A : Set ℕ) := fun a₁ ha₁ a₂ ha₂ hEq ↦ by
      rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
      · have := oddRightPos_add_two_le x hlt (hA_m₀ a₂ ha₂); omega
      · rfl
      · have := oddRightPos_add_two_le x hgt (hA_m₀ a₁ ha₁); omega
    have hL_inj : Set.InjOn (oddLeftPos x) (B : Set ℕ) := fun b₁ hb₁ b₂ hb₂ hEq ↦ by
      rcases hB_props hB_sub b₁ hb₁ with ⟨hb₁1, hb₁_lt, _⟩
      rcases hB_props hB_sub b₂ hb₂ with ⟨hb₂1, hb₂_lt, _⟩
      rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
      · have := oddLeftPos_add_two_le x hb₁1 hlt hb₂_lt; omega
      · rfl
      · have := oddLeftPos_add_two_le x hb₂1 hgt hb₁_lt; omega
    have hsep : ∀ {q₁ q₂}, q₁ ∈ mkSet (i, A, B) → q₂ ∈ mkSet (i, A, B) → q₁ ≠ q₂ →
        q₁ + 2 ≤ q₂ ∨ q₂ + 2 ≤ q₁ := by
      intro q₁ q₂ hq₁ hq₂ hne
      dsimp only [mkSet] at hq₁ hq₂
      have hAB : ∀ {a b}, a ∈ A → b ∈ B →
          oddRightPos x a + 2 ≤ oddLeftPos x b ∨ oddLeftPos x b + 2 ≤ oddRightPos x a := by
        intro a b ha hb
        rcases hB_props hB_sub b hb with ⟨hb1, hb_lt, hba⟩
        rcases hba a ha with ⟨hba1, hba2⟩
        by_cases hlt : b < a
        · exact Or.inr (oddLeftPos_add_two_le_oddRightPos x hb1 hlt (hA_m₀ a ha))
        · exact Or.inl
            (oddRightPos_add_two_le_oddLeftPos x (m₁ := a) (m₂ := b) (by omega) hb_lt)
      rcases Finset.mem_union.mp hq₁ with (hq₁A | hq₁B) <;>
        rcases Finset.mem_union.mp hq₂ with (hq₂A | hq₂B)
      · rcases Finset.mem_image.mp hq₁A with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hq₂A with ⟨a₂, ha₂, rfl⟩
        rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
        · exact Or.inl (oddRightPos_add_two_le x hlt (hA_m₀ a₂ ha₂))
        · exact False.elim (hne rfl)
        · exact Or.inr (oddRightPos_add_two_le x hgt (hA_m₀ a₁ ha₁))
      · rcases Finset.mem_image.mp hq₁A with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hq₂B with ⟨b, hb, rfl⟩
        exact hAB ha hb
      · rcases Finset.mem_image.mp hq₁B with ⟨b, hb, rfl⟩
        rcases Finset.mem_image.mp hq₂A with ⟨a, ha, rfl⟩
        exact (hAB ha hb).symm
      · rcases Finset.mem_image.mp hq₁B with ⟨b₁, hb₁, rfl⟩
        rcases Finset.mem_image.mp hq₂B with ⟨b₂, hb₂, rfl⟩
        rcases hB_props hB_sub b₁ hb₁ with ⟨hb₁1, hb₁_lt, _⟩
        rcases hB_props hB_sub b₂ hb₂ with ⟨hb₂1, hb₂_lt, _⟩
        rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
        · exact Or.inl (oddLeftPos_add_two_le x hb₁1 hlt hb₂_lt)
        · exact False.elim (hne rfl)
        · exact Or.inr (oddLeftPos_add_two_le x hb₂1 hgt hb₁_lt)
    refine ⟨?_, fun p₁ hp₁ p₂ hp₂ hlt ↦ by rcases hsep hp₁ hp₂ (by omega) with h | h <;> omega, ?_⟩
    · dsimp only [mkSet]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hR_inj,
        Finset.card_image_of_injOn hL_inj, hA_card, hB_card]
      omega
    · intro q hq
      dsimp only [mkSet] at hq
      rcases Finset.mem_union.mp hq with (hqA | hqB)
      · rcases Finset.mem_image.mp hqA with ⟨a, ha, rfl⟩
        exact canTranspose0_oddRightPos x (hA_m₀ a ha)
      · rcases Finset.mem_image.mp hqB with ⟨b, hb, rfl⟩
        rcases hB_props hB_sub b hb with ⟨hb1, hb_lt, _⟩
        exact canTranspose0_oddLeftPos x hb1 hb_lt
  have hsub_sets : ∀ {i₁ A₁ B₁ i₂ A₂ B₂}, (i₁, A₁, B₁) ∈ allTriples →
      (i₂, A₂, B₂) ∈ allTriples → mkSet (i₁, A₁, B₁) = mkSet (i₂, A₂, B₂) →
      A₁ ⊆ A₂ ∧ B₁ ⊆ B₂ := by
    intro i₁ A₁ B₁ i₂ A₂ B₂ hp₁ hp₂ hset
    rcases hmem_triples hp₁ with ⟨_, hA₁, hB₁⟩
    rcases hmem_triples hp₂ with ⟨_, hA₂, hB₂⟩
    rcases Finset.mem_powersetCard.mp hA₁ with ⟨hA₁_sub, _⟩
    rcases Finset.mem_powersetCard.mp hB₁ with ⟨hB₁_sub, _⟩
    rcases Finset.mem_powersetCard.mp hA₂ with ⟨hA₂_sub, _⟩
    rcases Finset.mem_powersetCard.mp hB₂ with ⟨hB₂_sub, _⟩
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have ha_m₀ : a < m₀ := Finset.mem_range.mp (hA₁_sub ha)
      have hpos : oddRightPos x a ∈ mkSet (i₂, A₂, B₂) := by
        rw [← hset]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
      rcases Finset.mem_union.mp hpos with (hposA | hposB)
      · rcases Finset.mem_image.mp hposA with ⟨a', ha', hEq_a⟩
        rcases lt_trichotomy a' a with hlt | rfl | hgt
        · have := oddRightPos_add_two_le x hlt ha_m₀; omega
        · exact ha'
        · have := oddRightPos_add_two_le x hgt (Finset.mem_range.mp (hA₂_sub ha')); omega
      · rcases Finset.mem_image.mp hposB with ⟨b', hb', hEq_b⟩
        rcases hB_props hB₂_sub b' hb' with ⟨hb'1, hb'_lt, _⟩
        exact False.elim (oddRightPos_ne_oddLeftPos x ha_m₀ hb'1 hb'_lt hEq_b.symm)
    · rcases hB_props hB₁_sub b hb with ⟨hb1, hb_lt, _⟩
      have hpos : oddLeftPos x b ∈ mkSet (i₂, A₂, B₂) := by
        rw [← hset]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)
      rcases Finset.mem_union.mp hpos with (hposA | hposB)
      · rcases Finset.mem_image.mp hposA with ⟨a', ha', hEq_a⟩
        exact False.elim (oddRightPos_ne_oddLeftPos x
          (Finset.mem_range.mp (hA₂_sub ha')) hb1 hb_lt hEq_a)
      · rcases Finset.mem_image.mp hposB with ⟨b', hb', hEq_b⟩
        rcases hB_props hB₂_sub b' hb' with ⟨hb'1, hb'_lt, _⟩
        rcases lt_trichotomy b' b with hlt | rfl | hgt
        · have := oddLeftPos_add_two_le x hb'1 hlt hb_lt; omega
        · exact hb'
        · have := oddLeftPos_add_two_le x hb1 hgt hb'_lt; omega
  have hf_inj : Set.InjOn f (allTriples : Set _) := by
    rintro ⟨i₁, A₁, B₁⟩ hp₁ ⟨i₂, A₂, B₂⟩ hp₂ hEq
    rcases hvalid_set (i₁, A₁, B₁) hp₁ with ⟨_, hgap₁, hval₁⟩
    rcases hvalid_set (i₂, A₂, B₂) hp₂ with ⟨_, hgap₂, hval₂⟩
    have hset : mkSet (i₁, A₁, B₁) = mkSet (i₂, A₂, B₂) :=
      simulTranspose_sort_injOn hgap₁ hval₁ hgap₂ hval₂ hEq
    have h12 := hsub_sets hp₁ hp₂ hset
    have h21 := hsub_sets hp₂ hp₁ hset.symm
    have hA_eq := Finset.Subset.antisymm h12.1 h21.1
    have hB_eq := Finset.Subset.antisymm h12.2 h21.2
    have hi_eq : i₁ = i₂ := by
      rw [← (Finset.mem_powersetCard.mp (hmem_triples hp₁).2.1).2,
        ← (Finset.mem_powersetCard.mp (hmem_triples hp₂).2.1).2, hA_eq]
    subst hi_eq hA_eq hB_eq
    rfl
  calc
    simulTransBinomSum (runCount x / 2) t ≤ #allTriples := hcard_triples
    _ = #(allTriples.image f) := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ #(simulTransSphere t x) := by
      refine Finset.card_le_card fun y hy ↦ ?_
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      rcases hvalid_set p hp with ⟨hcard_P, hgap, hval⟩
      simpa [hcard_P] using simulTranspose_sort_mem_simulTransSphere x (mkSet p) hgap hval

/-- The $t$-simultaneous transposition sphere is a subset of the $t$-transposition sphere, so
$|\mathcal{T}_t'(\mathbf{x})| \le |\mathcal{T}_t(\mathbf{x})|$. -/
theorem card_simulTransSphere_le_card_transSphere {α : Type*} [DecidableEq α]
    (t : ℕ) (x : List α) : #(simulTransSphere t x) ≤ #(transSphere t x) :=
  Finset.card_le_card (simulTransSphere_subset_transSphere t x)

/-- Lemma III.7 (`\label{lem_lowerboundttransposition}`, real lower bound): for $t \ge 1$ and
$r \ge 2t + 1$, $|\mathcal{T}_t'(\mathbf{x})| \ge \left(\frac{r - 1}{2t}\right)^t$. -/
theorem card_simulTransSphere_real_ge {α : Type*} [DecidableEq α] (x : List α) {t : ℕ}
    (ht : 1 ≤ t) (hr : 2 * t + 1 ≤ runCount x) :
    (((runCount x : ℝ) - 1) / (2 * (t : ℝ))) ^ t ≤ (#(simulTransSphere t x) : ℝ) := by
  have h1_real : (Nat.choose (runCount x / 2) t : ℝ) ≤ (#(simulTransSphere t x) : ℝ) := by
    exact_mod_cast (choose_le_simulTransBinomSum (runCount x / 2) t).trans
      (card_simulTransSphere_ge x)
  have h2_real : (((runCount x / 2 : ℕ) : ℝ) / (t : ℝ)) ^ t ≤
      (Nat.choose (runCount x / 2) t : ℝ) := choose_pow_le_real ht (by omega)
  have hdiv : ((runCount x : ℝ) - 1) / (2 * (t : ℝ)) ≤ ((runCount x / 2 : ℕ) : ℝ) / (t : ℝ) := by
    have hnat_r : (runCount x : ℝ) ≤ 2 * ((runCount x / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show runCount x ≤ 2 * (runCount x / 2) + 1 by omega)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) ht_pos]
    nlinarith
  have hnonneg : 0 ≤ ((runCount x : ℝ) - 1) / (2 * (t : ℝ)) := by
    have : (1 : ℝ) ≤ (runCount x : ℝ) := by exact_mod_cast (show 1 ≤ runCount x by omega)
    exact div_nonneg (by linarith) (by positivity)
  exact (pow_le_pow_left₀ hnonneg hdiv t).trans (h2_real.trans h1_real)

end Papers.arxiv_2507_04806
