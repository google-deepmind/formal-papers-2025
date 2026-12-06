module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.Plancherel
public import Mathlib.Logic.Relation
public import Papers.arxiv_2507_22386.IdealsAndAvoidance
public import TauCeti.Combinatorics.Young.LongestSubsequence
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.RowInsertion
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

/-!
# Schensted's Decreasing-Subsequence Theorem and Simultaneous Pattern Avoidance

This module develops Knuth equivalence, row-wise tableau transposition, and Schensted's
longest-decreasing-subsequence theorem to prove the simultaneous pattern-avoidance enumeration
formula (`thm.num-avoid2`) from Section 2.9.3 of Darij Grinberg, *Rook sums in the symmetric group
algebra* (`arXiv:2507.22386`).

## Main declarations

* **Knuth equivalence and insertion-tableau invariance**: `KnuthStep`, `KnuthRel`,
  `knuthRel_reverse`, `rowWordRows`, `knuthRel_append_rowBump`,
  `knuthRel_self_rowWordRows_robinsonSchensted`, `rowInsert_knuthStep`,
  `robinsonSchensted_fst_eq_of_knuthRel`.
* **Tableau transpose and reversal**: `transposeRows`, `length_transposeRows`,
  `length_headD_transposeRows`, `foldl_rowInsert_reverse_rowWordRows_eq_transposeRows`,
  `robinsonSchensted_reverse_fst`.
* **Longest decreasing subsequences and `thm.num-avoid2`**:
  `exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst`,
  `mem_avInc_iff_rowLen_le`, `mem_avDec_iff_colLen_le`, `card_avDec_inter_avInc`,
  `card_avInc_inter_avDec`.

## Source correspondence

* `rooksn.tex`:
  - Section 2.9.3 (`lines 6180–6229`): `thm.num-avoid2` (`card_avInc_inter_avDec`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22386

open scoped List

section KnuthEquivalence

/-- Elementary Knuth transformations on words over a linearly ordered alphabet. -/
inductive KnuthStep {α : Type*} [LinearOrder α] : List α → List α → Prop
  | swap1 {p q : List α} {x y z : α} : x < y → y < z →
      KnuthStep (p ++ [x, z, y] ++ q) (p ++ [z, x, y] ++ q)
  | swap2 {p q : List α} {x y z : α} : x < y → y < z →
      KnuthStep (p ++ [y, x, z] ++ q) (p ++ [y, z, x] ++ q)

/-- Knuth equivalence on words, generated as the equivalence closure of `KnuthStep`. -/
def KnuthRel {α : Type*} [LinearOrder α] : List α → List α → Prop := Relation.EqvGen KnuthStep

/-- Unfolding characterization of `KnuthRel`. -/
theorem knuthRel_def {α : Type*} [LinearOrder α] {u v : List α} :
    KnuthRel u v ↔ Relation.EqvGen KnuthStep u v := Iff.rfl

/-- `KnuthRel` is reflexive. -/
theorem knuthRel_refl {α : Type*} [LinearOrder α] (u : List α) : KnuthRel u u :=
  Relation.EqvGen.refl u

/-- `KnuthRel` is symmetric. -/
theorem knuthRel_symm {α : Type*} [LinearOrder α] {u v : List α} (h : KnuthRel u v) :
    KnuthRel v u := Relation.EqvGen.symm u v h

/-- `KnuthRel` is transitive. -/
theorem knuthRel_trans {α : Type*} [LinearOrder α] {u v w : List α}
    (huv : KnuthRel u v) (hvw : KnuthRel v w) : KnuthRel u w :=
  Relation.EqvGen.trans u v w huv hvw

/-- An elementary `KnuthStep` induces a `KnuthRel`. -/
theorem knuthRel_of_step {α : Type*} [LinearOrder α] {u v : List α} (h : KnuthStep u v) :
    KnuthRel u v := Relation.EqvGen.rel u v h

private lemma knuthStep_perm {α : Type*} [LinearOrder α] {u v : List α} (h : KnuthStep u v) :
    u.Perm v := by
  cases h with
  | @swap1 p q x y z _ _ =>
    simpa [List.append_assoc] using (((List.Perm.swap x z [y]).symm).append_right q).append_left p
  | @swap2 p q x y z _ _ =>
    simpa [List.append_assoc] using
      ((((List.Perm.swap x z []).symm).cons y).append_right q).append_left p

private lemma knuthRel_perm {α : Type*} [LinearOrder α] {u v : List α} (h : KnuthRel u v) :
    u.Perm v := by
  induction h with
  | rel _ _ h => exact knuthStep_perm h
  | refl _ => exact List.Perm.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma knuthStep_append_left {α : Type*} [LinearOrder α] (r : List α) {u v : List α}
    (h : KnuthStep u v) : KnuthStep (r ++ u) (r ++ v) := by
  cases h with
  | @swap1 p q x y z h₁ h₂ =>
    simpa [List.append_assoc] using KnuthStep.swap1 (p := r ++ p) (q := q) h₁ h₂
  | @swap2 p q x y z h₁ h₂ =>
    simpa [List.append_assoc] using KnuthStep.swap2 (p := r ++ p) (q := q) h₁ h₂

private lemma knuthStep_append_right {α : Type*} [LinearOrder α] {u v : List α}
    (h : KnuthStep u v) (r : List α) : KnuthStep (u ++ r) (v ++ r) := by
  cases h with
  | @swap1 p q x y z h₁ h₂ =>
    simpa [List.append_assoc] using KnuthStep.swap1 (p := p) (q := q ++ r) h₁ h₂
  | @swap2 p q x y z h₁ h₂ =>
    simpa [List.append_assoc] using KnuthStep.swap2 (p := p) (q := q ++ r) h₁ h₂

/-- Left congruence of `KnuthRel` under list concatenation. -/
theorem knuthRel_append_left {α : Type*} [LinearOrder α] (r : List α) {u v : List α}
    (h : KnuthRel u v) : KnuthRel (r ++ u) (r ++ v) := by
  induction h with
  | rel _ _ h => exact knuthRel_of_step (knuthStep_append_left r h)
  | refl _ => exact knuthRel_refl _
  | symm _ _ _ ih => exact knuthRel_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact knuthRel_trans ih₁ ih₂

/-- Right congruence of `KnuthRel` under list concatenation. -/
theorem knuthRel_append_right {α : Type*} [LinearOrder α] {u v : List α}
    (h : KnuthRel u v) (r : List α) : KnuthRel (u ++ r) (v ++ r) := by
  induction h with
  | rel _ _ h => exact knuthRel_of_step (knuthStep_append_right h r)
  | refl _ => exact knuthRel_refl _
  | symm _ _ _ ih => exact knuthRel_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact knuthRel_trans ih₁ ih₂

/-- Prepending a letter preserves `KnuthRel`. -/
theorem knuthRel_cons {α : Type*} [LinearOrder α] (a : α) {u v : List α} (h : KnuthRel u v) :
    KnuthRel (a :: u) (a :: v) := by simpa using knuthRel_append_left [a] h

/-- Reversing words preserves `KnuthRel`, exchanging `swap1` and `swap2`. -/
theorem knuthRel_reverse {α : Type*} [LinearOrder α] {u v : List α} (h : KnuthRel u v) :
    KnuthRel u.reverse v.reverse := by
  induction h with
  | rel _ _ h =>
    cases h with
    | @swap1 p q x y z h₁ h₂ =>
      simpa [List.reverse_append, List.append_assoc] using knuthRel_symm
        (knuthRel_of_step (KnuthStep.swap2 (p := q.reverse) (q := p.reverse) h₁ h₂))
    | @swap2 p q x y z h₁ h₂ =>
      simpa [List.reverse_append, List.append_assoc] using knuthRel_symm
        (knuthRel_of_step (KnuthStep.swap1 (p := q.reverse) (q := p.reverse) h₁ h₂))
  | refl _ => exact knuthRel_refl _
  | symm _ _ _ ih => exact knuthRel_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact knuthRel_trans ih₁ ih₂

/-- Row reading word of a row-listed tableau (rows read bottom to top, left to right). -/
@[expose]
def rowWordRows {α : Type*} (T : List (List α)) : List α := T.reverse.flatten

/-- Defining equation for `rowWordRows`. -/
theorem rowWordRows_def {α : Type*} (T : List (List α)) :
    rowWordRows T = T.reverse.flatten := rfl

@[simp] theorem rowWordRows_nil {α : Type*} : rowWordRows ([] : List (List α)) = [] := rfl

@[simp] theorem rowWordRows_cons {α : Type*} (row : List α) (rows : List (List α)) :
    rowWordRows (row :: rows) = rowWordRows rows ++ row := by simp [rowWordRows]

private lemma knuthRel_cons_append_singleton_of_lt {α : Type*} [LinearOrder α]
    {x y : α} (after : List α) (hsort : (y :: after).SortedLT)
    (hlt : ∀ z ∈ y :: after, x < z) : KnuthRel (y :: after ++ [x]) ([y, x] ++ after) := by
  induction after generalizing y with
  | nil => exact knuthRel_refl _
  | cons a as ih =>
    have hsort' := (List.sortedLT_cons.mp hsort).2
    have hya := (List.sortedLT_cons.mp hsort).1 a List.mem_cons_self
    have ih' := knuthRel_cons y (ih hsort' fun z hz ↦ hlt z (List.mem_cons_of_mem _ hz))
    exact knuthRel_trans ih' (knuthRel_symm (knuthRel_of_step
      (KnuthStep.swap2 (p := []) (q := as) (hlt y List.mem_cons_self) hya)))

private lemma knuthRel_append_cons_of_lt {α : Type*} [LinearOrder α]
    (before : List α) {x y : α} (hsort : (before ++ [x]).SortedLT)
    (hlt : ∀ z ∈ before ++ [x], z < y) : KnuthRel (before ++ [y, x]) (y :: before ++ [x]) := by
  induction before using List.reverseRecOn generalizing x with
  | nil => exact knuthRel_refl _
  | append_singleton bs b ih =>
    have hb_sort := (List.sortedLT_append.mp hsort).1
    have hbx := (List.sortedLT_append.mp hsort).2.2 b (by simp) x (by simp)
    have hstep : KnuthRel ((bs ++ [b]) ++ [y, x]) ((bs ++ [y, b]) ++ [x]) := by
      simpa [List.append_assoc] using
        knuthRel_of_step (KnuthStep.swap1 (p := bs) (q := []) hbx (hlt x (by simp)))
    have ih' := knuthRel_append_right
      (ih hb_sort fun z hz ↦ hlt z (List.mem_append_left [x] hz)) [x]
    exact knuthRel_trans hstep (by simpa [List.append_assoc] using ih')

/-- Appending a letter `x` to a strictly increasing row `row` not containing `x` is Knuth
equivalent to prefixing the bumped letter (if any) to the updated row. -/
theorem knuthRel_append_rowBump {α : Type*} [LinearOrder α] {row : List α}
    (hrow : row.SortedLT) {x : α} (hx : x ∉ row) :
    KnuthRel (row ++ [x]) ((TauCeti.rowBump x row).2.toList ++ (TauCeti.rowBump x row).1) := by
  cases hb : (TauCeti.rowBump x row).2 with
  | none =>
    rw [TauCeti.rowBump_of_forall_le x row ((TauCeti.rowBump_snd_eq_none_iff x row).mp hb)]
    simpa using knuthRel_refl (row ++ [x])
  | some y =>
    obtain ⟨before, after, rfl, hout, hle, hxy⟩ :=
      (TauCeti.rowBump_eq_some_iff x y _ (TauCeti.rowBump x _).1).mp (Prod.ext rfl hb)
    rw [hout]; have hrow_pw := List.sortedLT_iff_pairwise.mp hrow
    have hafter_sort : (y :: after).SortedLT :=
      List.sortedLT_iff_pairwise.mpr (List.pairwise_append.mp hrow_pw).2.1
    have hlt_before : ∀ z ∈ before, z < x := fun z hz ↦
      lt_of_le_of_ne (hle z hz) fun h ↦ hx (by simp [h ▸ hz])
    have hbx_sort : (before ++ [x]).SortedLT := by
      rw [List.sortedLT_append]
      exact ⟨List.sortedLT_iff_pairwise.mpr (List.pairwise_append.mp hrow_pw).1,
        List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ _),
        fun z hz _ hm ↦ (List.mem_singleton.mp hm) ▸ hlt_before z hz⟩
    have h1 := knuthRel_append_left before (knuthRel_cons_append_singleton_of_lt after
      hafter_sort fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxy
        · exact hxy.trans ((List.sortedLT_cons.mp hafter_sort).1 z hz'))
    have h2 := knuthRel_append_right (knuthRel_append_cons_of_lt before hbx_sort fun z hz ↦ by
      rcases List.mem_append.mp hz with hz' | hz'
      · exact (hlt_before z hz').trans hxy
      · exact (List.mem_singleton.mp hz') ▸ hxy) after
    simpa [List.append_assoc] using knuthRel_trans h1 (by simpa [List.append_assoc] using h2)

private lemma knuthRel_rowWordRows_append_singleton_rowInsert {α : Type*} [LinearOrder α]
    (T : List (List α)) (hT : T.IsTableauRows) (hnodup : T.flatten.Nodup)
    {x : α} (hx : x ∉ T.flatten) :
    KnuthRel (rowWordRows T ++ [x]) (rowWordRows (TauCeti.rowInsert x T)) := by
  induction T generalizing x with
  | nil =>
    simp only [rowWordRows_nil, List.nil_append, TauCeti.rowInsert_nil, rowWordRows_cons]
    exact knuthRel_refl _
  | cons row rows ih =>
    have hflat : (row :: rows).flatten = row ++ rows.flatten := rfl
    rw [hflat, List.nodup_append] at hnodup
    have hrow_lt : row.SortedLT :=
      (hT.sortedLE row List.mem_cons_self).sortedLT_of_nodup hnodup.1
    have hx_row : x ∉ row := fun h ↦ hx (List.mem_flatten.mpr ⟨row, List.mem_cons_self, h⟩)
    have hstep1 :=
      knuthRel_append_left (rowWordRows rows) (knuthRel_append_rowBump hrow_lt hx_row)
    cases hb : (TauCeti.rowBump x row).2 with
    | none =>
      rw [TauCeti.rowInsert_cons_of_eq_none rows hb, rowWordRows_cons]
      simpa [rowWordRows_cons, hb, List.append_assoc] using hstep1
    | some y =>
      have hy_rows : y ∉ rows.flatten :=
        fun h ↦ hnodup.2.2 y (TauCeti.mem_of_rowBump_snd_eq_some hb) y h rfl
      have hstep2 := knuthRel_append_right (ih hT.tail hnodup.2.1 hy_rows)
        (TauCeti.rowBump x row).1
      rw [TauCeti.rowInsert_cons_of_eq_some rows hb, rowWordRows_cons]
      have hstep1' : KnuthRel (rowWordRows rows ++ row ++ [x])
          (rowWordRows rows ++ y :: (TauCeti.rowBump x row).1) := by
        simpa [hb, List.append_assoc] using hstep1
      exact knuthRel_trans hstep1' (by simpa [rowWordRows_cons, List.append_assoc] using hstep2)

/-- A word without repeated letters is Knuth equivalent to the row reading word of its
Robinson–Schensted insertion tableau. -/
theorem knuthRel_self_rowWordRows_robinsonSchensted {α : Type*} [LinearOrder α]
    (w : List α) (hw : w.Nodup) :
    KnuthRel w (rowWordRows (TauCeti.robinsonSchensted w).1) := by
  induction w using List.reverseRecOn with
  | nil => simpa using knuthRel_refl ([] : List α)
  | append_singleton w x ih =>
    rw [List.nodup_append] at hw
    have hx : x ∉ w := fun h ↦ hw.2.2 x h x (List.mem_singleton_self x) rfl
    have hperm := TauCeti.flatten_robinsonSchensted_fst_perm w
    have hstep := knuthRel_rowWordRows_append_singleton_rowInsert _
      (TauCeti.isTableauRows_robinsonSchensted_fst w)
      (hperm.nodup_iff.mpr hw.1) fun h ↦ hx (hperm.subset h)
    rw [TauCeti.robinsonSchensted_append_singleton]
    exact knuthRel_trans (knuthRel_append_right (ih hw.1) [x]) hstep

private def rowBumpWord {α : Type*} [LinearOrder α] : List α → List α → List α × List α
  | [], row => (row, [])
  | x :: xs, row =>
    let r := TauCeti.rowBump x row
    let res := rowBumpWord xs r.1
    (res.1, r.2.toList ++ res.2)

private lemma length_rowBumpWord_snd_le {α : Type*} [LinearOrder α] (xs row : List α) :
    (rowBumpWord xs row).2.length ≤ xs.length := by
  induction xs generalizing row with
  | nil => simp [rowBumpWord]
  | cons x xs ih =>
    simp only [rowBumpWord, List.length_append, List.length_cons]
    have hopt : (TauCeti.rowBump x row).2.toList.length ≤ 1 := by
      cases (TauCeti.rowBump x row).2 <;> simp
    have ih' := ih (TauCeti.rowBump x row).1; omega

private lemma foldl_rowInsert_cons_eq {α : Type*} [LinearOrder α]
    (xs : List α) (row : List α) (rows : List (List α)) :
    xs.foldl (fun T x ↦ TauCeti.rowInsert x T) (row :: rows) =
      (rowBumpWord xs row).1 ::
        (rowBumpWord xs row).2.foldl (fun T y ↦ TauCeti.rowInsert y T) rows := by
  induction xs generalizing row rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, rowBumpWord]
    cases hb : (TauCeti.rowBump x row).2 with
    | none => rw [TauCeti.rowInsert_cons_of_eq_none rows hb, ih]; simp
    | some y => rw [TauCeti.rowInsert_cons_of_eq_some rows hb, ih]; simp

private lemma rowBumpWord_append_left {α : Type*} [LinearOrder α]
    (xs A rest : List α) (h : ∀ a ∈ A, ∀ x ∈ xs, a ≤ x) :
    rowBumpWord xs (A ++ rest) = (A ++ (rowBumpWord xs rest).1, (rowBumpWord xs rest).2) := by
  induction xs generalizing rest with
  | nil => simp [rowBumpWord]
  | cons x xs ih =>
    simp only [rowBumpWord,
      TauCeti.rowBump_append x A rest (fun a ha ↦ h a ha x List.mem_cons_self)]
    rw [ih (TauCeti.rowBump x rest).1 fun a ha y hy ↦ h a ha y (List.mem_cons_of_mem _ hy)]

private lemma rowBumpWord_perm {α : Type*} [LinearOrder α] (xs row : List α) :
    ((rowBumpWord xs row).1 ++ (rowBumpWord xs row).2).Perm (xs ++ row) := by
  induction xs generalizing row with
  | nil => simp [rowBumpWord]
  | cons x xs ih =>
    simp only [rowBumpWord]
    have hc1 : ((rowBumpWord xs (TauCeti.rowBump x row).1).1 ++
        ((TauCeti.rowBump x row).2.toList ++ (rowBumpWord xs (TauCeti.rowBump x row).1).2)).Perm
        (((rowBumpWord xs (TauCeti.rowBump x row).1).1 ++
          (rowBumpWord xs (TauCeti.rowBump x row).1).2) ++ (TauCeti.rowBump x row).2.toList) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := (TauCeti.rowBump x row).2.toList)
          (l₂ := (rowBumpWord xs (TauCeti.rowBump x row).1).2)).append_left _
    have hc2 : (xs ++ (TauCeti.rowBump x row).1 ++ (TauCeti.rowBump x row).2.toList).Perm
        (xs ++ (x :: row)) := by
      simpa [List.append_assoc] using (TauCeti.rowBump_perm x row).append_left xs
    exact hc1.trans (((ih (TauCeti.rowBump x row).1).append_right _).trans
      (hc2.trans (by simp [List.cons_append])))

private lemma mem_takeWhile_pred {α : Type*} {p : α → Bool} {l : List α} {a : α}
    (ha : a ∈ l.takeWhile p) : p a = true := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.takeWhile_cons] at ha
    by_cases hx : p x
    · simp only [hx, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact hx
      · exact ih ha'
    · simp [hx] at ha

private lemma lt_of_mem_dropWhile_lt {α : Type*} [LinearOrder α] {t : α} {l : List α}
    (hl : l.SortedLT) (ht : t ∉ l) {b : α}
    (hb : b ∈ l.dropWhile (fun a ↦ decide (a < t))) : t < b := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    rw [List.sortedLT_cons] at hl
    by_cases hat : a < t
    · simp only [List.dropWhile_cons, hat, decide_true] at hb
      exact ih hl.2 (fun h ↦ ht (List.mem_cons_of_mem _ h)) hb
    · simp only [List.dropWhile_cons, hat, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons] at hb
      have hta' : t < a := lt_of_le_of_ne (not_lt.mp hat) fun h ↦ ht (h ▸ List.mem_cons_self)
      rcases hb with rfl | hbl
      · exact hta'
      · exact hta'.trans (hl.1 b hbl)

private lemma sortedLT_sublist {α : Type*} [Preorder α] {s l : List α}
    (hsub : s <+ l) (hl : l.SortedLT) : s.SortedLT :=
  List.sortedLT_iff_pairwise.mpr ((List.sortedLT_iff_pairwise.mp hl).sublist hsub)

private lemma split_sortedLT_three {α : Type*} [LinearOrder α] {row : List α}
    (hrow : row.SortedLT) {x y z : α} (hx : x ∉ row) (hy : y ∉ row) (hz : z ∉ row) :
    ∃ A B C D : List α, row = A ++ (B ++ (C ++ D)) ∧ C.SortedLT ∧ D.SortedLT ∧
      (∀ a ∈ A, a < x) ∧ (∀ b ∈ B, x < b ∧ b < y) ∧
      (∀ c ∈ C, y < c ∧ c < z) ∧ (∀ d ∈ D, z < d) := by
  let A := row.takeWhile (fun a ↦ decide (a < x))
  let r₁ := row.dropWhile (fun a ↦ decide (a < x))
  have hr₁_eq : A ++ r₁ = row := List.takeWhile_append_dropWhile
  have hr₁_sort : r₁.SortedLT := sortedLT_sublist (List.dropWhile_sublist _) hrow
  let B := r₁.takeWhile (fun a ↦ decide (a < y))
  let r₂ := r₁.dropWhile (fun a ↦ decide (a < y))
  have hr₂_eq : B ++ r₂ = r₁ := List.takeWhile_append_dropWhile
  have hr₂_sort : r₂.SortedLT := sortedLT_sublist (List.dropWhile_sublist _) hr₁_sort
  let C := r₂.takeWhile (fun a ↦ decide (a < z))
  let D := r₂.dropWhile (fun a ↦ decide (a < z))
  have hr₃_eq : C ++ D = r₂ := List.takeWhile_append_dropWhile
  refine ⟨A, B, C, D, by rw [← hr₁_eq, ← hr₂_eq, ← hr₃_eq],
    sortedLT_sublist (List.takeWhile_sublist _) hr₂_sort,
    sortedLT_sublist (List.dropWhile_sublist _) hr₂_sort,
    fun a ha ↦ by simpa using mem_takeWhile_pred ha,
    fun b hb ↦ ?_, fun c hc ↦ ?_, fun d hd ↦ ?_⟩
  · have hb1 : b ∈ r₁ := hr₂_eq ▸ List.mem_append_left _ hb
    exact ⟨lt_of_mem_dropWhile_lt hrow hx hb1, by simpa using mem_takeWhile_pred hb⟩
  · have hc2 : c ∈ r₂ := hr₃_eq ▸ List.mem_append_left _ hc
    exact ⟨lt_of_mem_dropWhile_lt hr₁_sort
      (fun h ↦ hy (hr₁_eq ▸ List.mem_append_right _ h)) hc2,
      by simpa using mem_takeWhile_pred hc⟩
  · exact lt_of_mem_dropWhile_lt hr₂_sort
      (fun h ↦ hz (hr₁_eq ▸ List.mem_append_right _ (hr₂_eq ▸ List.mem_append_right _ h))) hd

private lemma rowBump_split_lt {α : Type*} [LinearOrder α] {w : α} (before after : List α)
    (hb : ∀ a ∈ before, a ≤ w) (ha : ∀ b ∈ after, w < b) :
    TauCeti.rowBump w (before ++ after) =
      match after with
      | [] => (before ++ [w], none)
      | b :: after' => (before ++ w :: after', some b) := by
  rw [TauCeti.rowBump_append w before after hb]
  cases after with
  | nil => simp
  | cons b after' => simp [TauCeti.rowBump_cons_of_lt after' (ha b List.mem_cons_self)]

private lemma rowBumpWord_swap1_core {α : Type*} [LinearOrder α]
    {x y z : α} (hxy : x < y) (hyz : y < z) (B C D : List α)
    (hC_sort : C.SortedLT) (hD_sort : D.SortedLT)
    (hB : ∀ b ∈ B, x < b ∧ b < y) (hC : ∀ c ∈ C, y < c ∧ c < z) (hD : ∀ d ∈ D, z < d) :
    (rowBumpWord [x, z, y] (B ++ C ++ D)).1 = (rowBumpWord [z, x, y] (B ++ C ++ D)).1 ∧
      ((rowBumpWord [x, z, y] (B ++ C ++ D)).2 = (rowBumpWord [z, x, y] (B ++ C ++ D)).2 ∨
        KnuthStep (rowBumpWord [x, z, y] (B ++ C ++ D)).2
          (rowBumpWord [z, x, y] (B ++ C ++ D)).2 ∨
        KnuthStep (rowBumpWord [z, x, y] (B ++ C ++ D)).2
          (rowBumpWord [x, z, y] (B ++ C ++ D)).2) := by
  have hxz : x < z := hxy.trans hyz
  rcases B with _ | ⟨b₀, B'⟩
  · rcases C with _ | ⟨c₀, C'⟩
    · rcases D with _ | ⟨d₀, _ | ⟨d₁, D''⟩⟩
      · simp [rowBumpWord, TauCeti.rowBump_cons_of_lt, TauCeti.rowBump_cons_of_le, hxz, hyz,
          hxz.le, hxy.le]
      · have hzd₀ := hD d₀ List.mem_cons_self
        simp [rowBumpWord, TauCeti.rowBump_cons_of_lt, TauCeti.rowBump_cons_of_le, hzd₀,
          hxz.trans hzd₀, hxz, hyz, hxz.le, hxy.le]
      · have hzd₀ := hD d₀ List.mem_cons_self
        have hd₀₁ := (List.sortedLT_cons.mp hD_sort).1 d₁ List.mem_cons_self
        have hk : KnuthStep [d₀, z, d₁] [d₀, d₁, z] := by
          simpa using KnuthStep.swap2 (p := []) (q := []) hzd₀ hd₀₁
        simp only [rowBumpWord, List.nil_append, TauCeti.rowBump_cons_of_lt _ (hxz.trans hzd₀),
          TauCeti.rowBump_cons_of_lt _ hzd₀, TauCeti.rowBump_cons_of_lt _ hxz,
          TauCeti.rowBump_cons_of_le _ hxz.le, TauCeti.rowBump_cons_of_lt _ (hzd₀.trans hd₀₁),
          TauCeti.rowBump_cons_of_le _ hxy.le, TauCeti.rowBump_cons_of_lt _ hyz,
          TauCeti.rowBump_cons_of_lt _ (hyz.trans (hzd₀.trans hd₀₁))]
        exact ⟨by simp, Or.inr (Or.inr (by simpa using hk))⟩
    · obtain ⟨hyc₀, hc₀z⟩ := hC c₀ List.mem_cons_self
      have hxc₀ := hxy.trans hyc₀
      have hC' : ∀ c ∈ C', y < c ∧ c < z := fun c hc ↦ hC c (List.mem_cons_of_mem _ hc)
      have hz1 := rowBump_split_lt (x :: C') D
        (List.forall_mem_cons.mpr ⟨hxz.le, fun u hu ↦ (hC' u hu).2.le⟩) hD
      have hz2 := rowBump_split_lt (c₀ :: C') D
        (List.forall_mem_cons.mpr ⟨hc₀z.le, fun u hu ↦ (hC' u hu).2.le⟩) hD
      rcases D with _ | ⟨d₀, D'⟩ <;> rcases C' with _ | ⟨c₁, C''⟩
      · simp [rowBumpWord, TauCeti.rowBump_cons_of_lt, TauCeti.rowBump_cons_of_le, hxc₀, hc₀z.le,
          hxz.le, hxy.le, hyz]
      · simp only [List.append_nil] at hz1 hz2
        simp [rowBumpWord, TauCeti.rowBump_cons_of_lt _ hxc₀, hz1, hz2,
          TauCeti.rowBump_cons_of_le _ hxy.le,
          TauCeti.rowBump_cons_of_lt _ (hC' c₁ List.mem_cons_self).1]
      · have hk : KnuthStep [c₀, d₀, z] [d₀, c₀, z] := by
          simpa using KnuthStep.swap1 (p := []) (q := []) hc₀z (hD d₀ List.mem_cons_self)
        simp only [List.cons_append, List.nil_append] at hz1 hz2
        simp only [rowBumpWord, List.nil_append, List.cons_append,
          TauCeti.rowBump_cons_of_lt _ hxc₀, hz1, hz2, TauCeti.rowBump_cons_of_le _ hxy.le,
          TauCeti.rowBump_cons_of_lt _ hyz]
        exact ⟨by simp, Or.inr (Or.inl (by simpa using hk))⟩
      · have hk : KnuthStep [c₀, d₀, c₁] [d₀, c₀, c₁] := by
          simpa using KnuthStep.swap1 (p := []) (q := [])
            ((List.sortedLT_cons.mp hC_sort).1 c₁ List.mem_cons_self)
            ((hC' c₁ List.mem_cons_self).2.trans (hD d₀ List.mem_cons_self))
        simp only [List.cons_append] at hz1 hz2
        simp only [rowBumpWord, List.nil_append, List.cons_append,
          TauCeti.rowBump_cons_of_lt _ hxc₀, hz1, hz2, TauCeti.rowBump_cons_of_le _ hxy.le,
          TauCeti.rowBump_cons_of_lt _ (hC' c₁ List.mem_cons_self).1]
        exact ⟨by simp, Or.inr (Or.inl (by simpa using hk))⟩
  · obtain ⟨hxb₀, hb₀y⟩ := hB b₀ List.mem_cons_self
    have hB' : ∀ b ∈ B', x < b ∧ b < y := fun b hb ↦ hB b (List.mem_cons_of_mem _ hb)
    have hxB'y : ∀ u ∈ x :: B', u ≤ y :=
      List.forall_mem_cons.mpr ⟨hxy.le, fun u hu ↦ (hB' u hu).2.le⟩
    have hz1 := rowBump_split_lt (x :: B' ++ C) D
      (List.forall_mem_cons.mpr ⟨hxz.le, List.forall_mem_append.mpr
        ⟨fun u hu ↦ ((hB' u hu).2.trans hyz).le, fun u hu ↦ (hC u hu).2.le⟩⟩) hD
    have hz2 := rowBump_split_lt (b₀ :: B' ++ C) D
      (List.forall_mem_cons.mpr ⟨(hb₀y.trans hyz).le, List.forall_mem_append.mpr
        ⟨fun u hu ↦ ((hB' u hu).2.trans hyz).le, fun u hu ↦ (hC u hu).2.le⟩⟩) hD
    rcases C with _ | ⟨c₀, C'⟩ <;> rcases D with _ | ⟨d₀, D'⟩
    · simp only [List.cons_append, List.append_nil] at hz1 hz2
      have hy1 : TauCeti.rowBump y (x :: (B' ++ [z])) = (x :: (B' ++ [y]), some z) := by
        simpa [List.cons_append] using rowBump_split_lt (x :: B') [z] hxB'y (by simp [hyz])
      simp [rowBumpWord, TauCeti.rowBump_cons_of_lt _ hxb₀, hz1, hz2, hy1]
    · simp only [List.cons_append, List.append_nil] at hz1 hz2
      have hy1 : TauCeti.rowBump y (x :: (B' ++ z :: D')) = (x :: (B' ++ y :: D'), some z) := by
        simpa [List.cons_append] using rowBump_split_lt (x :: B') (z :: D') hxB'y
          (List.forall_mem_cons.mpr
            ⟨hyz, fun u hu ↦ hyz.trans (hD u (List.mem_cons_of_mem _ hu))⟩)
      have hk : KnuthStep [b₀, d₀, z] [d₀, b₀, z] := by
        simpa using KnuthStep.swap1 (p := []) (q := [])
          (hb₀y.trans hyz) (hD d₀ List.mem_cons_self)
      simp only [rowBumpWord, List.cons_append, List.append_assoc, List.nil_append,
        TauCeti.rowBump_cons_of_lt _ hxb₀, hz1, hz2, hy1]
      exact ⟨by simp, Or.inr (Or.inl (by simpa using hk))⟩
    · simp only [List.cons_append, List.append_assoc, List.append_nil] at hz1 hz2
      have hy1 : TauCeti.rowBump y (x :: (B' ++ c₀ :: (C' ++ [z]))) =
          (x :: (B' ++ y :: (C' ++ [z])), some c₀) := by
        simpa [List.cons_append] using rowBump_split_lt (x :: B') (c₀ :: (C' ++ [z])) hxB'y
          (List.forall_mem_cons.mpr ⟨(hC c₀ List.mem_cons_self).1, List.forall_mem_append.mpr
            ⟨fun u hu ↦ (hC u (List.mem_cons_of_mem _ hu)).1, by simp [hyz]⟩⟩)
      simp [rowBumpWord, List.cons_append, TauCeti.rowBump_cons_of_lt _ hxb₀, hz1, hz2, hy1]
    · obtain ⟨hyc₀, hc₀z⟩ := hC c₀ List.mem_cons_self
      simp only [List.cons_append, List.append_assoc] at hz1 hz2
      have hy1 : TauCeti.rowBump y (x :: (B' ++ c₀ :: (C' ++ z :: D'))) =
          (x :: (B' ++ y :: (C' ++ z :: D')), some c₀) := by
        simpa [List.cons_append] using rowBump_split_lt (x :: B') (c₀ :: (C' ++ z :: D')) hxB'y
          (List.forall_mem_cons.mpr ⟨hyc₀, List.forall_mem_append.mpr
            ⟨fun u hu ↦ (hC u (List.mem_cons_of_mem _ hu)).1, List.forall_mem_cons.mpr
              ⟨hyz, fun u hu ↦ hyz.trans (hD u (List.mem_cons_of_mem _ hu))⟩⟩⟩)
      have hk : KnuthStep [b₀, d₀, c₀] [d₀, b₀, c₀] := by
        simpa using KnuthStep.swap1 (p := []) (q := [])
          (hb₀y.trans hyc₀) (hc₀z.trans (hD d₀ List.mem_cons_self))
      simp only [rowBumpWord, List.cons_append, List.append_assoc,
        TauCeti.rowBump_cons_of_lt _ hxb₀, hz1, hz2, hy1]
      exact ⟨by simp, Or.inr (Or.inl (by simpa using hk))⟩

private lemma rowBumpWord_swap2_core {α : Type*} [LinearOrder α]
    {x y z : α} (hxy : x < y) (hyz : y < z) (B C D : List α) (hD_sort : D.SortedLT)
    (hB : ∀ b ∈ B, x < b ∧ b < y) (hC : ∀ c ∈ C, y < c ∧ c < z) (hD : ∀ d ∈ D, z < d) :
    (rowBumpWord [y, x, z] (B ++ C ++ D)).1 = (rowBumpWord [y, z, x] (B ++ C ++ D)).1 ∧
      ((rowBumpWord [y, x, z] (B ++ C ++ D)).2 = (rowBumpWord [y, z, x] (B ++ C ++ D)).2 ∨
        KnuthStep (rowBumpWord [y, x, z] (B ++ C ++ D)).2
          (rowBumpWord [y, z, x] (B ++ C ++ D)).2 ∨
        KnuthStep (rowBumpWord [y, z, x] (B ++ C ++ D)).2
          (rowBumpWord [y, x, z] (B ++ C ++ D)).2) := by
  have hxz : x < z := hxy.trans hyz
  rcases B with _ | ⟨b₀, B'⟩
  · rcases C with _ | ⟨c₀, C'⟩
    · rcases D with _ | ⟨d₀, _ | ⟨d₁, D''⟩⟩
      · simp [rowBumpWord, TauCeti.rowBump_cons_of_lt, TauCeti.rowBump_cons_of_le, hxy,
          hxz.le, hyz.le]
      · simp [rowBumpWord, TauCeti.rowBump_cons_of_lt, TauCeti.rowBump_cons_of_le, hxy,
          hyz.trans (hD d₀ List.mem_cons_self), hxz.le, hyz.le]
      · have hzd₀ := hD d₀ List.mem_cons_self
        have hd₀₁ := (List.sortedLT_cons.mp hD_sort).1 d₁ List.mem_cons_self
        have hk : KnuthStep [d₀, y, d₁] [d₀, d₁, y] := by
          simpa using KnuthStep.swap2 (p := []) (q := []) (hyz.trans hzd₀) hd₀₁
        simp only [rowBumpWord, List.nil_append, TauCeti.rowBump_cons_of_lt _ (hyz.trans hzd₀),
          TauCeti.rowBump_cons_of_lt _ hxy, TauCeti.rowBump_cons_of_le _ hxz.le,
          TauCeti.rowBump_cons_of_lt _ (hzd₀.trans hd₀₁), TauCeti.rowBump_cons_of_le _ hyz.le]
        exact ⟨by simp, Or.inr (Or.inl (by simpa using hk))⟩
    · obtain ⟨hyc₀, hc₀z⟩ := hC c₀ List.mem_cons_self
      have hC' : ∀ c ∈ C', y < c ∧ c < z := fun c hc ↦ hC c (List.mem_cons_of_mem _ hc)
      have hz1 := rowBump_split_lt (x :: C') D
        (List.forall_mem_cons.mpr ⟨hxz.le, fun u hu ↦ (hC' u hu).2.le⟩) hD
      have hz2 := rowBump_split_lt (y :: C') D
        (List.forall_mem_cons.mpr ⟨hyz.le, fun u hu ↦ (hC' u hu).2.le⟩) hD
      rcases D with _ | ⟨d₀, D'⟩
      · simp only [List.append_nil] at hz1 hz2
        simp [rowBumpWord, TauCeti.rowBump_cons_of_lt _ hyc₀, TauCeti.rowBump_cons_of_lt _ hxy,
          hz1, hz2]
      · have hk : KnuthStep [c₀, y, d₀] [c₀, d₀, y] := by
          simpa using KnuthStep.swap2 (p := []) (q := []) hyc₀
            (hc₀z.trans (hD d₀ List.mem_cons_self))
        simp only [List.cons_append] at hz1 hz2
        simp only [rowBumpWord, List.nil_append, List.cons_append,
          TauCeti.rowBump_cons_of_lt _ hyc₀, TauCeti.rowBump_cons_of_lt _ hxy, hz1, hz2]
        exact ⟨by simp, Or.inr (Or.inl (by simpa using hk))⟩
  · obtain ⟨hxb₀, hb₀y⟩ := hB b₀ List.mem_cons_self
    have hB' : ∀ b ∈ B', x < b ∧ b < y := fun b hb ↦ hB b (List.mem_cons_of_mem _ hb)
    have hB'y : ∀ u ∈ b₀ :: B', u ≤ y :=
      List.forall_mem_cons.mpr ⟨hb₀y.le, fun u hu ↦ (hB' u hu).2.le⟩
    rcases C with _ | ⟨c₀, C'⟩
    · have hy := rowBump_split_lt (b₀ :: B') D hB'y fun u hu ↦ hyz.trans (hD u hu)
      have hxz1 : ∀ u ∈ x :: (B' ++ [y]), u ≤ z := List.forall_mem_cons.mpr ⟨hxz.le,
        List.forall_mem_append.mpr ⟨fun u hu ↦ ((hB' u hu).2.trans hyz).le, by simp [hyz.le]⟩⟩
      have hbz2 : ∀ u ∈ b₀ :: (B' ++ [y]), u ≤ z := List.forall_mem_cons.mpr ⟨(hb₀y.trans hyz).le,
        List.forall_mem_append.mpr ⟨fun u hu ↦ ((hB' u hu).2.trans hyz).le, by simp [hyz.le]⟩⟩
      rcases D with _ | ⟨d₀, _ | ⟨d₁, D''⟩⟩
      · simp only [List.append_nil, List.cons_append] at hy
        simp [rowBumpWord, hy, TauCeti.rowBump_cons_of_lt _ hxb₀,
          TauCeti.rowBump_of_forall_le z _ hxz1, TauCeti.rowBump_of_forall_le z _ hbz2]
      · simp only [List.cons_append] at hy
        simp [rowBumpWord, hy, TauCeti.rowBump_cons_of_lt _ hxb₀,
          TauCeti.rowBump_of_forall_le z _ hxz1, TauCeti.rowBump_of_forall_le z _ hbz2]
      · have hzd₀ := hD d₀ List.mem_cons_self
        have hd₀₁ := (List.sortedLT_cons.mp hD_sort).1 d₁ List.mem_cons_self
        have hD' : ∀ d ∈ d₁ :: D'', z < d := fun d hd ↦ hD d (List.mem_cons_of_mem _ hd)
        have hz1 := rowBump_split_lt (x :: (B' ++ [y])) (d₁ :: D'') hxz1 hD'
        have hz2 := rowBump_split_lt (b₀ :: (B' ++ [y])) (d₁ :: D'') hbz2 hD'
        simp only [List.cons_append, List.append_assoc, List.nil_append] at hy hz1 hz2
        have hk : KnuthStep [d₀, b₀, d₁] [d₀, d₁, b₀] := by
          simpa using KnuthStep.swap2 (p := []) (q := []) (hb₀y.trans (hyz.trans hzd₀)) hd₀₁
        simp only [rowBumpWord, List.nil_append, List.cons_append, List.append_assoc, hy,
          TauCeti.rowBump_cons_of_lt _ hxb₀, hz1, hz2]
        exact ⟨by simp, Or.inr (Or.inl (by simpa using hk))⟩
    · obtain ⟨hyc₀, hc₀z⟩ := hC c₀ List.mem_cons_self
      have hy := rowBump_split_lt (b₀ :: B') (c₀ :: (C' ++ D)) hB'y
        (List.forall_mem_cons.mpr ⟨hyc₀, List.forall_mem_append.mpr
          ⟨fun u hu ↦ (hC u (List.mem_cons_of_mem _ hu)).1, fun u hu ↦ hyz.trans (hD u hu)⟩⟩)
      have hz1 := rowBump_split_lt (x :: B' ++ y :: C') D
        (List.forall_mem_cons.mpr ⟨hxz.le, List.forall_mem_append.mpr
          ⟨fun u hu ↦ ((hB' u hu).2.trans hyz).le, List.forall_mem_cons.mpr ⟨hyz.le,
            fun u hu ↦ (hC u (List.mem_cons_of_mem _ hu)).2.le⟩⟩⟩) hD
      have hz2 := rowBump_split_lt (b₀ :: B' ++ y :: C') D
        (List.forall_mem_cons.mpr ⟨(hb₀y.trans hyz).le, List.forall_mem_append.mpr
          ⟨fun u hu ↦ ((hB' u hu).2.trans hyz).le, List.forall_mem_cons.mpr ⟨hyz.le,
            fun u hu ↦ (hC u (List.mem_cons_of_mem _ hu)).2.le⟩⟩⟩) hD
      simp only [List.cons_append, List.append_assoc] at hy hz1 hz2
      rcases D with _ | ⟨d₀, D'⟩
      · simp only [List.append_nil] at hy hz1 hz2
        simp [rowBumpWord, List.cons_append, hy, TauCeti.rowBump_cons_of_lt _ hxb₀, hz1, hz2]
      · have hk : KnuthStep [c₀, b₀, d₀] [c₀, d₀, b₀] := by
          simpa using KnuthStep.swap2 (p := []) (q := [])
            (hb₀y.trans hyc₀) (hc₀z.trans (hD d₀ List.mem_cons_self))
        simp only [rowBumpWord, List.cons_append, List.append_assoc, hy,
          TauCeti.rowBump_cons_of_lt _ hxb₀, hz1, hz2]
        exact ⟨by simp, Or.inr (Or.inl (by simpa using hk))⟩

private lemma knuthStep_len3_elim {α : Type*} [LinearOrder α] {a b c a' b' c' : α}
    (h : KnuthStep [a, b, c] [a', b', c']) :
    (a < c ∧ c < b ∧ a' = b ∧ b' = a ∧ c' = c) ∨
      (b < a ∧ a < c ∧ a' = a ∧ b' = c ∧ c' = b) := by
  have aux : ∀ {u v : List α}, KnuthStep u v → u = [a, b, c] → v = [a', b', c'] →
      (a < c ∧ c < b ∧ a' = b ∧ b' = a ∧ c' = c) ∨
        (b < a ∧ a < c ∧ a' = a ∧ b' = c ∧ c' = b) := by
    intro u v hs hu hv; cases hs with
    | @swap1 p q x y z h₁ h₂ =>
      have hl := congrArg List.length hu; simp at hl
      obtain rfl : p = [] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : q = [] := List.length_eq_zero_iff.mp (by omega)
      simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at hu hv
      obtain ⟨rfl, rfl, rfl⟩ := hu; obtain ⟨rfl, rfl, rfl⟩ := hv
      exact Or.inl ⟨h₁, h₂, rfl, rfl, rfl⟩
    | @swap2 p q x y z h₁ h₂ =>
      have hl := congrArg List.length hu; simp at hl
      obtain rfl : p = [] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : q = [] := List.length_eq_zero_iff.mp (by omega)
      simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at hu hv
      obtain ⟨rfl, rfl, rfl⟩ := hu; obtain ⟨rfl, rfl, rfl⟩ := hv
      exact Or.inr ⟨h₁, h₂, rfl, rfl, rfl⟩
  exact aux h rfl rfl

private lemma rowBumpWord_knuthStep3 {α : Type*} [LinearOrder α] {row : List α}
    (hrow : row.SortedLT) {a b c a' b' c' : α}
    (hstep : KnuthStep [a, b, c] [a', b', c'] ∨ KnuthStep [a', b', c'] [a, b, c])
    (ha : a ∉ row) (hb : b ∉ row) (hc : c ∉ row) :
    (rowBumpWord [a, b, c] row).1 = (rowBumpWord [a', b', c'] row).1 ∧
      ((rowBumpWord [a, b, c] row).2 = (rowBumpWord [a', b', c'] row).2 ∨
        KnuthStep (rowBumpWord [a, b, c] row).2 (rowBumpWord [a', b', c'] row).2 ∨
        KnuthStep (rowBumpWord [a', b', c'] row).2 (rowBumpWord [a, b, c] row).2) := by
  have haux : ∀ {u₁ u₂ u₃ v₁ v₂ v₃ : α}, KnuthStep [u₁, u₂, u₃] [v₁, v₂, v₃] →
      u₁ ∉ row → u₂ ∉ row → u₃ ∉ row →
      (rowBumpWord [u₁, u₂, u₃] row).1 = (rowBumpWord [v₁, v₂, v₃] row).1 ∧
        ((rowBumpWord [u₁, u₂, u₃] row).2 = (rowBumpWord [v₁, v₂, v₃] row).2 ∨
          KnuthStep (rowBumpWord [u₁, u₂, u₃] row).2 (rowBumpWord [v₁, v₂, v₃] row).2 ∨
          KnuthStep (rowBumpWord [v₁, v₂, v₃] row).2 (rowBumpWord [u₁, u₂, u₃] row).2) := by
    intro u₁ u₂ u₃ v₁ v₂ v₃ hs h1 h2 h3
    rcases knuthStep_len3_elim hs with
      ⟨h13, h32, hv1, hv2, hv3⟩ | ⟨h21, h13, hv1, hv2, hv3⟩
    · subst v₁ v₂ v₃
      obtain ⟨A, B, C, D, rfl, hC_sort, hD_sort, hA, hB, hC, hD⟩ :=
        split_sortedLT_three hrow h1 h3 h2
      have hA1 : ∀ a ∈ A, ∀ w ∈ [u₂, u₁, u₃], a ≤ w := fun a ha' w hw ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact (hA a ha').le.trans (h13.trans h32).le
        · exact (hA a ha').le
        · exact (hA a ha').le.trans h13.le
      rw [rowBumpWord_append_left [u₂, u₁, u₃] A _ hA1,
        rowBumpWord_append_left [u₁, u₂, u₃] A _ fun a ha x hx ↦
          hA1 a ha x (by simp only [List.mem_cons] at hx ⊢; tauto)]
      have hcore := rowBumpWord_swap1_core h13 h32 B C D hC_sort hD_sort hB hC hD
      simpa [List.append_assoc] using And.intro (congrArg (A ++ ·) hcore.1) hcore.2
    · subst v₁ v₂ v₃
      obtain ⟨A, B, C, D, rfl, _, hD_sort, hA, hB, hC, hD⟩ := split_sortedLT_three hrow h2 h1 h3
      have hA1 : ∀ a ∈ A, ∀ w ∈ [u₁, u₃, u₂], a ≤ w := fun a ha' w hw ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact (hA a ha').le.trans h21.le
        · exact (hA a ha').le.trans (h21.trans h13).le
        · exact (hA a ha').le
      rw [rowBumpWord_append_left [u₁, u₃, u₂] A _ hA1,
        rowBumpWord_append_left [u₁, u₂, u₃] A _ fun a ha x hx ↦
          hA1 a ha x (by simp only [List.mem_cons] at hx ⊢; tauto)]
      have hcore := rowBumpWord_swap2_core h21 h13 B C D hD_sort hB hC hD
      simpa [List.append_assoc] using And.intro (congrArg (A ++ ·) hcore.1) hcore.2
  rcases hstep with hs | hs
  · exact haux hs ha hb hc
  · have hp := knuthStep_perm hs
    have hnot : ∀ u ∈ [a', b', c'], u ∉ row := fun u hu hur ↦ by
      rcases List.mem_cons.mp (hp.subset hu) with rfl | hu'
      · exact ha hur
      · rcases List.mem_cons.mp hu' with rfl | hu''
        · exact hb hur
        · exact hc (List.mem_singleton.mp hu'' ▸ hur)
    have res := haux hs (hnot a' (by simp)) (hnot b' (by simp)) (hnot c' (by simp))
    exact ⟨res.1.symm, res.2.imp Eq.symm Or.symm⟩

private lemma length_ge_three_of_knuthStep {α : Type*} [LinearOrder α] {u v : List α}
    (h : KnuthStep u v) : 3 ≤ u.length := by cases h <;> simp <;> omega

private lemma insert3_eq_of_knuthStep3 {α : Type*} [LinearOrder α]
    (T : List (List α)) (hT : T.IsTableauRows) (hnodup : T.flatten.Nodup)
    {a b c a' b' c' : α}
    (hstep : KnuthStep [a, b, c] [a', b', c'] ∨ KnuthStep [a', b', c'] [a, b, c])
    (ha : a ∉ T.flatten) (hb : b ∉ T.flatten) (hc : c ∉ T.flatten) :
    TauCeti.rowInsert c (TauCeti.rowInsert b (TauCeti.rowInsert a T)) =
      TauCeti.rowInsert c' (TauCeti.rowInsert b' (TauCeti.rowInsert a' T)) := by
  induction T generalizing a b c a' b' c' with
  | nil =>
    have hnil : ∀ {u₁ u₂ u₃ v₁ v₂ v₃ : α}, KnuthStep [u₁, u₂, u₃] [v₁, v₂, v₃] →
        TauCeti.rowInsert u₃ (TauCeti.rowInsert u₂ (TauCeti.rowInsert u₁ [])) =
          TauCeti.rowInsert v₃ (TauCeti.rowInsert v₂ (TauCeti.rowInsert v₁ [])) := by
      intro u₁ u₂ u₃ v₁ v₂ v₃ hs
      rcases knuthStep_len3_elim hs with
        ⟨h13, h32, hv1, hv2, hv3⟩ | ⟨h21, h13, hv1, hv2, hv3⟩
      · subst v₁ v₂ v₃; have h12 := h13.trans h32
        simp [TauCeti.rowInsert_nil, TauCeti.rowInsert_cons_of_eq_none,
          TauCeti.rowInsert_cons_of_eq_some, TauCeti.rowBump_cons_of_le _ h12.le,
          TauCeti.rowBump_cons_of_lt _ h12, TauCeti.rowBump_cons_of_lt _ h32,
          TauCeti.rowBump_cons_of_le _ h13.le]
      · subst v₁ v₂ v₃
        simp [TauCeti.rowInsert_nil, TauCeti.rowInsert_cons_of_eq_none,
          TauCeti.rowInsert_cons_of_eq_some, TauCeti.rowBump_cons_of_le _ h13.le,
          TauCeti.rowBump_cons_of_lt _ h21, TauCeti.rowBump_cons_of_le _ (h21.trans h13).le]
    rcases hstep with hs | hs
    · exact hnil hs
    · exact (hnil hs).symm
  | cons row rows ih =>
    have hflat : (row :: rows).flatten = row ++ rows.flatten := rfl
    rw [hflat, List.nodup_append] at hnodup
    have hrow : row.SortedLT := (hT.sortedLE row List.mem_cons_self).sortedLT_of_nodup hnodup.1
    obtain ⟨hhead, hbumped⟩ := rowBumpWord_knuthStep3 hrow hstep
      (fun h ↦ ha (by simp [h])) (fun h ↦ hb (by simp [h])) (fun h ↦ hc (by simp [h]))
    change [a, b, c].foldl (fun S x ↦ TauCeti.rowInsert x S) (row :: rows) =
      [a', b', c'].foldl (fun S x ↦ TauCeti.rowInsert x S) (row :: rows)
    rw [foldl_rowInsert_cons_eq, foldl_rowInsert_cons_eq, hhead]; congr 1
    rcases hbumped with heq | hkn
    · rw [heq]
    · have hlen_eq : (rowBumpWord [a, b, c] row).2.length =
          (rowBumpWord [a', b', c'] row).2.length := by
        rcases hkn with hs | hs
        · exact (knuthStep_perm hs).length_eq
        · exact (knuthStep_perm hs).length_eq.symm
      have hle1 := length_rowBumpWord_snd_le [a, b, c] row
      have hle2 := length_rowBumpWord_snd_le [a', b', c'] row
      have hge1 : 3 ≤ (rowBumpWord [a, b, c] row).2.length := by
        rcases hkn with hs | hs
        · exact length_ge_three_of_knuthStep hs
        · exact hlen_eq ▸ length_ge_three_of_knuthStep hs
      have hlen3 : (rowBumpWord [a, b, c] row).2.length = 3 := by simp at hle1; omega
      have hlen3' : (rowBumpWord [a', b', c'] row).2.length = 3 := by simp at hle2; omega
      obtain ⟨u₁, u₂, u₃, hu_eq⟩ : ∃ u₁ u₂ u₃, (rowBumpWord [a, b, c] row).2 = [u₁, u₂, u₃] := by
        rcases h1 : (rowBumpWord [a, b, c] row).2 with _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, _ | _⟩⟩⟩ <;>
          simp_all
      obtain ⟨v₁, v₂, v₃, hv_eq⟩ : ∃ v₁ v₂ v₃, (rowBumpWord [a', b', c'] row).2 = [v₁, v₂, v₃] :=
        by rcases h2 : (rowBumpWord [a', b', c'] row).2 with
          _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | _⟩⟩⟩ <;> simp_all
      have hmem : ∀ u ∈ [u₁, u₂, u₃], u ∉ rows.flatten := fun u hu hmem_rows ↦ by
        have hp := (rowBumpWord_perm [a, b, c] row).subset
          (List.mem_append_right _ (hu_eq ▸ hu))
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with (rfl | rfl | rfl) | hrow'
        · exact ha (by simp [hmem_rows])
        · exact hb (by simp [hmem_rows])
        · exact hc (by simp [hmem_rows])
        · exact hnodup.2.2 u hrow' u hmem_rows rfl
      rw [hu_eq, hv_eq]; exact ih hT.tail hnodup.2.1 (hu_eq ▸ hv_eq ▸ hkn)
        (hmem u₁ (by simp)) (hmem u₂ (by simp)) (hmem u₃ (by simp))

private lemma rowInsert_foldl_middle {α : Type*} [LinearOrder α]
    (T : List (List α)) (hT : T.IsTableauRows) (hnodup : T.flatten.Nodup)
    (p q : List α) {u₁ u₂ u₃ v₁ v₂ v₃ : α}
    (hu : (p ++ [u₁, u₂, u₃] ++ q).Nodup)
    (hdisj : ∀ a ∈ p ++ [u₁, u₂, u₃] ++ q, a ∉ T.flatten)
    (hstep : KnuthStep [u₁, u₂, u₃] [v₁, v₂, v₃]) :
    (p ++ [u₁, u₂, u₃] ++ q).foldl (fun S a ↦ TauCeti.rowInsert a S) T =
      (p ++ [v₁, v₂, v₃] ++ q).foldl (fun S a ↦ TauCeti.rowInsert a S) T := by
  have isTabFold : ∀ (r : List α) (S : List (List α)), S.IsTableauRows → S.flatten.Nodup →
      r.Nodup → (∀ a ∈ r, a ∉ S.flatten) →
      (r.foldl (fun A a ↦ TauCeti.rowInsert a A) S).IsTableauRows ∧
        (r.foldl (fun A a ↦ TauCeti.rowInsert a A) S).flatten.Perm (r ++ S.flatten) := by
    intro r; induction r using List.reverseRecOn with
    | nil => intro S hS _ _ _; exact ⟨hS, by simp⟩
    | append_singleton r a ih =>
      intro S hS hSnd hrnd hrd; rw [List.nodup_append] at hrnd
      obtain ⟨h1, h2⟩ := ih S hS hSnd hrnd.1 fun z hz ↦ hrd z (by simp [hz])
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨h1.rowInsert a, (TauCeti.flatten_rowInsert_perm a _).trans ((h2.cons a).trans ?_)⟩
      simpa [List.append_assoc] using (List.perm_append_singleton a r).symm.append_right S.flatten
  rw [List.nodup_append, List.nodup_append] at hu
  obtain ⟨hTp, hpermp⟩ := isTabFold p T hT hnodup hu.1.1 fun a ha ↦ hdisj a (by simp [ha])
  have hndp : (p.foldl (fun A a ↦ TauCeti.rowInsert a A) T).flatten.Nodup :=
    hpermp.nodup_iff.mpr (List.nodup_append.mpr ⟨hu.1.1, hnodup,
      fun a ha b hb hab ↦ hdisj a (by simp [ha]) (hab ▸ hb)⟩)
  have hnot : ∀ w ∈ [u₁, u₂, u₃], w ∉ (p.foldl (fun A a ↦ TauCeti.rowInsert a A) T).flatten :=
    fun w hw hmem ↦ by
      rcases List.mem_append.mp (hpermp.subset hmem) with hmp | hmT
      · exact hu.1.2.2 w hmp w hw rfl
      · exact hdisj w (List.mem_append_left _ (List.mem_append_right _ hw)) hmT
  have hmid := insert3_eq_of_knuthStep3 (p.foldl (fun A a ↦ TauCeti.rowInsert a A) T)
    hTp hndp (Or.inl hstep) (hnot u₁ (by simp)) (hnot u₂ (by simp)) (hnot u₃ (by simp))
  simpa [List.foldl_append, List.foldl_cons, List.foldl_nil] using
    congrArg (q.foldl (fun S a ↦ TauCeti.rowInsert a S)) hmid

/-- Folding `TauCeti.rowInsert` from a distinct-entry tableau is invariant under a `KnuthStep`
disjoint from the tableau. -/
theorem rowInsert_knuthStep {α : Type*} [LinearOrder α]
    (T : List (List α)) (hT : T.IsTableauRows) (hnodup : T.flatten.Nodup)
    {u v : List α} (hu : u.Nodup) (hdisj : ∀ a ∈ u, a ∉ T.flatten)
    (hstep : KnuthStep u v) :
    u.foldl (fun S a ↦ TauCeti.rowInsert a S) T =
      v.foldl (fun S a ↦ TauCeti.rowInsert a S) T := by
  cases hstep with
  | @swap1 p q x y z hxy hyz =>
    exact rowInsert_foldl_middle T hT hnodup p q hu hdisj
      (KnuthStep.swap1 (p := []) (q := []) hxy hyz)
  | @swap2 p q x y z hxy hyz =>
    exact rowInsert_foldl_middle T hT hnodup p q hu hdisj
      (KnuthStep.swap2 (p := []) (q := []) hxy hyz)

/-- The insertion tableau of `w` is obtained by folding `TauCeti.rowInsert` over `w`. -/
theorem robinsonSchensted_fst_eq_foldl {α : Type*} [LinearOrder α] (w : List α) :
    (TauCeti.robinsonSchensted w).1 = w.foldl (fun T x ↦ TauCeti.rowInsert x T) [] := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [TauCeti.robinsonSchensted_append_singleton, ih, List.foldl_append, List.foldl_cons,
      List.foldl_nil]

/-- Knuth-equivalent words without repeated letters have the same Robinson–Schensted insertion
tableau. -/
theorem robinsonSchensted_fst_eq_of_knuthRel {α : Type*} [LinearOrder α]
    {u v : List α} (hu : u.Nodup) (hrel : KnuthRel u v) :
    (TauCeti.robinsonSchensted u).1 = (TauCeti.robinsonSchensted v).1 := by
  rw [robinsonSchensted_fst_eq_foldl, robinsonSchensted_fst_eq_foldl]
  induction hrel with
  | rel _ _ h =>
    exact rowInsert_knuthStep [] List.isTableauRows_nil List.nodup_nil hu (by simp) h
  | refl _ => rfl
  | symm _ _ hab ih => exact (ih ((knuthRel_perm hab).symm.nodup_iff.mp hu)).symm
  | trans _ _ _ hab _ ih₁ ih₂ => exact (ih₁ hu).trans (ih₂ ((knuthRel_perm hab).nodup_iff.mp hu))

end KnuthEquivalence

section TableauTranspose

/-- Transpose a list of tableau rows by reading its columns from left to right. -/
@[expose]
def transposeRows {α : Type*} (T : List (List α)) : List (List α) :=
  List.ofFn fun j : Fin (T.headD []).length ↦ T.filterMap fun r ↦ r[j.1]?

/-- Defining equation for `transposeRows`. -/
theorem transposeRows_def {α : Type*} (T : List (List α)) :
    transposeRows T = List.ofFn fun j : Fin (T.headD []).length ↦ T.filterMap fun r ↦ r[j.1]? :=
  rfl

@[simp] theorem transposeRows_nil {α : Type*} : transposeRows ([] : List (List α)) = [] := by
  simp [transposeRows]

/-- The number of rows of `transposeRows T` equals the length of the first row of `T`. -/
theorem length_transposeRows {α : Type*} (T : List (List α)) :
    (transposeRows T).length = (T.headD []).length := by simp [transposeRows]

private lemma getElem_transposeRows {α : Type*} (T : List (List α)) {j : ℕ}
    (hj : j < (transposeRows T).length) :
    (transposeRows T)[j] = T.filterMap fun r ↦ r[j]? := by simp [transposeRows]

private lemma getD_transposeRows {α : Type*} (T : List (List α)) {j : ℕ}
    (hj : j < (T.headD []).length) :
    (transposeRows T).getD j [] = T.filterMap fun r ↦ r[j]? := by
  rw [List.getD_eq_getElem _ [] (by simpa [length_transposeRows] using hj), getElem_transposeRows]

private lemma length_filterMap_getElem?_zero {α : Type*} (T : List (List α))
    (hne : [] ∉ T) : (T.filterMap fun r ↦ r[0]?).length = T.length := by
  induction T with
  | nil => simp
  | cons r rs ih =>
    have hpos : 0 < r.length := List.length_pos_iff.mpr fun h ↦ hne (h ▸ List.mem_cons_self)
    simp [List.getElem?_eq_getElem hpos, ih fun h ↦ hne (List.mem_cons_of_mem _ h)]

/-- For a tableau `T`, the first row of `transposeRows T` has length equal to the number of rows
of `T`. -/
theorem length_headD_transposeRows {α : Type*} [Preorder α] {T : List (List α)}
    (h : T.IsTableauRows) : ((transposeRows T).headD []).length = T.length := by
  cases T with
  | nil => simp
  | cons row rows =>
    have hpos : 0 < row.length := List.length_pos_iff.mpr (List.isTableauRows_cons.mp h).1
    have h0 : 0 < (transposeRows (row :: rows)).length := by
      simpa [length_transposeRows] using hpos
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h0,
      Option.getD_some, getElem_transposeRows]
    exact length_filterMap_getElem?_zero (row :: rows) h.nil_notMem

private def stepTab {α : Type*} (U₀ : List (List α)) (r : List α) (t : ℕ)
    (ht : t ≤ r.length) : List (List α) :=
  List.ofFn fun i : Fin (max U₀.length t) ↦
    if hi : i.1 < t then U₀.getD i.1 [] ++ [r[r.length - t + i.1]'(by omega)]
    else U₀.getD i.1 []

private lemma stepTab_zero {α : Type*} (U₀ : List (List α)) (r : List α) :
    stepTab U₀ r 0 (Nat.zero_le _) = U₀ := by
  refine List.ext_getElem (by simp [stepTab]) fun i hi _ ↦ ?_
  simp only [stepTab, List.getElem_ofFn, Nat.not_lt_zero, ↓reduceDIte]
  exact List.getD_eq_getElem U₀ [] (by simpa [stepTab] using hi)

private lemma stepTab_drop_self {α : Type*} (U₀ : List (List α)) (r : List α) (t : ℕ)
    (ht : t ≤ r.length) : (stepTab U₀ r t ht).drop t = U₀.drop t := by
  refine List.ext_getElem (by simp [stepTab]; omega) fun j _ hj2 ↦ ?_
  simp only [List.getElem_drop, stepTab, List.getElem_ofFn]
  rw [dite_eq_right (by omega), List.getD_eq_getElem U₀ [] (by simp at hj2; omega)]

private lemma rowInsert_stepTab_drop {α : Type*} [LinearOrder α]
    (U₀ : List (List α)) (r : List α) (hr : r.SortedLT)
    (hbound : ∀ (j : ℕ) (hj : j < r.length), ∀ u ∈ U₀.getD j [], u < r[j])
    (t : ℕ) (ht : t < r.length) (k : ℕ) (hk : k ≤ t) :
    TauCeti.rowInsert (r[r.length - (t + 1) + k]'(by omega)) ((stepTab U₀ r t ht.le).drop k) =
      (stepTab U₀ r (t + 1) ht).drop k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    obtain rfl : t = k := by omega
    rw [stepTab_drop_self]; simp only [show r.length - (t + 1) + t = r.length - 1 by omega]
    cases hU : U₀.drop t with
    | nil =>
      have hlen : U₀.length ≤ t := List.drop_eq_nil_iff.mp hU
      rw [TauCeti.rowInsert_nil]
      refine List.ext_getElem (by simp [stepTab]; omega) fun j hj1 _ ↦ ?_
      obtain rfl : j = 0 := by simp at hj1; omega
      simp only [List.getElem_cons_zero, List.getElem_drop, Nat.add_zero, stepTab,
        List.getElem_ofFn]
      rw [dite_eq_left (Nat.lt_succ_self t), List.getD_eq_default U₀ [] hlen, List.nil_append,
        List.singleton_inj]; congr 1; omega
    | cons h tail =>
      have ht_len : t < U₀.length := by
        by_contra hle; rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hle)] at hU; cases hU
      obtain ⟨hh, htail⟩ := List.cons.inj (hU.symm.trans (List.drop_eq_getElem_cons ht_len))
      have hle_row : ∀ z ∈ (h :: tail).headD [], z ≤ r[r.length - 1] := fun z hz ↦ by
        rw [List.headD_cons, hh, ← List.getD_eq_getElem U₀ [] ht_len] at hz
        exact (hbound t ht z hz).le.trans (hr.sortedLE.getElem_le_getElem_of_le (by omega))
      rw [TauCeti.rowInsert_of_forall_le hle_row, TauCeti.appendToRow_zero_cons]
      refine List.ext_getElem (by simp [stepTab, htail]; omega) fun j _ hj2 ↦ ?_
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_drop, Nat.add_zero, stepTab,
          List.getElem_ofFn, hh]
        rw [dite_eq_left (Nat.lt_succ_self t), List.getD_eq_getElem U₀ [] ht_len]
        congr 2; congr 1; omega
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_drop, stepTab, List.getElem_ofFn, htail]
        rw [dite_eq_right (by omega),
          List.getD_eq_getElem U₀ [] (by simp [stepTab] at hj2; omega)]; congr 1; omega
  | succ d ih =>
    have hkt : k < t := by omega
    have hkt1 : k < t + 1 := by omega
    have hk_max : k < (stepTab U₀ r t ht.le).length := by simp [stepTab]; omega
    have hk_max' : k < (stepTab U₀ r (t + 1) ht).length := by simp [stepTab]; omega
    rw [List.drop_eq_getElem_cons hk_max]
    have hstep_k : (stepTab U₀ r t ht.le)[k] =
        U₀.getD k [] ++ [r[r.length - t + k]'(by omega)] := by simp [stepTab, hkt]
    have hle_pre : ∀ z ∈ U₀.getD k [], z ≤ r[r.length - (t + 1) + k]'(by omega) :=
      fun z hz ↦ (hbound k (by omega) z hz).le.trans
        (hr.sortedLE.getElem_le_getElem_of_le (by omega))
    have hbump : TauCeti.rowBump (r[r.length - (t + 1) + k]'(by omega))
        ((stepTab U₀ r t ht.le)[k]) =
        (U₀.getD k [] ++ [r[r.length - (t + 1) + k]'(by omega)],
          some (r[r.length - t + k]'(by omega))) := by
      rw [hstep_k, TauCeti.rowBump_append _ _ _ hle_pre,
        TauCeti.rowBump_cons_of_lt _ (hr.getElem_lt_getElem_of_lt (by omega))]
    rw [TauCeti.rowInsert_cons_of_eq_some _ (by rw [hbump]), hbump]
    have ih' := ih (k + 1) (by omega) (by omega)
    simp only [show r.length - (t + 1) + (k + 1) = r.length - t + k by omega] at ih'
    rw [ih', List.drop_eq_getElem_cons hk_max']
    simp only [stepTab, List.getElem_ofFn, dite_eq_left hkt1]

private lemma stepTab_length_eq_transposeRows_append {α : Type*} [Preorder α]
    (T : List (List α)) (r : List α) (hTab : (T ++ [r]).IsTableauRows) :
    stepTab (transposeRows T) r r.length le_rfl = transposeRows (T ++ [r]) := by
  cases T with
  | nil =>
    refine List.ext_getElem (by simp [stepTab, length_transposeRows]) fun j hj1 hj2 ↦ ?_
    have hjr : j < r.length := by simpa [stepTab] using hj1
    rw [getElem_transposeRows ([] ++ [r]) hj2, List.nil_append]
    simp only [stepTab, List.getElem_ofFn]
    rw [dite_eq_left hjr]; simp [List.getElem?_eq_getElem hjr]
  | cons row rows =>
    have hlen_le : r.length ≤ row.length := by
      have hpw := List.sortedGE_iff_pairwise.mp hTab.sortedGE_map_length
      rw [List.map_append, List.pairwise_append] at hpw
      exact hpw.2.2 row.length (by simp) r.length (by simp)
    refine List.ext_getElem (by simp [stepTab, length_transposeRows, hlen_le]) fun j hj1 hj2 ↦ ?_
    have hj_row : j < row.length := by simpa [stepTab, length_transposeRows, hlen_le] using hj1
    rw [getElem_transposeRows (row :: rows ++ [r]) hj2, List.filterMap_append]
    simp only [stepTab, List.getElem_ofFn]
    by_cases hjr : j < r.length
    · rw [dite_eq_left hjr, getD_transposeRows (row :: rows) (by simpa using hj_row)]
      simp [List.getElem?_eq_getElem hjr]
    · rw [dite_eq_right hjr, getD_transposeRows (row :: rows) (by simpa using hj_row)]
      simp [List.getElem?_eq_none (not_lt.mp hjr)]

private lemma foldl_rowInsert_reverse_eq_stepTab {α : Type*} [LinearOrder α]
    (U₀ : List (List α)) (r : List α) (hr : r.SortedLT)
    (hbound : ∀ (j : ℕ) (hj : j < r.length), ∀ u ∈ U₀.getD j [], u < r[j])
    (t : ℕ) (ht : t ≤ r.length) :
    (r.reverse.take t).foldl (fun U x ↦ TauCeti.rowInsert x U) U₀ = stepTab U₀ r t ht := by
  induction t with
  | zero => simp [stepTab_zero]
  | succ t ih =>
    rw [List.take_succ_eq_append_getElem (by simpa using ht), List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih (Nat.le_of_lt ht), List.getElem_reverse]
    simpa [show r.length - (t + 1) = r.length - 1 - t by omega] using
      rowInsert_stepTab_drop U₀ r hr hbound t ht 0 (Nat.zero_le t)

/-- Folding `TauCeti.rowInsert` over the reversed row reading word of a distinct-entry tableau
`T` produces its transpose `transposeRows T`. -/
theorem foldl_rowInsert_reverse_rowWordRows_eq_transposeRows {α : Type*} [LinearOrder α]
    {T : List (List α)} (hT : T.IsTableauRows) (hnodup : T.flatten.Nodup) :
    (rowWordRows T).reverse.foldl (fun U x ↦ TauCeti.rowInsert x U) [] = transposeRows T := by
  induction T using List.reverseRecOn with
  | nil => simp
  | append_singleton T r ih =>
    have hT' : T.IsTableauRows := ⟨fun h ↦ hT.nil_notMem (List.mem_append_left _ h),
       fun s hs ↦ hT.sortedLE s (List.mem_append_left _ hs),
       (List.isChain_append.mp hT.isChain).1⟩
    rw [List.flatten_append, List.nodup_append] at hnodup
    have hr_lt : r.SortedLT :=
      (hT.sortedLE r (by simp)).sortedLT_of_nodup (by simpa using hnodup.2.1)
    have habove : ∀ s ∈ T, s.IsRowAbove r :=
      fun s hs ↦ (List.pairwise_append.mp hT.isChain.pairwise).2.2 s hs r (by simp)
    have hbound : ∀ (j : ℕ) (hj : j < r.length), ∀ u ∈ (transposeRows T).getD j [], u < r[j] := by
      intro j hj u hu; cases T with
      | nil => simp at hu
      | cons row rows =>
        rw [getD_transposeRows (row :: rows)
          (by simpa using hj.trans_le (habove row List.mem_cons_self).length_le)] at hu
        obtain ⟨s, hs, hsu⟩ := List.mem_filterMap.mp hu
        have hjs : j < s.length := by
          by_contra hle; rw [List.getElem?_eq_none (not_lt.mp hle)] at hsu; cases hsu
        rw [List.getElem?_eq_getElem hjs, Option.some.injEq] at hsu
        exact hsu ▸ (habove s hs).getElem_lt j hjs hj
    have hrw : rowWordRows (T ++ [r]) = r ++ rowWordRows T := by simp [rowWordRows]
    have htake : r.reverse.take r.length = r.reverse := List.take_of_length_le (by simp)
    rw [hrw, List.reverse_append, List.foldl_append, ih hT' hnodup.1, ← htake,
      foldl_rowInsert_reverse_eq_stepTab _ r hr_lt hbound r.length le_rfl]
    exact stepTab_length_eq_transposeRows_append T r hT

/-- **Schensted's reversal theorem**: for a word `w` without repeated letters, the insertion
tableau of `w.reverse` is the transpose of the insertion tableau of `w`. -/
theorem robinsonSchensted_reverse_fst {α : Type*} [LinearOrder α]
    (w : List α) (hw : w.Nodup) :
    (TauCeti.robinsonSchensted w.reverse).1 = transposeRows (TauCeti.robinsonSchensted w).1 := by
  have hkn : KnuthRel w.reverse (rowWordRows (TauCeti.robinsonSchensted w).1).reverse :=
    knuthRel_reverse (knuthRel_self_rowWordRows_robinsonSchensted w hw)
  rw [robinsonSchensted_fst_eq_of_knuthRel (List.nodup_reverse.mpr hw) hkn,
    robinsonSchensted_fst_eq_foldl]
  exact foldl_rowInsert_reverse_rowWordRows_eq_transposeRows
    (TauCeti.isTableauRows_robinsonSchensted_fst w)
    ((TauCeti.flatten_robinsonSchensted_fst_perm w).nodup_iff.mpr hw)

end TableauTranspose

section DecreasingSubsequencesAndAvoidance

/-- **Schensted's longest decreasing subsequence theorem** for words without repeated letters:
`w` contains a strictly decreasing subsequence of length `m` if and only if `m` is at most the
number of rows (height of the first column) of its insertion tableau. -/
theorem exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst
    {α : Type*} [LinearOrder α] (w : List α) (hw : w.Nodup) (m : ℕ) :
    (∃ s, s <+ w ∧ s.SortedGT ∧ s.length = m) ↔ m ≤ (TauCeti.robinsonSchensted w).1.length := by
  have hrev : (∃ s, s <+ w ∧ s.SortedGT ∧ s.length = m) ↔
      (∃ s, s <+ w.reverse ∧ s.SortedLT ∧ s.length = m) :=
    ⟨fun ⟨s, hs, hsort, _⟩ ↦ ⟨s.reverse, List.reverse_sublist.mpr hs, hsort.reverse, by simpa⟩,
     fun ⟨s, hs, hsort, _⟩ ↦
       ⟨s.reverse, by simpa using List.reverse_sublist.mpr hs, hsort.reverse, by simpa⟩⟩
  rw [hrev, TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
      w.reverse (List.nodup_reverse.mpr hw) m, robinsonSchensted_reverse_fst w hw,
    length_headD_transposeRows (TauCeti.isTableauRows_robinsonSchensted_fst w)]

private lemma exists_sublist_of_sublist_map {α β : Type*} {f : α → β} {s : List β}
    {l : List α} (h : s <+ l.map f) : ∃ t, t <+ l ∧ t.map f = s := by
  induction l generalizing s with
  | nil => simp only [List.map_nil, List.sublist_nil] at h; subst h; exact ⟨[], .slnil, rfl⟩
  | cons a l ih =>
    simp only [List.map_cons] at h; cases h with
    | cons _ h' => obtain ⟨t, ht, rfl⟩ := ih h'; exact ⟨t, .cons a ht, rfl⟩
    | cons_cons _ h' => obtain ⟨t, ht, rfl⟩ := ih h'; exact ⟨a :: t, .cons_cons a ht, rfl⟩

private lemma exists_sublist_ofFn_pairwise_iff (n m : ℕ) (σ : Equiv.Perm (Fin n))
    (r : Fin n → Fin n → Prop) :
    (∃ U : Finset (Fin n), U.card = m ∧ ∀ a ∈ U, ∀ b ∈ U, a < b → r (σ a) (σ b)) ↔
      (∃ s, s <+ List.ofFn σ ∧ s.Pairwise r ∧ s.length = m) := by
  constructor
  · rintro ⟨U, hU, hr⟩; let l : List (Fin n) := U.sort (· ≤ ·)
    have hl_sort : l.SortedLT :=
      (List.sortedLE_iff_pairwise.mpr (U.pairwise_sort (· ≤ ·))).sortedLT_of_nodup
        (U.sort_nodup (· ≤ ·))
    have hl_sub : l <+ List.finRange n := List.sublist_of_subperm_of_sortedLE
      (List.subperm_of_subset hl_sort.nodup fun a _ ↦ List.mem_finRange a)
      hl_sort.sortedLE (List.sortedLT_finRange n).sortedLE
    refine ⟨l.map σ, List.ofFn_eq_map (f := σ) ▸ hl_sub.map σ, ?_, by simp [l, hU]⟩
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij; rw [List.getElem_map, List.getElem_map]
    exact hr _ ((U.mem_sort (· ≤ ·)).mp (List.getElem_mem (List.length_map (f := σ) ▸ hi)))
      _ ((U.mem_sort (· ≤ ·)).mp (List.getElem_mem (List.length_map (f := σ) ▸ hj)))
      (hl_sort.getElem_lt_getElem_of_lt hij)
  · rintro ⟨s, hs, hsort, hlen⟩; rw [List.ofFn_eq_map] at hs
    obtain ⟨t, ht, rfl⟩ := exists_sublist_of_sublist_map hs
    have ht_sort : t.SortedLT := sortedLT_sublist ht (List.sortedLT_finRange n)
    refine ⟨t.toFinset, by rw [List.toFinset_card_of_nodup ht_sort.nodup]; simpa using hlen,
      fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_toFinset] at ha hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hget := (List.pairwise_iff_getElem.mp hsort) i j
      (by simpa using hi) (by simpa using hj) (ht_sort.getElem_lt_getElem_iff.mp hab)
    simpa only [List.getElem_map] using hget

private lemma rowLen_zero_ofPartition_rsk {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen 0 =
      ((TauCeti.robinsonSchensted (List.ofFn σ)).1.headD []).length := by
  rw [← YoungDiagram.getD_rowLens, Equiv.Perm.rowLens_ofPartition_rsk_apply]
  cases (TauCeti.robinsonSchensted (List.ofFn σ)).1 <;> simp

private lemma colLen_zero_ofPartition_rsk {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).colLen 0 =
      (TauCeti.robinsonSchensted (List.ofFn σ)).1.length := by
  rw [← YoungDiagram.length_rowLens, Equiv.Perm.rowLens_ofPartition_rsk_apply, List.length_map]

/-- A permutation `σ ∈ S_n` avoids `12⋯(k₀ + 1)` if and only if the first row of its RSK shape
has length at most `k₀`. -/
theorem mem_avInc_iff_rowLen_le (n k₀ : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ ∈ avInc n (k₀ + 1) ↔ (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen 0 ≤ k₀ := by
  have h1 : (∃ U : Finset (Fin n), U.card = k₀ + 1 ∧ StrictMonoOn σ U) ↔
      (∃ s, s <+ List.ofFn σ ∧ s.SortedLT ∧ s.length = k₀ + 1) := by
    simpa [StrictMonoOn, Finset.mem_coe, List.sortedLT_iff_pairwise] using
      exists_sublist_ofFn_pairwise_iff n (k₀ + 1) σ (· < ·)
  rw [mem_avInc, h1,
    TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
      (List.ofFn σ) (List.nodup_ofFn.mpr σ.injective) (k₀ + 1), ← rowLen_zero_ofPartition_rsk]
  omega

/-- A permutation `σ ∈ S_n` avoids `(ℓ + 1)ℓ⋯1` if and only if the first column of its RSK shape
has length at most `ℓ`. -/
theorem mem_avDec_iff_colLen_le (n ℓ : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ ∈ avDec n (ℓ + 1) ↔ (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).colLen 0 ≤ ℓ := by
  have h1 : (∃ U : Finset (Fin n), U.card = ℓ + 1 ∧ StrictAntiOn σ U) ↔
      (∃ s, s <+ List.ofFn σ ∧ s.SortedGT ∧ s.length = ℓ + 1) := by
    simpa [StrictAntiOn, Finset.mem_coe, List.sortedGT_iff_pairwise] using
      exists_sublist_ofFn_pairwise_iff n (ℓ + 1) σ (· > ·)
  rw [mem_avDec, h1,
    exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst
      (List.ofFn σ) (List.nodup_ofFn.mpr σ.injective) (ℓ + 1), ← colLen_zero_ofPartition_rsk]
  omega

private lemma card_filter_rsk_fst_eq (n : ℕ) (μ : n.Partition) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (TauCeti.rsk n σ).1 = μ).card =
      TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  classical
  let ν : YoungDiagram.SizedYoungDiagram n :=
    ⟨YoungDiagram.ofPartition μ, YoungDiagram.card_ofPartition μ⟩
  have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (TauCeti.rsk n σ).1 = μ) =
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ YoungDiagram.rskShape n σ = ν := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ Subtype.ext (by simp [YoungDiagram.rskShape_val, ν, h]), fun h ↦ ?_⟩
    have h' := congrArg Subtype.val h; simp only [YoungDiagram.rskShape_val, ν] at h'
    exact YoungDiagram.ofPartition_injective h'
  rw [hfilt]; have hcard := YoungDiagram.card_filter_rskShape_eq n ν
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard

/-- Enumerating permutations avoiding `(k₀ + 1)k₀⋯1` and `12⋯(ℓ + 1)` by RSK shapes. -/
theorem card_avDec_inter_avInc (n k₀ ℓ : ℕ) :
    (avDec n (k₀ + 1) ∩ avInc n (ℓ + 1)).card =
      ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦
          (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀ ∧
          (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ),
        TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  classical
  let S : Finset n.Partition := Finset.univ.filter fun μ : n.Partition ↦
    (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀ ∧ (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ
  have heq : avDec n (k₀ + 1) ∩ avInc n (ℓ + 1) =
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (TauCeti.rsk n σ).1 ∈ S := by
    ext σ; simp only [Finset.mem_inter, mem_avDec_iff_colLen_le, mem_avInc_iff_rowLen_le,
      Finset.mem_filter, Finset.mem_univ, true_and, S]
  rw [heq, Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (TauCeti.rsk n σ).1 ∈ S)
    (f := fun σ : Equiv.Perm (Fin n) ↦ (TauCeti.rsk n σ).1) (t := S)
    fun σ hσ ↦ (Finset.mem_filter.mp hσ).2]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hsub : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        (TauCeti.rsk n σ).1 ∈ S).filter (fun σ ↦ (TauCeti.rsk n σ).1 = μ) =
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (TauCeti.rsk n σ).1 = μ := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hμ, h⟩⟩
  rw [hsub, card_filter_rsk_fst_eq]

/-- **Theorem `thm.num-avoid2` (`rooksn.tex` lines 6187–6229)**: the number of permutations in
`S_n` avoiding both `12⋯(k₀ + 1)` and `(ℓ + 1)ℓ⋯1` equals
`∑_{λ ⊢ n, ℓ(λ) ≤ k₀, λ₁ ≤ ℓ} (f^λ)^2`. -/
theorem card_avInc_inter_avDec (n k₀ ℓ : ℕ) :
    (avInc n (k₀ + 1) ∩ avDec n (ℓ + 1)).card =
      ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦
          (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀ ∧
          (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ),
        TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  have hbij : (avInc n (k₀ + 1) ∩ avDec n (ℓ + 1)).card =
      (avDec n (k₀ + 1) ∩ avInc n (ℓ + 1)).card := by
    refine Finset.card_nbij' (fun w ↦ revPerm n * w) (fun w ↦ revPerm n * w)
      (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun _ _ ↦ by simp [← mul_assoc])
      (fun _ _ ↦ by simp [← mul_assoc])
    · rw [Finset.mem_coe, Finset.mem_inter] at hw ⊢
      exact ⟨mem_avInc_iff_revPerm_mul_mem_avDec.mp hw.1,
        mem_avDec_iff_revPerm_mul_mem_avInc.mp hw.2⟩
    · rw [Finset.mem_coe, Finset.mem_inter] at hw ⊢
      exact ⟨mem_avDec_iff_revPerm_mul_mem_avInc.mp hw.1,
        mem_avInc_iff_revPerm_mul_mem_avDec.mp hw.2⟩
  rw [hbij, card_avDec_inter_avInc]

end DecreasingSubsequencesAndAvoidance

end Papers.arxiv_2507_22386
