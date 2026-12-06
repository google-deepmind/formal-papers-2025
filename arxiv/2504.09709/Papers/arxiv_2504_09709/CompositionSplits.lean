module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Ekaterina A. Vassilieva, "A
   permutation based approach to the $q$-deformation of the Dynkin Operator", arXiv:2504.09709,
   https://arxiv.org/abs/2504.09709v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09709.Compositions

/-!
# Splitting Identities, Last-Part Cutoffs, and Adjacent-Part Merges

This module develops structural properties of `compSplit`, `compSplitRight`, and
`subsetSplitRight` from `Papers.arxiv_2504_09709.Compositions`, including last-part bounds on
descent compositions and adjacent-part merges `mergeAdj` under erasing a cut point. All results
in this module rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Splitting properties**: `compSplit_length`, `compSplit_getElem_ne_nil`,
  `compSplit_getElem_compWeight`, `compSplit_self`, `compSplitRight_self`,
  `subsetSplitRight_self`, `descentSetToComp_ne_nil_of_pos`, `descentSetToComp_empty`,
  `getLast_compSplitRight_eq`, `getLast_mem_subsetSplitRight`, `subsetSplitRight_empty_right`.
- **Last-part cutoff**: `n_sub_lt_getLast_descentSetToComp_iff`.
- **Adjacent-part merge**: `mergeAdj`, `mergeAdj_zero`, `mergeAdj_succ`, `compWeight_mergeAdj`,
  `length_mergeAdj`, `mergeAdj_eq_take_drop`, `cutPoint`, `cutPoint_val`, `cutPoint_mem`,
  `descentSetToComp_erase_cutPoint`, `mem_subsetSplitRight_of_cutPoint_mem`,
  `prod_map_subsetSplitRight_erase_cutPoint`.

## Source correspondence

Compiled source `20241107GrinbergVassilieva.tex`
(`arXiv:2504.09709`):
- Section 1.1 (lines 179–187): `compSplit_self`, `compSplitRight_self`, `subsetSplitRight_self`,
  `getLast_compSplitRight_eq`, `getLast_mem_subsetSplitRight`, `subsetSplitRight_empty_right`.
- Section 2.1–2.2 (`thm.vnk`, `thm.vnq`, lines 408, 515–525):
  `n_sub_lt_getLast_descentSetToComp_iff`.
- Section 3.3 (`corollary.rank`, lines 683–704): `mergeAdj`, `cutPoint`,
  `descentSetToComp_erase_cutPoint`, `mem_subsetSplitRight_of_cutPoint_mem`,
  `prod_map_subsetSplitRight_erase_cutPoint`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_09709

open Finset

/-! ### 1. Basic Splitting and Descent-Composition Properties -/

section BasicSplitProperties

private theorem getLast_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (h₁ : l₁ ≠ [])
    (h₂ : l₂ ≠ []) : l₁.getLast h₁ = l₂.getLast h₂ := by
  subst h; rfl

private theorem getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

private theorem prefix_eq_of_compWeight_eq :
    ∀ {p₁ p₂ s₁ s₂ : List ℕ+},
      p₁ ++ s₁ = p₂ ++ s₂ → NSym.compWeight p₁ = NSym.compWeight p₂ → p₁ = p₂ ∧ s₁ = s₂
  | [], [], _, _, hcat, _ => ⟨rfl, hcat⟩
  | [], b :: _, _, _, _, hw => by
      simp only [NSym.compWeight_nil, NSym.compWeight_cons] at hw; have := b.pos; omega
  | a :: _, [], _, _, _, hw => by
      simp only [NSym.compWeight_nil, NSym.compWeight_cons] at hw; have := a.pos; omega
  | a :: p₁, b :: p₂, s₁, s₂, hcat, hw => by
      simp only [List.cons_append, List.cons.injEq] at hcat
      obtain ⟨rfl, htail⟩ := hcat
      simp only [NSym.compWeight_cons, Nat.add_left_cancel_iff] at hw
      obtain ⟨hp, hs⟩ := prefix_eq_of_compWeight_eq htail hw
      exact ⟨congrArg (a :: ·) hp, hs⟩

private theorem flatten_ne_nil_of_mem_ne_nil :
    ∀ {L : List (List ℕ+)}, L ≠ [] → (∀ p ∈ L, p ≠ []) → L.flatten ≠ []
  | [], hL, _ => absurd rfl hL
  | p :: _, _, hne => fun hf ↦ by
      simp only [List.flatten_cons, List.append_eq_nil_iff] at hf
      exact hne p (List.mem_cons_self ..) hf.1

private theorem getLast_getLast_eq_getLast_flatten :
    ∀ {L : List (List ℕ+)} (hL : L ≠ []) (hne : ∀ p ∈ L, p ≠ []) (hf : L.flatten ≠ []),
      (L.getLast hL).getLast (hne _ (List.getLast_mem hL)) = L.flatten.getLast hf
  | [], hL, _, _ => absurd rfl hL
  | [p], _, hne, hf => getLast_eq_of_eq (by simp) (hne p (List.mem_cons_self ..)) hf
  | p :: q :: t, _, hne, hf => by
      have hqt : q :: t ≠ [] := List.cons_ne_nil _ _
      have hne_qt : ∀ r ∈ q :: t, r ≠ [] := fun r hr ↦ hne r (List.mem_cons_of_mem _ hr)
      have hf_qt : (q :: t).flatten ≠ [] := flatten_ne_nil_of_mem_ne_nil hqt hne_qt
      have ih := getLast_getLast_eq_getLast_flatten hqt hne_qt hf_qt
      have hfl : (p :: q :: t).flatten = p ++ (q :: t).flatten := List.flatten_cons
      have hne_app : p ++ (q :: t).flatten ≠ [] := List.append_ne_nil_of_right_ne_nil p hf_qt
      have hflat_gl : (p :: q :: t).flatten.getLast hf = (q :: t).flatten.getLast hf_qt :=
        (getLast_eq_of_eq hfl hf hne_app).trans (List.getLast_append_of_ne_nil hne_app hf_qt)
      exact (getLast_eq_of_eq (List.getLast_cons hqt) _ _).trans (ih.trans hflat_gl.symm)

private theorem flatten_map_singleton (α : List ℕ+) : (α.map (fun a ↦ [a])).flatten = α := by
  induction α with | nil => rfl | cons a t ih => simp [ih]

private theorem map_compWeight_map_singleton (α : List ℕ+) :
    (α.map (fun a ↦ [a])).map NSym.compWeight = α.map PNat.val := by
  induction α with | nil => rfl | cons a t ih => simp [ih]

private theorem compWeight_flatten_eq_sum_map :
    ∀ L : List (List ℕ+), NSym.compWeight L.flatten = (L.map NSym.compWeight).sum
  | [] => by simp
  | p :: t => by simp [NSym.compWeight_append, compWeight_flatten_eq_sum_map t]

private theorem sum_take_map_val (β : List ℕ+) (r : ℕ) :
    ((β.map PNat.val).take r).sum = NSym.compWeight (β.take r) := by
  induction β generalizing r with
  | nil => simp
  | cons b t ih => cases r <;> simp [NSym.compWeight_cons, ih]

/-- When `NSym.Coarsens α β`, the splitting `compSplit α β` has the same length as `β`. -/
theorem compSplit_length {α β : List ℕ+} (h : NSym.Coarsens α β) :
    (compSplit α β).length = β.length := by
  simpa using congrArg List.length (compSplit_map_compWeight h)

/-- Every block of `compSplit α β` is nonempty when `NSym.Coarsens α β`. -/
theorem compSplit_getElem_ne_nil {α β : List ℕ+} (h : NSym.Coarsens α β) {i : ℕ}
    (hi : i < (compSplit α β).length) : (compSplit α β)[i] ≠ [] :=
  mem_compSplit_ne_nil h (List.getElem_mem hi)

/-- Each block of `compSplit α β` has weight equal to the corresponding part of `β`. -/
theorem compSplit_getElem_compWeight {α β : List ℕ+} (h : NSym.Coarsens α β) {i : ℕ}
    (hi : i < (compSplit α β).length) (hiβ : i < β.length) :
    NSym.compWeight (compSplit α β)[i] = (β[i] : ℕ) := by
  have hw := congrArg (fun l : List ℕ ↦ l[i]?) (compSplit_map_compWeight h)
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiβ] using hw

/-- Splitting a composition `α` by itself yields the list of singleton blocks `[a]`. -/
theorem compSplit_self (α : List ℕ+) : compSplit α α = α.map (fun a ↦ [a]) := by
  have h := compSplit_eq_of_witness (map_compWeight_map_singleton α)
  rwa [flatten_map_singleton] at h

/-- Taking rightmost entries of `compSplit α α` recovers `α`. -/
theorem compSplitRight_self (α : List ℕ+) : compSplitRight α α = α := by
  rw [compSplitRight_def, compSplit_self]
  induction α with | nil => rfl | cons a t ih => simp [ih]

/-- For any subset `I`, `subsetSplitRight n I I` equals `DualEquivalence.descentSetToComp n I`. -/
theorem subsetSplitRight_self {n : ℕ} (I : Finset (Fin (n - 1))) :
    subsetSplitRight n I I = DualEquivalence.descentSetToComp n I := by
  rw [subsetSplitRight_of_subset Subset.rfl, compSplitRight_self]

/-- For `0 < n`, `DualEquivalence.descentSetToComp n I` is nonempty. -/
theorem descentSetToComp_ne_nil_of_pos {n : ℕ} (hn : 0 < n) (I : Finset (Fin (n - 1))) :
    DualEquivalence.descentSetToComp n I ≠ [] := fun h ↦ by
  have hw := DualEquivalence.compWeight_descentSetToComp n I
  rw [h, NSym.compWeight_nil] at hw
  omega

/-- For `0 < n`, the composition corresponding to the empty subset is `[⟨n, hn⟩]`. -/
theorem descentSetToComp_empty {n : ℕ} (hn : 0 < n) :
    DualEquivalence.descentSetToComp n ∅ = [⟨n, hn⟩] := by
  have hlen := length_descentSetToComp hn ∅
  rw [Finset.card_empty, zero_add] at hlen
  have hw := DualEquivalence.compWeight_descentSetToComp n ∅
  rcases hL : DualEquivalence.descentSetToComp n ∅ with _ | ⟨a, _ | ⟨b, u⟩⟩
  · simp [hL] at hlen
  · rw [hL, NSym.compWeight_singleton] at hw
    exact congrArg (· :: []) (PNat.eq hw)
  · simp [hL] at hlen

/-- The last entry of `compSplitRight α β` equals the last entry of `α`. -/
theorem getLast_compSplitRight_eq {α β : List ℕ+} (h : NSym.Coarsens α β) (hα : α ≠ [])
    (hβ : β ≠ []) :
    (compSplitRight α β).getLast (compSplitRight_ne_nil_of_nonempty h hβ) = α.getLast hα := by
  let L := compSplit α β
  have hlen : L.length = β.length := compSplit_length h
  have hL : L ≠ [] := fun hemp ↦ by
    rw [hemp, List.length_nil] at hlen
    exact hβ (List.length_eq_zero_iff.mp hlen.symm)
  have hne : ∀ p ∈ L, p ≠ [] := fun p hp ↦ mem_compSplit_ne_nil h hp
  have hflat : L.flatten = α := compSplit_flatten h
  have hRne := compSplitRight_ne_nil_of_nonempty h hβ
  have hRlen : (compSplitRight α β).length = β.length := length_compSplitRight h
  have hiR : (compSplitRight α β).length - 1 < (compSplitRight α β).length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hRne) Nat.one_pos
  have hiL : (compSplitRight α β).length - 1 < L.length := by
    rw [hRlen, hlen]; exact Nat.sub_lt (List.length_pos_of_ne_nil hβ) Nat.one_pos
  rw [List.getLast_eq_getElem hRne, compSplitRight_getElem h _ hiR hiL]
  have hlast_idx : L[(compSplitRight α β).length - 1]'hiL = L.getLast hL := by
    have hidx : (compSplitRight α β).length - 1 = L.length - 1 := by rw [hRlen, hlen]
    simp only [hidx, List.getLast_eq_getElem hL]
  have hf : L.flatten ≠ [] := hflat.symm ▸ hα
  exact (getLast_eq_of_eq hlast_idx _ _).trans
    ((getLast_getLast_eq_getLast_flatten hL hne hf).trans (getLast_eq_of_eq hflat hf hα))

/-- When `I ⊆ K` and `0 < n`, the last part of `descentSetToComp n K` belongs to
`subsetSplitRight n K I`. -/
theorem getLast_mem_subsetSplitRight {n : ℕ} (hn : 0 < n) {I K : Finset (Fin (n - 1))}
    (hIK : I ⊆ K) :
    (DualEquivalence.descentSetToComp n K).getLast (descentSetToComp_ne_nil_of_pos hn K) ∈
      subsetSplitRight n K I := by
  have href := (subset_iff_coarsens_descentSetToComp K I).mp hIK
  have hI := descentSetToComp_ne_nil_of_pos hn I
  rw [subsetSplitRight_of_subset hIK,
    ← getLast_compSplitRight_eq href (descentSetToComp_ne_nil_of_pos hn K) hI]
  exact List.getLast_mem (compSplitRight_ne_nil_of_nonempty href hI)

/-- When `0 < n`, `subsetSplitRight n K ∅` is the singleton of the last part of
`descentSetToComp n K`. -/
theorem subsetSplitRight_empty_right {n : ℕ} (hn : 0 < n) (K : Finset (Fin (n - 1))) :
    subsetSplitRight n K ∅ =
      [(DualEquivalence.descentSetToComp n K).getLast (descentSetToComp_ne_nil_of_pos hn K)] := by
  have hsub : (∅ : Finset (Fin (n - 1))) ⊆ K := Finset.empty_subset K
  have hlen := length_subsetSplitRight hn hsub
  rw [Finset.card_empty, zero_add] at hlen
  have hne : subsetSplitRight n K ∅ ≠ [] := subsetSplitRight_ne_nil hn hsub
  have href := (subset_iff_coarsens_descentSetToComp K ∅).mp hsub
  have hE := descentSetToComp_ne_nil_of_pos hn ∅
  have hlast : (subsetSplitRight n K ∅).getLast hne =
      (DualEquivalence.descentSetToComp n K).getLast (descentSetToComp_ne_nil_of_pos hn K) :=
    (getLast_eq_of_eq (subsetSplitRight_of_subset hsub) hne
      (compSplitRight_ne_nil_of_nonempty href hE)).trans
      (getLast_compSplitRight_eq href (descentSetToComp_ne_nil_of_pos hn K) hE)
  rcases hL : subsetSplitRight n K ∅ with _ | ⟨x, _ | ⟨y, u⟩⟩
  · exact absurd hL hne
  · have hx : x = (subsetSplitRight n K ∅).getLast hne :=
      getLast_eq_of_eq hL.symm (List.cons_ne_nil _ _) hne
    rw [hx, hlast]
  · simp [hL] at hlen

end BasicSplitProperties

/-! ### 2. Cutoff Inequality on the Last Part -/

section LastPartCutoff

/-- For `1 ≤ k ≤ n`, every element of `J` has `j.1 + 1 < k` if and only if the last part of
`DualEquivalence.descentSetToComp n J` exceeds `n - k`. -/
theorem n_sub_lt_getLast_descentSetToComp_iff {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (J : Finset (Fin (n - 1))) :
    (∀ j ∈ J, j.1 + 1 < k) ↔
      n - k < ((DualEquivalence.descentSetToComp n J).getLast
        (descentSetToComp_ne_nil_of_pos hn J) : ℕ) := by
  let α := DualEquivalence.descentSetToComp n J
  have hne : α ≠ [] := descentSetToComp_ne_nil_of_pos hn J
  have hlen : α.length = J.card + 1 := length_descentSetToComp hn J
  have hw : NSym.compWeight α = n := DualEquivalence.compWeight_descentSetToComp n J
  have hsplit : α.take (α.length - 1) ++ [α.getLast hne] = α := by
    rw [← List.dropLast_eq_take]; exact List.dropLast_append_getLast hne
  have hsum : NSym.compWeight (α.take (α.length - 1)) + (α.getLast hne : ℕ) = n := by
    conv_rhs => rw [← hw, ← hsplit]
    rw [NSym.compWeight_append, NSym.compWeight_singleton]
  have hcut : k ≤ NSym.compWeight (α.take (α.length - 1)) ↔
      (J.filter (fun j : Fin (n - 1) ↦ j.1 + 1 < k)).card < J.card := by
    have hk0 : k ≠ 0 := by omega
    have hlen1 : α.length - 1 = J.card := by omega
    simpa only [hk0, false_or, hlen1] using
      DualEquivalence.le_compWeight_take_descentSetToComp_iff J (α.length - 1) k hkn
  have hlt_iff : n - k < (α.getLast hne : ℕ) ↔
      ¬ k ≤ NSym.compWeight (α.take (α.length - 1)) := by omega
  rw [hlt_iff, hcut, not_lt]
  exact ⟨fun hJ ↦ by rw [Finset.filter_true_of_mem hJ], fun hcard j hj ↦ by
    have hfilt := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ J) hcard
    rw [← hfilt, Finset.mem_filter] at hj
    exact hj.2⟩

end LastPartCutoff

/-! ### 3. Adjacent-Part Merge and Erasing a Cut Point -/

section MergeAdjAndCutPoint

/-- Merge parts at indices `m` and `m + 1` of a composition `α` by adding them together.
Returns `α` unchanged if `m + 1 ≥ α.length`. -/
@[nolint defsWithUnderscore]
def mergeAdj : List ℕ+ → ℕ → List ℕ+
  | a :: b :: t, 0 => (a + b) :: t
  | a :: t, m + 1 => a :: mergeAdj t m
  | α, _ => α

/-- Merging the empty composition returns the empty composition. -/
@[simp] theorem mergeAdj_nil (m : ℕ) : mergeAdj [] m = [] := by cases m <;> rfl

/-- Merging a singleton composition returns the singleton composition. -/
@[simp] theorem mergeAdj_singleton (a : ℕ+) (m : ℕ) : mergeAdj [a] m = [a] := by cases m <;> rfl

/-- Merging at index `0` adds the first two parts of a composition. -/
@[simp] theorem mergeAdj_zero (a b : ℕ+) (t : List ℕ+) :
    mergeAdj (a :: b :: t) 0 = (a + b) :: t := by simp [mergeAdj]

/-- Merging at index `m + 1` preserves the head and merges at index `m` in the tail. -/
@[simp] theorem mergeAdj_succ (a : ℕ+) (t : List ℕ+) (m : ℕ) :
    mergeAdj (a :: t) (m + 1) = a :: mergeAdj t m := by simp [mergeAdj]

/-- Merging adjacent parts preserves the total weight of a composition. -/
@[simp]
theorem compWeight_mergeAdj (α : List ℕ+) (m : ℕ) :
    NSym.compWeight (mergeAdj α m) = NSym.compWeight α := by
  induction α generalizing m with
  | nil => simp
  | cons a t ih =>
      cases m with
      | zero => cases t <;> simp [NSym.compWeight_cons]; omega
      | succ m => simp [NSym.compWeight_cons, ih]

/-- When `m + 1 < α.length`, `mergeAdj α m` has length `α.length - 1`. -/
theorem length_mergeAdj {α : List ℕ+} {m : ℕ} (hm : m + 1 < α.length) :
    (mergeAdj α m).length = α.length - 1 := by
  induction α generalizing m with
  | nil => simp at hm
  | cons a t ih =>
      cases m with
      | zero => cases t with | nil => simp at hm | cons b u => simp
      | succ m =>
          simp only [List.length_cons] at hm
          rw [mergeAdj_succ, List.length_cons, ih (by omega), List.length_cons]
          omega

/-- Explicit `take`/`drop` decomposition of `mergeAdj α m` when `m + 1 < α.length`. -/
theorem mergeAdj_eq_take_drop {α : List ℕ+} {m : ℕ} (hm : m + 1 < α.length) :
    mergeAdj α m =
      α.take m ++ [α[m]'(Nat.lt_of_succ_lt hm) + α[m + 1]] ++ α.drop (m + 2) := by
  induction α generalizing m with
  | nil => simp at hm
  | cons a t ih =>
      cases m with
      | zero => cases t with | nil => simp at hm | cons b u => simp
      | succ m =>
          simp only [List.length_cons] at hm
          simp only [mergeAdj_succ, List.take_succ_cons, List.cons_append, List.getElem_cons_succ,
            List.drop_succ_cons]
          exact congrArg (a :: ·) (ih (by omega))

private theorem compWeight_take_mergeAdj_le :
    ∀ {α : List ℕ+} {m r : ℕ}, m + 1 < α.length → r ≤ m →
      NSym.compWeight ((mergeAdj α m).take r) = NSym.compWeight (α.take r)
  | [], _, _, hm, _ => by simp at hm
  | _ :: _, 0, 0, _, _ => by simp
  | _ :: _, 0, _ + 1, _, hr => by omega
  | _ :: _, _ + 1, 0, _, _ => by simp
  | a :: t, m + 1, r + 1, hm, hr => by
      simp only [List.length_cons] at hm
      rw [mergeAdj_succ, List.take_succ_cons, List.take_succ_cons, NSym.compWeight_cons,
        NSym.compWeight_cons, compWeight_take_mergeAdj_le (by omega) (by omega)]

private theorem compWeight_take_mergeAdj_ge :
    ∀ {α : List ℕ+} {m r : ℕ}, m + 1 < α.length → m + 1 ≤ r →
      NSym.compWeight ((mergeAdj α m).take r) = NSym.compWeight (α.take (r + 1))
  | [], _, _, hm, _ => by simp at hm
  | _ :: [], 0, _, hm, _ => by simp at hm
  | _ :: _ :: _, 0, 0, _, hr => by omega
  | a :: b :: t, 0, r + 1, _, _ => by
      simp only [mergeAdj_zero, List.take_succ_cons, NSym.compWeight_cons, PNat.add_coe]; omega
  | _ :: _, _ + 1, 0, _, hr => by omega
  | a :: t, m + 1, r + 1, hm, hr => by
      simp only [List.length_cons] at hm
      rw [mergeAdj_succ, List.take_succ_cons, List.take_succ_cons, NSym.compWeight_cons,
        NSym.compWeight_cons, compWeight_take_mergeAdj_ge (by omega) (by omega)]

private theorem compWeight_take_strictMono :
    ∀ {α : List ℕ+} {r₁ r₂ : ℕ}, r₁ < r₂ → r₂ ≤ α.length →
      NSym.compWeight (α.take r₁) < NSym.compWeight (α.take r₂)
  | [], _, _, h12, h2 => by simp at h2; omega
  | a :: _, 0, _ + 1, _, _ => by simp [NSym.compWeight_cons]
  | a :: _, _ + 1, _ + 1, h12, h2 => by
      simp only [List.length_cons] at h2
      simp only [List.take_succ_cons, NSym.compWeight_cons]
      exact Nat.add_lt_add_left (compWeight_take_strictMono (by omega) (by omega)) (a : ℕ)
  | _ :: _, _, 0, h12, _ => by omega

private theorem compWeight_take_pos_lt {α : List ℕ+} {r : ℕ} (hr1 : 1 ≤ r) (hr : r < α.length) :
    1 ≤ NSym.compWeight (α.take r) ∧ NSym.compWeight (α.take r) < NSym.compWeight α :=
  ⟨Nat.succ_le_of_lt (by
      simpa using compWeight_take_strictMono (α := α) (r₁ := 0) (r₂ := r) (by omega) (by omega)),
   by simpa using compWeight_take_strictMono (α := α) (r₁ := r) (r₂ := α.length) hr le_rfl⟩

private theorem mem_iff_exists_compWeight_take_bounds {n : ℕ} (I : Finset (Fin (n - 1)))
    (j : Fin (n - 1)) :
    j ∈ I ↔
      ∃ k : ℕ, 1 ≤ k ∧ k < (DualEquivalence.descentSetToComp n I).length ∧
        NSym.compWeight ((DualEquivalence.descentSetToComp n I).take k) = j.1 + 1 := by
  let α := DualEquivalence.descentSetToComp n I
  have hw : NSym.compWeight α = n := DualEquivalence.compWeight_descentSetToComp n I
  conv_lhs => rw [← DualEquivalence.compToDescentSet_descentSetToComp n I, Finset.mem_map]
  constructor
  · rintro ⟨j', hj', hjj⟩
    obtain ⟨k, hk1, hklt, hsum⟩ := DualEquivalence.mem_compToDescentSet_iff.mp hj'
    have hv : j'.1 = j.1 := congrArg Fin.val hjj
    exact ⟨k, hk1, hklt, by omega⟩
  · rintro ⟨k, hk1, hklt, hsum⟩
    exact ⟨⟨j.1, by rw [hw]; exact j.2⟩,
      DualEquivalence.mem_compToDescentSet_iff.mpr ⟨k, hk1, hklt, hsum⟩, Fin.ext rfl⟩

/-- The element of `Fin (n - 1)` separating parts `m` and `m + 1` in
`DualEquivalence.descentSetToComp n K`. -/
@[nolint defsWithUnderscore]
def cutPoint {n : ℕ} (K : Finset (Fin (n - 1))) (m : ℕ)
    (hm : m + 1 < (DualEquivalence.descentSetToComp n K).length) : Fin (n - 1) :=
  ⟨NSym.compWeight ((DualEquivalence.descentSetToComp n K).take (m + 1)) - 1, by
    have hbounds := compWeight_take_pos_lt (by omega : 1 ≤ m + 1) hm
    rw [DualEquivalence.compWeight_descentSetToComp] at hbounds
    omega⟩

/-- The `1`-indexed partial sum corresponding to `cutPoint K m hm` is the weight of the first
`m + 1` parts of `DualEquivalence.descentSetToComp n K`. -/
theorem cutPoint_val {n : ℕ} (K : Finset (Fin (n - 1))) (m : ℕ)
    (hm : m + 1 < (DualEquivalence.descentSetToComp n K).length) :
    (cutPoint K m hm).1 + 1 =
      NSym.compWeight ((DualEquivalence.descentSetToComp n K).take (m + 1)) := by
  have hpos := (compWeight_take_pos_lt (by omega : 1 ≤ m + 1) hm).1
  change NSym.compWeight ((DualEquivalence.descentSetToComp n K).take (m + 1)) - 1 + 1 = _
  omega

/-- The cut point between parts `m` and `m + 1` of `DualEquivalence.descentSetToComp n K`
belongs to `K`. -/
theorem cutPoint_mem {n : ℕ} (K : Finset (Fin (n - 1))) (m : ℕ)
    (hm : m + 1 < (DualEquivalence.descentSetToComp n K).length) :
    cutPoint K m hm ∈ K :=
  (mem_iff_exists_compWeight_take_bounds K (cutPoint K m hm)).mpr
    ⟨m + 1, by omega, hm, (cutPoint_val K m hm).symm⟩

/-- Erasing `cutPoint K m hm` from `K` merges parts `m` and `m + 1` of
`DualEquivalence.descentSetToComp n K`. -/
theorem descentSetToComp_erase_cutPoint {n : ℕ} (K : Finset (Fin (n - 1))) (m : ℕ)
    (hm : m + 1 < (DualEquivalence.descentSetToComp n K).length) :
    DualEquivalence.descentSetToComp n (K.erase (cutPoint K m hm)) =
      mergeAdj (DualEquivalence.descentSetToComp n K) m := by
  let α := DualEquivalence.descentSetToComp n K
  let β := mergeAdj α m
  have hmα : m + 1 < α.length := hm
  have hwα : NSym.compWeight α = n := DualEquivalence.compWeight_descentSetToComp n K
  have hwβ : NSym.compWeight β = n := (compWeight_mergeAdj α m).trans hwα
  have hlenβ : β.length = α.length - 1 := length_mergeAdj hmα
  have hβ_eq : DualEquivalence.descentSetToComp n ((DualEquivalence.compToDescentSet β).map
      (finCongr (by rw [hwβ])).toEmbedding) = β := by
    rw [DualEquivalence.descentSetToComp_map_finCongr hwβ,
      DualEquivalence.descentSetToComp_compToDescentSet]
  suffices hset : K.erase (cutPoint K m hm) =
      (DualEquivalence.compToDescentSet β).map (finCongr (by rw [hwβ])).toEmbedding by
    rw [hset, hβ_eq]
  ext x
  rw [Finset.mem_erase, mem_iff_exists_compWeight_take_bounds]
  simp only [Finset.mem_map, DualEquivalence.mem_compToDescentSet_iff, Equiv.toEmbedding_apply]
  have hcv : (cutPoint K m hm).1 + 1 = NSym.compWeight (α.take (m + 1)) := cutPoint_val K m hm
  constructor
  · rintro ⟨hxne, k, hk1, hklt, hsum⟩
    have hkltα : k < α.length := hklt
    have hsumα : NSym.compWeight (α.take k) = x.1 + 1 := hsum
    have hkne : k ≠ m + 1 := fun hkm ↦ hxne (Fin.ext (by rw [hkm] at hsumα; omega))
    rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
    · refine ⟨⟨x.1, by rw [hwβ]; exact x.2⟩, ⟨k, hk1, by rw [hlenβ]; omega, ?_⟩, Fin.ext rfl⟩
      rw [compWeight_take_mergeAdj_le hmα (by omega)]; exact hsumα
    · refine ⟨⟨x.1, by rw [hwβ]; exact x.2⟩,
        ⟨k - 1, by omega, by rw [hlenβ]; omega, ?_⟩, Fin.ext rfl⟩
      rw [compWeight_take_mergeAdj_ge hmα (by omega), show k - 1 + 1 = k by omega]; exact hsumα
  · rintro ⟨x', ⟨r, hr1, hrlt, hsum⟩, hxx⟩
    have hxv : x'.1 = x.1 := congrArg Fin.val hxx
    have hrltα : r < α.length - 1 := hlenβ ▸ hrlt
    rw [hxv] at hsum
    rcases le_or_gt r m with hrm | hmr
    · have hltm := compWeight_take_strictMono (α := α) (by omega : r < m + 1) hmα.le
      rw [compWeight_take_mergeAdj_le hmα hrm] at hsum
      refine ⟨fun hxeq ↦ by have := congrArg Fin.val hxeq; omega, r, hr1, by omega, hsum⟩
    · have hgt := compWeight_take_strictMono (α := α) (by omega : m + 1 < r + 1) (by omega)
      rw [compWeight_take_mergeAdj_ge hmα hmr] at hsum
      exact ⟨fun hxeq ↦ by have := congrArg Fin.val hxeq; omega,
        r + 1, by omega, show r + 1 < α.length by omega, hsum⟩

/-- If `I ⊆ K` contains `cutPoint K m hm`, then the `m`-th part of
`DualEquivalence.descentSetToComp n K` appears in `subsetSplitRight n K I`. -/
theorem mem_subsetSplitRight_of_cutPoint_mem {n : ℕ} (hn : 0 < n)
    {I K : Finset (Fin (n - 1))} (hIK : I ⊆ K) {m : ℕ}
    (hm : m + 1 < (DualEquivalence.descentSetToComp n K).length)
    (hj : cutPoint K m hm ∈ I) :
    (DualEquivalence.descentSetToComp n K)[m]'(by omega) ∈ subsetSplitRight n K I := by
  let α := DualEquivalence.descentSetToComp n K
  let β := DualEquivalence.descentSetToComp n I
  have hmα : m + 1 < α.length := hm
  have hRef : NSym.Coarsens α β := (subset_iff_coarsens_descentSetToComp K I).mp hIK
  let L := compSplit α β
  have hflat : L.flatten = α := compSplit_flatten hRef
  have hLw : L.map NSym.compWeight = β.map PNat.val := compSplit_map_compWeight hRef
  have hLlen : L.length = β.length := compSplit_length hRef
  have hne : ∀ p ∈ L, p ≠ [] := fun p hp ↦ mem_compSplit_ne_nil hRef hp
  obtain ⟨r, hr1, hrlt, hrsum⟩ := (mem_iff_exists_compWeight_take_bounds I (cutPoint K m hm)).mp hj
  have hrltβ : r < β.length := hrlt
  have htake_w : NSym.compWeight (β.take r) = NSym.compWeight (α.take (m + 1)) := by
    simpa [cutPoint_val K m hm] using hrsum
  have hw_take : NSym.compWeight ((L.take r).flatten) = NSym.compWeight (α.take (m + 1)) := by
    rw [compWeight_flatten_eq_sum_map, List.map_take, hLw, sum_take_map_val, htake_w]
  have hcat : (L.take r).flatten ++ (L.drop r).flatten = α.take (m + 1) ++ α.drop (m + 1) := by
    rw [← List.flatten_append, List.take_append_drop, hflat, List.take_append_drop]
  have htake_flat : (L.take r).flatten = α.take (m + 1) :=
    (prefix_eq_of_compWeight_eq hcat hw_take).1
  have hMne : L.take r ≠ [] := List.ne_nil_of_length_pos (by simp [hLlen]; omega)
  have hMmem : ∀ p ∈ L.take r, p ≠ [] := fun p hp ↦ hne p (List.mem_of_mem_take hp)
  have hfne : (L.take r).flatten ≠ [] := flatten_ne_nil_of_mem_ne_nil hMne hMmem
  have htake_ne : α.take (m + 1) ≠ [] := by
    rw [ne_eq, List.take_eq_nil_iff]
    intro h
    rcases h with h0 | h0
    · omega
    · exact descentSetToComp_ne_nil_of_pos hn K h0
  have hgl_alpha : (α.take (m + 1)).getLast htake_ne = α[m]'(by omega) := by
    have hidx : (α.take (m + 1)).length - 1 = m := by simp; omega
    rw [List.getLast_eq_getElem htake_ne]; simp only [hidx, List.getElem_take]
  have hMgl : (L.take r).getLast hMne = L[r - 1]'(by omega) := by
    rw [List.getLast_eq_getElem hMne]
    simp only [List.length_take_of_le (by omega : r ≤ L.length), List.getElem_take]
  have hiR : r - 1 < (compSplitRight α β).length := by
    rw [length_compSplitRight hRef]; omega
  have helem : α[m]'(by omega) = (compSplitRight α β)[r - 1]'hiR := by
    have hrL : r - 1 < L.length := by rw [hLlen]; omega
    rw [compSplitRight_getElem hRef (r - 1) hiR hrL, ← hgl_alpha]
    exact ((getLast_eq_of_eq hMgl.symm _ _).trans
      ((getLast_getLast_eq_getLast_flatten hMne hMmem hfne).trans
        (getLast_eq_of_eq htake_flat hfne htake_ne))).symm
  rw [subsetSplitRight_of_subset hIK, helem]
  exact List.getElem_mem hiR

private theorem mergeAdj_append_left :
    ∀ (p u : List ℕ+) {m : ℕ}, m + 1 < p.length → mergeAdj p m ++ u = mergeAdj (p ++ u) m
  | [], _, _, hm => by simp at hm
  | [_], _, 0, hm => by simp at hm
  | _ :: _ :: _, _, 0, _ => by simp
  | a :: t, u, m + 1, hm => by
      simp only [List.length_cons] at hm
      rw [mergeAdj_succ, List.cons_append, List.cons_append, mergeAdj_succ,
        mergeAdj_append_left t u (by omega)]

private theorem append_mergeAdj_right :
    ∀ (p u : List ℕ+) {m : ℕ}, p.length ≤ m → p ++ mergeAdj u (m - p.length) = mergeAdj (p ++ u) m
  | [], _, _, _ => by simp
  | a :: p, u, m, hm => by
      simp only [List.length_cons] at hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [List.cons_append, mergeAdj_succ, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact congrArg (a :: ·) (append_mergeAdj_right p u (by omega))

private theorem getElem_cons_flatten_left (p : List ℕ+) (t : List (List ℕ+)) {i : ℕ}
    (h1 : i < p.length) (h2 : i < (p :: t).flatten.length) :
    p[i]'h1 = (p :: t).flatten[i]'h2 := by
  have hlen : i < (p ++ t.flatten).length := by simpa [List.flatten_cons] using h2
  exact (List.getElem_append_left h1 (h' := hlen)).symm.trans
    (getElem_eq_of_eq List.flatten_cons.symm hlen h2)

private theorem getElem_cons_flatten_right (p : List ℕ+) (t : List (List ℕ+)) {i : ℕ}
    (hle : p.length ≤ i) (h1 : i - p.length < t.flatten.length)
    (h2 : i < (p :: t).flatten.length) :
    t.flatten[i - p.length]'h1 = (p :: t).flatten[i]'h2 := by
  have hlen : i < (p ++ t.flatten).length := by simpa [List.flatten_cons] using h2
  exact (List.getElem_append_right hle (h₂ := hlen)).symm.trans
    (getElem_eq_of_eq List.flatten_cons.symm hlen h2)

private theorem exists_split_mergeAdj_of_flatten :
    ∀ {L : List (List ℕ+)} {α : List ℕ+} {m : ℕ},
      L.flatten = α → ∀ (hm : m + 1 < α.length),
      (∀ r : ℕ, (L.take r).flatten.length ≠ m + 1) →
      ∃ (L₁ L₂ : List (List ℕ+)) (p : List ℕ+) (pos : ℕ) (hpos : pos + 1 < p.length),
        L = L₁ ++ p :: L₂ ∧
        (L₁ ++ mergeAdj p pos :: L₂).flatten = mergeAdj α m ∧
        p[pos]'(Nat.lt_of_succ_lt hpos) = α[m]'(Nat.lt_of_succ_lt hm) ∧
        p[pos + 1] = α[m + 1]
  | [], α, m, hflat, hm, _ => by simp only [List.flatten_nil] at hflat; subst hflat; simp at hm
  | p :: t, α, m, hflat, hm, hno => by
      subst hflat
      have hne1 : p.length ≠ m + 1 := by simpa using hno 1
      rcases Nat.lt_or_gt_of_ne hne1 with hlt | hgt
      · have hpt : p.length ≤ m := by omega
        have hmt : m - p.length + 1 < t.flatten.length := by
          simp only [List.flatten_cons, List.length_append] at hm; omega
        have hno_t : ∀ r : ℕ, (t.take r).flatten.length ≠ m - p.length + 1 := fun r hr ↦ by
          have h1 := hno (r + 1)
          simp only [List.take_succ_cons, List.flatten_cons, List.length_append] at h1; omega
        obtain ⟨L₁', L₂, q, pos, hpos, ht, hmer, hq1, hq2⟩ :=
          exists_split_mergeAdj_of_flatten rfl hmt hno_t
        refine ⟨p :: L₁', L₂, q, pos, hpos, by simp [ht], ?_, ?_, ?_⟩
        · simp only [List.cons_append, List.flatten_cons, hmer]
          exact append_mergeAdj_right p t.flatten hpt
        · exact hq1.trans (getElem_cons_flatten_right p t hpt _ _)
        · have hidx : m - p.length + 1 = m + 1 - p.length := by omega
          have hstep : t.flatten[m - p.length + 1]'hmt =
              t.flatten[m + 1 - p.length]'(by omega) := by simp [hidx]
          exact hq2.trans (hstep.trans (getElem_cons_flatten_right p t (by omega) _ _))
      · refine ⟨[], t, p, m, hgt, rfl, ?_, ?_, ?_⟩
        · simp only [List.nil_append, List.flatten_cons]
          exact mergeAdj_append_left p t.flatten hgt
        · exact getElem_cons_flatten_left p t (Nat.lt_of_succ_lt hgt) _
        · exact getElem_cons_flatten_left p t hgt _

private theorem getLast_mergeAdj_cases :
    ∀ {p : List ℕ+} {pos : ℕ} (hpos : pos + 1 < p.length)
      (hp : p ≠ []) (hp' : mergeAdj p pos ≠ []),
      (mergeAdj p pos).getLast hp' = p.getLast hp ∨
        ((mergeAdj p pos).getLast hp' = p[pos]'(Nat.lt_of_succ_lt hpos) + p[pos + 1] ∧
          p.getLast hp = p[pos + 1])
  | [], _, hpos, _, _ => by simp at hpos
  | [_], 0, hpos, _, _ => by simp at hpos
  | [_, _], 0, _, _, _ => Or.inr ⟨rfl, rfl⟩
  | _ :: _ :: _ :: _, 0, _, _, _ => Or.inl rfl
  | a :: t, pos + 1, hpos, hp, hp' => by
      simp only [List.length_cons] at hpos
      have hpost : pos + 1 < t.length := by omega
      have ht : t ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hmt : mergeAdj t pos ≠ [] := fun h0 ↦ by
        have := length_mergeAdj hpost; rw [h0, List.length_nil] at this; omega
      have hL : (mergeAdj (a :: t) (pos + 1)).getLast hp' = (mergeAdj t pos).getLast hmt := by
        simp only [mergeAdj_succ]; exact List.getLast_cons hmt
      have hR : (a :: t).getLast hp = t.getLast ht := List.getLast_cons ht
      rcases getLast_mergeAdj_cases hpost ht hmt with h1 | ⟨h1, h2⟩
      · exact Or.inl (by rw [hL, hR, h1])
      · exact Or.inr (by rw [hL, hR, h1, h2]; simp)

/-- When `I ⊆ K.erase (cutPoint K m hm)` and `f` agrees on `α[m] + α[m + 1]` and `α[m + 1]`,
mapping `f` over `subsetSplitRight n _ I` yields the same product on `K.erase (cutPoint K m hm)`
as on `K`. -/
theorem prod_map_subsetSplitRight_erase_cutPoint {R : Type*} [CommMonoid R] {n : ℕ}
    (hn : 0 < n) (f : ℕ+ → R) {I K : Finset (Fin (n - 1))} {m : ℕ}
    (hm : m + 1 < (DualEquivalence.descentSetToComp n K).length)
    (hIK' : I ⊆ K.erase (cutPoint K m hm))
    (hf : f ((DualEquivalence.descentSetToComp n K)[m]'(by omega) +
        (DualEquivalence.descentSetToComp n K)[m + 1]) =
      f (DualEquivalence.descentSetToComp n K)[m + 1]) :
    ((subsetSplitRight n (K.erase (cutPoint K m hm)) I).map f).prod =
      ((subsetSplitRight n K I).map f).prod := by
  let α := DualEquivalence.descentSetToComp n K
  let β := DualEquivalence.descentSetToComp n I
  let K' := K.erase (cutPoint K m hm)
  have hmα : m + 1 < α.length := hm
  have hIK : I ⊆ K := hIK'.trans (Finset.erase_subset _ _)
  have hjnot : cutPoint K m hm ∉ I := fun hj ↦ (Finset.mem_erase.mp (hIK' hj)).1 rfl
  have hRef : NSym.Coarsens α β := (subset_iff_coarsens_descentSetToComp K I).mp hIK
  have hRef' : NSym.Coarsens (mergeAdj α m) β := by
    rw [← descentSetToComp_erase_cutPoint K m hm]
    exact (subset_iff_coarsens_descentSetToComp K' I).mp hIK'
  let L := compSplit α β
  have hflat : L.flatten = α := compSplit_flatten hRef
  have hLw : L.map NSym.compWeight = β.map PNat.val := compSplit_map_compWeight hRef
  have hno : ∀ r : ℕ, (L.take r).flatten.length ≠ m + 1 := fun r hr ↦ by
    have htake_eq : (L.take r).flatten = α.take (m + 1) := by
      have hcat : (L.take r).flatten ++ (L.drop r).flatten = α := by
        rw [← List.flatten_append, List.take_append_drop, hflat]
      have hpref := congrArg (List.take (m + 1)) hcat
      rwa [List.take_append_of_le_length hr.ge, List.take_of_length_le hr.le] at hpref
    have hcv : (cutPoint K m hm).1 + 1 = NSym.compWeight (α.take (m + 1)) := cutPoint_val K m hm
    have hbr : NSym.compWeight (β.take r) = (cutPoint K m hm).1 + 1 := by
      rw [← sum_take_map_val, ← hLw, ← List.map_take, ← compWeight_flatten_eq_sum_map,
        htake_eq, hcv]
    have hwα : NSym.compWeight α = n := DualEquivalence.compWeight_descentSetToComp n K
    have hbounds := compWeight_take_pos_lt (by omega : 1 ≤ m + 1) hmα
    have hβw : NSym.compWeight β = n := DualEquivalence.compWeight_descentSetToComp n I
    have hr1 : 1 ≤ r := by cases r with | zero => simp at hbr | succ _ => omega
    have hrlt : r < β.length := by
      by_contra hge
      rw [List.take_of_length_le (not_lt.mp hge), hβw] at hbr
      omega
    exact hjnot ((mem_iff_exists_compWeight_take_bounds I (cutPoint K m hm)).mpr
      ⟨r, hr1, hrlt, hbr⟩)
  obtain ⟨L₁, L₂, p, pos, hpos, hL_eq, hmer_flat, hp1, hp2⟩ :=
    exists_split_mergeAdj_of_flatten hflat hmα hno
  let L' := L₁ ++ mergeAdj p pos :: L₂
  have hL'w : L'.map NSym.compWeight = β.map PNat.val := by rw [← hLw, hL_eq]; simp [L']
  have hcomp' : compSplit (mergeAdj α m) β = L' := by
    rw [← hmer_flat]; exact compSplit_eq_of_witness hL'w
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmp_ne : mergeAdj p pos ≠ [] := fun h0 ↦ by
    have := length_mergeAdj hpos; rw [h0, List.length_nil] at this; omega
  have hgl_f : f ((mergeAdj p pos).getLast hmp_ne) = f (p.getLast hp_ne) := by
    rcases getLast_mergeAdj_cases hpos hp_ne hmp_ne with h1 | ⟨h1, h2⟩
    · rw [h1]
    · rw [h1, h2, hp1, hp2]; exact hf
  have hK' : DualEquivalence.descentSetToComp n K' = mergeAdj α m :=
    descentSetToComp_erase_cutPoint K m hm
  refine congrArg List.prod (List.ext_getElem
    (by rw [List.length_map, List.length_map, length_subsetSplitRight hn hIK',
      length_subsetSplitRight hn hIK]) fun i hi1 hi2 ↦ ?_)
  rw [List.getElem_map, List.getElem_map]
  have hsub1 : subsetSplitRight n K' I = compSplitRight (mergeAdj α m) β := by
    rw [subsetSplitRight_of_subset hIK', hK']
  have hsub2 : subsetSplitRight n K I = compSplitRight α β := subsetSplitRight_of_subset hIK
  have hi1' : i < (compSplitRight (mergeAdj α m) β).length := by rw [← hsub1]; simpa using hi1
  have hi2' : i < (compSplitRight α β).length := by rw [← hsub2]; simpa using hi2
  have hiL' : i < (compSplit (mergeAdj α m) β).length := by
    rw [hcomp']; simpa [L', hL_eq] using
      (show i < L.length by rw [compSplit_length hRef, ← length_compSplitRight hRef]; exact hi2')
  have hiL : i < L.length := by
    rw [compSplit_length hRef, ← length_compSplitRight hRef]; exact hi2'
  rw [getElem_eq_of_eq hsub1 _ hi1', getElem_eq_of_eq hsub2 _ hi2',
    compSplitRight_getElem hRef' i hi1' hiL', compSplitRight_getElem hRef i hi2' hiL]
  rcases lt_trichotomy i L₁.length with hlt | rfl | hgt
  · have h1 : (compSplit (mergeAdj α m) β)[i]'hiL' = L₁[i] :=
      (getElem_eq_of_eq hcomp' hiL' (by rw [← hcomp']; exact hiL')).trans
        (List.getElem_append_left hlt)
    have h2 : L[i]'hiL = L₁[i] :=
      (getElem_eq_of_eq hL_eq hiL (by rw [← hL_eq]; exact hiL)).trans
        (List.getElem_append_left hlt)
    exact congrArg f (getLast_eq_of_eq (h1.trans h2.symm) _ _)
  · have h1 : (compSplit (mergeAdj α m) β)[L₁.length]'hiL' = mergeAdj p pos :=
      (getElem_eq_of_eq hcomp' hiL' (by rw [← hcomp']; exact hiL')).trans (by simp [L'])
    have h2 : L[L₁.length]'hiL = p :=
      (getElem_eq_of_eq hL_eq hiL (by rw [← hL_eq]; exact hiL)).trans (by simp)
    exact ((congrArg f (getLast_eq_of_eq h1 _ hmp_ne)).trans hgl_f).trans
      (congrArg f (getLast_eq_of_eq h2.symm hp_ne _))
  · obtain ⟨k, hk⟩ : ∃ k, i - L₁.length = k + 1 := ⟨i - L₁.length - 1, by omega⟩
    have hge : L₁.length ≤ i := hgt.le
    have h1 : (compSplit (mergeAdj α m) β)[i]'hiL' = L₂[k]'(by
        have := hiL'; rw [hcomp'] at this; simp only [L', List.length_append,
          List.length_cons] at this; omega) :=
      (getElem_eq_of_eq hcomp' hiL' (by rw [← hcomp']; exact hiL')).trans
        (by rw [List.getElem_append_right hge]; simp [hk])
    have h2 : L[i]'hiL = L₂[k]'(by
        have := hiL; rw [hL_eq] at this; simp only [List.length_append,
          List.length_cons] at this; omega) :=
      (getElem_eq_of_eq hL_eq hiL (by rw [← hL_eq]; exact hiL)).trans
        (by rw [List.getElem_append_right hge]; simp [hk])
    exact congrArg f (getLast_eq_of_eq (h1.trans h2.symm) _ _)

end MergeAdjAndCutPoint

end Papers.arxiv_2504_09709
