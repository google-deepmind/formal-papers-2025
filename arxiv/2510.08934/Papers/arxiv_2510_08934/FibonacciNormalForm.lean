module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Rosko, "On the Golden Ratio and
   Stable Self-Application", arXiv:2510.08934 (v3), https://arxiv.org/abs/2510.08934v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Primrec.Arithmetic
public import PaperLib.Computability.Primrec.Zeckendorf
public import PaperLib.Data.Nat.Zeckendorf

/-!
# Shifted Fibonacci Normal Forms and Primitive Recursive Normalization

Formalization of Section 2.4 of Milan Rosko, *On the
Golden Ratio and Stable Self-Application* (`arXiv:2510.08934v3`).

## Main declarations

- `Papers.arxiv_2510_08934.shiftedFib`: shifted Fibonacci sequence `F_1 = 1, F_2 = 2,
  F_{i+2} = F_{i+1} + F_i` realized as `Nat.fib (i + 1)`.
- `Papers.arxiv_2510_08934.fibWordVal`: value `⟨ε⟩_F = ∑_{j=0}^{k-1} ε_j F_{j+1}` of a finite
  binary word `ε : List Bool`.
- `Papers.arxiv_2510_08934.IsNonadjacentFibWord`: nonadjacency predicate (`ε_i ε_{i+1} = 0`).
- `Papers.arxiv_2510_08934.IsCanonicalFibWord`,
  `Papers.arxiv_2510_08934.IsZeckendorfWord`: canonical binary words with no trailing zeros,
  making the nonadjacent Fibonacci representation unique.
- `Papers.arxiv_2510_08934.fibNormalize`, `Papers.arxiv_2510_08934.fibWordNormalize`,
  `Papers.arxiv_2510_08934.unique_zeckendorfWord`,
  `Papers.arxiv_2510_08934.zeckendorfWordEquiv`: greedy Zeckendorf binary-word normalization,
  uniqueness, and bijection `ℕ ≃ {w : List Bool // IsZeckendorfWord w}`.
- `Papers.arxiv_2510_08934.primrec_fibNormalize`,
  `Papers.arxiv_2510_08934.primrec_fibWordNormalize`,
  `Papers.arxiv_2510_08934.primrecRel_isZeckendorfRepOf`: Proposition (Arithmetical
  suitability): Fibonacci normalization and the Zeckendorf representation relation on binary words
  are primitive recursive.
- `Papers.arxiv_2510_08934.nonadjacent_trailing_zero_nonunique_witness`,
  `Papers.arxiv_2510_08934.not_unique_nonadjacentFibWord`,
  `Papers.arxiv_2510_08934.not_unique_nonadjacentFibWord_forall`: counterexample and disproofs
  showing trailing zeros break uniqueness when not excluded.

## Source correspondence

- `content.tex`: shifted Fibonacci recurrence, binary
  word evaluation `⟨ε⟩_F`, nonadjacency, Zeckendorf representation, and Proposition (Arithmetical
  suitability).

## Formalization Notes

- Uniqueness in `content.tex` requires canonical binary
  words without trailing zeros (`IsCanonicalFibWord`), documented in
  `README.md#formalization-notes`, witnessed by
  `nonadjacent_trailing_zero_nonunique_witness`, and refuted in unguarded form by
  `Papers.arxiv_2510_08934.not_unique_nonadjacentFibWord` and
  `Papers.arxiv_2510_08934.not_unique_nonadjacentFibWord_forall`.
-/

public section

namespace Papers.arxiv_2510_08934

/-! ### Shifted Fibonacci Sequence and Binary Word Evaluation -/

/-- Shifted Fibonacci sequence satisfying `F_1 = 1`, `F_2 = 2`, and `F_{i+2} = F_{i+1} + F_i`. -/
@[nolint defsWithUnderscore]
def shiftedFib (i : ℕ) : ℕ := Nat.fib (i + 1)

/-- Definitional unfolding of `shiftedFib`. -/
theorem shiftedFib_def (i : ℕ) : shiftedFib i = Nat.fib (i + 1) := by rfl

/-- Base value `F_1 = 1`. -/
@[simp]
theorem shiftedFib_one : shiftedFib 1 = 1 := by simp [shiftedFib_def, Nat.fib_two]

/-- Base value `F_2 = 2`. -/
@[simp]
theorem shiftedFib_two : shiftedFib 2 = 2 := by
  simp [shiftedFib_def, Nat.fib_add_two, Nat.fib_one]

/-- Recurrence `F_{i+2} = F_{i+1} + F_i` for `shiftedFib`. -/
theorem shiftedFib_add_two (i : ℕ) :
    shiftedFib (i + 2) = shiftedFib (i + 1) + shiftedFib i := by
  simp only [shiftedFib_def]
  rw [show i + 2 + 1 = (i + 1) + 2 by omega, Nat.fib_add_two, add_comm]

/-- Fibonacci word evaluation `⟨ε⟩_F = ∑_{j=0}^{k-1} ε_j F_{j+1}` on `ε : List Bool`. -/
@[nolint defsWithUnderscore]
def fibWordVal (w : List Bool) : ℕ :=
  ∑ j ∈ Finset.range w.length, if w.getD j false then shiftedFib (j + 1) else 0

/-- Definitional unfolding of `fibWordVal`. -/
theorem fibWordVal_def (w : List Bool) :
    fibWordVal w =
      ∑ j ∈ Finset.range w.length, if w.getD j false then shiftedFib (j + 1) else 0 := by
  rfl

/-- The empty word represents `0`. -/
@[simp]
theorem fibWordVal_nil : fibWordVal [] = 0 := by simp [fibWordVal_def]

/-- Nonadjacency of a finite binary word: no two consecutive digits are both `1` (`true`). -/
@[nolint defsWithUnderscore]
def IsNonadjacentFibWord (w : List Bool) : Prop :=
  ∀ i : ℕ, i + 1 < w.length → ¬ (w.getD i false = true ∧ w.getD (i + 1) false = true)

/-- Definitional unfolding of `IsNonadjacentFibWord`. -/
theorem isNonadjacentFibWord_def (w : List Bool) :
    IsNonadjacentFibWord w =
      ∀ i : ℕ, i + 1 < w.length → ¬ (w.getD i false = true ∧ w.getD (i + 1) false = true) := by
  rfl

/-- Multiplicative form `ε_i * ε_{i+1} = 0` of `IsNonadjacentFibWord`. -/
theorem isNonadjacentFibWord_iff_mul (w : List Bool) :
    IsNonadjacentFibWord w ↔
      ∀ i : ℕ, i + 1 < w.length → (w.getD i false).toNat * (w.getD (i + 1) false).toNat = 0 := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ⟨h1, h2⟩ ↦ ?_⟩
  · have hnot := h i hi
    cases hb1 : w.getD i false <;> cases hb2 : w.getD (i + 1) false <;> simp_all
  · have hmul := h i hi
    rw [h1, h2] at hmul
    simp at hmul

/-- The empty binary word is nonadjacent. -/
@[simp]
theorem isNonadjacentFibWord_nil : IsNonadjacentFibWord [] := by
  intro i hi
  simp at hi

/-- Every singleton binary word is nonadjacent. -/
@[simp]
theorem isNonadjacentFibWord_singleton (b : Bool) : IsNonadjacentFibWord [b] := by
  intro i hi
  simp at hi

/-- Canonical trailing-zero exclusion: a binary word is either empty or ends with `true`. -/
@[nolint defsWithUnderscore]
def IsCanonicalFibWord (w : List Bool) : Prop :=
  w = [] ∨ w.getLast? = some true

/-- Definitional unfolding of `IsCanonicalFibWord`. -/
theorem isCanonicalFibWord_def (w : List Bool) :
    IsCanonicalFibWord w = (w = [] ∨ w.getLast? = some true) := by
  rfl

/-- Canonical Zeckendorf binary words: nonadjacent and free of trailing zeros. -/
@[nolint defsWithUnderscore]
def IsZeckendorfWord (w : List Bool) : Prop :=
  IsNonadjacentFibWord w ∧ IsCanonicalFibWord w

/-- Definitional unfolding of `IsZeckendorfWord`. -/
theorem isZeckendorfWord_def (w : List Bool) :
    IsZeckendorfWord w = (IsNonadjacentFibWord w ∧ IsCanonicalFibWord w) := by
  rfl

/-! ### Bridge to `Nat.zeckendorf` and Bijection -/

private local instance instIsTransGapTwo : IsTrans ℕ fun a b ↦ b + 2 ≤ a :=
  ⟨fun _ _ _ _ _ ↦ by omega⟩

private def wordToIndices (w : List Bool) : List ℕ :=
  (((List.range w.length).filter (fun j ↦ w.getD j false)).reverse).map (· + 2)

private lemma list_sum_map_filter_range {n : ℕ} (p : ℕ → Bool) (f : ℕ → ℕ) :
    ((((List.range n).filter p).map f).sum) =
      ∑ j ∈ Finset.range n, if p j then f j else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    cases hp : p n <;> simp [hp]

private lemma fibWordVal_eq_wordToIndices_sum (w : List Bool) :
    fibWordVal w = ((wordToIndices w).map Nat.fib).sum := by
  rw [wordToIndices, List.map_map, List.map_reverse, List.sum_reverse]
  have hfn : (Nat.fib ∘ (· + 2)) = fun j ↦ Nat.fib (j + 2) := rfl
  rw [← List.map_map, List.map_map, hfn, list_sum_map_filter_range, fibWordVal_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases w.getD j false <;> simp [shiftedFib_def]

private lemma isChain_strictly_increasing_filter (l : List ℕ) (p : ℕ → Bool)
    (hl : l.Pairwise (· < ·)) :
    (l.filter p).Pairwise (· < ·) :=
  hl.filter p

private lemma isZeckendorfRep_wordToIndices {w : List Bool} (hw : IsNonadjacentFibWord w) :
    (wordToIndices w).IsZeckendorfRep := by
  let asc := (List.range w.length).filter (fun j ↦ w.getD j false)
  have hasc_lt : asc.Pairwise (· < ·) :=
    isChain_strictly_increasing_filter (List.range w.length) _ List.pairwise_lt_range
  have hasc_gap : asc.Pairwise (fun a b ↦ a + 2 ≤ b) := by
    rw [List.pairwise_iff_getElem]
    intro i k hi hk hik
    have hlt : asc[i] < asc[k] := (List.pairwise_iff_getElem.mp hasc_lt) i k hi hk hik
    by_contra! hle
    have heq : asc[k] = asc[i] + 1 := by omega
    have hmem_i : asc[i] ∈ asc := List.getElem_mem hi
    have hmem_k : asc[k] ∈ asc := List.getElem_mem hk
    have hfi := List.mem_filter.mp hmem_i
    have hfk := List.mem_filter.mp hmem_k
    have hk_lt : asc[k] < w.length := List.mem_range.mp hfk.1
    have hnot := hw asc[i] (by omega)
    have hbi : w.getD asc[i] false = true := hfi.2
    have hbk : w.getD asc[k] false = true := hfk.2
    rw [heq] at hbk
    exact hnot ⟨hbi, hbk⟩
  have hrev_gap : asc.reverse.Pairwise (fun a b ↦ b + 2 ≤ a) := by
    rw [List.pairwise_reverse]
    exact hasc_gap.imp fun h ↦ by omega
  have hmap_gap : (asc.reverse.map (· + 2)).Pairwise (fun a b ↦ b + 2 ≤ a) :=
    List.pairwise_map.mpr (hrev_gap.imp fun h ↦ by omega)
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
  refine ⟨hmap_gap, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  rw [wordToIndices] at ha
  simp only [List.mem_map] at ha
  rcases ha with ⟨j, _, rfl⟩
  omega

private lemma wordToIndices_eq_zeckendorf {w : List Bool} (hw : IsNonadjacentFibWord w) :
    wordToIndices w = (fibWordVal w).zeckendorf := by
  rw [fibWordVal_eq_wordToIndices_sum]
  exact (Nat.zeckendorf_sum_fib (isZeckendorfRep_wordToIndices hw)).symm

/-- Greedy Zeckendorf binary-word normalization of `n : ℕ`. -/
@[nolint defsWithUnderscore]
def fibNormalize (n : ℕ) : List Bool :=
  if n = 0 then []
  else (List.range (Nat.greatestFib n - 1)).map fun j ↦ decide (j + 2 ∈ n.zeckendorf)

/-- Definitional unfolding of `fibNormalize`. -/
theorem fibNormalize_def (n : ℕ) :
    fibNormalize n =
      if n = 0 then []
      else (List.range (Nat.greatestFib n - 1)).map fun j ↦ decide (j + 2 ∈ n.zeckendorf) := by
  rfl

/-- Normalization of `0` is the empty word `[]`. -/
@[simp]
theorem fibNormalize_zero : fibNormalize 0 = [] := by simp [fibNormalize_def]

/-- `fibNormalize n` is nonadjacent for every `n : ℕ`. -/
theorem isNonadjacentFibWord_fibNormalize (n : ℕ) : IsNonadjacentFibWord (fibNormalize n) := by
  by_cases hn : n = 0
  · subst hn; simp
  · intro i hi
    simp only [fibNormalize_def, hn, ↓reduceIte, List.length_map, List.length_range] at hi ⊢
    have hi0 : i < Nat.greatestFib n - 1 := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi0,
      List.getElem?_range hi, Option.map_some, Option.getD_some, decide_eq_true_eq]
    rintro ⟨h1, h2⟩
    have hpair := (Nat.isZeckendorfRep_zeckendorf n).pairwise_add_two_le
    rw [List.pairwise_iff_getElem] at hpair
    obtain ⟨idx1, hidx1, heq1⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨idx2, hidx2, heq2⟩ := List.mem_iff_getElem.mp h2
    rcases lt_trichotomy idx1 idx2 with hlt | rfl | hgt
    · have hgap := hpair idx1 idx2 hidx1 hidx2 hlt
      omega
    · omega
    · have hgap := hpair idx2 idx1 hidx2 hidx1 hgt
      omega

/-- `fibNormalize n` is canonical (has no trailing zeros) for every `n : ℕ`. -/
theorem isCanonicalFibWord_fibNormalize (n : ℕ) : IsCanonicalFibWord (fibNormalize n) := by
  by_cases hn : n = 0
  · subst hn; left; simp
  · right
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have h2le : 2 ≤ Nat.greatestFib n := Nat.le_greatestFib.mpr hnpos
    have hlen : (List.range (Nat.greatestFib n - 1)).length = Nat.greatestFib n - 1 :=
      List.length_range
    have hmem : Nat.greatestFib n ∈ n.zeckendorf := by
      rw [Nat.zeckendorf_of_pos hnpos]
      exact List.mem_cons_self
    simp only [fibNormalize_def, hn, ↓reduceIte]
    have hne : (List.range (Nat.greatestFib n - 1)).map
        (fun j ↦ decide (j + 2 ∈ n.zeckendorf)) ≠ [] := by
      apply List.ne_nil_of_length_pos
      simp only [List.length_map, hlen]
      omega
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]
    simp only [List.length_map, hlen, List.getElem_map, List.getElem_range, decide_eq_true_eq]
    rw [show Nat.greatestFib n - 1 - 1 + 2 = Nat.greatestFib n by omega]
    exact hmem

/-- `fibNormalize n` is a canonical Zeckendorf binary word for every `n : ℕ`. -/
theorem isZeckendorfWord_fibNormalize (n : ℕ) : IsZeckendorfWord (fibNormalize n) :=
  ⟨isNonadjacentFibWord_fibNormalize n, isCanonicalFibWord_fibNormalize n⟩

/-- Evaluating `fibNormalize n` recovers `n`. -/
@[simp]
theorem fibWordVal_fibNormalize (n : ℕ) : fibWordVal (fibNormalize n) = n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have h2le : 2 ≤ Nat.greatestFib n := Nat.le_greatestFib.mpr hnpos
    have hw_idx : wordToIndices (fibNormalize n) = n.zeckendorf := by
      have hsub : ∀ k ∈ n.zeckendorf, k ≤ Nat.greatestFib n := fun k hk ↦ by
        rcases eq_or_ne k (Nat.greatestFib n) with rfl | hne
        · exact le_rfl
        · rw [Nat.zeckendorf_of_pos hnpos] at hk
          rcases List.mem_cons.mp hk with rfl | hk'
          · exact False.elim (hne rfl)
          · have hpair := (Nat.isZeckendorfRep_zeckendorf n).pairwise_gt
            rw [Nat.zeckendorf_of_pos hnpos, List.pairwise_cons] at hpair
            exact (hpair.1 k hk').le
      have hge2 : ∀ k ∈ n.zeckendorf, 2 ≤ k := fun k hk ↦
        (Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem hk
      have hperm : ((wordToIndices (fibNormalize n))).Pairwise (· > ·) :=
        (isZeckendorfRep_wordToIndices (isNonadjacentFibWord_fibNormalize n)).pairwise_gt
      have hperm2 : n.zeckendorf.Pairwise (· > ·) :=
        (Nat.isZeckendorfRep_zeckendorf n).pairwise_gt
      have hmem_iff : ∀ k : ℕ, k ∈ wordToIndices (fibNormalize n) ↔ k ∈ n.zeckendorf := by
        intro k
        simp only [wordToIndices, List.mem_map, List.mem_reverse, List.mem_filter, List.mem_range,
          fibNormalize_def, hn, ↓reduceIte, List.length_map, List.length_range,
          List.getD_eq_getElem?_getD]
        constructor
        · rintro ⟨j, ⟨hj, htrue⟩, rfl⟩
          rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
            decide_eq_true_eq] at htrue
          exact htrue
        · intro hk
          have hk2 : 2 ≤ k := hge2 k hk
          have hk_le : k ≤ Nat.greatestFib n := hsub k hk
          refine ⟨k - 2, ⟨by omega, ?_⟩, by omega⟩
          rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
            Option.getD_some, decide_eq_true_eq]
          rwa [show k - 2 + 2 = k by omega]
      exact hperm.eq_of_mem_iff hperm2 hmem_iff
    rw [fibWordVal_eq_wordToIndices_sum, hw_idx, Nat.sum_zeckendorf_fib]

/-- Every canonical Zeckendorf binary word `w` equals `fibNormalize (fibWordVal w)`. -/
theorem eq_fibNormalize_of_isZeckendorfWord {w : List Bool} (hw : IsZeckendorfWord w) :
    w = fibNormalize (fibWordVal w) := by
  have hw_idx := wordToIndices_eq_zeckendorf hw.1
  rcases hw.2 with rfl | hlast
  · simp
  · have hw_ne : w ≠ [] := by
      intro h0; subst h0; simp at hlast
    have hpos_len : 0 < w.length := List.length_pos_of_ne_nil hw_ne
    have hlast_true : w[w.length - 1] = true := by
      rw [List.getLast?_eq_some_getLast hw_ne, Option.some.injEq] at hlast
      simpa [List.getLast_eq_getElem] using hlast
    have hlast_mem : w.length - 1 + 2 ∈ (fibWordVal w).zeckendorf := by
      rw [← hw_idx, wordToIndices, List.mem_map]
      refine ⟨w.length - 1, List.mem_reverse.mpr ?_, rfl⟩
      simp only [List.mem_filter, List.mem_range, List.getD_eq_getElem?_getD]
      refine ⟨by omega, ?_⟩
      simp [List.getElem?_eq_getElem (by omega : w.length - 1 < w.length), hlast_true]
    have hnpos : 0 < fibWordVal w := by
      rw [← Nat.sum_zeckendorf_fib (fibWordVal w)]
      have hpos_fib : 0 < Nat.fib (w.length - 1 + 2) := Nat.fib_pos.mpr (by omega)
      have hle_sum : Nat.fib (w.length - 1 + 2) ≤ ((fibWordVal w).zeckendorf.map Nat.fib).sum := by
        have hmem_map : Nat.fib (w.length - 1 + 2) ∈ (fibWordVal w).zeckendorf.map Nat.fib :=
          List.mem_map.mpr ⟨_, hlast_mem, rfl⟩
        generalize (fibWordVal w).zeckendorf.map Nat.fib = l at hmem_map ⊢
        induction l with
        | nil => simp at hmem_map
        | cons x xs ih =>
          rcases List.mem_cons.mp hmem_map with rfl | hmem
          · exact Nat.le_add_right _ _
          · exact (ih hmem).trans (Nat.le_add_left _ _)
      omega
    have hgf : Nat.greatestFib (fibWordVal w) = w.length - 1 + 2 := by
      have hmax : ∀ k ∈ (fibWordVal w).zeckendorf, k ≤ w.length - 1 + 2 := by
        intro k hk
        rw [← hw_idx, wordToIndices, List.mem_map] at hk
        rcases hk with ⟨j, hj, rfl⟩
        rw [List.mem_reverse, List.mem_filter, List.mem_range] at hj
        omega
      have hgf_mem : Nat.greatestFib (fibWordVal w) ∈ (fibWordVal w).zeckendorf := by
        rw [Nat.zeckendorf_of_pos hnpos]
        exact List.mem_cons_self
      have hpair := (Nat.isZeckendorfRep_zeckendorf (fibWordVal w)).pairwise_gt
      have hgf_ge : w.length - 1 + 2 ≤ Nat.greatestFib (fibWordVal w) := by
        rw [Nat.zeckendorf_of_pos hnpos] at hlast_mem
        rcases List.mem_cons.mp hlast_mem with heq | htail
        · exact heq.le
        · rw [Nat.zeckendorf_of_pos hnpos, List.pairwise_cons] at hpair
          exact (hpair.1 _ htail).le
      exact le_antisymm (hmax _ hgf_mem) hgf_ge
    apply List.ext_getElem
    · simp [fibNormalize_def, hnpos.ne', hgf]
      omega
    · intro j hj1 hj2
      simp only [fibNormalize_def, hnpos.ne', ↓reduceIte, List.getElem_map, List.getElem_range]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, ← hw_idx, wordToIndices, List.mem_map, List.mem_reverse,
        List.mem_filter, List.mem_range, List.getD_eq_getElem?_getD]
      constructor
      · intro hbj
        refine ⟨j, ⟨hj1, ?_⟩, rfl⟩
        simp [List.getElem?_eq_getElem hj1, hbj]
      · rintro ⟨j', ⟨hj', hget'⟩, heq⟩
        have hjeq : j' = j := by omega
        subst hjeq
        simpa [List.getElem?_eq_getElem hj'] using hget'

/-- Explicit bijection `ℕ ≃ {w : List Bool // IsZeckendorfWord w}` via `fibNormalize` and
`fibWordVal`. -/
@[nolint defsWithUnderscore]
def zeckendorfWordEquiv : ℕ ≃ {w : List Bool // IsZeckendorfWord w} where
  toFun n := ⟨fibNormalize n, isZeckendorfWord_fibNormalize n⟩
  invFun w := fibWordVal w.1
  left_inv n := fibWordVal_fibNormalize n
  right_inv w := Subtype.ext (eq_fibNormalize_of_isZeckendorfWord w.2).symm

/-- Forward evaluation of `zeckendorfWordEquiv`. -/
@[simp]
theorem zeckendorfWordEquiv_apply (n : ℕ) :
    (zeckendorfWordEquiv n : List Bool) = fibNormalize n := by
  rfl

/-- Inverse evaluation of `zeckendorfWordEquiv`. -/
@[simp]
theorem zeckendorfWordEquiv_symm_apply (w : {w : List Bool // IsZeckendorfWord w}) :
    zeckendorfWordEquiv.symm w = fibWordVal w.1 := by
  rfl

/-- Repaired Zeckendorf uniqueness under trailing-zero exclusion (`IsCanonicalFibWord`): every
`n : ℕ` has a unique canonical nonadjacent Fibonacci binary word representing it. -/
theorem unique_zeckendorfWord (n : ℕ) :
    ∃! w : List Bool, IsZeckendorfWord w ∧ fibWordVal w = n := by
  refine ⟨fibNormalize n, ⟨isZeckendorfWord_fibNormalize n, fibWordVal_fibNormalize n⟩, ?_⟩
  rintro w ⟨hw, hval⟩
  rw [eq_fibNormalize_of_isZeckendorfWord hw, hval]

/-- Normalizing an arbitrary binary word `w : List Bool` to its canonical Zeckendorf word. -/
@[nolint defsWithUnderscore]
def fibWordNormalize (w : List Bool) : List Bool :=
  fibNormalize (fibWordVal w)

/-- Definitional unfolding of `fibWordNormalize`. -/
theorem fibWordNormalize_def (w : List Bool) :
    fibWordNormalize w = fibNormalize (fibWordVal w) := by
  rfl

/-- `fibWordNormalize w` is a canonical Zeckendorf word preserving `fibWordVal`. -/
theorem isZeckendorfWord_fibWordNormalize (w : List Bool) :
    IsZeckendorfWord (fibWordNormalize w) ∧ fibWordVal (fibWordNormalize w) = fibWordVal w :=
  ⟨isZeckendorfWord_fibNormalize _, fibWordVal_fibNormalize _⟩

/-- `fibWordNormalize` is idempotent on all binary words. -/
theorem fibWordNormalize_idempotent (w : List Bool) :
    fibWordNormalize (fibWordNormalize w) = fibWordNormalize w := by
  simp [fibWordNormalize_def]

/-- Counterexample demonstrating that without canonical trailing-zero exclusion
(`IsCanonicalFibWord`), nonadjacent Fibonacci binary words representing `0` and `1` are not
unique. -/
theorem nonadjacent_trailing_zero_nonunique_witness :
    ([false] ≠ ([] : List Bool) ∧ IsNonadjacentFibWord [false] ∧ IsNonadjacentFibWord [] ∧
      fibWordVal [false] = 0 ∧ fibWordVal [] = 0) ∧
    ([true, false] ≠ ([true] : List Bool) ∧ IsNonadjacentFibWord [true, false] ∧
      IsNonadjacentFibWord [true] ∧ fibWordVal [true, false] = 1 ∧ fibWordVal [true] = 1) := by
  refine ⟨⟨by decide, isNonadjacentFibWord_singleton false, isNonadjacentFibWord_nil, ?_, ?_⟩,
    ⟨by decide, ?_, isNonadjacentFibWord_singleton true, ?_, ?_⟩⟩
  · simp [fibWordVal_def]
  · simp
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  · simp [fibWordVal_def, Finset.sum_range_succ, shiftedFib_one]
  · simp [fibWordVal_def, shiftedFib_one]

/-- Disproof of literal uniqueness for unnormalized nonadjacent Fibonacci binary words:
without excluding trailing zeros (`IsCanonicalFibWord`), uniqueness fails (e.g. at `n = 0`
via `[false]` and `[]`). -/
theorem not_unique_nonadjacentFibWord :
    ¬ ∀ n : ℕ, ∃! w : List Bool, IsNonadjacentFibWord w ∧ fibWordVal w = n := by
  intro h
  obtain ⟨w, _, huniq⟩ := h 0
  obtain ⟨⟨hne, hna₁, hna₂, hv₁, hv₂⟩, _⟩ := nonadjacent_trailing_zero_nonunique_witness
  exact hne ((huniq [false] ⟨hna₁, hv₁⟩).trans (huniq [] ⟨hna₂, hv₂⟩).symm)

private lemma isNonadjacentFibWord_append_false {w : List Bool} (hw : IsNonadjacentFibWord w) :
    IsNonadjacentFibWord (w ++ [false]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hi1 : i + 1 < w.length
  · have hwi : (w ++ [false]).getD i false = w.getD i false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < w.length)]
    have hwi1 : (w ++ [false]).getD (i + 1) false = w.getD (i + 1) false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi1]
    rw [hwi, hwi1]
    exact hw i hi1
  · have heq : i + 1 = w.length := by omega
    rintro ⟨_, h2⟩
    have hlast : (w ++ [false]).getD (i + 1) false = false := by
      simp [List.getD_eq_getElem?_getD, heq]
    rw [hlast] at h2
    cases h2

private lemma fibWordVal_append_false (w : List Bool) :
    fibWordVal (w ++ [false]) = fibWordVal w := by
  rw [fibWordVal_def, fibWordVal_def, List.length_append, List.length_singleton,
    Finset.sum_range_succ]
  have htail : (w ++ [false]).getD w.length false = false := by
    simp [List.getD_eq_getElem?_getD]
  have hpref : ∀ j ∈ Finset.range w.length,
      (if (w ++ [false]).getD j false then shiftedFib (j + 1) else 0) =
        if w.getD j false then shiftedFib (j + 1) else 0 := by
    intro j hj
    have hjlt : j < w.length := Finset.mem_range.mp hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
  rw [Finset.sum_congr rfl hpref, htail]
  simp

/-- Without excluding trailing zeros (`IsCanonicalFibWord`), uniqueness fails for every `n : ℕ`:
appending `false` to any nonadjacent word representing `n` yields a distinct nonadjacent word
representing `n`. -/
theorem not_unique_nonadjacentFibWord_forall (n : ℕ) :
    ¬ ∃! w : List Bool, IsNonadjacentFibWord w ∧ fibWordVal w = n := by
  rintro ⟨w, ⟨hw_na, hw_val⟩, huniq⟩
  have h1 := huniq w ⟨hw_na, hw_val⟩
  have h2 := huniq (w ++ [false])
    ⟨isNonadjacentFibWord_append_false hw_na, (fibWordVal_append_false w).trans hw_val⟩
  have hlen := congrArg List.length (h2.trans h1.symm)
  simp at hlen

/-! ### Arithmetical Suitability: Primitive Recursiveness -/

/-- The shifted Fibonacci sequence `shiftedFib` is primitive recursive. -/
theorem primrec_shiftedFib : Primrec shiftedFib :=
  Primrec.nat_fib.comp Primrec.succ

/-- Word evaluation `fibWordVal : List Bool → ℕ` is primitive recursive. -/
theorem primrec_fibWordVal : Primrec fibWordVal := by
  have hterm : Primrec₂ fun (w : List Bool) (j : ℕ) ↦
      if w.getD j false then shiftedFib (j + 1) else 0 := by
    have hcond : PrimrecPred fun p : List Bool × ℕ ↦ p.1.getD p.2 false = true :=
      Primrec.eq.comp ((Primrec.list_getD false).comp Primrec.fst Primrec.snd) (Primrec.const true)
    exact (Primrec.ite hcond (primrec_shiftedFib.comp (Primrec.succ.comp Primrec.snd))
      (Primrec.const 0)).to₂
  exact (Primrec.finset_sum_range Primrec.list_length hterm).of_eq fun w ↦ (fibWordVal_def w).symm

/-- Nonadjacency `IsNonadjacentFibWord` is a primitive recursive predicate on `List Bool`. -/
theorem primrecPred_isNonadjacentFibWord : PrimrecPred IsNonadjacentFibWord := by
  have hget : Primrec₂ fun (w : List Bool) (i : ℕ) ↦ w.getD i false :=
    Primrec.list_getD false
  have hbody : PrimrecRel fun (w : List Bool) (i : ℕ) ↦
      i + 1 < w.length → ¬ (w.getD i false = true ∧ w.getD (i + 1) false = true) :=
    ((Primrec.nat_lt.comp (Primrec.succ.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)).not.or
      ((Primrec.eq.comp (hget.comp Primrec.fst Primrec.snd) (Primrec.const true)).and
        (Primrec.eq.comp (hget.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
          (Primrec.const true))).not).primrecRel.of_eq fun _ _ ↦ by
      simp [imp_iff_not_or]
  exact (PrimrecRel.forall_lt_bound Primrec.list_length hbody).of_eq fun w ↦ by
    constructor
    · intro h i hi; exact h i (by omega) hi
    · intro h i _; exact h i

/-- Canonicality `IsCanonicalFibWord` (empty or ending with `true`) is primitive recursive. -/
theorem primrecPred_isCanonicalFibWord : PrimrecPred IsCanonicalFibWord := by
  have hnil : PrimrecPred fun w : List Bool ↦ w = [] :=
    Primrec.eq.comp Primrec.id (Primrec.const [])
  have hlast : PrimrecPred fun w : List Bool ↦ w.getLast? = some true := by
    have hgetLast : Primrec (List.getLast? : List Bool → Option Bool) :=
      (Primrec.list_head?.comp Primrec.list_reverse).of_eq fun w ↦ by
        simp [List.head?_reverse]
    exact Primrec.eq.comp hgetLast (Primrec.const (some true))
  exact (hnil.or hlast).of_eq fun _ ↦ (by rw [isCanonicalFibWord_def])

/-- The canonical Zeckendorf word predicate `IsZeckendorfWord` is primitive recursive. -/
theorem primrecPred_isZeckendorfWord : PrimrecPred IsZeckendorfWord :=
  (primrecPred_isNonadjacentFibWord.and primrecPred_isCanonicalFibWord).of_eq fun _ ↦
    (by rw [isZeckendorfWord_def])

/-- **Arithmetical suitability (normalization)**: greedy Fibonacci normalization
`fibNormalize : ℕ → List Bool` is primitive recursive. -/
theorem primrec_fibNormalize : Primrec fibNormalize := by
  have hex : PrimrecRel fun (L : List ℕ) (k : ℕ) ↦ ∃ a ∈ L, a = k :=
    PrimrecRel.exists_mem_list (Primrec.eq : PrimrecRel (@Eq ℕ))
  have hmem : PrimrecRel fun (n j : ℕ) ↦ j + 2 ∈ n.zeckendorf :=
    (hex.comp (Primrec.nat_zeckendorf.comp Primrec.fst)
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))).primrecRel.of_eq fun _ _ ↦ by
      simp
  have hdec : Primrec₂ fun (n j : ℕ) ↦ decide (j + 2 ∈ n.zeckendorf) := by
    let inst : DecidableRel fun (n j : ℕ) ↦ j + 2 ∈ n.zeckendorf := fun _ _ ↦ inferInstance
    exact hmem.decide
  have hmap : Primrec fun n : ℕ ↦
      (List.range (Nat.greatestFib n - 1)).map fun j ↦ decide (j + 2 ∈ n.zeckendorf) :=
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.pred.comp Primrec.nat_greatestFib)) hdec
  exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const []) hmap).of_eq
    fun n ↦ (fibNormalize_def n).symm

/-- Word-to-word Fibonacci normalization `fibWordNormalize` is primitive recursive. -/
theorem primrec_fibWordNormalize : Primrec fibWordNormalize :=
  (primrec_fibNormalize.comp primrec_fibWordVal).of_eq fun _ ↦ (fibWordNormalize_def _).symm

/-- **Arithmetical suitability (canonical relation)**: the binary relation stating that `w` is the
canonical nonadjacent Fibonacci representation of `n` is primitive recursive. -/
theorem primrecRel_isZeckendorfRepOf :
    PrimrecRel fun (w : List Bool) (n : ℕ) ↦ IsZeckendorfWord w ∧ fibWordVal w = n :=
  ((primrecPred_isZeckendorfWord.comp Primrec.fst).and
    (Primrec.eq.comp (primrec_fibWordVal.comp Primrec.fst) Primrec.snd)).primrecRel

/-- The unnormalized relation stating that `w` is a nonadjacent Fibonacci word evaluating to `n`
is also primitive recursive. -/
theorem primrecRel_isNonadjacentRepOf :
    PrimrecRel fun (w : List Bool) (n : ℕ) ↦ IsNonadjacentFibWord w ∧ fibWordVal w = n :=
  ((primrecPred_isNonadjacentFibWord.comp Primrec.fst).and
    (Primrec.eq.comp (primrec_fibWordVal.comp Primrec.fst) Primrec.snd)).primrecRel

end Papers.arxiv_2510_08934
