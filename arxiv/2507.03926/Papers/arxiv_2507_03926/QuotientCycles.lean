module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taizo Sadahiro, "A quotient-lifting
   approach to the Hamiltonicity of the cylindrical 5-puzzle graph", arXiv:2507.03926,
   https://arxiv.org/abs/2507.03926v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03926.QuotientSubgroups

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Word Symmetries and Quotient Hamiltonian Cycles of $K_0 \backslash X$ (Section 5 & Table 3)

This module formalizes the word symmetry group action (rotation, reversal, reflection), the four
distinct symmetry classes of $24$-move words in Table 3, the explicit
$24$-coset indexing of $K_0 \backslash X$, and the verification that all four representative words
trace $24$-step Hamiltonian cycles in `quotientMulCayley subK0 genSetG` from Section 5 of Taizo
Sadahiro's *"A quotient-lifting approach to the Hamiltonicity of the cylindrical 5-puzzle graph"*
(`arXiv:2507.03926v3`, `hamiltonrevise.tex`, lines 631–671):

1. **Word symmetries (`hamiltonrevise.tex` lines 638–645)**:
   `rotateWord`, `reverseWord`, `reflectMove`, `reflectWord`, the generated equivalence relation
   `WordSymEquiv` (`instEquivalenceWordSymEquiv`, `wordSymEquiv_closed_iff`), and the
   symmetry-invariant signature `wordSymSignature` (`wordSymSignature_eq_of_wordSymEquiv`).
2. **Table 3 representatives (`\label{tab:s5hamilton}`, `hamiltonrevise.tex` lines 658–670)**:
   `table3Row1`, `table3Row2`, `table3Row3`, `table3Row4`, symmetry equivalence of `wordSS'`
   (from Lemma 1 and Theorem 1) with `table3Row1` via reflection
   (`wordSymEquiv_wordSS'_table3Row1`), and pairwise non-equivalence of the four symmetry classes
   (`table3Rows_pairwise_not_wordSymEquiv`).
3. **Explicit $24$-coset indexing and Hamiltonian cycles in $K_0 \backslash X$**:
   `k0Idx : RightCoset subK0 → Fin 24` (`k0Idx_bijective`), move transition table `k0Step`
   (`k0Idx_step`), walk-to-word extraction (`exists_word_of_quotientK0_walk`), and Hamiltonian-cycle
   proofs `table3Row1_hamiltonianCycle_quotientK0` .. `table3Row4_hamiltonianCycle_quotientK0`.

## Main declarations

- `Papers.arxiv_2507_03926.rotateWord`, `Papers.arxiv_2507_03926.reverseWord`,
  `Papers.arxiv_2507_03926.reflectMove`, `Papers.arxiv_2507_03926.reflectWord`,
  `Papers.arxiv_2507_03926.WordSymEquiv`, `Papers.arxiv_2507_03926.wordSymEquiv_closed_iff`
- `Papers.arxiv_2507_03926.table3Row1`, `Papers.arxiv_2507_03926.table3Row2`,
  `Papers.arxiv_2507_03926.table3Row3`, `Papers.arxiv_2507_03926.table3Row4`,
  `Papers.arxiv_2507_03926.wordSymEquiv_wordSS'_table3Row1`,
  `Papers.arxiv_2507_03926.table3Rows_pairwise_not_wordSymEquiv`
- `Papers.arxiv_2507_03926.k0Idx`, `Papers.arxiv_2507_03926.k0Idx_bijective`,
  `Papers.arxiv_2507_03926.k0Step`, `Papers.arxiv_2507_03926.k0Idx_step`,
  `Papers.arxiv_2507_03926.exists_word_of_quotientK0_walk`
- `Papers.arxiv_2507_03926.table3Row1_hamiltonianCycle_quotientK0`,
  `Papers.arxiv_2507_03926.table3Row2_hamiltonianCycle_quotientK0`,
  `Papers.arxiv_2507_03926.table3Row3_hamiltonianCycle_quotientK0`,
  `Papers.arxiv_2507_03926.table3Row4_hamiltonianCycle_quotientK0`

## Source correspondence

- `hamiltonrevise.tex` lines 638–645 (rotation, reversal,
  reflection): `rotateWord`, `reverseWord`, `reflectMove`, `reflectWord`, `WordSymEquiv`.
- `hamiltonrevise.tex` lines 646–647, 658–670 (Table 3
  `\label{tab:s5hamilton}` four distinct Hamiltonian cycles of $K_0 \backslash X$):
  `table3Row1`..`table3Row4`, `table3Rows_pairwise_not_wordSymEquiv`,
  `table3Row1_hamiltonianCycle_quotientK0`..`table3Row4_hamiltonianCycle_quotientK0`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2507_03926

/-! ### Word Symmetries: Rotation, Reversal, and Reflection -/

/-- One-step left cyclic rotation $(x_1, x_2, \dots, x_k) \mapsto (x_2, \dots, x_k, x_1)$. -/
def rotateWord : List Move → List Move
  | [] => []
  | x :: xs => xs ++ [x]

@[simp]
lemma length_rotateWord (w : List Move) : (rotateWord w).length = w.length := by
  cases w <;> simp [rotateWord]

/-- Word reversal $(x_1, \dots, x_k) \mapsto (x_k, \dots, x_1)$. -/
def reverseWord (w : List Move) : List Move := w.reverse

@[simp]
lemma reverseWord_reverseWord (w : List Move) : reverseWord (reverseWord w) = w :=
  List.reverse_reverse w

@[simp]
lemma length_reverseWord (w : List Move) : (reverseWord w).length = w.length :=
  List.length_reverse

/-- Move reflection interchanging $\mathtt{L}$ and $\mathtt{R}$ while fixing $\mathtt{V}$. -/
def reflectMove : Move → Move
  | .L => .R
  | .R => .L
  | .V => .V

@[simp]
lemma reflectMove_reflectMove (m : Move) : reflectMove (reflectMove m) = m := by
  cases m <;> rfl

/-- Word reflection interchanging $\mathtt{L}$ and $\mathtt{R}$ letterwise. -/
def reflectWord (w : List Move) : List Move := w.map reflectMove

@[simp]
lemma reflectWord_reflectWord (w : List Move) : reflectWord (reflectWord w) = w := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    simp only [reflectWord] at ih ⊢
    rw [List.map_cons, List.map_cons, reflectMove_reflectMove, ih]

@[simp]
lemma length_reflectWord (w : List Move) : (reflectWord w).length = w.length :=
  List.length_map _

/-- Conjugating `rotateWord` by `reverseWord` inverts `rotateWord` on every word. -/
theorem reverseWord_rotateWord_reverseWord_rotateWord (w : List Move) :
    reverseWord (rotateWord (reverseWord (rotateWord w))) = w := by
  cases w with
  | nil => rfl
  | cons x xs => simp [rotateWord, reverseWord]

/-- Equivalence relation on move words generated by `rotateWord`, `reverseWord`, and
`reflectWord`. -/
inductive WordSymEquiv : List Move → List Move → Prop
  | refl (w : List Move) : WordSymEquiv w w
  | symm {w₁ w₂ : List Move} : WordSymEquiv w₁ w₂ → WordSymEquiv w₂ w₁
  | trans {w₁ w₂ w₃ : List Move} :
      WordSymEquiv w₁ w₂ → WordSymEquiv w₂ w₃ → WordSymEquiv w₁ w₃
  | rotate (w : List Move) : WordSymEquiv w (rotateWord w)
  | reverse (w : List Move) : WordSymEquiv w (reverseWord w)
  | reflect (w : List Move) : WordSymEquiv w (reflectWord w)

/-- `WordSymEquiv` is an equivalence relation. -/
theorem instEquivalenceWordSymEquiv : Equivalence WordSymEquiv :=
  ⟨WordSymEquiv.refl, WordSymEquiv.symm, WordSymEquiv.trans⟩

/-- `WordSymEquiv` preserves word length. -/
theorem WordSymEquiv.length_eq {w₁ w₂ : List Move} (h : WordSymEquiv w₁ w₂) :
    w₁.length = w₂.length := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rotate w => exact (length_rotateWord w).symm
  | reverse w => exact (length_reverseWord w).symm
  | reflect w => exact (length_reflectWord w).symm

/-- Iterating `rotateWord` preserves `WordSymEquiv`. -/
theorem wordSymEquiv_iterate_rotateWord (k : ℕ) (w : List Move) :
    WordSymEquiv w (rotateWord^[k] w) := by
  induction k generalizing w with
  | zero => exact .refl w
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact .trans (.rotate w) (ih (rotateWord w))

/-- Any predicate `P : List Move → Prop` closed forward under `rotateWord`, `reverseWord`, and
`reflectWord` is invariant in both directions across `WordSymEquiv`. -/
theorem wordSymEquiv_closed_iff {P : List Move → Prop}
    (hrot : ∀ u, P u → P (rotateWord u))
    (hrev : ∀ u, P u → P (reverseWord u))
    (hrefl : ∀ u, P u → P (reflectWord u))
    {w₁ w₂ : List Move} (h : WordSymEquiv w₁ w₂) :
    P w₁ ↔ P w₂ := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rotate u =>
    refine ⟨hrot u, fun hu ↦ ?_⟩
    have h1 := hrev _ (hrot _ (hrev _ hu))
    rwa [reverseWord_rotateWord_reverseWord_rotateWord] at h1
  | reverse u =>
    exact ⟨hrev u, fun hu ↦ by simpa [reverseWord_reverseWord] using hrev _ hu⟩
  | reflect u =>
    exact ⟨hrefl u, fun hu ↦ by simpa [reflectWord_reflectWord] using hrefl _ hu⟩

/-- Indicator `{0, 1}` of equality between two moves. -/
def moveEqNat (a b : Move) : ℕ :=
  if a == b then 1 else 0

private lemma moveEqNat_comm (a b : Move) : moveEqNat a b = moveEqNat b a := by
  cases a <;> cases b <;> rfl

private lemma moveEqNat_reflect (a b : Move) :
    moveEqNat (reflectMove a) (reflectMove b) = moveEqNat a b := by
  cases a <;> cases b <;> rfl

/-- Linear count of equal adjacent pairs starting from predecessor `a`. -/
def linearAdjEq : Move → List Move → ℕ
  | _, [] => 0
  | a, b :: bs => moveEqNat a b + linearAdjEq b bs

private lemma linearAdjEq_append (a : Move) (xs : List Move) (b : Move) (ys : List Move) :
    linearAdjEq a (xs ++ b :: ys) = linearAdjEq a (xs ++ [b]) + linearAdjEq b ys := by
  induction xs generalizing a with
  | nil => simp [linearAdjEq]
  | cons c cs ih =>
    simp only [List.cons_append, linearAdjEq, ih c]
    omega

private lemma linearAdjEq_reverse (a b : Move) (xs : List Move) :
    linearAdjEq b (xs.reverse ++ [a]) = linearAdjEq a (xs ++ [b]) := by
  induction xs generalizing a b with
  | nil => simp [linearAdjEq, moveEqNat_comm]
  | cons c cs ih =>
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [linearAdjEq_append b cs.reverse c [a], ih c b, linearAdjEq]
    simp only [linearAdjEq, moveEqNat_comm c a]
    omega

private lemma linearAdjEq_reflect (a : Move) (xs : List Move) :
    linearAdjEq (reflectMove a) (xs.map reflectMove) = linearAdjEq a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp [linearAdjEq, moveEqNat_reflect, ih]

/-- Cyclic adjacent match count $\sum_i [w_i = w_{i+1}]$ around a move word. -/
def cyclicAdjEq : List Move → ℕ
  | [] => 0
  | a :: xs => linearAdjEq a (xs ++ [a])

private lemma cyclicAdjEq_snoc (a : Move) (xs : List Move) :
    cyclicAdjEq (xs ++ [a]) = cyclicAdjEq (a :: xs) := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    simp only [List.cons_append, List.append_assoc, List.nil_append, cyclicAdjEq]
    rw [linearAdjEq_append b bs a [b]]
    simp only [linearAdjEq]
    omega

private lemma cyclicAdjEq_rotateWord (w : List Move) :
    cyclicAdjEq (rotateWord w) = cyclicAdjEq w := by
  cases w with
  | nil => rfl
  | cons a xs => exact cyclicAdjEq_snoc a xs

private lemma cyclicAdjEq_reverseWord (w : List Move) :
    cyclicAdjEq (reverseWord w) = cyclicAdjEq w := by
  cases w with
  | nil => rfl
  | cons a xs =>
    rw [reverseWord, List.reverse_cons, cyclicAdjEq_snoc, cyclicAdjEq,
      linearAdjEq_reverse a a xs, cyclicAdjEq]

private lemma cyclicAdjEq_reflectWord (w : List Move) :
    cyclicAdjEq (reflectWord w) = cyclicAdjEq w := by
  cases w with
  | nil => rfl
  | cons a xs =>
    rw [reflectWord, List.map_cons, cyclicAdjEq, cyclicAdjEq, ← List.map_singleton,
      ← List.map_append]
    exact linearAdjEq_reflect a (xs ++ [a])

/-- Symmetry-invariant signature `(w.count .V, cyclicAdjEq (w.filter (· != .V)))`. -/
def wordSymSignature (w : List Move) : ℕ × ℕ :=
  (w.count .V, cyclicAdjEq (w.filter (· != .V)))

/-- `wordSymSignature` is invariant under `WordSymEquiv`. -/
theorem wordSymSignature_eq_of_wordSymEquiv {w₁ w₂ : List Move} (h : WordSymEquiv w₁ w₂) :
    wordSymSignature w₁ = wordSymSignature w₂ := by
  have hrot : ∀ u, wordSymSignature (rotateWord u) = wordSymSignature u := by
    intro u
    cases u with
    | nil => rfl
    | cons a xs =>
      apply Prod.ext
      · simp only [wordSymSignature, rotateWord, List.count_append, List.count_cons,
          List.count_nil]
        omega
      · simp only [wordSymSignature, rotateWord, List.filter_append, List.filter_cons]
        cases ha : (a != .V)
        · simp
        · simp [cyclicAdjEq_snoc]
  have hrev : ∀ u, wordSymSignature (reverseWord u) = wordSymSignature u := by
    intro u
    apply Prod.ext
    · simp [wordSymSignature, reverseWord]
    · simp only [wordSymSignature, reverseWord, List.filter_reverse]
      exact cyclicAdjEq_reverseWord _
  have hrefl : ∀ u, wordSymSignature (reflectWord u) = wordSymSignature u := by
    intro u
    apply Prod.ext
    · simp only [wordSymSignature, reflectWord]
      induction u with
      | nil => rfl
      | cons m ms ih => cases m <;> simp [reflectMove, ih]
    · simp only [wordSymSignature, reflectWord]
      have hflt : (u.map reflectMove).filter (· != .V) = (u.filter (· != .V)).map reflectMove := by
        induction u with
        | nil => rfl
        | cons m ms ih => cases m <;> simp [reflectMove, ih]
      rw [hflt]
      exact cyclicAdjEq_reflectWord _
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rotate u => exact (hrot u).symm
  | reverse u => exact (hrev u).symm
  | reflect u => exact (hrefl u).symm

/-! ### The Four Symmetry Classes of Words in $K_0 \backslash X$ -/

/-- First representative word `VRVLVRVLVLVR VRVLVRVLVLVL` of length $24$. -/
def table3Row1 : List Move :=
  [ .V, .R, .V, .L, .V, .R, .V, .L, .V, .L, .V, .R,
    .V, .R, .V, .L, .V, .R, .V, .L, .V, .L, .V, .L ]

lemma table3Row1_def : table3Row1 =
  [ .V, .R, .V, .L, .V, .R, .V, .L, .V, .L, .V, .R,
    .V, .R, .V, .L, .V, .R, .V, .L, .V, .L, .V, .L ] := rfl

@[simp] lemma length_table3Row1 : table3Row1.length = 24 := rfl

/-- Second representative word `VLVLVLVRVLVL VRVRVRVLVRVR` of length $24$. -/
def table3Row2 : List Move :=
  [ .V, .L, .V, .L, .V, .L, .V, .R, .V, .L, .V, .L,
    .V, .R, .V, .R, .V, .R, .V, .L, .V, .R, .V, .R ]

lemma table3Row2_def : table3Row2 =
  [ .V, .L, .V, .L, .V, .L, .V, .R, .V, .L, .V, .L,
    .V, .R, .V, .R, .V, .R, .V, .L, .V, .R, .V, .R ] := rfl

@[simp] lemma length_table3Row2 : table3Row2.length = 24 := rfl

/-- Third representative word `LLLLLVLVRRRV LLLVRVRRRRRV` of length $24$. -/
def table3Row3 : List Move :=
  [ .L, .L, .L, .L, .L, .V, .L, .V, .R, .R, .R, .V,
    .L, .L, .L, .V, .R, .V, .R, .R, .R, .R, .R, .V ]

lemma table3Row3_def : table3Row3 =
  [ .L, .L, .L, .L, .L, .V, .L, .V, .R, .R, .R, .V,
    .L, .L, .L, .V, .R, .V, .R, .R, .R, .R, .R, .V ] := rfl

@[simp] lemma length_table3Row3 : table3Row3.length = 24 := rfl

/-- Fourth representative word `LLLLLVRRRRRV LVRRRVLLLVRV` of length $24$. -/
def table3Row4 : List Move :=
  [ .L, .L, .L, .L, .L, .V, .R, .R, .R, .R, .R, .V,
    .L, .V, .R, .R, .R, .V, .L, .L, .L, .V, .R, .V ]

lemma table3Row4_def : table3Row4 =
  [ .L, .L, .L, .L, .L, .V, .R, .R, .R, .R, .R, .V,
    .L, .V, .R, .R, .R, .V, .L, .L, .L, .V, .R, .V ] := rfl

@[simp] lemma length_table3Row4 : table3Row4.length = 24 := rfl

/-- `reflectWord wordSS'` equals `table3Row1`, showing `wordSS'` lies in the first symmetry
class. -/
theorem wordSymEquiv_wordSS'_table3Row1 : WordSymEquiv wordSS' table3Row1 := by
  have heq : reflectWord wordSS' = table3Row1 := by
    rw [wordSS'_def, wordS_def, wordS'_def]
    rfl
  rw [← heq]
  exact .reflect wordSS'

/-- The four representative words `table3Row1`, `table3Row2`, `table3Row3`, `table3Row4` lie in
pairwise distinct `WordSymEquiv` equivalence classes (`wordSymSignature` values
`(12, 4)`, `(12, 6)`, `(6, 14)`, `(6, 12)`). -/
theorem table3Rows_pairwise_not_wordSymEquiv :
    ¬ WordSymEquiv table3Row1 table3Row2 ∧
    ¬ WordSymEquiv table3Row1 table3Row3 ∧
    ¬ WordSymEquiv table3Row1 table3Row4 ∧
    ¬ WordSymEquiv table3Row2 table3Row3 ∧
    ¬ WordSymEquiv table3Row2 table3Row4 ∧
    ¬ WordSymEquiv table3Row3 table3Row4 := by
  have h1 : wordSymSignature table3Row1 = (12, 4) := rfl
  have h2 : wordSymSignature table3Row2 = (12, 6) := rfl
  have h3 : wordSymSignature table3Row3 = (6, 14) := rfl
  have h4 : wordSymSignature table3Row4 = (6, 12) := rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := wordSymSignature_eq_of_wordSymEquiv h; rw [h1, h2] at heq; cases heq
  · have heq := wordSymSignature_eq_of_wordSymEquiv h; rw [h1, h3] at heq; cases heq
  · have heq := wordSymSignature_eq_of_wordSymEquiv h; rw [h1, h4] at heq; cases heq
  · have heq := wordSymSignature_eq_of_wordSymEquiv h; rw [h2, h3] at heq; cases heq
  · have heq := wordSymSignature_eq_of_wordSymEquiv h; rw [h2, h4] at heq; cases heq
  · have heq := wordSymSignature_eq_of_wordSymEquiv h; rw [h3, h4] at heq; cases heq

/-! ### Explicit $24$-Coset Indexing of $K_0 \backslash X$ and Walk-Word Correspondence -/

/-- Enumeration of the $24$ canonical $K_0$-coset tuples `(0, b, c, d, e)` in `S_5`. -/
def k0CosetTuple : Fin 24 → Perm5Tuple
  | ⟨0, _⟩ => (0, 1, 2, 3, 4) | ⟨1, _⟩ => (0, 1, 2, 4, 3) | ⟨2, _⟩ => (0, 1, 3, 2, 4)
  | ⟨3, _⟩ => (0, 1, 3, 4, 2) | ⟨4, _⟩ => (0, 1, 4, 2, 3) | ⟨5, _⟩ => (0, 1, 4, 3, 2)
  | ⟨6, _⟩ => (0, 2, 1, 3, 4) | ⟨7, _⟩ => (0, 2, 1, 4, 3) | ⟨8, _⟩ => (0, 2, 3, 1, 4)
  | ⟨9, _⟩ => (0, 2, 3, 4, 1) | ⟨10, _⟩ => (0, 2, 4, 1, 3) | ⟨11, _⟩ => (0, 2, 4, 3, 1)
  | ⟨12, _⟩ => (0, 3, 1, 2, 4) | ⟨13, _⟩ => (0, 3, 1, 4, 2) | ⟨14, _⟩ => (0, 3, 2, 1, 4)
  | ⟨15, _⟩ => (0, 3, 2, 4, 1) | ⟨16, _⟩ => (0, 3, 4, 1, 2) | ⟨17, _⟩ => (0, 3, 4, 2, 1)
  | ⟨18, _⟩ => (0, 4, 1, 2, 3) | ⟨19, _⟩ => (0, 4, 1, 3, 2) | ⟨20, _⟩ => (0, 4, 2, 1, 3)
  | ⟨21, _⟩ => (0, 4, 2, 3, 1) | ⟨22, _⟩ => (0, 4, 3, 1, 2) | _ => (0, 4, 3, 2, 1)

/-- Inverse lookup from `Perm5Tuple` to `Fin 24`. -/
def tupleToK0Idx (t : Perm5Tuple) : Fin 24 :=
  ((List.finRange 24).find? fun i ↦ k0CosetTuple i == t).getD 0

/-- Move transition function on the $24$ coset indices of $K_0 \backslash X$. -/
def k0Step : Fin 24 → Move → Fin 24
  | ⟨0, _⟩, .L => 22 | ⟨0, _⟩, .R => 21 | ⟨0, _⟩, .V => 4
  | ⟨1, _⟩, .L => 20 | ⟨1, _⟩, .R => 23 | ⟨1, _⟩, .V => 22
  | ⟨2, _⟩, .L => 23 | ⟨2, _⟩, .R => 19 | ⟨2, _⟩, .V => 6
  | ⟨3, _⟩, .L => 18 | ⟨3, _⟩, .R => 22 | ⟨3, _⟩, .V => 16
  | ⟨4, _⟩, .L => 21 | ⟨4, _⟩, .R => 18 | ⟨4, _⟩, .V => 0
  | ⟨5, _⟩, .L => 19 | ⟨5, _⟩, .R => 20 | ⟨5, _⟩, .V => 18
  | ⟨6, _⟩, .L => 15 | ⟨6, _⟩, .R => 12 | ⟨6, _⟩, .V => 2
  | ⟨7, _⟩, .L => 13 | ⟨7, _⟩, .R => 14 | ⟨7, _⟩, .V => 20
  | ⟨8, _⟩, .L => 14 | ⟨8, _⟩, .R => 17 | ⟨8, _⟩, .V => 15
  | ⟨9, _⟩, .L => 16 | ⟨9, _⟩, .R => 15 | ⟨9, _⟩, .V => 10
  | ⟨10, _⟩, .L => 12 | ⟨10, _⟩, .R => 16 | ⟨10, _⟩, .V => 9
  | ⟨11, _⟩, .L => 17 | ⟨11, _⟩, .R => 13 | ⟨11, _⟩, .V => 12
  | ⟨12, _⟩, .L => 6 | ⟨12, _⟩, .R => 10 | ⟨12, _⟩, .V => 11
  | ⟨13, _⟩, .L => 11 | ⟨13, _⟩, .R => 7 | ⟨13, _⟩, .V => 14
  | ⟨14, _⟩, .L => 7 | ⟨14, _⟩, .R => 8 | ⟨14, _⟩, .V => 13
  | ⟨15, _⟩, .L => 9 | ⟨15, _⟩, .R => 6 | ⟨15, _⟩, .V => 8
  | ⟨16, _⟩, .L => 10 | ⟨16, _⟩, .R => 9 | ⟨16, _⟩, .V => 3
  | ⟨17, _⟩, .L => 8 | ⟨17, _⟩, .R => 11 | ⟨17, _⟩, .V => 21
  | ⟨18, _⟩, .L => 4 | ⟨18, _⟩, .R => 3 | ⟨18, _⟩, .V => 5
  | ⟨19, _⟩, .L => 2 | ⟨19, _⟩, .R => 5 | ⟨19, _⟩, .V => 23
  | ⟨20, _⟩, .L => 5 | ⟨20, _⟩, .R => 1 | ⟨20, _⟩, .V => 7
  | ⟨21, _⟩, .L => 0 | ⟨21, _⟩, .R => 4 | ⟨21, _⟩, .V => 17
  | ⟨22, _⟩, .L => 3 | ⟨22, _⟩, .R => 0 | ⟨22, _⟩, .V => 1
  | _, .L => 1 | _, .R => 2 | _, .V => 19

private def isPerm0Tuple (t : Perm5Tuple) : Bool :=
  (t.1 == 0) && (t.2.1 != 0) && (t.2.2.1 != 0) && (t.2.2.2.1 != 0) && (t.2.2.2.2 != 0) &&
  (t.2.1 != t.2.2.1) && (t.2.1 != t.2.2.2.1) && (t.2.1 != t.2.2.2.2) &&
  (t.2.2.1 != t.2.2.2.1) && (t.2.2.1 != t.2.2.2.2) && (t.2.2.2.1 != t.2.2.2.2)

private lemma isPerm0Tuple_canonK0 (g : PuzzleGroup) : isPerm0Tuple (canonK0 g) = true := by
  have ne0 : ∀ (i : Fin 5), i ≠ 0 → g.1 i - g.1 0 ≠ 0 := by
    intro i hi heq
    exact hi (g.1.injective (sub_eq_zero.mp heq))
  have ne_sub : ∀ (i j : Fin 5), i ≠ j → g.1 i - g.1 0 ≠ g.1 j - g.1 0 := by
    intro i j hij heq
    exact hij (g.1.injective (sub_left_inj.mp heq))
  have hp : permToTuple g.1 = (g.1 0, g.1 1, g.1 2, g.1 3, g.1 4) := rfl
  simp only [isPerm0Tuple, canonK0_def, canonK0Tuple_def, hp, sub_self, beq_self_eq_true,
    Bool.true_and, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ne0 1 (by decide), ne0 2 (by decide)⟩, ne0 3 (by decide)⟩,
    ne0 4 (by decide)⟩, ne_sub 1 2 (by decide)⟩, ne_sub 1 3 (by decide)⟩,
    ne_sub 1 4 (by decide)⟩, ne_sub 2 3 (by decide)⟩, ne_sub 2 4 (by decide)⟩,
    ne_sub 3 4 (by decide)⟩

private lemma k0CosetTuple_tupleToK0Idx {t : Perm5Tuple} (ht : isPerm0Tuple t = true) :
    k0CosetTuple (tupleToK0Idx t) = t := by
  rcases t with ⟨a, b, c, d, e⟩
  have ha : a = 0 := by
    simp only [isPerm0Tuple, Bool.and_eq_true, beq_iff_eq] at ht
    exact ht.1.1.1.1.1.1.1.1.1.1
  subst ha
  revert d e ht
  fin_cases b <;> fin_cases c <;> decide

/-- Explicit index `k0Idx : RightCoset subK0 → Fin 24` identifying the $24$ right cosets of
`subK0` with `Fin 24`. -/
def k0Idx (q : RightCoset subK0) : Fin 24 :=
  tupleToK0Idx (canonK0Lift q)

@[simp]
lemma k0Idx_proj_one : k0Idx (quotientProj subK0 1) = 0 := rfl

lemma k0CosetTuple_k0Idx (q : RightCoset subK0) :
    k0CosetTuple (k0Idx q) = canonK0Lift q := by
  rcases Quotient.exists_rep q with ⟨g, rfl⟩
  exact k0CosetTuple_tupleToK0Idx (isPerm0Tuple_canonK0 g)

/-- `k0Idx : RightCoset subK0 → Fin 24` is injective. -/
theorem k0Idx_injective : Function.Injective k0Idx := by
  intro q₁ q₂ h
  apply canonK0Lift_injective
  rw [← k0CosetTuple_k0Idx q₁, ← k0CosetTuple_k0Idx q₂, h]

/-- `k0Idx : RightCoset subK0 → Fin 24` is a bijection. -/
theorem k0Idx_bijective : Function.Bijective k0Idx := by
  let fQ : Fintype (RightCoset subK0) := Fintype.ofFinite (RightCoset subK0)
  have hcard : @Fintype.card (RightCoset subK0) fQ = Fintype.card (Fin 24) := by
    rw [← @Nat.card_eq_fintype_card (RightCoset subK0) fQ, card_quotientK0, Fintype.card_fin]
  exact (@Fintype.bijective_iff_injective_and_card _ _ fQ _ k0Idx).mpr ⟨k0Idx_injective, hcard⟩

private lemma canonK0Tuple_permTupleMul_canonK0Tuple (t s : Perm5Tuple) :
    canonK0Tuple (permTupleMul (canonK0Tuple t) s) = canonK0Tuple (permTupleMul t s) := by
  rcases t with ⟨t0, t1, t2, t3, t4⟩
  rcases s with ⟨s0, s1, s2, s3, s4⟩
  have h_ev : ∀ i : Fin 5,
      permTupleEval (canonK0Tuple (t0, t1, t2, t3, t4)) i =
        permTupleEval (t0, t1, t2, t3, t4) i - t0 := by
    intro i; fin_cases i <;> rfl
  have hm1 : permTupleMul (canonK0Tuple (t0, t1, t2, t3, t4)) (s0, s1, s2, s3, s4) =
      (permTupleEval (canonK0Tuple (t0, t1, t2, t3, t4)) s0,
       permTupleEval (canonK0Tuple (t0, t1, t2, t3, t4)) s1,
       permTupleEval (canonK0Tuple (t0, t1, t2, t3, t4)) s2,
       permTupleEval (canonK0Tuple (t0, t1, t2, t3, t4)) s3,
       permTupleEval (canonK0Tuple (t0, t1, t2, t3, t4)) s4) := rfl
  have hm2 : permTupleMul (t0, t1, t2, t3, t4) (s0, s1, s2, s3, s4) =
      (permTupleEval (t0, t1, t2, t3, t4) s0,
       permTupleEval (t0, t1, t2, t3, t4) s1,
       permTupleEval (t0, t1, t2, t3, t4) s2,
       permTupleEval (t0, t1, t2, t3, t4) s3,
       permTupleEval (t0, t1, t2, t3, t4) s4) := rfl
  rw [hm1, hm2, h_ev s0, h_ev s1, h_ev s2, h_ev s3, h_ev s4, canonK0Tuple_def, canonK0Tuple_def]
  simp [sub_sub_sub_cancel_right]

private lemma tupleToK0Idx_step_table (i : Fin 24) (m : Move) :
    tupleToK0Idx (canonK0Tuple (permTupleMul (k0CosetTuple i) m.toPermTuple)) = k0Step i m := by
  fin_cases i <;> cases m <;> rfl

/-- Equivariance of `k0Idx` with right multiplication by moves: stepping by `m.toGen` sends coset
index `i` to `k0Step i m`. -/
theorem k0Idx_step (g : PuzzleGroup) (m : Move) :
    k0Idx (quotientProj subK0 (g * m.toGen)) = k0Step (k0Idx (quotientProj subK0 g)) m := by
  have h1 : (g * m.toGen).1 = g.1 * m.toPerm := by cases m <;> rfl
  have hc : canonK0 (g * m.toGen) = canonK0Tuple (permTupleMul (canonK0 g) m.toPermTuple) := by
    rw [canonK0_def, h1, permToTuple_mul, permToTuple_move_toPerm, canonK0_def,
      canonK0Tuple_permTupleMul_canonK0Tuple]
  change tupleToK0Idx (canonK0 (g * m.toGen)) = k0Step (k0Idx (quotientProj subK0 g)) m
  rw [hc]
  have hk : canonK0 g = k0CosetTuple (k0Idx (quotientProj subK0 g)) :=
    (k0CosetTuple_k0Idx (quotientProj subK0 g)).symm
  rw [hk, tupleToK0Idx_step_table]

/-- Inverse move reversing `k0Step` on $K_0 \backslash X$. -/
def invMove : Move → Move
  | .L => .R
  | .R => .L
  | .V => .V

lemma k0Step_invMove (u : Fin 24) (m : Move) : k0Step (k0Step u m) (invMove m) = u := by
  fin_cases u <;> cases m <;> rfl

lemma k0Step_injective (u : Fin 24) : Function.Injective (k0Step u) := by
  intro m₁ m₂ h
  revert h
  fin_cases u <;> cases m₁ <;> cases m₂ <;> decide

/-- Coset index trace `(u_0, u_1, ..., u_k)` along a word `w : List Move`. -/
def k0Trace : Fin 24 → List Move → List (Fin 24)
  | u, [] => [u]
  | u, m :: ms => u :: k0Trace (k0Step u m) ms

@[simp]
lemma length_k0Trace (u : Fin 24) (w : List Move) : (k0Trace u w).length = w.length + 1 := by
  induction w generalizing u with
  | nil => rfl
  | cons m ms ih => simp [k0Trace, ih]

lemma map_k0Idx_wordPrefixes (g : PuzzleGroup) (w : List Move) :
    ((wordPrefixes (w.map Move.toGen)).map fun y ↦ k0Idx (quotientProj subK0 (g * y))) =
      k0Trace (k0Idx (quotientProj subK0 g)) w := by
  induction w generalizing g with
  | nil => simp [k0Trace]
  | cons m ms ih =>
    simp only [List.map_cons, wordPrefixes_cons, mul_one, k0Trace, List.map_map,
      Function.comp_def, ← mul_assoc]
    rw [← k0Idx_step g m]
    exact congrArg (_ :: ·) (ih (g * m.toGen))

private lemma exists_word_of_quotientK0_walk_aux {q₁ q₂ : RightCoset subK0}
    (p : (quotientMulCayley subK0 genSetG).Walk q₁ q₂) :
    ∀ g₀ : PuzzleGroup, quotientProj subK0 g₀ = q₁ →
      ∃ w : List Move, w.length = p.length ∧
        quotientProj subK0 (g₀ * wordProd (w.map Move.toGen)) = q₂ ∧
        p.support = (wordPrefixes (w.map Move.toGen)).map fun y ↦ quotientProj subK0 (g₀ * y) := by
  induction p with
  | nil =>
    intro g₀ hg₀
    exact ⟨[], rfl, by simp [hg₀], by simp [hg₀]⟩
  | @cons u v q' hadj rest ih =>
    intro g₀ hg₀
    subst hg₀
    have hsymm : ∀ s ∈ genSetG, s⁻¹ ∈ genSetG := by
      rintro s (rfl | rfl | rfl)
      · refine Or.inr (Or.inl ?_); apply puzzleToTuple_injective; decide
      · refine Or.inl ?_; apply puzzleToTuple_injective; decide
      · refine Or.inr (Or.inr ?_); apply puzzleToTuple_injective; decide
    rcases Quotient.exists_rep v with ⟨gv, hgv⟩
    have hgv' : quotientProj subK0 gv = v := hgv
    subst hgv'
    rw [quotientMulCayley_adj_mk_iff_of_symm subK0 hsymm] at hadj
    rcases hadj.2 with ⟨s, hs, hs_eq⟩
    have hm_ex : ∃ m : Move, m.toGen = s := by
      rcases hs with rfl | rfl | rfl
      · exact ⟨.L, rfl⟩
      · exact ⟨.R, rfl⟩
      · exact ⟨.V, rfl⟩
    rcases hm_ex with ⟨m, rfl⟩
    rcases ih (g₀ * m.toGen) hs_eq with ⟨w', hw'_len, hw'_end, hw'_supp⟩
    refine ⟨m :: w', ?_, ?_, ?_⟩
    · simp [hw'_len]
    · simpa [wordProd_cons, mul_assoc] using hw'_end
    · simp only [SimpleGraph.Walk.support_cons, List.map_cons, wordPrefixes_cons, mul_one,
        List.map_map, Function.comp_def, ← mul_assoc]
      rw [hw'_supp]

/-- Every walk in `quotientMulCayley subK0 genSetG` starting at `quotientProj subK0 g₀` is traced
by an explicit move word `w : List Move` of equal length. -/
theorem exists_word_of_quotientK0_walk {g₀ : PuzzleGroup} {q : RightCoset subK0}
    (p : (quotientMulCayley subK0 genSetG).Walk (quotientProj subK0 g₀) q) :
    ∃ w : List Move, w.length = p.length ∧
      quotientProj subK0 (g₀ * wordProd (w.map Move.toGen)) = q ∧
      p.support = (wordPrefixes (w.map Move.toGen)).map fun y ↦ quotientProj subK0 (g₀ * y) :=
  exists_word_of_quotientK0_walk_aux p g₀ rfl

/-! ### Explicit Hamiltonian Cycles of $K_0 \backslash X$ for All Four Representatives -/

/-- Base element `baseRow3 = ((3, 5), 0, 0)` (`0`-indexed `(Equiv.swap 2 4, 1, 1)`) at whose
$K_0$-coset `table3Row3` traces a $24$-step Hamiltonian cycle. -/
def baseRow3 : PuzzleGroup :=
  (Equiv.swap (2 : Fin 5) 4, Multiplicative.ofAdd 0, Multiplicative.ofAdd 0)

/-- Base element `baseRow4 = ((3, 4, 5), 0, 0)` (`0`-indexed `(c[2, 3, 4], 1, 1)`) at whose
$K_0$-coset `table3Row4` traces a $24$-step Hamiltonian cycle. -/
def baseRow4 : PuzzleGroup :=
  (c[(2 : Fin 5), 3, 4], Multiplicative.ofAdd 0, Multiplicative.ofAdd 0)

lemma step_ne_quotientK0 (g₀ : PuzzleGroup) (w : List Move)
    (p : List PuzzleGroup) (a : PuzzleGroup) (q : List PuzzleGroup)
    (hpq : w.map Move.toGen = p ++ a :: q) :
    quotientProj subK0 (g₀ * wordProd p) ≠ quotientProj subK0 (g₀ * wordProd p * a) := by
  have ha : a ∈ w.map Move.toGen := by rw [hpq]; simp
  rw [List.mem_map] at ha
  rcases ha with ⟨m, _, rfl⟩
  intro heq
  exact canonK0_move_ne (g₀ * wordProd p) m ((canonK0_eq_iff _ _).mpr heq.symm)

lemma end_eq_of_k0Trace_last (g₀ : PuzzleGroup) (w : List Move)
    (hlast : (k0Trace (k0Idx (quotientProj subK0 g₀)) w).getLast? =
      some (k0Idx (quotientProj subK0 g₀))) :
    quotientProj subK0 (g₀ * wordProd (w.map Move.toGen)) = quotientProj subK0 g₀ := by
  apply k0Idx_injective
  have h1 := congrArg List.getLast? (map_k0Idx_wordPrefixes g₀ w)
  rw [List.getLast?_map, wordPrefixes_getLast?, Option.map_some, hlast] at h1
  exact Option.some.inj h1

/-- Construct the closed quotient walk in `quotientMulCayley subK0 genSetG` from a move word `w`
whose `k0Trace` returns to its starting coset. -/
def walkOfWordInQuotientK0 (g₀ : PuzzleGroup) (w : List Move)
    (hlast : (k0Trace (k0Idx (quotientProj subK0 g₀)) w).getLast? =
      some (k0Idx (quotientProj subK0 g₀))) :
    (quotientMulCayley subK0 genSetG).Walk (quotientProj subK0 g₀) (quotientProj subK0 g₀) :=
  (quotientMulCayleyWalkOfWord subK0 g₀ (w.map Move.toGen)
    (fun a ha ↦ (map_toGen_mem_genSetG w a ha).1)
    (step_ne_quotientK0 g₀ w)).copy rfl (end_eq_of_k0Trace_last g₀ w hlast)

private lemma walk_length_eq_zero_of_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (h : p.Nil) : p.length = 0 := by
  cases h
  rfl

lemma isHamiltonianCycle_walkOfWordInQuotientK0 (g₀ : PuzzleGroup) (w : List Move)
    (hlen : w.length = 24)
    (hlast : (k0Trace (k0Idx (quotientProj subK0 g₀)) w).getLast? =
      some (k0Idx (quotientProj subK0 g₀)))
    (hnd : (k0Trace (k0Idx (quotientProj subK0 g₀)) w).dropLast.Nodup) :
    (walkOfWordInQuotientK0 g₀ w hlast).IsHamiltonianCycle := by
  let fQ : Fintype (RightCoset subK0) := Fintype.ofFinite (RightCoset subK0)
  have hcard24 : @Fintype.card (RightCoset subK0) fQ = 24 := by
    rw [← @Nat.card_eq_fintype_card (RightCoset subK0) fQ, card_quotientK0]
  rw [@SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq _ _ _ _
    (walkOfWordInQuotientK0 g₀ w hlast) fQ]
  have hwk_len : (walkOfWordInQuotientK0 g₀ w hlast).length = 24 := by
    rw [walkOfWordInQuotientK0, SimpleGraph.Walk.length_copy,
      length_quotientMulCayleyWalkOfWord, List.length_map, hlen]
  refine ⟨?_, hwk_len.trans hcard24.symm⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by omega⟩
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ (by
    intro hnil; have h0 := walk_length_eq_zero_of_nil hnil; omega)]
  have hsupp : (walkOfWordInQuotientK0 g₀ w hlast).support.map k0Idx =
      k0Trace (k0Idx (quotientProj subK0 g₀)) w := by
    rw [walkOfWordInQuotientK0, SimpleGraph.Walk.support_copy,
      support_quotientMulCayleyWalkOfWord, List.map_map, Function.comp_def,
      map_k0Idx_wordPrefixes]
  refine List.Nodup.of_map k0Idx ?_
  rw [List.map_tail, hsupp]
  have hne : k0Trace (k0Idx (quotientProj subK0 g₀)) w ≠ [] := by
    intro h; have hl := congrArg List.length h; simp at hl
  have hdl := List.dropLast_append_getLast hne
  have hget : (k0Trace (k0Idx (quotientProj subK0 g₀)) w).getLast hne =
      k0Idx (quotientProj subK0 g₀) :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
  rw [hget] at hdl
  cases htr_dl : (k0Trace (k0Idx (quotientProj subK0 g₀)) w).dropLast with
  | nil =>
    have hl := congrArg List.length hdl
    rw [htr_dl] at hl
    simp [hlen] at hl
  | cons x xs =>
    have hx : x = k0Idx (quotientProj subK0 g₀) := by
      have hhead : (k0Trace (k0Idx (quotientProj subK0 g₀)) w).head? =
          some (k0Idx (quotientProj subK0 g₀)) := by
        cases w <;> rfl
      rw [← hdl, htr_dl] at hhead
      exact Option.some.inj hhead
    subst hx
    rw [← hdl, htr_dl, List.cons_append, List.tail_cons]
    have hnd' : (k0Idx (quotientProj subK0 g₀) :: xs).Nodup := by rwa [← htr_dl]
    exact (List.perm_append_singleton _ xs).nodup_iff.mpr hnd'

/-- Closed walk of `table3Row1` in $K_0 \backslash X$. -/
def walkRow1InQuotientK0 :
    (quotientMulCayley subK0 genSetG).Walk (quotientProj subK0 1) (quotientProj subK0 1) :=
  walkOfWordInQuotientK0 1 table3Row1 rfl

/-- Closed walk of `table3Row2` in $K_0 \backslash X$. -/
def walkRow2InQuotientK0 :
    (quotientMulCayley subK0 genSetG).Walk (quotientProj subK0 1) (quotientProj subK0 1) :=
  walkOfWordInQuotientK0 1 table3Row2 rfl

/-- Closed walk of `table3Row3` in $K_0 \backslash X$. -/
def walkRow3InQuotientK0 :
    (quotientMulCayley subK0 genSetG).Walk (quotientProj subK0 baseRow3)
      (quotientProj subK0 baseRow3) :=
  walkOfWordInQuotientK0 baseRow3 table3Row3 (by decide)

/-- Closed walk of `table3Row4` in $K_0 \backslash X$. -/
def walkRow4InQuotientK0 :
    (quotientMulCayley subK0 genSetG).Walk (quotientProj subK0 baseRow4)
      (quotientProj subK0 baseRow4) :=
  walkOfWordInQuotientK0 baseRow4 table3Row4 (by decide)

/-- `table3Row1` traces a $24$-step Hamiltonian cycle in $K_0 \backslash X$. -/
theorem table3Row1_hamiltonianCycle_quotientK0 : walkRow1InQuotientK0.IsHamiltonianCycle :=
  isHamiltonianCycle_walkOfWordInQuotientK0 1 table3Row1 rfl rfl (by decide)

/-- `table3Row2` traces a $24$-step Hamiltonian cycle in $K_0 \backslash X$. -/
theorem table3Row2_hamiltonianCycle_quotientK0 : walkRow2InQuotientK0.IsHamiltonianCycle :=
  isHamiltonianCycle_walkOfWordInQuotientK0 1 table3Row2 rfl rfl (by decide)

/-- `table3Row3` traces a $24$-step Hamiltonian cycle in $K_0 \backslash X$. -/
theorem table3Row3_hamiltonianCycle_quotientK0 : walkRow3InQuotientK0.IsHamiltonianCycle :=
  isHamiltonianCycle_walkOfWordInQuotientK0 baseRow3 table3Row3 rfl (by decide) (by decide)

/-- `table3Row4` traces a $24$-step Hamiltonian cycle in $K_0 \backslash X$. -/
theorem table3Row4_hamiltonianCycle_quotientK0 : walkRow4InQuotientK0.IsHamiltonianCycle :=
  isHamiltonianCycle_walkOfWordInQuotientK0 baseRow4 table3Row4 rfl (by decide) (by decide)

end Papers.arxiv_2507_03926
