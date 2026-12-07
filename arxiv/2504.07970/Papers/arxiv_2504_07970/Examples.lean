module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franciszek Kobus, "Certain Representation
   of the Rationals With Bounded Partial Quotients", arXiv:2504.07970 (v4),
   https://arxiv.org/abs/2504.07970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07970.TriangleStructure

import Mathlib.Tactic.NormNum

/-!
# Concrete Examples and Integer Loops

This module formalizes all explicit numerical examples in Sections 2, 3, and 4 of
*Collatz Representations With Bounded Partial Quotients* (`arXiv:2504.07970v4`):

1. **Section 2 Examples (`main.tex:92–120`)**:
   - `C(1) = [(2)]` and `C(-1) = [(1)]` (re-exported from `Basic.lean`).
   - `C(5/3) = [1, 1, 4, (2)]` along the orbit `5/3 → 3 → 5 → 1 → 1 → ...`.
   - `C(-7/5) = [4, 1, (3)]` along the orbit `-7/5 → -1/5 → 1/5 → 1/5 → ...`.
   - `C(-7) = [(2, 1)]` and `C(-5) = [(1, 2)]` along the 2-cycle `-7 ↔ -5`.
2. **Section 3 Examples (`main.tex:148–156`)**:
   - `P([]) = (1, -1)`, `P([1]) = (1/3, -1)`, and `P([2]) = (1, -5/3)`.
3. **Section 4 Known Integer Loops (`main.tex:380`)**:
   - Loop 1: `[1]` with `C(1) = [(2)]`.
   - Loop 2: `[-1]` with `C(-1) = [(1)]`.
   - Loop 3: `[-5, -7]` with `C(-5) = [(1, 2)]` and `C(-7) = [(2, 1)]`.
   - Loop 4: `[-17, -25, -37, -55, -41, -61, -91]` with
     `C(-17) = [(1, 1, 1, 2, 1, 1, 4)]`.

## Main declarations

- `Papers.«arxiv-2504.07970».example_five_div_three`: `C(5/3) = [1, 1, 4, (2)]`.
- `Papers.«arxiv-2504.07970».example_neg_seven_div_five`: `C(-7/5) = [4, 1, (3)]`.
- `Papers.«arxiv-2504.07970».example_neg_seven`, `Papers.«arxiv-2504.07970».example_neg_five`:
  `C(-7) = [(2, 1)]` and `C(-5) = [(1, 2)]`.
- `Papers.«arxiv-2504.07970».example_pointRelated_nil`,
  `Papers.«arxiv-2504.07970».example_pointRelated_one`,
  `Papers.«arxiv-2504.07970».example_pointRelated_two`: `P([])`, `P([1])`, `P([2])`.
- `Papers.«arxiv-2504.07970».example_integer_loop_four`: the 7-element negative integer cycle
  starting at `-17`.

## Source correspondence

- `main.tex`:
  - Examples (lines 106–119): `example_five_div_three`, `example_neg_seven_div_five`,
    `example_neg_seven`, `example_neg_five`.
  - Examples (lines 148–156): `example_pointRelated_nil`, `example_pointRelated_one`,
    `example_pointRelated_two`.
  - Remark (line 380): `example_integer_loop_four`.
-/

public section

namespace Papers.arxiv_2504_07970

/-! ### 1. Section 2 Rational Orbit Examples -/

/-- **Example (`main.tex:106–109`)**: `C(5/3) = [1, 1, 4, (2)]` along the orbit
`5/3 → 3 → 5 → 1 → 1 → ...`. -/
theorem example_five_div_three :
    evPeriodicRat [1, 1, 4] [2] = 5 / 3 ∧
      IsEvPeriodicRat (5 / 3 : ℚ) ∧
      collatzRep (5 / 3 : ℚ) = evPeriodicSeq [1, 1, 4] [2] (by simp) := by
  have heq : evPeriodicRat [1, 1, 4] [2] = 5 / 3 := by
    simp [evPeriodicRat_def, periodicRat_def, invStep_def, invOffset_cons, invOffset_nil,
      wordSum_cons, wordSum_nil]
    norm_num
  have hper := isEvPeriodicRat_evPeriodicRat [1, 1, 4] [2] (by simp)
  have hrep := collatzRep_evPeriodicRat [1, 1, 4] [2] (by simp)
  rw [heq] at hper hrep
  exact ⟨heq, hper, hrep⟩

/-- **Example (`main.tex:112–115`)**: `C(-7/5) = [4, 1, (3)]` along the orbit
`-7/5 → -1/5 → 1/5 → 1/5 → ...`. -/
theorem example_neg_seven_div_five :
    evPeriodicRat [4, 1] [3] = -7 / 5 ∧
      IsEvPeriodicRat (-7 / 5 : ℚ) ∧
      collatzRep (-7 / 5 : ℚ) = evPeriodicSeq [4, 1] [3] (by simp) := by
  have heq : evPeriodicRat [4, 1] [3] = -7 / 5 := by
    simp [evPeriodicRat_def, periodicRat_def, invStep_def, invOffset_cons, invOffset_nil,
      wordSum_cons, wordSum_nil]
    norm_num
  have hper := isEvPeriodicRat_evPeriodicRat [4, 1] [3] (by simp)
  have hrep := collatzRep_evPeriodicRat [4, 1] [3] (by simp)
  rw [heq] at hper hrep
  exact ⟨heq, hper, hrep⟩

/-- **Example (`main.tex:117–119`)**: `C(-7) = [(2, 1)]` along `-7 → -5 → -7`. -/
theorem example_neg_seven :
    periodicRat [2, 1] = -7 ∧
      IsAbsPeriodicRat (-7 : ℚ) ∧
      collatzRep (-7 : ℚ) = evPeriodicSeq [] [2, 1] (by simp) := by
  have heq : periodicRat [2, 1] = -7 := by
    simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
    norm_num
  have habs := isAbsPeriodicRat_periodicRat (by simp : ([2, 1] : List ℕ+) ≠ [])
  have hrep := collatzRep_evPeriodicRat [] [2, 1] (by simp)
  rw [evPeriodicRat_nil_left] at hrep
  rw [heq] at habs hrep
  exact ⟨heq, habs, hrep⟩

/-- **Example (`main.tex:117–119`)**: `C(-5) = [(1, 2)]` along `-5 → -7 → -5`. -/
theorem example_neg_five :
    periodicRat [1, 2] = -5 ∧
      IsAbsPeriodicRat (-5 : ℚ) ∧
      collatzRep (-5 : ℚ) = evPeriodicSeq [] [1, 2] (by simp) := by
  have heq : periodicRat [1, 2] = -5 := by
    simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
    norm_num
  have habs := isAbsPeriodicRat_periodicRat (by simp : ([1, 2] : List ℕ+) ≠ [])
  have hrep := collatzRep_evPeriodicRat [] [1, 2] (by simp)
  rw [evPeriodicRat_nil_left] at hrep
  rw [heq] at habs hrep
  exact ⟨heq, habs, hrep⟩

/-! ### 2. Section 3 Related-Point Examples -/

/-- **Example (`main.tex:148–149`)**: `P([]) = (1, -1)`. -/
theorem example_pointRelated_nil :
    pointRelated [] = !₂[(1 : ℝ), -1] := by
  ext i
  fin_cases i
  · simp [pointRelated_apply_zero, pointRelatedX_nil]
  · simp [pointRelated_apply_one, pointRelatedY_nil]

/-- **Example (`main.tex:151–152`)**: `P([1]) = (1/3, -1)`. -/
theorem example_pointRelated_one :
    pointRelated [1] = !₂[(1 / 3 : ℝ), -1] := by
  have hx : pointRelatedX [1] = 1 / 3 := by
    simp [pointRelatedX_def, evPeriodicRat_def, periodicRat_singleton_two, invStep_def]
    norm_num
  have hy : pointRelatedY [1] = -1 := by
    simpa [pointRelatedY_nil] using pointRelatedY_append_one []
  ext i
  fin_cases i
  · simp [pointRelated_apply_zero, hx]
  · simp [pointRelated_apply_one, hy]

/-- **Example (`main.tex:154–155`)**: `P([2]) = (1, -5/3)`. -/
theorem example_pointRelated_two :
    pointRelated [2] = !₂[(1 : ℝ), -5 / 3] := by
  have hx : pointRelatedX [2] = 1 := by
    simpa [pointRelatedX_nil] using pointRelatedX_append_two []
  have hy : pointRelatedY [2] = -5 / 3 := by
    simp [pointRelatedY_def, evPeriodicRat_def, periodicRat_singleton_one, invStep_def]
    norm_num
  ext i
  fin_cases i
  · simp [pointRelated_apply_zero, hx]
  · simp [pointRelated_apply_one, hy]

/-! ### 3. Section 4 Known Integer Loops -/

private lemma periodicRat_cycle_witness (w : List ℕ+) (hw : w ≠ []) (q : ℚ)
    (heq : periodicRat w = q) :
    periodicRat w = q ∧ IsAbsPeriodicRat q ∧ collatzRep q = evPeriodicSeq [] w hw := by
  have habs := isAbsPeriodicRat_periodicRat hw
  have hrep := collatzRep_evPeriodicRat [] w hw
  rw [evPeriodicRat_nil_left] at hrep
  rw [heq] at habs hrep
  exact ⟨heq, habs, hrep⟩

/-- **Remark 4.6 (`main.tex:380`)**: All seven integers of Loop 4
(`[-17, -25, -37, -55, -41, -61, -91]`) have absolutely periodic Collatz representations
given by the seven cyclic shifts of `(1, 1, 1, 2, 1, 1, 4)`, and `collatzNext` steps cyclically
through `-17 → -25 → -37 → -55 → -41 → -61 → -91 → -17`. -/
theorem example_integer_loop_four :
    (periodicRat [1, 1, 1, 2, 1, 1, 4] = -17 ∧
      IsAbsPeriodicRat (-17 : ℚ) ∧
      collatzRep (-17 : ℚ) = evPeriodicSeq [] [1, 1, 1, 2, 1, 1, 4] (by simp)) ∧
    (periodicRat [1, 1, 2, 1, 1, 4, 1] = -25 ∧
      IsAbsPeriodicRat (-25 : ℚ) ∧
      collatzRep (-25 : ℚ) = evPeriodicSeq [] [1, 1, 2, 1, 1, 4, 1] (by simp)) ∧
    (periodicRat [1, 2, 1, 1, 4, 1, 1] = -37 ∧
      IsAbsPeriodicRat (-37 : ℚ) ∧
      collatzRep (-37 : ℚ) = evPeriodicSeq [] [1, 2, 1, 1, 4, 1, 1] (by simp)) ∧
    (periodicRat [2, 1, 1, 4, 1, 1, 1] = -55 ∧
      IsAbsPeriodicRat (-55 : ℚ) ∧
      collatzRep (-55 : ℚ) = evPeriodicSeq [] [2, 1, 1, 4, 1, 1, 1] (by simp)) ∧
    (periodicRat [1, 1, 4, 1, 1, 1, 2] = -41 ∧
      IsAbsPeriodicRat (-41 : ℚ) ∧
      collatzRep (-41 : ℚ) = evPeriodicSeq [] [1, 1, 4, 1, 1, 1, 2] (by simp)) ∧
    (periodicRat [1, 4, 1, 1, 1, 2, 1] = -61 ∧
      IsAbsPeriodicRat (-61 : ℚ) ∧
      collatzRep (-61 : ℚ) = evPeriodicSeq [] [1, 4, 1, 1, 1, 2, 1] (by simp)) ∧
    (periodicRat [4, 1, 1, 1, 2, 1, 1] = -91 ∧
      IsAbsPeriodicRat (-91 : ℚ) ∧
      collatzRep (-91 : ℚ) = evPeriodicSeq [] [4, 1, 1, 1, 2, 1, 1] (by simp)) ∧
    (collatzNext (-17) = -25 ∧ collatzNext (-25) = -37 ∧ collatzNext (-37) = -55 ∧
      collatzNext (-55) = -41 ∧ collatzNext (-41) = -61 ∧ collatzNext (-61) = -91 ∧
      collatzNext (-91) = -17) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact periodicRat_cycle_witness _ (by simp) (-17)
      (by simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
          norm_num)
  · exact periodicRat_cycle_witness _ (by simp) (-25)
      (by simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
          norm_num)
  · exact periodicRat_cycle_witness _ (by simp) (-37)
      (by simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
          norm_num)
  · exact periodicRat_cycle_witness _ (by simp) (-55)
      (by simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
          norm_num)
  · exact periodicRat_cycle_witness _ (by simp) (-41)
      (by simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
          norm_num)
  · exact periodicRat_cycle_witness _ (by simp) (-61)
      (by simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
          norm_num)
  · exact periodicRat_cycle_witness _ (by simp) (-91)
      (by simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
          norm_num)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (collatzNext_of_exact (q := -17) (r := -25) (e := 1) (by omega)
        (isQOdd_intCast.mpr (by decide)) (by norm_num)).2
    · exact (collatzNext_of_exact (q := -25) (r := -37) (e := 1) (by omega)
        (isQOdd_intCast.mpr (by decide)) (by norm_num)).2
    · exact (collatzNext_of_exact (q := -37) (r := -55) (e := 1) (by omega)
        (isQOdd_intCast.mpr (by decide)) (by norm_num)).2
    · exact (collatzNext_of_exact (q := -55) (r := -41) (e := 2) (by omega)
        (isQOdd_intCast.mpr (by decide)) (by norm_num)).2
    · exact (collatzNext_of_exact (q := -41) (r := -61) (e := 1) (by omega)
        (isQOdd_intCast.mpr (by decide)) (by norm_num)).2
    · exact (collatzNext_of_exact (q := -61) (r := -91) (e := 1) (by omega)
        (isQOdd_intCast.mpr (by decide)) (by norm_num)).2
    · exact (collatzNext_of_exact (q := -91) (r := -17) (e := 4) (by omega)
        (isQOdd_intCast.mpr (by decide)) (by norm_num)).2

end Papers.arxiv_2504_07970
