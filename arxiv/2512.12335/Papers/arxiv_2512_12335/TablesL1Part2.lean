module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Om Prakash, "Hulls of Free
   Linear Codes over a Non-Unital Ring", arXiv:2512.12335 (v2),
   https://arxiv.org/abs/2512.12335. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12335.TableHelpers

/-!
# Classification Tables 3–5 (`#28..#48`): `l₁`-Optimal Free Codes (`n = 7`, `n = 8` Ranks `1..4`)

Formalizes entries `#28..#48` from Tables 3–5 in Section 4 (`L1341–L1527`) of Anup Kushwaha and
Om Prakash, *Hulls of Free Linear Codes over a Non-Unital Ring* (`arXiv:2512.12335v2`), covering
`l₁`-optimal free `FineRingE`-linear codes of length `7` and length `8` (`ranks 1..4`).

Two errata in the source tables are formally verified:
* Table 3 entries `#32` (`tab3_12Code`) and `#33` (`tab3_13Code`) are permutation-equivalent
  (`tab3_12_isPermutationEquivalent_tab3_13`); `tab3_13RepCode` supplies the distinct sixth
  `(7, 4, 1)` equivalence class.
* Table 5 entry `#48` (`tab5_5LitCode`) has minimum Hamming distance `2` instead of `3` and fails
  `l₁`-optimality (`tab5_5_lit_refuted`); `tab5_5Code` supplies the repaired `[8, 4, 3]` code.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_12335

open InformationTheory.Coding
open InformationTheory.Coding.FineRingECode
open scoped Matrix

private theorem codeInvariant_sysGen {k m : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2))
    (ms : List ℕ) (hm : matMatchesMasks (sysGen P) ms = true) :
    codeInvariant (FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen P))).residueCode =
      (codeWeightHist (k + m) ms, hullWeightHist (k + m) ms) := by
  rw [residueCode_generatedBy_kappaMatrix]
  exact codeInvariant_eq_of_bitmasks (sysGen P) ms (linearIndependent_row_sysGen P) hm

/-! ### Table 3 Entries (`#28..#34`, Length `7`) -/

section Table3Length7

/-- Binary generator matrix for Table 3 entry `#28` (`[7, 1, 6]`, `l₁`-optimal). -/
def tab3_8G : Matrix (Fin 1) (Fin 7) (ZMod 2) :=
  Matrix.of !![1, 1, 1, 1, 0, 1, 1]

/-- Free `FineRingE`-linear code for Table 3 entry `#28`. -/
def tab3_8Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix tab3_8G)

/-- Parameter and `l₁`-optimality verification for `tab3_8Code`. -/
theorem tab3_8_spec :
    tab3_8Code.IsFree ∧ tab3_8Code.codeRank = 1 ∧ hullRank tab3_8Code = 1 ∧
      (tab3_8Code : Set (Fin 7 → FineRingE)).hammingMinDist = 6 ∧
      IsOptimalHullCode tab3_8Code 1 :=
  tableEntrySpec_of_bitmasks tab3_8G [111]
    (linearIndependent_of_bitmasks tab3_8G [111] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- Binary generator matrix for Table 3 entry `#29` (`[7, 2, 4]`, `l₁`-optimal). -/
def tab3_9G : Matrix (Fin 2) (Fin 7) (ZMod 2) :=
  Matrix.of !![1, 0, 1, 1, 0, 1, 1; 0, 1, 0, 1, 1, 1, 1]

/-- Free `FineRingE`-linear code for Table 3 entry `#29`. -/
def tab3_9Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix tab3_9G)

/-- Parameter and `l₁`-optimality verification for `tab3_9Code`. -/
theorem tab3_9_spec :
    tab3_9Code.IsFree ∧ tab3_9Code.codeRank = 2 ∧ hullRank tab3_9Code = 1 ∧
      (tab3_9Code : Set (Fin 7 → FineRingE)).hammingMinDist = 4 ∧
      IsOptimalHullCode tab3_9Code 1 :=
  tableEntrySpec_of_bitmasks tab3_9G [109, 122]
    (linearIndependent_of_bitmasks tab3_9G [109, 122] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- Systematic tail matrix for Table 3 entry `#30` (`[7, 3, 3]`, `l₁`-optimal). -/
def tab3_10P : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of !![1, 1, 0, 1; 1, 1, 0, 0; 1, 0, 1, 1]

/-- Free `FineRingE`-linear code for Table 3 entry `#30`. -/
def tab3_10Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab3_10P))

/-- Parameter and `l₁`-optimality verification for `tab3_10Code`. -/
theorem tab3_10_spec :
    tab3_10Code.IsFree ∧ tab3_10Code.codeRank = 3 ∧ hullRank tab3_10Code = 1 ∧
      (tab3_10Code : Set (Fin 7 → FineRingE)).hammingMinDist = 3 ∧
      IsOptimalHullCode tab3_10Code 1 :=
  tableEntrySpec_sysGen tab3_10P [89, 26, 108] (by decide) (by decide) (by decide) (by decide)

/-- Systematic tail matrix for Table 3 entry `#31` (`[7, 4, 2]`, `l₁`-optimal). -/
def tab3_11P : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of !![0, 1, 0; 1, 0, 1; 0, 1, 0; 0, 1, 0]

/-- Free `FineRingE`-linear code for Table 3 entry `#31`. -/
def tab3_11Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab3_11P))

/-- Parameter and `l₁`-optimality verification for `tab3_11Code`. -/
theorem tab3_11_spec :
    tab3_11Code.IsFree ∧ tab3_11Code.codeRank = 4 ∧ hullRank tab3_11Code = 1 ∧
      (tab3_11Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab3_11Code 1 :=
  tableEntrySpec_sysGen tab3_11P [33, 82, 36, 40] (by decide) (by decide) (by decide) (by decide)

/-- Systematic tail matrix for Table 3 entry `#32` (`[7, 4, 2]`, `l₁`-optimal). -/
def tab3_12P : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of !![0, 1, 0; 1, 0, 1; 0, 1, 0; 0, 1, 1]

/-- Free `FineRingE`-linear code for Table 3 entry `#32`. -/
def tab3_12Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab3_12P))

/-- Parameter and `l₁`-optimality verification for `tab3_12Code`. -/
theorem tab3_12_spec :
    tab3_12Code.IsFree ∧ tab3_12Code.codeRank = 4 ∧ hullRank tab3_12Code = 1 ∧
      (tab3_12Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab3_12Code 1 :=
  tableEntrySpec_sysGen tab3_12P [33, 82, 36, 104] (by decide) (by decide) (by decide) (by decide)

/-- Literal systematic tail matrix for Table 3 entry `#33` (`[7, 4, 2]`, `l₁`-optimal). -/
def tab3_13P : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of !![1, 1, 0; 1, 0, 1; 0, 1, 0; 0, 1, 0]

/-- Free `FineRingE`-linear code for literal Table 3 entry `#33`. -/
def tab3_13Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab3_13P))

/-- Parameter and `l₁`-optimality verification for literal `tab3_13Code`. -/
theorem tab3_13_spec :
    tab3_13Code.IsFree ∧ tab3_13Code.codeRank = 4 ∧ hullRank tab3_13Code = 1 ∧
      (tab3_13Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab3_13Code 1 :=
  tableEntrySpec_sysGen tab3_13P [49, 82, 36, 40] (by decide) (by decide) (by decide) (by decide)

/-- Explicit coordinate permutation witness identifying literal `#32` and `#33` in Table 3. -/
def perm32_33 : Equiv.Perm (Fin 7) where
  toFun := ![2, 1, 3, 0, 6, 5, 4]
  invFun := ![3, 1, 0, 2, 6, 5, 4]
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Erratum `#32/#33`: literal `tab3_12Code` and `tab3_13Code` are permutation-equivalent. -/
theorem tab3_12_isPermutationEquivalent_tab3_13 :
    tab3_12Code.IsPermutationEquivalent tab3_13Code := by
  refine isPermutationEquivalent_generatedBy_kappaMatrix_of_reindex perm32_33 ?_
  refine reindex_generatedBy_eq_of_mul perm32_33
    (Matrix.of !![(0 : ZMod 2), 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1; 1, 0, 0, 0])
    (linearIndependent_row_sysGen tab3_12P) (linearIndependent_row_sysGen tab3_13P) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Repaired sixth `(7, 4, 1)` systematic tail matrix replacing duplicated entry `#33`. -/
def tab3_13RepP : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of !![1, 1, 0; 1, 0, 1; 1, 1, 0; 0, 1, 0]

/-- Repaired sixth `(7, 4, 1)` `FineRingE`-linear code replacing duplicated entry `#33`. -/
def tab3_13RepCode : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab3_13RepP))

/-- Parameter and `l₁`-optimality verification for `tab3_13RepCode`. -/
theorem tab3_13Rep_spec :
    tab3_13RepCode.IsFree ∧ tab3_13RepCode.codeRank = 4 ∧ hullRank tab3_13RepCode = 1 ∧
      (tab3_13RepCode : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab3_13RepCode 1 :=
  tableEntrySpec_sysGen tab3_13RepP [49, 82, 52, 40] (by decide) (by decide) (by decide)
    (by decide)

/-- Systematic tail matrix for Table 3 entry `#34` (`[7, 4, 2]`, `l₁`-optimal). -/
def tab3_14P : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of !![1, 1, 0; 1, 0, 1; 1, 0, 0; 1, 0, 0]

/-- Free `FineRingE`-linear code for Table 3 entry `#34`. -/
def tab3_14Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab3_14P))

/-- Parameter and `l₁`-optimality verification for `tab3_14Code`. -/
theorem tab3_14_spec :
    tab3_14Code.IsFree ∧ tab3_14Code.codeRank = 4 ∧ hullRank tab3_14Code = 1 ∧
      (tab3_14Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab3_14Code 1 :=
  tableEntrySpec_sysGen tab3_14P [49, 82, 20, 24] (by decide) (by decide) (by decide) (by decide)

end Table3Length7

/-! ### Table 4 Entries (`#35..#43`, Length `7`) -/

section Table4Length7

/-- Systematic tail matrix for Table 4 entry `#35` (`[7, 4, 2]`, `l₁`-optimal). -/
def tab4_1P : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of !![0, 1, 1; 1, 1, 1; 0, 1, 0; 1, 1, 0]

/-- Free `FineRingE`-linear code for Table 4 entry `#35`. -/
def tab4_1Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab4_1P))

/-- Parameter and `l₁`-optimality verification for `tab4_1Code`. -/
theorem tab4_1_spec :
    tab4_1Code.IsFree ∧ tab4_1Code.codeRank = 4 ∧ hullRank tab4_1Code = 1 ∧
      (tab4_1Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab4_1Code 1 :=
  tableEntrySpec_sysGen tab4_1P [97, 114, 36, 56] (by decide) (by decide) (by decide) (by decide)

/-- Systematic tail matrix for Table 4 entry `#36` (`[7, 4, 2]`, `l₁`-optimal). -/
def tab4_2P : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of !![0, 1, 0; 1, 0, 1; 0, 0, 1; 0, 0, 1]

/-- Free `FineRingE`-linear code for Table 4 entry `#36`. -/
def tab4_2Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab4_2P))

/-- Parameter and `l₁`-optimality verification for `tab4_2Code`. -/
theorem tab4_2_spec :
    tab4_2Code.IsFree ∧ tab4_2Code.codeRank = 4 ∧ hullRank tab4_2Code = 1 ∧
      (tab4_2Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab4_2Code 1 :=
  tableEntrySpec_sysGen tab4_2P [33, 82, 68, 72] (by decide) (by decide) (by decide) (by decide)

/-- Systematic tail matrix for Table 4 entry `#37` (`[7, 5, 2]`, `l₁`-optimal). -/
def tab4_3P : Matrix (Fin 5) (Fin 2) (ZMod 2) :=
  Matrix.of !![0, 1; 0, 1; 0, 1; 0, 1; 0, 1]

/-- Free `FineRingE`-linear code for Table 4 entry `#37`. -/
def tab4_3Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab4_3P))

/-- Parameter and `l₁`-optimality verification for `tab4_3Code`. -/
theorem tab4_3_spec :
    tab4_3Code.IsFree ∧ tab4_3Code.codeRank = 5 ∧ hullRank tab4_3Code = 1 ∧
      (tab4_3Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab4_3Code 1 :=
  tableEntrySpec_sysGen tab4_3P [65, 66, 68, 72, 80] (by decide) (by decide) (by decide)
    (by decide)

/-- Systematic tail matrix for Table 4 entry `#38` (`[7, 5, 2]`, `l₁`-optimal). -/
def tab4_4P : Matrix (Fin 5) (Fin 2) (ZMod 2) :=
  Matrix.of !![1, 0; 0, 1; 1, 0; 1, 0; 0, 1]

/-- Free `FineRingE`-linear code for Table 4 entry `#38`. -/
def tab4_4Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab4_4P))

/-- Parameter and `l₁`-optimality verification for `tab4_4Code`. -/
theorem tab4_4_spec :
    tab4_4Code.IsFree ∧ tab4_4Code.codeRank = 5 ∧ hullRank tab4_4Code = 1 ∧
      (tab4_4Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab4_4Code 1 :=
  tableEntrySpec_sysGen tab4_4P [33, 66, 36, 40, 80] (by decide) (by decide) (by decide)
    (by decide)

/-- Systematic tail matrix for Table 4 entry `#39` (`[7, 5, 2]`, `l₁`-optimal). -/
def tab4_5P : Matrix (Fin 5) (Fin 2) (ZMod 2) :=
  Matrix.of !![1, 0; 0, 1; 0, 1; 0, 1; 0, 1]

/-- Free `FineRingE`-linear code for Table 4 entry `#39`. -/
def tab4_5Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab4_5P))

/-- Parameter and `l₁`-optimality verification for `tab4_5Code`. -/
theorem tab4_5_spec :
    tab4_5Code.IsFree ∧ tab4_5Code.codeRank = 5 ∧ hullRank tab4_5Code = 1 ∧
      (tab4_5Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab4_5Code 1 :=
  tableEntrySpec_sysGen tab4_5P [33, 66, 68, 72, 80] (by decide) (by decide) (by decide)
    (by decide)

/-- Systematic tail matrix for Table 4 entry `#40` (`[7, 5, 2]`, `l₁`-optimal). -/
def tab4_6P : Matrix (Fin 5) (Fin 2) (ZMod 2) :=
  Matrix.of !![1, 1; 0, 1; 1, 1; 0, 1; 0, 1]

/-- Free `FineRingE`-linear code for Table 4 entry `#40`. -/
def tab4_6Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab4_6P))

/-- Parameter and `l₁`-optimality verification for `tab4_6Code`. -/
theorem tab4_6_spec :
    tab4_6Code.IsFree ∧ tab4_6Code.codeRank = 5 ∧ hullRank tab4_6Code = 1 ∧
      (tab4_6Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab4_6Code 1 :=
  tableEntrySpec_sysGen tab4_6P [97, 66, 100, 72, 80] (by decide) (by decide) (by decide)
    (by decide)

/-- Systematic tail matrix for Table 4 entry `#41` (`[7, 5, 2]`, `l₁`-optimal). -/
def tab4_7P : Matrix (Fin 5) (Fin 2) (ZMod 2) :=
  Matrix.of !![1, 1; 1, 0; 1, 1; 0, 1; 0, 1]

/-- Free `FineRingE`-linear code for Table 4 entry `#41`. -/
def tab4_7Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab4_7P))

/-- Parameter and `l₁`-optimality verification for `tab4_7Code`. -/
theorem tab4_7_spec :
    tab4_7Code.IsFree ∧ tab4_7Code.codeRank = 5 ∧ hullRank tab4_7Code = 1 ∧
      (tab4_7Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab4_7Code 1 :=
  tableEntrySpec_sysGen tab4_7P [97, 34, 100, 72, 80] (by decide) (by decide) (by decide)
    (by decide)

/-- Systematic tail matrix for Table 4 entry `#42` (`[7, 6, 1]`, `l₁`-optimal). -/
def tab4_8P : Matrix (Fin 6) (Fin 1) (ZMod 2) :=
  Matrix.of !![0; 0; 0; 0; 0; 1]

/-- Free `FineRingE`-linear code for Table 4 entry `#42`. -/
def tab4_8Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab4_8P))

/-- Parameter and `l₁`-optimality verification for `tab4_8Code`. -/
theorem tab4_8_spec :
    tab4_8Code.IsFree ∧ tab4_8Code.codeRank = 6 ∧ hullRank tab4_8Code = 1 ∧
      (tab4_8Code : Set (Fin 7 → FineRingE)).hammingMinDist = 1 ∧
      IsOptimalHullCode tab4_8Code 1 :=
  tableEntrySpec_sysGen tab4_8P [1, 2, 4, 8, 16, 96] (by decide) (by decide) (by decide)
    (by decide)

/-- Systematic tail matrix for Table 4 entry `#43` (`[7, 6, 1]`, `l₁`-optimal). -/
def tab4_9P : Matrix (Fin 6) (Fin 1) (ZMod 2) :=
  Matrix.of !![1; 1; 1; 1; 1; 0]

/-- Free `FineRingE`-linear code for Table 4 entry `#43`. -/
def tab4_9Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab4_9P))

/-- Parameter and `l₁`-optimality verification for `tab4_9Code`. -/
theorem tab4_9_spec :
    tab4_9Code.IsFree ∧ tab4_9Code.codeRank = 6 ∧ hullRank tab4_9Code = 1 ∧
      (tab4_9Code : Set (Fin 7 → FineRingE)).hammingMinDist = 1 ∧
      IsOptimalHullCode tab4_9Code 1 :=
  tableEntrySpec_sysGen tab4_9P [65, 66, 68, 72, 80, 32] (by decide) (by decide) (by decide)
    (by decide)

end Table4Length7

/-! ### Table 5 Entries (`#44..#48`, Length `7` and Length `8` Ranks `1..4`) -/

section Table5Entries

/-- Systematic tail matrix for Table 5 entry `#44` (`[7, 6, 1]`, `l₁`-optimal). -/
def tab5_1P : Matrix (Fin 6) (Fin 1) (ZMod 2) :=
  Matrix.of !![1; 0; 1; 0; 1; 0]

/-- Free `FineRingE`-linear code for Table 5 entry `#44`. -/
def tab5_1Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab5_1P))

/-- Parameter and `l₁`-optimality verification for `tab5_1Code`. -/
theorem tab5_1_spec :
    tab5_1Code.IsFree ∧ tab5_1Code.codeRank = 6 ∧ hullRank tab5_1Code = 1 ∧
      (tab5_1Code : Set (Fin 7 → FineRingE)).hammingMinDist = 1 ∧
      IsOptimalHullCode tab5_1Code 1 :=
  tableEntrySpec_sysGen tab5_1P [65, 2, 68, 8, 80, 32] (by decide) (by decide) (by decide)
    (by decide)

/-- Binary generator matrix for Table 5 entry `#45` (`[8, 1, 8]`, `l₁`-optimal). -/
def tab5_2G : Matrix (Fin 1) (Fin 8) (ZMod 2) :=
  Matrix.of !![1, 1, 1, 1, 1, 1, 1, 1]

/-- Free `FineRingE`-linear code for Table 5 entry `#45`. -/
def tab5_2Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix tab5_2G)

/-- Parameter and `l₁`-optimality verification for `tab5_2Code`. -/
theorem tab5_2_spec :
    tab5_2Code.IsFree ∧ tab5_2Code.codeRank = 1 ∧ hullRank tab5_2Code = 1 ∧
      (tab5_2Code : Set (Fin 8 → FineRingE)).hammingMinDist = 8 ∧
      IsOptimalHullCode tab5_2Code 1 :=
  tableEntrySpec_of_bitmasks tab5_2G [255]
    (linearIndependent_of_bitmasks tab5_2G [255] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- Binary generator matrix for Table 5 entry `#46` (`[8, 2, 4]`, `l₁`-optimal). -/
def tab5_3G : Matrix (Fin 2) (Fin 8) (ZMod 2) :=
  Matrix.of !![1, 0, 1, 0, 1, 1, 0, 0; 0, 1, 1, 1, 0, 1, 0, 1]

/-- Free `FineRingE`-linear code for Table 5 entry `#46`. -/
def tab5_3Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix tab5_3G)

/-- Parameter and `l₁`-optimality verification for `tab5_3Code`. -/
theorem tab5_3_spec :
    tab5_3Code.IsFree ∧ tab5_3Code.codeRank = 2 ∧ hullRank tab5_3Code = 1 ∧
      (tab5_3Code : Set (Fin 8 → FineRingE)).hammingMinDist = 4 ∧
      IsOptimalHullCode tab5_3Code 1 :=
  tableEntrySpec_of_bitmasks tab5_3G [53, 174]
    (linearIndependent_of_bitmasks tab5_3G [53, 174] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- Systematic tail matrix for Table 5 entry `#47` (`[8, 3, 4]`, `l₁`-optimal). -/
def tab5_4P : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
  Matrix.of !![1, 1, 1, 0, 0; 1, 1, 0, 1, 0; 0, 1, 1, 0, 1]

/-- Free `FineRingE`-linear code for Table 5 entry `#47`. -/
def tab5_4Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab5_4P))

/-- Parameter and `l₁`-optimality verification for `tab5_4Code`. -/
theorem tab5_4_spec :
    tab5_4Code.IsFree ∧ tab5_4Code.codeRank = 3 ∧ hullRank tab5_4Code = 1 ∧
      (tab5_4Code : Set (Fin 8 → FineRingE)).hammingMinDist = 4 ∧
      IsOptimalHullCode tab5_4Code 1 :=
  tableEntrySpec_sysGen tab5_4P [57, 90, 180] (by decide) (by decide) (by decide) (by decide)

/-- Repaired systematic tail matrix for Table 5 entry `#48` (`[8, 4, 3]`, `l₁`-optimal). -/
def tab5_5P : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of !![1, 0, 0, 1; 1, 1, 0, 0; 1, 0, 1, 1; 1, 0, 1, 0]

/-- Free `FineRingE`-linear code for repaired Table 5 entry `#48`. -/
def tab5_5Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab5_5P))

/-- Parameter and `l₁`-optimality verification for repaired `tab5_5Code`. -/
theorem tab5_5_spec :
    tab5_5Code.IsFree ∧ tab5_5Code.codeRank = 4 ∧ hullRank tab5_5Code = 1 ∧
      (tab5_5Code : Set (Fin 8 → FineRingE)).hammingMinDist = 3 ∧
      IsOptimalHullCode tab5_5Code 1 :=
  tableEntrySpec_sysGen tab5_5P [145, 50, 212, 88] (by decide) (by decide) (by decide) (by decide)

/-- Literal systematic tail matrix printed for Table 5 entry `#48`. -/
def tab5_5LitP : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of !![1, 0, 0, 1; 1, 1, 0, 0; 1, 0, 0, 1; 1, 0, 1, 0]

/-- Free `FineRingE`-linear code for literal Table 5 entry `#48`. -/
def tab5_5LitCode : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab5_5LitP))

/-- Erratum `#48`: literal `tab5_5LitCode` has minimum Hamming distance `2` and fails
`l₁`-optimality, witnessed by `tab5_5Code`. -/
theorem tab5_5_lit_refuted :
    tab5_5LitCode.IsFree ∧ tab5_5LitCode.codeRank = 4 ∧ hullRank tab5_5LitCode = 1 ∧
      (tab5_5LitCode : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
      ¬ IsOptimalHullCode tab5_5LitCode 1 := by
  have hparams : tab5_5LitCode.IsFree ∧ tab5_5LitCode.codeRank = 4 ∧
      hullRank tab5_5LitCode = 1 ∧
      (tab5_5LitCode : Set (Fin 8 → FineRingE)).hammingMinDist = 2 :=
    codeParams_of_bitmasks (sysGen tab5_5LitP) [145, 50, 148, 88]
      (linearIndependent_row_sysGen tab5_5LitP) (by decide) (by decide) (by decide)
  obtain ⟨hfree, hrank, hhull, hdist⟩ := hparams
  refine ⟨hfree, hrank, hhull, hdist, fun hopt ↦ ?_⟩
  obtain ⟨hfree', hrank', hhull', hdist', _⟩ := tab5_5_spec
  have hle := hopt.le_hammingMinDist hfree' (by rw [hrank, hrank']) hhull'
  omega

end Table5Entries

/-! ### Weight-Spectrum Invariants and Permutation Inequivalence -/

section Inequivalence

/-- Weight and hull-weight invariant for `tab3_11Code`. -/
theorem tab3_11_inv :
    codeInvariant tab3_11Code.residueCode =
      ([1, 0, 6, 1, 1, 6, 0, 1], [1, 0, 0, 0, 1, 0, 0, 0]) :=
  (codeInvariant_sysGen tab3_11P [33, 82, 36, 40] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab3_12Code`. -/
theorem tab3_12_inv :
    codeInvariant tab3_12Code.residueCode =
      ([1, 0, 3, 4, 3, 4, 1, 0], [1, 0, 0, 0, 0, 0, 1, 0]) :=
  (codeInvariant_sysGen tab3_12P [33, 82, 36, 104] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab3_13RepCode`. -/
theorem tab3_13Rep_inv :
    codeInvariant tab3_13RepCode.residueCode =
      ([1, 0, 2, 5, 5, 2, 0, 1], [1, 0, 0, 0, 1, 0, 0, 0]) :=
  (codeInvariant_sysGen tab3_13RepP [49, 82, 52, 40] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab3_14Code`. -/
theorem tab3_14_inv :
    codeInvariant tab3_14Code.residueCode =
      ([1, 0, 3, 6, 1, 2, 3, 0], [1, 0, 0, 0, 1, 0, 0, 0]) :=
  (codeInvariant_sysGen tab3_14P [49, 82, 20, 24] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab4_1Code`. -/
theorem tab4_1_inv :
    codeInvariant tab4_1Code.residueCode =
      ([1, 0, 1, 6, 5, 2, 1, 0], [1, 0, 0, 0, 1, 0, 0, 0]) :=
  (codeInvariant_sysGen tab4_1P [97, 114, 36, 56] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab4_2Code`. -/
theorem tab4_2_inv :
    codeInvariant tab4_2Code.residueCode =
      ([1, 0, 4, 3, 3, 4, 0, 1], [1, 0, 1, 0, 0, 0, 0, 0]) :=
  (codeInvariant_sysGen tab4_2P [33, 82, 68, 72] (by decide)).trans (by decide)

/-- Pairwise permutation inequivalence of the six `(7, 4, 1)` `l₁`-optimal codes. -/
theorem l1_n7_k4_pairwise_inequiv :
    [tab3_11Code, tab3_12Code, tab3_13RepCode, tab3_14Code, tab4_1Code, tab4_2Code].Pairwise
      (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) := by
  let entries : List (FineRingECode (Fin 7) × (List ℕ × List ℕ)) :=
    [ (tab3_11Code, ([1, 0, 6, 1, 1, 6, 0, 1], [1, 0, 0, 0, 1, 0, 0, 0]))
    , (tab3_12Code, ([1, 0, 3, 4, 3, 4, 1, 0], [1, 0, 0, 0, 0, 0, 1, 0]))
    , (tab3_13RepCode, ([1, 0, 2, 5, 5, 2, 0, 1], [1, 0, 0, 0, 1, 0, 0, 0]))
    , (tab3_14Code, ([1, 0, 3, 6, 1, 2, 3, 0], [1, 0, 0, 0, 1, 0, 0, 0]))
    , (tab4_1Code, ([1, 0, 1, 6, 5, 2, 1, 0], [1, 0, 0, 0, 1, 0, 0, 0]))
    , (tab4_2Code, ([1, 0, 4, 3, 3, 4, 0, 1], [1, 0, 1, 0, 0, 0, 0, 0])) ]
  refine pairwise_not_isPermutationEquivalent_of_zip entries ?_ ?_ (by decide)
  · intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tab3_11_spec.1
    · exact tab3_12_spec.1
    · exact tab3_13Rep_spec.1
    · exact tab3_14_spec.1
    · exact tab4_1_spec.1
    · exact tab4_2_spec.1
  · intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tab3_11_inv
    · exact tab3_12_inv
    · exact tab3_13Rep_inv
    · exact tab3_14_inv
    · exact tab4_1_inv
    · exact tab4_2_inv

/-- Weight and hull-weight invariant for `tab4_3Code`. -/
theorem tab4_3_inv :
    codeInvariant tab4_3Code.residueCode =
      ([1, 0, 15, 0, 15, 0, 1, 0], [1, 0, 0, 0, 0, 0, 1, 0]) :=
  (codeInvariant_sysGen tab4_3P [65, 66, 68, 72, 80] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab4_4Code`. -/
theorem tab4_4_inv :
    codeInvariant tab4_4Code.residueCode =
      ([1, 0, 9, 0, 19, 0, 3, 0], [1, 0, 0, 0, 1, 0, 0, 0]) :=
  (codeInvariant_sysGen tab4_4P [33, 66, 36, 40, 80] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab4_5Code`. -/
theorem tab4_5_inv :
    codeInvariant tab4_5Code.residueCode =
      ([1, 0, 11, 0, 15, 0, 5, 0], [1, 0, 1, 0, 0, 0, 0, 0]) :=
  (codeInvariant_sysGen tab4_5P [33, 66, 68, 72, 80] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab4_6Code`. -/
theorem tab4_6_inv :
    codeInvariant tab4_6Code.residueCode =
      ([1, 0, 7, 8, 7, 8, 1, 0], [1, 0, 0, 0, 0, 0, 1, 0]) :=
  (codeInvariant_sysGen tab4_6P [97, 66, 100, 72, 80] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab4_7Code`. -/
theorem tab4_7_inv :
    codeInvariant tab4_7Code.residueCode =
      ([1, 0, 5, 12, 7, 4, 3, 0], [1, 0, 0, 0, 1, 0, 0, 0]) :=
  (codeInvariant_sysGen tab4_7P [97, 34, 100, 72, 80] (by decide)).trans (by decide)

/-- Pairwise permutation inequivalence of the five `(7, 5, 1)` `l₁`-optimal codes. -/
theorem l1_n7_k5_pairwise_inequiv :
    [tab4_3Code, tab4_4Code, tab4_5Code, tab4_6Code, tab4_7Code].Pairwise
      (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) := by
  let entries : List (FineRingECode (Fin 7) × (List ℕ × List ℕ)) :=
    [ (tab4_3Code, ([1, 0, 15, 0, 15, 0, 1, 0], [1, 0, 0, 0, 0, 0, 1, 0]))
    , (tab4_4Code, ([1, 0, 9, 0, 19, 0, 3, 0], [1, 0, 0, 0, 1, 0, 0, 0]))
    , (tab4_5Code, ([1, 0, 11, 0, 15, 0, 5, 0], [1, 0, 1, 0, 0, 0, 0, 0]))
    , (tab4_6Code, ([1, 0, 7, 8, 7, 8, 1, 0], [1, 0, 0, 0, 0, 0, 1, 0]))
    , (tab4_7Code, ([1, 0, 5, 12, 7, 4, 3, 0], [1, 0, 0, 0, 1, 0, 0, 0])) ]
  refine pairwise_not_isPermutationEquivalent_of_zip entries ?_ ?_ (by decide)
  · intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact tab4_3_spec.1
    · exact tab4_4_spec.1
    · exact tab4_5_spec.1
    · exact tab4_6_spec.1
    · exact tab4_7_spec.1
  · intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact tab4_3_inv
    · exact tab4_4_inv
    · exact tab4_5_inv
    · exact tab4_6_inv
    · exact tab4_7_inv

/-- Weight and hull-weight invariant for `tab4_8Code`. -/
theorem tab4_8_inv :
    codeInvariant tab4_8Code.residueCode =
      ([1, 5, 11, 15, 15, 11, 5, 1], [1, 0, 1, 0, 0, 0, 0, 0]) :=
  (codeInvariant_sysGen tab4_8P [1, 2, 4, 8, 16, 96] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab4_9Code`. -/
theorem tab4_9_inv :
    codeInvariant tab4_9Code.residueCode =
      ([1, 1, 15, 15, 15, 15, 1, 1], [1, 0, 0, 0, 0, 0, 1, 0]) :=
  (codeInvariant_sysGen tab4_9P [65, 66, 68, 72, 80, 32] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab5_1Code`. -/
theorem tab5_1_inv :
    codeInvariant tab5_1Code.residueCode =
      ([1, 3, 9, 19, 19, 9, 3, 1], [1, 0, 0, 0, 1, 0, 0, 0]) :=
  (codeInvariant_sysGen tab5_1P [65, 2, 68, 8, 80, 32] (by decide)).trans (by decide)

/-- Pairwise permutation inequivalence of the three `(7, 6, 1)` `l₁`-optimal codes. -/
theorem l1_n7_k6_pairwise_inequiv :
    [tab4_8Code, tab4_9Code, tab5_1Code].Pairwise
      (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) := by
  let entries : List (FineRingECode (Fin 7) × (List ℕ × List ℕ)) :=
    [ (tab4_8Code, ([1, 5, 11, 15, 15, 11, 5, 1], [1, 0, 1, 0, 0, 0, 0, 0]))
    , (tab4_9Code, ([1, 1, 15, 15, 15, 15, 1, 1], [1, 0, 0, 0, 0, 0, 1, 0]))
    , (tab5_1Code, ([1, 3, 9, 19, 19, 9, 3, 1], [1, 0, 0, 0, 1, 0, 0, 0])) ]
  refine pairwise_not_isPermutationEquivalent_of_zip entries ?_ ?_ (by decide)
  · intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact tab4_8_spec.1
    · exact tab4_9_spec.1
    · exact tab5_1_spec.1
  · intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact tab4_8_inv
    · exact tab4_9_inv
    · exact tab5_1_inv

end Inequivalence

end Papers.arxiv_2512_12335
