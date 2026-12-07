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
# Classification Tables 10, 10a, and 11 (`#108..#117`): `l₃`- and `l₄`-Optimal Free Codes

Formalizes entries `#108..#117` from Tables 10, 10a, and 11 in Section 4 (`L2095–L2204`) of
Anup Kushwaha and Om Prakash, *Hulls of Free Linear Codes over a Non-Unital Ring*
(`arXiv:2512.12335v2`), covering all `l₃`-optimal free `FineRingE`-linear codes of lengths
`6..8` and the `l₄`-optimal free `FineRingE`-linear code of length `8`, together with pairwise
permutation-inequivalence proofs for the `(8, 3, 3)` and `(8, 5, 3)` multi-entry groups.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_12335

open InformationTheory.Coding InformationTheory.Coding.FineRingECode
open scoped Matrix

private theorem codeInvariant_sysGen {k m : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2))
    (ms : List ℕ) (hm : matMatchesMasks (sysGen P) ms = true) :
    codeInvariant (FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen P))).residueCode =
      (codeWeightHist (k + m) ms, hullWeightHist (k + m) ms) := by
  rw [residueCode_generatedBy_kappaMatrix]
  exact codeInvariant_eq_of_bitmasks (sysGen P) ms (linearIndependent_row_sysGen P) hm

/-! ### Table 10 Entries (`#108..#113`, `l₃`-Optimal, Lengths `6..8`) -/

section Table10Entries

/-- Systematic tail matrix for Table 10 entry `#108` (`[6, 3, 2]`, `l₃`-optimal). -/
def tab10_1P : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- Free `FineRingE`-linear code for Table 10 entry `#108`. -/
def tab10_1Code : FineRingECode (Fin 6) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab10_1P))

/-- Parameter and `l₃`-optimality verification for `tab10_1Code`. -/
theorem tab10_1_spec :
    tab10_1Code.IsFree ∧ tab10_1Code.codeRank = 3 ∧ hullRank tab10_1Code = 3 ∧
      (tab10_1Code : Set (Fin 6 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab10_1Code 3 :=
  tableEntrySpec_sysGen tab10_1P [33, 10, 20] (by decide) (by decide) (by decide) (by decide)

/-- Systematic tail matrix for Table 10 entry `#109` (`[7, 3, 4]`, `l₃`-optimal). -/
def tab10_2P : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of !![0, 1, 1, 1; 1, 1, 0, 1; 1, 0, 1, 1]

/-- Free `FineRingE`-linear code for Table 10 entry `#109`. -/
def tab10_2Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab10_2P))

/-- Parameter and `l₃`-optimality verification for `tab10_2Code`. -/
theorem tab10_2_spec :
    tab10_2Code.IsFree ∧ tab10_2Code.codeRank = 3 ∧ hullRank tab10_2Code = 3 ∧
      (tab10_2Code : Set (Fin 7 → FineRingE)).hammingMinDist = 4 ∧
      IsOptimalHullCode tab10_2Code 3 :=
  tableEntrySpec_sysGen tab10_2P [113, 90, 108] (by decide) (by decide) (by decide) (by decide)

/-- Systematic tail matrix for Table 10 entry `#110` (`[7, 4, 3]`, `l₃`-optimal). -/
def tab10_3P : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of !![1, 1, 1; 0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- Free `FineRingE`-linear code for Table 10 entry `#110`. -/
def tab10_3Code : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab10_3P))

/-- Parameter and `l₃`-optimality verification for `tab10_3Code`. -/
theorem tab10_3_spec :
    tab10_3Code.IsFree ∧ tab10_3Code.codeRank = 4 ∧ hullRank tab10_3Code = 3 ∧
      (tab10_3Code : Set (Fin 7 → FineRingE)).hammingMinDist = 3 ∧
      IsOptimalHullCode tab10_3Code 3 :=
  tableEntrySpec_sysGen tab10_3P [113, 98, 84, 56] (by decide) (by decide) (by decide)
    (by decide)

/-- Systematic tail matrix for Table 10 entry `#111` (`[8, 3, 4]`, `l₃`-optimal). -/
def tab10_4P : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
  Matrix.of !![1, 0, 1, 1, 0; 1, 1, 1, 0, 0; 1, 0, 1, 0, 1]

/-- Free `FineRingE`-linear code for Table 10 entry `#111`. -/
def tab10_4Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab10_4P))

/-- Parameter and `l₃`-optimality verification for `tab10_4Code`. -/
theorem tab10_4_spec :
    tab10_4Code.IsFree ∧ tab10_4Code.codeRank = 3 ∧ hullRank tab10_4Code = 3 ∧
      (tab10_4Code : Set (Fin 8 → FineRingE)).hammingMinDist = 4 ∧
      IsOptimalHullCode tab10_4Code 3 :=
  tableEntrySpec_sysGen tab10_4P [105, 58, 172] (by decide) (by decide) (by decide) (by decide)

/-- Systematic tail matrix for Table 10 entry `#112` (`[8, 3, 4]`, `l₃`-optimal). -/
def tab10_5P : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
  Matrix.of !![1, 1, 0, 0, 1; 1, 0, 1, 0, 1; 1, 1, 1, 0, 0]

/-- Free `FineRingE`-linear code for Table 10 entry `#112`. -/
def tab10_5Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab10_5P))

/-- Parameter and `l₃`-optimality verification for `tab10_5Code`. -/
theorem tab10_5_spec :
    tab10_5Code.IsFree ∧ tab10_5Code.codeRank = 3 ∧ hullRank tab10_5Code = 3 ∧
      (tab10_5Code : Set (Fin 8 → FineRingE)).hammingMinDist = 4 ∧
      IsOptimalHullCode tab10_5Code 3 :=
  tableEntrySpec_sysGen tab10_5P [153, 170, 60] (by decide) (by decide) (by decide) (by decide)

/-- Systematic tail matrix for Table 10 entry `#113` (`[8, 4, 3]`, `l₃`-optimal). -/
def tab10_6P : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of !![1, 0, 0, 1; 0, 1, 0, 1; 1, 1, 0, 0; 1, 1, 0, 1]

/-- Free `FineRingE`-linear code for Table 10 entry `#113`. -/
def tab10_6Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab10_6P))

/-- Parameter and `l₃`-optimality verification for `tab10_6Code`. -/
theorem tab10_6_spec :
    tab10_6Code.IsFree ∧ tab10_6Code.codeRank = 4 ∧ hullRank tab10_6Code = 3 ∧
      (tab10_6Code : Set (Fin 8 → FineRingE)).hammingMinDist = 3 ∧
      IsOptimalHullCode tab10_6Code 3 :=
  tableEntrySpec_sysGen tab10_6P [145, 162, 52, 184] (by decide) (by decide) (by decide)
    (by decide)

end Table10Entries

/-! ### Table 10a Entries (`#114..#116`, `l₃`-Optimal, Length `8` Rank `5`) -/

section Table10aEntries

/-- Systematic tail matrix for Table 10a entry `#114` (`[8, 5, 2]`, `l₃`-optimal). -/
def tab10a_1P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![0, 1, 0; 0, 0, 1; 1, 0, 0; 0, 1, 0; 0, 1, 0]

/-- Free `FineRingE`-linear code for Table 10a entry `#114`. -/
def tab10a_1Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab10a_1P))

/-- Parameter and `l₃`-optimality verification for `tab10a_1Code`. -/
theorem tab10a_1_spec :
    tab10a_1Code.IsFree ∧ tab10a_1Code.codeRank = 5 ∧ hullRank tab10a_1Code = 3 ∧
      (tab10a_1Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab10a_1Code 3 :=
  tableEntrySpec_sysGen tab10a_1P [65, 130, 36, 72, 80] (by decide) (by decide) (by decide)
    (by decide)

/-- Systematic tail matrix for Table 10a entry `#115` (`[8, 5, 2]`, `l₃`-optimal). -/
def tab10a_2P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![1, 1, 0; 0, 0, 1; 1, 0, 0; 1, 1, 0; 0, 1, 0]

/-- Free `FineRingE`-linear code for Table 10a entry `#115`. -/
def tab10a_2Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab10a_2P))

/-- Parameter and `l₃`-optimality verification for `tab10a_2Code`. -/
theorem tab10a_2_spec :
    tab10a_2Code.IsFree ∧ tab10a_2Code.codeRank = 5 ∧ hullRank tab10a_2Code = 3 ∧
      (tab10a_2Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab10a_2Code 3 :=
  tableEntrySpec_sysGen tab10a_2P [97, 130, 36, 104, 80] (by decide) (by decide) (by decide)
    (by decide)

/-- Systematic tail matrix for Table 10a entry `#116` (`[8, 5, 2]`, `l₃`-optimal). -/
def tab10a_3P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![0, 1, 0; 1, 1, 1; 0, 0, 1; 1, 0, 0; 1, 1, 1]

/-- Free `FineRingE`-linear code for Table 10a entry `#116`. -/
def tab10a_3Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab10a_3P))

/-- Parameter and `l₃`-optimality verification for `tab10a_3Code`. -/
theorem tab10a_3_spec :
    tab10a_3Code.IsFree ∧ tab10a_3Code.codeRank = 5 ∧ hullRank tab10a_3Code = 3 ∧
      (tab10a_3Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
      IsOptimalHullCode tab10a_3Code 3 :=
  tableEntrySpec_sysGen tab10a_3P [65, 226, 132, 40, 240] (by decide) (by decide) (by decide)
    (by decide)

end Table10aEntries

/-! ### Table 11 Entry (`#117`, `l₄`-Optimal, Length `8` Rank `4`) -/

section Table11Entries

/-- Systematic tail matrix for Table 11 entry `#117` (`[8, 4, 4]`, `l₄`-optimal). -/
def tab11_1P : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of !![1, 1, 0, 1; 0, 1, 1, 1; 1, 1, 1, 0; 1, 0, 1, 1]

/-- Free `FineRingE`-linear code for Table 11 entry `#117`. -/
def tab11_1Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab11_1P))

/-- Parameter and `l₄`-optimality verification for `tab11_1Code`. -/
theorem tab11_1_spec :
    tab11_1Code.IsFree ∧ tab11_1Code.codeRank = 4 ∧ hullRank tab11_1Code = 4 ∧
      (tab11_1Code : Set (Fin 8 → FineRingE)).hammingMinDist = 4 ∧
      IsOptimalHullCode tab11_1Code 4 :=
  tableEntrySpec_sysGen tab11_1P [177, 226, 116, 216] (by decide) (by decide) (by decide)
    (by decide)

end Table11Entries

/-! ### Weight-Spectrum Invariants and Permutation Inequivalence -/

section Inequivalence

/-- Weight and hull-weight invariant for `tab10_4Code`. -/
theorem tab10_4_inv :
    codeInvariant tab10_4Code.residueCode =
      ([1, 0, 0, 0, 6, 0, 0, 0, 1], [1, 0, 0, 0, 6, 0, 0, 0, 1]) :=
  (codeInvariant_sysGen tab10_4P [105, 58, 172] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab10_5Code`. -/
theorem tab10_5_inv :
    codeInvariant tab10_5Code.residueCode =
      ([1, 0, 0, 0, 7, 0, 0, 0, 0], [1, 0, 0, 0, 7, 0, 0, 0, 0]) :=
  (codeInvariant_sysGen tab10_5P [153, 170, 60] (by decide)).trans (by decide)

/-- Pairwise permutation inequivalence of the two `(8, 3, 3)` `l₃`-optimal codes. -/
theorem l3_n8_k3_pairwise_inequiv :
    [tab10_4Code, tab10_5Code].Pairwise (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) := by
  let entries : List (FineRingECode (Fin 8) × (List ℕ × List ℕ)) :=
    [ (tab10_4Code, ([1, 0, 0, 0, 6, 0, 0, 0, 1], [1, 0, 0, 0, 6, 0, 0, 0, 1]))
    , (tab10_5Code, ([1, 0, 0, 0, 7, 0, 0, 0, 0], [1, 0, 0, 0, 7, 0, 0, 0, 0])) ]
  refine pairwise_not_isPermutationEquivalent_of_zip entries ?_ ?_ (by decide)
  · intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact tab10_4_spec.1
    · exact tab10_5_spec.1
  · intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact tab10_4_inv
    · exact tab10_5_inv

/-- Weight and hull-weight invariant for `tab10a_1Code`. -/
theorem tab10a_1_inv :
    codeInvariant tab10a_1Code.residueCode =
      ([1, 0, 8, 0, 14, 0, 8, 0, 1], [1, 0, 2, 0, 2, 0, 2, 0, 1]) :=
  (codeInvariant_sysGen tab10a_1P [65, 130, 36, 72, 80] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab10a_2Code`. -/
theorem tab10a_2_inv :
    codeInvariant tab10a_2Code.residueCode =
      ([1, 0, 4, 8, 6, 8, 4, 0, 1], [1, 0, 1, 0, 3, 0, 3, 0, 0]) :=
  (codeInvariant_sysGen tab10a_2P [97, 130, 36, 104, 80] (by decide)).trans (by decide)

/-- Weight and hull-weight invariant for `tab10a_3Code`. -/
theorem tab10a_3_inv :
    codeInvariant tab10a_3Code.residueCode =
      ([1, 0, 4, 0, 22, 0, 4, 0, 1], [1, 0, 0, 0, 6, 0, 0, 0, 1]) :=
  (codeInvariant_sysGen tab10a_3P [65, 226, 132, 40, 240] (by decide)).trans (by decide)

/-- Pairwise permutation inequivalence of the three `(8, 5, 3)` `l₃`-optimal codes. -/
theorem l3_n8_k5_pairwise_inequiv :
    [tab10a_1Code, tab10a_2Code, tab10a_3Code].Pairwise
      (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) := by
  let entries : List (FineRingECode (Fin 8) × (List ℕ × List ℕ)) :=
    [ (tab10a_1Code, ([1, 0, 8, 0, 14, 0, 8, 0, 1], [1, 0, 2, 0, 2, 0, 2, 0, 1]))
    , (tab10a_2Code, ([1, 0, 4, 8, 6, 8, 4, 0, 1], [1, 0, 1, 0, 3, 0, 3, 0, 0]))
    , (tab10a_3Code, ([1, 0, 4, 0, 22, 0, 4, 0, 1], [1, 0, 0, 0, 6, 0, 0, 0, 1])) ]
  refine pairwise_not_isPermutationEquivalent_of_zip entries ?_ ?_ (by decide)
  · intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact tab10a_1_spec.1
    · exact tab10a_2_spec.1
    · exact tab10a_3_spec.1
  · intro p hp
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact tab10a_1_inv
    · exact tab10a_2_inv
    · exact tab10a_3_inv

end Inequivalence

end Papers.arxiv_2512_12335
