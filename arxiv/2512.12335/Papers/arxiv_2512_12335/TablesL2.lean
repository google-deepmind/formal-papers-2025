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
# Classification Tables 8–9a (`#79..#107`): `l₂`-Optimal Free Codes (`n = 4..8`)

Formalizes entries `#79..#107` from Tables 8–9a in Section 4 (`L1855–L2093`) of Anup Kushwaha
and Om Prakash, *Hulls of Free Linear Codes over a Non-Unital Ring* (`arXiv:2512.12335v2`),
covering `l₂`-optimal free `FineRingE`-linear codes of lengths `4..8`.

Two errata in the source tables are formally verified:
* Table 8 entry `#92` (`tab8_14LitCode`, `Tab8 L1939`) has hull rank `1` (not `2`) and minimum
  Hamming distance `1` (not `2`), failing `l₂`-optimality (`tab8_14_lit_refuted`); `tab8_14Code`
  supplies the repaired `[7, 4, 2]` `l₂`-optimal code.
* Table 9a entry `#107` (`tab9a_2LitCode`, `Tab9a L2083`) has hull rank `0` (not `2`), failing
  `l₂`-optimality (`tab9a_2_lit_refuted`); `tab9a_2Code` supplies the repaired `[8, 6, 2]`
  `l₂`-optimal code.

Pairwise permutation inequivalence is proved for all `8` multi-entry `(n, k, 2)` classes via
`codeInvariant` (`_inv`). All proofs use standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_12335

open InformationTheory.Coding InformationTheory.Coding.FineRingECode
open scoped Matrix

private lemma fullSpec {n k l d : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (ms : List ℕ)
    (hc : (matMatchesMasks G ms && linearIndepCheck n ms &&
      minDistChecks n d ms && hullCountCheck n l ms &&
      hasAnalyticalDistBound n k l d) = true) :
    let C := generatedBy (FineRingE.kappaMatrix G)
    C.IsFree ∧ C.codeRank = k ∧ hullRank C = l ∧
      (C : Set (Fin n → FineRingE)).hammingMinDist = d ∧ IsOptimalHullCode C l := by
  simp only [Bool.and_eq_true] at hc
  exact tableEntrySpec_of_bitmasks G ms
    (linearIndependent_of_bitmasks G ms hc.1.1.1.1 hc.1.1.1.2)
    hc.1.1.1.1 hc.1.1.2 hc.1.2 hc.2

private lemma sysSpec {k m l d : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2)) (ms : List ℕ)
    (hc : (matMatchesMasks (sysGen P) ms && minDistChecks (k + m) d ms &&
      hullCountCheck (k + m) l ms && hasAnalyticalDistBound (k + m) k l d) = true) :
    let C := generatedBy (FineRingE.kappaMatrix (sysGen P))
    C.IsFree ∧ C.codeRank = k ∧ hullRank C = l ∧
      (C : Set (Fin (k + m) → FineRingE)).hammingMinDist = d ∧ IsOptimalHullCode C l := by
  simp only [Bool.and_eq_true] at hc
  exact tableEntrySpec_sysGen P ms hc.1.1.1 hc.1.1.2 hc.1.2 hc.2

private lemma sysInv {k m : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2)) (ms : List ℕ)
    {res : List ℕ × List ℕ}
    (hc : (matMatchesMasks (sysGen P) ms &&
      decide ((codeWeightHist (k + m) ms, hullWeightHist (k + m) ms) = res)) = true) :
    codeInvariant (generatedBy (FineRingE.kappaMatrix (sysGen P))).residueCode = res := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [residueCode_generatedBy_kappaMatrix,
    codeInvariant_eq_of_bitmasks (sysGen P) ms (linearIndependent_row_sysGen P) hc.1, hc.2]

private lemma fullInv {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (ms : List ℕ)
    {res : List ℕ × List ℕ}
    (hc : (matMatchesMasks G ms && linearIndepCheck n ms &&
      decide ((codeWeightHist n ms, hullWeightHist n ms) = res)) = true) :
    codeInvariant (generatedBy (FineRingE.kappaMatrix G)).residueCode = res := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [residueCode_generatedBy_kappaMatrix,
    codeInvariant_eq_of_bitmasks G ms (linearIndependent_of_bitmasks G ms hc.1.1 hc.1.2) hc.1.1,
    hc.2]

private lemma neq_of_inv {n : ℕ} {C₁ C₂ : FineRingECode (Fin n)} {v₁ v₂ : List ℕ × List ℕ}
    (h₁ : C₁.IsFree) (h₂ : C₂.IsFree)
    (i₁ : codeInvariant C₁.residueCode = v₁) (i₂ : codeInvariant C₂.residueCode = v₂)
    (hne : decide (v₁ ≠ v₂) = true) : ¬ C₁.IsPermutationEquivalent C₂ := fun h ↦
  decide_eq_true_eq.mp hne
    (i₁.symm.trans ((codeInvariant_eq_of_isPermutationEquivalent h₁ h₂ h).trans i₂))

private lemma pw2 {n : ℕ} {C₁ C₂ : FineRingECode (Fin n)} {v₁ v₂ : List ℕ × List ℕ}
    (h₁ : C₁.IsFree) (h₂ : C₂.IsFree)
    (i₁ : codeInvariant C₁.residueCode = v₁) (i₂ : codeInvariant C₂.residueCode = v₂)
    (hne : decide (v₁ ≠ v₂) = true) :
    [C₁, C₂].Pairwise (fun A B ↦ ¬ A.IsPermutationEquivalent B) :=
  List.pairwise_cons.mpr
    ⟨by simp [neq_of_inv h₁ h₂ i₁ i₂ hne], List.pairwise_singleton _ _⟩

private lemma pw3 {n : ℕ} {C₁ C₂ C₃ : FineRingECode (Fin n)} {v₁ v₂ v₃ : List ℕ × List ℕ}
    (h₁ : C₁.IsFree) (h₂ : C₂.IsFree) (h₃ : C₃.IsFree)
    (i₁ : codeInvariant C₁.residueCode = v₁) (i₂ : codeInvariant C₂.residueCode = v₂)
    (i₃ : codeInvariant C₃.residueCode = v₃)
    (h₁₂ : decide (v₁ ≠ v₂) = true) (h₁₃ : decide (v₁ ≠ v₃) = true)
    (h₂₃ : decide (v₂ ≠ v₃) = true) :
    [C₁, C₂, C₃].Pairwise (fun A B ↦ ¬ A.IsPermutationEquivalent B) :=
  List.pairwise_cons.mpr
    ⟨by simp [neq_of_inv h₁ h₂ i₁ i₂ h₁₂, neq_of_inv h₁ h₃ i₁ i₃ h₁₃],
      pw2 h₂ h₃ i₂ i₃ h₂₃⟩

/-! ### Table 8 Entries (`#79..#93`, Lengths `4..7`) -/

section Table8Entries

/-- Binary generator matrix for Table 8 entry `#79` (`[4, 2, 2]`, `l₂`-optimal). -/
def tab8_1G : Matrix (Fin 2) (Fin 4) (ZMod 2) := Matrix.of !![1,0,1,0; 0,1,0,1]
/-- Free `FineRingE`-linear code for Table 8 entry `#79`. -/
def tab8_1Code : FineRingECode (Fin 4) := generatedBy (FineRingE.kappaMatrix tab8_1G)
/-- Parameter and `l₂`-optimality verification for `tab8_1Code`. -/
theorem tab8_1_spec : tab8_1Code.IsFree ∧ tab8_1Code.codeRank = 2 ∧ hullRank tab8_1Code = 2 ∧
    (tab8_1Code : Set (Fin 4 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab8_1Code 2 :=
  fullSpec tab8_1G [5, 10] (by decide)

/-- Binary generator matrix for Table 8 entry `#80` (`[5, 2, 2]`, `l₂`-optimal). -/
def tab8_2G : Matrix (Fin 2) (Fin 5) (ZMod 2) := Matrix.of !![1,0,0,1,0; 0,1,1,0,0]
/-- Free `FineRingE`-linear code for Table 8 entry `#80`. -/
def tab8_2Code : FineRingECode (Fin 5) := generatedBy (FineRingE.kappaMatrix tab8_2G)
/-- Parameter and `l₂`-optimality verification for `tab8_2Code`. -/
theorem tab8_2_spec : tab8_2Code.IsFree ∧ tab8_2Code.codeRank = 2 ∧ hullRank tab8_2Code = 2 ∧
    (tab8_2Code : Set (Fin 5 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab8_2Code 2 :=
  fullSpec tab8_2G [9, 6] (by decide)

/-- Systematic tail matrix for Table 8 entry `#81` (`[5, 3, 1]`, `l₂`-optimal). -/
def tab8_3P : Matrix (Fin 3) (Fin 2) (ZMod 2) := Matrix.of !![0,1; 1,0; 0,0]
/-- Free `FineRingE`-linear code for Table 8 entry `#81`. -/
def tab8_3Code : FineRingECode (Fin 5) := generatedBy (FineRingE.kappaMatrix (sysGen tab8_3P))
/-- Parameter and `l₂`-optimality verification for `tab8_3Code`. -/
theorem tab8_3_spec : tab8_3Code.IsFree ∧ tab8_3Code.codeRank = 3 ∧ hullRank tab8_3Code = 2 ∧
    (tab8_3Code : Set (Fin 5 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab8_3Code 2 :=
  sysSpec tab8_3P [17, 10, 4] (by decide)

/-- Binary generator matrix for Table 8 entry `#82` (`[6, 2, 4]`, `l₂`-optimal). -/
def tab8_4G : Matrix (Fin 2) (Fin 6) (ZMod 2) := Matrix.of !![1,0,1,0,1,1; 0,1,1,1,0,1]
/-- Free `FineRingE`-linear code for Table 8 entry `#82`. -/
def tab8_4Code : FineRingECode (Fin 6) := generatedBy (FineRingE.kappaMatrix tab8_4G)
/-- Parameter and `l₂`-optimality verification for `tab8_4Code`. -/
theorem tab8_4_spec : tab8_4Code.IsFree ∧ tab8_4Code.codeRank = 2 ∧ hullRank tab8_4Code = 2 ∧
    (tab8_4Code : Set (Fin 6 → FineRingE)).hammingMinDist = 4 ∧
    IsOptimalHullCode tab8_4Code 2 :=
  fullSpec tab8_4G [53, 46] (by decide)

/-- Systematic tail matrix for Table 8 entry `#83` (`[6, 3, 3]`, `l₂`-optimal). -/
def tab8_5P : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of !![1,1,1; 1,0,1; 0,1,1]
/-- Free `FineRingE`-linear code for Table 8 entry `#83`. -/
def tab8_5Code : FineRingECode (Fin 6) := generatedBy (FineRingE.kappaMatrix (sysGen tab8_5P))
/-- Parameter and `l₂`-optimality verification for `tab8_5Code`. -/
theorem tab8_5_spec : tab8_5Code.IsFree ∧ tab8_5Code.codeRank = 3 ∧ hullRank tab8_5Code = 2 ∧
    (tab8_5Code : Set (Fin 6 → FineRingE)).hammingMinDist = 3 ∧
    IsOptimalHullCode tab8_5Code 2 :=
  sysSpec tab8_5P [57, 42, 52] (by decide)

/-- Systematic tail matrix for Table 8 entry `#84` (`[6, 4, 2]`, `l₂`-optimal). -/
def tab8_6P : Matrix (Fin 4) (Fin 2) (ZMod 2) := Matrix.of !![0,1; 1,0; 1,0; 1,0]
/-- Free `FineRingE`-linear code for Table 8 entry `#84`. -/
def tab8_6Code : FineRingECode (Fin 6) := generatedBy (FineRingE.kappaMatrix (sysGen tab8_6P))
/-- Parameter and `l₂`-optimality verification for `tab8_6Code`. -/
theorem tab8_6_spec : tab8_6Code.IsFree ∧ tab8_6Code.codeRank = 4 ∧ hullRank tab8_6Code = 2 ∧
    (tab8_6Code : Set (Fin 6 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab8_6Code 2 :=
  sysSpec tab8_6P [33, 18, 20, 24] (by decide)

/-- Systematic tail matrix for Table 8 entry `#85` (`[6, 4, 2]`, `l₂`-optimal). -/
def tab8_7P : Matrix (Fin 4) (Fin 2) (ZMod 2) := Matrix.of !![1,0; 1,1; 0,1; 1,1]
/-- Free `FineRingE`-linear code for Table 8 entry `#85`. -/
def tab8_7Code : FineRingECode (Fin 6) := generatedBy (FineRingE.kappaMatrix (sysGen tab8_7P))
/-- Parameter and `l₂`-optimality verification for `tab8_7Code`. -/
theorem tab8_7_spec : tab8_7Code.IsFree ∧ tab8_7Code.codeRank = 4 ∧ hullRank tab8_7Code = 2 ∧
    (tab8_7Code : Set (Fin 6 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab8_7Code 2 :=
  sysSpec tab8_7P [17, 50, 36, 56] (by decide)

/-- Binary generator matrix for Table 8 entry `#86` (`[7, 2, 4]`, `l₂`-optimal). -/
def tab8_8G : Matrix (Fin 2) (Fin 7) (ZMod 2) := Matrix.of !![1,0,0,1,1,0,1; 0,1,1,1,1,0,0]
/-- Free `FineRingE`-linear code for Table 8 entry `#86`. -/
def tab8_8Code : FineRingECode (Fin 7) := generatedBy (FineRingE.kappaMatrix tab8_8G)
/-- Parameter and `l₂`-optimality verification for `tab8_8Code`. -/
theorem tab8_8_spec : tab8_8Code.IsFree ∧ tab8_8Code.codeRank = 2 ∧ hullRank tab8_8Code = 2 ∧
    (tab8_8Code : Set (Fin 7 → FineRingE)).hammingMinDist = 4 ∧
    IsOptimalHullCode tab8_8Code 2 :=
  fullSpec tab8_8G [89, 30] (by decide)

/-- Systematic tail matrix for Table 8 entry `#87` (`[7, 3, 3]`, `l₂`-optimal). -/
def tab8_9P : Matrix (Fin 3) (Fin 4) (ZMod 2) := Matrix.of !![0,1,0,1; 0,1,1,1; 0,1,1,0]
/-- Free `FineRingE`-linear code for Table 8 entry `#87`. -/
def tab8_9Code : FineRingECode (Fin 7) := generatedBy (FineRingE.kappaMatrix (sysGen tab8_9P))
/-- Parameter and `l₂`-optimality verification for `tab8_9Code`. -/
theorem tab8_9_spec : tab8_9Code.IsFree ∧ tab8_9Code.codeRank = 3 ∧ hullRank tab8_9Code = 2 ∧
    (tab8_9Code : Set (Fin 7 → FineRingE)).hammingMinDist = 3 ∧
    IsOptimalHullCode tab8_9Code 2 :=
  sysSpec tab8_9P [81, 114, 52] (by decide)

/-- Systematic tail matrix for Table 8 entry `#88` (`[7, 3, 3]`, `l₂`-optimal). -/
def tab8_10P : Matrix (Fin 3) (Fin 4) (ZMod 2) := Matrix.of !![0,1,0,1; 1,1,0,0; 0,1,1,0]
/-- Free `FineRingE`-linear code for Table 8 entry `#88`. -/
def tab8_10Code : FineRingECode (Fin 7) := generatedBy (FineRingE.kappaMatrix (sysGen tab8_10P))
/-- Parameter and `l₂`-optimality verification for `tab8_10Code`. -/
theorem tab8_10_spec : tab8_10Code.IsFree ∧ tab8_10Code.codeRank = 3 ∧ hullRank tab8_10Code = 2 ∧
    (tab8_10Code : Set (Fin 7 → FineRingE)).hammingMinDist = 3 ∧
    IsOptimalHullCode tab8_10Code 2 :=
  sysSpec tab8_10P [81, 26, 52] (by decide)

/-- Systematic tail matrix for Table 8 entry `#89` (`[7, 4, 2]`, `l₂`-optimal). -/
def tab8_11P : Matrix (Fin 4) (Fin 3) (ZMod 2) := Matrix.of !![0,0,1; 0,1,1; 0,1,1; 0,1,0]
/-- Free `FineRingE`-linear code for Table 8 entry `#89`. -/
def tab8_11Code : FineRingECode (Fin 7) := generatedBy (FineRingE.kappaMatrix (sysGen tab8_11P))
/-- Parameter and `l₂`-optimality verification for `tab8_11Code`. -/
theorem tab8_11_spec : tab8_11Code.IsFree ∧ tab8_11Code.codeRank = 4 ∧ hullRank tab8_11Code = 2 ∧
    (tab8_11Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab8_11Code 2 :=
  sysSpec tab8_11P [65, 98, 100, 40] (by decide)

/-- Systematic tail matrix for Table 8 entry `#90` (`[7, 4, 2]`, `l₂`-optimal). -/
def tab8_12P : Matrix (Fin 4) (Fin 3) (ZMod 2) := Matrix.of !![0,0,1; 0,1,0; 1,0,0; 1,0,0]
/-- Free `FineRingE`-linear code for Table 8 entry `#90`. -/
def tab8_12Code : FineRingECode (Fin 7) := generatedBy (FineRingE.kappaMatrix (sysGen tab8_12P))
/-- Parameter and `l₂`-optimality verification for `tab8_12Code`. -/
theorem tab8_12_spec : tab8_12Code.IsFree ∧ tab8_12Code.codeRank = 4 ∧ hullRank tab8_12Code = 2 ∧
    (tab8_12Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab8_12Code 2 :=
  sysSpec tab8_12P [65, 34, 20, 24] (by decide)

/-- Systematic tail matrix for Table 8 entry `#91` (`[7, 4, 2]`, `l₂`-optimal). -/
def tab8_13P : Matrix (Fin 4) (Fin 3) (ZMod 2) := Matrix.of !![0,0,1; 1,1,1; 0,1,0; 1,1,1]
/-- Free `FineRingE`-linear code for Table 8 entry `#91`. -/
def tab8_13Code : FineRingECode (Fin 7) := generatedBy (FineRingE.kappaMatrix (sysGen tab8_13P))
/-- Parameter and `l₂`-optimality verification for `tab8_13Code`. -/
theorem tab8_13_spec : tab8_13Code.IsFree ∧ tab8_13Code.codeRank = 4 ∧ hullRank tab8_13Code = 2 ∧
    (tab8_13Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab8_13Code 2 :=
  sysSpec tab8_13P [65, 114, 36, 120] (by decide)

/-- Repaired systematic tail matrix for Table 8 entry `#92` (`[7, 4, 2]`, `l₂`-optimal). -/
def tab8_14P : Matrix (Fin 4) (Fin 3) (ZMod 2) := Matrix.of !![0,0,1; 1,0,0; 1,1,0; 1,1,0]
/-- Free `FineRingE`-linear code for repaired Table 8 entry `#92`. -/
def tab8_14Code : FineRingECode (Fin 7) := generatedBy (FineRingE.kappaMatrix (sysGen tab8_14P))
/-- Parameter and `l₂`-optimality verification for repaired `tab8_14Code`. -/
theorem tab8_14_spec : tab8_14Code.IsFree ∧ tab8_14Code.codeRank = 4 ∧ hullRank tab8_14Code = 2 ∧
    (tab8_14Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab8_14Code 2 :=
  sysSpec tab8_14P [65, 18, 52, 56] (by decide)

/-- Literal systematic tail matrix printed for Table 8 entry `#92` (`Tab8 L1939`). -/
def tab8_14LitP : Matrix (Fin 4) (Fin 3) (ZMod 2) := Matrix.of !![0,0,1; 0,0,0; 1,1,0; 1,1,0]
/-- Free `FineRingE`-linear code for literal Table 8 entry `#92`. -/
def tab8_14LitCode : FineRingECode (Fin 7) :=
  generatedBy (FineRingE.kappaMatrix (sysGen tab8_14LitP))
/-- Erratum `#92`: literal `tab8_14LitCode` has hull rank `1` and minimum Hamming distance `1`,
and therefore fails `l₂`-optimality. -/
theorem tab8_14_lit_refuted :
    tab8_14LitCode.IsFree ∧ tab8_14LitCode.codeRank = 4 ∧ hullRank tab8_14LitCode = 1 ∧
      (tab8_14LitCode : Set (Fin 7 → FineRingE)).hammingMinDist = 1 ∧
      ¬ IsOptimalHullCode tab8_14LitCode 2 := by
  have hparams : tab8_14LitCode.IsFree ∧ tab8_14LitCode.codeRank = 4 ∧
      hullRank tab8_14LitCode = 1 ∧
      (tab8_14LitCode : Set (Fin 7 → FineRingE)).hammingMinDist = 1 :=
    codeParams_of_bitmasks (sysGen tab8_14LitP) [65, 2, 52, 56]
      (linearIndependent_row_sysGen tab8_14LitP) (by decide) (by decide) (by decide)
  obtain ⟨hfree, hrank, hhull, hdist⟩ := hparams
  refine ⟨hfree, hrank, hhull, hdist, fun hopt ↦ ?_⟩
  have hhull2 := hopt.hullRank_eq
  omega

/-- Systematic tail matrix for Table 8 entry `#93` (`[7, 4, 2]`, `l₂`-optimal). -/
def tab8_15P : Matrix (Fin 4) (Fin 3) (ZMod 2) := Matrix.of !![0,0,1; 0,1,0; 0,0,1; 0,0,1]
/-- Free `FineRingE`-linear code for Table 8 entry `#93`. -/
def tab8_15Code : FineRingECode (Fin 7) := generatedBy (FineRingE.kappaMatrix (sysGen tab8_15P))
/-- Parameter and `l₂`-optimality verification for `tab8_15Code`. -/
theorem tab8_15_spec : tab8_15Code.IsFree ∧ tab8_15Code.codeRank = 4 ∧ hullRank tab8_15Code = 2 ∧
    (tab8_15Code : Set (Fin 7 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab8_15Code 2 :=
  sysSpec tab8_15P [65, 34, 68, 72] (by decide)

end Table8Entries

/-! ### Tables 9 and 9a Entries (`#94..#107`, Lengths `7` and `8`) -/

section Tables9And9aEntries

/-- Systematic tail matrix for Table 9 entry `#94` (`[7, 5, 1]`, `l₂`-optimal). -/
def tab9_1P : Matrix (Fin 5) (Fin 2) (ZMod 2) := Matrix.of !![0,1; 1,0; 1,0; 1,0; 0,0]
/-- Free `FineRingE`-linear code for Table 9 entry `#94`. -/
def tab9_1Code : FineRingECode (Fin 7) := generatedBy (FineRingE.kappaMatrix (sysGen tab9_1P))
/-- Parameter and `l₂`-optimality verification for `tab9_1Code`. -/
theorem tab9_1_spec : tab9_1Code.IsFree ∧ tab9_1Code.codeRank = 5 ∧ hullRank tab9_1Code = 2 ∧
    (tab9_1Code : Set (Fin 7 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab9_1Code 2 :=
  sysSpec tab9_1P [65, 34, 36, 40, 16] (by decide)

/-- Systematic tail matrix for Table 9 entry `#95` (`[7, 5, 1]`, `l₂`-optimal). -/
def tab9_2P : Matrix (Fin 5) (Fin 2) (ZMod 2) := Matrix.of !![0,1; 1,0; 0,0; 0,0; 0,0]
/-- Free `FineRingE`-linear code for Table 9 entry `#95`. -/
def tab9_2Code : FineRingECode (Fin 7) := generatedBy (FineRingE.kappaMatrix (sysGen tab9_2P))
/-- Parameter and `l₂`-optimality verification for `tab9_2Code`. -/
theorem tab9_2_spec : tab9_2Code.IsFree ∧ tab9_2Code.codeRank = 5 ∧ hullRank tab9_2Code = 2 ∧
    (tab9_2Code : Set (Fin 7 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab9_2Code 2 :=
  sysSpec tab9_2P [65, 34, 4, 8, 16] (by decide)

/-- Systematic tail matrix for Table 9 entry `#96` (`[7, 5, 1]`, `l₂`-optimal). -/
def tab9_3P : Matrix (Fin 5) (Fin 2) (ZMod 2) := Matrix.of !![0,1; 1,1; 1,1; 1,0; 0,0]
/-- Free `FineRingE`-linear code for Table 9 entry `#96`. -/
def tab9_3Code : FineRingECode (Fin 7) := generatedBy (FineRingE.kappaMatrix (sysGen tab9_3P))
/-- Parameter and `l₂`-optimality verification for `tab9_3Code`. -/
theorem tab9_3_spec : tab9_3Code.IsFree ∧ tab9_3Code.codeRank = 5 ∧ hullRank tab9_3Code = 2 ∧
    (tab9_3Code : Set (Fin 7 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab9_3Code 2 :=
  sysSpec tab9_3P [65, 98, 100, 40, 16] (by decide)

/-- Binary generator matrix for Table 9 entry `#97` (`[8, 2, 4]`, `l₂`-optimal). -/
def tab9_4G : Matrix (Fin 2) (Fin 8) (ZMod 2) := Matrix.of !![1,0,0,1,1,0,1,0; 0,1,1,1,1,0,0,0]
/-- Free `FineRingE`-linear code for Table 9 entry `#97`. -/
def tab9_4Code : FineRingECode (Fin 8) := generatedBy (FineRingE.kappaMatrix tab9_4G)
/-- Parameter and `l₂`-optimality verification for `tab9_4Code`. -/
theorem tab9_4_spec : tab9_4Code.IsFree ∧ tab9_4Code.codeRank = 2 ∧ hullRank tab9_4Code = 2 ∧
    (tab9_4Code : Set (Fin 8 → FineRingE)).hammingMinDist = 4 ∧
    IsOptimalHullCode tab9_4Code 2 :=
  fullSpec tab9_4G [89, 30] (by decide)

/-- Binary generator matrix for Table 9 entry `#98` (`[8, 2, 4]`, `l₂`-optimal). -/
def tab9_5G : Matrix (Fin 2) (Fin 8) (ZMod 2) := Matrix.of !![1,0,0,1,1,1,1,1; 0,1,1,1,1,0,0,0]
/-- Free `FineRingE`-linear code for Table 9 entry `#98`. -/
def tab9_5Code : FineRingECode (Fin 8) := generatedBy (FineRingE.kappaMatrix tab9_5G)
/-- Parameter and `l₂`-optimality verification for `tab9_5Code`. -/
theorem tab9_5_spec : tab9_5Code.IsFree ∧ tab9_5Code.codeRank = 2 ∧ hullRank tab9_5Code = 2 ∧
    (tab9_5Code : Set (Fin 8 → FineRingE)).hammingMinDist = 4 ∧
    IsOptimalHullCode tab9_5Code 2 :=
  fullSpec tab9_5G [249, 30] (by decide)

/-- Binary generator matrix for Table 9 entry `#99` (`[8, 2, 4]`, `l₂`-optimal). -/
def tab9_6G : Matrix (Fin 2) (Fin 8) (ZMod 2) := Matrix.of !![1,0,0,0,0,1,1,1; 0,1,1,1,1,0,0,0]
/-- Free `FineRingE`-linear code for Table 9 entry `#99`. -/
def tab9_6Code : FineRingECode (Fin 8) := generatedBy (FineRingE.kappaMatrix tab9_6G)
/-- Parameter and `l₂`-optimality verification for `tab9_6Code`. -/
theorem tab9_6_spec : tab9_6Code.IsFree ∧ tab9_6Code.codeRank = 2 ∧ hullRank tab9_6Code = 2 ∧
    (tab9_6Code : Set (Fin 8 → FineRingE)).hammingMinDist = 4 ∧
    IsOptimalHullCode tab9_6Code 2 :=
  fullSpec tab9_6G [225, 30] (by decide)

/-- Systematic tail matrix for Table 9 entry `#100` (`[8, 3, 4]`, `l₂`-optimal). -/
def tab9_7P : Matrix (Fin 3) (Fin 5) (ZMod 2) := Matrix.of !![1,1,0,1,0; 1,0,1,1,1; 0,1,1,1,1]
/-- Free `FineRingE`-linear code for Table 9 entry `#100`. -/
def tab9_7Code : FineRingECode (Fin 8) := generatedBy (FineRingE.kappaMatrix (sysGen tab9_7P))
/-- Parameter and `l₂`-optimality verification for `tab9_7Code`. -/
theorem tab9_7_spec : tab9_7Code.IsFree ∧ tab9_7Code.codeRank = 3 ∧ hullRank tab9_7Code = 2 ∧
    (tab9_7Code : Set (Fin 8 → FineRingE)).hammingMinDist = 4 ∧
    IsOptimalHullCode tab9_7Code 2 :=
  sysSpec tab9_7P [89, 234, 244] (by decide)

/-- Systematic tail matrix for Table 9 entry `#101` (`[8, 4, 3]`, `l₂`-optimal). -/
def tab9_8P : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of !![1,1,1,0; 1,1,0,1; 0,1,1,1; 1,1,0,0]
/-- Free `FineRingE`-linear code for Table 9 entry `#101`. -/
def tab9_8Code : FineRingECode (Fin 8) := generatedBy (FineRingE.kappaMatrix (sysGen tab9_8P))
/-- Parameter and `l₂`-optimality verification for `tab9_8Code`. -/
theorem tab9_8_spec : tab9_8Code.IsFree ∧ tab9_8Code.codeRank = 4 ∧ hullRank tab9_8Code = 2 ∧
    (tab9_8Code : Set (Fin 8 → FineRingE)).hammingMinDist = 3 ∧
    IsOptimalHullCode tab9_8Code 2 :=
  sysSpec tab9_8P [113, 178, 228, 56] (by decide)

/-- Systematic tail matrix for Table 9 entry `#102` (`[8, 4, 3]`, `l₂`-optimal). -/
def tab9_9P : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of !![0,1,1,1; 0,1,0,1; 1,1,1,0; 0,0,1,1]
/-- Free `FineRingE`-linear code for Table 9 entry `#102`. -/
def tab9_9Code : FineRingECode (Fin 8) := generatedBy (FineRingE.kappaMatrix (sysGen tab9_9P))
/-- Parameter and `l₂`-optimality verification for `tab9_9Code`. -/
theorem tab9_9_spec : tab9_9Code.IsFree ∧ tab9_9Code.codeRank = 4 ∧ hullRank tab9_9Code = 2 ∧
    (tab9_9Code : Set (Fin 8 → FineRingE)).hammingMinDist = 3 ∧
    IsOptimalHullCode tab9_9Code 2 :=
  sysSpec tab9_9P [225, 162, 116, 200] (by decide)

/-- Systematic tail matrix for Table 9 entry `#103` (`[8, 5, 2]`, `l₂`-optimal). -/
def tab9_10P : Matrix (Fin 5) (Fin 3) (ZMod 2) := Matrix.of !![0,1,1; 1,0,1; 0,0,1; 1,1,0; 0,0,1]
/-- Free `FineRingE`-linear code for Table 9 entry `#103`. -/
def tab9_10Code : FineRingECode (Fin 8) := generatedBy (FineRingE.kappaMatrix (sysGen tab9_10P))
/-- Parameter and `l₂`-optimality verification for `tab9_10Code`. -/
theorem tab9_10_spec : tab9_10Code.IsFree ∧ tab9_10Code.codeRank = 5 ∧ hullRank tab9_10Code = 2 ∧
    (tab9_10Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab9_10Code 2 :=
  sysSpec tab9_10P [193, 162, 132, 104, 144] (by decide)

/-- Systematic tail matrix for Table 9 entry `#104` (`[8, 5, 2]`, `l₂`-optimal). -/
def tab9_11P : Matrix (Fin 5) (Fin 3) (ZMod 2) := Matrix.of !![0,1,1; 1,1,0; 1,1,1; 1,0,1; 0,0,1]
/-- Free `FineRingE`-linear code for Table 9 entry `#104`. -/
def tab9_11Code : FineRingECode (Fin 8) := generatedBy (FineRingE.kappaMatrix (sysGen tab9_11P))
/-- Parameter and `l₂`-optimality verification for `tab9_11Code`. -/
theorem tab9_11_spec : tab9_11Code.IsFree ∧ tab9_11Code.codeRank = 5 ∧ hullRank tab9_11Code = 2 ∧
    (tab9_11Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab9_11Code 2 :=
  sysSpec tab9_11P [193, 98, 228, 168, 144] (by decide)

/-- Systematic tail matrix for Table 9 entry `#105` (`[8, 6, 2]`, `l₂`-optimal). -/
def tab9_12P : Matrix (Fin 6) (Fin 2) (ZMod 2) := Matrix.of !![0,1; 1,1; 1,1; 1,0; 0,1; 0,1]
/-- Free `FineRingE`-linear code for Table 9 entry `#105`. -/
def tab9_12Code : FineRingECode (Fin 8) := generatedBy (FineRingE.kappaMatrix (sysGen tab9_12P))
/-- Parameter and `l₂`-optimality verification for `tab9_12Code`. -/
theorem tab9_12_spec : tab9_12Code.IsFree ∧ tab9_12Code.codeRank = 6 ∧ hullRank tab9_12Code = 2 ∧
    (tab9_12Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab9_12Code 2 :=
  sysSpec tab9_12P [129, 194, 196, 72, 144, 160] (by decide)

/-- Systematic tail matrix for Table 9a entry `#106` (`[8, 6, 2]`, `l₂`-optimal). -/
def tab9a_1P : Matrix (Fin 6) (Fin 2) (ZMod 2) := Matrix.of !![0,1; 1,0; 1,0; 1,0; 0,1; 0,1]
/-- Free `FineRingE`-linear code for Table 9a entry `#106`. -/
def tab9a_1Code : FineRingECode (Fin 8) := generatedBy (FineRingE.kappaMatrix (sysGen tab9a_1P))
/-- Parameter and `l₂`-optimality verification for `tab9a_1Code`. -/
theorem tab9a_1_spec : tab9a_1Code.IsFree ∧ tab9a_1Code.codeRank = 6 ∧ hullRank tab9a_1Code = 2 ∧
    (tab9a_1Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab9a_1Code 2 :=
  sysSpec tab9a_1P [129, 66, 68, 72, 144, 160] (by decide)

/-- Repaired systematic tail matrix for Table 9a entry `#107` (`[8, 6, 2]`, `l₂`-optimal). -/
def tab9a_2P : Matrix (Fin 6) (Fin 2) (ZMod 2) := Matrix.of !![0,1; 1,0; 0,1; 0,1; 0,1; 0,1]
/-- Free `FineRingE`-linear code for repaired Table 9a entry `#107`. -/
def tab9a_2Code : FineRingECode (Fin 8) := generatedBy (FineRingE.kappaMatrix (sysGen tab9a_2P))
/-- Parameter and `l₂`-optimality verification for repaired `tab9a_2Code`. -/
theorem tab9a_2_spec : tab9a_2Code.IsFree ∧ tab9a_2Code.codeRank = 6 ∧ hullRank tab9a_2Code = 2 ∧
    (tab9a_2Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab9a_2Code 2 :=
  sysSpec tab9a_2P [129, 66, 132, 136, 144, 160] (by decide)

/-- Literal systematic tail matrix printed for Table 9a entry `#107` (`Tab9a L2083`). -/
def tab9a_2LitP : Matrix (Fin 6) (Fin 2) (ZMod 2) := Matrix.of !![0,1; 1,1; 0,1; 0,1; 0,1; 0,1]
/-- Free `FineRingE`-linear code for literal Table 9a entry `#107`. -/
def tab9a_2LitCode : FineRingECode (Fin 8) :=
  generatedBy (FineRingE.kappaMatrix (sysGen tab9a_2LitP))
/-- Erratum `#107`: literal `tab9a_2LitCode` has hull rank `0` and therefore fails
`l₂`-optimality. -/
theorem tab9a_2_lit_refuted :
    tab9a_2LitCode.IsFree ∧ tab9a_2LitCode.codeRank = 6 ∧ hullRank tab9a_2LitCode = 0 ∧
      (tab9a_2LitCode : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
      ¬ IsOptimalHullCode tab9a_2LitCode 2 := by
  have hparams : tab9a_2LitCode.IsFree ∧ tab9a_2LitCode.codeRank = 6 ∧
      hullRank tab9a_2LitCode = 0 ∧
      (tab9a_2LitCode : Set (Fin 8 → FineRingE)).hammingMinDist = 2 :=
    codeParams_of_bitmasks (sysGen tab9a_2LitP) [129, 194, 132, 136, 144, 160]
      (linearIndependent_row_sysGen tab9a_2LitP) (by decide) (by decide) (by decide)
  obtain ⟨hfree, hrank, hhull, hdist⟩ := hparams
  refine ⟨hfree, hrank, hhull, hdist, fun hopt ↦ ?_⟩
  have hhull2 := hopt.hullRank_eq
  omega

end Tables9And9aEntries

/-! ### Weight-Spectrum Invariants and Permutation Inequivalence -/

section Inequivalence

/-- Weight and hull-weight invariant for `tab8_6Code`. -/
theorem tab8_6_inv :
    codeInvariant tab8_6Code.residueCode = ([1, 0, 7, 0, 7, 0, 1], [1, 0, 1, 0, 1, 0, 1]) :=
  sysInv tab8_6P [33, 18, 20, 24] (by decide)
/-- Weight and hull-weight invariant for `tab8_7Code`. -/
theorem tab8_7_inv :
    codeInvariant tab8_7Code.residueCode = ([1, 0, 3, 8, 3, 0, 1], [1, 0, 0, 0, 3, 0, 0]) :=
  sysInv tab8_7P [17, 50, 36, 56] (by decide)
/-- Pairwise permutation inequivalence of the two `(6, 4, 2)` `l₂`-optimal codes. -/
theorem l2_n6_k4_pairwise_inequiv :
    [tab8_6Code, tab8_7Code].Pairwise (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) :=
  pw2 tab8_6_spec.1 tab8_7_spec.1 tab8_6_inv tab8_7_inv (by decide)

/-- Weight and hull-weight invariant for `tab8_9Code`. -/
theorem tab8_9_inv :
    codeInvariant tab8_9Code.residueCode = ([1, 0, 0, 4, 3, 0, 0, 0], [1, 0, 0, 0, 3, 0, 0, 0]) :=
  sysInv tab8_9P [81, 114, 52] (by decide)
/-- Weight and hull-weight invariant for `tab8_10Code`. -/
theorem tab8_10_inv :
    codeInvariant tab8_10Code.residueCode =
      ([1, 0, 0, 3, 3, 0, 0, 1], [1, 0, 0, 0, 3, 0, 0, 0]) :=
  sysInv tab8_10P [81, 26, 52] (by decide)
/-- Pairwise permutation inequivalence of the two `(7, 3, 2)` `l₂`-optimal codes. -/
theorem l2_n7_k3_pairwise_inequiv :
    [tab8_9Code, tab8_10Code].Pairwise (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) :=
  pw2 tab8_9_spec.1 tab8_10_spec.1 tab8_9_inv tab8_10_inv (by decide)

/-- Weight and hull-weight invariant for `tab8_11Code`. -/
theorem tab8_11_inv :
    codeInvariant tab8_11Code.residueCode =
      ([1, 0, 3, 8, 3, 0, 1, 0], [1, 0, 0, 0, 3, 0, 0, 0]) :=
  sysInv tab8_11P [65, 98, 100, 40] (by decide)
/-- Weight and hull-weight invariant for `tab8_12Code`. -/
theorem tab8_12_inv :
    codeInvariant tab8_12Code.residueCode =
      ([1, 0, 5, 0, 7, 0, 3, 0], [1, 0, 2, 0, 1, 0, 0, 0]) :=
  sysInv tab8_12P [65, 34, 20, 24] (by decide)
/-- Weight and hull-weight invariant for `tab8_13Code`. -/
theorem tab8_13_inv :
    codeInvariant tab8_13Code.residueCode =
      ([1, 0, 3, 0, 11, 0, 1, 0], [1, 0, 0, 0, 3, 0, 0, 0]) :=
  sysInv tab8_13P [65, 114, 36, 120] (by decide)
/-- Weight and hull-weight invariant for repaired `tab8_14Code`. -/
theorem tab8_14_inv :
    codeInvariant tab8_14Code.residueCode =
      ([1, 0, 3, 4, 3, 4, 1, 0], [1, 0, 1, 0, 1, 0, 1, 0]) :=
  sysInv tab8_14P [65, 18, 52, 56] (by decide)
/-- Weight and hull-weight invariant for `tab8_15Code`. -/
theorem tab8_15_inv :
    codeInvariant tab8_15Code.residueCode =
      ([1, 0, 7, 0, 7, 0, 1, 0], [1, 0, 1, 0, 1, 0, 1, 0]) :=
  sysInv tab8_15P [65, 34, 68, 72] (by decide)
/-- Pairwise permutation inequivalence of the five `(7, 4, 2)` `l₂`-optimal codes. -/
theorem l2_n7_k4_pairwise_inequiv :
    [tab8_11Code, tab8_12Code, tab8_13Code, tab8_14Code, tab8_15Code].Pairwise
      (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) := by
  refine pairwise_not_isPermutationEquivalent_of_zip
    [(tab8_11Code, _), (tab8_12Code, _), (tab8_13Code, _), (tab8_14Code, _), (tab8_15Code, _)]
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        first | exact tab8_11_spec.1 | exact tab8_12_spec.1 | exact tab8_13_spec.1 |
          exact tab8_14_spec.1 | exact tab8_15_spec.1)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        first | exact tab8_11_inv | exact tab8_12_inv | exact tab8_13_inv |
          exact tab8_14_inv | exact tab8_15_inv)
    (by decide)

/-- Weight and hull-weight invariant for `tab9_1Code`. -/
theorem tab9_1_inv :
    codeInvariant tab9_1Code.residueCode = ([1, 1, 7, 7, 7, 7, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0]) :=
  sysInv tab9_1P [65, 34, 36, 40, 16] (by decide)
/-- Weight and hull-weight invariant for `tab9_2Code`. -/
theorem tab9_2_inv :
    codeInvariant tab9_2Code.residueCode = ([1, 3, 5, 7, 7, 5, 3, 1], [1, 0, 2, 0, 1, 0, 0, 0]) :=
  sysInv tab9_2P [65, 34, 4, 8, 16] (by decide)
/-- Weight and hull-weight invariant for `tab9_3Code`. -/
theorem tab9_3_inv :
    codeInvariant tab9_3Code.residueCode =
      ([1, 1, 3, 11, 11, 3, 1, 1], [1, 0, 0, 0, 3, 0, 0, 0]) :=
  sysInv tab9_3P [65, 98, 100, 40, 16] (by decide)
/-- Pairwise permutation inequivalence of the three `(7, 5, 2)` `l₂`-optimal codes. -/
theorem l2_n7_k5_pairwise_inequiv :
    [tab9_1Code, tab9_2Code, tab9_3Code].Pairwise
      (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) :=
  pw3 tab9_1_spec.1 tab9_2_spec.1 tab9_3_spec.1 tab9_1_inv tab9_2_inv tab9_3_inv
    (by decide) (by decide) (by decide)

/-- Weight and hull-weight invariant for `tab9_4Code`. -/
theorem tab9_4_inv :
    codeInvariant tab9_4Code.residueCode =
      ([1, 0, 0, 0, 3, 0, 0, 0, 0], [1, 0, 0, 0, 3, 0, 0, 0, 0]) :=
  fullInv tab9_4G [89, 30] (by decide)
/-- Weight and hull-weight invariant for `tab9_5Code`. -/
theorem tab9_5_inv :
    codeInvariant tab9_5Code.residueCode =
      ([1, 0, 0, 0, 1, 0, 2, 0, 0], [1, 0, 0, 0, 1, 0, 2, 0, 0]) :=
  fullInv tab9_5G [249, 30] (by decide)
/-- Weight and hull-weight invariant for `tab9_6Code`. -/
theorem tab9_6_inv :
    codeInvariant tab9_6Code.residueCode =
      ([1, 0, 0, 0, 2, 0, 0, 0, 1], [1, 0, 0, 0, 2, 0, 0, 0, 1]) :=
  fullInv tab9_6G [225, 30] (by decide)
/-- Pairwise permutation inequivalence of the three `(8, 2, 2)` `l₂`-optimal codes. -/
theorem l2_n8_k2_pairwise_inequiv :
    [tab9_4Code, tab9_5Code, tab9_6Code].Pairwise
      (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) :=
  pw3 tab9_4_spec.1 tab9_5_spec.1 tab9_6_spec.1 tab9_4_inv tab9_5_inv tab9_6_inv
    (by decide) (by decide) (by decide)

/-- Weight and hull-weight invariant for `tab9_8Code`. -/
theorem tab9_8_inv :
    codeInvariant tab9_8Code.residueCode =
      ([1, 0, 0, 3, 7, 4, 0, 1, 0], [1, 0, 0, 0, 3, 0, 0, 0, 0]) :=
  sysInv tab9_8P [113, 178, 228, 56] (by decide)
/-- Weight and hull-weight invariant for `tab9_9Code`. -/
theorem tab9_9_inv :
    codeInvariant tab9_9Code.residueCode =
      ([1, 0, 0, 4, 6, 4, 0, 0, 1], [1, 0, 0, 0, 3, 0, 0, 0, 0]) :=
  sysInv tab9_9P [225, 162, 116, 200] (by decide)
/-- Pairwise permutation inequivalence of the two `(8, 4, 2)` `l₂`-optimal codes. -/
theorem l2_n8_k4_pairwise_inequiv :
    [tab9_8Code, tab9_9Code].Pairwise (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) :=
  pw2 tab9_8_spec.1 tab9_9_spec.1 tab9_8_inv tab9_9_inv (by decide)

/-- Weight and hull-weight invariant for `tab9_10Code`. -/
theorem tab9_10_inv :
    codeInvariant tab9_10Code.residueCode =
      ([1, 0, 3, 8, 7, 8, 5, 0, 0], [1, 0, 0, 0, 1, 0, 2, 0, 0]) :=
  sysInv tab9_10P [193, 162, 132, 104, 144] (by decide)
/-- Weight and hull-weight invariant for `tab9_11Code`. -/
theorem tab9_11_inv :
    codeInvariant tab9_11Code.residueCode =
      ([1, 0, 1, 10, 11, 4, 3, 2, 0], [1, 0, 0, 0, 3, 0, 0, 0, 0]) :=
  sysInv tab9_11P [193, 98, 228, 168, 144] (by decide)
/-- Pairwise permutation inequivalence of the two `(8, 5, 2)` `l₂`-optimal codes. -/
theorem l2_n8_k5_pairwise_inequiv :
    [tab9_10Code, tab9_11Code].Pairwise (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) :=
  pw2 tab9_10_spec.1 tab9_11_spec.1 tab9_10_inv tab9_11_inv (by decide)

/-- Weight and hull-weight invariant for `tab9_12Code`. -/
theorem tab9_12_inv :
    codeInvariant tab9_12Code.residueCode =
      ([1, 0, 8, 16, 14, 16, 8, 0, 1], [1, 0, 0, 0, 1, 0, 2, 0, 0]) :=
  sysInv tab9_12P [129, 194, 196, 72, 144, 160] (by decide)
/-- Weight and hull-weight invariant for `tab9a_1Code`. -/
theorem tab9a_1_inv :
    codeInvariant tab9a_1Code.residueCode =
      ([1, 0, 12, 0, 38, 0, 12, 0, 1], [1, 0, 0, 0, 2, 0, 0, 0, 1]) :=
  sysInv tab9a_1P [129, 66, 68, 72, 144, 160] (by decide)
/-- Weight and hull-weight invariant for repaired `tab9a_2Code`. -/
theorem tab9a_2_inv :
    codeInvariant tab9a_2Code.residueCode =
      ([1, 0, 16, 0, 30, 0, 16, 0, 1], [1, 0, 1, 0, 0, 0, 1, 0, 1]) :=
  sysInv tab9a_2P [129, 66, 132, 136, 144, 160] (by decide)
/-- Pairwise permutation inequivalence of the three `(8, 6, 2)` `l₂`-optimal codes. -/
theorem l2_n8_k6_pairwise_inequiv :
    [tab9_12Code, tab9a_1Code, tab9a_2Code].Pairwise
      (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) :=
  pw3 tab9_12_spec.1 tab9a_1_spec.1 tab9a_2_spec.1 tab9_12_inv tab9a_1_inv tab9a_2_inv
    (by decide) (by decide) (by decide)

end Inequivalence

end Papers.arxiv_2512_12335
