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
# Section 4 Classification Tables 5–8a: Length `8`, Ranks `5..7` (`arXiv:2512.12335v2`)

Formalizes entries `#49..#78` of the `l₁`-optimal free `FineRingE`-linear code classification in
Section 4 (`Tables 5–8a`, `L1527–L1845`) of Anup Kushwaha and Om Prakash, *Hulls of Free Linear
Codes over a Non-Unital Ring* (`arXiv:2512.12335v2`), covering `(8, 5, 2)`, `(8, 6, 1)`, and
`(8, 7, 2)` codes with hull rank `l = 1`, together with verified errata and repairs for
`#53/#61` (duplicate `(8, 5, 2)` class with repaired 20th class `tab6_7RepCode`), `#77` (`l = 2`
instead of `l = 1`), and `#78` (`7 × 7` printed matrix instead of `[8, 7, 2]`), and pairwise
permutation-inequivalence proofs for `(8, 5, 1)` (`20` classes) and `(8, 6, 1)` (`9` classes).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_12335

open InformationTheory.Coding InformationTheory.Coding.FineRingECode
open scoped Matrix

private theorem sysGen_spec {k m l d : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2))
    (ms : List ℕ)
    (h : (matMatchesMasks (sysGen P) ms && minDistChecks (k + m) d ms &&
      hullCountCheck (k + m) l ms && hasAnalyticalDistBound (k + m) k l d) = true) :
    let C := FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen P))
    C.IsFree ∧ C.codeRank = k ∧ hullRank C = l ∧
      (C : Set (Fin (k + m) → FineRingE)).hammingMinDist = d ∧ IsOptimalHullCode C l := by
  simp only [Bool.and_eq_true] at h
  exact tableEntrySpec_sysGen P ms h.1.1.1 h.1.1.2 h.1.2 h.2

private theorem sysGen_inv {k m : ℕ} (P : Matrix (Fin k) (Fin m) (ZMod 2))
    (ms : List ℕ) (inv : List ℕ × List ℕ)
    (hm : matMatchesMasks (sysGen P) ms = true)
    (hi : (codeWeightHist (k + m) ms, hullWeightHist (k + m) ms) = inv) :
    codeInvariant
        (FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen P))).residueCode = inv := by
  rw [residueCode_generatedBy_kappaMatrix,
    codeInvariant_eq_of_bitmasks (sysGen P) ms (linearIndependent_row_sysGen P) hm, hi]

private def ci {n : ℕ} {C : FineRingECode (Fin n)} {t : List ℕ × List ℕ}
    (hf : C.IsFree) (hi : codeInvariant C.residueCode = t) :
    Σ C : FineRingECode (Fin n),
      Σ t : List ℕ × List ℕ, PLift (C.IsFree ∧ codeInvariant C.residueCode = t) :=
  ⟨C, t, ⟨⟨hf, hi⟩⟩⟩

private theorem pairwise_inequiv_of_certs {n : ℕ}
    (entries : List (Σ C : FineRingECode (Fin n),
      Σ t : List ℕ × List ℕ, PLift (C.IsFree ∧ codeInvariant C.residueCode = t)))
    (hnodup : (entries.map (fun x ↦ x.2.1)).Nodup) :
    (entries.map Sigma.fst).Pairwise (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) := by
  simpa only [List.map_map, Function.comp_def] using
    pairwise_not_isPermutationEquivalent_of_zip (entries.map fun x ↦ (x.1, x.2.1))
      (fun p hp ↦ by rcases List.mem_map.mp hp with ⟨x, _, rfl⟩; exact x.2.2.down.1)
      (fun p hp ↦ by rcases List.mem_map.mp hp with ⟨x, _, rfl⟩; exact x.2.2.down.2)
      (by simpa only [List.map_map, Function.comp_def] using hnodup)

/-! ### Table 5 (`#49..#54`, `(8, 5, 2)`, `l = 1`) -/

section Table5

/-- Tail matrix `P` for `#49` (`Tab5 L1527`, `[8, 5, 2]`, `l = 1`). -/
def tab5_6P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 0, 1; 0, 1, 1; 0, 0, 1; 0, 0, 1; 0, 0, 1]
/-- Free code for `#49` (`Tab5 L1527`). -/
noncomputable def tab5_6Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab5_6P))
/-- Parameters and `1`-optimality for `#49` (`Tab5 L1527`). -/
theorem tab5_6_spec : tab5_6Code.IsFree ∧ tab5_6Code.codeRank = 5 ∧ hullRank tab5_6Code = 1 ∧
    (tab5_6Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab5_6Code 1 :=
  sysGen_spec tab5_6P [161, 194, 132, 136, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#49`. -/
theorem tab5_6_inv : codeInvariant tab5_6Code.residueCode =
    ([1, 0, 6, 8, 2, 8, 6, 0, 1], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab5_6P [161, 194, 132, 136, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#50` (`Tab5 L1535`, `[8, 5, 2]`, `l = 1`). -/
def tab5_7P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 0, 1; 0, 1, 0; 0, 1, 0; 0, 1, 1; 0, 0, 1]
/-- Free code for `#50` (`Tab5 L1535`). -/
noncomputable def tab5_7Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab5_7P))
/-- Parameters and `1`-optimality for `#50` (`Tab5 L1535`). -/
theorem tab5_7_spec : tab5_7Code.IsFree ∧ tab5_7Code.codeRank = 5 ∧ hullRank tab5_7Code = 1 ∧
    (tab5_7Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab5_7Code 1 :=
  sysGen_spec tab5_7P [161, 66, 68, 200, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#50`. -/
theorem tab5_7_inv : codeInvariant tab5_7Code.residueCode =
    ([1, 0, 4, 8, 6, 8, 4, 0, 1], [1, 0, 0, 0, 0, 0, 1, 0, 0]) :=
  sysGen_inv tab5_7P [161, 66, 68, 200, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#51` (`Tab5 L1543`, `[8, 5, 2]`, `l = 1`). -/
def tab5_8P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1, 1; 1, 0, 1; 0, 1, 1; 0, 1, 0; 0, 0, 1]
/-- Free code for `#51` (`Tab5 L1543`). -/
noncomputable def tab5_8Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab5_8P))
/-- Parameters and `1`-optimality for `#51` (`Tab5 L1543`). -/
theorem tab5_8_spec : tab5_8Code.IsFree ∧ tab5_8Code.codeRank = 5 ∧ hullRank tab5_8Code = 1 ∧
    (tab5_8Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab5_8Code 1 :=
  sysGen_spec tab5_8P [193, 162, 196, 72, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#51`. -/
theorem tab5_8_inv : codeInvariant tab5_8Code.residueCode =
    ([1, 0, 3, 10, 7, 4, 5, 2, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab5_8P [193, 162, 196, 72, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#52` (`Tab5 L1552`, `[8, 5, 2]`, `l = 1`). -/
def tab5_9P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 0, 0; 0, 0, 1; 0, 1, 0; 0, 1, 0; 0, 0, 1]
/-- Free code for `#52` (`Tab5 L1552`). -/
noncomputable def tab5_9Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab5_9P))
/-- Parameters and `1`-optimality for `#52` (`Tab5 L1552`). -/
theorem tab5_9_spec : tab5_9Code.IsFree ∧ tab5_9Code.codeRank = 5 ∧ hullRank tab5_9Code = 1 ∧
    (tab5_9Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab5_9Code 1 :=
  sysGen_spec tab5_9P [33, 130, 68, 72, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#52`. -/
theorem tab5_9_inv : codeInvariant tab5_9Code.residueCode =
    ([1, 0, 7, 0, 15, 0, 9, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0]) :=
  sysGen_inv tab5_9P [33, 130, 68, 72, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#53` (`Tab5 L1559`, `[8, 5, 2]`, `l = 1`). -/
def tab5_10P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 0, 0; 1, 1, 1; 0, 1, 0; 0, 1, 0; 0, 0, 1]
/-- Free code for `#53` (`Tab5 L1559`). -/
noncomputable def tab5_10Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab5_10P))
/-- Parameters and `1`-optimality for `#53` (`Tab5 L1559`). -/
theorem tab5_10_spec : tab5_10Code.IsFree ∧ tab5_10Code.codeRank = 5 ∧
    hullRank tab5_10Code = 1 ∧ (tab5_10Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab5_10Code 1 :=
  sysGen_spec tab5_10P [33, 226, 68, 72, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#53`. -/
theorem tab5_10_inv : codeInvariant tab5_10Code.residueCode =
    ([1, 0, 5, 0, 19, 0, 7, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab5_10P [33, 226, 68, 72, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#54` (`Tab5 L1569`, `[8, 5, 2]`, `l = 1`). -/
def tab5_11P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 0, 1; 0, 1, 0; 0, 0, 1; 1, 1, 1; 1, 1, 0]
/-- Free code for `#54` (`Tab5 L1569`). -/
noncomputable def tab5_11Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab5_11P))
/-- Parameters and `1`-optimality for `#54` (`Tab5 L1569`). -/
theorem tab5_11_spec : tab5_11Code.IsFree ∧ tab5_11Code.codeRank = 5 ∧
    hullRank tab5_11Code = 1 ∧ (tab5_11Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab5_11Code 1 :=
  sysGen_spec tab5_11P [161, 66, 132, 232, 112] (by decide)
/-- Weight and hull-weight spectra invariant for `#54`. -/
theorem tab5_11_inv : codeInvariant tab5_11Code.residueCode =
    ([1, 0, 2, 8, 10, 8, 2, 0, 1], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab5_11P [161, 66, 132, 232, 112] _ (by decide) (by decide)

end Table5

/-! ### Table 6 (`#55..#63`, `(8, 5, 2)`, `l = 1`, Erratum `#53/#61`) -/

section Table6

/-- Tail matrix `P` for `#55` (`Tab6 L1600`, `[8, 5, 2]`, `l = 1`). -/
def tab6_1P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1, 1; 0, 1, 0; 0, 1, 1; 0, 0, 1; 0, 0, 1]
/-- Free code for `#55` (`Tab6 L1600`). -/
noncomputable def tab6_1Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab6_1P))
/-- Parameters and `1`-optimality for `#55` (`Tab6 L1600`). -/
theorem tab6_1_spec : tab6_1Code.IsFree ∧ tab6_1Code.codeRank = 5 ∧ hullRank tab6_1Code = 1 ∧
    (tab6_1Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab6_1Code 1 :=
  sysGen_spec tab6_1P [193, 66, 196, 136, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#55`. -/
theorem tab6_1_inv : codeInvariant tab6_1Code.residueCode =
    ([1, 0, 5, 12, 7, 4, 3, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab6_1P [193, 66, 196, 136, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#56` (`Tab6 L1608`, `[8, 5, 2]`, `l = 1`). -/
def tab6_2P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 0, 0; 0, 1, 1; 0, 1, 0; 0, 1, 0; 0, 0, 1]
/-- Free code for `#56` (`Tab6 L1608`). -/
noncomputable def tab6_2Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab6_2P))
/-- Parameters and `1`-optimality for `#56` (`Tab6 L1608`). -/
theorem tab6_2_spec : tab6_2Code.IsFree ∧ tab6_2Code.codeRank = 5 ∧ hullRank tab6_2Code = 1 ∧
    (tab6_2Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab6_2Code 1 :=
  sysGen_spec tab6_2P [33, 194, 68, 72, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#56`. -/
theorem tab6_2_inv : codeInvariant tab6_2Code.residueCode =
    ([1, 0, 5, 6, 7, 8, 3, 2, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0]) :=
  sysGen_inv tab6_2P [33, 194, 68, 72, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#57` (`Tab6 L1615`, `[8, 5, 2]`, `l = 1`). -/
def tab6_3P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1, 1; 0, 0, 1; 0, 1, 1; 0, 0, 1; 0, 0, 1]
/-- Free code for `#57` (`Tab6 L1615`). -/
noncomputable def tab6_3Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab6_3P))
/-- Parameters and `1`-optimality for `#57` (`Tab6 L1615`). -/
theorem tab6_3_spec : tab6_3Code.IsFree ∧ tab6_3Code.codeRank = 5 ∧ hullRank tab6_3Code = 1 ∧
    (tab6_3Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab6_3Code 1 :=
  sysGen_spec tab6_3P [193, 130, 196, 136, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#57`. -/
theorem tab6_3_inv : codeInvariant tab6_3Code.residueCode =
    ([1, 0, 7, 8, 7, 8, 1, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0]) :=
  sysGen_inv tab6_3P [193, 130, 196, 136, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#58` (`Tab6 L1623`, `[8, 5, 2]`, `l = 1`). -/
def tab6_4P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 1, 0; 1, 0, 1; 1, 0, 0; 1, 1, 0; 0, 0, 1]
/-- Free code for `#58` (`Tab6 L1623`). -/
noncomputable def tab6_4Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab6_4P))
/-- Parameters and `1`-optimality for `#58` (`Tab6 L1623`). -/
theorem tab6_4_spec : tab6_4Code.IsFree ∧ tab6_4Code.codeRank = 5 ∧ hullRank tab6_4Code = 1 ∧
    (tab6_4Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab6_4Code 1 :=
  sysGen_spec tab6_4P [97, 162, 36, 104, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#58`. -/
theorem tab6_4_inv : codeInvariant tab6_4Code.residueCode =
    ([1, 0, 3, 8, 7, 8, 5, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0]) :=
  sysGen_inv tab6_4P [97, 162, 36, 104, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#59` (`Tab6 L1632`, `[8, 5, 2]`, `l = 1`). -/
def tab6_5P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 1, 0; 0, 1, 1; 1, 0, 0; 1, 1, 0; 0, 0, 1]
/-- Free code for `#59` (`Tab6 L1632`). -/
noncomputable def tab6_5Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab6_5P))
/-- Parameters and `1`-optimality for `#59` (`Tab6 L1632`). -/
theorem tab6_5_spec : tab6_5Code.IsFree ∧ tab6_5Code.codeRank = 5 ∧ hullRank tab6_5Code = 1 ∧
    (tab6_5Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab6_5Code 1 :=
  sysGen_spec tab6_5P [97, 194, 36, 104, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#59`. -/
theorem tab6_5_inv : codeInvariant tab6_5Code.residueCode =
    ([1, 0, 3, 6, 11, 8, 1, 2, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab6_5P [97, 194, 36, 104, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#60` (`Tab6 L1641`, `[8, 5, 2]`, `l = 1`). -/
def tab6_6P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1, 1; 0, 0, 1; 1, 0, 0; 1, 0, 0; 0, 1, 1]
/-- Free code for `#60` (`Tab6 L1641`). -/
noncomputable def tab6_6Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab6_6P))
/-- Parameters and `1`-optimality for `#60` (`Tab6 L1641`). -/
theorem tab6_6_spec : tab6_6Code.IsFree ∧ tab6_6Code.codeRank = 5 ∧ hullRank tab6_6Code = 1 ∧
    (tab6_6Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab6_6Code 1 :=
  sysGen_spec tab6_6P [193, 130, 36, 40, 208] (by decide)
/-- Weight and hull-weight spectra invariant for `#60`. -/
theorem tab6_6_inv : codeInvariant tab6_6Code.residueCode =
    ([1, 0, 5, 4, 7, 12, 3, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab6_6P [193, 130, 36, 40, 208] _ (by decide) (by decide)

/-- Literal tail matrix `P` for `#61` (`Tab6 L1649`, `[8, 5, 2]`, `l = 1`). -/
def tab6_7P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 1, 1; 0, 1, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1]
/-- Literal free code for `#61` (`Tab6 L1649`). -/
noncomputable def tab6_7Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab6_7P))
/-- Parameters and `1`-optimality for literal `#61` (`Tab6 L1649`). -/
theorem tab6_7_spec : tab6_7Code.IsFree ∧ tab6_7Code.codeRank = 5 ∧ hullRank tab6_7Code = 1 ∧
    (tab6_7Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab6_7Code 1 :=
  sysGen_spec tab6_7P [225, 66, 36, 72, 144] (by decide)

private def perm53_61 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 1, 3, 4, 5, 6, 7]
  invFun := ![1, 2, 0, 3, 4, 5, 6, 7]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Erratum `#53/#61` (`Tab5 L1559`, `Tab6 L1649`): literal entries `tab5_10Code` and
`tab6_7Code` are permutation-equivalent. -/
theorem tab5_10_isPermutationEquivalent_tab6_7 :
    tab5_10Code.IsPermutationEquivalent tab6_7Code := by
  refine isPermutationEquivalent_generatedBy_kappaMatrix_of_reindex perm53_61 ?_
  refine reindex_generatedBy_eq_of_mul perm53_61
    (Matrix.of !![(0 : ZMod 2), 0, 1, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0;
      0, 0, 0, 1, 0; 0, 0, 0, 0, 1])
    (linearIndependent_row_sysGen tab5_10P) (linearIndependent_row_sysGen tab6_7P) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Repaired tail matrix `P` for the 20th `(8, 5, 2)` `l = 1` class (`Tab6 L1649`). -/
def tab6_7RepP : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 1, 1; 0, 1, 0; 0, 1, 0; 1, 0, 0; 1, 0, 0]
/-- Repaired free code for the 20th `(8, 5, 2)` `l = 1` class (`Tab6 L1649`). -/
noncomputable def tab6_7RepCode : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab6_7RepP))
/-- Parameters and `1`-optimality for repaired `tab6_7RepCode`. -/
theorem tab6_7Rep_spec : tab6_7RepCode.IsFree ∧ tab6_7RepCode.codeRank = 5 ∧
    hullRank tab6_7RepCode = 1 ∧ (tab6_7RepCode : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab6_7RepCode 1 :=
  sysGen_spec tab6_7RepP [225, 66, 68, 40, 48] (by decide)
/-- Weight and hull-weight spectra invariant for `tab6_7RepCode`. -/
theorem tab6_7Rep_inv : codeInvariant tab6_7RepCode.residueCode =
    ([1, 0, 6, 0, 18, 0, 6, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 1]) :=
  sysGen_inv tab6_7RepP [225, 66, 68, 40, 48] _ (by decide) (by decide)

/-- Tail matrix `P` for `#62` (`Tab6 L1657`, `[8, 5, 2]`, `l = 1`). -/
def tab6_8P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1, 0; 1, 0, 1; 0, 1, 0; 0, 1, 0; 0, 0, 1]
/-- Free code for `#62` (`Tab6 L1657`). -/
noncomputable def tab6_8Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab6_8P))
/-- Parameters and `1`-optimality for `#62` (`Tab6 L1657`). -/
theorem tab6_8_spec : tab6_8Code.IsFree ∧ tab6_8Code.codeRank = 5 ∧ hullRank tab6_8Code = 1 ∧
    (tab6_8Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab6_8Code 1 :=
  sysGen_spec tab6_8P [65, 162, 68, 72, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#62`. -/
theorem tab6_8_inv : codeInvariant tab6_8Code.residueCode =
    ([1, 0, 7, 2, 7, 12, 1, 2, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab6_8P [65, 162, 68, 72, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#63` (`Tab6 L1666`, `[8, 5, 2]`, `l = 1`). -/
def tab6_9P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1, 0; 0, 0, 1; 0, 1, 0; 0, 1, 0; 0, 0, 1]
/-- Free code for `#63` (`Tab6 L1666`). -/
noncomputable def tab6_9Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab6_9P))
/-- Parameters and `1`-optimality for `#63` (`Tab6 L1666`). -/
theorem tab6_9_spec : tab6_9Code.IsFree ∧ tab6_9Code.codeRank = 5 ∧ hullRank tab6_9Code = 1 ∧
    (tab6_9Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab6_9Code 1 :=
  sysGen_spec tab6_9P [65, 130, 68, 72, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#63`. -/
theorem tab6_9_inv : codeInvariant tab6_9Code.residueCode =
    ([1, 0, 9, 0, 19, 0, 3, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab6_9P [65, 130, 68, 72, 144] _ (by decide) (by decide)

end Table6

/-! ### Table 7 (`#64..#71`, `(8, 5, 2)` and `(8, 6, 1)`, `l = 1`) -/

section Table7

/-- Tail matrix `P` for `#64` (`Tab7 L1695`, `[8, 5, 2]`, `l = 1`). -/
def tab7_1P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 0, 1; 0, 0, 1; 0, 0, 1; 0, 0, 1; 0, 0, 1]
/-- Free code for `#64` (`Tab7 L1695`). -/
noncomputable def tab7_1Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab7_1P))
/-- Parameters and `1`-optimality for `#64` (`Tab7 L1695`). -/
theorem tab7_1_spec : tab7_1Code.IsFree ∧ tab7_1Code.codeRank = 5 ∧ hullRank tab7_1Code = 1 ∧
    (tab7_1Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab7_1Code 1 :=
  sysGen_spec tab7_1P [129, 130, 132, 136, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#64`. -/
theorem tab7_1_inv : codeInvariant tab7_1Code.residueCode =
    ([1, 0, 15, 0, 15, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0]) :=
  sysGen_inv tab7_1P [129, 130, 132, 136, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#65` (`Tab7 L1703`, `[8, 5, 2]`, `l = 1`). -/
def tab7_2P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 0, 1; 1, 1, 1; 0, 0, 1; 0, 0, 1; 0, 0, 1]
/-- Free code for `#65` (`Tab7 L1703`). -/
noncomputable def tab7_2Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab7_2P))
/-- Parameters and `1`-optimality for `#65` (`Tab7 L1703`). -/
theorem tab7_2_spec : tab7_2Code.IsFree ∧ tab7_2Code.codeRank = 5 ∧ hullRank tab7_2Code = 1 ∧
    (tab7_2Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab7_2Code 1 :=
  sysGen_spec tab7_2P [129, 226, 132, 136, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#65`. -/
theorem tab7_2_inv : codeInvariant tab7_2Code.residueCode =
    ([1, 0, 10, 0, 10, 0, 10, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 1]) :=
  sysGen_inv tab7_2P [129, 226, 132, 136, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#66` (`Tab7 L1711`, `[8, 5, 2]`, `l = 1`). -/
def tab7_3P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1, 0; 1, 0, 1; 0, 0, 1; 0, 0, 1; 0, 0, 1]
/-- Free code for `#66` (`Tab7 L1711`). -/
noncomputable def tab7_3Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab7_3P))
/-- Parameters and `1`-optimality for `#66` (`Tab7 L1711`). -/
theorem tab7_3_spec : tab7_3Code.IsFree ∧ tab7_3Code.codeRank = 5 ∧ hullRank tab7_3Code = 1 ∧
    (tab7_3Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab7_3Code 1 :=
  sysGen_spec tab7_3P [65, 162, 132, 136, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#66`. -/
theorem tab7_3_inv : codeInvariant tab7_3Code.residueCode =
    ([1, 0, 7, 4, 7, 8, 1, 4, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0]) :=
  sysGen_inv tab7_3P [65, 162, 132, 136, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#67` (`Tab7 L1719`, `[8, 5, 2]`, `l = 1`). -/
def tab7_4P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1, 0; 0, 0, 1; 0, 0, 1; 0, 0, 1; 0, 0, 1]
/-- Free code for `#67` (`Tab7 L1719`). -/
noncomputable def tab7_4Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab7_4P))
/-- Parameters and `1`-optimality for `#67` (`Tab7 L1719`). -/
theorem tab7_4_spec : tab7_4Code.IsFree ∧ tab7_4Code.codeRank = 5 ∧ hullRank tab7_4Code = 1 ∧
    (tab7_4Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab7_4Code 1 :=
  sysGen_spec tab7_4P [65, 130, 132, 136, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#67`. -/
theorem tab7_4_inv : codeInvariant tab7_4Code.residueCode =
    ([1, 0, 11, 0, 15, 0, 5, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0]) :=
  sysGen_inv tab7_4P [65, 130, 132, 136, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#68` (`Tab7 L1726`, `[8, 5, 2]`, `l = 1`). -/
def tab7_5P : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1, 0; 1, 1, 1; 0, 0, 1; 0, 0, 1; 0, 0, 1]
/-- Free code for `#68` (`Tab7 L1726`). -/
noncomputable def tab7_5Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab7_5P))
/-- Parameters and `1`-optimality for `#68` (`Tab7 L1726`). -/
theorem tab7_5_spec : tab7_5Code.IsFree ∧ tab7_5Code.codeRank = 5 ∧ hullRank tab7_5Code = 1 ∧
    (tab7_5Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab7_5Code 1 :=
  sysGen_spec tab7_5P [65, 226, 132, 136, 144] (by decide)
/-- Weight and hull-weight spectra invariant for `#68`. -/
theorem tab7_5_inv : codeInvariant tab7_5Code.residueCode =
    ([1, 0, 7, 0, 15, 0, 9, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0]) :=
  sysGen_inv tab7_5P [65, 226, 132, 136, 144] _ (by decide) (by decide)

/-- Tail matrix `P` for `#69` (`Tab7 L1734`, `[8, 6, 1]`, `l = 1`). -/
def tab7_6P : Matrix (Fin 6) (Fin 2) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1; 1, 1; 0, 0; 0, 0; 0, 0; 1, 1]
/-- Free code for `#69` (`Tab7 L1734`). -/
noncomputable def tab7_6Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab7_6P))
/-- Parameters and `1`-optimality for `#69` (`Tab7 L1734`). -/
theorem tab7_6_spec : tab7_6Code.IsFree ∧ tab7_6Code.codeRank = 6 ∧ hullRank tab7_6Code = 1 ∧
    (tab7_6Code : Set (Fin 8 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab7_6Code 1 :=
  sysGen_spec tab7_6P [129, 194, 4, 8, 16, 224] (by decide)
/-- Weight and hull-weight spectra invariant for `#69`. -/
theorem tab7_6_inv : codeInvariant tab7_6Code.residueCode =
    ([1, 3, 5, 11, 19, 17, 7, 1, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab7_6P [129, 194, 4, 8, 16, 224] _ (by decide) (by decide)

/-- Tail matrix `P` for `#70` (`Tab7 L1742`, `[8, 6, 1]`, `l = 1`). -/
def tab7_7P : Matrix (Fin 6) (Fin 2) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0]
/-- Free code for `#70` (`Tab7 L1742`). -/
noncomputable def tab7_7Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab7_7P))
/-- Parameters and `1`-optimality for `#70` (`Tab7 L1742`). -/
theorem tab7_7_spec : tab7_7Code.IsFree ∧ tab7_7Code.codeRank = 6 ∧ hullRank tab7_7Code = 1 ∧
    (tab7_7Code : Set (Fin 8 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab7_7Code 1 :=
  sysGen_spec tab7_7P [129, 2, 4, 8, 16, 32] (by decide)
/-- Weight and hull-weight spectra invariant for `#70`. -/
theorem tab7_7_inv : codeInvariant tab7_7Code.residueCode =
    ([1, 5, 11, 15, 15, 11, 5, 1, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0]) :=
  sysGen_inv tab7_7P [129, 2, 4, 8, 16, 32] _ (by decide) (by decide)

/-- Tail matrix `P` for `#71` (`Tab7 L1750`, `[8, 6, 1]`, `l = 1`). -/
def tab7_8P : Matrix (Fin 6) (Fin 2) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1; 0, 1; 0, 1; 0, 1; 0, 1; 0, 0]
/-- Free code for `#71` (`Tab7 L1750`). -/
noncomputable def tab7_8Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab7_8P))
/-- Parameters and `1`-optimality for `#71` (`Tab7 L1750`). -/
theorem tab7_8_spec : tab7_8Code.IsFree ∧ tab7_8Code.codeRank = 6 ∧ hullRank tab7_8Code = 1 ∧
    (tab7_8Code : Set (Fin 8 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab7_8Code 1 :=
  sysGen_spec tab7_8P [129, 130, 132, 136, 144, 32] (by decide)
/-- Weight and hull-weight spectra invariant for `#71`. -/
theorem tab7_8_inv : codeInvariant tab7_8Code.residueCode =
    ([1, 1, 15, 15, 15, 15, 1, 1, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0]) :=
  sysGen_inv tab7_8P [129, 130, 132, 136, 144, 32] _ (by decide) (by decide)

end Table7

/-! ### Table 8a (`#72..#78`, `(8, 6, 1)` and `(8, 7, 2)`, `l = 1`, Errata `#77` and `#78`) -/

section Table8a

/-- Tail matrix `P` for `#72` (`Tab8a L1782`, `[8, 6, 1]`, `l = 1`). -/
def tab8a_1P : Matrix (Fin 6) (Fin 2) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 0; 0, 1; 0, 1; 0, 1; 0, 0; 0, 1]
/-- Free code for `#72` (`Tab8a L1782`). -/
noncomputable def tab8a_1Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab8a_1P))
/-- Parameters and `1`-optimality for `#72` (`Tab8a L1782`). -/
theorem tab8a_1_spec : tab8a_1Code.IsFree ∧ tab8a_1Code.codeRank = 6 ∧
    hullRank tab8a_1Code = 1 ∧ (tab8a_1Code : Set (Fin 8 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab8a_1Code 1 :=
  sysGen_spec tab8a_1P [65, 130, 132, 136, 16, 160] (by decide)
/-- Weight and hull-weight spectra invariant for `#72`. -/
theorem tab8a_1_inv : codeInvariant tab8a_1Code.residueCode =
    ([1, 1, 11, 11, 15, 15, 5, 5, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0]) :=
  sysGen_inv tab8a_1P [65, 130, 132, 136, 16, 160] _ (by decide) (by decide)

/-- Tail matrix `P` for `#73` (`Tab8a L1790`, `[8, 6, 1]`, `l = 1`). -/
def tab8a_2P : Matrix (Fin 6) (Fin 2) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1; 1, 1; 0, 0; 0, 1; 0, 1; 1, 0]
/-- Free code for `#73` (`Tab8a L1790`). -/
noncomputable def tab8a_2Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab8a_2P))
/-- Parameters and `1`-optimality for `#73` (`Tab8a L1790`). -/
theorem tab8a_2_spec : tab8a_2Code.IsFree ∧ tab8a_2Code.codeRank = 6 ∧
    hullRank tab8a_2Code = 1 ∧ (tab8a_2Code : Set (Fin 8 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab8a_2Code 1 :=
  sysGen_spec tab8a_2P [129, 194, 4, 136, 144, 96] (by decide)
/-- Weight and hull-weight spectra invariant for `#73`. -/
theorem tab8a_2_inv : codeInvariant tab8a_2Code.residueCode =
    ([1, 1, 7, 15, 15, 15, 9, 1, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0]) :=
  sysGen_inv tab8a_2P [129, 194, 4, 136, 144, 96] _ (by decide) (by decide)

/-- Tail matrix `P` for `#74` (`Tab8a L1799`, `[8, 6, 1]`, `l = 1`). -/
def tab8a_3P : Matrix (Fin 6) (Fin 2) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1; 0, 1; 0, 0; 0, 1; 0, 0; 0, 0]
/-- Free code for `#74` (`Tab8a L1799`). -/
noncomputable def tab8a_3Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab8a_3P))
/-- Parameters and `1`-optimality for `#74` (`Tab8a L1799`). -/
theorem tab8a_3_spec : tab8a_3Code.IsFree ∧ tab8a_3Code.codeRank = 6 ∧
    hullRank tab8a_3Code = 1 ∧ (tab8a_3Code : Set (Fin 8 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab8a_3Code 1 :=
  sysGen_spec tab8a_3P [129, 130, 4, 136, 16, 32] (by decide)
/-- Weight and hull-weight spectra invariant for `#74`. -/
theorem tab8a_3_inv : codeInvariant tab8a_3Code.residueCode =
    ([1, 3, 9, 19, 19, 9, 3, 1, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab8a_3P [129, 130, 4, 136, 16, 32] _ (by decide) (by decide)

/-- Tail matrix `P` for `#75` (`Tab8a L1808`, `[8, 6, 1]`, `l = 1`). -/
def tab8a_4P : Matrix (Fin 6) (Fin 2) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 1; 0, 1; 1, 0; 0, 1; 1, 1; 0, 0]
/-- Free code for `#75` (`Tab8a L1808`). -/
noncomputable def tab8a_4Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab8a_4P))
/-- Parameters and `1`-optimality for `#75` (`Tab8a L1808`). -/
theorem tab8a_4_spec : tab8a_4Code.IsFree ∧ tab8a_4Code.codeRank = 6 ∧
    hullRank tab8a_4Code = 1 ∧ (tab8a_4Code : Set (Fin 8 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab8a_4Code 1 :=
  sysGen_spec tab8a_4P [193, 130, 68, 136, 208, 32] (by decide)
/-- Weight and hull-weight spectra invariant for `#75`. -/
theorem tab8a_4_inv : codeInvariant tab8a_4Code.residueCode =
    ([1, 1, 5, 17, 19, 11, 7, 3, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab8a_4P [193, 130, 68, 136, 208, 32] _ (by decide) (by decide)

/-- Tail matrix `P` for `#76` (`Tab8a L1817`, `[8, 6, 1]`, `l = 1`). -/
def tab8a_5P : Matrix (Fin 6) (Fin 2) (ZMod 2) :=
  Matrix.of !![(0 : ZMod 2), 1; 1, 0; 0, 1; 0, 1; 0, 0; 1, 0]
/-- Free code for `#76` (`Tab8a L1817`). -/
noncomputable def tab8a_5Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab8a_5P))
/-- Parameters and `1`-optimality for `#76` (`Tab8a L1817`). -/
theorem tab8a_5_spec : tab8a_5Code.IsFree ∧ tab8a_5Code.codeRank = 6 ∧
    hullRank tab8a_5Code = 1 ∧ (tab8a_5Code : Set (Fin 8 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab8a_5Code 1 :=
  sysGen_spec tab8a_5P [129, 66, 132, 136, 16, 96] (by decide)
/-- Weight and hull-weight spectra invariant for `#76`. -/
theorem tab8a_5_inv : codeInvariant tab8a_5Code.residueCode =
    ([1, 1, 9, 9, 19, 19, 3, 3, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0]) :=
  sysGen_inv tab8a_5P [129, 66, 132, 136, 16, 96] _ (by decide) (by decide)

/-- Literal tail matrix `P` for `#77` (`Tab8a L1826`), which yields `hullRank = 2`. -/
def tab8a_6LitP : Matrix (Fin 6) (Fin 2) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 0; 0, 1; 0, 1; 0, 0; 0, 1; 0, 0]
/-- Literal free code for `#77` (`Tab8a L1826`). -/
noncomputable def tab8a_6LitCode : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab8a_6LitP))
/-- Erratum `#77` (`Tab8a L1826`): `tab8a_6LitCode` has hull rank `2`, not `1`. -/
theorem tab8a_6_lit_refuted : tab8a_6LitCode.IsFree ∧ tab8a_6LitCode.codeRank = 6 ∧
    hullRank tab8a_6LitCode = 2 ∧
    (tab8a_6LitCode : Set (Fin 8 → FineRingE)).hammingMinDist = 1 ∧
    ¬ IsOptimalHullCode tab8a_6LitCode 1 := by
  obtain ⟨hf, hr, hh, hd⟩ := codeParams_of_bitmasks (l := 2) (d := 1) (sysGen tab8a_6LitP)
    [65, 130, 132, 8, 144, 32] (linearIndependent_row_sysGen _)
    (by decide) (by decide) (by decide)
  exact ⟨hf, hr, hh, hd, fun hopt ↦ absurd (hh.symm.trans hopt.hullRank_eq) (by decide)⟩

/-- Repaired tail matrix `P` for `#77` (`Tab8a L1826`, `[8, 6, 1]`, `l = 1`). -/
def tab8a_6P : Matrix (Fin 6) (Fin 2) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2), 0; 0, 1; 0, 1; 0, 0; 0, 0; 0, 0]
/-- Repaired free code for `#77` (`Tab8a L1826`). -/
noncomputable def tab8a_6Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab8a_6P))
/-- Parameters and `1`-optimality for repaired `tab8a_6Code`. -/
theorem tab8a_6_spec : tab8a_6Code.IsFree ∧ tab8a_6Code.codeRank = 6 ∧
    hullRank tab8a_6Code = 1 ∧ (tab8a_6Code : Set (Fin 8 → FineRingE)).hammingMinDist = 1 ∧
    IsOptimalHullCode tab8a_6Code 1 :=
  sysGen_spec tab8a_6P [65, 130, 132, 8, 16, 32] (by decide)
/-- Weight and hull-weight spectra invariant for repaired `tab8a_6Code`. -/
theorem tab8a_6_inv : codeInvariant tab8a_6Code.residueCode =
    ([1, 3, 7, 13, 15, 13, 9, 3, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0]) :=
  sysGen_inv tab8a_6P [65, 130, 132, 8, 16, 32] _ (by decide) (by decide)

/-- Literal `7 × 7` generator matrix for `#78` (`Tab8a L1836`: `I_6` over `0` with all-`1` last
column). -/
def tab8a_7LitG : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 1],
      ![0, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 1, 1],
      ![0, 0, 0, 0, 0, 0, 1]]
/-- Literal free code of length `7` for `#78` (`Tab8a L1836`). -/
noncomputable def tab8a_7LitCode : FineRingECode (Fin 7) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix tab8a_7LitG)
/-- Erratum `#78` (`Tab8a L1836`): `tab8a_7LitCode` has length `7`, hull rank `0`, and minimum
distance `1`, failing `1`-optimality. -/
theorem tab8a_7_lit_refuted : tab8a_7LitCode.IsFree ∧ tab8a_7LitCode.codeRank = 7 ∧
    hullRank tab8a_7LitCode = 0 ∧
    (tab8a_7LitCode : Set (Fin 7 → FineRingE)).hammingMinDist = 1 ∧
    ¬ IsOptimalHullCode tab8a_7LitCode 1 := by
  have hli : LinearIndependent (ZMod 2) tab8a_7LitG.row :=
    linearIndependent_of_bitmasks tab8a_7LitG [65, 66, 68, 72, 80, 96, 64]
      (by decide) (by decide)
  obtain ⟨hf, hr, hh, hd⟩ := codeParams_of_bitmasks (l := 0) (d := 1) tab8a_7LitG
    [65, 66, 68, 72, 80, 96, 64] hli (by decide) (by decide) (by decide)
  exact ⟨hf, hr, hh, hd, fun hopt ↦ absurd (hh.symm.trans hopt.hullRank_eq) (by decide)⟩

/-- Repaired tail matrix `P` for `#78` (`Tab8a L1836`, `[8, 7, 2]`, `l = 1`, with `κ I_7`). -/
def tab8a_7P : Matrix (Fin 7) (Fin 1) (ZMod 2) :=
  Matrix.of !![(1 : ZMod 2); 1; 1; 1; 1; 1; 1]
/-- Repaired free code for `#78` (`Tab8a L1836`). -/
noncomputable def tab8a_7Code : FineRingECode (Fin 8) :=
  FineRingECode.generatedBy (FineRingE.kappaMatrix (sysGen tab8a_7P))
/-- Parameters and `1`-optimality for repaired `tab8a_7Code` (`[8, 7, 2]`, `l = 1`). -/
theorem tab8a_7_spec : tab8a_7Code.IsFree ∧ tab8a_7Code.codeRank = 7 ∧
    hullRank tab8a_7Code = 1 ∧ (tab8a_7Code : Set (Fin 8 → FineRingE)).hammingMinDist = 2 ∧
    IsOptimalHullCode tab8a_7Code 1 :=
  sysGen_spec tab8a_7P [129, 130, 132, 136, 144, 160, 192] (by decide)

end Table8a

/-! ### Pairwise Permutation Inequivalence for `(8, 5, 1)` and `(8, 6, 1)` -/

section PairwiseInequivalence

/-- Pairwise permutation inequivalence of the `20` `(8, 5, 2)` `l = 1`-optimal free codes
in Tables 5–7 (with `tab6_7RepCode` replacing the duplicate `tab6_7Code`). -/
theorem l1_fin8_rank5_pairwise_inequiv :
    ([tab5_6Code, tab5_7Code, tab5_8Code, tab5_9Code, tab5_10Code, tab5_11Code,
      tab6_1Code, tab6_2Code, tab6_3Code, tab6_4Code, tab6_5Code, tab6_6Code,
      tab6_7RepCode, tab6_8Code, tab6_9Code, tab7_1Code, tab7_2Code, tab7_3Code,
      tab7_4Code, tab7_5Code] : List (FineRingECode (Fin 8))).Pairwise
      (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) :=
  pairwise_inequiv_of_certs
    [ ci tab5_6_spec.1 tab5_6_inv, ci tab5_7_spec.1 tab5_7_inv,
      ci tab5_8_spec.1 tab5_8_inv, ci tab5_9_spec.1 tab5_9_inv,
      ci tab5_10_spec.1 tab5_10_inv, ci tab5_11_spec.1 tab5_11_inv,
      ci tab6_1_spec.1 tab6_1_inv, ci tab6_2_spec.1 tab6_2_inv,
      ci tab6_3_spec.1 tab6_3_inv, ci tab6_4_spec.1 tab6_4_inv,
      ci tab6_5_spec.1 tab6_5_inv, ci tab6_6_spec.1 tab6_6_inv,
      ci tab6_7Rep_spec.1 tab6_7Rep_inv, ci tab6_8_spec.1 tab6_8_inv,
      ci tab6_9_spec.1 tab6_9_inv, ci tab7_1_spec.1 tab7_1_inv,
      ci tab7_2_spec.1 tab7_2_inv, ci tab7_3_spec.1 tab7_3_inv,
      ci tab7_4_spec.1 tab7_4_inv, ci tab7_5_spec.1 tab7_5_inv ] (by decide)

/-- Pairwise permutation inequivalence of the `9` `(8, 6, 1)` `l = 1`-optimal free codes
in Tables 7–8a (using the repaired `tab8a_6Code`). -/
theorem l1_fin8_rank6_pairwise_inequiv :
    ([tab7_6Code, tab7_7Code, tab7_8Code, tab8a_1Code, tab8a_2Code, tab8a_3Code,
      tab8a_4Code, tab8a_5Code, tab8a_6Code] : List (FineRingECode (Fin 8))).Pairwise
      (fun C₁ C₂ ↦ ¬ C₁.IsPermutationEquivalent C₂) :=
  pairwise_inequiv_of_certs
    [ ci tab7_6_spec.1 tab7_6_inv, ci tab7_7_spec.1 tab7_7_inv,
      ci tab7_8_spec.1 tab7_8_inv, ci tab8a_1_spec.1 tab8a_1_inv,
      ci tab8a_2_spec.1 tab8a_2_inv, ci tab8a_3_spec.1 tab8a_3_inv,
      ci tab8a_4_spec.1 tab8a_4_inv, ci tab8a_5_spec.1 tab8a_5_inv,
      ci tab8a_6_spec.1 tab8a_6_inv ] (by decide)

end PairwiseInequivalence

end Papers.arxiv_2512_12335
