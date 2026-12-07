# Extremal chemical graphs of maximum degree at most 3 for 33 degree-based topological indices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sébastien Bonte, Gauvain Devillez, Valentin Dusollier, Alain Hertz, and Hadrien Mélot**, *"Extremal chemical graphs of maximum degree at most 3 for 33 degree-based topological indices"* (`arXiv:2501.02246v1`, 2025-01-04).

All definitions, edge-count identities, constructive Hansen edge-realizability proofs, switching lemmas, extremal graph characterizations for all 33 degree-based topological indices (across families $F_1$–$F_{12}$ and the augmented Zagreb maximizer family), Section 6 conclusions (29-index $F_1 \cap F_3$ extremality and strict containment of `aZagreb` extremals inside `rrRandic` extremals for $n \ge 10$), and the sharp repair and counterexample for Lemma 4 are formalized inside `namespace Papers.arxiv_2501_02246` with zero `sorry`s under standard Lean axioms.

## Source & Attribution

- **Title:** Extremal chemical graphs of maximum degree at most 3 for 33 degree-based topological indices
- **Authors:** Sébastien Bonte, Gauvain Devillez, Valentin Dusollier, Alain Hertz, Hadrien Mélot
- **Original work:** `arXiv:2501.02246v1` (<https://arxiv.org/abs/2501.02246>, 2025-01-04)
- **Copyright:** © 2025 the author(s)
- **Source license:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>). Provided without warranties (CC BY 4.0 §5).
- **Adaptation notice:** This directory contains an AI-generated Lean 4 formalization adapted from the source paper above; mathematical statements and proofs were translated and formalized into Lean 4. No endorsement by the original authors is implied.

## Module Structure

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2501_02246` | Umbrella re-exporting all submodules below. |
| `Papers.arxiv_2501_02246.Defs` | Chemical graphs (`IsChemicalGraph`), edge-type counts (`EdgeCounts`), degree-based topological indices (`TopologicalIndex`), complements, extremality (`Maximizes`, `Minimizes`, `IsExtremal`, `extremalSet`), dense-graph classifications, `(A, k)`-transforms, and discriminants `V₁`–`V₈`. |
| `Papers.arxiv_2501_02246.Families` | Edge-count specifications `InFamilyF1Counts`–`InFamilyF12Counts`, `InAZagrebMaxCounts`, and chemical graph families `familyF1`–`familyF12`, `aZagrebMaxFamily`. |
| `Papers.arxiv_2501_02246.HansenConditions` | Necessary Hansen edge-realizability conditions (`MeetsHansenConditions`), path/cycle characterizations, and degree-2 chain bounds (`x₁₂ ≤ x₂₃` for non-paths). |
| `Papers.arxiv_2501_02246.Realizability` | Complete constructive proof of sufficiency of the Hansen edge-realizability conditions (`exists_chemicalGraph_iff_meetsHansenConditions`). |
| `Papers.arxiv_2501_02246.FamilyRealizability` | Hansen realizability and nonemptiness of `familyF1`–`familyF12` and `aZagrebMaxFamily`, family inclusions, and the explicit cycle-plus-matching-plus-pendants `F₁` construction (`explicitF1Graph`). |
| `Papers.arxiv_2501_02246.Indices` | All 33 Table 1 indices plus `rrRandicIndex`, bridges to `SimpleGraph` topological indices in `PaperLib.Combinatorics.TopologicalIndex`, and full discriminant certifications for `V₁`–`V₈`. |
| `Papers.arxiv_2501_02246.EdgeSwitching` | Connectivity-preserving edge-rewiring primitives used in the switching proofs. |
| `Papers.arxiv_2501_02246.SwitchingLemmas` | Switching Lemmas 1–4, including the sharp repair and 8-vertex tree counterexample (`erratumLemV4_counterexample`) for Lemma 4. |
| `Papers.arxiv_2501_02246.DegreeTwoSwitching` | Degree-2 chain and `(1,2)`/`(2,3)`-edge switching machinery supporting Theorem 8. |
| `Papers.arxiv_2501_02246.FiveFamilies` | Section 5.1: Theorems 5, 6, 8, 9, 11, 12 and Corollaries 7, 10, 13 characterizing 29 indices via `F₁`–`F₅`. |
| `Papers.arxiv_2501_02246.AdditionalFamilies` | Section 5.2: Theorems 14, 15, 17, 18 and Corollaries 16, 19 characterizing `Sigma` (`F₆ ∪ F₇`) and `ABC` (`F₈ ∪ F₉`). |
| `Papers.arxiv_2501_02246.AugmentedZagrebExtremals` | Section 5.2: Theorems 20 and 21 characterizing maximizers and minimizers of `aZagreb`. |
| `Papers.arxiv_2501_02246.AlbertsonExtremals` | Section 5.2: Theorems 22 and 23 characterizing maximizers (`F₁₁`) and minimizers (`F₁₂`) of `Albertson`. |
| `Papers.arxiv_2501_02246.ReducedReciprocalRandic` | Section 6: exact formula and maximality/minimality analysis of `rrRandicIndex`, plus realized strict-inclusion witnesses for every order `n ≥ 10`. |
| `Papers.arxiv_2501_02246.Conclusion` | Section 6: 29-index extremality of even-order `F₁ ∩ F₃` graphs, strict containment `extremalSet V aZagrebIndex ⊂ extremalSet V rrRandicIndex` (`n ≥ 10`), and unconditional non-degenerate joint-hypothesis witnesses. |

## Source-to-Lean Correspondence

| Source (`main.tex`, `arXiv:2501.02246v1`) | Lean 4 Declaration (`Papers.arxiv_2501_02246`) |
| :--- | :--- |
| §2 Definition 1 (`main.tex:177-182`) | `TopologicalIndex`, `TopologicalIndex.evalCounts`, `TopologicalIndex.evalGraph` |
| §2 Dense graphs (`main.tex:187-192`) | `edgeCounts_of_two_mul_eq_three_mul`, `edgeCounts_of_two_mul_add_one_eq_three_mul`, `edgeCounts_of_two_mul_add_two_eq_three_mul` |
| §2 Definition 2 (`main.tex:197-199`) | `IsChemicalGraph` |
| §2 Table 1 (`main.tex:203-246`) | All 33 indices in `Indices.lean` (`abcIndex` through `mZagrebIndex`) |
| §2 Definition 3 (`main.tex:252-254`) | `TopologicalIndex.compl` |
| §2 Definition 4 (`main.tex:258-260`) | `Maximizes`, `Minimizes`, `IsExtremal`, `extremalSet` |
| §3 Equations (1)–(5) (`main.tex:273-279`) | `degreeCount_one_eq`, `two_mul_degreeCount_two_eq`, `three_mul_degreeCount_three_eq`, `six_mul_card_eq`, `card_eq_real`, `ncard_edgeSet_eq_sum` |
| §3 Definitions `F₁`–`F₅` (`main.tex:283-341`) | `familyF1`–`familyF5`, `InFamilyF1Counts`–`InFamilyF5Counts` |
| §3 Hansen realizability (`main.tex:343-395`) | `MeetsHansenConditions`, `exists_chemicalGraph_iff_meetsHansenConditions`, `exists_mem_familyF1`–`exists_mem_familyF5` |
| §3 Explicit `F₁` construction (`main.tex:396-405`) | `explicitF1Graph`, `explicitF1Graph_ncard_edgeSet`, `explicitF1Graph_mem_familyF1` |
| §4 `(A, k)`-transform (`main.tex:417-436`) | `IntEdgeVec`, `akTransform`, `IsOrderSizePreserving` |
| §4 Lemma 1 (`main.tex:445-460`) | `edgeCounts_x22_eq_zero_of_maximizes` |
| §4 Lemma 2 (`main.tex:462-468`) | `edgeCounts_x12_eq_zero_and_x22_eq_zero_of_maximizes` |
| §4 Lemma 3 (`main.tex:470-476`) | `edgeCounts_x13_eq_zero_of_maximizes` |
| §4 Lemma 4 (`main.tex:478-485`) | `edgeCounts_x12_eq_zero_or_iso_pathGraph_of_valV4`, `iso_pathGraph_or_edgeCounts_x12_eq_zero_of_valV4_of_x13_eq_zero`, `erratumLemV4_counterexample` |
| §5.1 Theorem 5 (`main.tex:498-510`) | `maximizes_iff_mem_familyF1` |
| §5.1 Theorem 6 (`main.tex:513-529`) | `maximizes_iff_mem_familyF2` |
| §5.1 Corollary 7 (`main.tex:531-540`) | `extremal_familyF1_union_familyF2_indices` (and all 13 individual theorems) |
| §5.1 Theorem 8 (`main.tex:545-571`) | `maximizes_iff_mem_familyF3` |
| §5.1 Theorem 9 (`main.tex:575-585`) | `maximizes_iff_mem_familyF4` |
| §5.1 Corollary 10 (`main.tex:587-605`) | `extremal_familyF3_union_familyF4_indices` (and all 10 individual theorems) |
| §5.1 Theorem 11 (`main.tex:621-638`) | `maximizes_iff_mem_familyF1_union_familyF3` |
| §5.1 Theorem 12 (`main.tex:640-659`) | `maximizes_iff_mem_familyF5` |
| §5.1 Corollary 13 (`main.tex:661-670`) | `extremal_familyF1_union_familyF3_union_familyF5_indices` (and all 6 individual theorems) |
| §5.2 Definitions `F₆`–`F₇`, Theorems 14–15, Corollary 16 (`main.tex:679-758`) | `familyF6`, `familyF7`, `maximizes_iff_mem_familyF6`, `maximizes_iff_mem_familyF7`, `extremalSet_sigmaTopIndex` |
| §5.2 Definitions `F₈`–`F₉`, Theorems 17–18, Corollary 19 (`main.tex:760-845`) | `familyF8`, `familyF9`, `maximizes_iff_mem_familyF8`, `maximizes_iff_mem_familyF9`, `extremalSet_abcIndex` |
| §5.2 Theorems 20, 21 (`main.tex:850-957`) | `aZagrebMaxFamily`, `familyF10`, `maximizes_aZagrebIndex_iff`, `minimizes_aZagrebIndex_iff`, `extremalSet_aZagrebIndex` |
| §5.2 Theorems 22, 23 (`main.tex:961-1070`) | `familyF11`, `familyF12`, `maximizes_albertsonIndex_iff`, `minimizes_albertsonIndex_iff`, `extremalSet_albertsonIndex` |
| §6 Even-order `F₁ ∩ F₃` extremality (`main.tex:1076`) | `mem_familyF1_inter_familyF3_and_extremal_twentyNineIndices` |
| §6 `rrRandic` discriminants & strict containment (`main.tex:1078`) | `rrRandicIndex_discriminants`, `extremalSet_aZagrebIndex_ssubset_extremalSet_rrRandicIndex` |

## Formalization Notes

- **Lemma 4 (`main.tex:478-480`, `arXiv:2501.02246v1`):**
  The compiled statement asserts that if $V_4 > 0$ and a chemical graph $G$ maximizes $f$ over all chemical graphs of the same order $n$ and size $m$, then either $m = n - 1$ and $G \cong P_n$, or $m \ge n$ and $x_{12} = 0$. The proof (`main.tex:482-485`) actually proves that if $G \not\cong P_n$, then $x_{12} = 0$, which allows $m = n - 1$ when $x_{12} = 0$ and $x_{13} > 0$. The literal dichotomy fails on trees with $x_{12} = 0$: `Papers.arxiv_2501_02246.erratumLemV4_counterexample` proves under standard Lean axioms that the topological index `erratumLemV4Index = ⟨3, 3, 0, -4, -4⟩` satisfies $V_4 = 1 > 0$ and is maximized over all chemical graphs of order $n = 8$ and size $m = 7$ by the non-path tree `erratumLemV4Graph` ($x_{13} = 5$, $x_{33} = 2$, $x_{12} = x_{22} = x_{23} = 0$).
  - **Sharp repair:** `Papers.arxiv_2501_02246.edgeCounts_x12_eq_zero_or_iso_pathGraph_of_valV4` proves the sharp dichotomy: either $m = n - 1$ and $G \cong P_n$, or $x_{12} = 0$.
  - **Downstream preservation:** Every downstream application in the paper (Theorems 6, 9, and 12) also assumes $V_3 > 0$, whence Lemma 3 forces $x_{13} = 0$; under $x_{13} = 0$, any tree with $x_{12} = 0$ is impossible, so the original dichotomy holds verbatim (`Papers.arxiv_2501_02246.iso_pathGraph_or_edgeCounts_x12_eq_zero_of_valV4_of_x13_eq_zero`), and all downstream theorems and corollaries are proved unmodified.
- **Explicit `F₁` matching index range (`main.tex:399`, `arXiv:2501.02246v1`):**
  The illustrative construction for even $n \ge 8$ and $m \ge n$ describes adding a matching of $m - n$ edges with index range written as $1 < i \le m - n$; the intended range producing $m - n$ matching edges is $1 \le i \le m - n$ (`0 ≤ i < m - n` in `Fin`-indexed `explicitF1Graph`), which realizes `familyF1` as proved in `explicitF1Graph_mem_familyF1`.
