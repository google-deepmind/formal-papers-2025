# The Pattern Complexity of the Sierpiński Triangle (`arXiv:2510.06493`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Pattern Complexity of the Sierpiński Triangle*
- **Author(s)**: Johan Nilsson
- **Copyright**: Copyright © 2025 Johan Nilsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06493 (`arXiv:2510.06493v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 development formalizes the mathematical definitions, lemmas, phase-intersection classifications, recursion relations, initial-value tables, and main pattern-complexity theorem (Theorem 1.1) of Johan Nilsson's paper *The Pattern Complexity of the Sierpiński Triangle* (`SierpinskiComplexity.tex`, `arXiv:2510.06493`).

All results are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero additional axioms. All declarations live strictly in `namespace Papers.arxiv_2510_06493`, reusing `PaperLib.Data.Nat.Popcount` (`Nat.odd_choose_add_iff_land_eq_zero`, `Nat.popcount_two_pow_sub_one_sub`, `Nat.popcount_add_eq_iff_land_eq_zero`) for Lucas mod-2 / bitwise-AND characterizations and $D_3$ symmetry, alongside `Mathlib` `Set.ncard`, `Finset`, and `Nat.choose`.

Four minor statement discrepancies in `SierpinskiComplexity.tex` (Case 1: repairable domain bounds or swapped intersection indices) are proved with explicit counterexamples and repaired bounds in [Formalization Notes](#formalization-notes); all downstream recursions and Theorem 1.1 hold unconditionally as stated. Notice also that in `thm_main`, the closed forms $A_n = 4n^2 - 6n + 4$ ($n \ge 1$) and $A'_n = n^2 - 3n + 4$ ($n \ge 2$) are stated in `ℤ` so subtraction is non-truncated (for instance, in `ℕ` truncated subtraction gives $4 \cdot 1^2 - 6 \cdot 1 + 4 = 0 + 4 = 4 \ne 2$ at $n = 1$), with natural-number versions proved alongside in `thm_main_nat`. The closing remark (`eq:ConnectionABandAprim`, $A'_{2n} = A_n$ and $A'_{2n-1} = B_n$ for $n \ge 2$) is proved algebraically as `connection_AB_and_Aprim`; the author's informal question asking for a direct combinatorial bijection is an open remark rather than a theorem.

## Module Structure

- [`Papers/arxiv_2510_06493.lean`](Papers/arxiv_2510_06493/): umbrella module re-exporting all six submodules.
- [`Defs.lean`](Papers/arxiv_2510_06493/Defs.lean): pattern shapes (`PatternShape`: `upFull`, `upTop`, `upLower`, `upAll`, `downFull`), `TriPattern`, substitution maps `substUp` and `substDown` ($\mu$), finite super-tiles `sierpinskiSuperTile` ($T_n$), limiting triangle `sierpinskiTriangle` ($T$), bitwise and `Nat.choose` parity identities, dihedral $D_3$ symmetries of $T_k$, pattern extraction (`extractPattern`), pattern sets (`patternSetInSuperTile`, `patternSet`), phase subsets (`phasePatternSet`), special boundary patterns, and sequences `countA`, `countB`, `countC`, `countD`, `countA'`.
- [`Preliminaries.lean`](Papers/arxiv_2510_06493/Preliminaries.lean): recursive 4-quadrant block decomposition of $T_{n+1}$ (`sierpinskiSuperTile_block`), super-tile inclusion (`lemma_inclusion`), repaired plateau stabilization (`lemma_uniqueplateau` for $m \ge 2$, `lemma_uniqueplateau_one_of_pos` for $m = 1, n \ge 1$, and `lemma_uniqueplateau_counterexample` for $m = 1, n = 0$), size-2 upward enumeration (`patternSet_upFull_two`, `patternSetInSuperTile_three_two_ncard`, `countA_two`, `ex_patterncount_counterexample`), and phase partition (`phasePatternSet_add_two_mul_four_mul`, `patternSet_eq_biUnion_phasePatternSet`, `phasePatternSet_eq_extract_substUp`).
- [`IntersectionsUp.lean`](Papers/arxiv_2510_06493/IntersectionsUp.lean): all eight pairwise phase-intersection theorems for upward pattern shapes (`inter_upFull_even`, `inter_upFull_odd`, `inter_upTop_even`, `inter_upTop_odd`, `inter_upLower_even`, `inter_upLower_odd`, `inter_upAll_even`, `inter_upAll_odd`) and upward additivity (`additivity_upward`, `additivity_upward_int`).
- [`IntersectionsDown.lean`](Papers/arxiv_2510_06493/IntersectionsDown.lean): repaired even and odd downward phase-intersection theorems (`inter_downFull_even`, `inter_downFull_odd`), counterexamples for the swapped even downward intersections (`inter_downFull_even_erratum_counterexample`, `inter_downFull_even_erratum_counterexample_two`), downward additivity for $n \ge 3$ (`additivity_downFull`, `additivity_downFull_int`), and the three $n = 2$ counterexamples to Theorem 3.1 (`additivity_counterexample_upLower_two`, `additivity_counterexample_upAll_two`, `additivity_counterexample_downFull_two`).
- [`Recursions.lean`](Papers/arxiv_2510_06493/Recursions.lean): unified additivity (`additivity_patternCount`), generalized corner-cut upward patterns (`TriPatternCut`, `patternCountCut`) with dihedral $D_3$ invariance (`patternCountCut_reflect`, `patternCountCut_rot120`), unified coarse-to-fine phase bijections (`coarseToFineUp_bijOn`, `coarseToFineDown_bijOn`), and all ten exact complexity recursions (`rec_A_even`, `rec_A_odd`, `rec_B_even`, `rec_B_odd`, `rec_C_even`, `rec_C_odd`, `rec_D_even`, `rec_D_odd`, `rec_A'_even`, `rec_A'_odd`, and `_int` variants).
- [`MainTheorem.lean`](Papers/arxiv_2510_06493/MainTheorem.lean): small-size base counts (`countA_one`, `countB_two`, `countC_two`, `countD_two`, `countD_three`, `countA_three`, `countB_three`, `countC_three`, `countA'_one`, `countA'_two`, `countA'_three`), index-shift lemma (`lemma_ABequalsCD`), coupled recursions (`rec_AB`, `rec_Aprim`), main theorem (`thm_main`, `thm_main_nat`), verification of Tables 1 and 2 (`table1_initial_values`, `table2_initial_values`), the upward-downward connection (`connection_AB_and_Aprim`), and the $m = 4, 3$ stabilization claims of Example 2.3 (`patternSetInSuperTile_eq_patternSet_of_le`, `patternSetInSuperTile_four_four_eq_patternSet`, `patternSetInSuperTile_four_four_eq_five_four`, `patternSet_upFull_four_ncard`, `patternSetInSuperTile_four_three_eq_patternSet`).

## Source Correspondence

| Source Reference (`SierpinskiComplexity.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Eq. `(1)` (`eq:DefOfMu`, lines 62–87) | `substUp`, `substDown` |
| Eq. `(2)` (`eq:DefTnBlock`, lines 141–153) | `sierpinskiSuperTile_block`, `sierpinskiSuperTile_succ_cell` |
| Section 2 (`eq:defOfTypes`, `eq:defOfP`, lines 303–377) | `PatternShape`, `TriPattern`, `extractPattern`, `patternSet` |
| Lemma 2.1 (`lemma:inclusion`, lines 379–382) | `lemma_inclusion`, `patternSetInSuperTile_mono` |
| Lemma 2.2 (`lemma:uniqueplateau`, lines 392–405) | `lemma_uniqueplateau`, `lemma_uniqueplateau_one_of_pos`, `lemma_uniqueplateau_counterexample` |
| Example 2.3 (`ex:patterncount`, lines 421–436) | `patternSet_upFull_two`, `patternSetInSuperTile_three_two_ncard`, `ex_patterncount_counterexample`, `patternSetInSuperTile_four_four_eq_patternSet`, `patternSetInSuperTile_four_four_eq_five_four`, `patternSet_upFull_four_ncard`, `patternSetInSuperTile_four_three_eq_patternSet` |
| Section 3 (`I`, `eq:defofPrc`, `eq:defofPrcExtension`, `eq:PequalsPrc`, lines 473–491) | `phaseIndices`, `phasePatternSet`, `phasePatternSet_add_two_mul_four_mul`, `patternSet_eq_biUnion_phasePatternSet`, `phasePatternSet_eq_extract_substUp` |
| Theorem 3.1 (`tmm:additivity`, `eq:additivity`, lines 495–502) | `additivity_patternCount`, `additivity_upward`, `additivity_downFull`, `additivity_counterexample_{upLower,upAll,downFull}_two` |
| Upward intersection lemmas (`lemma:instersectionEven`–odd `upAll`, lines 696–905) | `inter_upFull_even`, `inter_upFull_odd`, `inter_upTop_even`, `inter_upTop_odd`, `inter_upLower_even`, `inter_upLower_odd`, `inter_upAll_even`, `inter_upAll_odd` |
| Downward intersection lemmas (`lemma:instersectionOddDown`, lines 908–954) | `inter_downFull_even`, `inter_downFull_even_erratum_counterexample`, `inter_downFull_odd` |
| Section 4 (`eq:defofABCD`, `eq:defofAprim`, `eq:recAeven`–`eq:recAprimOdd`, lines 973–1458) | `countA`–`countA'`, `patternCountCut_reflect`, `patternCountCut_rot120`, `rec_A_even`–`rec_A'_odd` |
| Tables 1 & 2 (`table:initialvaluesABCD`, `table:initialvaluesAprim`, lines 1465–1514) | `table1_initial_values`, `table2_initial_values` |
| Lemma 5.1 (`lemma:ABequalsCD`, `eq:ABequalsCD`, lines 1517–1527) | `lemma_ABequalsCD` |
| Coupled recursions (`eq:recAB`, `eq:recAprim`, lines 1551–1569) | `rec_AB`, `rec_Aprim` |
| Theorem 1.1 (`thm:main`, `eq:MainUpwards`, `eq:MainDownwards`, lines 106–119, 1573–1598) | `thm_main`, `thm_main_nat` |
| Closing identity (`eq:ConnectionABandAprim`, lines 1601–1609) | `connection_AB_and_Aprim` |

## Formalization Notes

### Statement Notes and Repairs (`arXiv:2510.06493`)

All observations below refer to the compiled LaTeX source `SierpinskiComplexity.tex` (`arXiv:2510.06493`, Johan Nilsson, *The Pattern Complexity of the Sierpiński Triangle*). Every discrepancy below is a minor Case-1 boundary condition or index swap: explicit counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are proved alongside sharp repaired statements and all downstream proofs.

### 1. Plateau stabilization (`lemma:uniqueplateau`, `SierpinskiComplexity.tex:392–405`)

- **Compiled statement**: Assumes $m \ge 1$ and $n \ge 0$, asserting that if $P(\Delta, T_n, m)$ is nonempty and $P(\Delta, T_n, m) = P(\Delta, T_{n+1}, m)$, then $P(\Delta, T_n, m) = P(\Delta, T_{n+k}, m)$ for all $k \ge 1$, and hence $P(\Delta, T_n, m) = P(\Delta, T, m)$.
- **Discrepancy at $m = 1, n = 0$**: Both $T_0$ (a single filled unit triangle) and $T_1$ (composed of three filled unit triangles and one central unfilled unit triangle—which points downwards, not upwards) contain only the single upward pattern $\Delta_1$ of size $1$. Thus $P(\Delta, T_0, 1) = P(\Delta, T_1, 1) = \{\Delta_1\}$ is nonempty and satisfies the plateau hypothesis, whereas $T_2$ contains an upward unfilled unit triangle (for instance inside its central inverted empty triangle of side length $2$), so $P(\Delta, T_2, 1)$ has cardinality $2$ and $P(\Delta, T_0, 1) \ne P(\Delta, T_2, 1)$. In the source proof (`SierpinskiComplexity.tex:410`), the inductive step at $n = 0, p = 1$ invokes $P(\Delta, T_{n+p-1}, m) = P(\Delta, T_0, 1)$ together with the assumption that every size-$1$ upward pattern in $T_2$ comes from $\mu(b)$ for an upward $b \in P(\Delta, T_1, 1)$, missing that the central downward empty unit triangle of $T_1$ expands under $\mu$ to an inverted size-$2$ empty block containing an upward unfilled unit triangle.
- **Formalized counterexample and repairs**:
  - Counterexample: `Papers.arxiv_2510_06493.lemma_uniqueplateau_counterexample` (`Preliminaries.lean`).
  - Repair for $m \ge 2$ and all $n \ge 0$: `Papers.arxiv_2510_06493.lemma_uniqueplateau` and `lemma_uniqueplateau_eq_patternSet`.
  - Sharp repair for $m = 1$ and $n \ge 1$: `Papers.arxiv_2510_06493.lemma_uniqueplateau_one_of_pos` and `lemma_uniqueplateau_one_of_pos_eq_patternSet`.

### 2. Size-2 super-tile count in Example 2.3 (`ex:patterncount`, `SierpinskiComplexity.tex:427`)

- **Compiled statement**: Writes $P(\Delta, T_3, 2) = P(\Delta, T_4, 2)$ `"with |P(Δ, T₂, 2)| = 8"`, before concluding $P(\Delta, T_3, 2) = P(\Delta, T, 2)$ and noting that all $8$ upward patterns of size $2$ appear in $T_3$.
- **Discrepancy**: $T_2$ has size $4$ and contains only $6$ valid upward size-$2$ extraction positions, realizing only $4$ distinct upward patterns of size $2$ (not $8$). Stabilization at $8$ patterns occurs at $T_3$, matching the surrounding discussion in lines `425` and `431`.
- **Formalized counterexample and repairs**:
  - Counterexample: `Papers.arxiv_2510_06493.ex_patterncount_counterexample` proves `(patternSetInSuperTile .upFull 2 2).ncard = 4 ∧ (patternSetInSuperTile .upFull 2 2).ncard ≠ 8` (`Preliminaries.lean`).
  - Repaired counts: `patternSetInSuperTile_three_two_ncard` (`|P(Δ, T₃, 2)| = 8`) and `patternSet_upFull_two_ncard` (`|P(Δ, T, 2)| = 8`).

### 3. Lower size bound in Theorem 3.1 (`tmm:additivity`, `SierpinskiComplexity.tex:495–502`)

- **Compiled statement**: States that for all $n \ge 2$ and all $\alpha \in \mathcal{A}$,
  $$|P(\alpha, T, n)| = -6 + \sum_{(r,c) \in I} |P_{r,c}(\alpha, T, n)|.$$
- **Discrepancy at $n = 2$**: For $n = 2$, the formula fails for three of the five shapes because boundary-edge patterns collapse or agree with other boundary patterns (decreasing the inclusion–exclusion overlap below $6$):
  - For $\alpha = \Delta_{\mathrm{lower}}$ (`upLower`), $|P(\Delta_{\mathrm{lower}}, T, 2)| = 2$, whereas the phase counts are $2, 2, 2, 1$, giving $-6 + 7 = 1 \ne 2$.
  - For $\alpha = \Delta_{\mathrm{all}}$ (`upAll`), $|P(\Delta_{\mathrm{all}}, T, 2)| = 1$, whereas every phase set has size $1$, giving $-6 + 4 = -2 \ne 1$.
  - For $\alpha = \nabla$ (`downFull`), $|P(\nabla, T, 2)| = 2$, whereas the phase counts are $1, 2, 2, 2$, giving $-6 + 7 = 1 \ne 2$.
- **Formalized counterexamples and repairs**:
  - Counterexamples (`IntersectionsDown.lean`): `additivity_counterexample_upLower_two`, `additivity_counterexample_upAll_two`, and `additivity_counterexample_downFull_two`.
  - Repaired statements (`IntersectionsUp.lean`, `IntersectionsDown.lean`, `Recursions.lean`): `additivity_patternCount` and `additivity_patternCount_int` prove the equality for all $\alpha \in \mathcal{A}$ when $n \ge 3$, and also at $n = 2$ when $\alpha \in \{\Delta, \Delta_{\mathrm{top}}\}$ (`additivity_upward`). Since Section 4 applies additivity only at sizes $2n \ge 4$ and $2n+1 \ge 3$, all ten recursions and Theorem 1.1 remain unaffected.

### 4. Swapped intersections in even downward lemma (`SierpinskiComplexity.tex:908–929`)

- **Compiled statement**: For $n \ge 2$, lines `917–921` state
  $$P_{0,0}(\nabla, T, 2n) \cap P_{2,2}(\nabla, T, 2n) = \{\nabla_{2n}, \text{topEdge}_{2n}\}, \qquad P_{1,0}(\nabla, T, 2n) \cap P_{1,2}(\nabla, T, 2n) = \{\nabla_{2n}\}.$$
- **Discrepancy**: Those two intersections are swapped. A size-$2n$ downward subpattern in phase $(0,0)$ has even-indexed top row (modulo $2$) and cannot have filled cells along its top edge (every $(0, j)$ with odd $j$ has $R \equiv 0 \pmod 2$ and $(C + j)/2$ odd in $P_{0,0}$ or column $2 \pmod 4$ forcing zero in $T$), whereas `downTopEdgePattern (2 * n)` occurs in both $P_{1,0}(\nabla, T, 2n)$ and $P_{1,2}(\nabla, T, 2n)$ via odd rows $R \equiv 1 \pmod 2$. Notice that the total count of $3$ nontrivial pairwise intersections ($K_3 \sqcup K_1$ on $\{P_{1,0}, P_{1,2}, P_{2,2}\}$ with $P_{0,0}$ overlapping each only in $\nabla_{2n}$, rather than a star centered at $P_{2,2}$) is unchanged, so `additivity_downFull` still holds.
- **Formalized counterexamples and repairs**:
  - Counterexamples (`IntersectionsDown.lean`): `inter_downFull_even_erratum_counterexample` (all $n \ge 1$) and `inter_downFull_even_erratum_counterexample_two` ($n = 2$, $m = 4$) prove `downTopEdgePattern (2 * n) ∉ P_{0,0} ∩ P_{2,2}`, `downTopEdgePattern (2 * n) ∈ P_{1,0} ∩ P_{1,2}`, and `downTopEdgePattern (2 * n) ≠ unfilledPattern .downFull (2 * n)`.
  - Repairs (`IntersectionsDown.lean`): `phasePatternSet_00_inter_22_downFull_even`, `phasePatternSet_10_inter_12_downFull_even`, and `inter_downFull_even`.

### Note on generality in odd downward results

- In `SierpinskiComplexity.tex:934`, `lemma:instersectionOddDown` states $n \ge 2$, and Section 4 states the odd recursions for $n \ge 2$ (using the $n = 1$ values directly from Table 1/Table 2). Both `inter_downFull_odd` and the five odd recursions (`rec_A_odd`, `rec_B_odd`, `rec_C_odd`, `rec_D_odd`, `rec_A'_odd`) hold for all $n \ge 1$ and are formalized at that generality.
