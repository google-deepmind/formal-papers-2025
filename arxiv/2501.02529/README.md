# Prime Multiple Missing Graphs (`arXiv:2501.02529v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shamik Ghosh, *Prime Multiple Missing Graphs* (`arXiv:2501.02529v3`),
covering every definition, lemma, proposition, theorem, example, and table of
`PMMG_ArXive_new250825.tex` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record seven minor statement, threshold, and table discrepancies, together with one
conjecture domain convention, identified while formalizing Shamik Ghosh, *Prime Multiple Missing
Graphs* (`arXiv:2501.02529v3`, TeX source `PMMG_ArXive_new250825.tex`). Every discrepancy entry
includes a compiling Lean 4 counterexample on the paper's actual graph definitions together with the
sharp amended theorem.

---

### 1. Exact diameter threshold for `G(5, n)` (`n = 6, 7` vs. `n ≥ 8`)

- **Source location**: `arXiv:2501.02529v3` (`PMMG_ArXive_new250825.tex`, Section 5, proof of Theorem 5.4).
- **Note**: The proof of Theorem 5.4 remarks that *"the diameter is exactly `3` for `n ≥ 6` as `(10, 4, 2, 20)` is one of the shortest path between `10` and `20`"*. For `n = 6` and `n = 7`, the maximum vertex is `2n ∈ {12, 14}`, so `20` is not a vertex of `G(5, n)`, and since `G(5, 6) ≅ K_{3, 3}` and `G(5, 7) ≅ K_{3, 4}` (Theorem 5.2) are complete bipartite graphs with both parts of size `≥ 3`, their diameter is `2` rather than `3`. The exact diameter `3` holds for all `n ≥ 8` (witnessed by `16` and `14`, whose half-sum `(16 + 14) / 2 = 15 = 3 * 5` removes the edge `{16, 14}`).
- **Lean counterexamples**: `Papers.arxiv_2501_02529.ediam_primeMultipleMissingGraph_five_six` and `Papers.arxiv_2501_02529.ediam_primeMultipleMissingGraph_five_seven` (`PrimeFive.lean`), proving `(primeMultipleMissingGraph 5 6).ediam = 2` and `(primeMultipleMissingGraph 5 7).ediam = 2`.
- **Formalized statement**: `Papers.arxiv_2501_02529.ediam_primeMultipleMissingGraph_five_eq_three` (`PrimeFive.lean`), proving `(primeMultipleMissingGraph 5 n).ediam = 3` for all `n ≥ 8`.

---

### 2. Lower bound `n ≥ 16` for the initial `P_{10}` path in `G(3, 5, n)` (Theorem 6.1)

- **Source location**: `arXiv:2501.02529v3` (`PMMG_ArXive_new250825.tex`, Section 6, Theorem 6.1 and its proof).
- **Note**: Theorem 6.1 states for all `n > 12` that `G(3, 5, n)` has a path component isomorphic to `P_{10}` (identified in the proof as `P_0 = (32, 26, 20, 14, 8, 2, 4, 10, 16, 22)`). Because `32 ∈ V(G(3, 5, n))` requires `2n ≥ 32`, i.e., `n ≥ 16`, for `n ∈ {13, 14, 15}` the vertex `32` is absent, `V_3` has at most `10` vertices (`9` when `n = 13`, `10` when `n = 14, 15`, where `{28}` forms a separate singleton component because `(22 + 28) / 2 = 25` is a multiple of `5`), and no connected component of `V_3` has `10` vertices (`V_3` at `n = 13` is isomorphic to `P_9`).
- **Lean counterexamples**: `Papers.arxiv_2501_02529.g35_v3_no_p10_component_of_le_15` (`Inter35Structure.lean`), proving that for `n ≤ 15` no connected component of `(g35Graph n).induce (g35V3 n)` is isomorphic to `pathGraph 10`, and `Papers.arxiv_2501_02529.g35_induce_v3_iso_pathGraph_nine` (`Inter35Structure.lean`), proving `(g35Graph 13).induce (g35V3 13) ≃g pathGraph 9`.
- **Formalized statement**: `Papers.arxiv_2501_02529.g35_v3_component_classification` (`Inter35Structure.lean`), proving that for `n ≥ 16` the initial component `P_0` is isomorphic to `P_{10}`, and for `n ≥ 26` strip components of size `5` are isomorphic to `P_5`.

---

### 3. Exception `x + y = 10` in Table 3

- **Source location**: `arXiv:2501.02529v3` (`PMMG_ArXive_new250825.tex`, Section 6, Table 3).
- **Note**: Table 3 lists the neighbors of `x ∈ V_1 ∪ V_2` in `P_0` with the caveat *"with the possible exception when `|x - y| = 10`"*. For `x = 6 ∈ V_2` (`6 ≡ 6 (mod 10)`) and `y = 4 ∈ P_0`, we have `|6 - 4| = 2 ≠ 10`, yet `(6 + 4) / 2 = 5` is a trivial multiple of `5` (and not a multiple of `3`), so `6` and `4` are adjacent even though `4` is not listed in the `(V_2, i ∈ {4, 6})` row `{32, 20, 8}` (`x + y = 10` is a second small-sum exception alongside `|x - y| = 10`).
- **Lean counterexample**: `Papers.arxiv_2501_02529.g35_v2_p0_six_adj_four` (`Inter35Diameter.lean`), proving `(g35Graph n).Adj ⟨6, ...⟩ ⟨4, ...⟩` for all `n ≥ 3`.
- **Formalized statement**: `Papers.arxiv_2501_02529.g35V2_p0_adj_iff` (`Inter35Diameter.lean`), characterizing `(g35Graph n).Adj x y` for `x ∈ g35V2 n` and `y ∈ g35InitialPathSet n` with both the `|x - y| = 10` and `x + y = 10` exceptions.

---

### 4. Closing vertex `10` instead of `2` in the `n = 4` cycle of Appendix Table 6

- **Source location**: `arXiv:2501.02529v3` (`PMMG_ArXive_new250825.tex`, Appendix, Table 6, `n = 4` row).
- **Note**: The `n = 4` row of Table 6 prints `(2, 4, 6, 8, 10)`. Because `V(G(5, 4)) = {2, 4, 6, 8}`, the entry `10` lies outside `G(5, 4)` and does not close the cycle back to `2`; replacing `10` with `2` gives the valid Hamiltonian cycle `(2, 4, 6, 8, 2)`.
- **Lean counterexample**: `Papers.arxiv_2501_02529.not_valid_printed_table6_g5_four` (`PrimeFive.lean`), proving `(10 : ℕ) ∉ evenVertexSet 4 ∧ checkClosedHamCyclePmmg 5 4 [2, 4, 6, 8, 10] = false`.
- **Formalized statement**: `Papers.arxiv_2501_02529.checkClosedHamCyclePmmg_table6ClosedCycleG5` (`PrimeFive.lean`), verifying `[2, 4, 6, 8, 2]` at `n = 4` together with all remaining cycles `6 ≤ n ≤ 38` of Table 6.

---

### 5. Non-edge `(56, 54)` in the `n = 28` Hamiltonian cycle of Appendix Table 7

- **Source location**: `arXiv:2501.02529v3` (`PMMG_ArXive_new250825.tex`, Appendix, Table 7, `n = 28` row).
- **Note**: The cycle listed for `n = 28` contains the consecutive pair `(..., 56, 54, ...)`. However, `(56 + 54) / 2 = 55 = 5 * 11` is a non-trivial multiple of `5`, so `56` and `54` are not adjacent in `G(3, 5, 28)`. Swapping `30` and `54` produces a valid Hamiltonian cycle `(4, 10, 12, 14, 20, 6, 16, 22, 36, 26, 32, 54, 28, 18, 40, 34, 24, 38, 44, 50, 48, 46, 52, 42, 56, 30, 8, 2, 4)`.
- **Lean counterexample**: `Papers.arxiv_2501_02529.not_adj_g35_56_54` (`Inter35Hamiltonian.lean`), proving `¬ (g35Graph 28).Adj ⟨56, by decide⟩ ⟨54, by decide⟩`.
- **Formalized statement**: `Papers.arxiv_2501_02529.isHamiltonian_primeMultipleMissingGraph_three_inf_five` (`Inter35Hamiltonian.lean`), verified via `checkHamCycle35 28` on the repaired cycle.

---

### 6. Non-edge `(20, 30)` in the `n = 30` Hamiltonian cycle of Appendix Table 7

- **Source location**: `arXiv:2501.02529v3` (`PMMG_ArXive_new250825.tex`, Appendix, Table 7, `n = 30` row).
- **Note**: The cycle listed for `n = 30` begins `(4, 10, 12, 14, 20, 30, 16, ...)`. However, `(20 + 30) / 2 = 25 = 5 * 5` is a non-trivial multiple of `5`, so `20` and `30` are not adjacent in `G(3, 5, 30)`. Swapping `30` and `42` yields a valid Hamiltonian cycle `(4, 10, 12, 14, 20, 42, 16, 22, 36, 26, 32, 54, 28, 18, 40, 34, 24, 38, 44, 50, 56, 30, 52, 46, 48, 58, 60, 2, 8, 6, 4)`.
- **Lean counterexample**: `Papers.arxiv_2501_02529.not_adj_g35_20_30` (`Inter35Hamiltonian.lean`), proving `¬ (g35Graph 30).Adj ⟨20, by decide⟩ ⟨30, by decide⟩`.
- **Formalized statement**: `Papers.arxiv_2501_02529.isHamiltonian_primeMultipleMissingGraph_three_inf_five` (`Inter35Hamiltonian.lean`), verified via `checkHamCycle35 30` on the repaired cycle.

---

### 7. Typographical duplication of `18` instead of `6` in the `P_2` decomposition of `C_{48}`

- **Source location**: `arXiv:2501.02529v3` (`PMMG_ArXive_new250825.tex`, Section 6, proof of Theorem 6.3, `C_{48}` / `C_{78}` example, and Appendix Table 8).
- **Note**: In the display of `C_{48}` in the proof of Theorem 6.3 and in Appendix Table 8, the `14`-th vertex of `C_{48}` is `6`, while `18` appears in `P_4 = (2, 8, 18, 4)`. When decomposing `C_{48} = (P_1, P_2, P_3, P_4)` and computing `P_3'` for `C_{78}`, `P_2` is printed with `18` in place of `6` (duplicating `18` and omitting `6 ∈ V(G(3, 5, 48))`). Replacing that `18` in `P_2` with `6` restores consistency with `C_{48}`, Appendix Table 8, and the period-`30` extension property (`checkExtendable35` for `m = 48`).
- **Lean counterexample**: `Papers.arxiv_2501_02529.not_valid_printed_p2_c48_c78` (`Inter35Hamiltonian.lean`), proving `(6 : ℕ) ∈ evenVertexSet 48 ∧ 6 ∉ printedSplitC48 ∧ ¬ printedSplitC48.Nodup ∧ checkHamCycle35 48 printedSplitC48 = false ∧ checkExtendable35 48 ... printedExtP2B48 ... = false ∧ checkHamCycle35 78 printedExtC78 = false`.
- **Formalized statement**: `Papers.arxiv_2501_02529.isHamiltonian_primeMultipleMissingGraph_three_inf_five` (`Inter35Hamiltonian.lean`), verified via `checkExtendable35` on the corrected `P_2` block (`extP2B`) with `6` in position `11`.

---

### 8. Connectedness threshold `7 ≤ n` for `finiteGoldbachGraph` in Conjecture 7.1

- **Source location**: `arXiv:2501.02529v3` (`PMMG_ArXive_new250825.tex`, Section 7, Conjecture 7.1).
- **Note**: For `1 ≤ n ≤ 6`, the finite Goldbach graph `G_n` (`finiteGoldbachGraph n`, on `{0, 2, ..., 2n}` with odd primes `< 2n`) is disconnected (for example, `0` and `2` have no common odd-prime adjacency when `n ≤ 6`), so `FiniteGoldbachDiamBoundedConjecture` in `Defs.lean` quantifies over `7 ≤ n`, whereas `NearGoldbachDiamBoundedConjecture` quantifies over `1 ≤ n` for `nearGoldbachGraph n`.

## Source & Attribution

- **Title**: *Prime Multiple Missing Graphs*
- **Author(s)**: Shamik Ghosh
- **Copyright**: Copyright © 2025 Shamik Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02529v3 (`arXiv:2501.02529v3`, TeX source `PMMG_ArXive_new250825.tex`); DOI: https://doi.org/10.1007/978-3-031-92602-0_11; Prime multiple missing graphs, Arai, K.(eds) Intelligent Computing. CompCom 2025. Lecture Notes in Networks and Systems, vol 1423. Springer.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

For an odd prime `p` and a positive integer `n`, the **prime multiple missing graph** `G(p, n)` has
vertex set `{2, 4, ..., 2n}`, where two distinct even integers `a` and `b` are adjacent if and only
if neither `(a + b) / 2` nor `|a - b| / 2` is a non-trivial multiple of `p` (a multiple `k * p` with
`k ≥ 2`). Equivalently, `G(p, n)` is the spanning subgraph of the odd-even graph `OE(n)` obtained by
deleting every edge `{a, b}` for which `(a + b) / 2` or `|a - b| / 2` is a non-trivial multiple of
`p`.

All structural theorems, biadjacency matrix block decompositions, diameter bounds and exact
diameter thresholds, girth and induced cycle classifications, and Hamiltonicity / Hamiltonian path
theorems in `arXiv:2501.02529v3` (`PMMG_ArXive_new250825.tex`) are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with adjusted
formulations and counterexamples for seven minor discrepancies in the preprint (detailed in
`## Formalization Notes`). The two open diameter boundedness questions posed in Section 7
(Conjecture 7.1) for the finite Goldbach graph `G_n` (with connectedness threshold `7 ≤ n`, since
`G_n` is disconnected for `1 ≤ n ≤ 6`) and near Goldbach graph `G(n)` (for `1 ≤ n`) are formalized
as named `Prop` definitions (`FiniteGoldbachDiamBoundedConjecture` and
`NearGoldbachDiamBoundedConjecture`).

## Section-to-Module Map

| Source Location (`PMMG_ArXive_new250825.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 1–2, 3, 7 (Definitions 2.1, 2.5, Remark 2.2, Example 2.3, Propositions 2.4, 2.6, Definition 3.2, Conjecture 7.1) | [`Defs.lean`](Papers/arxiv_2501_02529/Defs.lean) | `oddEvenGraph`, `primeMultipleMissingGraph`, `isBipartiteWith_primeMultipleMissingGraph`, `primeMultipleMissingGraphInducedEmb`, `pmmgInter`, `finiteGoldbachGraph`, `nearGoldbachGraph`, `nearGoldbachGraph_eq_pmmgInter`, `biadjMatrix`, `IsPathMatrix`, `ex318Path`, `FiniteGoldbachDiamBoundedConjecture`, `NearGoldbachDiamBoundedConjecture` |
| Section 3 (Theorem 3.1, Table 1, Theorem 3.3: block structure, small `n ≤ 5`, `2 × 2` biadjacency matrix of `G(3, n)`) | [`PrimeThreeStructure.lean`](Papers/arxiv_2501_02529/PrimeThreeStructure.lean) | `g3V1`, `g3V2`, `g3V3`, `structure_primeMultipleMissingGraph_three`, `g3_one_iso_completeGraph` – `g3_five_cycle_plus_pendant`, `biadjMatrix_primeMultipleMissingGraph_three`, `table1MatrixG318`, `table1_biadjMatrix_g3_18` |
| Section 4, Appendix Table 5 (Theorem 4.1, Proposition 4.2, Lemmas 4.3–4.4, Proposition 4.5, Theorem 4.6, Table 5: diameter, girth, cycles, Hamiltonicity of `G(3, n)`, closed-cycle checker) | [`PrimeThreeProperties.lean`](Papers/arxiv_2501_02529/PrimeThreeProperties.lean) | `connected_primeMultipleMissingGraph_three`, `ediam_primeMultipleMissingGraph_three_le`, `diam_primeMultipleMissingGraph_three_le`, `egirth_primeMultipleMissingGraph_three`, `girth_primeMultipleMissingGraph_three`, `exists_four_cycle_mem_support_primeMultipleMissingGraph_three`, `hasInducedCycle_six_primeMultipleMissingGraph_three`, `not_hasInducedCycle_primeMultipleMissingGraph_three_of_six_lt`, `isHamiltonian_primeMultipleMissingGraph_three`, `hasHamiltonianPath_primeMultipleMissingGraph_three`, `checkClosedHamCyclePmmg`, `isHamiltonian_of_checkClosedHamCyclePmmg_eq_true`, `table5ClosedCycleG3`, `checkClosedHamCyclePmmg_table5ClosedCycleG3` |
| Section 5, Table 2, Appendix Table 6 (Example 5.1, Theorems 5.2–5.5, Table 2, Table 6: structure, `3 × 3` biadjacency matrix, diameter threshold, Hamiltonicity of `G(5, n)`) | [`PrimeFive.lean`](Papers/arxiv_2501_02529/PrimeFive.lean) | `g5A`–`g5F`, `ex530_pmmgOddSet_eq`, `g5_structure_of_ten_le`, `g5_one_iso_completeGraph` – `g5_nine_eq_completeBipartite_sdiff_two_disjoint_edges`, `g5_biadjMatrix_block_form`, `table2MatrixG530`, `table2_biadjMatrix_g5_30`, `ediam_primeMultipleMissingGraph_five_eq_three`, `isHamiltonian_primeMultipleMissingGraph_five`, `hasHamiltonianPath_primeMultipleMissingGraph_five`, `not_valid_printed_table6_g5_four`, `table6ClosedCycleG5`, `checkClosedHamCyclePmmg_table6ClosedCycleG5` |
| Section 6 (Theorem 6.1: strip decomposition of `G(3, 5, n) = G(3, n) ⊓ G(5, n)`) | [`Inter35Structure.lean`](Papers/arxiv_2501_02529/Inter35Structure.lean) | `g35Graph`, `g35V1`–`g35V32`, `g35InitialPathSet`, `g35StripSet`, `g35_v3_component_classification`, `g35_v3_no_p10_component_of_le_15`, `g35_induce_v3_iso_pathGraph_nine` |
| Section 6 (Table 3, Theorem 6.2: adjacency table, connectedness, and diameter of `G(3, 5, n)`) | [`Inter35Diameter.lean`](Papers/arxiv_2501_02529/Inter35Diameter.lean) | `g35V1_p0_adj_iff`, `g35V2_p0_adj_iff`, `g35V1_strip_adj_iff`, `g35V2_strip_adj_iff`, `g35_v2_p0_six_adj_four`, `connected_g35Graph`, `ediam_g35Graph_le_four`, `diam_g35Graph_le_four`, `ediam_g35Graph_thirteen`, `ediam_g35Graph_eq_four` |
| Section 6, Table 4, Appendix Tables 7–8 (Theorem 6.3, Table 4, Tables 7–8: Hamiltonicity of `G(3, 5, n)`) | [`Inter35Hamiltonian.lean`](Papers/arxiv_2501_02529/Inter35Hamiltonian.lean) | `checkHamCycle35`, `isHamiltonian_of_checkHamCycle35_eq_true`, `iterBlock`, `extendedCycle`, `checkExtendable35`, `isHamiltonian_of_checkExtendable35`, `not_adj_g35_56_54`, `not_adj_g35_20_30`, `not_valid_printed_p2_c48_c78`, `isHamiltonian_primeMultipleMissingGraph_three_inf_five`, `hasHamiltonianPath_primeMultipleMissingGraph_three_inf_five` |
| Section 7 (Block partition and `2n ≤ 3p` regime for general `G(p, n)`) | [`GeneralPrimeStructure.lean`](Papers/arxiv_2501_02529/GeneralPrimeStructure.lean) | `twoPartPartitions`, `eta_eq_card_twoPartPartitions`, `pmmgIndepSet`, `pmmgSpecialPathSet`, `pmmg_block_partition`, `induce_pmmgSpecialPathSet_iso_pathGraph`, `primeMultipleMissingGraph_eq_completeBipartiteEvenGraph` |
| Section 7 (Universal connectedness, diameter `≤ 3`, and Hamiltonicity for all odd primes `p`) | [`GeneralPrimeProperties.lean`](Papers/arxiv_2501_02529/GeneralPrimeProperties.lean) | `ediam_primeMultipleMissingGraph_le_three`, `connected_primeMultipleMissingGraph`, `diam_primeMultipleMissingGraph_le_three`, `isHamiltonian_primeMultipleMissingGraph`, `hasHamiltonianPath_primeMultipleMissingGraph` |
| Reusable bipartite Dirac/Ore Hamiltonicity criterion | [`BipartiteHamiltonian.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/BipartiteHamiltonian.lean) | `SimpleGraph.isHamiltonian_of_bipartite_ore_ncard`, `SimpleGraph.isHamiltonian_of_bipartite_dirac_ncard`, `SimpleGraph.not_isHamiltonian_bipartite_sharpness` |
| Barrel export | [`../arxiv_2501_02529.lean`](Papers/arxiv_2501_02529/) | Re-exports all paper modules under `namespace Papers.arxiv_2501_02529` |
