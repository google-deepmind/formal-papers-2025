# Hexagonal Picture Scanning Automata (`arXiv:2508.07779v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Deepalakshmi D and Lisa Mathew, *Hexagonal Picture Scanning Automata* (`arXiv:2508.07779v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Hexagonal Picture Scanning Automata*
- **Author(s)**: Deepalakshmi D, Lisa Mathew
- **Copyright**: Copyright © 2025 Deepalakshmi D, Lisa Mathew (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07779 (`arXiv:2508.07779v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, operations, automata models, and all 27 numbered statements (12 theorems, 1 lemma, and 14 corollaries) from `arXiv:2508.07779v1` (`main.tex`) under `namespace Papers.arxiv_2508_07779`:

- [`HexPicture.lean`](Papers/arxiv_2508_07779/HexPicture.lean): Non-empty hexagonal pictures `HexPicture` ($\Sigma^{++H}$) indexed by 3-axis grid coordinates `HexCell l m n`, the empty-extended set `HexPictureWithEmpty` ($\Sigma^{**H}$), bordered hexagonal pictures `HexPicture.bordered` ($\widehat{p}$ of size $(l+1, m+1, n+1)$), and the left `MulAction` of `Mathlib`'s `DihedralGroup 6` ($I, R_1, \dots, R_5, r_0, \dots, r_5$) on pictures, languages (`applyLang`), and language families (`applyFamily`).
- [`Scanning.lean`](Papers/arxiv_2508_07779/Scanning.lean): All twelve geometric scanning modes `ScanDir` ($D$ and $D'$), the axis partition `dirSetD1`, `dirSetD2`, `dirSetD3` ($D_1, D_2, D_3$), the direction-to-symmetry bijection `dirOp` ($f_d$), direct geometric line extraction along all three hexagonal lattice axes, complete duplicate-free coverage of every cell, and geometric scan equivariance under `dirOp`.
- [`Automata.lean`](Papers/arxiv_2508_07779/Automata.lean): General Hexagonal Boustrophedon Finite Automata (`GHBFA`), determinism (`GHBFA.IsDeterministic` / GHBDFA), and General Hexagonal Returning Finite Automata (`GHRFA`), equipped with erasing-configuration transition semantics ($\vdash_M$, $\vdash^*_M$), proved equivalent to `Mathlib.Computability.NFA` acceptance on boustrophedon and returning scan words; polarity-preserving subset determinization (Theorem 3); even-block reversal proving `L(HBFA) = L(HRFA)` (Theorem 4); and all-block / whole-word reversal constructions for $r_0$ and $R_3$ closure.
- [`Equivalences.lean`](Papers/arxiv_2508_07779/Equivalences.lean): Theorems 1, 2 (and deterministic counterpart), 5, 6, Lemma 1, Corollaries 1–14, Theorems 7–12, pairwise distinctness of the three axis families over every nonempty alphabet (`three_axis_families_pairwise_ne`), concrete Figure 1 witnesses (`figure1_and_automaton_witness`), and compiling counterexamples for the formalization notes below.

## Formalization Notes

All statements below refer to the source preprint (`arXiv:2508.07779v1`, `main.tex`). Where a statement required a sharp repair, both the compiling counterexample to the literal formulation and the repaired theorem (along with all downstream results) are proved unconditionally under standard Lean axioms.

1. **Composition order in Tables 1 and 2 (`main.tex` lines 222–287)**:
   Section 3 defines $R_n$ as clockwise rotation by $n\pi/3$ and $r_n$ as reflection across the line at angle $n\pi/6$, which match the direction correspondence $f_d$ (`main.tex` lines 455–501) and Theorems 1 and 5 under standard right-to-left function composition $(g \circ h)(P) = g(h(P))$ (corresponding directly to `DihedralGroup 6` multiplication `g * h`). Table 1 (`main.tex` lines 224–257) and Table 2 (`main.tex` lines 258–287) tabulate the left-to-right (diagrammatic) composition `opSeq g h := h * g` ("first apply `g`, then apply `h`"): for example, under standard composition `opR1 * opr0 = opr5 ≠ opr1`, whereas `opSeq opR1 opr0 = opr1` (verified in `table1_std_comp_discrepancy` and geometrically on a `(1, 1, 2)` picture in `table1_action_discrepancy`). Both the standard-composition normal forms (`op_normal_forms_std`) and the Table 2 left-to-right normal forms (`table2_normal_forms_seq`) are proved in `HexPicture.lean`.

2. **Inverse rotation in Theorems 2 and 6 (`main.tex` lines 554–603 and 717–755)**:
   Theorem 1 (`main.tex` lines 514–552) and Theorem 5 (`main.tex` lines 688–715) establish $L_{d_0} = f_d(L_d)$, which invert to $L_d = f_d^{-1}(L_{d_0})$. For the four non-involutive rotations ($R_1^{-1} = R_5$, $R_2^{-1} = R_4$, $R_4^{-1} = R_2$, $R_5^{-1} = R_1$), the literal lists in Theorems 2 and 6 apply $f_d$ rather than $f_d^{-1}$ (and substitute Table 2's left-to-right reflection normal forms). Combining Theorem 1 with the literal $R_1$ clause of Theorem 2 would imply $L_{d_{\mathrm{HBFA}}} = R_2(L_{d_{\mathrm{HBFA}}})$, which is false over every nonempty alphabet (proved using the deterministic 4-state automaton `evenFirstSideGHBFA` and the `(1, 1, 2)` / `(1, 2, 1)` picture pair in `ghbfaFamily_dHBFA_ne_smul_opR1`, `ghbfaFamily_dHBFA_ne_smul_opR2`, `theorem_2_literal_counterexample`, and `theorem_6_literal_counterexample`). The repaired characterizations `theorem_2`, `theorem_2_det`, and `theorem_6` state $L_d = f_d^{-1}(L_{d_0})$ in standard composition normal form over $\{R_1, r_1\}$, from which all Section 5 theorems (Theorems 7–12 and Corollaries 1–14) follow.

3. **Undefined label `$D_v$` in Corollary 2 (`main.tex` line 785)**:
   Corollary 2 states $L_d(\mathrm{GHRFA}) = r_3(L_d(\mathrm{GHRFA}))$ for $d \in D_v$, where $D_v$ is not defined earlier in the text. From context (vertical directions between Corollaries 1 and 3), $D_v$ denotes $D_1$ (`dirSetD1`), for which `corollary_2` holds, whereas $r_3$-invariance fails on $D_2$ and $D_3$ over every nonempty alphabet (`corollary_2_counterexample_D2`, `corollary_2_counterexample_D3`).

4. **Domain split of `$D_M$` in Corollaries 7 and 8 (`main.tex` lines 852–857)**:
   Corollaries 7 and 8 state $L_d(\mathrm{GHRFA}) = r_2(L_d(\mathrm{GHRFA}))$ and $L_d(\mathrm{GHRFA}) = r_4(L_d(\mathrm{GHRFA}))$ for $d \in D_M$, where $D_M$ is not defined in the text, and the subsequent proofs cite Corollary 7 for both Corollary 9 ($D_2$) and Corollary 11 ($D_3$) and Corollary 8 for both Corollary 10 ($D_2$) and Corollary 12 ($D_3$). Over every nonempty alphabet, $r_2$ preserves $L_d(\mathrm{GHRFA})$ precisely for $d \in D_2$ and fails on $D_3$ and $D_1$ (`corollary_7`, `corollary_7_counterexample_D3`, `corollary_7_counterexample_D1`), while $r_4$ preserves $L_d(\mathrm{GHRFA})$ precisely for $d \in D_3$ and fails on $D_2$ and $D_1$ (`corollary_8`, `corollary_8_counterexample_D2`, `corollary_8_counterexample_D1`). The complementary reflection symmetries needed for Corollaries 10 and 11 are $r_5$ on $D_2$ (`ghrfaFamily_eq_opr5_of_mem_D2`) and $r_1$ on $D_3$ (`ghrfaFamily_eq_opr1_of_mem_D3`), yielding exact proofs of Corollaries 9–12 and Theorems 9–12.

## Main Results Index

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2508_07779.*`) | Notes |
| :--- | :--- | :--- |
| Table 1 & Table 2 (L224–287) | `op_normal_forms_std`, `table2_normal_forms_seq`, `table1_std_comp_discrepancy` | Standard vs. left-to-right composition |
| Direction reduction (L504) | `GHBFA.mem_language_iff_withDir_dHBFA`, `GHRFA.mem_language_iff_withDir_dHRFA` | Proved from geometric equivariance |
| Theorem 1 (L514–552) | `theorem_1`, `ghbfaFamily_dHBFA_eq_smul_dirOp` | All 11 non-standard directions |
| Theorem 2 (L554–603) | `theorem_2`, `theorem_2_det`, `theorem_2_literal_counterexample` | Repaired with `f_d⁻¹` + counterexample |
| Theorem 3 (L604–609) | `theorem_3` | Polarity-preserving subset construction |
| Theorem 4 (L670–687) | `theorem_4` | Both inclusions via even-block reversal |
| Theorem 5 (L688–715) | `theorem_5`, `ghrfaFamily_dHRFA_eq_smul_dirOp` | All 11 non-standard directions |
| Theorem 6 (L717–755) | `theorem_6`, `theorem_6_literal_counterexample` | Repaired with `f_d⁻¹` + counterexample |
| Lemma 1 (L757–770) | `lemma_1` | All-block reversal on `D_1` |
| Corollary 1 (L772–782) | `corollary_1` | Pairs in `D_1` via `r_0` |
| Corollary 2 (L784–786) | `corollary_2`, `corollary_2_counterexample_D2`, `corollary_2_counterexample_D3` | On `D_1` (printed `$D_v$`) |
| Corollary 3 (L787–797) | `corollary_3` | Pairs in `D_1` via `r_3` |
| Corollary 4 (L799–801) | `corollary_4` | `r_0`-invariance of `L_{d_{HBFA}}(GHBFA)` |
| Corollary 5 (L803–805) | `corollary_5` | `r_3`-invariance of `L_{d_{HBFA}}(GHBFA)` |
| Corollary 6 (L807–809) | `corollary_6` | `R_3`-invariance of `L_{d_{HBFA}}(GHBFA)` |
| Theorem 7 (L810–836) | `theorem_7` | Equality of all 4 `D_1` GHBFA families |
| Theorem 8 (L837–850) | `theorem_8` | Equality of `L_{d_{HBFA}}(GHBFA)` and `D_1` GHRFA families |
| Corollary 7 (L852–854) | `corollary_7`, `corollary_7_counterexample_D3` | Repaired to exact domain `D_2` |
| Corollary 8 (L855–857) | `corollary_8`, `corollary_8_counterexample_D2` | Repaired to exact domain `D_3` |
| Corollary 9 (L859–869) | `corollary_9` | Pairs in `D_2` via `r_2` |
| Corollary 10 (L871–881) | `corollary_10` | Pairs in `D_2` via `r_5` |
| Theorem 9 (L882–914) | `theorem_9` | Equality of `r_1(L_0)` and all 4 `D_2` GHBFA families |
| Theorem 10 (L915–930) | `theorem_10` | Equality of `r_1(L_0)` and all 4 `D_2` GHRFA families |
| Corollary 11 (L932–942) | `corollary_11` | Pairs in `D_3` via `r_1` |
| Corollary 12 (L944–954) | `corollary_12` | Pairs in `D_3` via `r_4` |
| Theorem 11 (L955–987) | `theorem_11` | Equality of `r_5(L_0)` and all 4 `D_3` GHBFA families |
| Theorem 12 (L988–1002) | `theorem_12` | Equality of `r_5(L_0)` and all 4 `D_3` GHRFA families |
| Corollary 13 (L1003–1010) | `corollary_13` | `L(GHBFA)` as union of three GHRFA families |
| Corollary 14 (L1012–1013) | `corollary_14` | Closure of `L(GHBFA)` under all `DihedralGroup 6` ops (incl. `H`) |
