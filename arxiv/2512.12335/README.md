# Formalization of `arXiv:2512.12335v2` — Hulls of Free Linear Codes over a Non-Unital Ring

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hulls of Free Linear Codes over a Non-Unital Ring*
- **Author(s)**: Anup Kushwaha, Om Prakash
- **Copyright**: Copyright © 2025 Anup Kushwaha, Om Prakash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12335 (`arXiv:2512.12335v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory provides a complete, self-contained Lean 4 formalization (`namespace Papers.arxiv_2512_12335`) of Anup Kushwaha and Om Prakash, *Hulls of Free Linear Codes over a Non-Unital Ring* (`arXiv:2512.12335v2`), covering Sections 1–4 and all 117 entries across Tables 2–11 (`2 ≤ n ≤ 8`).

Every theorem, lemma, proposition, corollary, construction, example, table entry, permutation-inequivalence classification, and erratum refutation/repair is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `megatheorem`s.

## Mathematical Architecture & Module Map

### Supporting `PaperLib` Foundations

General, paper-independent foundations over Fine's non-unital ring $E = \{0, \kappa, \tau, \zeta\}$ (order $4$, noncommutative without identity) and linear codes over $E$ live in:

- [`PaperLib/InformationTheory/Coding/NonUnitalCode/FineRing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/NonUnitalCode/FineRing.lean) — definition of `InformationTheory.Coding.FineRingE`, residue/torsion projections, $\kappa$-embeddings, and ring-operation identities.
- [`PaperLib/InformationTheory/Coding/NonUnitalCode/Duality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/NonUnitalCode/Duality.lean) — `InformationTheory.Coding.FineRingECode`, `residueCode`/`torsionCode`, freeness, rank, left/right/two-sided Euclidean duals (`leftDual`, `rightDual`, `dual`), parity-check matrices, and permutation equivalence.

### Paper Modules (`Papers.arxiv_2512_12335`)

- [`Papers/arxiv-2512.12335.lean`](Papers/arxiv_2512_12335/) — root export barrel importing all 12 submodules.
- [`Hulls.lean`](Papers/arxiv_2512_12335/Hulls.lean) — Section 2: `leftHull`, `rightHull`, `hull`, `hullRank`, ideal structure (`fineRingE_leftIdeal_eq`), `thm1b`, dual freeness (`leftDual_isFree`, `dual_isFree_iff`, and counterexample/repair for `rightDual`), `thm2_hull_res_tor`, `cor1_hull_sub_and_free_eq`, `thm4e_dual_involution`, `hull_dual_invariance`, `thm3a_free_hulls`, `example_rightHull_not_free`, `leftHull_eq_hull_of_isFree`, `thm1a_hull_generatorMatrix`, and `thm3_hullRank_eq_hullDim`.
- [`BuildUp.lean`](Papers/arxiv_2512_12335/BuildUp.lean) — Section 3: matrix hull-dimension formula (`hullDim_eq_finrank_sub_rank_mul_transpose`, corresponding to Proposition `Thm4`) and Build-Up Constructions I–IV (`constructionI_*`–`constructionIV_*`), plus literal counterexample and repair for Construction III.
- [`Examples.lean`](Papers/arxiv_2512_12335/Examples.lean) — Section 3: full verification of worked Examples 1–4 (`example1_constructionI`–`example4_constructionIV`).
- [`Classification.lean`](Papers/arxiv_2512_12335/Classification.lean) — Section 4: `thm5_isPermutationEquivalent_iff_residueCode`, `thm6_free_dotProduct_and_dual`, `hullRank_eq_of_isPermutationEquivalent`, `IsOptimalHullCode`, binary reduction (`isOptimalHullCode_iff_binary`, `isOptimalHullCode_of_binary_optimal`), and matrix-equivalence verification tools.
- [`BinaryBounds.lean`](Papers/arxiv_2512_12335/BinaryBounds.lean) & [`OptimalBounds.lean`](Papers/arxiv_2512_12335/OptimalBounds.lean) — analytical binary linear code distance upper bounds (Griesmer bound, self-orthogonal Griesmer sharpening, odd/even length dimension and codimension bounds, parity-check column injectivity, and exceptional codimension-3 and doubly-even bounds) covering all `50` optimal parameter triples `(n, k, l)` for `2 ≤ n ≤ 8`.
- [`TableHelpers.lean`](Papers/arxiv_2512_12335/TableHelpers.lean) — systematic generator matrix `sysGen`, verified bitmask/weight-spectrum bridges, `codeInvariant`, `hasAnalyticalDistBound`, `tableEntrySpec_sysGen`, `tableEntrySpec_of_bitmasks`, and `pairwise_not_isPermutationEquivalent_of_zip`.
- [`TablesL1Part1.lean`](Papers/arxiv_2512_12335/TablesL1Part1.lean) — Tables 2–3 (`#1..#27`): all $l_1$-optimal codes of lengths $2 \le n \le 6$, pairwise inequivalence theorems, and refutation/repair for Table 2 entry `#4`.
- [`TablesL1Part2.lean`](Papers/arxiv_2512_12335/TablesL1Part2.lean) — Tables 3–5 (`#28..#48`): all $l_1$-optimal codes of length $7$ and length $8$ (ranks $1..4$), pairwise inequivalence theorems, permutation-equivalence proof and replacement for `#32/#33`, and refutation/repair for `#48`.
- [`TablesL1Part3.lean`](Papers/arxiv_2512_12335/TablesL1Part3.lean) — Tables 5–8a (`#49..#78`): all $l_1$-optimal codes of length $8$ (ranks $5..7$), pairwise inequivalence theorems for `(8, 5, 1)` (`20` classes) and `(8, 6, 1)` (`9` classes), permutation-equivalence proof and replacement for `#53/#61`, and refutations/repairs for `#77` and `#78`.
- [`TablesL2.lean`](Papers/arxiv_2512_12335/TablesL2.lean) — Tables 8–9a (`#79..#107`): all $l_2$-optimal codes (`4 ≤ n ≤ 8`), all `8` multi-entry pairwise inequivalence theorems, and refutations/repairs for `#92` and `#107`.
- [`TablesL3L4.lean`](Papers/arxiv_2512_12335/TablesL3L4.lean) — Tables 10, 10a, and 11 (`#108..#117`): all $l_3$- and $l_4$-optimal codes (`6 ≤ n ≤ 8`) and pairwise inequivalence theorems for `(8, 3, 3)` and `(8, 5, 3)`.

## Formalization Notes

Minor local discrepancies observed in `arXiv:2512.12335v2` (boundary/typographical omissions in Section 2, repeated-row notation in Construction III and index typo in Example 4 in Section 3, and 8 generator-matrix / duplicate-class transcriptions across Tables 2–9a in Section 4) are documented alongside verified standard-Lean-axiom counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

This note documents minor mathematical and typographical discrepancies identified during the Lean 4 formalization of Anup Kushwaha and Om Prakash, *Hulls of Free Linear Codes over a Non-Unital Ring* (`Hulls_of_free_linear_codes_over_a_non-unital_ring.tex`, `arXiv:2512.12335v2`). Every counterexample, refutation, and repair below is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

### Section 2: Definitions and Dual Freeness

### 1. Generating-set union vs. additive closure (`Hulls_of_free_linear_codes_over_a_non-unital_ring.tex:172-174`)
- **Source statement**: Defines a generating set $X = \{x_1, \ldots, x_k\} \subset C$ by the condition $\langle X \rangle_E \cup \langle X \rangle_{\mathbb{F}_2} = C$.
- **Discrepancy**: For general subsets $X \subset E^n$, the union $\langle X \rangle_E \cup \langle X \rangle_{\mathbb{F}_2}$ need not be closed under addition, and therefore does not coincide with the $E$-linear span $\langle X \rangle_E + \langle X \rangle_{\mathbb{F}_2}$.
- **Verified counterexample & repair** ([`Hulls.lean`](Papers/arxiv_2512_12335/Hulls.lean)):
  - `Papers.arxiv_2512_12335.generatingSet_union_not_closed_counterexample` and `Papers.arxiv_2512_12335.generatingSet_union_literal_false`: over $E^2$, $X = \{(\kappa, 0), (0, \zeta)\}$ has $(\tau, 0) \in \langle X \rangle_E$ and $(0, \zeta) \in \langle X \rangle_{\mathbb{F}_2}$, yet $(\tau, \zeta) \notin \langle X \rangle_E \cup \langle X \rangle_{\mathbb{F}_2}$.
  - `Papers.arxiv_2512_12335.generatingSet_union_eq_span_of_kappa_mul`: proves that equality holds whenever every $x \in X$ satisfies $\kappa x = x$ (in particular, for every row of a free generator matrix $\kappa G$).

### 2. Unconditional non-freeness of $C^{\perp_R}$ (`Hulls_of_free_linear_codes_over_a_non-unital_ring.tex:210-212`)
- **Source statement**: *"If $C$ is an $E$-linear code, then $C^{\perp_L}$ is always free but $C^{\perp_R}$ is never free."*
- **Discrepancy**: When $C = \{0\}$ ($\bot$), $(C^{\perp_R})_{\mathrm{Res}} = (C_{\mathrm{Tor}})^\perp = \mathbb{F}_2^n = (C^{\perp_R})_{\mathrm{Tor}}$, so $\{0\}^{\perp_R} = E^n$ is free.
- **Verified counterexample & repair** ([`Hulls.lean`](Papers/arxiv_2512_12335/Hulls.lean)):
  - `Papers.arxiv_2512_12335.rightDual_isFree_bot_counterexample` and `Papers.arxiv_2512_12335.rightDual_never_free_literal_false`: constructs the explicit `C = ⊥` counterexample over $E^2$.
  - `Papers.arxiv_2512_12335.rightDual_isFree_bot` and `Papers.arxiv_2512_12335.rightDual_not_isFree_of_ne_bot`: proves the sharp condition $C \neq \bot \implies \neg (C^{\perp_R}).\mathrm{IsFree}$.

---

### Section 3: Construction III and Example 4

### 3. Repeated $\kappa v_1$ column in Construction III (`Hulls_of_free_linear_codes_over_a_non-unital_ring.tex:831-836`, `867-872`)
- **Source statement**: In the displayed matrices $G'$ and $G_1$ of Construction III, the leftmost column below the horizontal rule prints $\kappa v_1$ ($v_1$) in every row $1 \le i \le k$, rather than $\kappa v_i$ ($v_i$).
- **Discrepancy**: Whenever $v_1 = 0$ while some $v_i = 1$, repeating $\kappa v_1 = 0$ breaks both the hull-rank range $\{l, l+1, l+2\}$ in part (a) and the parity-check claim for $H'$ in part (b). Note that Example 3 in the same section (`L969-L976`) already uses row-varying entries $\kappa v_i$.
- **Verified counterexample & repair** ([`BuildUp.lean`](Papers/arxiv_2512_12335/BuildUp.lean)):
  - `Papers.arxiv_2512_12335.constructionIII_literal_counterexample`: for a free $[5, 2]$-code with $l = 2$ and $u = (0, 1, 0, 0, 1)$ ($v_1 = 0, v_2 = 1$), the literal repeated-$v_1$ construction yields hull rank $1 \notin \{2, 3, 4\}$ and fails parity-check duality with $H'$.
  - `Papers.arxiv_2512_12335.constructionIII_isFree_rank_hullRank` and `Papers.arxiv_2512_12335.constructionIII_isParityCheckMatrix`: prove parts (a) and (b) using the corrected column $\kappa v_i$.

### 4. Stray subscript $v_6$ in Example 4 (`Hulls_of_free_linear_codes_over_a_non-unital_ring.tex:1085`)
- **Source statement**: Writes $v_1 = v_3 = v_4 = v_5 = v_6 = 1, v_2 = 0$ for a $5 \times 10$ generator matrix $G$ ($k = 5$).
- **Discrepancy**: $G$ has only $k = 5$ rows, so $v_6$ is extraneous; the displayed $G'$ (`L1090-L1095`) uses $(v_1, v_2, v_3, v_4, v_5) = (1, 0, 1, 1, 1)$, verified in `Papers.arxiv_2512_12335.example4_constructionIV` ([`Examples.lean`](Papers/arxiv_2512_12335/Examples.lean)).

---

### Section 4: Optimal Classification Tables (Tables 2–9a)

Eight entries across Tables 2–9a contain matrix-entry transcriptions or duplicate equivalence-class representatives relative to their stated $[n, k, d]$ parameters, hull rank $l_i$, or pairwise permutation-inequivalence requirement:

1. **Table 2, entry 4 (`Tab2`, `L1184`, claimed $[4, 1, 4]$, $l = 1$)** ([`TablesL1Part1.lean`](Papers/arxiv_2512_12335/TablesL1Part1.lean)):
   - Literal matrix $(\kappa\ \kappa\ \kappa)$ has length $3$ (generating a $[3, 1, 3]$ code with hull rank $0$), refuted by `Papers.arxiv_2512_12335.tab2_4_lit_refuted`.
   - Repaired to $(\kappa\ \kappa\ \kappa\ \kappa)$ (`tab2_4Code`, proved optimal in `tab2_4_spec`).

2. **Table 3, entries 12 and 13 (`Tab3`, `L1362` and `L1369`, both $[7, 4, 2]$, $l = 1$)** ([`TablesL1Part2.lean`](Papers/arxiv_2512_12335/TablesL1Part2.lean)):
   - Both literal matrices generate $l_1$-optimal $[7, 4, 2]$ codes (`tab3_12_spec`, `tab3_13_spec`), but are permutation-equivalent via coordinate permutation $(0\;2\;3)(4\;6)$, proved in `Papers.arxiv_2512_12335.tab3_12_isPermutationEquivalent_tab3_13`.
   - Replaced entry 13 by the distinct sixth equivalence class `tab3_13RepCode` (tail row `3` changed from `(0, 1, 0)` to `(1, 1, 0)`, proved optimal in `tab3_13Rep_spec` and inequivalent to the other 5 classes in `l1_n7_k4_pairwise_inequiv`).

3. **Table 5, entry 5 (`Tab5`, `L1521`, claimed $[8, 4, 3]$, $l = 1$)** ([`TablesL1Part2.lean`](Papers/arxiv_2512_12335/TablesL1Part2.lean)):
   - Literal tail matrix has identical rows `1` and `3` equal to `(1, 0, 0, 1)`, yielding minimum distance $2$ rather than $3$, refuted by `Papers.arxiv_2512_12335.tab5_5_lit_refuted`.
   - Repaired by changing tail row `3` (1-indexed) to `(1, 0, 1, 1)` (`tab5_5Code`, proved optimal in `tab5_5_spec`).

4. **Table 5, entry 10 and Table 6, entry 7 (`Tab5`, `L1559` and `Tab6`, `L1649`, both $[8, 5, 2]$, $l = 1$)** ([`TablesL1Part3.lean`](Papers/arxiv_2512_12335/TablesL1Part3.lean)):
   - Both literal matrices generate $l_1$-optimal $[8, 5, 2]$ codes (`tab5_10_spec`, `tab6_7_spec`), but are permutation-equivalent via the 3-cycle $(0\;2\;1)$, proved in `Papers.arxiv_2512_12335.tab5_10_isPermutationEquivalent_tab6_7`.
   - Replaced Table 6 entry 7 by the distinct twentieth equivalence class `tab6_7RepCode` (tail rows `(1,1,1; 0,1,0; 0,1,0; 1,0,0; 1,0,0)`, proved optimal in `tab6_7Rep_spec` and pairwise inequivalent to the other 19 classes in `l1_fin8_rank5_pairwise_inequiv`).

5. **Table 8a, entry 6 (`Tab8a`, `L1826`, claimed $[8, 6, 1]$, $l = 1$)** ([`TablesL1Part3.lean`](Papers/arxiv_2512_12335/TablesL1Part3.lean)):
   - Literal tail matrix generates a $[8, 6, 1]$ code with hull rank $2 \neq 1$, refuted by `Papers.arxiv_2512_12335.tab8a_6_lit_refuted`.
   - Repaired by changing tail row `5` (1-indexed) from `(0, 1)` to `(0, 0)` (`tab8a_6Code`, proved optimal in `tab8a_6_spec` and pairwise inequivalent in `l1_fin8_rank6_pairwise_inequiv`).

6. **Table 8a, entry 7 (`Tab8a`, `L1836`, claimed $[8, 7, 2]$, $l = 1$)** ([`TablesL1Part3.lean`](Papers/arxiv_2512_12335/TablesL1Part3.lean)):
   - Prints $\kappa I_6$ beside $7$ rows of $\kappa$ instead of $\kappa I_7$; interpreted as a $7$-row matrix with $I_6$ over a zero row in columns $1..6$ it yields a $[7, 7, 1]$ code of hull rank $0$, refuted by `Papers.arxiv_2512_12335.tab8a_7_lit_refuted`.
   - Repaired to $[\kappa I_7 \mid (\kappa, \ldots, \kappa)^T]$ (`tab8a_7Code`, proved optimal in `tab8a_7_spec`).

7. **Table 8, entry 14 (`Tab8`, `L1939`, claimed $[7, 4, 2]$, $l = 2$)** ([`TablesL2.lean`](Papers/arxiv_2512_12335/TablesL2.lean)):
   - Literal tail matrix has second row `(0, 0, 0)` (total row weight $1$), giving $[7, 4, 1]$ with hull rank $1 \neq 2$, refuted by `Papers.arxiv_2512_12335.tab8_14_lit_refuted`.
   - Repaired by changing tail row `2` (1-indexed) from `(0, 0, 0)` to `(1, 0, 0)` (`tab8_14Code`, proved optimal in `tab8_14_spec` and pairwise inequivalent to the other 4 `[7, 4, 2]` $l_2$ classes in `l2_n7_k4_pairwise_inequiv`).

8. **Table 9a, entry 2 (`Tab9a`, `L2083`, claimed $[8, 6, 2]$, $l = 2$)** ([`TablesL2.lean`](Papers/arxiv_2512_12335/TablesL2.lean)):
   - Literal tail matrix generates an LCD $[8, 6, 2]$ code with hull rank $0 \neq 2$, refuted by `Papers.arxiv_2512_12335.tab9a_2_lit_refuted`.
   - Repaired by changing tail row `2` (1-indexed) from `(1, 1)` to `(1, 0)` (`tab9a_2Code`, proved optimal in `tab9a_2_spec` and pairwise inequivalent in `l2_n8_k6_pairwise_inequiv`).
