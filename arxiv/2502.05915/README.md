# Constant sensitivity on the CDAWGs (`arXiv:2502.05915`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Rikuya Hamai, Hiroto Fujimaru, and Shunsuke Inenaga,
*Constant sensitivity on the CDAWGs* (`arXiv:2502.05915`), proving that a single-character edit
(insertion, deletion, or substitution) increases the number of edges $\mathsf{e}(T)$ of the
compact directed acyclic word graph ($\mathsf{CDAWG}(T)$) to at most $8\mathsf{e}(T) + 4$,
yielding $O(1)$ worst-case multiplicative sensitivity.

All definitions, lemmas, and theorems are formalized unconditionally in
`namespace Papers.arxiv_2502_05915` with zero `sorry`s, reusing
`Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit` (via
`CslibFrontier.Algorithms.Lean.EditDistance.Basic`) for unit-cost Levenshtein edit distance and
`CslibFrontier.Foundations.Data.List.Extract` for substring extraction algebra.

## Source & Attribution

- **Title**: *Constant sensitivity on the CDAWGs*
- **Author(s)**: Rikuya Hamai, Hiroto Fujimaru, Shunsuke Inenaga
- **Copyright**: Copyright © 2025 Rikuya Hamai, Hiroto Fujimaru, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05915 (`arXiv:2502.05915v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2502_05915.lean`: top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2502_05915/Defs.lean`: substrings (`occPositions`, `substrFinset`), left/right
  character extensions (`leftExtFinset`, `rightExtFinset`), CDAWG out-degree (`outDeg`) and edge
  count (`cdawgSize`), left/right/bi-maximal substrings (`IsLeftMaximal`, `IsRightMaximal`,
  `IsMaximalSubstring`, `maxSubstrFinset`), and left/right representations (`lexp`, `rexp`),
  including commutativity (`lexp_rexp_eq_rexp_lexp`) and non-self-repetition
  (`not_two_occ_in_lexp_rexp`).
- `Papers/arxiv_2502_05915/Edits.lean`: single-character edits (`SingleEdit`), exact equivalence
  with `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit` (`editDist_unit_eq_zero_iff`,
  `editDist_unit_eq_one_iff`), paper and cut-based crossing occurrences (`paperCrossOccs`,
  `rightCutOccs`, `leftCutOccs`), Types (i)–(v) (`CrossingType`, `classifyCrossingType`), and the
  disjoint partition of maximal repeats (`newN1`, `newN2`, `newN3A`, `newN3B`, `existingQ1`,
  `existingQ2`, `cdawgSize_tgt_eq_sum_three_parts`).
- `Papers/arxiv_2502_05915/Periodicity.lean`: non-crossing preservation lemmas and unified
  3-occurrence Euclidean periodicity bounds (`right_ext_eq_of_three_occ_le_add_one`,
  `left_ext_eq_of_three_occ_le_add_one`, `rightExtsOf_card_le_two`, `outDeg_tgt_le_add_two`).
- `Papers/arxiv_2502_05915/SectionFour.lean`: Section 4 (Lemmas 1–6, `lemma_exist1`–`lemma_dt1`),
  establishing $\sum_{x \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}} \mathsf{d}_{T'}(x) \le
  3\mathsf{e}(T) + 2$.
- `Papers/arxiv_2502_05915/SectionFive.lean`: Section 5 (Lemmas 7–12, `lemma_exist2`–`lemma_dt2`),
  establishing $\sum_{x \in \mathsf{N}_2 \cup \mathsf{Q}} \mathsf{d}_{T'}(x) \le
  3\mathsf{e}(T) + 2$.
- `Papers/arxiv_2502_05915/SectionSix.lean`: Section 6 (Lemmas 13–15, `lemma_J_inj`–`lemma_dt3`),
  establishing $\sum_{x \in \mathsf{N}_{3\mathrm{B}}} \mathsf{d}_{T'}(x) \le 2\mathsf{e}(T)$.
- `Papers/arxiv_2502_05915/Main.lean`: Section 2 sensitivity definitions (`editBall`, `msIns`,
  `msDel`, `msSub`, `minCdawgSize`) and Theorem 1 (`cdawgSize_tgt_le`,
  `cdawgSize_le_of_editDist_eq_one`, `theorem_cdawg_sensitivity_pointwise`,
  `theorem_cdawg_sensitivity`, `theorem_cdawg_sensitivity_const`).
- `Papers/arxiv_2502_05915/Examples.lean`: verification of Figure 1 (`fig:cdawg`), complete
  verification and counterexample for Example 1 (`ex:mr`), non-degenerate joint witnesses, and
  machine-checked counterexamples for the literal insertion/substitution formulas documented below.

## Statement-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2502_05915`. Line references are to
`main.tex` (`arXiv:2502.05915`).

| Paper Item | Source (`main.tex`) | Lean Declaration(s) |
| --- | --- | --- |
| Preliminaries (§2) | L200–291 | `occPositions`, `substrFinset`, `IsLeftMaximal`, `IsRightMaximal`, `IsMaximalSubstring`, `outDeg`, `cdawgSize`, `lexp`, `rexp` (`Defs.lean`); `editBall`, `msIns`, `msDel`, `msSub` (`Main.lean`) |
| Figure 1 (`fig:cdawg`) | L286–291 | `fig1String`, `fig1_maxSubstrFinset`, `fig1_cdawgSize` (`Examples.lean`) |
| Theorem 1 (`theo:CDAWG_sensitivity`) | L305–311 | `cdawgSize_tgt_le`, `cdawgSize_le_of_editDist_eq_one`, `theorem_cdawg_sensitivity_pointwise`, `theorem_cdawg_sensitivity`, `theorem_cdawg_sensitivity_const` (`Main.lean`) |
| Definition 1 (Crossing occurrences) | L367–418 | `paperCrossOccs`, `rightCutOccs`, `leftCutOccs` (`Edits.lean`) |
| Definition 2 (Types (i)–(v)) | L446–471 | `CrossingType`, `isLeftMaxOn`, `isRightMaxOn`, `classifyCrossingType` (`Edits.lean`) |
| Definition 3 (`def:new_maximal_repeats`) | L494–529 | `newMaxRepeats`, `newN1`, `newN2`, `newN3`, `newN3A`, `newN3B` (`Edits.lean`) |
| Definition 4 (`def:existing_maximal_repeats`) | L538–553 | `existingMaxRepeats`, `existingQ1`, `existingQ2` (`Edits.lean`) |
| Example 1 (`ex:mr`) | L557–566 | `example1Edit`, `example1_dabcab_mem_Q1`, `example1_abcabc_mem_N1`, `example1_abcabcab_mem_N3A`, `example1_cabcabcdabcab_mem_N3B`, `example1_abcab_mem_Q2`, `example1_bcabc_not_mem_Q2` (`Examples.lean`) |
| Lemma 1 (`lem:exist1`) | L603–605 | `lemma_exist1` (`SectionFour.lean`) |
| Lemma 2 (`lem:sp123`) | L633–638 | `lemma_sp123` (`SectionFour.lean`) |
| Lemma 3 (`lem:sp45`) | L672–679 | `lemma_sp45` (`SectionFour.lean`) |
| Definition 5 (`def:U_x`) | L716–719 | `chosenSuffixU`, `mapU` (`SectionFour.lean`) |
| Lemma 4 (`lem:U_x`) | L757–759 | `lemma_U_mem` (`SectionFour.lean`) |
| Lemma 5 (`lem:U_xU_y`) | L804–806 | `lemma_U_inj` (`SectionFour.lean`) |
| Lemma 6 (`lem:dt1`) | L846–849 | `lemma_dt1` (`SectionFour.lean`) |
| Lemma 7 (`lem:exist2`) | L874–876 | `lemma_exist2` (`SectionFive.lean`) |
| Lemma 8 (`lem:sp124`) | L882–885 | `lemma_sp124` (`SectionFive.lean`) |
| Lemma 9 (`lem:sp35`) | L908–914 | `lemma_sp35` (`SectionFive.lean`) |
| Definition 6 (`def:H_x_I_x`) | L963–973 | `mapH`, `mapI` (`SectionFive.lean`) |
| Lemma 10 (`lem:H_x_I_x`) | L1001–1004 | `lemma_H_mem`, `lemma_I_mem` (`SectionFive.lean`) |
| Lemma 11 (`lem:H_xH_y`) | L1019–1024 | `lemma_H_ne_I`, `lemma_HI_pairwise_ne` (`SectionFive.lean`) |
| Lemma 12 (`lem:dt2`) | L1032–1035 | `lemma_dt2` (`SectionFive.lean`) |
| Definition 7 ($J_x$) | L1215–1217 | `middleJ`, `middleJ_props` (`SectionSix.lean`) |
| Lemma 13 (`lem:J_xJ_y`) | L1240–1242 | `lemma_J_inj` (`SectionSix.lean`) |
| Definition 8 (`def:K_x`) | L1277–1279 | `mapK`, `mapK_eq_rexp_lexp` (`SectionSix.lean`) |
| Lemma 14 (`lem:K_xK_y`) | L1289–1291 | `lemma_K_mem`, `lemma_K_ne_src`, `lemma_K_inj` (`SectionSix.lean`) |
| Lemma 15 (`lem:dt3`) | L1302–1305 | `lemma_dt3` (`SectionSix.lean`) |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2502.05915`), we
identified and resolved five technical discrepancies in intermediate formulas and statements.
Every discrepancy is witnessed by a compiling public theorem in `Examples.lean`, and all main
bounds of the paper (`lem:dt1`, `lem:dt2`, `lem:dt3`, and `theo:CDAWG_sensitivity`) hold
unconditionally across all three edit operations (insertion, deletion, and substitution).

1. **Boundary formulas for $P_{x_G}$ and $S_{x_G}$ under insertion and substitution
   (`main.tex`, lines 394–404, 721, 758, 979, 1001):**
   On deletions (lines 407–416), $P_{x_G} = T'[j'..i-1]$ and $S_{x_G} = T'[i..k']$ exclude the
   deleted position and lie strictly within $T$. On insertions and substitutions (lines 394–404),
   however, the stated formulas $P_{x_G} = T'[j'..i]$ (when touching $i$ from the left or
   containing $i$) and $S_{x_G} = T'[i..k']$ (when containing $i$ or touching $i$ from the right)
   include the edited character $T'[i]$:
   - `Papers.arxiv_2502_05915.counterexample_literal_U_not_max`: for $T = \mathrm{012}$ with
     `1` inserted at position 0 ($T' = \mathrm{1012}$) and $x = \mathrm{1} \in \mathsf{N}_{3\mathrm{A}}$
     (Type (i), $x_L = 0$), literal $S_{x_L} = \mathrm{1}$ gives
     $\mathsf{lexp}_T(S_{x_L}) = \mathrm{01} \notin \mathsf{M}(T)$, refuting the literal
     statement of Lemma 4 (`lem:U_x`, line 758).
   - `Papers.arxiv_2502_05915.counterexample_literal_S_not_substr`: for $T = \mathrm{0101}$ with
     `2` inserted at position 1 ($T' = \mathrm{02101}$) and $x = \mathrm{1} \in \mathsf{N}_1$
     ($x_L = 2$ touching the edit from the right), literal $S_{x_L} = \mathrm{21}$ is not a
     substring of $T$, refuting line 721.
   - `Papers.arxiv_2502_05915.counterexample_literal_P_not_substr`: for $T = \mathrm{0}$ with
     `0` inserted at position 1 ($T' = \mathrm{00}$) and $x = \mathrm{0} \in \mathsf{Q}_1$
     ($x_L = 0$ touching the edit from the left), literal $P_{x_L} = \mathrm{00}$ is not a
     substring of $T$, refuting line 979.
   - `Papers.arxiv_2502_05915.counterexample_literal_H_not_max`: for $T = \mathrm{010012}$ with
     substitution at position 4 (`1 ↦ 0`, $T' = \mathrm{010002}$) and $x = \mathrm{0} \in \mathsf{Q}_1$
     (crossing occurrences $\{3, 4\}$, Type (iii), with no longer string in
     $\mathsf{N}_2 \cup \mathsf{Q}_1$ sharing $P_{x_L}$), literal
     $P_{x_L} = \mathrm{00} \in \mathsf{Substr}(T)$ gives
     $\mathsf{rexp}_T(P_{x_L}) = \mathrm{0012} \notin \mathsf{M}(T)$, refuting the literal
     statement of Lemma 10 (`lem:H_x_I_x`, line 1001).

   *Repair formalized:* In `SectionFour.lean` we define suffixes relative to the right boundary of
   the edit (`E.rightCut`, i.e. $T'[i+1..k']$ on insertions/substitutions and $T'[i..k']$ on
   deletions) over `rightCutOccs E x`, and in `SectionFive.lean` we define prefixes relative to
   the left boundary (`E.leftCut`, i.e. $T'[j'..i-1]$ for all three edit types) over
   `leftCutOccs E x`. Both coincide verbatim with lines 407–416 on deletions, stay inside
   $E.\mathrm{right} \subseteq T$ and $E.\mathrm{left} \subseteq T$ respectively, and make
   Lemmas 1–12 hold unconditionally for all insertions, deletions, and substitutions. In
   `SectionSix.lean` (`N₃B`), $x_L < x_R$ excludes boundary-touching extremes, so $J_x$ matches
   lines 394–416 and 1215–1217 directly.

2. **Empty string $\varepsilon \in \mathsf{Q}_1$ (`main.tex`, line 368 vs. line 548):**
   Definition 1 (line 368) restricts crossing occurrences to non-empty substrings, whereas
   $\varepsilon$ belongs to $\mathsf{Q}_1$ whenever a single edit introduces a new alphabet symbol
   (`Papers.arxiv_2502_05915.counterexample_empty_in_Q1`, for $T = \mathrm{0} \mapsto T' = \mathrm{10}$).
   Our `leftCutOccs` definition handles $\varepsilon \in \mathsf{Q}_1$ uniformly alongside all
   non-empty strings, so `lemma_dt2` accounts for $\mathsf{d}_{T'}(\varepsilon)$ without
   special cases.

3. **Domain typo in Lemma 11 (`lem:H_xH_y`, `main.tex`, line 1020):**
   The statement writes $x, y \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$ instead of
   $\mathsf{N}_2 \cup \mathsf{Q}_1$ (where $H$ and $I$ are defined in Definition 6, lines
   963–976; the two domains are disjoint by
   `Papers.arxiv_2502_05915.disjoint_newN1_union_newN3A_newN2_union_Q`). Furthermore, the proof
   of Lemma 12 (`lem:dt2`, lines 1095 and 1151) also requires $H(x) \ne I(x)$ for a single
   $x \in \mathsf{N}_2 \cup \mathsf{Q}_1$ when both are defined. We prove both on the intended
   domain $\mathsf{N}_2 \cup \mathsf{Q}_1$ in `SectionFive.lean` (`lemma_H_ne_I` and
   `lemma_HI_pairwise_ne`).

4. **Membership claim $\mathrm{bcabc} \in \mathsf{Q}_2$ in Example 1 (`ex:mr`, `main.tex`, line 564):**
   For $T = \mathrm{cabcabcdabca}\mathbf{d}\mathrm{bcabcdabcabdcabcabcabdabcab}$ with $T[13] = \mathbf{d}$
   deleted, every occurrence of $\mathrm{bcabc}$ in $T'$ is preceded solely by $\mathrm{a}$, so
   $\mathrm{bcabc} \notin \mathsf{LeftM}(T')$ and hence $\mathrm{bcabc} \notin \mathsf{Q}_2$
   (`Papers.arxiv_2502_05915.example1_bcabc_not_mem_Q2`). The other four memberships stated in
   Example 1 are verified (`example1_dabcab_mem_Q1`, `example1_abcabc_mem_N1`,
   `example1_abcabcab_mem_N3A`, `example1_cabcabcdabcab_mem_N3B`), and $\mathrm{abcab} \in \mathsf{Q}_2$
   provides a valid nonempty witness (`example1_abcab_mem_Q2`).

5. **Quantification in Theorem 1 (`theo:CDAWG_sensitivity`, `main.tex`, lines 305–311):**
   The theorem statement fixes a string $T$ of length $n$ while bounding the worst-case
   quantities $\mathsf{MS}_{\mathrm{Ins}/\mathrm{Del}/\mathrm{Sub}}(\mathsf{e}, n)$ by
   $(8\mathsf{e}+4)/\mathsf{e}$ with $\mathsf{e} = \mathsf{e}(T)$ (noting also that
   $\mathsf{e}(\varepsilon) = 0$ when $n = 0$). In `Main.lean` we formalize the underlying exact
   edge-count inequality $\mathsf{e}(T') \le 8\mathsf{e}(T) + 4$ for all $n \ge 0$
   (`cdawgSize_le_of_editDist_eq_one`), the pointwise ratio bound for every nonempty $T$
   (`theorem_cdawg_sensitivity_pointwise`), the worst-case bound in terms of
   `minCdawgSize α n` ($\min_{T \in \Sigma^n} \mathsf{e}(T) \ge 1$) for $n \ge 1$
   (`theorem_cdawg_sensitivity`), and the uniform $O(1)$ upper bound `12` for $n \ge 1$
   (`theorem_cdawg_sensitivity_const`).
