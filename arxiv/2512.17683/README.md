# Upper Bounds for Sequence Saturation (`arXiv:2512.17683`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shihan Kanungo, *Upper Bounds for Sequence Saturation*
([`arXiv:2512.17683`](https://arxiv.org/abs/2512.17683)).

## Formalization Notes

All items below concern compiled claims in Shihan Kanungo, *Upper Bounds for Sequence Saturation* (`arXiv:2512.17683`, `kanungo-paper.tex`). Every discrepancy is accompanied by a verified counterexample and an adjusted formulation compiled under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Nonemptiness guard in `\label{thm: infinite sequences}` (L736)

- **Printed claim (`kanungo-paper.tex`, L736–738)**: *"Let $u$ be a strongly irreducible sequence on $r$ letters that contains each of its letters more than once. Then there exists a doubly infinite sequence on the alphabet $\{a_1,\dots,a_{r-1}\}\cup \mathbb{Z}$ that is $u$-saturated."*
- **Note**: For the empty sequence $u = []$ ($r = 0$), both strong irreducibility and the repeated-letter condition hold vacuously, yet every doubly infinite sequence contains `[]` as a subsequence and therefore no doubly infinite sequence over any alphabet can be `[]`-saturated.
- **Verified counterexamples**: `Papers.arxiv_2512_17683.not_exists_isSeqSaturatedBi_nil` and `Papers.arxiv_2512_17683.not_exists_isSeqSaturatedBi_nil_canonical_alphabet` (`Papers/arxiv_2512_17683/ErrataCounterexamples.lean`).
- **Formalization**: Add the hypothesis $u \ne []$ ($r \ge 1$), formalized in `Papers.arxiv_2512_17683.exists_isSeqSaturatedBi_of_stronglyIrreducible` (`Papers/arxiv_2512_17683/InfiniteSaturation.lean`).

### 2. Boundary-letter restriction in the finite block remark (L761–771)

- **Printed claim (`kanungo-paper.tex`, L761–766)**: For the finite sequence $t[1]t[2]\dots t[n]$, *"inserting a letter between $t[k]$ and $t[n-k]$ necessarily violates either $r$-sparsity or $u$-avoidance, where $k$ is a constant depending only on $u$."*
- **Note**: The claim fails if the inserted letter belongs to a boundary block outside $t[k]\dots t[n-k]$ rather than to $\{a_1,\dots,a_{r-1}\}$ or an interior block. Specifically, for the strongly irreducible pattern $u = aabba$ (`[0, 0, 1, 1, 0]`, $r = 2$, every letter appearing at least twice, maximal period $p = 1$), inserting the first block's integer letter (`Sum.inr ⟨0, _⟩`) anywhere between $t[k]$ and $t[N - k]$ for $k \ge 2$ preserves $2$-sparsity and still avoids $u$ (because only one $a$ precedes the first `0` at index `1`, whereas `aabba` requires two occurrences of `a` before the first `0`).
- **Verified counterexamples**: `Papers.arxiv_2512_17683.remark_finiteInfSeqBlock_unqualified_false` (valid for every constant $k$) and `Papers.arxiv_2512_17683.remark_finiteInfSeqBlock_aabba_counterexample` (`Papers/arxiv_2512_17683/FiniteBlockErrata.lean`).
- **Formalization**: Restrict the inserted letter to `Sum.inl c` or an interior block letter `Sum.inr m` with `margin ≤ m < N - margin`, proved in `Papers.arxiv_2512_17683.finiteInfSeqBlock_interior_saturated` (`Papers/arxiv_2512_17683/FiniteBlockAnalogue.lean`).

### 3. Missing factor `2` in `\label{eqn: length of s_3}` (L827)

- **Printed claim (`kanungo-paper.tex`, L827)**: $|s[n]| = (|u| - 1 + f_2(u) + \min(f_0(u), f_1(u)))n + O(1)$, omitting the coefficient `2` on $f_2(u)$ that appears in the proof and adjacent formulas (L819, L823, L863, L888).
- **Note**: For $u = abccab$ (`[0, 1, 2, 2, 0, 1]`), $|u| = 6$, $f_0(u) = 4$, $f_1(u) = 0$, $f_2(u) = 1$, so the printed expression evaluates to $6 - 1 + 1 + 0 = 6$, whereas the actual cyclic block length is $\mathrm{Sat}(3, abccab) = |s_3(abccab)| = 7$.
- **Verified counterexamples**: `Papers.arxiv_2512_17683.greedyCyclicLength_abccab_counterexample` (`Papers/arxiv_2512_17683/ThreeLetterSaturation.lean`) and `Papers.arxiv_2512_17683.eqn_length_s3_counterexample` (`Papers/arxiv_2512_17683/ErrataCounterexamples.lean`).
- **Formalization**: Replace $f_2(u)$ by $2 f_2(u)$, proved in `Papers.arxiv_2512_17683.greedyCyclicLength_threeLetter_eq` and `Papers.arxiv_2512_17683.length_threeLetterSatSeqFin` (`Papers/arxiv_2512_17683/ThreeLetterSaturation.lean`).

### 4. Integer linear program specifications in `\label{thm: linear program}` (L981, L985, L989–992, L996)

1. **Row index bound (`L981`)**: Printed $x_{i, j} \in \{0, 1\}$ for $1 \le i \le r$ instead of $1 \le i \le n$. For $u = aba$ ($r = 2$), $n = 3$, $N = 4$, the $2 \times 4$ ILP has a feasible solution of sum $2 < 3 = \mathrm{Sat}(3, aba)$, while its zero-padding to $3 \times 4$ is infeasible (`Papers.arxiv_2512_17683.lp_printed_rows_r_counterexample`). Repaired to $i \in \mathrm{Fin}\ n$.
2. **Integrality domain for $y_{P'}$ (`L985`)**: Printed $y_{P'} \in \{0, 1\}$ only for $P' \in \mathcal{P}$ instead of $\mathcal{P} \cup \mathcal{P}^+ \cup \mathcal{P}^-$. Omitting integrality on $\mathcal{P}^+ \cup \mathcal{P}^-$ allows fractional values $y_{P'} = 1/2$ for $u = aba$, $n = 2$, $N = 3$ with objective $1 < 2 = \mathrm{Sat}(2, aba)$ (`Papers.arxiv_2512_17683.lp_printed_relaxed_y_counterexample`). Repaired to require `y P' = 0 ∨ y P' = 1` on `uAllPatternPlacements u n N`.
3. **Change-one constraints (`L989–992`)**: The displayed inequalities `\label{eqn:changeone+above}`–`\label{eqn:changeone-under}` swap $\mathcal{A}^+_{i, j}$ with $\mathcal{A}^-_{i, j}$ and the column-sparsity windows $[j - r + 1, j + r - 2]$ with $[j - r + 2, j + r - 1]$ relative to the definitions and proof at L930 and L945–960. For $u = abca$ ($r = 3$), $n = 3$, $N = 4$, the optimal matrix for `[0, 1, 2]` fails printed L991 at $(0, 2)$ for every $y$ (`Papers.arxiv_2512_17683.printedChangeOne_abca_counterexample_canonical`), and every printed-feasible solution has objective $\ge 4 > 3 = \mathrm{Sat}(3, abca)$ (`Papers.arxiv_2512_17683.printedChangeOne_abca_lower_bound`). Amended in `Papers.arxiv_2512_17683.IsSatLPFeasible` (`Papers/arxiv_2512_17683/LinearProgram.lean`).
4. **Symmetry-breaking constraint (`L996`)**: Printed $x_{i, i} = 1$ for $i \in [r - 1]$ without requiring $2 \le r$ and $r - 1 \le n$. For $r = 1$ ($u = aa$, $n = 1$, $N = 2$), $(x, y) = (0, 0)$ is feasible with objective $0 < 1 = \mathrm{Sat}(1, aa)$ (`Papers.arxiv_2512_17683.nontrivial_r_eq_one_counterexample`); for $n = 1 < 2 = r - 1$ ($u = abca$), $x_{i, i}$ indexes out of bounds while $\mathrm{Sat}(1, abca) = 1$ (`Papers.arxiv_2512_17683.nontrivial_n_lt_r_sub_one_counterexample`). Repaired under `2 ≤ r` and `r - 1 ≤ n` in `Papers.arxiv_2512_17683.IsSatLPFeasible` and `Papers.arxiv_2512_17683.isLeast_sum_isSatLPFeasible_eq_seqSat` (`Papers/arxiv_2512_17683/LinearProgram.lean`).

### 5. Printed entries in Table 1 (`\label{tab: linear program}`, L1018–1050)

Six rows of Table 1 have counterexamples formalized in `Papers/arxiv_2512_17683/ErrataCounterexamples.lean`:

- **L1023 (`abab`, $n = 2$)**: printed value `5` and witness `12321` (which uses 3 distinct letters), whereas $\mathrm{Sat}(2, abab) = 3$ (witness `[0, 1, 0]`); see `table1_L1023_abab_two`.
- **L1035 (`ababb`, $n = 3$)**: printed witness `1212313` is not `ababb`-saturated (inserting `2` at position `0` preserves $2$-sparsity and avoids `ababb`); see `table1_L1035_ababb_not_saturated`.
- **L1041 (`ababa`, $n = 4$)**: printed value `4` and witness `1234`, whereas `[0, 1, 2, 3]` is not `ababa`-saturated and $5 \le \mathrm{Sat}(4, ababa)$; see `table1_L1041_ababa_four`.
- **L1043 (`abcb`, $n = 3$)**: printed value `3` and witness `1231` (length 4), whereas $\mathrm{Sat}(3, abcb) = 4$; see `table1_L1043_abcb_three`.
- **L1049 (`abcba`, $n = 3$)**: printed value `3` and witness `1231`, whereas `[0, 1, 2, 0]` is not `abcba`-saturated and $6 \le \mathrm{Sat}(3, abcba)$; see `table1_L1049_abcba_three`.
- **L1050 (`abcba`, $n = 4$)**: printed witness `12341` is not `abcba`-saturated (inserting `1` at the end preserves $3$-sparsity and avoids `abcba`); see `table1_L1050_abcba_four`.

## Source & Attribution

- **Title**: *Upper Bounds for Sequence Saturation*
- **Author(s)**: Shihan Kanungo
- **Copyright**: Copyright © 2025 Shihan Kanungo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17683 (`arXiv:2512.17683v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Shared Paper-Independent Foundations (`PaperLib`)

- `PaperLib/Combinatorics/Words/SequenceSaturation/Defs.lean`: sequence isomorphism (`IsSeqIso`), distinct-letter count (`distinctLetterCount`), scattered subsequence containment/avoidance (`ContainsSeqCopy`, `AvoidsSeq`, `ContainsSeqCopyBi`, `AvoidsSeqBi`), $r$-sparsity (`IsRSparse`, `IsRSparseBi`), single-letter insertion saturation (`IsSeqSemisaturated`, `IsSeqSaturated`, `IsSeqSaturatedBi`), irreducibility (`IsSeqIrreducible`), and strong irreducibility (`IsSeqStronglyIrreducible`).
- `PaperLib/Combinatorics/Words/SequenceSaturation/Basic.lean`: finiteness and attainment of the extremal, saturation, and semisaturation functions (`seqEx`, `seqSat`, `seqSsat`, `seqSsat_le_seqSat`, `seqSat_le_seqEx`), invariance under sequence isomorphism and reversal, the linear saturation conjecture interface (`SeqSatLinearConjecture`), and asymptotic linear-bound characterization (`isBigO_nat_iff_exists_linear_bound`).
- `PaperLib/Combinatorics/Words/SequenceSaturation/GreedyCyclic.lean`: cyclic $r$-sparse words (`cyclicWordNat`, `cyclicWord`), greedy cyclic saturation length and witness (`greedyCyclicLength`, `greedyCyclicWord`), exact $\mathrm{Sat}(\rho(u), u) = |s_r(u)|$, and expanded $(r+1)$-letter block (`greedyCyclicExpandedWord`).
- `PaperLib/Combinatorics/Words/SequenceSaturation/MatrixPattern.lean`: 0–1 matrix containment (`MatrixContainsZeroOne`), pattern matrices (`IsUPattern`, `IsUPlusPattern`, `IsUMinusPattern`), and word-matrix bridge (`seqToZeroOneMatrix`).
- `PaperLib/Combinatorics/Words/SequenceSaturation/MatrixPlacements.lean`: finite placement families (`uPatternPlacements`, `uPlusPatternPlacements`, `uMinusPatternPlacements`, `uAllPatternPlacements`) and 0–1 matrix characterization of $u$-avoidance.

### Paper Formalization (`Papers.arxiv_2512_17683`)

- `Papers/arxiv_2512_17683.lean`: root module re-exporting all modules of the formalization.
- `Papers/arxiv_2512_17683/Algorithm.lean`: greedy saturation algorithm (`seqSatAlg`), soundness (`isSeqSaturated_seqSatAlg`, `seqSat_le_length_seqSatAlg`), open linear-length conjecture (`SeqAlgLinearConjecture`), prefix-subsequence monotonicity (`seqSatAlg_map_castSucc_sublist`), and linear upper bound $\mathrm{Sat}(n, abcacbc) \le 5n - 9$ (`seqSat_patternAbcacbc_isBigO`).
- `Papers/arxiv_2512_17683/FiniteBlockConstructions.lean`: disjoint-block constructions and proof of $\mathrm{Sat}(n, u) = O(n)$ for irreducible sequences of the form $aa\dots bb$ (`seqSat_isBigO_of_irreducible_doubleEnds`).
- `Papers/arxiv_2512_17683/InfiniteSaturation.lean`: periodic test word (`periodicBlockWord`), doubly infinite block sequence (`biInfiniteWord`), and existence of a doubly infinite $u$-saturated sequence for nonempty strongly irreducible patterns with repeated letters (`exists_isSeqSaturatedBi_of_stronglyIrreducible`).
- `Papers/arxiv_2512_17683/FiniteBlockAnalogue.lean`: finite block word (`finiteInfSeqBlockWord`) and interior-insertion saturation property under boundary-safe letter restrictions (`finiteInfSeqBlock_interior_saturated`, Remark after `\label{thm: infinite sequences}`).
- `Papers/arxiv_2512_17683/FiniteBlockErrata.lean`: parametric and concrete counterexamples (`remark_finiteInfSeqBlock_unqualified_false`, `remark_finiteInfSeqBlock_aabba_counterexample`) showing unqualified boundary-letter insertions into the finite block word can preserve both $r$-sparsity and $u$-avoidance.
- `Papers/arxiv_2512_17683/ThreeLetterSaturation.lean`: recursive three-letter construction (`threeLetterSatSeq`, `threeLetterSatSeqFin`), universal $u$-semisaturation (`isSeqSemisaturated_threeLetterSatSeqFin`), pair-transition counters (`cyclicForwardCount`, `cyclicBackwardCount`, `equalPairCount`), exact greedy cyclic length formula (`greedyCyclicLength_threeLetter_eq`, repaired `\label{eqn: length of s_3}`), and counterexample to the unweighted $f_2(u)$ expression (`greedyCyclicLength_abccab_counterexample`).
- `Papers/arxiv_2512_17683/ThreeLetterAvoidance.lean`: pattern avoidance (`avoidsSeq_threeLetterSatSeq`), saturation (`isSeqSaturated_threeLetterSatSeqFin`), and $\mathrm{Sat}(n, u) = O(n)$ for strongly unbalanced three-letter patterns with cyclic ends (`seqSat_isBigO_of_threeLetter_cyclicEnds`).
- `Papers/arxiv_2512_17683/MainTheorems.lean`: explicit $(abc)^t$-saturated family (`seqAbcRep`, `isSeqSaturated_seqAbcRep`), generalized alternations (`seqSat_cyclicWord_isBigO`), concrete and infinite example families (`\begin{exam}`), and unified main theorem (`seqSat_isBigO_main_cases`).
- `Papers/arxiv_2512_17683/LinearProgram.lean`: repaired integer linear program (`IsSatLPFeasible`), local pattern-star families (`uPatternPlacementsAt`, `uPlusPatternPlacementsAt`, `uMinusPatternPlacementsAt`), forward/converse single-letter insertion bridges, soundness, attainment, and exact minimization $\min \sum x_{i, j} = \mathrm{Sat}(n, u)$ (`isLeast_sum_isSatLPFeasible_eq_seqSat`).
- `Papers/arxiv_2512_17683/ErrataCounterexamples.lean`: genuine-carrier counterexamples disproving the missing nonemptiness guard in `\label{thm: infinite sequences}`, the printed unweighted `f_2(u)` formula in `\label{eqn: length of s_3}`, four printed ILP discrepancies in `\label{thm: linear program}`, and all six inaccurate rows in Table 1, alongside verification of representative valid Table 1 rows.

## Scope

- Every theorem, proposition, lemma, and counterexample across both `PaperLib` and `Papers.arxiv_2512_17683` compiles completely with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.
- Open conjectures from the preprint — the linear saturation conjecture (`Combinatorics.SequenceSaturation.SeqSatLinearConjecture`) and the greedy algorithm linear length conjecture (`Papers.arxiv_2512_17683.SeqAlgLinearConjecture`) — are defined as explicit `Prop` predicates rather than axioms.
- Where the source preprint contains mathematical discrepancies (`thm: infinite sequences` at `u = []`, the Remark after `thm: infinite sequences` for boundary-letter insertions, `eqn: length of s_3` missing factor `2`, four printed specifications in `thm: linear program`, and six rows in Table 1), the main theorems formalize the exact amended statements while dedicated counterexample theorems disprove the printed versions; see `## Formalization Notes`.
- Numerical plots and experimental tables (`\label{fig: more examples}`, `\label{fig: (abc)^tab}` coordinate lists, and the unverified remainder of Table 1) are outside the mathematical theorem scope, except where proved for general parameterized families (`seqAbcRep`, `seqSat_cyclicWord_three_mul_add_isBigO`, `seqSat_prefix_append_cyclicWord_isBigO`) and the counterexample/verified rows in `ErrataCounterexamples.lean`.
