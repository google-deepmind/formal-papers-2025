# Counting $k$-ary words by number of adjacency differences of a prescribed size (`arXiv:2504.03013v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sela Fried, Toufik Mansour, and Mark Shattuck, *Counting $k$-ary words by number of adjacency differences of a prescribed size* (`arXiv:2504.03013v1`).

## Source & Attribution

- **Title**: *Counting k-ary words by number of adjacency differences of a prescribed size*
- **Author(s)**: Sela Fried, Toufik Mansour, Mark Shattuck
- **Copyright**: Copyright © 2025 Sela Fried, Toufik Mansour, Mark Shattuck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03013 (`arXiv:2504.03013v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and worked examples of `main.tex` (`arXiv:2504.03013v1`) are formalized with zero `sorry`s and verified solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero open-conjecture axioms.

## Formalization Notes

- **OEIS A200676 indexing (`AvoidanceCounts.lean`):** `seqA200676` uses the standard OEIS A200676 indexing $1, 0, 0, 1, 5, 22, \ldots$ from $n = 0$ (`seqA200676 0 = 1`, with recurrence $a_{n+3} = 5 a_{n+2} - 3 a_{n+1} + a_n$ for all $n \ge 0$), matching the generating function $(1 - 5x + 3x^2)/(1 - 5x + 3x^2 - x^3) = 1 + x^3 A(x)\mid_{k=5,s=2,q=0}$ in `main.tex` (Section 3, Corollary 3.1).
- **Typographical correction in Theorem 4.1 (`SetPartitionsGFTheorem.lean`):** In Eq. (14) of Theorem 4.1, the factor written `(1+(1-q))x)^{k-s+1}` in `main.tex` contains an unbalanced parenthesis; the formalization (`partitionAscGenFun_prod_formula`, `partitionAscGenFun_eq_field`) uses the intended factor $(1+(1-q)x)^{k-s+1}$, matching the derivation in the proof of Theorem 4.1.
- **Auxiliary real and scalar rational specializations (`WordAbsDiff.lean`, `WordAbsLarge.lean`):** The main results of Section 5 hold without singularity guards in their unrestricted algebraic/power-series forms (`wordAbsPoly_le_two_mul_eq` over any `CommRing` for $s + 1 \le k \le 2s$, plus the boundary `wordAbsPoly_two_mul` at $k = 2s$, and `wordAbsGenFun_ge_two_mul_eq_inv` over any `Field` for $k \ge 2s + 1$). The auxiliary real/complex `Polynomial.Chebyshev.U` identities (`wordAbsPoly_le_two_mul_eq_real` requiring $k < 2s$ and $1 < q$; `wordAbsPoly_le_two_mul_eq_complex` requiring $k < 2s$ and $q \ne 1$) and scalar rational evaluations (`tridiagVRat_eq_chebyshevV` requiring $1 - q \ne 0$, $x \ne 0$, and $U_\ell(1 / (2x(1 - q))) \ne 0$ for $\ell \le d + 1$, and `seriesHRat_eq_chebyshevH` additionally requiring $1 + 2x(1 - q) \ne 0$) include the natural nonvanishing-denominator and positive-radicand hypotheses needed for pointwise evaluation.

## Module Architecture

- [Papers/arxiv_2504_03013.lean](Papers/arxiv_2504_03013/): Top-level export module publicly importing all 21 formalization modules below.
- [PaperLib/Combinatorics/Enumerative/RestrictedGrowthSections.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/RestrictedGrowthSections.lean): Paper-independent library module extending `Combinatorics.RestrictedGrowthSeq` (from `PaperLib.Combinatorics.Enumerative.RestrictedGrowth`) with first-occurrence positions, block-section decompositions `BlockSections` / `blockSectionsEquiv`, and the Stirling column generating series `PowerSeries.stirlingSecondOrdSeries`.
- [WordDefs.lean](Papers/arxiv_2504_03013/WordDefs.lean): Canonical `k`-ary words `Word k n := Fin n → Fin k`, adjacency statistics (`ascDiffCount`, `absDiffCount`, `stepAscDiffCount`, `stepAbsDiffCount`, `levCount`, `ascCount`, `desCount`), polynomial distributions and generating functions, the Section 2 $r$-step remark (`wordStepAscPoly_eq`, `wordStepAbsPoly_eq`), Lemma 2.1, Section 5 recurrences, and Lemma 2.2 (`det_matC`).
- [WordAscGF.lean](Papers/arxiv_2504_03013/WordAscGF.lean): Cramer-rule linear system for `A_i(x)`, Theorem 2.3 (`wordAscDenom_mul_wordAscGenFun`, `wordAscGenFun_eq_mul_inv`), $q = 1$ specialization, Corollary 2.4 (`wordAscGenFun_zero_eq_mul_inv`, `wordAscPoly_zero_recurrence`), alternative formula (10) and recurrences (11) / (12), and Corollary 2.5 (`totalAscDiff_eq`, `totalAscDiff_eq_field`).
- [WordAbsDiff.lean](Papers/arxiv_2504_03013/WordAbsDiff.lean): Absolute difference distribution $b_n^{(k,s)}(q)$ for $s + 1 \le k \le 2s$: end-letter GF equations (`wordAbsEndGenFun_le_two_mul_eq_mul_inv`), Eq. (21) (`wordAbsGenFun_le_two_mul_mul_eq`), Eq. (22), and Theorem 5.1 via homogenized Chebyshev sequences (`wordAbsPoly_le_two_mul_eq`) and real/complex `Polynomial.Chebyshev.U` (`wordAbsPoly_le_two_mul_eq_real`, `wordAbsPoly_le_two_mul_eq_complex`).
- [WordAbsLarge.lean](Papers/arxiv_2504_03013/WordAbsLarge.lean): Large-alphabet regime $k = d s + r$ ($d \ge 2$, $1 \le r \le s$): reciprocal Chebyshev sequence `recipChebU`, explicit LU decomposition `tridiagL_mul_tridiagU`, alternating sum `chebyshevU_alternating_sum`, tridiagonal slice solutions (`wordAbsEndGenFun_slice_le_eq_tridiagV`, `wordAbsEndGenFun_slice_gt_eq_tridiagV`, `tridiagVRat_eq_chebyshevV`), and Theorem 5.2 (`wordAbsGenFun_ge_two_mul_eq_inv`, `seriesHRat_eq_chebyshevH`).
- [AvoidanceBijection.lean](Papers/arxiv_2504_03013/AvoidanceBijection.lean): $(2^m - 1)$-color compositions `TwoPowSubOneColorComp` on `Composition` and Proposition 3.2 (`twoPowSubOneColorCompEquivAvoids13And24`).
- [AvoidanceCounts.lean](Papers/arxiv_2504_03013/AvoidanceCounts.lean): OEIS sequences `seqA277666Array` (A277666), `seqA007070`, `seqA200676`, and Corollary 3.1 (`wordAscPoly_three_two_zero`, `wordAscPoly_four_two_zero`, `wordAscPoly_five_two_zero`, `cor3_avoidance_counts`).
- [AvoidancePoly.lean](Papers/arxiv_2504_03013/AvoidancePoly.lean): $\mathcal{J}_n$ (`Avoids13`), joint level/ascent polynomials `jPoly`/`jEndPoly`/`jLevDesPoly`, explicit rational generating functions $f_1, f_2, f_3$ (`jEndGenFun_zero_eq_mul_inv`, `jEndGenFun_one_eq_mul_inv`, `jEndGenFun_two_eq_mul_inv`), Theorem 3.3 (`jDenom_mul_jGenFun`, `jGenFun_eq_mul_inv`), and Eq. (13) (`jLevDesGenFun_sub_one_eq_mul_inv`, `jLevDesGenFun_sub_one_eq_subst`).
- [AvoidanceCases.lean](Papers/arxiv_2504_03013/AvoidanceCases.lean): Corollaries 3.4 and 3.5 (`card_avoids13_no_lev`, `card_avoids13_no_asc`, `totalJLev_eq`, `totalJAsc_eq_field`), Eq. (13) consequences (`card_avoids13_no_des`, `totalJDes_eq_field`), and the Section 3.1 Remark inequality (`totalJ_lev_gt_asc_gt_des`).
- [SetPartitionsGFDecomp.lean](Papers/arxiv_2504_03013/SetPartitionsGFDecomp.lean): Canonical partition occurrences `partitionAscDiffCount` on `Finpartition (Finset.univ : Finset (Fin n))`, section tail decomposition for $s \ge 2$ (`prod_one_sub_mul_partitionAscGenFun_eq_sectionE`) and the $s = 1$ Remark (`one_sub_X_mul_partitionAscGenFun_s1`).
- [SetPartitionsGFTheorem.lean](Papers/arxiv_2504_03013/SetPartitionsGFTheorem.lean): Product and field-inverse forms of Theorem 4.1 (`gfpartite2_prod`, `partitionAscGenFun_prod_formula`, `partitionAscGenFun_eq_field`), Stirling GF specialization `q = 1`, and the $s = 1$ Mansour–Shattuck identity (`partitionAscGenFun_s1_eq_ms1`).
- [SetPartitionsGF.lean](Papers/arxiv_2504_03013/SetPartitionsGF.lean): Generating function (16), column recurrence (`one_sub_mul_totalPartitionAscGenFun_sub`), and Corollary 4.2 (`totalPartitionAscDiff_eq`).
- [SetPartitionsEGFCol.lean](Papers/arxiv_2504_03013/SetPartitionsEGFCol.lean): Total occurrences $q_n$ (`totalPartitionAllAscDiff`), Bell EGF, analytic column EGFs `partEGFCol`, and their first/second-order ODEs.
- [SetPartitionsEGFTheorem.lean](Papers/arxiv_2504_03013/SetPartitionsEGFTheorem.lean): Truncated exponential `truncExp`, bivariate EGF `partEGF`, Theorem 4.3 integrating-factor proof (`partEGF_eq`), and coefficient integral formula (`partEGFCol_eq_integral`).
- [SetPartitionsEGF.lean](Papers/arxiv_2504_03013/SetPartitionsEGF.lean): Worked Examples 4.1–4.3 for $s = 2, 3, 4$, including Eq. (17) (`totalPartitionAllAscDiff_two_eq`, `totalPartitionAllAscDiff_three_eq`, `totalPartitionAllAscDiff_four_eq`).
- [CombinatorialRecurrence.lean](Papers/arxiv_2504_03013/CombinatorialRecurrence.lean): Section 6 combinatorial proof of Eq. (11) (`wordAscPoly_alt_recurrence_comb`).
- [CombinatorialRecurrenceZero.lean](Papers/arxiv_2504_03013/CombinatorialRecurrenceZero.lean): Section 6 sign-reversing involution proof of Eq. (12) (`wordAscPoly_zero_alt_recurrence_comb`) and subtraction proofs of Corollary 3.1.
- [CombinatorialTilings.lean](Papers/arxiv_2504_03013/CombinatorialTilings.lean): Section 6 greedy overlining bijection with `SquareDominoTiling` proving Corollary 3.4 (`card_avoids13_no_lev_comb`, `card_avoids13_no_asc_comb`).
- [CombinatorialWords.lean](Papers/arxiv_2504_03013/CombinatorialWords.lean): Section 6 marked-level/ascent bijections and Fibonacci–Lucas convolutions proving Corollary 3.5 (`totalJLev_eq_comb`, `five_mul_totalJAsc_eq_comb`).
- [CombinatorialPartitions.lean](Papers/arxiv_2504_03013/CombinatorialPartitions.lean): Section 6 marked-occurrence bijection `MarkedPartitionAsc` proving Corollary 4.2 (`totalPartitionAscDiff_eq_comb`).
- [CombinatorialBell.lean](Papers/arxiv_2504_03013/CombinatorialBell.lean): Section 6 subtraction proof of Eq. (17) (`sum_partitionAscDiffCount_two_eq_comb`).
- [CombinatorialProofs.lean](Papers/arxiv_2504_03013/CombinatorialProofs.lean): Section 6 combinatorial proof of Eq. (22) via `ColoredAbsWord` (`wordAbsPoly_recurrence_comb`), combinatorial proof of Corollary 2.5 via `MarkedAscWord` (`totalAscDiff_eq_comb`), and re-export of all Section 6 proofs.

## Claim Correspondence

| Source Reference | Description | Lean Declaration(s) |
| --- | --- | --- |
| Lemma 2.1, Eqs. (1)–(2) | End-letter recurrences for $a_{n,i}$ | `wordAscEndPoly_succ_lt`, `wordAscEndPoly_succ_ge`, `wordAscEndPoly_one` |
| Lemma 2.2, Eq. (3) | Determinant of $\mathbf{C}_m$ | `matC`, `det_matC` |
| Theorem 2.3, Eq. (5) | Formula for $A(x)$ | `wordAscDenom_mul_wordAscGenFun`, `wordAscGenFun_eq_mul_inv` |
| Corollary 2.4, Eq. (9) | Avoidance GF ($q = 0$) & 4-term recurrence | `wordAscGenFun_zero_eq_mul_inv`, `wordAscPoly_zero_recurrence` |
| §2, Eqs. (10)–(12) | Alternative GF & $(k''+1)$-term recurrences | `wordAscGenFun_eq_inv_one_sub_wordAscAltSeries`, `wordAscPoly_alt_recurrence`, `wordAscPoly_zero_alt_recurrence` |
| Corollary 2.5 | Total $a(a+s)$ in $\mathcal{A}_{n,k}$ | `totalAscDiff_eq`, `totalAscDiff_eq_field` |
| §2 Remark | $r$-step occurrences of $a(a+s)$ and $a(a\pm s)$ | `wordStepAscPoly_eq`, `wordStepAbsPoly_eq` |
| Corollary 3.1 | OEIS A277666 & $a_n^{(k,2)}(0)$ for $k=3,4,5$ | `seqA277666Array_genFun`, `cor3_avoidance_counts` |
| Proposition 3.2 | Bijection with $(2^m - 1)$-color compositions | `twoPowSubOneColorCompEquivAvoids13And24` |
| Theorem 3.3, Eq. (13) | Joint level/ascent GF $f_1,f_2,f_3,f$ & descent GF | `jEndGenFun_zero_eq_mul_inv`..`two_eq_mul_inv`, `jGenFun_eq_mul_inv`, `jLevDesGenFun_sub_one_eq_mul_inv`, `jLevDesGenFun_sub_one_eq_subst` |
| Corollaries 3.4 & 3.5, §3.1 Remark | Zero-stat counts, totals, no-descent, $\mathrm{lev}>\mathrm{asc}>\mathrm{des}$ | `card_avoids13_no_lev`, `card_avoids13_no_asc`, `totalJLev_eq`, `totalJAsc_eq_field`, `card_avoids13_no_des`, `totalJDes_eq_field`, `totalJ_lev_gt_asc_gt_des` |
| Theorem 4.1, Eqs. (14)–(15) | GF $P_k(x;q)$ on $\mathcal{P}_{n,k}$ | `gfpartite2_prod`, `partitionAscGenFun_prod_formula`, `partitionAscGenFun_eq_field` |
| Corollary 4.2, Eq. (16), §4 Remark ($s=1$) | Total $a(a+s)$ in $\mathcal{P}_{n,k}$ & $s=1$ adjustment | `totalPartitionAscDiff_eq`, `partitionAscGenFun_s1_eq_ms1` |
| Theorem 4.3, Examples 4.1–4.3, Eq. (17) | Bivariate EGF $Q(x,y)$ & Bell formulas for $q_n$ | `partEGF_eq`, `totalPartitionAllAscDiff_two_eq`, `totalPartitionAllAscDiff_three_eq`, `totalPartitionAllAscDiff_four_eq` |
| Theorem 5.1, Eqs. (18)–(22) | $b_n^{(k,s)}(q)$ for $s+1 \le k \le 2s$ | `wordAbsEndGenFun_le_two_mul_eq_mul_inv`, `wordAbsGenFun_le_two_mul_eq_mul_inv`, `wordAbsPoly_le_two_mul_recurrence`, `wordAbsPoly_le_two_mul_eq`, `wordAbsPoly_le_two_mul_eq_real`, `wordAbsPoly_le_two_mul_eq_complex` |
| Theorem 5.2, Eqs. (23)–(25) | $B_{js+i}(x)$ and $B(x)$ for $k \ge 2s+1$ | `wordAbsEndGenFun_slice_le_eq_tridiagV`, `wordAbsEndGenFun_slice_gt_eq_tridiagV`, `tridiagVRat_eq_chebyshevV`, `wordAbsGenFun_ge_two_mul_eq_inv`, `seriesHRat_eq_chebyshevH` |
| §6 Combinatorial proofs | Direct combinatorial proofs of Corollary 2.5, Eqs. (11)–(12), Corollary 3.1, Corollaries 3.4–3.5, Corollary 4.2, Eq. (17), and Eq. (22) | `totalAscDiff_eq_comb`, `wordAscPoly_alt_recurrence_comb`, `wordAscPoly_zero_alt_recurrence_comb`, `card_avoids13_no_lev_comb`, `five_mul_totalJAsc_eq_comb`, `totalPartitionAscDiff_eq_comb`, `sum_partitionAscDiffCount_two_eq_comb`, `wordAbsPoly_recurrence_comb` |

## Canonical Carriers & Upstream Reuse

- Words: `Fin n → Fin k`.
- Set partitions: `Finpartition (Finset.univ : Finset (Fin n))`, connected via `Finpartition.equivRestrictedGrowthSeq` (`PaperLib.Combinatorics.Enumerative.RestrictedGrowth`) and extended with block-section decompositions (`BlockSections` / `blockSectionsEquiv`) in `PaperLib.Combinatorics.Enumerative.RestrictedGrowthSections` on `Combinatorics.RestrictedGrowthSeq n` (reusing `PaperLib.Combinatorics.Enumerative.Twelvefold` and `PaperLib.Combinatorics.Enumerative.StirlingGenerating`).
- Compositions: `Composition (n + 1)` (`Mathlib.Combinatorics.Enumerative.Composition`).
- Chebyshev polynomials and linear recurrences: `Polynomial.Chebyshev.U` (`PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic`), `LinearRecurrence.lucasU` (`PaperLib.Algebra.LinearRecurrence.Lucas`), `Nat.fib`, and `Nat.lucas` (`PaperLib.Data.Nat.Zeckendorf`).

## Verification

Verified on frozen `HEAD` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `lake exe runLinter`, `lake exe module-system`, and `lake exe axioms`.
