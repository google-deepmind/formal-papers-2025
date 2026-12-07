# Further Results for the Capacity Statistic Distribution on Compositions of 1's and 2's (`arXiv:2501.09931v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Mark Shattuck, *Further Results for the Capacity Statistic Distribution on Compositions of 1's and 2's* (`arXiv:2501.09931v1`), strictly inside `namespace Papers.arxiv_2501_09931` and exported by [Papers/arxiv_2501_09931.lean](Papers/arxiv_2501_09931/).

## Scope

All definitions, geometric bargraph and water-cell examples (Figures 1 and 2, $b_6$, $\mathbf{b}_6$), recurrences, generating-function identities, combinatorial bijections and involutions, theorems (Theorems 1–3, 5–6, 8–9), corollaries (Corollaries 4 and 7), and remarks of `arXiv:2501.09931v1` are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib` and existing `PaperLib` modules (`PaperLib.Data.Nat.Zeckendorf` and `PaperLib.NumberTheory.FibonacciPolynomial.Lucas`). (In the source paper, numbering skips from Theorem 3 and Corollary 4 directly to Theorem 5.)

## Source & Attribution

- **Title**: *Further Results for the Capacity Statistic Distribution on Compositions of 1's and 2's*
- **Author(s)**: Mark Shattuck
- **Copyright**: Copyright © 2025 Mark Shattuck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09931 (`arXiv:2501.09931v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2501_09931.lean](Papers/arxiv_2501_09931/) | Barrel module re-exporting all 15 leaf modules below |
| [Defs.lean](Papers/arxiv_2501_09931/Defs.lean) | Geometric bargraphs (`bargraph`), water cells (`IsWaterCell`, `waterCells`), capacity (`cap`), `{1, 2}`-compositions (`binCompositions`), $w(n, k)$ (`w`), capacity polynomials (`capDistPoly`), bivariate/joint series (`capBivGenSeries`, `jointGenSeries`), Fibonacci numbers/polynomials (`fibSeq`, `fibSeqZ`, `fibPoly`, `fibPolyZ`), `ColoredBinComposition`, and Section 1 / 3 benchmarks |
| [BinaryBlocks.lean](Papers/arxiv_2501_09931/BinaryBlocks.lean) | Shared block decompositions, canonical compositions (`onesComp`, `singleTwoEndComp`), water-capacity insertion laws, and subset capacity weights (`capWeight`) |
| [InternalEven.lean](Papers/arxiv_2501_09931/InternalEven.lean) | Section 2.1 internal-even compositions (`IsInternalEven`, `internalEvenCompositions`, `d`), recurrences `(1)`–`(2)`, parity subsets $\mathcal{D}_n^{(e)}, \mathcal{D}_n^{(o)}$, and generating function `(3)` |
| [CapacityRecurrences.lean](Papers/arxiv_2501_09931/CapacityRecurrences.lean) | Section 2.4 last-part partition and Theorem 5 third- and fourth-order recurrences `(16)`–`(17)` for $b_n(y)$ |
| [CapacityGenerating.lean](Papers/arxiv_2501_09931/CapacityGenerating.lean) | Section 2.2 column generating functions `(4)`–`(5)` (`capColGenSeries_eq`, `capColGenSeries_zero`), $w(n, 0) = 1 + \lfloor n^2/4 \rfloor$ (`w_zero_right`), and bivariate series `(6)` (`capBivGenSeries_eq`) |
| [CapacityIncExcl.lean](Papers/arxiv_2501_09931/CapacityIncExcl.lean) | Section 2.4 combinatorial inclusion-exclusion proof `(18)` of the fourth-order recurrence `(17)` (`capDistPoly_sub_one_eq_incexcl`, `capDistPoly_rec_four_of_incexcl`) |
| [ExplicitCapacity.lean](Papers/arxiv_2501_09931/ExplicitCapacity.lean) | Generating-function (`w_eq_sum_choose_of_gf`) and Section 2.3 block-decomposition (`capBlockList`, `w_eq_sum_choose`) proofs of Theorem 1 `(7)`, `(14)` |
| [TotalCapacity.lean](Papers/arxiv_2501_09931/TotalCapacity.lean) | Diagonal sum $d(n) = \sum_{k=0}^n w(n-k, k)$ (`sum_diagonal_w_eq_d`), generating-function proof of Theorem 2 `(8)`–`(9)` (`five_mul_sum_cap`, `sum_cap_eq_div_five`), and asymptotic limit $1/\sqrt{5}$ (`tendsto_avgCap_div_n`) |
| [TotalCapacityComb.lean](Papers/arxiv_2501_09931/TotalCapacityComb.lean) | Section 2.3 combinatorial proof of Theorem 2 via marked compositions $\mathcal{B}_n^*$ and $\mathcal{B}_n'$ (`MarkedOneBinComp`, `MarkedWaterOneBinComp`, `five_mul_sum_cap_comb`) |
| [SignBalance.lean](Papers/arxiv_2501_09931/SignBalance.lean) | Generating-function (`capBalance_eq_of_gf`) and Section 2.3 double-involution (`capBalance_eq`, `sum_neg_one_pow_mul_w`) proofs of Theorem 3 `(10)`, `(15)` |
| [JointDistribution.lean](Papers/arxiv_2501_09931/JointDistribution.lean) | Section 3 restricted distributions $\mathbf{b}_n^{(1)}, \mathbf{b}_n^{(2)}$ (`jointDistLastOne`, `jointDistLastTwo`), recurrences `(20)`–`(21)`, and benchmark $\mathbf{b}_6(y; p, q)$ (`jointDist_six`) |
| [JointSeries.lean](Papers/arxiv_2501_09931/JointSeries.lean) | Functional equations `(22)`–`(23)`, Theorem 6 `(19)` (`coeff_jointGenSeries_eq_sum`, `hasSum_jointGenTerm`, `jointGenSeries_eq_tsum`), and Corollary 7 `(24)` (`jointGenSeries_one_eq`) |
| [RefinedCapOnes.lean](Papers/arxiv_2501_09931/RefinedCapOnes.lean) | Combinatorial (`card_binCompositionsCapOnes_*`) and generating-function (`*_of_gf`) proofs of Theorem 8 `(25)` for $\mathcal{B}_{n,k,j}$, plus Section 3 derivation of Theorem 1 (`w_eq_sum_choose_of_refinedCapOnes`) |
| [ColoredTotalCapacity.lean](Papers/arxiv_2501_09931/ColoredTotalCapacity.lean) | $p$-colored `{1, 2}`-compositions (`card_coloredBinComposition`), Fibonacci polynomial convolution `(28)` (`mul_sum_fibPoly_conv`, `sum_eval_fibPoly_conv_rat`), and Theorem 9 `(26)`–`(27)` (`sum_cap_coloredBinComposition`) |
| [BinomialIdentities.lean](Papers/arxiv_2501_09931/BinomialIdentities.lean) | Section 2.2 Corollary 4 binomial identities `(11)`–`(13)` (`sum_choose_eq_fibSeq_sub`, `sum_choose_eq_div_five`, `sum_alt_choose_eq`) and Section 3 derivation of Theorem 2 from Theorem 9 (`sum_cap_eq_of_coloredTotalCapacity`) |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| §1: Compositions $\mathcal{C}_n$, $\|\mathcal{C}_n\| = 2^{n-1}$ | `compositions`, `card_compositions_zero`, `card_compositions_pos` |
| §1: Bargraph, water cells, $\mathrm{cap}(\pi)$, Figure 1 ($\pi \in \mathcal{C}_{30}$, $\mathrm{cap}(\pi) = 10$) | `bargraph`, `IsWaterCell`, `waterCells`, `cap`, `fig1Composition`, `cap_fig1Composition`, `fig1RawComposition`, `fig1RawComposition_counterexample` |
| §1: Binary compositions $\mathcal{B}_n$, $\|\mathcal{B}_n\| = f_n$, $\mathcal{B}_{n,k}$, $w(n,k)$, Figure 2 | `binCompositions`, `fibSeq`, `card_binCompositions`, `binCompositionsCap`, `w`, `binCompositionsCap_five_one`, `w_five_one`, `fig2Comp9a_mem_binCompositionsCap`, `fig2Comp9b_mem_binCompositionsCap` |
| §1: Distribution polynomial $b_n(y)$, $b_6 = 10 + 2y + y^2$ | `capDistPoly`, `capDistPoly_six` |
| §2.1: Internal-even compositions $\mathcal{D}_n$, $d(n)$, diagonal sum $\sum_{k=0}^n w(n-k,k) = d(n)$ | `IsInternalEven`, `internalEvenCompositions`, `d`, `sum_diagonal_w_eq_d`, `sum_diagonal_w_eq_d_Icc` |
| §2.1, Eq. `(1)`: $d(n) = d(n-1) + 2d(n-2) - 2d(n-3)$ ($n \ge 4$) | `d_rec_four`, `d_rec_four_int` |
| §2.1, Eq. `(2)`: $d(n) = 2d(n-2) + 1$ ($n \ge 3$) | `d_rec_three` |
| §2.1, Eq. `(3)`: $\mathcal{D}_n^{(e)}$, $\mathcal{D}_n^{(o)}$, rational GF for $d(n)$ | `card_internalEvenCompositionsEvenLast`, `card_internalEvenCompositionsOddLast_eq`, `internalEvenEvenLastGenSeries_eq`, `internalEvenOddLastGenSeries_eq`, `internalEvenGenSeries_eq`, `internalEvenGenSeries_eq_div` |
| §2.2, Eqs. `(4)`–`(6)`: column GFs for $w(n,k)$ ($k \ge 1$) and $w(n,0)$, $w(n,0) = 1 + \lfloor n^2/4 \rfloor$, bivariate GF $F(x,y)$ | `capColGenSeries_eq`, `capColGenSeries_zero`, `w_zero_right`, `capBivGenSeries_eq`, `map_eval_one_capBivGenSeries` |
| §2.2, Theorem 1 (`th1`), Eq. `(7)`: explicit formula for $w(n,k)$ ($n \ge 5, 1 \le k \le n-4$) | `w_eq_sum_choose_of_gf` |
| §2.2, Theorem 2 (`totcapth`), Eqs. `(8)`–`(9)`: total capacity on $\mathcal{B}_n$ | `eval_one_partialDerivY_capBivGenSeries`, `coeff_invOfUnit_one_sub_X_mul_fib_sq`, `five_mul_sum_cap`, `sum_cap_eq_div_five` |
| §2.2, Remark: asymptotic average capacity $\frac{1}{n f_n} \sum_{k=1}^n k w(n,k) \to \frac{1}{\sqrt{5}}$ | `tendsto_avgCap_div_n` |
| §2.2, Theorem 3 (`capbalance`), Eq. `(10)`: sign balance $\|\mathcal{B}_n^{(e)}\| - \|\mathcal{B}_n^{(o)}\| = 2n - 4 + (-1)^n f_{n-6}$ | `capBalance_eq_of_gf`, `eval_neg_one_capBivGenSeries`, `coeff_invOfUnit_signBalance_den` |
| §2.2, Corollary 4 (`binomcor`), Eqs. `(11)`–`(13)`: binomial sum identities | `sum_choose_eq_fibSeq_sub`, `sum_choose_eq_fibSeq_sub_int`, `five_mul_sum_choose_eq`, `sum_choose_eq_div_five`, `sum_choose_eq_nat`, `sum_alt_choose_eq` |
| §2.3: Combinatorial proof of Theorem 1 via block decomposition `(14)` | `capMidList`, `capBlockList`, `mem_binCompositionsCap_iff_exists_capBlockList`, `capBlockList_inj`, `w_eq_sum_choose` |
| §2.3: Combinatorial proof of Theorem 2 via $\mathcal{B}_n^*$ and $\mathcal{B}_n'$ | `MarkedOneBinComp`, `IsTrappedOne`, `MarkedWaterOneBinComp`, `card_markedWaterOneBinComp`, `card_markedOneBinComp`, `card_markedOneBinComp_sdiff`, `five_mul_sum_cap_comb` |
| §2.3: Combinatorial proof of Theorem 3 via involutions on $\mathcal{K}_n$ and $\mathcal{K}_n'$ (`(15)`) | `binCompositionsK`, `binCompositionsKPrime`, `card_binCompositions_sdiff_K`, `sum_sign_binCompositionsK_eq_KPrime`, `sum_sign_binCompositionsKPrime`, `capBalance_eq`, `sum_neg_one_pow_mul_w` |
| §2.4, Theorem 5 (`bnrec`), Eqs. `(16)`–`(17)`: third- and fourth-order recurrences for $b_n(y)$ | `capDistPoly_rec_three`, `capDistPoly_rec_four` |
| §2.4, Eq. `(18)`: combinatorial inclusion-exclusion proof of `(17)` | `binCompU`, `binCompV`, `binCompW`, `binCompX`, `disjoint_binCompV_binCompW`, `capDistPoly_sub_one_eq_incexcl`, `capDistPoly_rec_four_of_incexcl` |
| §3: Statistics $\tau, \sigma$, $\mathbf{b}_n(y;p,q)$, $\mathbf{b}_6(y;p,q)$ | `tau`, `sigma`, `jointDist`, `jointDist_six`, `jointDist_six_one_one` |
| §3, Theorem 6 (`F(x,y;p,q)`), Eqs. `(19)`–`(23)`: series expansion of $F(x,y;p,q)$ | `jointDistLastOne_eq`, `jointDistLastTwo_eq`, `jointGenSeriesLastOne_eq`, `jointGenSeries_eq_one_add_lastTwo_mul`, `jointGenSeriesLastTwo_eq`, `coeff_jointGenSeries_eq_sum`, `hasSum_jointGenTerm`, `jointGenSeries_eq_tsum` |
| §3, Corollary 7 (`F(x,y;p,q)cor`), Eq. `(24)`: specialization $F(x,y;p,1)$ | `jointGenSeries_one_eq` |
| §3, Theorem 8 (`th1ex`), Eq. `(25)`: cardinality of $\mathcal{B}_{n,k,j}$ (combinatorial & algebraic) | `binCompositionsCapOnes`, `card_binCompositionsCapOnes_zero_self`, `card_binCompositionsCapOnes_zero`, `card_binCompositionsCapOnes_pos`, `card_binCompositionsCapOnes_zero_self_of_gf`, `card_binCompositionsCapOnes_zero_of_gf`, `card_binCompositionsCapOnes_pos_of_gf` |
| §3: Fibonacci polynomials $F_n(p)$, $p$-colored $\mathcal{B}_n$, Theorem 9 (`totcapthgen`), Eqs. `(26)`–`(28)` | `fibPoly`, `ColoredBinComposition`, `card_coloredBinComposition`, `mul_sum_fibPoly_conv`, `sum_eval_fibPoly_conv_rat`, `coeff_invOfUnit_sq_mul_fib_den_sq`, `sum_cap_coloredBinComposition` |
| §3, Remarks: recovering `(7)` from `(25)` and Theorem 2 from Theorem 9 at $p = 1$ | `w_eq_sum_choose_of_refinedCapOnes`, `sum_cap_eq_of_coloredTotalCapacity` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2501_09931
lake exe axioms --module Papers.arxiv_2501_09931
```

## Formalization Notes

- **Figure 1 (`fig1`, `main.tex:79` vs `main.tex:65, 86, 89`, `arXiv:2501.09931v1`)**: The prose (`main.tex:65`) and caption (`main.tex:89`) state that Figure 1 illustrates a composition $\pi \in \mathcal{C}_{30}$ with $15$ parts and $\mathrm{cap}(\pi) = 10$, and `main.tex:86` shades cell `(11, 2)` at `(110, 20)` as a water cell. However, `main.tex:79` draws `\multiput(110,0)(0,10){3}{\ccc}` (`3` bargraph cells at column `11`), so the literal `\picture` column-height list `[1, 2, 3, 2, 4, 1, 1, 2, 3, 2, 1, 3, 3, 2, 1]` (`Papers.arxiv_2501_09931.fig1RawComposition`) sums to `31`, has capacity `9`, and places `(11, 2)` inside the bargraph rather than in `waterCells`, as proved in `Papers.arxiv_2501_09931.fig1RawComposition_counterexample`. The formalization repairs the 12th part from `3` to `2` in `Papers.arxiv_2501_09931.fig1Composition` (`[1, 2, 3, 2, 4, 1, 1, 2, 3, 2, 1, 2, 3, 2, 1] : Composition 30`), restoring `cap = 10` (`cap_fig1Composition`) and `(11, 2) ∈ waterCells fig1Composition`.
