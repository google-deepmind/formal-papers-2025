# Function-Correcting Codes for $b$-Symbol Read Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Anamika Singh, Abhay Kumar Singh, and Eitan Yaakobi,
> *"Function-Correcting Codes for $b$-Symbol Read Channels"*,
> `arXiv:2503.12894v1` (2025).

## Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and figure
witnesses from Sections 1–8 and the Appendix of `arXiv:2503.12894v1` are formalized inside
`namespace Papers.arxiv_2503_12894` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Where boundary hypotheses or printed formulas in `arXiv:2503.12894v1` admit
counterexamples under the paper's standing assumptions, both the sharp amended theorem and a
compiling counterexample are proved in Lean and documented in `## Formalization Notes`.

Codewords, $b$-symbol read vectors, $b$-symbol weights/distances/spheres/balls, systematic
encoders, generalized Hadamard matrices, $q$-ary entropy, and Kullback–Leibler divergence are
expressed directly on canonical shared carriers (`TauCeti.bSymbolRead`, `TauCeti.bSymbolWeight`,
`TauCeti.bSymbolDist`, `TauCeti.bSymbolSphere`, `TauCeti.bSymbolBall`,
`TauCeti.IsSystematicEncoder`, `TauCeti.mkSystematicEncoder`, `Matrix.IsGeneralizedHadamard`,
`SimpleGraph`, `Real.qaryEntropyBase`, and `InformationTheory.binaryKLDiv`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2503.12894v1`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Root re-export | [`Papers/arxiv-2503.12894.lean`](Papers/arxiv_2503_12894/) | Publicly re-exports all submodules below |
| Sec. 2: $b$-Symbol Read Channels & Irregular Codes | [`Basic.lean`](Papers/arxiv_2503_12894/Basic.lean) | `disjoint_bSymbolRead_balls_iff_le_bSymbolMinDist`, `lemma_2_1`, `prop_2_1`, `prop_2_2`, `example_2_1`, `lemma_2_4`, `bSymbol_singleton_bound`, `IsIrregularDistCode`, `IsIrregularBSymbolCode`, `constOffDiagMatrix`, `minIrregularHammingLength`, `minIrregularBSymbolLength` |
| Appendix: Cyclic Run Enumeration $D_j(k, l, L_j)$ | [`CyclicRuns.lean`](Papers/arxiv_2503_12894/CyclicRuns.lean) | `threeSymbolRunCount`, `appendix_threeSymbolRunCount_eq_categories`, `appendix_category3_discrepancy`, `card_subsets_with_runs` |
| Sec. 2, Prop. 2.5: $3$-Symbol Sphere & Ball Volumes | [`ThreeSymbolBall.lean`](Papers/arxiv_2503_12894/ThreeSymbolBall.lean) | `prop_2_3_sphere`, `prop_2_3_ball` |
| Sec. 3.1–3.3: FCBC Definitions, Function Graphs & Distance Matrices | [`Defs.lean`](Papers/arxiv_2503_12894/Defs.lean) | `IsBSymbolFCC`, `optimalBSymbolFCCRedundancy`, `functionDepGraph`, `gammaBSymbolFCC`, `gammaBSymbolFCC_eq_optimalBSymbolFCCRedundancy`, `bSymbolDistMatrix₁`, `bSymbolDistMatrix₂`, `funcValBSymbolDist`, `funcBSymbolDistMatrix₁`, `funcBSymbolDistMatrix₂` |
| Sec. 3.2–3.3: Cyclic Splitting & General Redundancy Bounds | [`FunctionBounds.lean`](Papers/arxiv_2503_12894/FunctionBounds.lean) | `lemma_3_1`, `bSymbolDist_append_le`, `le_bSymbolDist_append`, `theorem_3_2`, `corollary_3_3_part1`, `corollary_3_3_part2`, `theorem_3_5` |
| Sec. 4 (Part 1): Plotkin, Gilbert–Varshamov, Reductions & Generalized Hadamard Bounds | [`IrregularBounds.lean`](Papers/arxiv_2503_12894/IrregularBounds.lean) | `lemma_4_1`, `lemma_4_1_mod_zero`, `lemma_4_1_mod_one`, `lemma_4_1_mod_gt_one`, `remark_4_2_plotkin_constOffDiag`, `remark_4_2_missing_D_counterexample`, `lemma_4_3`, `lemma_4_3_asymm`, `lemma_4_3_counterexample_asymm`, `remark_4_4_gv_constOffDiag`, `lemma_4_4`, `lemma_4_4_of_two_le`, `lemma_4_5`, `lemma_4_6`, `lemma_4_7`, `lemma_4_7_counterexample_small_M` |
| Sec. 4 (Part 2): Entropy–Pinsker Bounds & Matrix Monotonicity | [`IrregularAsymptotics.lean`](Papers/arxiv_2503_12894/IrregularAsymptotics.lean) | `lemma_4_8`, `lemma_4_8_of_sub_one_le`, `lemma_4_9`, `lemma_4_9_counterexample_small_M`, `lemma_4_10`, `corollary_4_11`, `corollary_4_12` |
| Sec. 5: $b$-Symbol Locally Binary Functions | [`LocallyBinary.lean`](Papers/arxiv_2503_12894/LocallyBinary.lean) | `funcBSymbolBall`, `IsLocallyBinaryBSymbol`, `locallyBinaryEncoder`, `isBSymbolFCC_locallyBinaryEncoder`, `lemma_5_1_upper`, `lemma_5_1`, `lemma_5_1_counterexample_const`, `lemma_5_1_binary_or_four` |
| Sec. 6: $b$-Symbol Weight Functions | [`WeightFunctions.lean`](Papers/arxiv_2503_12894/WeightFunctions.lean) | `wtVal`, `wtPrefixWord`, `lemma_6_1`, `lemma_6_2`, `example_6_1_B2`, `example_6_1_B1`, `example_6_1_B1_entry_0_4_discrepancy`, `corollary_6_1`, `corollary_6_1_denom_vanishes`, `corollary_6_2`, `lemma_6_3`, `weightFuncEncoder`, `construction_6_1` |
| Sec. 7–8 & Figs. 2–3: Weight Distribution Functions, Classical Comparison & Binary Graph Examples | [`WeightDistribution.lean`](Papers/arxiv_2503_12894/WeightDistribution.lean) | `bSymbolWeightDist`, `smod`, `weightDistEncoder`, `lem_7_1`, `cor_7_1`, `cor_7_1_nat`, `cor_7_1_counterexample_T_eq_k_add_one`, `sec8_singleton_redundancy_lower`, `sec8_spherePacking_product_le`, `sec8_comparison_when_dvd`, `sec8_comparison_general`, `sec8_comparison_counterexample_not_dvd`, `fig_2_isIndepSet`, `fig_3_isIndepSet`, `fig_3_printed_boxes_not_indep` |

Companion paper-independent generalized Hadamard matrix theory ($GH(q, \lambda)$ over arbitrary
finite groups) is formalized in
[`PaperLib/Combinatorics/HadamardMatrix/Generalized.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/HadamardMatrix/Generalized.lean).

## Formalization Notes

The items below record mathematical boundary conditions and formula discrepancies encountered while
formalizing Anamika Singh, Abhay Kumar Singh, and Eitan Yaakobi, *"Function-Correcting Codes for
$b$-Symbol Read Channels"* (`arXiv:2503.12894v1`), together with compiling counterexamples on the
paper's canonical carriers satisfying all standing assumptions ($q \ge 2$, $2 < b < k$,
$t > \lfloor (b - 1)/2 \rfloor$) and the corresponding amended statements.

1. **Appendix (`main.tex`, lines 1274–1275) — Category 3 binomial factors in the derivation of $D_j(k, l, L_j)$**:
   - *Source statement (`arXiv:2503.12894v1`)*: In Category 3 (where an unoccupied run wraps around
     the ends of $\{0, \dots, k-1\}$), the text writes $\binom{L_j}{j}$ for choosing the $j$
     size-$1$ unoccupied runs and $\binom{k - l - L_j - 1}{L_j - j}$ for dividing the remaining
     $k - l - j$ unoccupied positions among the $L_j - j + 1$ remaining unoccupied pieces (with two
     boundary pieces merging into one wrap-around run of total size $\ge 2$), and claims the sum
     $2\,\text{Cat}_1 + \text{Cat}_2 + \text{Cat}_3$ equals
     $D_j(k, l, L_j) = \frac{k}{L_j}\binom{l-1}{L_j-1}\binom{k-l-L_j-1}{L_j-j-1}\binom{L_j}{j}$.
   - *Discrepancy*: Of the $L_j$ cyclic unoccupied runs, the single wrap-around run has two
     nonempty boundary pieces and therefore total size $\ge 2$, leaving $L_j - 1$ interior runs
     from which to choose the $j$ size-$1$ runs, i.e., $\binom{L_j - 1}{j}$ rather than
     $\binom{L_j}{j}$; and dividing $k - l - j$ elements into the $2$ positive boundary pieces plus
     $L_j - 1 - j$ interior runs of size $\ge 2$ yields $\binom{k - l - L_j}{L_j - j}$ rather than
     $\binom{k - l - L_j - 1}{L_j - j}$. Notably, the closed-form expression $D_j(k, l, L_j)$
     stated in Proposition 2.5 and on the right-hand side of line 1275 is exact; only the
     intermediate Category 3 summand has shifted indices. At $(k, l, L_j, j) = (7, 2, 2, 1)$
     ($k = 7 > 3$), $D_1(7, 2, 2) = 7$, whereas the printed sum evaluates to $2 \cdot 2 + 0 + 4 = 8$.
   - *Lean counterexample & amended theorem*:
     `Papers.arxiv_2503_12894.appendix_category3_discrepancy`,
     `Papers.arxiv_2503_12894.appendix_threeSymbolRunCount_eq_categories`, and
     `Papers.arxiv_2503_12894.card_subsets_with_runs` in [`CyclicRuns.lean`](Papers/arxiv_2503_12894/CyclicRuns.lean).

2. **Section 4, Remark 4.2 (`main.tex`, lines 707–708) — Omitted factor $D$ in the constant-distance Plotkin bound**:
   - *Source statement (`arXiv:2503.12894v1`)*: Taking $[\mathbf{B}]_{ij} = D$ for $i \neq j$ in
     Lemma 4.1 gives $N_b(M, D) \ge \frac{q^b(M - 1)}{M(q^b - 1)}$.
   - *Discrepancy*: Specializing $\sum_{i < j} B_{ij} = \binom{M}{2} D$ in Lemma 4.1 yields
     $N_b(M, D) \ge \frac{q^b(M - 1) D}{M(q^b - 1)}$ (for every $M, D \in \mathbb{N}$); the printed
     right-hand side omits the factor $D$. Over $\mathbb{F}_2$ ($q = 2$) with $b = 3$, $M = 8$, and
     $D = 0$, $N_3(8, 0) = 0$ while $\frac{2^3(8 - 1)}{8(2^3 - 1)} = 1 > 0$.
   - *Lean counterexample & amended theorem*:
     `Papers.arxiv_2503_12894.remark_4_2_missing_D_counterexample` and
     `Papers.arxiv_2503_12894.remark_4_2_plotkin_constOffDiag` in
     [`IrregularBounds.lean`](Papers/arxiv_2503_12894/IrregularBounds.lean).

3. **Section 4, Lemma 4.3 (`main.tex`, lines 712–717) — Symmetry (or symmetrization) of the distance matrix $\mathbf{B}$**:
   - *Source statement (`arXiv:2503.12894v1`)*: For any $\mathbf{B} \in \mathbb{N}_0^{M \times M}$
     and permutation $\sigma$, $N_b(\mathbf{B}) \le \min\{r \mid q^r > \max_j \sum_{i < j}
     \lvert \mathcal{B}_r^b([\mathbf{B}]_{\sigma(i)\sigma(j)} - 1)\rvert\}$.
   - *Discrepancy*: Definition 2.4 / Section 3.2 requires $d_b(\boldsymbol{p}_i, \boldsymbol{p}_j)
     \ge [\mathbf{B}]_{ij}$ for all ordered pairs $i \neq j$, whereas the greedy sum in Lemma 4.3
     only inspects the upper-triangular entries $[\mathbf{B}]_{\sigma(i)\sigma(j)}$ ($i < j$). When
     $\mathbf{B}$ is symmetric (as for all distance matrices $\mathbf{B}_f^{(1)}$ and
     $\mathbf{B}_f^{(2)}$ in the paper), $[\mathbf{B}]_{\sigma(i)\sigma(j)} =
     [\mathbf{B}]_{\sigma(j)\sigma(i)}$ and the statement holds verbatim; for asymmetric
     $\mathbf{B} = \bigl(\begin{smallmatrix}0 & 0\\ 4 & 0\end{smallmatrix}\bigr)$ over
     $\mathbb{F}_2$ ($q = 2, b = 3, r = 1, \sigma = \mathrm{id}$), the upper-triangular sum is
     $0 < 2^1$ while $N_3(\mathbf{B}) \ge 4$. Replacing $[\mathbf{B}]_{\sigma(i)\sigma(j)}$ by
     $\max([\mathbf{B}]_{\sigma(i)\sigma(j)}, [\mathbf{B}]_{\sigma(j)\sigma(i)})$ handles arbitrary
     matrices.
   - *Lean counterexample & amended theorems*:
     `Papers.arxiv_2503_12894.lemma_4_3_counterexample_asymm`,
     `Papers.arxiv_2503_12894.lemma_4_3`, and `Papers.arxiv_2503_12894.lemma_4_3_asymm` in
     [`IrregularBounds.lean`](Papers/arxiv_2503_12894/IrregularBounds.lean).

4. **Section 4, Lemmas 4.8 & 4.10 and Corollaries 4.12 & 4.13 (`main.tex`, lines 790–794, 815–820, 828–836) — Omitted $M > q^{b-1}$ hypothesis from Lemma 4.6**:
   - *Source statement (`arXiv:2503.12894v1`)*: Lemma 4.8, Lemma 4.10, Corollary 4.12, and
     Corollary 4.13 invoke Lemma 4.6 ($N_b(M, D) \le N_H(M, D - b + 1)$ for $M > q^{b-1}$ and
     $D \ge b$) to deduce upper bounds on $N_b(M, D)$ and $N_b(\mathbf{B})$ assuming only upper
     bounds on $M$ ($M \le \frac{q^2(D - b + 1)}{q - 1}$ or $M \le (D - b + 1)^2$), without
     carrying forward Lemma 4.6's lower bound $M > q^{b-1}$.
   - *Discrepancy*: Without $M > q^{b-1}$, the Hamming code length $\frac{q(D - b + 1)}{q - 1}$ or
     $\left\lfloor \frac{q(D - b)}{q(1 - \sqrt{\ln(D - b + 1)/(D - b + 1)}) - 1} \right\rfloor$
     can be strictly smaller than $D$, whereas any $b$-symbol code of size $M \ge 2$ and minimum
     $b$-symbol distance $D$ must have blocklength $r \ge d_b(p_0, p_1) \ge D$. (By contrast,
     Corollary 6.5 in Section 6 holds unconditionally without $k - b + 2 > q^{b-1}$ by combining
     Lemma 4.9 directly with Lemma 2.1 on the systematic codeword.) Specifically:
     - For Lemma 4.8: over $G = \mathbb{Z}_2$ ($q = 2$) with $\lambda = 1$ ($GH(2, 1)$), $b = 4$,
       $D = 4$, and $M = 2 \le 4$, the right-hand side is $\frac{2(4 - 4 + 1)}{2 - 1} = 2$, while
       $N_4(2, 4) \ge 4$.
     - For Lemma 4.10: over $\mathbb{F}_{11}$ ($q = 11$) with $b = 30$, $D = 39 \ge 9 + b$, and
       $M = 2 \le 10^2$, the right-hand side is $< 25$, while $N_{30}(2, 39) \ge 39$.
   - *Lean counterexamples & amended theorems*:
     `Papers.arxiv_2503_12894.lemma_4_7_counterexample_small_M`,
     `Papers.arxiv_2503_12894.lemma_4_7`, and `Papers.arxiv_2503_12894.lemma_4_7_div` in
     [`IrregularBounds.lean`](Papers/arxiv_2503_12894/IrregularBounds.lean);
     `Papers.arxiv_2503_12894.lemma_4_9_counterexample_small_M`,
     `Papers.arxiv_2503_12894.lemma_4_9`, `Papers.arxiv_2503_12894.corollary_4_11`, and
     `Papers.arxiv_2503_12894.corollary_4_12` in
     [`IrregularAsymptotics.lean`](Papers/arxiv_2503_12894/IrregularAsymptotics.lean).

5. **Section 5, Lemma 5.1 (`main.tex`, lines 858–860) — Omitted non-constancy condition $\lvert \operatorname{Im}(f)\rvert \ge 2$ for the lower bound**:
   - *Source statement (`arXiv:2503.12894v1`)*: For any $2t$-$b$-locally binary function $f$ with
     $t > b - 1$, $2(t - b + 1) \le r_b^f(k, t) \le 2t - b + 1$.
   - *Discrepancy*: The upper bound $r_b^f(k, t) \le 2t - b + 1$ holds for every $2t$-$b$-locally
     binary function, whereas the lower bound $2(t - b + 1) \le r_b^f(k, t)$ invokes Corollary 3.3,
     which requires $\lvert \operatorname{Im}(f)\rvert \ge 2$. Any constant function satisfies
     $\lvert B_b^f(\boldsymbol{x}, 2t)\rvert = 1 \le 2$ and has $r_b^f(k, t) = 0$ (as noted in
     Theorem 3.2, line 507). Over $\mathbb{F}_2$ ($q = 2$) with $b = 3, k = 4, t = 3$ ($2 < 3 < 4$,
     $t = 3 > 1$), the constant zero function is $6$-$3$-locally binary with
     $r_3^f(4, 3) = 0 < 2(3 - 3 + 1) = 2$.
   - *Lean counterexample & amended theorems*:
     `Papers.arxiv_2503_12894.lemma_5_1_counterexample_const`,
     `Papers.arxiv_2503_12894.lemma_5_1_upper`, and
     `Papers.arxiv_2503_12894.lemma_5_1` in [`LocallyBinary.lean`](Papers/arxiv_2503_12894/LocallyBinary.lean).

6. **Section 6, Figure 3 (`main.tex`, lines 897–902, `fig_3.png`) — Highlighted red boxes in $G_{wt_3}^3(4, 2, 2)$**:
   - *Source statement (`arXiv:2503.12894v1`)*: Figure 3 highlights 16 vertices in red boxes and
     states that they form an independent set of size 16 in $G_{wt_3}^3(4, 2, 2)$ ($k = 4, t = 2,
     r = 2, b = 3$ over $\mathbb{F}_2$).
   - *Discrepancy*: In `fig_3.png`, the vertices `000000` ($\boldsymbol{x} = 0000, \boldsymbol{p} = 00$)
     and `000110` ($\boldsymbol{x} = 0001, \boldsymbol{p} = 10$) are both highlighted in red (and
     input `0101` has two red boxes `010100`, `010110` while `0110` has none), yet
     $wt_3(0000) = 0 \neq 3 = wt_3(0001)$ and $d_3(000000, 000110) = 4 < 5 = 2t + 1$, so the two
     vertices are adjacent in $G_{wt_3}^3(4, 2, 2)$. Nonetheless, $G_{wt_3}^3(4, 2, 2)$ does admit
     a size-16 independent set (`fig_3_witness`).
   - *Lean counterexample & repaired witness*:
     `Papers.arxiv_2503_12894.fig_3_printed_boxes_not_indep`,
     `Papers.arxiv_2503_12894.fig_3_witness`, `Papers.arxiv_2503_12894.fig_3_isIndepSet`, and
     `Papers.arxiv_2503_12894.fig_3_ncard` in [`WeightDistribution.lean`](Papers/arxiv_2503_12894/WeightDistribution.lean).

7. **Section 6, Example 6.3 (`main.tex`, lines 1020–1029) — Corner entries of $B_{wt_3}^{(1)}(3, \boldsymbol{x}_0, \dots, \boldsymbol{x}_4)$**:
   - *Source statement (`arXiv:2503.12894v1`)*: For $q = 2, k = 6, b = 3, t = 3$, the displayed
     $5 \times 5$ matrix $B_{wt_3}^{(1)}(3, \boldsymbol{x}_0, \dots, \boldsymbol{x}_4)$ prints $1$
     in the $(0, 4)$ and $(4, 0)$ corner positions (1-indexed $(1, 5)$ and $(5, 1)$).
   - *Discrepancy*: By Definition 3.4 and Lemma 6.2, for $i = 0$ and $j = 4$,
     $[2t - 2b + 3 - \lvert i - j\rvert]^+ = [6 - 6 + 3 - 4]^+ = [-1]^+ = 0$.
   - *Lean counterexample & amended theorem*:
     `Papers.arxiv_2503_12894.example_6_1_B1_entry_0_4_discrepancy` and
     `Papers.arxiv_2503_12894.example_6_1_B1` in [`WeightFunctions.lean`](Papers/arxiv_2503_12894/WeightFunctions.lean).

8. **Section 6, Corollary 6.4 (`main.tex`, lines 1033–1036) — Omitted $b \le t + 2$ condition for positive denominator $t - b + 3$**:
   - *Source statement (`arXiv:2503.12894v1`)*: Assuming only $k > t$,
     $r_b^{wt_b}(k, t) \ge \frac{5 q^b (t - b + 2)(t - b + 1)}{3(q^b - 1)(t - b + 3)}$.
   - *Discrepancy*: Extracting the leading principal submatrix of order $t - b + 3$ requires
     $t - b + 3 \ge 1$ ($b \le t + 2$). Under the paper's standing assumptions $2 < b < k$ and
     $t > \lfloor (b - 1)/2 \rfloor$, taking $q = 2, b = 6, k = 7, t = 3$ ($3 > \lfloor 5/2\rfloor = 2$,
     $7 > 3$) or $q = 2, b = 7, k = 8, t = 4$ ($4 > \lfloor 6/2\rfloor = 3$, $8 > 4$) gives a
     strictly positive numerator ($640$ and $1280$ respectively) divided by the vanishing
     denominator $3(q^b - 1)(t - b + 3) = 0$.
   - *Lean counterexample & amended theorem*:
     `Papers.arxiv_2503_12894.corollary_6_1_denom_vanishes` and
     `Papers.arxiv_2503_12894.corollary_6_1` in [`WeightFunctions.lean`](Papers/arxiv_2503_12894/WeightFunctions.lean).

9. **Section 7, Corollary 7.3 (`main.tex`, lines 1198–1200) — Trivial single-step case $T = k + 1$ and superscript notation**:
   - *Source statement (`arXiv:2503.12894v1`)*: For $k \ge b$, $t \ge 1$,
     $T \ge \lfloor (b + 2)/2 \rfloor$, $T \mid (k + 1)$, and $T \ge 2t + 1$,
     $2(t - b + 1) \le r_b^{\Delta_b^t}(k, t) \le 2t$ (where $\Delta_b^t$ is a typographical
     variant of $\Delta_b^T$).
   - *Discrepancy*: The lower bound $2(t - b + 1)$ is deduced from Corollary 3.3, which requires
     $\lvert \operatorname{Im}(\Delta_b^T) \rvert \ge 2$. Because $T \mid (k + 1)$, the choice
     $T = k + 1$ satisfies all stated hypotheses whenever $k + 1 \ge 2t + 1$, yet
     $wt_b(\boldsymbol{x}) \le k < k + 1 = T$ for every $\boldsymbol{x} \in \mathbb{F}_q^k$, making
     $\Delta_b^{k+1}(\boldsymbol{x}) \equiv 0$ constant with $r_b^{\Delta_b^{k+1}}(k, t) = 0$. Over
     $\mathbb{F}_2$ ($q = 2$) with $b = 3, k = 6, t = 3, T = 7$ ($2 < 3 < 6$, $t = 3 > 1$,
     $7 \ge 2$, $7 \mid 7$, $7 \ge 7$), $r_3^{\Delta_3^7}(6, 3) = 0 < 2(3 - 3 + 1) = 2$. Adding
     $T \le k$ (equivalently $E = (k + 1)/T \ge 2$) ensures $\Delta_b^T(\mathbf{0}) = 0$ and
     $\Delta_b^T(\mathbf{1}) \ge 1$, restoring the lower bound for all $t \ge 1$.
   - *Lean counterexample & amended theorems*:
     `Papers.arxiv_2503_12894.cor_7_1_counterexample_T_eq_k_add_one`,
     `Papers.arxiv_2503_12894.cor_7_1`, and `Papers.arxiv_2503_12894.cor_7_1_nat` in
     [`WeightDistribution.lean`](Papers/arxiv_2503_12894/WeightDistribution.lean).

10. **Section 8 (`main.tex`, line 1251) — Omitted divisibility $b \mid t$ in the $k > 2^{2b} - 2t - 1 + b$ crossover threshold**:
    - *Source statement (`arXiv:2503.12894v1`)*: Fixing $q = 2$ and taking
      $k > 2^{2b} - 2t - 1 + b$ implies $\lfloor t/b \rfloor \log_2(k + 2t + 1 - b) > 2t - 1$.
    - *Discrepancy*: Since $k > 2^{2b} - 2t - 1 + b \iff \log_2(k + 2t + 1 - b) > 2b$, multiplying
      by $\lfloor t/b \rfloor$ gives $2b \lfloor t/b \rfloor$, which equals $2t$ when $b \mid t$
      but can be as small as $2(t - b + 1)$ when $b \nmid t$. At $b = 3, t = 5$, and $k = 57$ or
      $k = 60$ ($2 < 3 < k$, $t = 5 > 1$, and $k > 2^6 - 10 - 1 + 3 = 56$),
      $\lfloor 5/3 \rfloor \log_2(k + 8) = \log_2(k + 8) < 7 < 9 = 2t - 1$. Either assuming
      $b \mid t$ with $k > 2^{2b} - 2t - 1 + b$ or taking $k > 2^{2t} - 2t - 1 + b$ for general
      $t \ge b$ ensures the strict inequality.
    - *Lean counterexample & amended theorems*:
      `Papers.arxiv_2503_12894.sec8_comparison_counterexample_not_dvd`,
      `Papers.arxiv_2503_12894.sec8_comparison_when_dvd`, and
      `Papers.arxiv_2503_12894.sec8_comparison_general` in
      [`WeightDistribution.lean`](Papers/arxiv_2503_12894/WeightDistribution.lean).

## Source & Attribution

- **Title**: *Function-Correcting Codes for b-Symbol Read Channels*
- **Authors**: Anamika Singh, Abhay Kumar Singh, Eitan Yaakobi
- **Source**: <https://arxiv.org/abs/2503.12894> (`arXiv:2503.12894v1`, submitted 2025-03-17)
- **Copyright**: Copyright (c) 2025 Anamika Singh, Abhay Kumar Singh, Eitan Yaakobi
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>). Provided without warranties as stated
  in Section 5 of the CC BY 4.0 legal code.
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization adapted from
  `arXiv:2503.12894v1`, translating the mathematical definitions, constructions, statements, and
  proofs into machine-checked Lean 4 code. No endorsement by the original authors is implied.
