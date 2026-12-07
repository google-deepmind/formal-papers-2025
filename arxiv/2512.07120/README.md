# Chromatic Feature Vectors for 2-Trees (`arXiv:2512.07120v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Chromatic Feature Vectors for 2-Trees: Exact Formulas for Partition Enumeration with Network Applications* (`arXiv:2512.07120v1`). All definitions, theorems, corollaries, remarks, OEIS initial segments, concrete graph examples, and counterexamples in the compiled manuscript are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Chromatic Feature Vectors for 2-Trees: Exact Formulas for Partition Enumeration with Network Applications*
- **Author(s)**: Julian Allagan, Gabrielle Morgan, Shawn Langley, Rogelio Lopez-Bonilla, Vladimir Deriglazov
- **Copyright**: Copyright © 2025 Julian Allagan, Gabrielle Morgan, Shawn Langley, Rogelio Lopez-Bonilla, Vladimir Deriglazov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.07120 (`arXiv:2512.07120v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2512_07120` across the 9 concrete submodules under `Papers/arxiv_2512_07120/`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2512_07120.Defs` | Theta graphs $\Theta_n$, fan graphs $\Phi_n$, `SimpleGraph.IsTwoTree` proofs, bichromatic triangle colorings/partitions, feature vectors $\mathcal{F}(G)$, isomorphism invariance, falling-factorial polynomial identity |
| `Papers.arxiv_2512_07120.Combinatorics` | `Finpartition` Stirling/Bell bridges, closed forms for $S(n,2), S(n,3), S(n,4)$, signed-top binomial `intChoose`, coefficients $a_{m,t}$, Fibonacci polynomials $F_\ell(x)$, and $A_r$ |
| `Papers.arxiv_2512_07120.Classical` | Classical chromatic polynomial $X(X-1)(X-2)^{n-2}$ and uniformity for all 2-trees (Proposition 1), sharp repair $r_k^{\text{classic}}(G) = S(n-2, k-2)$, and counterexamples to the printed `main.tex:131–132` formulas |
| `Papers.arxiv_2512_07120.Theta` | Theorem 2, Algorithm 1, Corollary 3 (Bell sum $2^{n-2} + B_{n-2}$), Corollary 4 ($k = 3, 4, n-1$), and the boundary counterexample at $n = 3$ for $r_{n-1}(\Theta_n)$ |
| `Papers.arxiv_2512_07120.PathIndep` | Path independent sets, Fibonacci count $F_{m+2}$, complement blocks, and Lemma 6 for $a_{m,t}$ |
| `Papers.arxiv_2512_07120.Fan` | Theorem 5, Proposition 7, and Proposition 8 (Total Partition Count Bell-number identity) |
| `Papers.arxiv_2512_07120.FanClosedForms` | Lemma 11, Corollaries 9, 10, 12, and 13, OEIS A390491 / A390130 / A390131 evaluations (Remarks 1–3), Binet-type exponential forms (Remark 4), and Kotesovec's radical formula for $r_4(\Phi_n)$ |
| `Papers.arxiv_2512_07120.EarAttachment` | Ear-attachment graph construction `attachEar`, 2-tree preservation, and exact filtered/unfiltered ear-attachment partition recurrences |
| `Papers.arxiv_2512_07120.Witnesses` | Section 1 separation example ($\Theta_5$ vs. $\Phi_5$), non-isomorphic 2-tree counterexamples at $n = 6$ and $n = 7$, and joint-hypothesis non-vacuity witness |

## Correspondence with `main.tex`

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2512_07120.*`) | Notes |
| :--- | :--- | :--- |
| Section 1 separation example (`main.tex:61`, `147`) | `chromaticFeatureVector_thetaGraph_five`, `chromaticFeatureVector_fanGraph_five`, `thetaGraph_five_fanGraph_five_distinguished` | $\mathcal{F}(\Theta_5) = [0, 9, 3, 1, 0] \ne [0, 8, 4, 0, 0] = \mathcal{F}(\Phi_5)$ while classical polynomials and partition vectors coincide |
| Section 1 non-completeness counterexamples (`main.tex:59`) | `modifiedFan6`, `modifiedFan7A`, `modifiedFan7B`, `isTwoTree_modifiedFan6`, `isTwoTree_modifiedFan7A`, `isTwoTree_modifiedFan7B`, `not_iso_fanGraph6_modifiedFan6`, `not_iso_modifiedFan7A_modifiedFan7B`, `counterexample_non_complete_n6`, `counterexample_non_complete_n7` | Exact non-isomorphic 2-tree pairs on $n = 6$ (feature vector $[0, 13, 11, 1, 0, 0]$) and $n = 7$ (feature vector $[0, 21, 27, 5, 0, 0, 0]$) |
| Definition 1: Graph Families (`main.tex:74–78`) | `thetaGraph`, `isTwoTree_thetaGraph`, `fanGraph`, `isTwoTree_fanGraph` | Verified `SimpleGraph.IsTwoTree` from `PaperLib.Combinatorics.SimpleGraph.KTree` |
| Definition 2: Chromatic Feature Vector (`main.tex:82–88`, `114`) | `IsBichromaticTriple`, `isBichromaticTriple_iff_card_eq_two`, `IsBichromaticTriangleColoring`, `IsBichromaticTrianglePartition`, `bichromaticPartitionCount`, `chromaticFeatureVector`, `iso_bichromaticPartitionCount_eq`, `iso_chromaticFeatureVector_eq` | Exact partition count $r_k(G)$ and vector $\mathcal{F}(G)$ with isomorphism invariance |
| Definition 3: Bichromatic Triangle Coloring Polynomial (`main.tex:92–98`) | `bichromaticColoringCount`, `bichromaticColoringPolynomial`, `eval_bichromaticColoringPolynomial`, `bichromaticColoringCount_eq_sum_descFactorial` | Exact falling-factorial expansion $P_G(k) = \sum_{j=1}^n r_j(G)\, k^{(j)}$ |
| Definitions 4–5: Stirling & Fibonacci Numbers (`main.tex:102–112`) | `Nat.stirlingSecond`, `Nat.fib`, `card_finpartition_parts_eq`, `bell_eq_sum_stirlingSecond`, `card_pathIndepSets` | Reuses Mathlib's canonical `Nat.stirlingSecond`, `Nat.bell`, and `Nat.fib` |
| Proposition 1 (`main.tex:121–137`) | `classicalChromaticPolynomial_of_isTwoTree`, `colorPartitionCount_of_isTwoTree`, `colorPartitionCount_three_of_isTwoTree`, `classical_uniformity_of_isTwoTree`, `prop_classical_k3_counterexample`, `prop_classical_k3_disproof`, `prop_classical_k4_counterexample` | Part 1 faithful; Part 2 repaired to $S(n-2, k-2)$ with counterexamples (see Formalization Notes) |
| Theorem 2 (`main.tex:154–166`) | `bichromaticPartitionCount_thetaGraph`, `bichromaticPartitionCount_thetaGraph_one`, `_two`, `_ge_three`, `_of_ge` | Exact piecewise formula for $r_k(\Theta_n)$ ($n \ge 3$) |
| Algorithm 1 (`main.tex:184–201`) | `computeThetaFeatureVector`, `computeThetaFeatureVector_eq` | Direct closed-form evaluator verified equal to `chromaticFeatureVector (thetaGraph n)` |
| Corollary 3 (`main.tex:209–215`) | `sum_bichromaticPartitionCount_thetaGraph`, `sum_bichromaticPartitionCount_thetaGraph_eq_bell` | $\sum_{k=2}^{n-1} r_k(\Theta_n) = 2^{n-2} + B_{n-2}$ ($n \ge 3$) |
| Corollary 4 (`main.tex:219–227`) | `bichromaticPartitionCount_thetaGraph_three`, `bichromaticPartitionCount_thetaGraph_four`, `bichromaticPartitionCount_thetaGraph_sub_one`, `cor_theta_sub_one_counterexample_three` | $k = 3, 4$ faithful for $n \ge 3$; $k = n - 1$ repaired to $n \ge 4$ with $n = 3$ counterexample (see Formalization Notes) |
| Theorem 5 (`main.tex:236–248`) | `bichromaticPartitionCount_fanGraph`, `bichromaticPartitionCount_fanGraph_one`, `_two`, `_of_ge`, `bichromaticPartitionCount_fanGraph_eq_sum_indep` | Generalized to $n \ge 3$ (covering the paper's $n \ge 4$) |
| Lemma 6 (`main.tex:260–266`) | `fanBlockCount`, `card_pathIndepSets_complBlockCount_eq` | Exact count $a_{m,t}$ of independent sets on $P_m$ with $t$ complement blocks |
| Proposition 7 (`main.tex:272–279`) | `bichromaticPartitionCount_fanGraph_eq_sum` | $r_k(\Phi_n) = \sum_{t=k-1}^{n-1} a_{n-1,t} S(t, k-1)$ for $n \ge 3, k \ge 2$ |
| Proposition 8: Total Partition Count (`main.tex:285–291`) | `sum_bichromaticPartitionCount_fanGraph_eq_bell` | $\sum_{k=2}^{n-1} r_k(\Phi_n) = \sum_{t=1}^{n-1} a_{n-1,t} B_t$ ($n \ge 3$) |
| Corollary 9 (`main.tex:313–320`) | `cor_fan_k2` | $r_2(\Phi_n) = \sum_{t=1}^{n-1} a_{n-1,t} = F_{n+1}$ ($n \ge 3$) |
| Corollary 10 (`main.tex:353–359`) | `cor_fan_k3_int`, `cor_fan_k3` | $r_3(\Phi_n) = 3 \cdot 2^{n-3} - F_{n+1}$ ($n \ge 3$) |
| Lemma 11 (`main.tex:383–407`) | `fibPolyEval`, `sum_choose_mul_pow_eq_fibPolyEval`, `sigmaSum_eq_mul_fanPolyA` | Binomial–Fibonacci-polynomial identity and $\Sigma_r = r A_r$ over any `Semiring` for all $m \in \mathbb{N}$ |
| Definition 6 & Remark 1: $A_r$ and OEIS A390491 (`main.tex:419–429`) | `fanPolyA`, `fanPolyA_at_one`, `fanPolyA_at_two` | $A_1 = F_{m+2}$ (A000045) and $A_2 = 3 \cdot 2^{m-2}$ (A007283) |
| Corollary 12 (`main.tex:431–438`) | `two_mul_bichromaticPartitionCount_fanGraph_four_int`, `cor_fan_k4` | $r_4(\Phi_n) = \frac{1}{2}(A_3 - 2 A_2 + A_1)$ ($n \ge 4$; integer form holds for $n \ge 3$) |
| Remark 2: OEIS A390130 & Kotesovec formula (`main.tex:455–470`) | `oeis_A390130_initial_values`, `kotesovec_fanGraph_four` | Initial values $1, 5, 19, 61, 180, 500, 1335, 3459$ and full radical exponential formula for $n \ge 6$ |
| Corollary 13 (`main.tex:472–487`) | `six_mul_bichromaticPartitionCount_fanGraph_five_int`, `cor_fan_k5` | $r_5(\Phi_n) = \frac{1}{6}(A_4 - 3 A_3 + 3 A_2 - A_1)$ ($n \ge 5$; integer form holds for $n \ge 3$) |
| Remark 3: OEIS A390131 (`main.tex:504–510`) | `oeis_A390131_initial_values` | Initial values $1, 6, 29, 114, 410, 1366, 4341, 13264$ for $n = 8, \dots, 15$ |
| Remark 4: Binet-type exponential forms (`main.tex:512–522`) | `binetAlpha`, `binetBeta`, `binet_fibPolyEval`, `binet_fanPolyA` | Exact Binet representations of $F_\ell(r)$ and $A_r$ for $1 + 4 r > 0$ |

## Upstream Reuse

The formalization builds directly on canonical `PaperLib` and `Mathlib` definitions:
- `PaperLib.Combinatorics.SimpleGraph.KTree` (`SimpleGraph.IsTwoTree`, `SimpleGraph.IsKTree`, `SimpleGraph.Iso.isTwoTree_iff`, `SimpleGraph.isKTree_top_of_card`).
- `PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs` (`SimpleGraph.colorPartitionCount`, `SimpleGraph.colorPartitionCount_eq_card_finpartition`).
- `Mathlib` (`SimpleGraph`, `SimpleGraph.pathGraph`, `Finpartition`, `Nat.stirlingSecond`, `Nat.bell`, `Nat.fib`, `descPochhammer`, `Polynomial`, `Real.sqrt`).

## Formalization Notes

During formalization of `arXiv:2512.07120v1`, two statements in the compiled manuscript required minor repairs, each accompanied by explicit counterexamples and the sharp corrected statement proved under standard Lean axioms:

1. **Proposition 1, Part 2 (`main.tex:129–134`, `arXiv:2512.07120v1`)**:
   - The chromatic polynomial formula $P_n^{\text{classic}}(x) = x(x - 1)(x - 2)^{n - 2}$ holds for every $n$-vertex 2-tree (`classicalChromaticPolynomial_of_isTwoTree`).
   - However, the printed falling-factorial coefficients $r_3^{\text{classic}}(n) = 2^{n-2}$ (`main.tex:131`) and $r_k^{\text{classic}}(n) = S(n - 2, k - 3) \cdot 2^{k - 2}$ for $4 \le k \le n$ (`main.tex:132`) do not match the expansion of $x(x - 1)(x - 2)^{n - 2}$: in a proper 3-coloring of a 2-tree, once the initial triangle's 3 colors are fixed, each subsequently added simplicial vertex is adjacent to an edge using 2 distinct colors and therefore has only $3 - 2 = 1$ remaining color choice (rather than 2 as stated at `main.tex:142`). Consequently, every $n$-vertex 2-tree ($n \ge 3$) has a unique proper 3-partition ($r_3^{\text{classic}}(G) = 1$, whereas $2^{n-2} \ge 2$), and in general $x(x - 1)(x - 2)^{n - 2} = \sum_{k=3}^n S(n - 2, k - 2)\, x^{(k)}$.
   - **Formalized counterexamples and sharp repair**: `prop_classical_k3_counterexample` ($K_3$ on 3 vertices has `colorPartitionCount = 1 ≠ 2^(3-2)`), `prop_classical_k3_disproof` (for every 2-tree $G$ on $n \ge 3$ vertices, `G.colorPartitionCount 3 = 1 ≠ 2^(n-2)`), `prop_classical_k4_counterexample` ($\Theta_4$ on 4 vertices has `colorPartitionCount 4 = 1 ≠ S(2,1) * 2^2 = 4`), and the sharp repaired formulas `poly_twoTree_eq_sum_stirlingSecond_descPochhammer`, `colorPartitionCount_of_isTwoTree`, `colorPartitionCount_three_of_isTwoTree`, and `classical_uniformity_of_isTwoTree`. Notice that the paper's motivation (that all $n$-vertex 2-trees share identical classical chromatic polynomials and identical classical partition vectors) remains completely true.

2. **Corollary 4, boundary case $n = 3$ for $r_{n-1}(\Theta_n)$ (`main.tex:224`, `arXiv:2512.07120v1`)**:
   - Under Section 4's standing assumption $n \ge 3$, Corollary 4 prints $r_{n-1}(\Theta_n) = S(n - 2, n - 2) = 1$. At $n = 3$, the index $k = n - 1 = 2$ falls in the $k = 2$ branch of Theorem 2 rather than the $k \ge 3$ branch, yielding $r_2(\Theta_3) = 2^1 + 1 = 3 \ne 1 = S(1, 1)$.
   - **Formalized counterexample and sharp repair**: `cor_theta_sub_one_counterexample_three` proves $r_{3-1}(\Theta_3) = 3 \ne 1$, and `bichromaticPartitionCount_thetaGraph_sub_one` proves $r_{n-1}(\Theta_n) = S(n - 2, n - 2) = 1$ for all $n \ge 4$.
