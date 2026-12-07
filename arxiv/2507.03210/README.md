# A Column Generation Approach to Exact Experimental Design (`arXiv:2507.03210`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A column generation approach to exact experimental design* by Selin
Ahipasaoglu, Stefano Cipolla, and Jacek Gondzio (`arXiv:2507.03210`).

## Source & Attribution

- **Title**: *A column generation approach to exact experimental design*
- **Author(s)**: Selin Ahipasaoglu, Stefano Cipolla, Jacek Gondzio
- **Copyright**: Copyright © 2026 Selin Ahipasaoglu, Stefano Cipolla, Jacek Gondzio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.03210 (`arXiv:2507.03210v2`, `Exact_D_Optimal_Revision.tex`, submitted 2026-05-15, updated 2026-05-18); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All sound mathematical definitions, algorithms, lemmas, theorems, remarks, and corollaries of
`arXiv:2507.03210` are formalized under standard Lean axioms (`propext`, `Classical.choice`, and
`Quot.sound`), with zero unproven conjectures or external axioms (the Section 5.3 unscaled
relative MIP gap nonnegativity inequality is disproved via counterexample and paired with
scale-consistent repairs; see `## Formalization Notes` below):

- **Exact and Continuous Experimental Design & MVEE Duality (Sections 1.1 & 3.1)**:
  Full-rank regression matrices $X \in \mathbb{R}^{n \times m}$, Fisher information matrices
  $X U X^{\top} = \sum_i u_i x_i x_i^{\top}$, the exact size-$N$ $D$-optimal design problem `(ED)`
  (and existence of exact $D$-optimal designs when $\mathrm{rank}(X) = n \le N$), the continuous
  limit relaxation `(MP)`, the minimum-volume enclosing ellipsoid (MVEE) dual `(DMP)`, exact and
  extended-real minimization of the Lagrangian $L_0(H, u)$ (Lemma 1), weak duality (Remark 2), KKT
  characterization, and strong primal-dual existence and uniqueness (Theorem 1).
- **Pure and Support-Eliminating Column Generation (Sections 3.2 & 3.3)**:
  Restricted master primal-dual problems `(RMP)`–`(DRMP)` on active column subsets $\bar{M}$,
  pricing violation $z(\bar{H}^*)$ and its zero-violation global optimality equivalence, Algorithm 1
  and its convergence in at most $m$ iterations (Theorem 2), general single-column and batch-$n_0$
  $\lceil m / n_0 \rceil$ iteration bounds (Remark 3), the Harman–Pronzato support-elimination
  theorem via $h_n(\varepsilon)$ (reusing `PaperLib.Statistics.OptimalDesign.HarmanPronzato`),
  the three-region ellipsoid partition of $\mathbb{R}^n$ (Remark 4 and Figure 3), Algorithm 2 with
  Harman–Pronzato pruning and its finite termination at a global KKT optimum (Theorem 3), and the
  $\delta$-stopping optimality-gap bound $g_0(u^*) - g_0(u) \le n \log(1 + \delta) \le n \delta$.
- **Support-Restricted Local Search & Worst-Case Bounds (Sections 4 & 5.3)**:
  Equality of optimal values between `(MP)`–`(DMP)` on the full candidate set and on any optimal
  support $S = \mathrm{supp}(u^*)$, multiset Gram matrices $G = \sum_{i \in I} x_i x_i^{\top}$,
  existence of valid initial multisets on $S$ for $n \le N$, terminating greedy single-exchange
  (`localSearch`, Algorithm 3) and best-improvement (`bestLocalSearch`, Algorithm 4) procedures, the
  exact rank-two Sylvester determinant update, the stationary leverage exchange inequality (Lemma 2),
  the leverage bound $\tau_j \le \frac{n}{N - n + 1}$, the additive log-determinant bound (Lemma 3)
  and asymptotic ratio convergence as $N \to \infty$ (Remark 5), the multiplicative determinant
  guarantee $\det(G) \ge \bigl(\frac{N - n + 1}{N}\bigr)^n \det(X N U_E^* X^{\top})$
  (Corollary 1), the combined end-to-end `ColGen-LS` pipeline guarantee, and the Section 5.3
  relative MIP optimality gap analysis (see `## Formalization Notes` below).

Empirical wall-clock timing comparisons on synthetic Gaussian-mixture and UCI datasets in Section 5
are numerical experiments; all mathematical algorithms and analytical statements in Section 5
(Algorithm 4, `ColGen-LS`, and the relative MIP gap inequalities) are formalized.

## Module Overview

| Scope / Paper Section | Lean Module | Contents |
| :--- | :--- | :--- |
| Reusable library (`PaperLib`) | `PaperLib/Statistics/OptimalDesign/HarmanPronzato.lean` | Paper-independent Harman–Pronzato threshold $h_p(\varepsilon)$, directional-variance excess, spectral contact bound, support elimination, and four-point witness on `DiscreteDesign` |
| Shared definitions | `Papers/arxiv_2507_03210/Defs.lean` | Core types, objectives, feasibility/optimality predicates, `HPColumnGenState`, local-search predicates, and leverage functions |
| Section 1.1, Alg. 1–2 init | `Papers/arxiv_2507_03210/ExactDesign.lean` | Column/Fisher-matrix API, spanning criteria, `initCoreSubset`, exact `(ED)` problem, and `exists_isExactDOptimal` ($n \le N$) |
| Sections 1.1, 3.1 | `Papers/arxiv_2507_03210/Duality.lean` | Continuous `(MP)` & MVEE dual `(DMP)`, `DiscreteDesign` equivalence, Lagrangian minimization (Lemma 1), weak duality (Remark 2), KKT equivalence, strong duality & uniqueness (Theorem 1), and `initCoreWeights` |
| Sections 3.2, 3.3 | `Papers/arxiv_2507_03210/HarmanPronzato.lean` | Restricted master `(RMP)`–`(DRMP)`, pricing violations, strict objective ascent, Harman–Pronzato support-elimination bridges, and three-region ellipsoid partition (Remark 4, Figure 3) |
| Section 3.2 | `Papers/arxiv_2507_03210/PureColumnGen.lean` | Pure column generation (`pureColumnGen`, Algorithm 1), $m$-step convergence (Theorem 2), single-point & batch-$n_0$ $\lceil m / n_0 \rceil$ bounds (Remark 3), and core initialization |
| Section 3.3 | `Papers/arxiv_2507_03210/ColumnGeneration.lean` | Harman–Pronzato column generation (`hpColumnGen`, Algorithm 2), finite termination $< 2^{\|\kappa\|}$ at global KKT optimum (Theorem 3), and $\delta$-stopping optimality-gap bounds |
| Sections 4, 4.1, 5.3 | `Papers/arxiv_2507_03210/LocalSearchSupport.lean` | Support restriction, multiset Gram matrices, valid initial multiset existence, and terminating local search (Algorithms 3 & 4) |
| Section 4.1 | `Papers/arxiv_2507_03210/LocalSearch.lean` | Rank-two determinant identity, stationary leverage bounds (Lemma 2), worst-case guarantees (Lemma 3, Remark 5, Corollary 1), and $N \to \infty$ asymptotics |
| Section 5.3 | `Papers/arxiv_2507_03210/LocalSearchGap.lean` | End-to-end `ColGen-LS` pipeline guarantee (`exists_colGenLS_of_rank_eq`), unscaled and scale-consistent relative MIP optimality gaps, counterexample, and rational benchmarks |
| Umbrella | `Papers/arxiv_2507_03210.lean` | Public re-export of all paper modules (`namespace Papers.arxiv_2507_03210`) |

## Formalization Notes

### Normalization of the Relative MIP Optimality Gap in Section 5.3

- **Location**: Section 5.3 (*Exact D-optimal Design*), `Exact_D_Optimal_Revision.tex`, lines
  1127–1134 (`arXiv:2507.03210`, 2026-05-15).
- **Compiled statement**: For the output Gram matrix $G = \sum_{i \in I} x_i x_i^{\top}$ of
  Algorithm 4 (over a multiset $I$ of cardinality $N$), an optimal continuous design $u^*$ of `(MP)`
  ($\sum_{i=1}^m u^*_i = 1$), and an optimal exact design $u_E^*$ of `(ED)`, Section 5.3 defines
  $$\mathrm{gap} := \frac{\log(\det(X U^* X^{\top})) - \log(\det(G))}{\lvert \log(\det(X U^* X^{\top})) \rvert}$$
  and states both $\mathrm{gap} \ge 0$ and
  $$\mathrm{gap} \ge \frac{\log(\det(X U^* X^{\top})) - \log(\det(X N U_E^* X^{\top}))}{\lvert \log(\det(X U^* X^{\top})) \rvert}.$$
- **Analysis**: While the lower bound against $X N U_E^* X^{\top}$ holds as written because
  $0 < \det(G) \le \det(X N U_E^* X^{\top})$ (proved in
  `Papers.arxiv_2507_03210.rawRelativeGap_ge_bestRawGap`), the numerator compares the
  unit-simplex matrix $X U^* X^{\top}$ against the unnormalized size-$N$ matrix
  $G = N \cdot (X U_I X^{\top})$ without normalizing $G$ by $1/N$ or scaling $U^*$ by $N$. Since
  $\det(G) = N^n \det(\frac{1}{N} G)$, for $N > 1$ one can have $\det(G) > \det(X U^* X^{\top}) > 1$
  and hence $\mathrm{gap} < 0$.
- **Counterexample under standing assumptions**:
  `Papers.arxiv_2507_03210.rawRelativeGap_neg_counterexample` (`LocalSearchGap.lean`) constructs
  an explicit instance with $n = 2$, $m = 4$, and $N = 2 \in \{n, \dots, n + 10\}$ (satisfying full
  row rank $\mathrm{rank}(X) = 2$, Assumption 1, and $\log \det(X U^* X^{\top}) = \log 4 > 0$) where
  $X = [2e_1 \mid 2e_2 \mid e_1 \mid e_2]$, $u^* = u_E^* = (\tfrac{1}{2}, \tfrac{1}{2}, 0, 0)$, and
  Algorithm 4 (`bestLocalSearch`) on $S = \{0, 1\}$ outputs $I = \{0, 1\}$ with $G = 4 I_2$
  ($\det G = 16$), yielding $\mathrm{gap} = \frac{\log 4 - \log 16}{\lvert \log 4 \rvert} = -1 < 0$.
- **Scale-consistent formulations**: Replacing $G$ by $\frac{1}{N} G$ (matching Lemma 3,
  `Papers.arxiv_2507_03210.normalizedRelativeGap`) or replacing $X U^* X^{\top}$ by
  $X (N U^*) X^{\top}$ (matching Corollary 1, `Papers.arxiv_2507_03210.scaledRelativeGap`)
  restores $0 \le \mathrm{bestGap} \le \mathrm{gap}$, proved in
  `Papers.arxiv_2507_03210.normalizedRelativeGap_bounds` and
  `Papers.arxiv_2507_03210.scaledRelativeGap_bounds`.
- **Downstream results not formalized**: None (the unscaled nonnegativity inequality
  $\mathrm{gap} \ge 0$ in Section 5.3 is an unnumbered inline statement with no dependent theorems;
  the companion exact-design lower bound holds as written and is proved in
  `Papers.arxiv_2507_03210.rawRelativeGap_ge_bestRawGap`).
