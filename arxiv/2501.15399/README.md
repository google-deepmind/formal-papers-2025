# Separable Property of the Joint Numerical Range of Quadratic Functions and Applications to the Smallest Enclosing Ball Problem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Van-Bong Nguyen and Huu-Quang Nguyen, *A new separable property of the
joint numerical range of quadratic functions and its applications to the Smallest Enclosing Ball
Problem* (`arXiv:2501.15399`).

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing Van-Bong Nguyen and
Huu-Quang Nguyen, *A new separable property of the joint numerical range of quadratic functions and
its applications to the Smallest Enclosing Ball Problem* (`arXiv:2501.15399`).

### 1. Unshifted vs. Shifted Center Rank Inequality in Section 4

- **Source location**: Section 4, between Equation (26) (problem (P)) and Theorem 3,
  `BongArxiv.tex` lines 616–620 (`arXiv:2501.15399`).
- **Note**: To replace the shifted-center rank condition
  $$\mathrm{rank}\{a_1 - a, a_2 - a, \ldots, a_m - a\} < n \quad \text{or} \quad
    \bigl(\mathrm{rank}\{a_1 - a, a_2 - a, \ldots, a_m - a\} = n \text{ and } m = n\bigr)$$
  by the corresponding condition on $\{a_1, a_2, \ldots, a_m\}$, the text states that for any
  center $a \in \mathbb{R}^n$,
  $$\mathrm{rank}\{a_1 - a, a_2 - a, \ldots, a_m - a\} \le \mathrm{rank}\{a_1, a_2, \ldots, a_m\}.$$
  This inequality does not hold in general when $a \notin \mathrm{span}\{a_1, \ldots, a_m\}$.
  For instance, in $\mathbb{R}^2$ ($n = 2$):
  1. With $m = 2$, $a_1 = (1, 0)^T$, $a_2 = (2, 0)^T$, and $a = (0, 1)^T$, we have
     $\mathrm{rank}\{a_1, a_2\} = 1$, whereas
     $\mathrm{rank}\{a_1 - a, a_2 - a\} = \mathrm{rank}\{(1, -1)^T, (2, -1)^T\} = 2$.
  2. With $m = 3 > n = 2$, $a_1 = (1, 0)^T$, $a_2 = (2, 0)^T$, $a_3 = (3, 0)^T$, and
     $a = (0, 1)^T$, we have $\mathrm{rank}\{a_1, a_2, a_3\} = 1 < 2$, yet
     $\mathrm{rank}\{a_1 - a, a_2 - a, a_3 - a\} = 2 = n$ with $m \neq n$, so the shifted-center
     rank/count condition fails for the off-span center $a$.
- **Lean counterexamples** (`Papers/arxiv_2501_15399/SmallestEnclosingBall.lean`):
  - `Papers.arxiv_2501_15399.exists_finrank_span_sub_gt_finrank_span`
  - `Papers.arxiv_2501_15399.exists_rank_condition_failure_off_span`
- **Resolution and amended statements**:
  Theorem 3 itself remains completely valid. Let
  $W = \mathrm{span}\{a_1, \ldots, a_m\} \subset \mathbb{R}^n$ and let $a_W = P_W(a)$ be the
  orthogonal projection of $a$ onto $W$.
  1. Whenever $\bigcap_{i=1}^m B(a_i, r_i) \subseteq B(a, r)$, reflection symmetry of
     $\bigcap_{i=1}^m B(a_i, r_i)$ across $W$ implies
     $\bigcap_{i=1}^m B(a_i, r_i) \subseteq B(a_W, r)$
     (`Papers.arxiv_2501_15399.closedBall_iInter_subset_starProjection`), and in particular the
     unique smallest enclosing ball center $a^*$ lies in $W$.
  2. For $a_W \in W$ (and hence at $a^*$), $a_i - a_W \in W$ for all $i$, so
     $$\mathrm{rank}\{a_1 - a_W, \ldots, a_m - a_W\} \le \mathrm{rank}\{a_1, \ldots, a_m\}$$
     (`Papers.arxiv_2501_15399.finrank_span_sub_starProjection_le`), which justifies both the
     SDP equivalence (`Papers.arxiv_2501_15399.exists_closedBall_iInter_subset_iff_exists_sebLMI_eta`)
     and Theorem 3 (`Papers.arxiv_2501_15399.isSmallestEnclosingBall_of_isMinOn_sebDualObj`,
     `Papers.arxiv_2501_15399.eq_of_isSmallestEnclosingBall_of_isMinOn_sebDualObj`).

### 2. Typographic Summation Bound in Corollary 1

- **Source location**: Section 3, Corollary 1, Equation (16), `BongArxiv.tex` line 527
  (`arXiv:2501.15399`).
- **Note**: In Equation (16), the upper limit of summation is printed as
  $-g(x) + \sum_{i=1}^n \mu_i g_i(x) \ge 0$ instead of
  $-g(x) + \sum_{i=1}^m \mu_i g_i(x) \ge 0$ (the index range $i = 1, 2, \ldots, m$ is stated
  immediately above on line 525 and used in the proof on line 550). When $n < m$, truncating the
  sum at $n$ omits constraints $g_{n+1}, \ldots, g_m$, so the equivalence no longer holds. For
  instance, in $\mathbb{R}^1$ ($n = 1 < m = 2$) with $a = a_1 = a_2 = 0$, $\theta = -1$,
  $\theta_1 = -4$, and $\theta_2 = -1$ (so $g(x) = x^2 - 1$, $g_1(x) = x^2 - 4$, and
  $g_2(x) = x^2 - 1$), Slater strict feasibility holds at $\bar{x} = 0$, the shifted-center rank
  is $0 < 1 = n$, and $\{g(x) > 0,\; g_1(x) \le 0,\; g_2(x) \le 0\}$ is unsolvable, yet for any
  $\mu_1, \mu_2 \ge 0$ the truncated expression $-g(x) + \mu_1 g_1(x)$ evaluates to $-3 < 0$ at
  $x = 2$.
- **Lean counterexample** (`Papers/arxiv_2501_15399/Separability.lean`):
  - `Papers.arxiv_2501_15399.exists_extended_sLemma_sum_up_to_dim_counterexample`
- **Resolution and amended statements**: Formalized with the intended summation over `i : Fin m`
  in `Papers.arxiv_2501_15399.extended_sLemma` and
  `Papers.arxiv_2501_15399.extended_sLemma_forall`.

## Source & Attribution

- **Title**: *A new separable property of the joint numerical range of quadratic functions and its applications to the Smallest Enclosing Ball Problem*
- **Author(s)**: Van-Bong Nguyen, Huu-Quang Nguyen
- **Copyright**: Copyright © 2025 Van-Bong Nguyen, Huu-Quang Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15399 (`arXiv:2501.15399v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and examples in Sections
1–4 of `arXiv:2501.15399` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`s and no additional axioms.

## Overview of Formalized Results

1. **Convexity of the Joint Numerical Range (Section 2)**:
   For $g(x) = \|x\|^2 - 2\langle a, x\rangle + \theta$ and
   $g_i(x) = \|x\|^2 - 2\langle a_i, x\rangle + \theta_i$ ($i = 1, \dots, m$) on $\mathbb{R}^n$
   ($n \ge 1$), the joint range $G(\mathbb{R}^n) = \{(-g(x), g_1(x), \dots, g_m(x))^T : x \in \mathbb{R}^n\}$
   is convex if and only if $\mathrm{rank}\{a_1 - a, \dots, a_m - a\} \le n - 1$, proved via the
   closedness and convexity of the quadratic-linear range for $m \le n - 1$ and accompanied by
   the explicit planar non-convexity example in $\mathbb{R}^2$.
2. **Secant Hull and Extended $\mathcal{S}$-Lemma (Section 3)**:
   For $D^\bullet = \{ \lambda u + (1 - \lambda) v : u, v \in D, \; 0 \le \lambda \le 1 \}$, the
   formalization establishes $D = D^\bullet = \mathrm{conv}(D) \iff D\text{ convex}$, affine
   invariance $L(D^\bullet) = L(D)^\bullet$, the identity $\mathrm{graph}(f)^\bullet = \mathrm{epigraph}(f)$
   for nonzero convex quadratics (and $\mathrm{hypograph}(f)$ for nonzero concave quadratics),
   and proves that when $\mathrm{rank}\{a_1 - a, \dots, a_m - a\} < n$ or
   $\mathrm{rank}\{a_1 - a, \dots, a_m - a\} = n = m$, $G(\mathbb{R}^n)^\bullet$ is convex and
   $G(\mathbb{R}^n) \cap \Lambda = \emptyset \implies G(\mathbb{R}^n)^\bullet \cap \Lambda = \emptyset$.
   By hyperplane separation, this yields the extended $\mathcal{S}$-lemma under Slater strict
   feasibility. See `## Formalization Notes` for the typographic summation upper bound note in
   Corollary 1.
3. **Smallest Enclosing Ball Problem (Section 4)**:
   For $m \ge 1$ closed balls $B(a_i, r_i)$ in $\mathbb{R}^n$ ($n \ge 1$) whose intersection has
   nonempty interior, when $\mathrm{rank}\{a_1, \dots, a_m\} < n$ or
   $\mathrm{rank}\{a_1, \dots, a_m\} = n = m$, the formalization proves the block LMI/SDP
   equivalences, existence and uniqueness of the smallest enclosing ball, convexity and attainment
   of the dual simplex quadratic program, and the closed-form optimal center and radius formulas
   $a = \sum_{i=1}^m \mu_i a_i$ and
   $r = \sqrt{\|\sum_{i=1}^m \mu_i a_i\|^2 - \sum_{i=1}^m \mu_i (\|a_i\|^2 - r_i^2)}$.
   See `## Formalization Notes` for the proof-step note on orthogonal projection onto
   $\mathrm{span}\{a_1, \dots, a_m\}$.

## Module Inventory

| Module | Source Section | Key Declarations (`Papers.arxiv_2501_15399`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2501_15399.lean`](Papers/arxiv_2501_15399/) | Umbrella | Re-exports all modules |
| [`Defs.lean`](Papers/arxiv_2501_15399/Defs.lean) | Sections 1, 3, 4 | `unitQuad`, `negLeadOrthant`, `jointQuadMap`, `jointQuadRange`, `secantHull`, `secantHull_eq_self_and_convexHull_iff`, `image_secantHull_of_affineEquiv`, `IsSmallestEnclosingBall`, `unitSimplex`, `sebDualObj`, `sebLMI_eta`, `sebLMI`, `sebLMI_eta_posSemidef_iff` |
| [`Convexity.lean`](Papers/arxiv_2501_15399/Convexity.lean) | Section 2 | `quadLinearRange`, `isClosed_and_convex_quadLinearRange`, `convex_jointQuadRange_iff`, `convex_jointQuadRange_iff_lt`, `not_convex_jointQuadRange_fin_two_example` |
| [`QuadGraph.lean`](Papers/arxiv_2501_15399/QuadGraph.lean) | Section 3 | `quadForm`, `fnGraph`, `fnEpigraph`, `fnHypograph`, `secantHull_quadForm_graph_eq_epigraph`, `secantHull_quadForm_graph_eq_hypograph` |
| [`Separability.lean`](Papers/arxiv_2501_15399/Separability.lean) | Section 3 | `convex_secantHull_jointQuadRange`, `disjoint_secantHull_jointQuadRange_negLeadOrthant`, `extended_sLemma`, `extended_sLemma_forall`, `convex_secantHull_jointQuadRange_fin_two_example`, `exists_extended_sLemma_sum_up_to_dim_counterexample` |
| [`SmallestEnclosingBall.lean`](Papers/arxiv_2501_15399/SmallestEnclosingBall.lean) | Section 4 | `closedBall_iInter_subset_iff_exists_sebLMI`, `closedBall_iInter_subset_starProjection`, `finrank_span_sub_starProjection_le`, `exists_closedBall_iInter_subset_iff_exists_sebLMI_eta`, `exists_finrank_span_sub_gt_finrank_span`, `exists_rank_condition_failure_off_span`, `existsUnique_isSmallestEnclosingBall`, `isSmallestEnclosingBall_of_isMinOn_sebDualObj`, `eq_of_isSmallestEnclosingBall_of_isMinOn_sebDualObj`, `exists_seb_witness_fin_two` |
