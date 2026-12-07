# Quantitative metrics for trait and identity distributions (`arXiv:2509.14237v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 4 (Proof of Theorem 1(iii)) — Inverted intermediate gradient inner-product inequality**:
   - **Location**: `manuscript.tex`, Section 4 (Proof of Theorem 1(iii)).
   - **Issue**: To establish $\langle \nabla \mathcal{D}(p), \nabla \mathcal{S}(p) \rangle \le 0$, the proof writes
     $$\langle \nabla \mathcal{D}(p), \nabla \mathcal{S}(p) \rangle = -\frac{2C}{C-1}\langle p, Qp \rangle \le -\frac{2C}{C-1}\lambda_1 |p|^2 \le 0,$$
     with $\lambda_1 = 2C\mathcal{S}_{\min}$ the largest eigenvalue of $Q$ (which satisfies $0 \le \langle p, Qp \rangle \le \lambda_1 |p|^2$, not $\langle p, Qp \rangle \ge \lambda_1 |p|^2$). Multiplying $\langle p, Qp \rangle \le \lambda_1 |p|^2$ by $-\frac{2C}{C-1} < 0$ reverses the inequality to
     $$-\frac{2C}{C-1}\lambda_1 |p|^2 \le \langle \nabla \mathcal{D}(p), \nabla \mathcal{S}(p) \rangle \le 0,$$
     so the stated upper bound $\langle \nabla \mathcal{D}(p), \nabla \mathcal{S}(p) \rangle \le -\frac{2C}{C-1}\lambda_1 |p|^2$ fails whenever $\langle p, Qp \rangle < \lambda_1 |p|^2$. Specifically, for $T = 2$, $v = (2, 2)$ ($C = 4$, $\mathcal{S}_{\min} = \frac{1}{2}$, $\lambda_1 = 4$), and the Dirac probability distribution $p = \delta_{(0,0)}$, one has $|p|^2 = 1$, $\langle p, Qp \rangle = 2$, $\langle \nabla \mathcal{D}(p), \nabla \mathcal{S}(p) \rangle = -\frac{16}{3}$, and $-\frac{2C}{C-1}\lambda_1 |p|^2 = -\frac{32}{3} < -\frac{16}{3}$.
   - **Formalization**: The counterexample is formalized in `Papers.arxiv_2509_14237.counterexample_main_thm_part3_intermediate` (`QuadraticBounds.lean`), the corrected Rayleigh-quotient upper bound with $\lambda_{\max}$ is proved in `Papers.arxiv_2509_14237.quadForm_sharedIdentityMatrix_le_eigMax`, and the main conclusion $\langle \nabla \mathcal{D}(p), \nabla \mathcal{S}(p) \rangle \le 0$ of Theorem 1(iii) is proved unconditionally from $\langle p, Qp \rangle \ge 0$ in `Papers.arxiv_2509_14237.main_thm_part3`.

2. **Section 2 (Lemma 2) & Section 4 (Proof of Lemma 2) — Non-strict lower bound on $q_5$ when $v_1 = v_2$**:
   - **Location**: `manuscript.tex`, Section 2 (Lemma 2) and Section 4 (Proof of Lemma 2).
   - **Issue**: Lemma 2 assumes $v_1 \le v_2$ (with $v_1 > 1$) and states that the bottom-left vertex $Q_5 = (q_5, \mathcal{S}_{\min})$ satisfies $\frac{(v_1 - 1) v_2}{C - 1} < q_5 < 1$. When $v_1 = v_2$, however, $\mathcal{S}_{\min} = \frac{v_1 + v_2}{2 v_1 v_2} = \frac{1}{v_1}$, so vertex $P_4 = \left(\frac{(v_1 - 1) v_2}{C - 1}, \frac{1}{v_1}\right)$ already lies on the minimum-$\mathcal{S}$ line $\mathcal{S} = \mathcal{S}_{\min}$ and the admissible pentagon degenerates into a triangle with $Q_5 = P_4$, giving equality $q_5 = \frac{(v_1 - 1) v_2}{C - 1}$. In particular, for $v_1 = v_2 = 2$ ($C = 4$), the diagonal distribution $p(1,1) = p(2,2) = \frac{1}{2}$ achieves $\mathcal{S}(p) = \mathcal{S}_{\min} = \frac{1}{2}$ and $\mathcal{D}(p) = \frac{2}{3} = \frac{(v_1 - 1) v_2}{C - 1}$, so $q_5 = \frac{2}{3}$.
   - **Formalization**: The equal-trait boundary counterexample is formalized in `Papers.arxiv_2509_14237.counterexample_lemma_admissible_equal_traits` (`AdmissibleRegion.lean`), and the sharp amended statement $\frac{(v_1 - 1) v_2}{C - 1} \le q_5$ for $v_1 \le v_2$ together with strict inequality $\frac{(v_1 - 1) v_2}{C - 1} < q_5$ whenever $v_1 < v_2$ is proved in `Papers.arxiv_2509_14237.q5Coord_lower_bounds` and `Papers.arxiv_2509_14237.lemma_admissible`.

## Source & Attribution

- **Title**: *Quantitative metrics for trait and identity distributions*
- **Author(s)**: Leah Hoogstra, Katherine Slyman, Bjorn Sandstede
- **Copyright**: Copyright © 2025 Leah Hoogstra, Katherine Slyman, Bjorn Sandstede (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14237 (`arXiv:2509.14237v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This formalization covers the mathematical definitions, analytical bounds, gradient anti-correlation theorem, two-trait admissible region characterization, and dataset boundary corollaries from Sections 2, 3.2, and 4 of `arXiv:2509.14237v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2509_14237.lean`](Papers/arxiv_2509_14237/): Top-level export module re-exporting all submodules below.
- [`Papers/arxiv_2509_14237/Metrics.lean`](Papers/arxiv_2509_14237/Metrics.lean): Aggregate identity space $\boldsymbol{\mathcal{C}} = \prod_{t=1}^T \{1, \dots, v_t\}$, trait marginal distributions $p^{(t)}$, Intersecting Diversity $\mathcal{D}(p)$ (Eq. (2.1)), Shared Identity $\mathcal{S}(p)$ (Eq. (2.2)), shared trait count $X(i, j)$ (Eq. (4.1)), empirical distribution $p = Z_\# \mu$, finite-sample Shared Identity $\mathcal{S}_N$ (Eq. (2.3)), and **Lemma 1** (Eq. (2.4); `lemma_prob_int_S` and measure-theoretic form `lemma_prob_int_S_measure`).
- [`Papers/arxiv_2509_14237/QuadraticBounds.lean`](Papers/arxiv_2509_14237/QuadraticBounds.lean): Finite-sample expectation identity for $\mathbb{E}[Y]$ (Eq. (4.3)) and the exact relation $\mathcal{S}_N = \frac{N}{N-1}\mathcal{S} - \frac{1}{N-1}$, shared-identity Gram matrix $Q$ (`sharedIdentityMatrix`), Euclidean gradients $\nabla \mathcal{D}(p)$ and $\nabla \mathcal{S}(p)$, **Theorem 1** (`main_thm`, combining the tight envelope bounds `main_thm_part1_lower` and `main_thm_part1_upper`, the minimum-shared-identity lower bound `main_thm_part2`, and the gradient anti-correlation inequality `main_thm_part3`), the Section 3.2 numerical dataset boundary corollaries (`movie_bounds_corollary` for $v = (2, 6), N = 10$ and `survivor_bounds_corollary` for $v = (3, 6)$), and the counterexample `counterexample_main_thm_part3_intermediate` to an intermediate inequality in Section 4 (see `## Formalization Notes`).
- [`Papers/arxiv_2509_14237/AdmissibleSegments.lean`](Papers/arxiv_2509_14237/AdmissibleSegments.lean): Two-trait ($T = 2$) specialization, the attainable set $\mathcal{A} = \{(\mathcal{D}(p), \mathcal{S}(p)) : p \in \mathcal{P}\}$, vertices $P_1, P_2, P_3, P_4$, explicit constructive probability families realizing the segments $L_{14} = \overline{P_1 P_4}$ (`diagLineDist`), $L_{23} = \overline{P_2 P_3}$ (`rowBiasDist`), and $L_{12} = \overline{P_1 P_2}$ (`firstRowDist`), and the right-hand upper boundary inequality (`attainableRegion_right_upper_bound`).
- [`Papers/arxiv_2509_14237/AdmissibleRegion.lean`](Papers/arxiv_2509_14237/AdmissibleRegion.lean): Compactness and convexity of the minimum-$\mathcal{S}$ fiber `minSharedIdentityDists`, definition and uniqueness of $q_5 = \min_{\mathcal{S}(p) = \mathcal{S}_{\min}} \mathcal{D}(p)$ (`q5Coord`), checkerboard perturbation lower bound (`q5Coord_lower_bounds`), upper bound $q_5 < 1$ (`q5Coord_lt_one`), intermediate-value realization of the bottom edge $L_{35} = \overline{Q_5 P_3}$ (`segment_Q5_P3_subset_attainableRegion`, `attainableRegion_bottom_fiber_eq`), **Lemma 2** (`lemma_admissible`), and the equal-trait boundary counterexample `counterexample_lemma_admissible_equal_traits` (see `## Formalization Notes`).

## Scope

All mathematical definitions, lemmas, theorems, proofs, and analytical dataset boundary formulas in `arXiv:2509.14237v1` are formalized under standard Lean axioms. Empirical data analysis, permutation/bootstrap hypothesis-testing simulations, and data visualizations in Section 3 (IMDb movie dataset and *Survivor* contestant dataset) are empirical case studies outside the formal theorem statements.
