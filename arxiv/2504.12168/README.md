# A Simple Algorithm for the Simple Bilevel Programming (SBP) Problem (`arXiv:2504.12168`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical theory, algorithm `(SBP-LFS)`, convergence analysis, and analytical examples from:

> Stephan Dempe, Joydeep Dutta, Tanushree Pandit, and K. S. Mallikarjuna Rao,
> *A simple algorithm for the simple bilevel programming (SBP) problem*, `arXiv:2504.12168` (`DempeJNSAO.tex`).

## Formalization Notes

Source checked: `DempeJNSAO.tex` (`arXiv:2504.12168`, *A simple algorithm for the simple bilevel programming (SBP) problem*, by Stephan Dempe, Joydeep Dutta, Tanushree Pandit, and K. S. Mallikarjuna Rao).

### 1. Fixed vs. Vanishing Subproblem Tolerance in Theorem 4.1

- **Location**: `DempeJNSAO.tex`, Section 4, Step 3 of Algorithm `(SBP-LFS)` (lines 350–357) and Theorem 4.1 (lines 375–382), compared with lines 465–474 of its proof.
- **Note**: Step 3 defines $x_{k+1}$ to be an $\epsilon$-minimizer of the subproblem $(P_k)$ for a fixed tolerance $\epsilon > 0$, and Theorem 4.1 states that any cluster point $\bar{x}$ of $\{x_k\}$ is an exact solution of the simple bilevel problem Eq. (1.1). As noted at the end of the paper's proof (lines 471–473), a fixed $\epsilon > 0$ yields an $\epsilon$-approximate upper-level minimizer on $\operatorname{argmin}_C g$, i.e., $f(\bar{x}) \le f(x^*) + \epsilon$ for all $x^* \in \operatorname{argmin}_C g$, whereas exact bilevel optimality ($f(\bar{x}) \le f(x^*)$) requires a sequence of subproblem tolerances $\epsilon_k \ge 0$ satisfying $\lim_{k \to \infty} \epsilon_k = 0$ (including exact minimization $\epsilon_k = 0$). The same distinction carries over to Theorem 4.2 (lines 478–480), which invokes Theorem 4.1.
- **Counterexample**: In [`Papers/arxiv-2504.12168/Algorithm.lean`](Papers/arxiv_2504_12168/Algorithm.lean), `Papers.arxiv_2504_12168.exists_sbpLfsTraj_fixed_eps_not_exact_sol` constructs, for every $\varepsilon_0 > 0$, a one-dimensional convex instance with $C = [0, 1]$, $g(x) = 0$, $f(x) = x$, $\eta_k = 2^{-(k+1)}$, $\beta_k = 1$, and constant tolerance $\epsilon_k = \varepsilon_0$. The constant sequence $x_k = \min(\varepsilon_0, 1) > 0$ satisfies all defining conditions of Algorithm `(SBP-LFS)` and converges to $\bar{x} = \min(\varepsilon_0, 1)$, which does not belong to the exact bilevel solution set $\{0\}$.
- **Adjusted formulations**:
  - `IsSbpLfsTraj.clusterPoint_mem_simpleBilevelEpsSolSet` proves that for any constant subproblem tolerance $\varepsilon_0 \ge 0$, every cluster point $\bar{x}$ lies in $\operatorname{argmin}_C g$ and satisfies $f(\bar{x}) \le f(x^*) + \varepsilon_0$ for all $x^* \in \operatorname{argmin}_C g$.
  - `IsSbpLfsTraj.clusterPoint_mem_simpleBilevelSolSet` proves that when $\epsilon_k \ge 0$ satisfies $\lim_{k \to \infty} \epsilon_k = 0$, every cluster point $\bar{x}$ is an exact solution in `Optimization.simpleBilevelSolSet C f g`.
  - `IsSbpLfsTraj.exists_subseq_tendsto_simpleBilevelEpsSol` and `IsSbpLfsTraj.exists_subseq_tendsto_simpleBilevelSol` give the corresponding sharpened forms of Theorem 4.2.

### 2. Minor Notes on Section 5 Numerical Examples

- **Subsection 5.2(i) (Eq. (5.2), lines 595–610)**: The lower-level solution set of $Ax = b$ in $\mathbb{R}^4$ is $\{(s + t, s - t - 1, s, t) : s, t \in \mathbb{R}\}$, and the minimum $\ell_1$-norm over this affine subspace is $1$, attained along the segment $\{(0, 2s - 1, s, -s) : 0 \le s \le \frac{1}{2}\}$ (`ex52Sbp_solSet` in [`Papers/arxiv-2504.12168/Examples.lean`](Papers/arxiv_2504_12168/Examples.lean)). Among these minimum-norm solutions, $(0, -1, 0, 0)$ (`ex52Star_mem_sbpSolSet`) is the unique sparse corner with a single nonzero entry.
- **Subsection 5.4(iv) (line 841)**: In the narrative description of the 8-asset Markowitz portfolio experiment (Subsection 5.4, $\mu, x \in \mathbb{R}^8$), the target vector $a$ in item (iv) is printed with nine entries $(0, \frac{1}{2}, 0, 0, 0, 0, 0, 0, \frac{1}{2})$ (an extra $0$ coordinate) while describing an equal weight on the second and eighth assets.

## Source & Attribution

- **Title**: *A simple algorithm for the simple bilevel programming (SBP) problem*
- **Author(s)**: Stephan Dempe, Joydeep Dutta, Tanushree Pandit, K. S. Mallikarjuna Rao
- **Copyright**: Copyright © 2025 Stephan Dempe, Joydeep Dutta, Tanushree Pandit, K. S. Mallikarjuna Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12168 (`arXiv:2504.12168v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers **100% of the mathematical definitions, lemmas, theorems, remarks, variational reformulations, and exact analytical examples** in `arXiv:2504.12168` (`DempeJNSAO.tex`) under standard Lean axioms, without assuming Lipschitz continuity of the lower-level gradient $\nabla g$:

1. **Reusable Optimization Prerequisites (`PaperLib/`)**:
   - [`PaperLib/Optimization/FirstOrder/QuasiFejer.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/QuasiFejer.lean): convergence of sequences bounded below satisfying $\alpha_{k+1} \le \alpha_k + \eta_k$ with $\eta_k \ge 0$ summable (Section 3, Lemma 3.4).
   - [`PaperLib/Optimization/FirstOrder/ArmijoProjectedGradient.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/ArmijoProjectedGradient.lean): inner-product descent and optimality characterization along $P_C(x - \beta \nabla g(x)) - x$ (Section 3, Lemma 3.1), directional Armijo threshold existence (Section 3, Lemma 3.2), and minimal dyadic backtracking exponent construction.
   - [`PaperLib/Optimization/Bilevel/SimpleBilevel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Bilevel/SimpleBilevel.lean): canonical lower-level argmin sets, simple bilevel solution sets, $\varepsilon$-approximate bilevel solution sets, sublevel approximation convergence (Section 2, Theorem 2.1 and Remarks 2.1–2.2), and finite-dimensional joint sublevel boundedness (Section 3, Lemma 3.3).
2. **Algorithm `(SBP-LFS)` and Convergence (`Papers/arxiv-2504.12168/`)**:
   - [`Papers/arxiv-2504.12168/Algorithm.lean`](Papers/arxiv_2504_12168/Algorithm.lean): constructive trajectory existence (`exists_isSbpLfsTraj_of_isCompact`), level sequence monotonicity and convergence (`IsSbpLfsTraj.tendsto_alpha`), cluster-point convergence for both fixed subproblem tolerances $\varepsilon > 0$ and vanishing tolerances $\varepsilon_k \to 0$ (Section 4, Theorem 4.1), boundedness and subsequence convergence when the bilevel solution set is nonempty and bounded (Section 4, Theorem 4.2), and a 1D counterexample (`exists_sbpLfsTraj_fixed_eps_not_exact_sol`) for the fixed-tolerance statement discrepancy noted in `## Formalization Notes`.
   - [`Papers/arxiv-2504.12168/Examples.lean`](Papers/arxiv_2504_12168/Examples.lean): $C^1$ convex function without Lipschitz gradient on $[-1, 1]$ (Example 1.1), failure of fixed-level relaxation (Example 2.1), analytical 2D smooth bilevel example with $4$-Lipschitz gradient (Subsection 5.1), minimum-$\ell_1$-norm linear system solution set (Subsection 5.2(i)), and minimum-distance simple bilevel reformulation with exact closest-point calculations (Subsection 5.3).

*Scope boundary*: Empirical MATLAB/CVX CPU timings, iteration counts, and floating-point solver tables in Section 5 are numerical experiment reports rather than mathematical theorems and are not formalized.

## Module Map

- [`Papers/arxiv-2504.12168.lean`](Papers/arxiv_2504_12168/): top-level umbrella module re-exporting `Algorithm` and `Examples`.
- [`Papers/arxiv-2504.12168/Algorithm.lean`](Papers/arxiv_2504_12168/Algorithm.lean): general sublevel scheme, algorithm `(SBP-LFS)`, convergence theorems, and fixed-tolerance counterexample.
- [`Papers/arxiv-2504.12168/Examples.lean`](Papers/arxiv_2504_12168/Examples.lean): Examples 1.1, 2.1, 5.1, 5.2(i), and 5.3.
- `## Formalization Notes`: statement discrepancies and formalization notes for `arXiv:2504.12168`.
