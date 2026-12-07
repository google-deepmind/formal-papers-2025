# The Arnoldi Aggregation for Approximate Transient Distributions of Markov Chains (`arXiv:2508.02078v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from Patrick Sonnentag, Fabian Michel, and Markus
Siegle, *The Arnoldi Aggregation for Approximate Transient Distributions of Markov Chains*
(`arXiv:2508.02078v1`).

## Formalization Notes

Factual statement discrepancy identified while formalizing Patrick Sonnentag, Fabian Michel, and
Markus Siegle, *The Arnoldi Aggregation for Approximate Transient Distributions of Markov Chains*
(`arXiv:2508.02078v1`, staged source dated `2025-08-04`; DOI: `10.1007/978-3-032-23901-3_7`).

### 1. Summation-Index Typo in Equation (3)

- **Source location**: `03-build-aggregations.tex`,
  Section 3.2, lines 133–138, in
  `arXiv:2508.02078v1`.
- **Printed statement**: Citing Theorem 4(i) of Michel and Siegle (2025, *Formal error bounds for
  the state space reduction of Markov chains*, Performance Evaluation 167, 102464) together with
  Proposition 1, Equation (3) writes:
  $$\|\mathrm{err}_k\|_1 \leq \sum_{j = 0}^{k - 1} \langle |\pi_k|, |H_j Q_j - Q_j P| \cdot \mathbf{1}_n \rangle.$$
- **Note**: In the surrounding section, $j$ already denotes the fixed dimension
  of the Arnoldi aggregation ($H_j \in \mathbb{R}^{j \times j}$, $Q_j \in \mathbb{R}^{j \times n}$),
  and the inner product evaluates $|\pi_k|$ at the final step $k$ rather than at the step-summation
  index $0 \le i \le k - 1$ of Michel and Siegle (2025, Theorem 4(i)). Whenever the final aggregated
  vector satisfies $\pi_k = 0$ while earlier steps accumulate positive disaggregation discrepancy,
  the printed right-hand side vanishes even though $\|\mathrm{err}_k\|_1 > 0$.
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_2508_02078.not_literal_arnoldi_bound_benchmarkChainFin3`
  (`Papers/arxiv_2508_02078/Witnesses.lean`) instantiates the primitive (irreducible and
  aperiodic, $P^2 > 0$) $3 \times 3$ row-stochastic transition matrix
  $$P = \begin{pmatrix} 0 & 1/2 & 1/2 \\ 1/2 & 1/4 & 1/4 \\ 1/2 & 1/4 & 1/4 \end{pmatrix}$$
  (`Papers.arxiv_2508_02078.benchmarkChainFin3`) with initial distribution $p_0 = (1, 0, 0)^\top$
  (`Papers.arxiv_2508_02078.benchmarkInitDistFin3`) at Arnoldi aggregation size $j = 1$ (where
  $\dim_{\mathbb{R}} \mathcal{K}^1(p_0, P) = 1$ and $\mathcal{K}^1(p_0, P) \subsetneq
  \mathcal{K}^2(p_0, P)$). Because $q_1 = (1, 0, 0)^\top$ and $h_{1,1} = q_1^\top P q_1 = 0$, the
  aggregated step matrix is $H_1 = (0)$, so $\pi_k = 0$ and $\tilde{p}_k = 0$ for every $k \ge 1$.
  Consequently, for every $k \ge 1$, $\|\mathrm{err}_k\|_1 = \|\tilde{p}_k - p_k\|_1 = \|p_k\|_1 = 1$,
  whereas $\sum_{\ell = 0}^{k - 1} \langle |\pi_k|, |H_1 Q_1 - Q_1 P| \cdot \mathbf{1}_3 \rangle = 0$.
- **Amended statement and tightness**: Replacing the shadowed summation variable and indexing $\pi$
  by the step variable $i$ yields the intended Michel–Siegle bound
  $$\|\mathrm{err}_k\|_1 \leq \sum_{i = 0}^{k - 1} \langle |\pi_i|, |H_j Q_j - Q_j P| \cdot \mathbf{1}_n \rangle = \sum_{i = j - 1}^{k - 1} \langle |\pi_i|, |H_j Q_j - Q_j P| \cdot \mathbf{1}_n \rangle,$$
  formalized for general aggregations in
  `Papers.arxiv_2508_02078.MarkovAggregation.transientError_le_add_sum` (`Preliminaries.lean`) and
  for Arnoldi aggregations in `Papers.arxiv_2508_02078.arnoldiAggregation_transientError_le_sum`
  and `Papers.arxiv_2508_02078.arnoldiAggregation_transientError_le_sum_Ico` (`Convergence.lean`).
  General equality for all $0 \le k \le j$ is proved in
  `Papers.arxiv_2508_02078.arnoldiAggregation_transientError_eq_sum_of_le` (`Convergence.lean`),
  and all-step tightness on the same chain at $j = 1$ (with equality for every $k \in \mathbb{N}$
  and both sides equal to $1$ for every $k \ge 1$) is witnessed in
  `Papers.arxiv_2508_02078.arnoldiAggregation_transientError_eq_sum_benchmarkChainFin3`
  (`Witnesses.lean`).

## Source & Attribution

- **Title**: *The Arnoldi Aggregation for Approximate Transient Distributions of Markov Chains*
- **Authors**: Patrick Sonnentag, Fabian Michel, and Markus Siegle (University of the Bundeswehr
  Munich)
- **Copyright**: Copyright © 2025 Patrick Sonnentag, Fabian Michel, Markus Siegle (retained under
  the source license)
- **Source**: https://arxiv.org/abs/2508.02078 (`arXiv:2508.02078v1`, staged source dated
  `2025-08-04`; Springer LNCS proceedings DOI: `10.1007/978-3-032-23901-3_7`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary https://creativecommons.org/licenses/by/4.0/ and full legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2508_02078/*.lean`)
  and companion documentation (`README.md`) are an
  AI-generated formal mathematical adaptation translating and verifying the definitions, statements,
  and proofs of `arXiv:2508.02078v1` in Lean 4 (distributed under the repository's `Apache-2.0`
  license), including a step-indexed repair of the summation typo in Equation (3) documented in
  `## Formalization Notes`. No endorsement by or affiliation with Patrick Sonnentag, Fabian Michel, Markus
  Siegle, or other copyright holders is implied.

## Mathematical Scope

- **Formalized theory (Sections 1–3 and 5, in `namespace Papers.arxiv_2508_02078`)**:
  - Finite-state discrete-time Markov chain (DTMC) transient distributions $p_k^\top = p_0^\top P^k$
    on `Matrix.rowStochastic ℝ (Fin n)` and `ProbabilityTheory.IsProbWeight` (bridged to
    `Convexity.StdSimplex`), $\ell_1$, $\ell_2$, and $\ell_\infty$ matrix operator norms, general
    state-space aggregations $(\Pi, A, \pi_0)$ (`MarkovAggregation`), dynamic-exactness
    ($\Pi A = A P$), exactness, $(j - 1)$-initial exactness, row-space dimension bounds, and the
    general Michel–Siegle telescoping $\ell_1$ transient error bound.
  - Sequential Modified Gram–Schmidt orthogonalization and the row-space Arnoldi iteration
    (`Algorithm 1`), orthonormal Krylov basis generation for
    $\mathcal{K}^j(v, M) = \mathrm{span}\{v^\top, v^\top M, \dots, v^\top M^{j-1}\}$, the general
    Arnoldi relation $H_j Q_j + h_{j,j+1} e_j q_{j+1}^\top = Q_j M$ (`Equation (1)`), and the
    invariant-subspace relation $H_j Q_j = Q_j P$ (`Equation (2)`).
  - Definition of the size-$j$ Arnoldi aggregation (`Definition 1`), support structure of
    $\pi_k = (\lambda_1, \dots, \lambda_{k+1}, 0, \dots, 0)^\top$ (`Lemma 1`), exact multi-step
    error decomposition (`Lemma 2`), $(j - 1)$-step exactness $p_k = \tilde{p}_k$ for
    $0 \le k \le j - 1$ (`Proposition 1`), closed-form $\ell_1$ transient error formula (`Remark`),
    exactness under $P$-invariant Krylov subspaces (`Proposition 2`), and minimal state-space
    dimension among all $(j - 1)$-exact aggregations (`Theorem 1`) and all exact aggregations
    (`Theorem 2`).
  - Non-Markovian reduced-system witnesses ($H_j \notin \mathrm{rowStochastic}$ and non-distribution
    approximants), exact-arithmetic six-way equivalence of exactness criteria, the repaired
    step-indexed transient error bound (`Equation (3)`) with general horizon-$j$ equality, all-step
    tightness, and primitive-chain counterexample to the literal printed formula (`## Formalization Notes`),
    properties, non-equivalence witnesses, and left-eigenvector characterization of the stopping
    functional $\langle |\pi|, |H_j Q_j - Q_j P| \cdot \mathbf{1}_n \rangle$, exact Modified
    Gram–Schmidt inner-loop counts $j(j+1)/2$, and joint $(n, j)$ dense and sparse asymptotic
    operation-count bounds ($\mathcal{O}(n^2 j + n j^2)$, $\mathcal{O}(n^2 j + n j^2 + j^3)$,
    $\mathcal{O}(n j^2)$, and $\mathcal{O}(n j^2 + j^3)$).
- **Out-of-scope numerical heuristics and empirical benchmarks**:
  - The floating-point Krylov–Schur stopping heuristic (`Algorithm 2` in Section 3.2, where the
    authors note on page 7 that no formal bound links $\|\mathrm{err}_k\|_1$ to
    $\langle |\pi|, |H_j Q_j - Q_j P| \cdot \mathbf{1}_n \rangle$) and the empirical Julia/Python
    floating-point runtime and rounding-error experiments in Section 4 (on the RSVP, workstation
    cluster, prokaryotic gene expression, and Lotka–Volterra models) contain no formal theorems and
    are outside the scope of this formalization.

## Module Structure

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi` | Section 2.2 background (Saad 2011, Sec. 6.2) | Sequential Modified Gram–Schmidt sweep, constructive Arnoldi iteration on `EuclideanSpace 𝕜 I`, `gramSchmidtNormed` and `Matrix.IsArnoldiDecomp` bridges, continuation/breakdown dichotomy, and unreduced Hessenberg eigenvector nonvanishing |
| `Papers.arxiv_2508_02078.Defs` | Sections 2–3 definitions | `lastBasisVec`, `initCoordVec`, `transientDist`, `MarkovAggregation`, `rowKrylovSubspace`, `IsRowInvariant`, row Arnoldi recurrences, `arnoldiAggregation`, and `arnoldiStopFunctional` |
| `Papers.arxiv_2508_02078.Preliminaries` | Section 2.1 (`02-preliminaries.tex:2-21`), Section 3.1 (`03-build-aggregations.tex:49-51`) | Norms, standard basis vectors, DTMC transient distributions, `MarkovAggregation` exactness, row-space bounds, and Michel–Siegle telescoping $\ell_1$ error bound |
| `Papers.arxiv_2508_02078.RowKrylov` | Section 2.2 (`02-preliminaries.tex:22-71`), Section 3.2 (`03-build-aggregations.tex:234-238`) | `rowKrylovSubspace`, `IsRowInvariant`, row-space Algorithm 1, Equations (1)–(2), and MGS inner-loop operation counts |
| `Papers.arxiv_2508_02078.ArnoldiAggregation` | Section 3.1 (`03-build-aggregations.tex:1-87`) | `arnoldiAggregation`, Lemmas 1–2, Propositions 1–2, closed-form error remark, and minimality Theorems 1–2 |
| `Papers.arxiv_2508_02078.Convergence` | Section 3.2 (`03-build-aggregations.tex:88-245`), Section 5 (`05-conclusion.tex:1-14`) | Exact-arithmetic exactness equivalences, amended Equation (3) with horizon-$j$ equality, stopping functional characterization, and joint $(n, j)$ dense and sparse asymptotic complexity bounds |
| `Papers.arxiv_2508_02078.Witnesses` | Section 1 (`01-introduction.tex:24`), Sections 3.1–3.2 | `Fin 3` benchmarks, non-Markovian reduced systems, literal Equation (3) disproof, all-step tightness, non-convergence and stopping-functional counterexamples, and joint intended-domain witness |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_02078.Convergence Papers.arxiv_2508_02078.Witnesses
```
