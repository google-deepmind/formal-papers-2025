# Lower bounds for trace estimation via Block Krylov and other methods (`arXiv:2506.22701`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Three minor missing hypotheses and normalization discrepancies identified in `arXiv:2506.22701`
(omitted linear independence in Proposition 6, omitted positive
semidefiniteness in Proposition 7, and the Wishart
scaling convention across Section 4.1) are documented with formal Lean counterexamples and sharp
repairs in `## Formalization Notes`. None of these affect the validity of the main
query lower bounds (Theorems 4 and 5), which hold unconditionally for every Wishart scale
$\sigma > 0$ and for arbitrary deterministic or randomized adaptive matrix-vector query
algorithms.

Source: Shi Jie Yu, *Lower bounds for trace estimation via Block Krylov and other methods*,
`main.tex` (`arXiv:2506.22701`, dated 2025-06-28).

The following three statements in Section 4.1 of the
compiled preprint require minor additional hypotheses or scaling clarification to hold as stated.
None of these affect the main theorems (Theorems 4 and 5), which hold unconditionally for arbitrary adaptive
algorithms and all positive Wishart scales.

### 1. Omitted linear independence in Proposition 6

- **Location**: `main.tex`, Section 4.1, Proposition 6 (lines 254–260).
- **Issue**: The proposition is stated for *any* sequence of $n < d$ adaptive queries
  $v_1, \dots, v_n$ and responses $w_1 = W v_1, \dots, w_n = W v_n$, asserting the existence of an
  orthogonal matrix $V$ and matrices $Y_1 \in \mathbb{R}^{n \times n}$,
  $Y_2 \in \mathbb{R}^{(d-n) \times n}$ depending *only* on the transcript $(v_1, \dots, v_n, w_1, \dots, w_n)$
  such that $V W V^\top$ has upper-left $n \times n$ block $Y_1 Y_1^\top$. Without linear
  independence (or non-degeneracy) of the queries, the transcript may carry strictly fewer than $n$
  dimensions of information about $W$, making a deterministic $n \times n$ upper-left block
  impossible.
- **Counterexample**: At $d = 2, n = 1$ with the constant zero query $v_1 = 0$, the response
  $w_1 = W v_1 = 0$ is constant, so any orthogonal matrix $V$ and scalar $Y_1$ depending only on the
  transcript would force the random variable $(V W V^\top)_{00}$ (which is $\chi^2_2$-distributed
  for $W \sim W_2(2, I_2)$) to equal the constant $Y_1^2$ almost surely, which is impossible.
  Formalized in `Papers.arxiv_2506_22701.wishart_posterior_zero_query_counterexample`
  (`Papers/arxiv_2506_22701/WishartPosterior.lean`).
- **Formalization**: The posterior block decomposition holds whenever the adaptive query protocol produces
  linearly independent queries $v_1, \dots, v_n$ (`wishart_posterior_linearlyIndependent`), and
  in particular orthonormal queries (`wishart_posterior_orthonormal`). In the proofs of Theorems 4
  and 5 (`WishartLowerBound.lean`), an arbitrary $n$-query
  adaptive protocol (possibly with zero or linearly dependent queries) is first refined via
  measurable Gram–Schmidt orthonormalization
  (`AdaptiveQueryProtocol.exists_orthonormal_refinement`) to an orthonormal $n$-query protocol whose
  transcript determines the original transcript, so the main theorems hold without any restriction
  on the algorithm's queries.

### 2. Omitted positive semidefiniteness in Proposition 7

- **Location**: `main.tex`, Section 4.1, Proposition 7 (lines 266–272).
- **Issue**: The inequality
  $$\lambda_{\min}\!\left(\begin{bmatrix} Y_1 Y_1^\top & Y_1 Y_2^\top \\ Y_2 Y_1^\top & Y_2 Y_2^\top + \widetilde{W} \end{bmatrix}\right) \le \lambda_{\min}(\widetilde{W})$$
  is stated for *any* symmetric matrix $\widetilde{W} \in \mathbb{R}^{(d-n) \times (d-n)}$, omitting
  the requirement that $\widetilde{W}$ be positive semidefinite (in Braverman et al. 2020, Lemma 3.5,
  $\widetilde{W}$ is a Wishart matrix and hence positive semidefinite).
- **Counterexample**: At $d = 2, n = 1$ with invertible $Y_1 = [1]$, $Y_2 = [2]$, and symmetric
  $\widetilde{W} = [-1]$, the block matrix is $\begin{bmatrix} 1 & 2 \\ 2 & 3 \end{bmatrix}$,
  whose smallest eigenvalue is $2 - \sqrt{5} \approx -0.236 > -1 = \lambda_{\min}(\widetilde{W})$.
  Formalized in `Papers.arxiv_2506_22701.wishart_smaller_than_posterior_non_psd_counterexample`
  (`Papers/arxiv_2506_22701/WishartPrelims.lean`).
- **Formalization**: Assuming $\widetilde{W}$ is positive semidefinite (which holds almost surely for the
  Wishart residual $\widetilde{W}$), the inequality holds unconditionally for all $Y_1, Y_2$
  (`Papers.arxiv_2506_22701.wishart_smaller_than_posterior`).

### 3. Wishart normalization inconsistency in Section 4.1

- **Location**: `main.tex`, Section 4.1, Propositions 6, 8, and 9
  (lines 254–313).
- **Issue**: The paper writes $W \sim \mathrm{Wishart}(d)$ without specifying the scale parameter,
  and applies two mutually incompatible conventions in Section 4.1:
  1. Propositions 8 and 9
     state $\Pr\{\lambda_{\min}(W) \le x/d^2\} \asymp \sqrt{x}$,
     $\Pr\{\lambda_{\max}(W) \ge C(1+t)\} \le 2\exp(-dt)$, and $\mathrm{tr}(W^{-1}) \le C_\delta d^2$,
     which require the normalized Wishart law $W = \frac{1}{d} G G^\top \sim W_d(d, d^{-1} I_d)$.
  2. Proposition 6 states that conditionally on $n$ queries, the
     residual matrix satisfies $\widetilde{W} \sim \mathrm{Wishart}(d - n)$ with the *same*
     single-parameter notation. For the unnormalized law $W \sim W_d(d, I_d)$ (scale $I_d$),
     the conditional residual is indeed $W_{d-n}(d - n, I_{d-n})$, whereas for the normalized law
     $W \sim W_d(d, d^{-1} I_d)$, the conditional residual has distribution
     $W_{d-n}(d - n, d^{-1} I_{d-n}) = \frac{d-n}{d} \cdot W_{d-n}(d - n, (d-n)^{-1} I_{d-n})$,
     retaining scale $d^{-1}$ rather than $(d-n)^{-1}$.
- **Counterexample**: No dimension-independent constant scale $c I_d$ ($c > 0$, as required for the
  posterior residual $\widetilde{W}$ to inherit the exact same single-parameter law in dimension
  $d - n$) can satisfy the $O(1 + t)$ largest-eigenvalue upper tail
  $\Pr\{\lambda_{\max}(W) \ge C(1 + t)\} \le 2\exp(-dt)$ uniformly in $d \ge 1$ (since
  $\mathbb{E}[\lambda_{\max}(W)] = \Theta(c d)$). Formalized in
  `Papers.arxiv_2506_22701.wishart_scaling_impossibility`
  (`Papers/arxiv_2506_22701/WishartPrelims.lean`).
- **Formalization**: Under normalized Wishart $W \sim W_d(d, d^{-1} I_d)$, Propositions
  8 and 9 hold
  verbatim (`wishart_smallest_eig`, `wishart_inverse_trace_bound`), and the conditional posterior
  residual has law $W_{d-n}(d - n, d^{-1} I_{d-n})$ (`wishart_posterior_normalized`), which differs
  from normalized $W_{d-n}(d - n, (d-n)^{-1} I_{d-n})$ by the harmless factor $(d - n)/d \in [1/2, 1]$
  when $n \le d/2$. Moreover, because the multiplicative accuracy condition
  $C^{-1} \mathrm{tr}(W^{-p}) \le \widehat{\mathrm{tr}} \le C \mathrm{tr}(W^{-p})$ is invariant
  under positive scalar rescaling $W \mapsto \sigma W$, Theorems 4 and 5
  hold with the exact same
  threshold $\delta_0(p, C) > 0$ for every Wishart scale $W \sim W_d(d, \sigma I_d)$ ($\sigma > 0$),
  including both normalized ($\sigma = d^{-1}$) and unit-scale ($\sigma = 1$) Wishart distributions
  (`inv_power_trace_lower_bound_of_scale`, `inv_trace_lower_bound_of_scale`).

## Source & Attribution

- **Title**: *Lower bounds for trace estimation via Block Krylov and other methods*
- **Author(s)**: Shi Jie Yu
- **Copyright**: Copyright © 2025 Shi Jie Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22701 (`arXiv:2506.22701v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions,
propositions, and theorems in `main.tex` (`arXiv:2506.22701`,
dated 2025-06-28). Every result — including all cited external propositions (Sachdeva–Vishnoi
2014, Braverman et al. 2020, Edelman 1988, Vershynin 2018, Szarek 1991, and Chewi et al. 2024) —
is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no custom axioms, no external conjectures, and no `sorry`.

All paper-specific declarations live inside `namespace Papers.arxiv_2506_22701` and are
re-exported by `Papers/arxiv_2506_22701.lean`. Shared Wishart extreme-eigenvalue tail bounds
(Edelman's two-sided smallest-eigenvalue tail, Vershynin's largest-eigenvalue upper tail, and
Cauchy-interlacing order-statistic lower bounds) are formalized in
`PaperLib/Probability/RandomMatrix/WishartExtremeEigenvalues.lean` under standard Lean axioms.

## Module Map

| Module | Contents & Source Correspondence |
| --- | --- |
| `Papers/arxiv_2506_22701/PolyApproxMonomial.lean` | Chebyshev expansion of $2^s X^s$ and Proposition 1 (Sachdeva–Vishnoi 2014, Theorem 3.3): degree-$\lceil\sqrt{2s\ln(2/\delta)}\rceil$ uniform approximation of $x^s$ on $[-1,1]$ (`exists_poly_approx_monomial`). |
| `Papers/arxiv_2506_22701/PolyApproxInv.lean` | Proposition 2 (`exists_poly_approx_inv_sqrt`) and Theorem 3 (`exists_poly_approx_inv`): degree-$O(\sqrt{\kappa}\log(\kappa/\delta))$ uniform approximations to $x^{-1/2}$ (error $\delta/\sqrt{\kappa}$) and $x^{-1}$ (error $\delta/\kappa$) on $[1, \kappa]$. |
| `Papers/arxiv_2506_22701/BlockKrylov.lean` | Section 2 Block Krylov subspace $\mathcal{K}_m(A, V)$ characterization (`mem_blockKrylovSubspace_iff_exists_poly`), Hutchinson–Krylov trace estimator unbiasedness (`integral_hutchinsonKrylovEst_eq_trace`), spectral error transfer (`abs_integral_hutchinsonKrylovEst_sub_traceSpectralFun_le`), and Section 3 matrix-vector product upper bounds for $\mathrm{tr}(A^{-1/2})$ and $\mathrm{tr}(A^{-1})$ (`exists_hutchinsonKrylov_approx_inv_sqrt`, `exists_hutchinsonKrylov_approx_inv`). |
| `Papers/arxiv_2506_22701/AdaptiveQuery.lean` | Adaptive deterministic $n$-query matrix-vector protocol model (`AdaptiveQueryProtocol`), orthonormal and linearly independent protocol predicates, and measurable Gram–Schmidt orthonormalization (`exists_orthonormal_refinement`, `exists_orthonormal_equiv`). |
| `Papers/arxiv_2506_22701/WishartPrelims.lean` | Normalized Wishart measure $W_d(d, d^{-1} I_d)$, inverse-power trace $\mathrm{tr}(W^{-p})$, Proposition 7 (`wishart_smaller_than_posterior`, plus non-PSD counterexample `wishart_smaller_than_posterior_non_psd_counterexample`), Proposition 8 (`wishart_smallest_eig`, plus scaling impossibility `wishart_scaling_impossibility`), Proposition 9 (`wishart_inverse_trace_bound`), and the $p > 1/2$ inverse-power trace bound (`wishart_inv_power_trace_bound`). |
| `Papers/arxiv_2506_22701/WishartPosteriorCore.lean` | Measurable recursive Householder orthogonalization (`postV`, `postY1`, `postY2`, `postWtilde`), right-orthogonal Gaussian invariance, and deterministic positive-definite block identity (`postData_block_eq`). |
| `Papers/arxiv_2506_22701/WishartPosterior.lean` | Proposition 6 (Braverman et al. 2020, Lemma 3.4) for orthonormal, linearly independent, unit-scale, and normalized Wishart distributions (`wishart_posterior_orthonormal`, `wishart_posterior_linearlyIndependent`, `wishart_posterior_unit`, `wishart_posterior_normalized`), plus the zero-query counterexample (`wishart_posterior_zero_query_counterexample`). |
| `Papers/arxiv_2506_22701/WishartLowerBound.lean` | Theorem 5 (`inv_power_trace_lower_bound`) and Theorem 4 (`inv_trace_lower_bound`): $n > d/2$ query lower bounds for estimating $\mathrm{tr}(W^{-p})$ ($p > 1/2$) and $\mathrm{tr}(W^{-1})$ to within multiplicative factor $C$, together with scale-invariant (`*_of_scale`) and randomized (`*_randomized`) versions and a non-vacuous $d = 2$ exact estimator witness (`exists_inv_trace_exact_estimator_finTwo`). |
| `Papers/arxiv_2506_22701.lean` | Root entry point re-exporting all eight modules above. |
