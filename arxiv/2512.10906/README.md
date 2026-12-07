# Distributionally Robust Regret Optimal Control Under Moment-Based Ambiguity Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Feras Al Taha and Eilyan Bitar**, *"Distributionally Robust Regret Optimal Control Under Moment-Based Ambiguity Sets"* (`arXiv:2512.10906`, 2026-04-20 revision).

## Overview & Scope

All mathematical definitions, propositions, lemmas, theorems, algorithmic guarantees, and semidefinite programming reformulations in the compiled LaTeX source (`ms.tex` and its active `\input` files) are formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Problem Formulation & Causal Feedback Equivalence (`Formulation.tex` §2.1)**: finite-horizon linear time-varying (LTV) dynamics $x_{t+1} = A_t x_t + B_t u_t + w_t$, stacked trajectory operators $x = F u + G w$ and explicit inverse $G^{-1}$, strictly causal affine disturbance-feedback policies $\phi(w) = K w + v \in \mathcal{A}$, bidirectional equivalence with causal affine state feedback $\psi(x) = L x + c$, quadratic cost $J(u, w) = x^\top Q x + u^\top R u$, optimal noncausal controller $u^o(w) = K^o w$ with $K^o = -(R + F^\top Q F)^{-1} F^\top Q G$, and ex-post regret $R(u, w) = (u - K^o w)^\top D (u - K^o w)$.
- **Moment-Based Ambiguity Set & Convex Reformulation (`Formulation.tex` §2.2, `Reformulation.tex` §3, `Appendix.tex` App. A.1–A.2)**: Borel probability measures on $\mathbb{R}^n$ with finite second moments, moment-based ambiguity set $\mathcal{P}$ defined by a Euclidean mean ball and a Schatten $p$-norm covariance ball ($p \in [1, \infty]$), separable worst-case expected regret decomposition, nonconvex quadratic maximization over a Euclidean ball (**Lemma 1**), closed-form shifted PSD covariance maximizer, main convex reformulation and optimal feedback-feedforward controller $\phi^\star(w) = K^\star(w - \widehat{\mu}) + K^o \widehat{\mu}$ (**Theorem 2**), and regularization/interpolation across $p \in \{1, 2, \infty\}$ (§3.2).
- **Dual Projected Subgradient Method & Differentiability (`Computation.tex` §4, `Appendix.tex` App. A.3–A.4 & App. C)**: dual feasible set $\mathcal{C}$, dual function $g(\Lambda)$, strong duality via Sion's minimax theorem, concavity, nonempty minimizer set and superdifferential inclusion (**Theorem 3(i)–(ii)**), Fréchet differentiability of $g$ on $\{(\Lambda_1, \Lambda_2) \in \mathbb{S}_+^n \times \mathbb{S}_+^n \mid \Lambda_1 + \Lambda_2 \succ 0\}$ via Danskin's theorem (**Theorem 3(iii)**), dual projected subgradient iterates starting from $\Lambda^0 = (0, \widehat{\Sigma})$ and reduction to projected gradient ascent when $\widehat{\Sigma} \succ 0$ (**Theorem 4**), spectral Schatten-ball projection reduction (**Theorem 5**), and relative duality gap stopping criterion (**Algorithm 1**).
- **Semidefinite Programming Reformulation (`Appendix.tex` App. B)**: Schur complement linear matrix inequality (LMI) equivalences and epigraph SDP reformulation of the regularized control design problem.

Empirical simulation plots and MATLAB/CVX/MOSEK runtime benchmarks in Section 5 (`Experiments.tex`) and Appendix D (`Appendix.tex`) are numerical experiments rather than mathematical theorems; concrete finite-horizon systems are verified directly via non-vacuity theorems in the Lean modules.

## Module Map

- [`Papers/arxiv_2512_10906.lean`](Papers/arxiv_2512_10906/) — top-level umbrella module re-exporting all submodules below.
- [`Papers/arxiv_2512_10906/Dynamics.lean`](Papers/arxiv_2512_10906/Dynamics.lean) — LTV state rollout, trajectory operators $F, G, G^{-1}$, causal disturbance/state feedback equivalence, quadratic cost, optimal noncausal gain $K^o$, and ex-post regret completion of squares.
- [`Papers/arxiv_2512_10906/ConvexReformulation.lean`](Papers/arxiv_2512_10906/ConvexReformulation.lean) — moment-based ambiguity set $\mathcal{P}$, separable worst-case regret, Lemma 1 (`minimax_quad_ball_eq`), Theorem 2 (`optimalDrroPolicy_isMinimaxOptimal`), and Section 3.2 regularization identities.
- [`Papers/arxiv_2512_10906/DualSubgradient.lean`](Papers/arxiv_2512_10906/DualSubgradient.lean) — dual reformulation, strong duality, Theorem 3 (`concaveOn_dualObj`, `convexHull_dualSubgrad_subset_superdifferential`, `hasFDerivAt_dualObj_of_posDef_add`), Theorem 4 (`dualIterates_snd_sub_posSemidef`, `hasFDerivAt_dualObj_at_dualIterates`), Theorem 5 (`projSymmSchattenBall_eigendecomp`), and Algorithm 1 stopping guarantee.
- [`Papers/arxiv_2512_10906/SdpReformulation.lean`](Papers/arxiv_2512_10906/SdpReformulation.lean) — Schur complement LMI equivalences and equivalent semidefinite program reformulation (Appendix B).
- `## Formalization Notes` — formalization notes log for the source preprint.

Supporting reusable matrix-analysis infrastructure in `PaperLib`:
- `PaperLib/Analysis/Matrix/SchattenDuality.lean` — extended-exponent matrix Schatten $p$-norms (`Matrix.schattenLPNorm`), Loewner monotonicity, PSD epigraphs, trace Hölder inequality, and shifted PSD covariance ball dual attainment.
- `PaperLib/Analysis/Matrix/SchattenProjection.lean` — closed symmetric, PSD, and shifted PSD Schatten balls, diagonal pinching, spectral reduction of Frobenius metric projections, and positive-semidefinite cone preservation.

## Formalization Notes

Source checked: Feras Al Taha and Eilyan Bitar, *"Distributionally Robust Regret Optimal Control Under Moment-Based Ambiguity Sets"*, `arXiv:2512.10906` (2026-04-20 revision, the source archive).

None.

## Source & Attribution

- **Title**: *Distributionally Robust Regret Optimal Control Under Moment-Based Ambiguity Sets*
- **Author(s)**: Feras Al Taha, Eilyan Bitar
- **Copyright**: Copyright © 2026 Feras Al Taha, Eilyan Bitar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10906 (`arXiv:2512.10906v2`, 2026-04-20 revision); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
