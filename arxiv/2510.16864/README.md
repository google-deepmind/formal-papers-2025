# Solving Nonconvex Optimization Problems via a Second Order Dynamical System with Unbounded Damping (`arXiv:2510.16864v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Solving nonconvex optimization problems via a second order dynamical system with unbounded damping*
- **Author(s)**: Szilárd Csaba László
- **Copyright**: Copyright © 2025 Szilárd Csaba László (source LaTeX footer notice: `\copyright 2022 Communications in Optimization Theory`)
- **Source**: https://arxiv.org/abs/2510.16864 (`arXiv:2510.16864v1`, `correctednewsys.tex`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs are translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of every mathematical definition, lemma, theorem, corollary, and remark from Sections 2–5 of `arXiv:2510.16864v1` (compiled source `correctednewsys.tex`), studying the second-order dynamical system with unbounded damping

$$\frac{\lambda}{t^2} \ddot{x}(t) + \frac{\gamma}{t} \dot{x}(t) + \nabla g(x(t)) = 0, \qquad x(t_0) = u_0,\quad \dot{x}(t_0) = v_0$$

for an $L_g$-smooth objective $g : H \to \mathbb{R}$ on a finite-dimensional real Hilbert space $H$ with $t_0 > 0$ and $\lambda, \gamma > 0$. All declarations live in `namespace Papers.arxiv_2510_16864` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical Mathlib, `TauCeti`, and `PaperLib` carriers.

## Module Map

- `Papers/arxiv_2510_16864.lean`: Umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2510_16864/Defs.lean`: Critical points, local absolute continuity (`IsLocallyAbsContOn`), smooth Kurdyka–Łojasiewicz property (`HasKLPotentialAt`, `IsKLPotential`), uniformized KL property (`exists_uniform_kl_of_isCompact`), Łojasiewicz exponent (`HasLojasiewiczExponentAt`), strong global solutions (`IsStrongGlobalSolution`), and regularized energy (`regEnergy`).
- `Papers/arxiv_2510_16864/Existence.lean`: Global existence, uniqueness, pointwise ODE satisfaction, and third-order a.e. regularity (`Theorem \ref{uniq}`, `Lemma \ref{thirdderiv11}`).
- `Papers/arxiv_2510_16864/Lyapunov.lean`: Admissible coupling `ValidBeta`, dissipation coefficients `A(t)`, `B(t)`, gradient weights `q(t)`, `p(t)`, auxiliary curves `trajU`, `trajV`, `trajUV`, and Lyapunov energy derivative bounds.
- `Papers/arxiv_2510_16864/Regularity.lean`: Asymptotic regularity and dissipation (`Theorem \ref{abstr}`).
- `Papers/arxiv_2510_16864/Dissipation.lean`: Regularized Lyapunov energy properties, compactness of `ω(u, v)`, and subsequence limits (`Lemma \ref{reg}`, `Remark \ref{r}`).
- `Papers/arxiv_2510_16864/Convergence.lean`: Finite-length trajectory convergence under KL, semialgebraic convergence, and coercivity sufficient condition (`Theorem \ref{convergence}`, `Corollary \ref{sa}`, `Remark \ref{cond-x-bound}`).
- `Papers/arxiv_2510_16864/Rates.lean`: Differentiable Li–Pong exponent transfer (`HasLojasiewiczExponentAt.regEnergy_diag`), Łojasiewicz convergence rate trichotomy (`Theorem \ref{th-conv-rate}`), and objective-level rate corollary (`Corollary \ref{cuse}`).
- `Papers/arxiv_2510_16864/ConvexRates.lean`: Strongly convex coercivity, unique global minimization, exponent `1 / 2` verification, superlinear rate `‖x(t) - x*‖ ≤ a₁ exp (-a₂ t²)` (`Theorem \ref{ratestrconv}`), and joint 2D non-vacuity witness (`joint_nonvacuity_euclidean2`).
- `## Formalization Notes`: Formalization notes (`None.`).

## Source-to-Lean Correspondence

| Source item (`correctednewsys.tex`) | Lean declaration(s) in `Papers.arxiv_2510_16864` |
|:--- |:--- |
| Section 2, `crit(g)` & Fermat rule | `criticalPoints`, `mem_criticalPoints_of_isLocalMin`, `mem_criticalPoints_of_isMinOn` |
| `Definition \ref{abs-cont}` | `IsLocallyAbsContOn` |
| `Remark \ref{rem-abs-cont}` | `IsLocallyAbsContOn.comp_lipschitzWith`, `IsLocallyAbsContOn.ae_norm_deriv_comp_le` |
| `Lemma \ref{fejer-cont1}`, `Lemma \ref{fejer-cont2}` | `ODE.exists_tendsto_of_ae_deriv_le_integrableOn`, `ODE.tendsto_zero_of_memLp_ae_deriv_le_memLp` |
| `Definition \ref{KL-property}` | `HasKLPotentialAt`, `IsKLPotential`, `isKLPotential_of_isSubdiffKLFun` |
| `Lemma \ref{unif-KL-property}` | `exists_uniform_kl_of_isCompact` |
| `Definition \ref{Lexpo}` | `HasLojasiewiczExponentAt`, `HasLojasiewiczExponentAt.hasKLPotentialAt` |
| `Definition \ref{str-sol}` | `IsStrongGlobalSolution` |
| `Theorem \ref{uniq}` | `existsUnique_isStrongGlobalSolution` |
| `Lemma \ref{thirdderiv11}` | `IsStrongGlobalSolution.ae_norm_thirdDeriv_le` |
| `Theorem \ref{abstr}` | `IsStrongGlobalSolution.asymptotic_regularity` |
| `Lemma \ref{reg}` | `IsStrongGlobalSolution.regEnergy_properties`, `IsStrongGlobalSolution.regEnergy_compact_omegaLimitSet` |
| `Remark \ref{r}` | `IsStrongGlobalSolution.tendsto_regEnergy_subseq` |
| `Theorem \ref{convergence}` | `IsStrongGlobalSolution.eventually_const_of_regEnergy_eq`, `IsStrongGlobalSolution.converges_of_isKLPotential` |
| `Corollary \ref{sa}` | `IsStrongGlobalSolution.converges_of_isSemialgebraic` |
| `Remark \ref{cond-x-bound}` | `IsStrongGlobalSolution.bddBelow_and_isBounded_of_coercive` |
| `Theorem \ref{th-conv-rate}` | `IsStrongGlobalSolution.rate_of_regEnergy_lojasiewicz` |
| Li–Pong Theorem 3.6 & `Corollary \ref{cuse}` | `HasLojasiewiczExponentAt.regEnergy_diag`, `IsStrongGlobalSolution.rate_of_lojasiewicz` |
| `Theorem \ref{ratestrconv}` | `IsStrongGlobalSolution.rate_of_strongConvexOn`, `existsUnique_min_and_rate_of_strongConvexOn` |
