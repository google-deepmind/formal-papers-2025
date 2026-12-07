# Formalization of *Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on Ultra-discretization Formula*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Read against `main_arXiv.tex` (`arXiv:2509.19886v1`, *Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on Ultra-discretization Formula* by Natsuki Akaishi, Koki Yamada, and Kohei Yatabe).

### 1. Strict vs. Non-Strict Spectral Bound at the Origin (Section IV-B, Theorem 5)

- **Source location**: Section IV-B, Eq. `\label{eq:bound}` (`main_arXiv.tex`, lines 893–901).
- **Source statement**: For $\lambda > 0$ and $\mu > 0$,
  $$L_{\nabla\psi(\mathbf{x})} < \max\left(|H^{(\mathbf{x})}_{1,1}| + \vartheta^{(\mathbf{x})}_1, \dots, |H^{(\mathbf{x})}_{N,N}| + \vartheta^{(\mathbf{x})}_N\right),$$
  where $\vartheta^{(\mathbf{x})}_n = \frac{N}{\mu}\left|\tanh\left(\frac{x_n}{\lambda}\right)\right|\varphi^{(\mathbf{x})}_n$.
- **Note**: The inequality is non-strict (`≤`) in general and attains equality at $\mathbf{x} = \mathbf{0} \in \mathbb{R}^N$ (for any $N \ge 1$, $\lambda > 0$, $\mu > 0$). At $\mathbf{x} = \mathbf{0}$, $\tanh(0 / \lambda) = 0$ and $\varphi_n^{(\mathbf{0})} = 1/N$, so $\vartheta_n^{(\mathbf{0})} = 0$ and $\mathbf{H}^{(\mathbf{0})} = \frac{1}{\lambda}\mathbf{I}_N$; both the spectral norm $\|\mathbf{H}^{(\mathbf{0})}\|_{\mathrm{sp}}$ and the upper bound $\max_n(|H^{(\mathbf{0})}_{n,n}| + \vartheta^{(\mathbf{0})}_n)$ equal $\frac{1}{\lambda}$.
- **Formalization**:
  - Counterexample at $\mathbf{x} = \mathbf{0}$: `Papers.arxiv_2509_19886.ulpensHessian_zero` and `Papers.arxiv_2509_19886.spectralNorm_ulpensHessian_zero` (`HessianSmoothness.lean`).
  - General non-strict bound: `Papers.arxiv_2509_19886.spectralNorm_ulpensHessian_le_localBound` (`HessianSmoothness.lean`).
  - Strict bound on vectors with all nonzero coordinates: `Papers.arxiv_2509_19886.spectralNorm_ulpensHessian_lt_localBound_of_forall_ne_zero` (`HessianSmoothness.lean`).

### 2. Sign of the Origin Bias $-\psi(\mathbf{0})$ (Section III-E, Footnote 2)

- **Source location**: Section III-E, Footnote 2 (`main_arXiv.tex`, line 624).
- **Source statement**: *"The bias is added to each plot so that it has a value of 0 at the origin, i.e., $-\psi(\mathbf{0}) = -2(\mu - \lambda)\ln 2$ is added."*
- **Note**: In two dimensions ($N = 2$) with $\lambda > 0$ and $\mu > 0$, evaluating Eq. `(11)` at $\mathbf{x} = \mathbf{0}$ yields
  $$\psi(\mathbf{0}) = -2\mu \ln\left(2 \cdot 2^{-\lambda/\mu}\right) = 2(\lambda - \mu)\ln 2 = -2(\mu - \lambda)\ln 2.$$
  Consequently, the additive offset $-\psi(\mathbf{0})$ needed so that $\psi(\mathbf{x}) - \psi(\mathbf{0})$ vanishes at $\mathbf{0}$ is $+2(\mu - \lambda)\ln 2$ rather than $-2(\mu - \lambda)\ln 2$.
- **Formalization**: `Papers.arxiv_2509_19886.ulpens_zero` and `Papers.arxiv_2509_19886.ulpens_zero_fin_two` (`Ulpens.lean`).

### 3. One-Dimensional Edge Case in Large-$\mu$ Divergence (Section III-E Remark)

- **Source location**: Section III-E (`main_arXiv.tex`, line 610).
- **Source statement**: *"the function $\psi$ in \eqref{eq:psi} itself cannot be defined when $\mu \to \infty$ because $\psi(\mathbf{x}) \to -\infty$ for all $\mathbf{x}$."*
- **Note**: Divergence $\psi(\mathbf{x}) \to -\infty$ as $\mu \to +\infty$ holds for all dimensions $N > 1$ (since $\psi(\mathbf{x}) \sim -N\mu \ln N$). In the one-dimensional case $N = 1$ with $\mu > 0$, $\psi(\mathbf{x})$ reduces identically to $h^\lambda_{\mathrm{abs}}(x_1)$, which is independent of $\mu$ and remains finite as $\mu \to +\infty$.
- **Formalization**:
  - One-dimensional identity: `Papers.arxiv_2509_19886.ulpens_fin_one` (`Ulpens.lean`).
  - Divergence to $-\infty$ for $N > 1$: `Papers.arxiv_2509_19886.tendsto_ulpens_mu_atTop_atBot` (`Ulpens.lean`).

## Source & Attribution

- **Title**: *Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on Ultra-discretization Formula*
- **Author(s)**: Natsuki Akaishi, Koki Yamada, Kohei Yatabe
- **Copyright**: Copyright © 2025 Natsuki Akaishi, Koki Yamada, Kohei Yatabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.19886 (`arXiv:2509.19886v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, propositions, theorems, algorithms, and analytical properties in Natsuki Akaishi, Koki Yamada, and Kohei Yatabe, *Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on Ultra-discretization Formula* (`arXiv:2509.19886v1`, `main_arXiv.tex`). All declarations live inside `namespace Papers.arxiv_2509_19886` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content (Sections I–V)**:
  - Regularized linear inverse problem objective $f(\mathbf{x}) = g_{\mathbf{s}}(\mathbf{x}) + \gamma\,r(\mathbf{x})$, smooth least-squares data fidelity, coordinate $\ell_1$ norm and signum map, disjoint group partitions with $\ell_{2,1}$ structured norms, ordered weighted $\ell_1$ (OWL) penalties, and coordinate extrema (Sections I–II).
  - Ultra-discretization smooth maximum (Fact 1), smoothly approximated absolute value $h^\lambda_{\mathrm{abs}}$ (Definition 1, Proposition 1), smoothly approximated minimum $h^\mu_{\min}$ (Definition 2, Proposition 2), ULPENS penalty $\psi$ and its Euclidean gradient $\nabla\psi$ (Definition 3, Proposition 3), small-parameter convergence $\psi(\mathbf{x}) \to N\min(|\mathbf{x}|)$ (Theorem 1), asymptotic $\ell_1$-subgradient recovery $[\nabla\psi(\mathbf{x})]_n \to \mathrm{sign}(x_n)$ (Theorem 2), continuity of $\boldsymbol{\varphi}^{(\mathbf{x})}$ in $\mu > 0$ (Proposition 4), and structured-sparsity extension $\psi^{\mathcal{G}}$ via $h^\lambda_{\ell_2}$ (Definitions 4–5, Propositions 5–6) (Section III).
  - Simplex and ordered-weighting properties of the adaptive weights $\boldsymbol{\varphi}^{(\mathbf{x})}$ (Theorem 3, including minimum-multiplicity bounds and zero-$\mu$ concentration), closed-form Hessian $\mathbf{H}^{(\mathbf{x})}$ (Proposition 7), Gershgorin spectral norm bounds and global $L$-smoothness of $\nabla\psi$ (Theorems 4–5), overflow-safe gradient algorithm (`algGradUlpens`, Algorithm 1) with working-precision lower bound on $\lambda$, scale-invariant parameter tuning $\mu_{\mathrm{tuned}} = \nu\phi$ and its small-$\lambda$ limit, large-$\mu$ Hessian asymptotics (Section V-D), and a concrete four-dimensional two-block sparse linear inverse problem benchmark (Sections IV–V).
- **Boundary**: The stochastic MATLAB simulations and empirical plots in Section V (Gaussian noise draws, `bayesopt` hyperparameter searches, and numerical eigenvalue histograms) are not executed as numerical experiments; instead, the deterministic mathematical models, group partitions, asymptotic Hessian formulas, and a concrete sparse/block-sparse recovery benchmark are formalized.
- **Statement discrepancies**: Three minor statement discrepancies in `arXiv:2509.19886v1` (strict vs. non-strict inequality at $\mathbf{x} = \mathbf{0}$ in Theorem 5, a sign in Footnote 2 for $-\psi(\mathbf{0})$, and the $N = 1$ edge case in the Section III-E $\mu \to +\infty$ remark) are documented with formal counterexamples and sharp statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2509_19886.lean`](Papers/arxiv_2509_19886/) — Umbrella module re-exporting all five paper modules.
- [`Preliminaries.lean`](Papers/arxiv_2509_19886/Preliminaries.lean) — Regularized cost, least-squares fidelity, $\ell_1$/$\ell_{2,1}$/OWL norms, group partitions, and coordinate extrema (Sections I–II).
- [`SmoothApproximations.lean`](Papers/arxiv_2509_19886/SmoothApproximations.lean) — Ultra-discretization maximum and smooth approximations $h^\lambda_{\mathrm{abs}}$, $h^\mu_{\min}$, and $h^\lambda_{\ell_2}$ (Section III-A–C, III-F).
- [`Ulpens.lean`](Papers/arxiv_2509_19886/Ulpens.lean) — ULPENS penalty $\psi$, adaptive weights $\boldsymbol{\varphi}^{(\mathbf{x})}$, gradient $\nabla\psi$, asymptotic limits, structured sparsity $\psi^{\mathcal{G}}$, and ordered simplex properties (Sections III-D–F, IV-A).
- [`HessianSmoothness.lean`](Papers/arxiv_2509_19886/HessianSmoothness.lean) — Closed-form Hessian $\mathbf{H}^{(\mathbf{x})}$, Gershgorin spectral norm bounds, global $L$-smoothness, and large-$\mu$ Hessian limits (Sections IV-B, V-D).
- [`Implementation.lean`](Papers/arxiv_2509_19886/Implementation.lean) — Overflow-safe gradient calculation (Algorithm 1), working-precision $\lambda$ lower bound, scale-invariant $\mu$ tuning, and four-dimensional signal-recovery benchmark (Sections IV-C–D, V-A–B).
- `## Formalization Notes` — Statement discrepancies and formalization notes for `arXiv:2509.19886v1`.
