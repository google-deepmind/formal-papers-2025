# Symbolic Neural Ordinary Differential Equations (`arXiv:2503.08059v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, dynamical system equations, and theoretical results from *Symbolic Neural Ordinary Differential Equations* (`arXiv:2503.08059v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Compactness, Jet Regularity, and Continuity of $\bm{F}$ in Theorem 1 (`Formatting-Instructions-LaTeX-2025.tex`, lines 314–324)**:
   In Theorem 1 of `arXiv:2503.08059v1`, the universal quantification over all $\bm{u} \in C(\Omega \times [0, T])$ appears inside the scope of the existential parameters $K, \bm{W}_k, \bm{b}_k$, the spatial regularity assumption on $\bm{s}$ is written as $\bm{s}(\cdot, 0) \in C(\Omega)$ even though the first layer $\bm{L}_1$ contains spatial partial derivatives up to order $q$, and Theorem 1 states only $\Omega \subset \mathbb{R}^d$ and describes $\bm{F}$ as any nonlinear function without explicitly assuming compactness of $\Omega$ or continuity of $\bm{F}$. For any fixed depth $K$ and weights $(\bm{W}_k, \bm{b}_k)$, a `SymNet` evaluates to a multivariate polynomial of bounded degree on $\bm{L}_1$, so uniform approximation within $\varepsilon > 0$ cannot hold simultaneously over all unbounded inputs $\bm{u} \in C(\Omega \times [0, T])$. In `Papers/arxiv-2503.08059/Counterexamples.lean` (`exists_polynomial_eq_symNet_eval` and `not_unbounded_universal_approx_sin`), we prove on the `SymNet` carrier that no `SymNet 1 1` uniformly approximates $u \mapsto \sin(u)$ within $\varepsilon = 1/2$ across all $u \in \mathbb{R}$. Furthermore, compactness of $\Omega$ (so that $\Omega \times [0, T]$ is compact) and continuity of $\bm{F}$ are also required for Stone–Weierstrass approximation. Restricting $(\bm{u}, \bm{s})$ to any compact family $\mathcal{C}$ of trajectories whose spatial derivatives up to order $q$ are jointly continuous on a compact domain $\Omega \times [0, T]$ ensures that the $q$-jet dictionary $\bm{L}_1$ maps $\mathcal{C} \times \Omega \times [0, T]$ onto a compact subset of $\mathbb{R}^{S_d(d_s, q)}$, under which Stone–Weierstrass approximation applies to any continuous $\bm{F}$ and the universal approximation conclusion holds (`snode_universal_approximation` in `Papers/arxiv-2503.08059/UniversalApprox.lean`).

2. **Readout Layer Index Notation in Theorem 1 (`Formatting-Instructions-LaTeX-2025.tex`, line 320)**:
   The readout expression in Theorem 1 (line 320 of `Formatting-Instructions-LaTeX-2025.tex`) writes the final approximation bound as $\lvert \bm{F}(\bm{u}, \bm{s}) - (\bm{W}_n \bm{L}_n + \bm{b}_n) \rvert < \varepsilon$ using an unbound index $n$ after $K$ hidden multiplication layers; Figure 1 (lines 245–252) confirms that the readout layer index is $n = K + 1$, matching `SymNet.eval` in `Papers/arxiv-2503.08059/Defs.lean`.

## Source & Attribution

- **Title**: *Symbolic Neural Ordinary Differential Equations*
- **Author(s)**: Xin Li, Chengli Zhao, Xue Zhang, Xiaojun Duan
- **Copyright**: Copyright © 2025 Xin Li, Chengli Zhao, Xue Zhang, Xiaojun Duan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.08059 (`arXiv:2503.08059v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, constructions, ODE/PDE formulations, and formal theorems in the compiled LaTeX source (`Formatting-Instructions-LaTeX-2025.tex`, `arXiv:2503.08059v1`) under standard Lean axioms:

- **SNODE Architecture & Three-Stage Training Objectives** (`Defs.lean`): Multi-layer Symbolic Neural Networks (`SymNet`) with recursive Hadamard-product feature augmentation $\bm{L}_{k+1} = [\bm{\psi}_k \odot \bm{\phi}_k, \bm{L}_k^\top]^\top$, composite vector fields $\hat{\bm{F}} = \hat{\bm{F}}_1 + \hat{\bm{F}}_2$ combining `SymNet` and `GeNN`, continuous-depth `ODESolve` trajectories and their integral characterization, Euler/RK4 numerical steps, and the three-stage loss functionals $\mathcal{L}_1, \mathcal{L}_2, \mathcal{L}_3$.
- **First-Layer Dictionary Cardinality** (`MultiIndexCount.lean`, Theorem 2): Exact multi-index count $\lvert\{\alpha \in \mathbb{N}^d : \lvert\alpha\rvert \le q\}\rvert = \binom{q + d}{d} = \mathrm{multichoose}(d + 1, q)$, equivalence with the recursive formula $S_d(d_s, q)$, and the practical upper bound $S_d(d_s, q) \le 35 d_s + d_u$ for $d \le 3$ and $q \le 4$.
- **Universal Approximation Theorem for SNODEs** (`UniversalApprox.lean`, Theorem 1): Subalgebra closure of `SymNet` realizations, Stone–Weierstrass uniform approximation on compact subsets of $\mathbb{R}^m$, and uniform $\varepsilon$-approximation over compact families of $C^q$-in-space trajectories on compact domains $\Omega \times [0, T]$.
- **Fourier Spatial Differentiation & Benchmark Dynamical Systems** (`FourierAndSystems.lean`): Integration-by-parts proof of the periodic Fourier differentiation identity $\mathscr{F}(\partial_x f)(k) = 2\pi i k \mathscr{F}(f)(k)$, discrete spectral derivative multipliers, and the parametric ODE/PDE systems from Section 4 (1D Riccati ODE with exact zero-parameter trajectory, saddle-node, pitchfork, and Hopf bifurcation normal forms with limit-cycle radial invariance, Diffusion-Reaction, Kuramoto–Sivashinsky, and 2D Navier–Stokes vorticity-streamfunction equations).
- **Boundary Counterexample & Exact Realization Witness** (`Counterexamples.lean`): Counterexample demonstrating why uniform approximation in Theorem 1 requires a compact jet/trajectory family (see `## Formalization Notes`), alongside an exact 1-layer `SymNet` realizing the nonlinear Riccati vector field.

Empirical benchmark tables (Tables 1 and 2) and appendices referenced in the text but omitted from the arXiv source archive are outside the scope of formalization.

## Module Map

- `Papers/arxiv-2503.08059.lean` — Root module importing all formalization components.
- `Papers/arxiv-2503.08059/Defs.lean` — `SymNet`, `SnodeVectorField`, `IsSnodeSolution`, numerical solvers, and training losses.
- `Papers/arxiv-2503.08059/MultiIndexCount.lean` — Theorem 2 (`S_d(d_s, q)`) and multi-index combinatorics.
- `Papers/arxiv-2503.08059/UniversalApprox.lean` — Theorem 1 (universal approximation theorem for SNODEs).
- `Papers/arxiv-2503.08059/FourierAndSystems.lean` — Periodic Fourier differentiation and Section 4 ODE/PDE systems.
- `Papers/arxiv-2503.08059/Counterexamples.lean` — Unbounded-domain counterexample and Riccati realization witness.
- `## Formalization Notes` — Statement discrepancies and formalization notes.
