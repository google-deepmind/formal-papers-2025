# Switched Systems Control via Discreteness-Promoting Regularization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (proved under standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`) of Masaaki Nagahara, Takuya Ikeda, and Ritsuki Hoshimoto, *Switched Systems Control via Discreteness-Promoting Regularization* (`arXiv:2505.01803`).

## Source & Attribution

- **Title**: *Switched Systems Control via Discreteness-Promoting Regularization*
- **Author(s)**: Masaaki Nagahara, Takuya Ikeda, Ritsuki Hoshimoto
- **Copyright**: Copyright © 2025 Masaaki Nagahara, Takuya Ikeda, Ritsuki Hoshimoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.01803 (`arXiv:2505.01803v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical definitions, optimization formulations, regularization properties, optimality results, discrete-time approximations, and benchmark system analyses in Sections I–V of `arXiv:2505.01803` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero open-conjecture hypotheses:

1. **Switched & Relaxed Control Formulation (`Papers/arxiv_2505_01803/Formulation.lean`)**:
   - Finite-dimensional $\ell^p$ norms, Hadamard products, and $L^p([0, T])$ signal quantities (Section I Notation, Eqs. (1)–(3)).
   - Carathéodory state trajectories for continuous-time linear switched systems $\dot{x}(t) = A_{\sigma(t)} x(t)$ and their one-hot control-affine reformulation $\dot{x}(t) = \Phi(x(t)) u(t)$, finite-horizon origin non-reachability for $\xi \neq 0$, and exact equivalence between optimal switching signals (Problem 1) and optimal one-hot controls (Problem 2) (Sections II–III.A, Eqs. (4)–(10)).
   - Standard $(N-1)$-simplex relaxation $\mathcal{U} = \operatorname{conv}\{e_1, \dots, e_N\}$, regularized objective $J_\lambda(u) = x(T)^\top Q x(T) + \lambda \int_0^T \psi(u(t))\,dt$ (Problem 3), constancy of the sum-of-absolute-values (SOAV) penalty on $\mathcal{U}$, difference-of-convex (DC) representation $\|u\|_{L^1} - \|u\|_{L^2}^2$ of $\psi(u) = \|u \odot (1 - u)\|_1$, and discreteness-promoting regularizer characterization (Assumption 1), including verification for $u(1-u)$ and $\|u \odot (1-u)\|_1$ and refutation for SOAV and shifted SOAV (Sections III.A–III.B, Eqs. (11)–(19)).

2. **Pontryagin Maximum Principle & Relaxation Validity (`Papers/arxiv_2505_01803/Validity.lean`)**:
   - Pointwise simplex mode-maximization lemma for descending Hamiltonian weights $\rho_1 = \cdots = \rho_m > \rho_{m+1} \ge \cdots \ge \rho_N$ and permutation-sorted argmax characterization (Section III.C, Lemma 1, Eqs. (20)–(22)), together with a counterexample at $\lambda = 0$.
   - Free-endpoint Bolza Pontryagin Maximum Principle (Section III.C, Eq. (23)), proved directly via needle variations and Carathéodory $L^1$ adjoint duality.
   - Almost-everywhere one-hot characterization of optimal relaxed controls (Lemma 2, Eq. (24)) and exact optimality transfer from Problem 3 to Problems 2 and 1 (Theorem 1, Eq. (25)), accompanied by a planar two-mode unstable switching witness confirming joint non-vacuity and sharpness at $\lambda = 0$.

3. **Zero-Order-Hold Discretization, Forward Euler Consistency & Benchmarks (`Papers/arxiv_2505_01803/Discretization.lean`)**:
   - Uniform subinterval partitions, piecewise-constant zero-order-hold controls, exact regularization quadrature $\Omega(u_{\mathrm{ZOH}}) = h \sum_{l=0}^{K-1} \psi(\mathbf{u}[l])$, forward Euler discrete-time optimal control (Problem 4), compact attainment of discrete minimizers, and global $O(h)$ trajectory and uniform $O(1/K)$ cost convergence (Section IV, Eqs. (26)–(32)).
   - Positive real eigenmode instability criterion ($\det M < 0$ in dimension 2) and verification of unstable subsystems, existence of discrete optimal controls, and cost-reducing switching schedules for the two-mode and three-mode benchmarks (Section V, Examples 1–2, Eqs. (33)–(34)). Closed-loop trajectory plots in Figures 2–7 are numerical simulation illustrations outside the deductive scope.

## Module Map

- [`Papers/arxiv_2505_01803.lean`](Papers/arxiv_2505_01803/) — Root module re-exporting all submodules.
- [`Papers/arxiv_2505_01803/Formulation.lean`](Papers/arxiv_2505_01803/Formulation.lean) — Vector/signal norms, Carathéodory switched and control-affine trajectories, Problems 1–3, SOAV constancy, $L^1 - L^2$ DC structure, and Assumption 1.
- [`Papers/arxiv_2505_01803/Validity.lean`](Papers/arxiv_2505_01803/Validity.lean) — Lemma 1, free-endpoint Bolza Pontryagin Maximum Principle, Lemma 2, Theorem 1, and planar unstable switching witness.
- [`Papers/arxiv_2505_01803/Discretization.lean`](Papers/arxiv_2505_01803/Discretization.lean) — Zero-order-hold discretization, forward Euler Problem 4, compact existence, $O(h)$ convergence, and Examples 1–2.
- `## Formalization Notes` — Source verification notes (`None.`).
