# Minimax Theorems for Possibly Nonconvex Functions (`arXiv:2510.26710`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Minimax Theorems for Possibly Nonconvex Functions*
- **Author(s)**: Nguyen Nang Thieu, Nguyen Dong Yen
- **Copyright**: Copyright © 2025 Nguyen Nang Thieu, Nguyen Dong Yen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26710 (`arXiv:2510.26710v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers all definitions, remarks, theorems, claims, and examples of Nguyen Nang Thieu and Nguyen Dong Yen, *Minimax Theorems for Possibly Nonconvex Functions* (`arXiv:2510.26710`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Extended-real minimax calculus & saddle-point duality** (`Section 1`): extended-real image extrema (`erealSupOn`, `erealInfOn`), extended-real maximin and minimax functionals (`erealMaximinOn`, `erealMinimaxOn`), the unconditional weak minimax inequality (`erealMaximinOn_le_erealMinimaxOn`), saddle-point duality (`erealMaximinOn_eq_and_erealMinimaxOn_eq_of_isSaddlePointOn`, `erealMaximinOn_eq_erealMinimaxOn_of_isSaddlePointOn`), and bridges to real-valued `GameTheory.maximinValue` and `GameTheory.minimaxValue`.
- **Closure & empty-set invariance (`Section 2`, Remarks 2.1–2.2)**: invariance of $\inf_{y \in Y} \|y\|^2$ and $\inf_{x} \sup_{y \in Y} \mathcal{L}(x, y)$ under topological closure (`inf_norm_sq_closure_eq`, `erealMinimaxOn_proxShiftLagrangian_closure_right`), and the empty-set inequality (`erealMinimaxOn_proxShiftLagrangian_empty_right_le`).
- **Minimax theorems for proximal-shifted Lagrangians & negative resolution of Problem 1 (`Section 1` & `Section 2`, Theorems 2.3–2.5)**:
  - **Theorem 2.4** (`hilbert_proxShiftLagrangian_minimax`): strong minimax equality and saddle-point existence for $\mathcal{L}(x, y) = J(x + y) - \frac{L}{2}\|y\|^2$ on $\mathcal{H} \times Y$, where $\mathcal{H}$ is an arbitrary real Hilbert space, $Y \subseteq \mathcal{H}$ is nonempty closed convex, and $J : \mathcal{H} \to \mathbb{R}$ is Fréchet differentiable with $L$-Lipschitz gradient and admits a global minimizer.
  - **Theorem 2.3** (`euclidean_proxShiftLagrangian_minimax`): specialization to $\mathbb{R}^n$ ($n \ge 1$) when $J$ is coercive ($\lim_{\|x\| \to +\infty} J(x) = +\infty$) and has $L$-Lipschitz gradient.
  - **Problem 1 resolution** (`problem1_negative_resolution`): proof that for every $n \ge 1$, every convex set $Y \subseteq \mathbb{R}^n$, and every coercive $C^1$ function $J : \mathbb{R}^n \to \mathbb{R}$ with $L$-Lipschitz gradient, the strict inequality of Problem 1 cannot hold.
  - **Theorem 2.5** (`euclidean_perturbedProxShiftLagrangian_minimax`): strong minimax equality and saddle-point existence for the perturbed kernel $f(x, y) = J(x + y) - \frac{L}{2}\|y\|^2 + \gamma(y)$ on $\mathbb{R}^n \times Y$ ($n \ge 1$) with concave continuous $\gamma : \mathbb{R}^n \to \mathbb{R}$.
- **Illustrative one-dimensional example (`Section 3`, Example 3.1 & Claim 1)**: verification of $C^1$ regularity (`contDiff_example1J`), nonconvexity, nonconcavity, non-quasiconvexity, non-pseudoconvexity, coercivity, $2$-Lipschitz continuity of the gradient (`lipschitzWith_two_gradient_example1J`), unique global minimum at $-\pi/2$, and unique saddle point $(-\pi/2, 0)$ with saddle value $-1$ (`isSaddlePointOn_example1L_iff`, `existsUnique_isSaddlePointOn_example1L`, `example1L_minimax_eq_neg_one`).

## Module Map

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 | `Papers/arxiv_2510_26710/ERealMinimax.lean` | `erealSupOn`, `erealInfOn`, `erealMaximinOn`, `erealMinimaxOn`, `erealMaximinOn_le_erealMinimaxOn`, `erealMaximinOn_eq_and_erealMinimaxOn_eq_of_isSaddlePointOn` |
| Sections 1–3 | `Papers/arxiv_2510_26710/ProxShiftLagrangian.lean` | `proxShiftLagrangian`, `perturbedProxShiftLagrangian`, `erealMaximinOn_proxShiftLagrangian_eq`, `erealMaximinOn_perturbedProxShiftLagrangian_eq`, `IsPseudoconvexOn` |
| Sections 1–2 (`\label{Sect-2}`, Theorems 2.3–2.5) | `Papers/arxiv_2510_26710/MinimaxTheorems.lean` | `inf_norm_sq_closure_eq`, `erealMinimaxOn_proxShiftLagrangian_closure_right`, `hilbert_proxShiftLagrangian_minimax`, `euclidean_proxShiftLagrangian_minimax`, `problem1_negative_resolution`, `euclidean_perturbedProxShiftLagrangian_minimax` |
| Section 3 (`\label{Sect-3}`, Example 3.1) | `Papers/arxiv_2510_26710/IllustrativeExample.lean` | `example1J`, `contDiff_example1J`, `not_convexOn_example1J`, `not_quasiconvexOn_example1J`, `not_isPseudoconvexOn_example1J`, `lipschitzWith_two_gradient_example1J`, `isSaddlePointOn_example1L_iff`, `example1L_minimax_eq_neg_one` |
| Root umbrella | `Papers/arxiv_2510_26710.lean` | Re-exports all four modules under `Papers.arxiv_2510_26710` |
