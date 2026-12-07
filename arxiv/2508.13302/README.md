# A First Order Algorithm on an Optimization Problem with Improved Convergence when Problem is Convex

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chee-Khian Sim, *A First Order Algorithm on an Optimization Problem with Improved Convergence when Problem is Convex* (`arXiv:2508.13302v1`, `NonconvexFISTA_Ver6.tex`).

## Source & Attribution

- **Title**: *A First Order Algorithm on an Optimization Problem with Improved Convergence when Problem is Convex*
- **Author(s)**: Chee-Khian Sim
- **Copyright**: Copyright © 2025 Chee-Khian Sim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13302 (`arXiv:2508.13302v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, remarks, propositions, lemmas, and theorems in the compiled LaTeX source (`NonconvexFISTA_Ver6.tex`, `arXiv:2508.13302v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Composite optimization setup & lower curvature modulus**: Smooth possibly nonconvex $f : H \to \mathbb{R}$ with $L$-Lipschitz gradient on a closed convex set $\Omega \subseteq H$, plus proper lower semicontinuous convex $h : H \to \overline{\mathbb{R}}$ with closed bounded effective domain $\mathrm{dom}\,h \subseteq \Omega$, and minimal lower curvature modulus $\underline{m} \in [0, L]$ satisfying $\underline{m} = 0 \iff f \text{ is convex on } \Omega$.
- **Algorithm mFISTA & convexity detection**: Trajectories $(y_k, x_k, v_k, L_k)$ with Nesterov weights $a_k$, verifying $v_k - \nabla f(y_k) \in \partial h(y_k)$ and $0 \le L_k \le \underline{m} \le L$ (with $L_k = 0$ automatically when $f$ is convex on $\Omega$).
- **Non-asymptotic iteration complexity (Theorem 4.2 & Remark 4.3)**:
  - General nonconvex case: $\min_{1 \le k \le n} \|v_k\| = \mathcal{O}(n^{-1/2})$ and $\mathcal{O}(\epsilon^{-2})$ iterations to reach an $\epsilon$-approximate stationary pair.
  - Convex case: $\min_{1 \le k \le n} \|v_k\| = \mathcal{O}(n^{-3/2})$, $\mathcal{O}(\epsilon^{-2/3})$ iterations to reach an $\epsilon$-approximate stationary pair, $\phi(y_n) - \phi(y^\ast) = \mathcal{O}(n^{-2})$ objective gap convergence, and $\mathcal{O}(\epsilon^{-1/2})$ function-value iteration complexity.
- **Asymptotic convergence rates (Theorems 4.4 & 4.5)**:
  - Convex case: $\min_{1 \le k \le n} \|v_k\| = o(n^{-3/2})$ and $o(\epsilon^{-2/3})$ iteration complexity as $\epsilon \to 0^+$.
  - General nonconvex case under iterate convergence $y_k \to y^{\ast\ast}$: $\min_{1 \le k \le n} \|v_k\| = o(n^{-1/2})$ and $o(\epsilon^{-2})$ iteration complexity as $\epsilon \to 0^+$.
- **Existence, witnesses, and counterexamples**: Finite-dimensional existence of global minimizers and Algorithm mFISTA sequences (and finite-dimensional $\mathbb{R}^n$ versions of Theorems 4.2 & 4.4 without an explicit minimizer hypothesis), 2-dimensional nonconvex and convex joint non-vacuity witnesses, a 1-dimensional counterexample to a printed norm term in Lemma 4.1 / Equation (26), and a 2-dimensional counterexample to the printed momentum-weight exponents in Equation (34) (see `## Formalization Notes`).

## Formalization Notes

- **Differentiability on the constraint set in Problem (3) (`NonconvexFISTA_Ver6.tex:245–260`, `arXiv:2508.13302v1`)**:
  - `Papers.arxiv_2508_13302.IsSmoothCompositeProblem` (`Papers/arxiv_2508_13302/Defs.lean`) assumes `∀ u ∈ Ω, DifferentiableAt ℝ f u` (Fréchet differentiability at every point of the closed convex set $\Omega$), matching the source paper's requirement that $f$ has $L$-Lipschitz continuous gradient on $\Omega$ while ensuring Mathlib's total `gradient f u` coincides with the ambient Fréchet gradient at every $u \in \Omega$ without assuming differentiability outside $\Omega$.
- **Curvature remainder norm in Lemma 4.1 (`NonconvexFISTA_Ver6.tex:641`, `arXiv:2508.13302v1`) and Equation (26) (`NonconvexFISTA_Ver6.tex:726`)**:
  - The printed statement of Lemma 4.1 writes the curvature remainder term on the right-hand side as $\frac{\underline{m} - L_k}{2} a_{k-1} \| y^\ast - y_k \|^2$, and Equation (26) sums this term as $\frac{1}{2} \sum_{k=2}^n (\underline{m} - L_k) a_{k-1} \| y^\ast - y_k \|^2$.
  - In the proof of Lemma 4.1 (`NonconvexFISTA_Ver6.tex:663–674`), Equation (24) derives $\frac{\underline{m} - L_k}{2} a_{k-1} \| y^\ast - x_k \|^2$, and Proposition 3.3 applies only to the $2 L a_{k-1}[\dots]$ bracket, leaving $\| y^\ast - x_k \|^2$ unchanged.
  - `Papers.arxiv_2508_13302.key_inequality_printed_counterexample` (`Papers/arxiv_2508_13302/Examples.lean`) constructs a concrete 1-dimensional problem on `EuclideanSpace ℝ (Fin 1)` ($\Omega = [-10, 10]$, $f(y) = -\frac{1}{2}\|y\|^2$, $h = I_\Omega$, $L = 1$, $C = 10$, $\underline{m} = 1$, $y_0 = 1$, $y^\ast = 10$, generating $y_1 = x_2 = 5/4$, $y_2 = 25/16$, $L_2 = 0$) where both the printed Lemma 4.1 ($k = 2$) and Equation (26) ($n = 2$) inequalities with $\|y^\ast - y_k\|^2$ fail, while the inequality with $\|y^\ast - x_k\|^2$ holds.
  - Accordingly, `Papers.arxiv_2508_13302.key_inequality` and `Papers.arxiv_2508_13302.sum_key_inequality` (`Papers/arxiv_2508_13302/Convergence.lean`) state and prove the bound with $\|y^\ast - x_k\|^2$. Because $\|x_k - y^\ast\| \le 4C$ for all $k \ge 1$ (`Papers.arxiv_2508_13302.IsMFISTASeq.norm_x_sub_le_four_mul`), replacing $2C^2$ by $8C^2$ in Equation (28) preserves every non-asymptotic and asymptotic iteration complexity theorem in the paper.
- **Weight exponent in Equation (34) (`NonconvexFISTA_Ver6.tex:869`, `arXiv:2508.13302v1`)**:
  - In the proof of Theorem 4.5, when summing Lemma 4.1 from $k = n + 1$ to $2n$, Equation (34) prints $a_{n-1}^2 [y_n - y_{n-1}]$ and $a_{2n-1}^2 [y_{2n} - y_{2n-1}]$ inside the momentum norm difference (and omits a $+$ sign after the objective difference on line 868 while carrying $\|y^{\ast\ast} - y_k\|^2$ from Lemma 4.1) rather than the linear Nesterov weights $a_{n-1} [y_n - y_{n-1}]$ and $a_{2n-1} [y_{2n} - y_{2n-1}]$ from Lemma 4.1 (`NonconvexFISTA_Ver6.tex:640`).
  - `Papers.arxiv_2508_13302.eq34_printed_counterexample` (`Papers/arxiv_2508_13302/Counterexamples.lean`) constructs a concrete 2-dimensional nonconvex instance on `EuclideanSpace ℝ (Fin 2)` ($\Omega = \overline{B}(0, 2)$, $f(y_0, y_1) = \frac{1}{2}y_0^2 - \frac{1}{2}y_1^2$, $h = I_\Omega$, $L = 1$, $C = 2$, $\underline{m} = 1$, $y_0 = (1, 0)$, $y_k \to (0, 0)$) refuting printed Equation (34) at $n = 2$ with both $\|y^{\ast\ast} - y_k\|^2$ and $\|y^{\ast\ast} - x_k\|^2$ when squared weights $a_{n-1}^2, a_{2n-1}^2$ are used, while confirming the inequality holds with linear weights $a_{n-1}, a_{2n-1}$ and $\|y^{\ast\ast} - x_k\|^2$.
  - `Papers.arxiv_2508_13302.nonconvex_convergent_asymptotic_grad_norm_rate` (`Papers/arxiv_2508_13302/AsymptoticNonconvex.lean`) telescopes Lemma 4.1 directly with the linear weights $a_{n-1}$ and $a_{2n-1}$, yielding the $o(n^{-1/2})$ and $o(\epsilon^{-2})$ bounds cleanly.

## Module Map

- `Papers/arxiv_2508_13302/Defs.lean`: `linearization`, `lowerCurvatureModulus`, `IsSmoothCompositeProblem`, `IsApproxSolution`, `IsMFISTASeq`, and `firstApproxIter` (Section 2).
- `Papers/arxiv_2508_13302/Preliminaries.lean`: projection nonexpansiveness, three-point norm identity, lower curvature characterization, subdifferential inclusion, convexity detection bounds (Remark 2.1), Nesterov weight bounds (Proposition 2.2), and Propositions 3.1–3.3.
- `Papers/arxiv_2508_13302/Convergence.lean`: Lemma 4.1 (`key_inequality`), telescoping bound (`sum_key_inequality`), Theorem 4.2 gradient residual rates (`nonconvex_grad_norm_rate`, `convex_grad_norm_rate`), and Remark 4.3 (`convex_objective_gap_rate`, `convex_objective_gap_iteration_complexity`).
- `Papers/arxiv_2508_13302/MainTheorems.lean`: `firstApproxIter_spec`, Theorem 4.2 iteration complexities (`nonconvex_iteration_complexity`, `convex_iteration_complexity`), and Theorem 4.4 convex asymptotic rates (`convex_asymptotic_grad_norm_rate`, `convex_asymptotic_iteration_complexity`).
- `Papers/arxiv_2508_13302/AsymptoticNonconvex.lean`: Theorem 4.5 nonconvex asymptotic rates under iterate convergence (`tendsto_x_of_tendsto_y`, `tendsto_compositeObj_of_tendsto_y`, `nonconvex_convergent_asymptotic_grad_norm_rate`, `nonconvex_convergent_asymptotic_iteration_complexity`).
- `Papers/arxiv_2508_13302/Examples.lean`: finite-dimensional existence theorems (`exists_isMinOn_of_finiteDimensional`, `exists_isMFISTASeq`), finite-dimensional $\mathbb{R}^n$ complexity corollaries, 2-dimensional joint non-vacuity witnesses (`euclidean_nonconvex_composite_witness`, `euclidean_convex_composite_witness`, `euclidean_nonconvex_mfista_convergent_witness`, `euclidean_convex_mfista_witness`), and the 1-dimensional counterexample (`key_inequality_printed_counterexample`).
- `Papers/arxiv_2508_13302/Counterexamples.lean`: 2-dimensional convergent nonconvex counterexample (`eq34_printed_counterexample`) refuting printed Equation (34).
