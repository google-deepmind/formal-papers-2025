# Primal-Dual Bundle Methods for Linear Equality-Constrained Problems (`arXiv:2511.14069v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhuoqing Zheng, Tao Liu, and Xuyang Wu, *Primal-Dual Bundle Methods for
Linear Equality-Constrained Problems* (`arXiv:2511.14069v1`), in namespace
`Papers.arxiv_2511_14069`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2511.14069v1`, *Primal-Dual Bundle Methods for
Linear Equality-Constrained Problems* by Zhuoqing Zheng, Tao Liu, and Xuyang Wu), together with
the compiling Lean 4 counterexamples and amended formulations in `Papers/arxiv_2511_14069/`.

### 1. Missing tilde on $\tilde{b}$ in Lemma 2.1 (Section 2.2.2, `main.tex` line 603)

- **Source statement**: For the subproblem dual function
  $$g(\lambda) = \inf_x \left\{ h(x) + \frac{1}{2} x^T C x + d^T x + \lambda^T \tilde{A} x \right\} + \tilde{b}^T \lambda$$
  with unique minimizer $x_\lambda$, Lemma 2.1 writes $\nabla g(\lambda) = \tilde{A} x_\lambda + b$,
  using the outer problem's constraint right-hand side $b \in \mathbb{R}^m$ instead of the
  cutting-plane offset vector $\tilde{b} \in \mathbb{R}^M$ (note that $\tilde{A} x_\lambda + b$ is
  not even dimensionally compatible when $M \neq m$, whereas Appendix A.1 line 1116 writes the
  intended expression $\tilde{A} x_\lambda + \tilde{b}$).
- **Counterexample (`Papers/arxiv_2511_14069/SubproblemDual.lean`)**:
  `exists_counterexample_subprobDual_grad_untilde_b` constructs a concrete $M = m = n = 1$
  instance ($\tilde{A} = 0$, $C = I_1 \succ 0$, $\tilde{b} = e_1$, $b = 0$, $d = 0$, $h \equiv 0$,
  $\lambda = e_1 \in \Delta_1$) for which $\nabla g(\lambda) = \tilde{A} x_\lambda + \tilde{b} = e_1 \neq 0 = \tilde{A} x_\lambda + b$.
- **Amended formalization**: `hasGradientAt_subprobDualFunc` and `lem_subproblem_dual` in
  `Papers/arxiv_2511_14069/SubproblemDual.lean` establish
  $\nabla g(\lambda) = \tilde{A} x_\lambda + \tilde{b}$.

### 2. Extraneous $+\tilde{b}$ term in the proximal subproblem formula (`main.tex` line 609, Section 2.2.2)

- **Source statement**: In the discussion immediately following Lemma 2.1, when $C = c_p I$
  ($c_p > 0$), the text writes
  $$x_\lambda = \operatorname{prox}_{h / c_p}\!\left(-(d + \tilde{A}^T \lambda)/c_p\right) + \tilde{b}.$$
  However, $x_\lambda$ is defined on line 601 as the minimizer of
  $h(x) + \frac{1}{2} c_p \|x\|^2 + d^T x + \lambda^T \tilde{A} x$, which does not depend on
  $\tilde{b}$; completing the square shows that the exact minimizer is
  $\operatorname{prox}_{h / c_p}(-(d + \tilde{A}^T \lambda)/c_p)$ without $+\tilde{b}$.
- **Counterexample (`Papers/arxiv_2511_14069/SubproblemDual.lean`)**:
  `exists_counterexample_subprobInnerMin_add_btilde` constructs a concrete $M = n = 1$ instance
  ($\tilde{A} = 0$, $c_p = 1$, $\tilde{b} = e_1$, $d = 0$, $h \equiv 0$, $\lambda = e_1 \in \Delta_1$)
  where $x_\lambda = 0 \neq e_1 = \operatorname{prox}_{h / c_p}(-(d + \tilde{A}^T \lambda)/c_p) + \tilde{b}$.
- **Amended formalization**: `subprobInnerMin_smul_one_eq_proximalMap` in
  `Papers/arxiv_2511_14069/SubproblemDual.lean` proves
  $x_\lambda = \operatorname{prox}_{h / c_p}(-(d + \tilde{A}^T \lambda)/c_p)$.

### 3. Omitted constraint qualification in Lemma 3.1 (Section 3.1, `main.tex` lines 636–638)

- **Source statement**: Lemma 3.1 asserts that there exists a KKT multiplier $v^\star \in \mathbb{R}^m$
  satisfying $0 \in \partial F(x^\star) + A^T v^\star$ and $v^\star - v^0 \in \operatorname{Range}(A)$.
  It relies solely on Assumption 1—where $f : \mathbb{R}^n \to \mathbb{R}$ is convex and $\beta$-smooth,
  $h : \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ is proper, closed, and convex, and a primal
  optimal solution $x^\star$ exists.
  When $h$ takes extended-real values ($+\infty$), Assumption 1 alone does not guarantee strong
  duality or the existence of a KKT multiplier without a constraint qualification (such as
  relative-interior Slater qualification $\exists \hat{x} \in \operatorname{ri}(\operatorname{dom} h),\; A\hat{x} = b$).
- **Counterexample (`Papers/arxiv_2511_14069/KKTDuality.lean`)**:
  `not_exists_isKKTMultiplier_under_problemAssumption_alone` constructs a $1$-dimensional instance
  ($m = n = 1$, $f(x) = \frac{1}{2} x^2$, $h(x) = -\sqrt{x}$ for $x \ge 0$ and $+\infty$ for
  $x < 0$, $A = I_1$, $b = 0$, $x^\star = 0$) satisfying Assumption 1 (even with $1$-strongly
  convex, $1$-smooth $f$) for which $\partial F(0) = \emptyset$ and no KKT multiplier $v^\star$
  exists.
- **Amended formalization**: `exists_isKKTMultiplier_of_slater` and `lemma_vstar_in_range` in
  `Papers/arxiv_2511_14069/KKTDuality.lean` prove KKT multiplier existence and
  $v^\star - v^0 \in \operatorname{Range}(A)$ under `ProblemAssumption` together with
  `HasSlaterQualification h A b` (and `lemma_vstar_in_range_of_forall_ne_top` shows that
  `HasSlaterQualification` holds automatically whenever $\operatorname{dom}(h) = \mathbb{R}^n$,
  in particular when $h \equiv 0$). Correspondingly, the composite sublinear convergence theorems
  `thm_BDA_sublinear`, `thm_BDA_D_sublinear`, `thm_BMM_sublinear`, and `thm_BMM_D_sublinear`
  include `HasSlaterQualification h A b`.

## Source & Attribution

- **Title**: *Primal-Dual Bundle Methods for Linear Equality-Constrained Problems*
- **Author(s)**: Zhuoqing Zheng, Tao Liu, Xuyang Wu
- **Copyright**: Copyright © 2025 Zhuoqing Zheng, Tao Liu, Xuyang Wu (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2511.14069> (`arXiv:2511.14069v1`, arXiv `math.OC`, 2025-11-18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>; legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adaptation are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2511_14069.lean`
  and `Papers/arxiv_2511_14069/*.lean`) and its accompanying documentation (`README.md`,
  `## Formalization Notes`) are an AI-generated adaptation of the source preprint in which mathematical
  definitions, statements, and proofs have been translated and formalized in Lean 4. No endorsement
  by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Formalized mathematical content**: All definitions, surrogate models, subproblem duality
  results, KKT/Slater conditions, and sublinear and linear convergence theorems of Sections 2–3
  and Appendices A–B of `arXiv:2511.14069v1` are formalized and proved under **standard Lean
  axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional
  axioms:
  - Problem formulation, Lagrangians, augmented Lagrangians, dual functions, and BDA/BDA-D/BMM/BMM-D
    algorithms (Section 2.1, Section 2.2).
  - Candidate primal and dual surrogate models (Polyak, cutting-plane, Polyak cutting-plane, and
    two-cut models) and Remark 1 approximation accuracy comparisons (Section 2.2.1).
  - Simplified primal subproblem, epigraph reformulation, simplex Lagrange duality, Danskin
    gradient smoothness, unique primal recovery, and proximal closed-form evaluation (Section 2.2.2,
    Lemma 2.1, Appendix A.1).
  - Standing problem, model, and range assumptions, KKT multiplier existence under relative-interior
    Slater qualification, smooth model error bounds, model assumption verification, and dual
    subgradient range inclusion (Section 3.1, Assumptions 1–5, Lemmas 3.1–3.4, Appendices A.2–A.5).
  - Sublinear ($O(1/k)$ ergodic average and $o(1/k)$ running minimum) and linear convergence of BDA
    and BDA-D, plus Remark 2 specializations to the primal-dual gradient method and classical dual
    ascent (Section 3.2, Theorems 3.1–3.2, Appendices B.1–B.2).
  - Smoothness of $-q_\rho$, sublinear and linear convergence of BMM and BMM-D, plus Remark 3
    specializations to linearized MM and classical MM (Section 3.3, Theorems 3.3–3.4, Appendices
    B.3–B.4).
- **Non-theorem empirical section & formalization notes**:
  - Section 4 of the preprint presents numerical experiments (LASSO, portfolio optimization, and
    logistic regression benchmarks) and contains no mathematical theorems or proofs.
  - Three source statement discrepancies in `arXiv:2511.14069v1` are documented with explicit
    Lean 4 counterexamples and amended statements in `## Formalization Notes` (in
    particular, Lemma 3.1 and the composite sublinear theorems require a constraint qualification
    such as relative-interior Slater qualification `HasSlaterQualification h A b` when $h$ takes
    extended-real values, which holds automatically when $h \equiv 0$ or $\mathrm{dom}(h) = \mathbb{R}^n$).
  - Linear convergence rates in Theorems 3.1–3.4 depend on $1 / \sigma_A^2$, where $\sigma_A$ is
    the smallest positive singular value of $A$ (`Matrix.minPosSingularValue`); the linear-rate
    theorems include the non-degeneracy hypothesis $A \neq 0$ so that $\sigma_A > 0$ and the
    contraction factor is strictly positive.

## Module Map

- `Papers/arxiv_2511_14069.lean`: Top-level export module re-exporting all submodules below.
- `Papers/arxiv_2511_14069/Defs.lean`: Core feasibility/optimality predicates, Lagrangians,
  augmented Lagrangians, dual functions, smoothness and strong convexity characterizations, and
  algorithmic step/sequence predicates.
- `Papers/arxiv_2511_14069/Models.lean`: Primal, dual, and augmented dual candidate models,
  Remark 1 bounds, and Assumptions 1–5 (`ProblemAssumption`, `PrimalModelAssumption`,
  `DualModelDAAssumption`, `DualModelMMAssumption`, `DualSubgradInRangeAssumption`,
  `HasSlaterQualification`, `IsKKTMultiplier`).
- `Papers/arxiv_2511_14069/ModelProperties.lean`: Proofs of Lemma 3.2 (`lemma_smooth_f_hatf`),
  Lemma 3.3 (`primalModelAssumption_*`, `dualModelDAAssumption_*`, `dualModelMMAssumption_*`),
  and Lemma 3.4 (`dualSubgradInRange_*`).
- `Papers/arxiv_2511_14069/KKTDuality.lean`: KKT strong duality, null-space projection
  characterizations, Lemma 3.1 (`lemma_vstar_in_range`) under `HasSlaterQualification`, and the
  counterexample `not_exists_isKKTMultiplier_under_problemAssumption_alone`.
- `Papers/arxiv_2511_14069/AssistingLemmas.lean`: First-order subdifferential optimality,
  quadratic growth, range inclusion, and unique attainment for primal/dual bundle steps, together
  with summable sequence rate lemmas (`summable_nonneg_rates`, `runningMinFromOne`, `runningMin`).
- `Papers/arxiv_2511_14069/SubproblemDual.lean`: Simplified subproblem reformulation, simplex
  Lagrange duality, Lemma 2.1 (`lem_subproblem_dual`, `hasGradientAt_subprobDualFunc`),
  proximal evaluation (`subprobInnerMin_smul_one_eq_proximalMap`), and subproblem counterexamples.
- `Papers/arxiv_2511_14069/ConvergenceBDA.lean`: Theorems 3.1 and 3.2 (`thm_BDA`, `thm_BDA_D` and
  their sublinear/linear components), Remark 2 specializations, and a non-degenerate witness.
- `Papers/arxiv_2511_14069/ConvergenceBMM.lean`: Smoothness of $-q_\rho$, Theorems 3.3 and 3.4
  (`thm_BMM`, `thm_BMM_D` and their sublinear/linear components), Remark 3 specializations, and a
  non-degenerate witness.
- `PaperLib/Analysis/Matrix/MinSingularValue.lean`: Paper-independent library module bridging
  `Matrix.minPosSingularValue` to operator singular values and proving range coercivity and
  Moore–Penrose pseudoinverse operator-norm bounds.
