# Convergence Rates of Newton's Method for Strongly Self-Concordant Minimization (`arXiv:2507.23558v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *Convergence rates of Newton's method for
strongly self-concordant minimization* by Nick Tsipinakis and Panos Parpas (`arXiv:2507.23558v1`).

## Source & Attribution

- **Title**: *Convergence rates of Newton's method for strongly self-concordant minimization*
- **Authors**: Nick Tsipinakis and Panos Parpas
- **Copyright**: Copyright © 2025 Nick Tsipinakis and Panos Parpas (retained under the source paper
  license)
- **Source**: [https://arxiv.org/abs/2507.23558](https://arxiv.org/abs/2507.23558)
  (`arXiv:2507.23558v1`, submitted 2025-07-31; `sn-article.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/);
  full legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind,
  as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2507_23558.lean` and
  `Papers/arxiv_2507_23558/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint, translating and formalizing its
  mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Scope & Verification Status

- **Root umbrella**: `Papers/arxiv_2507_23558.lean` (`Papers.arxiv_2507_23558`)
- **Axiom & conjecture status**: Verified with `0` errors, `0` warnings, and `0` `sorry`s under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero `megatheorem` axioms and
  zero open-conjecture hypotheses are used; every cited background theorem from Nesterov (2018) and
  Rodomanov and Nesterov (2021) is proved from first principles in
  `PaperLib.Optimization.SelfConcordant` and `PaperLib.Optimization.Conic.SelfConcordant`.
- **Coverage**: Every compiled definition, lemma, theorem, corollary, example, complexity estimate,
  and convergence-rate comparison in `sn-article.tex`
  (`arXiv:2507.23558v1`) is formalized inside `namespace Papers.arxiv_2507_23558` over genuine
  Euclidean spaces (`EuclideanSpace ℝ ι` and `EuclideanSpace ℝ (Fin n)`) and symmetric matrix cones
  (`Matrix ι ι ℝ` with Loewner order).

## Mathematical Overview

1. **Multivariate Self-Concordance & Strong Self-Concordance Foundations
   (`PaperLib.Optimization.SelfConcordant`, `Preliminaries.lean`)**:
   - Uses Banach's symmetric trilinear polarization theorem on finite-dimensional real inner
     product spaces and positive-definite Hessian metrics (`Optimization.abs_apply_trilinear_le_of_diag`,
     `Optimization.abs_apply_trilinear_le_of_posDef_diag`), automatic positive definiteness of
     $\nabla^2 f(x)$ under global strict convexity for both self-concordant and strongly
     self-concordant functions, Nesterov's Dikin-ellipsoid Hessian sandwiches, Nesterov's damped
     Newton decrease theorem (`Papers.arxiv_2507_23558.selfConcordant_dampedNewtonSeq_decrease`),
     and Nesterov's pure Newton local quadratic convergence theorem
     (`Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_quadratic`) with activation threshold
     $\lambda(x_k) \le \frac{3 - \sqrt{5}}{2 M_{\mathrm{sc}}}$.
   - Establishes the structural properties of $M$-strongly self-concordant functions: inclusion of
     $C^3$ $M$-strongly self-concordant functions into $(M / 2)$-self-concordance, construction from
     $\mu$-strong convexity and $L$-Lipschitz Hessians with $M = L / \mu^{3/2}$, affine invariance,
     positive-definite quadratic objectives, and the three Rodomanov–Nesterov pointwise and
     segment-averaged Hessian Loewner sandwiches (`Papers.arxiv_2507_23558.rodomanov_stronglySelfConcordant_bounds`).
2. **Regularized Log-Sum-Exp Objectives (`LogSumExp.lean`)**:
   - Formalizes Equation (2.7) (`Papers.arxiv_2507_23558.paperLogSumExpObj`), proving $C^\infty$
     smoothness, $\nabla^2 f(x) \succeq \ell_2 I_n \succ 0$, strict convexity, and existence and
     uniqueness of the global minimizer $x^* = \arg\min_{x \in \mathbb{R}^n} f(x)$.
   - Resolves a transcription discrepancy in Equation (2.7) (see `## Formalization Notes` below):
     proves both a concrete 2D counterexample refuting $M = 2$ (and any universal constant $M$) when
     the middle sum is linear (`Papers.arxiv_2507_23558.erratum1_paperLogSumExpObj_counterexample`,
     `Papers.arxiv_2507_23558.not_exists_universal_isStronglySelfConcordant_paperLogSumExpObj`),
     the sharp norm-bounded constant $M = 2 R^3 / \ell_2^{3/2}$ giving $M = 2$ for $\|a_i\|_2 \le \sqrt{\ell_2}$
     (`Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_of_norm_le`,
     `Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_two_of_norm_le_sqrt`), and
     unconditional $M = 2$ strong self-concordance for the Rodomanov–Nesterov quadratic-regularized
     log-sum-exp objective restoring $\frac{1}{2} \sum_{i=1}^m (a_i^{\mathsf{T}} x)^2$
     (`Papers.arxiv_2507_23558.isStronglySelfConcordant_quadRegLogSumExpObj_two`).
3. **Global Descent & Local Quadratic Rates (`ConvergenceRates.lean`)**:
   - Proves global damped Newton descent $f(x_k) - f(x_{k+1}) \ge \frac{1}{4 M^2} \omega(2 M \lambda(x_k))$
     for $\alpha_k = M \lambda(x_k)$ at full $C^2$ generality as well as via the $C^3$
     self-concordant reduction (`Papers.arxiv_2507_23558.stronglySelfConcordant_dampedNewton_decrease`,
     `Papers.arxiv_2507_23558.stronglySelfConcordant_dampedNewton_decrease_via_selfConcordant`).
   - Proves the symmetric positive-definite operator-square sandwich
     $(G - B) B^{-1} (G - B) \preceq \max\{|a|, |b|\}^2 B$
     (`Papers.arxiv_2507_23558.quadraticForm_bound_posDef_matrices`), the core single-step progress
     estimate $\lambda(x_{k+1}) \le c_k \sqrt{1 + M r_k} \lambda(x_k)$
     (`Papers.arxiv_2507_23558.stronglySelfConcordant_newton_progress_lambda`), and the local
     quadratic rates for pure Newton ($\alpha_k = 0$) and damped Newton ($\alpha_k = M \lambda(x_k)$)
     (`Papers.arxiv_2507_23558.stronglySelfConcordant_newton_rates`).
4. **First-Phase Complexity, Rate Comparisons & Expanded Region (`ComplexityAndComparison.lean`)**:
   - Proves the phase-transition contraction at $\lambda(x_k) \le \frac{131}{100 M}$, the first-phase
     iteration bound $K \le \frac{4 M^2}{\omega(262 / 100)} (f(x_0) - f(x^*))$
     (`Papers.arxiv_2507_23558.stronglySelfConcordant_firstPhase_step_bound`), the conservative pure
     Newton estimate $\left(1 + \frac{M \lambda(x_k)}{2}\right) \frac{M \lambda(x_k)^2}{2}$, the
     three-way rate comparison showing strictly faster local quadratic convergence than general
     self-concordance on $\lambda(x_k) < 2 / M$
     (`Papers.arxiv_2507_23558.stronglySelfConcordant_vs_selfConcordant_rate_chain`), the expanded
     local quadratic region $\lambda(x_k) \le \frac{6}{5 M}$ versus $\frac{3 - \sqrt{5}}{M}$
     (`Papers.arxiv_2507_23558.stronglySelfConcordant_expanded_quadratic_region`), and a concrete
     non-quadratic 2D log-sum-exp witness inside $\left(\frac{3 - \sqrt{5}}{M}, \frac{6}{5 M}\right)$
     (`Papers.arxiv_2507_23558.coshQuad2D_expanded_region_witness`).

## Source-to-Lean Correspondence

| Paper Item (`sn-article.tex`) | Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Eq. (1.1) (lines 163–166) | `Preliminaries.lean` (`PaperLib.Optimization.SelfConcordant.Defs`) | `Papers.arxiv_2507_23558.IsSelfConcordant`, `Optimization.isSelfConcordant_iff_hessianLocalNorm` |
| Sec. 2, Eq. (2.1) (line 182) | `Preliminaries.lean` (`PaperLib.Optimization.Conic.SelfConcordant`) | `Papers.arxiv_2507_23558.nesterovOmega`, `Conic.nesterovOmega_mono`, `Conic.nesterovOmega_pos` |
| Sec. 2, Eqs. (2.2)–(2.3) (lines 189–196) | `Preliminaries.lean` (`PaperLib.Optimization.SelfConcordant.Defs`) | `Papers.arxiv_2507_23558.hessianLocalNorm`, `Papers.arxiv_2507_23558.hessianDualNorm`, `Papers.arxiv_2507_23558.newtonDecrement` |
| Sec. 2, Thm. 2.1 (lines 198–204) | `Preliminaries.lean` | `Papers.arxiv_2507_23558.IsSelfConcordantDampedNewtonSeq`, `Papers.arxiv_2507_23558.selfConcordant_dampedNewtonSeq_decrease`, `Papers.arxiv_2507_23558.selfConcordant_dampedNewtonSeq_decrease_fin` |
| Sec. 2, Thm. 2.2 (lines 206–212) | `Preliminaries.lean` | `Papers.arxiv_2507_23558.IsPureNewtonSeq`, `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_quadratic`, `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_quadratic_fin`, `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_contraction` |
| Sec. 2, Def. 2.1 (lines 215–224) | `Preliminaries.lean` | `Papers.arxiv_2507_23558.IsStronglySelfConcordant`, `Papers.arxiv_2507_23558.isStronglySelfConcordant_fin_iff`, `Papers.arxiv_2507_23558.stronglySelfConcordant_implies_selfConcordant_half_fin`, `Papers.arxiv_2507_23558.stronglyConvex_lipschitzHessian_implies_stronglySelfConcordant_fin`, `Papers.arxiv_2507_23558.stronglySelfConcordant_comp_affineEquiv_iff_fin`, `Papers.arxiv_2507_23558.stronglySelfConcordant_posDef_quadratic_fin` |
| Sec. 2, Eq. (2.7) (lines 224–227) | `LogSumExp.lean` | `Papers.arxiv_2507_23558.paperLogSumExpObj`, `Papers.arxiv_2507_23558.existsUnique_isMinOn_paperLogSumExpObj`, `Papers.arxiv_2507_23558.erratum1_paperLogSumExpObj_counterexample`, `Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_of_norm_le`, `Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_two_of_norm_le_sqrt`, `Papers.arxiv_2507_23558.quadRegLogSumExpObj`, `Papers.arxiv_2507_23558.isStronglySelfConcordant_quadRegLogSumExpObj_two` |
| Sec. 2, Lemma 2.1 (lines 228–235) | `Preliminaries.lean` | `Papers.arxiv_2507_23558.rodomanov_stronglySelfConcordant_bounds`, `Papers.arxiv_2507_23558.rodomanov_stronglySelfConcordant_bounds_fin` |
| Sec. 3, Eq. (3.1) & Cor. 3.1 (lines 241–256) | `ConvergenceRates.lean` | `Papers.arxiv_2507_23558.IsDampedNewtonScheme`, `Papers.arxiv_2507_23558.stronglySelfConcordant_dampedNewton_decrease`, `Papers.arxiv_2507_23558.stronglySelfConcordant_dampedNewton_decrease_strict_pos`, `Papers.arxiv_2507_23558.stronglySelfConcordant_dampedNewton_decrease_via_selfConcordant` |
| Sec. 3, Lemma 3.1 (lines 257–267) | `ConvergenceRates.lean` | `Papers.arxiv_2507_23558.quadraticForm_bound_posDef_matrices` |
| Sec. 3, Eqs. (3.5)–(3.6) & Lemma 3.2 (lines 282–302) | `ConvergenceRates.lean` | `Papers.arxiv_2507_23558.dampedNewtonDir`, `Papers.arxiv_2507_23558.averageHessianMat`, `Papers.arxiv_2507_23558.newtonStepRadius`, `Papers.arxiv_2507_23558.newtonStepCoeff`, `Papers.arxiv_2507_23558.newtonDecrement_succ_le_stepRadius`, `Papers.arxiv_2507_23558.stronglySelfConcordant_newton_progress_lambda` |
| Sec. 3, Thm. 3.1 (lines 339–357) | `ConvergenceRates.lean` | `Papers.arxiv_2507_23558.stronglySelfConcordant_pureNewton_rate`, `Papers.arxiv_2507_23558.stronglySelfConcordant_dampedNewton_local_rate`, `Papers.arxiv_2507_23558.stronglySelfConcordant_dampedNewton_local_rate_sharp`, `Papers.arxiv_2507_23558.stronglySelfConcordant_newton_rates` |
| Sec. 3, Phase-transition & step bound (lines 385–399) | `ComplexityAndComparison.lean` | `Papers.arxiv_2507_23558.stronglySelfConcordant_pureNewton_contraction_131`, `Papers.arxiv_2507_23558.stronglySelfConcordant_pureNewton_strict_contraction_131`, `Papers.arxiv_2507_23558.stronglySelfConcordant_dampedNewton_uniform_decrease_131`, `Papers.arxiv_2507_23558.stronglySelfConcordant_firstPhase_step_bound`, `Papers.arxiv_2507_23558.exists_le_firstPhase_steps_newtonDecrement_le` |
| Sec. 3, Eqs. (3.16)–(3.17), rate comparison & expanded region (lines 400–431) | `ComplexityAndComparison.lean` | `Papers.arxiv_2507_23558.stronglySelfConcordant_newton_progress_avgHessian`, `Papers.arxiv_2507_23558.stronglySelfConcordant_pureNewton_conservative_rate`, `Papers.arxiv_2507_23558.stronglySelfConcordant_vs_selfConcordant_rate_chain`, `Papers.arxiv_2507_23558.stronglySelfConcordant_expanded_quadratic_region`, `Papers.arxiv_2507_23558.coshQuad2D_expanded_region_witness` |

## Formalization Notes

All definitions, lemmas, corollaries, and theorems in Sections 2 and 3 of
`sn-article.tex` (`arXiv:2507.23558v1`) hold as stated. One
transcription discrepancy in the background log-sum-exp example in Section 2 is documented below
together with compiling Lean counterexamples and sharp repaired statements:

- **Missing exponent in the Section 2 log-sum-exp example (Eq. (2.7), `sn-article.tex:224–227`, `arXiv:2507.23558v1`)**:
  - *Source statement*: For $a_i \in \mathbb{R}^n$ ($i = 1, \dots, m$), $b_i \in \mathbb{R}$, and
    $\ell_2 > 0$, the function
    $$f(x) = \ln \left( \sum_{i=1}^m e^{a_i^{\mathsf{T}} x + b_i} \right) + \frac{1}{2} \sum_{i=1}^m a_i^{\mathsf{T}} x + \frac{\ell_2}{2} \|x\|^2$$
    (`Papers.arxiv_2507_23558.paperLogSumExpObj`) is stated to satisfy Definition 2.1
    with constant $M = 2$, citing Rodomanov and Nesterov
    (2021), *Greedy quasi-Newton methods with explicit superlinear convergence*, SIAM J. Optim.
    31(1), pp. 785–811.
  - *Mathematical note*: The middle sum is written as the linear term $\frac{1}{2} \sum_{i=1}^m a_i^{\mathsf{T}} x$
    rather than the quadratic regularizer $\frac{1}{2} \sum_{i=1}^m (a_i^{\mathsf{T}} x)^2$ from
    Rodomanov and Nesterov (2021). Because a linear term has identically zero Hessian,
    $\nabla^2 f(z) \to \ell_2 I_n$ as $\|z\| \to \infty$ along directions separating $\{a_i\}$,
    whereas the curvature variation $\nabla^2 f(y) - \nabla^2 f(x)$ near the origin scales cubically
    with $\|a_i\|$ along $y - x$. When $a_i \in \mathbb{R}^n$ and $\ell_2 > 0$ are unconstrained, the
    written formula does not satisfy strong self-concordance with $M = 2$ or any universal constant
    $M$ independent of $(a_i, \ell_2)$.
  - *Disproofs under all standing assumptions (standard Lean axioms)*:
    - `Papers.arxiv_2507_23558.erratum1_paperLogSumExpObj_counterexample` (`LogSumExp.lean`): on
      `EuclideanSpace ℝ (Fin 2)` with $m = 2$, $a_1 = (5, 0)^{\mathsf{T}}$,
      $a_2 = (-5, 0)^{\mathsf{T}}$, $b_1 = b_2 = 0$, and $\ell_2 = 1 > 0$,
      `Papers.arxiv_2507_23558.erratum1PaperLogSumExpObj` is $C^\infty$, globally strictly convex
      with $\nabla^2 f(x) \succeq I_2 \succ 0$ everywhere, and attains a unique global minimizer
      $x^* \in \mathbb{R}^2$, yet refutes `IsStronglySelfConcordant` with $M = 2$ at
      $x = (1, 0)^{\mathsf{T}}$, $y = 0$, $z = w = (1, 0)^{\mathsf{T}}$.
    - `Papers.arxiv_2507_23558.not_exists_universal_isStronglySelfConcordant_paperLogSumExpObj`
      (`LogSumExp.lean`): for every $M \in \mathbb{R}$, there exist $a_1, a_2 \in \mathbb{R}^2$ such
      that Equation (2.7) with $b = 0$ and $\ell_2 = 1$ is not $M$-strongly self-concordant.
  - *Sharp repaired statements (`LogSumExp.lean`)*:
    1. Norm-bounded parameter for Equation (2.7) as written:
       `Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_of_norm_le` proves
       strong self-concordance with $M = 2 R^3 / \ell_2^{3/2}$ whenever $m \ge 1$, $\ell_2 > 0$,
       $R > 0$, and $\|a_i\|_2 \le R$ for all $i$; in particular,
       `Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_two_of_norm_le_sqrt`
       establishes $M = 2$ whenever $\|a_i\|_2 \le \sqrt{\ell_2}$ for all $i$.
    2. Quadratic-regularized Rodomanov–Nesterov form:
       `Papers.arxiv_2507_23558.isStronglySelfConcordant_quadRegLogSumExpObj_two` proves that
       restoring the square in the middle sum (`Papers.arxiv_2507_23558.quadRegLogSumExpObj`),
       $$f_{\mathrm{quad}}(x) = \ln \left( \sum_{i=1}^m e^{a_i^{\mathsf{T}} x + b_i} \right) + \frac{1}{2} \sum_{i=1}^m (a_i^{\mathsf{T}} x)^2 + \frac{\ell_2}{2} \|x\|^2,$$
       yields a $C^\infty$ strictly convex objective with a unique global minimizer that is
       unconditionally $2$-strongly self-concordant for all $a_i \in \mathbb{R}^n$, $b_i \in \mathbb{R}$,
       and $\ell_2 > 0$.
  - *Independence of Section 3 results*: None of the convergence-rate or complexity results in
    Section 3 depend on Equation (2.7); all Section 3 results hold as stated, and non-vacuity of the
    expanded local quadratic convergence region for $M = 2$ is witnessed by the non-quadratic 2D
    objective `Papers.arxiv_2507_23558.coshQuad2D` in
    `Papers.arxiv_2507_23558.coshQuad2D_expanded_region_witness`.

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2507_23558/Preliminaries.lean` | 454 |
| `Papers/arxiv_2507_23558/LogSumExp.lean` | 1,135 |
| `Papers/arxiv_2507_23558/ConvergenceRates.lean` | 476 |
| `Papers/arxiv_2507_23558/ComplexityAndComparison.lean` | 546 |
| `Papers/arxiv_2507_23558.lean` | 137 |
| **Total (`Papers/arxiv_2507_23558*`)** | **2,748** |
