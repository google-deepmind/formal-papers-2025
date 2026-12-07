# A $\sqrt{2}$-accelerated FISTA for composite strongly convex problems (`arXiv:2509.09295`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Mathematical discrepancies identified while formalizing Kansei Ushiyama,
*A $\sqrt{2}$-accelerated FISTA for composite strongly convex problems* (`arXiv:2509.09295v3`,
`2026-08-06` revision), together with formal counterexamples and adjusted formulations in
`namespace Papers.arxiv_2509_09295`.

### 1. Positivity condition for the explicit proximal step in Lemma 7 (Appendix B)

- **Location in `main.tex`**: Lemma 7 (Appendix B), stating for general $\mu_g < L_g$,
  $\mu_h \in \mathbb{R}$, and $A_{k+1} > A_k \ge 0$ that $1 + \mu_h \eta_{k+1} > 0$, where
  $\eta_{k+1} = \frac{A_{k+1} - A_k}{2 (1 + (\mu_g + \mu_h) A_k) B_{k+1}}$ and
  $B_{k+1} = \frac{A_{k+1}}{A_{k+1} - A_k} + \frac{\mu_g A_{k+1} + \mu_h A_k}{2 (1 + (\mu_g + \mu_h) A_k)}$.
- **Note**: Without either $\mu_g \ge 0$ or the admissible step-size bound (Eq. (17)),
  $B_{k+1}$ and $1 + \mu_h \eta_{k+1}$ can be strictly negative when $\mu_g < 0$, because
  $\frac{\mu_g A_{k+1} + \mu_h A_k}{2 (1 + (\mu_g + \mu_h) A_k)}$ can dominate
  $\frac{A_{k+1}}{A_{k+1} - A_k}$ for arbitrarily chosen $A_{k+1} > A_k$.
- **Formal counterexample**: `Papers.arxiv_2509_09295.not_lemma7_unconstrained_of_neg_mu_g`
  (`Papers/arxiv_2509_09295/ParameterSchedule.lean`), instantiated at $\mu_g = -1$, $\mu_h = 2$
  ($\mu_g + \mu_h = 1 \ge 0$), and the strictly increasing nonnegative sequence $A_k = 4k$ at
  $k = 0$ ($A_0 = 0, A_1 = 4$), which gives $B_1 = -1$ and
  $1 + \mu_h \eta_1 = 1 + 2 \cdot (-2) = -3 < 0$.
- **Formalization**:
  - `Papers.arxiv_2509_09295.one_add_mul_sr2ProxStep_pos_of_nonneg`: proves
    $1 + \mu_h \eta_{k+1} > 0$ for all $A_{k+1} > A_k \ge 0$ whenever $\mu_g \ge 0$ and
    $\mu_g + \mu_h \ge 0$.
  - `Papers.arxiv_2509_09295.one_add_mul_sr2ProxStep_pos_of_isAdmissibleStepSeq`: proves
    $1 + \mu_h \eta_{k+1} > 0$ for all $\mu_g < L_g$ (including $\mu_g < 0$) whenever $A$ satisfies
    the admissible step-size condition Eq. (17) (`IsAdmissibleStepSeq`), and in particular along
    the Algorithm 1 schedule `sr2WeightSeq`.

### 2. Sublinear rate constant in Theorem 6, Eq. (4), when $\mu_g < 0$

- **Location in `main.tex`**: Theorem 6 (Section 4) and its explicit Algorithm 1 rate in Eq. (4)
  (introduced in Section 1.1), whose proof bounds
  $A_k \ge \frac{k^2}{2 (L_g - \mu_g)} \ge \frac{k^2}{2 L_g}$ and deduces sublinear constants
  $\frac{6 L_g}{k^2}$ (when $\mu_g + \mu_h > 0$) and $\frac{2 L_g}{k^2}$ (when
  $\mu_g + \mu_h = 0$) across all $\mu_g < L_g$ with $\mu_g + \mu_h \ge 0$. (The implicit scheme
  bound in Theorem 6, Eq. (24), and the exponential rate in Eq. (4) hold for all $\mu_g < L_g$
  without requiring $\mu_g \ge 0$.)
- **Note**: The inequality $\frac{k^2}{2 (L_g - \mu_g)} \ge \frac{k^2}{2 L_g}$
  requires $L_g - \mu_g \le L_g$, i.e., $\mu_g \ge 0$. When $\mu_g < 0$ and $\mu_g + \mu_h = 0$
  (or $\mu_g + \mu_h > 0$ small), $L_g - \mu_g > L_g$, so $A_k$ can be strictly smaller than
  $k^2 / (2 L_g)$ and the sublinear upper bound in Eq. (4) requires $L_g - \mu_g$ in place of $L_g$.
- **Formal counterexamples**:
  - `Papers.arxiv_2509_09295.sr2WeightSeq_four_lt_quad_lg`
    (`Papers/arxiv_2509_09295/ParameterSchedule.lean`), instantiated at $L_g = 1$, $\mu_g = -1$,
    $\mu_h = 1$ ($\mu_g + \mu_h = 0$), where the quadratic lower bound gives
    $4^2 / (2 (L_g - \mu_g)) = 4$ while the actual weight satisfies
    $A_4 = \frac{7 + 3\sqrt{5}}{2} < \frac{38}{5} < 8 = \frac{4^2}{2 L_g}$.
  - `Papers.arxiv_2509_09295.not_cord21_of_neg_mu_g`
    (`Papers/arxiv_2509_09295/BenchmarkAndCounterexample.lean`), instantiated on $H = \mathbb{R}$
    with $L_g = 1$, $\mu_g = -1$, $\mu_h = 1$ ($\mu_g + \mu_h = 0$),
    $g(x) = -\frac{1}{2} x^2$, $h(x) = \frac{1}{2} x^2 + \frac{7}{100}\lvert x\rvert$,
    $x_0 = 1$, and unique minimizer $x^\star = 0$, proving all standing composite hypotheses hold
    while at $k = 8$ the Eq. (4) bound fails strictly:
    $f(x_8) - f(x^\star) > \frac{2 L_g}{8^2} \lVert x_0 - x^\star \rVert^2$.
- **Formalization**:
  - `Papers.arxiv_2509_09295.quad_growth_sub_le_sr2WeightSeq` and
    `Papers.arxiv_2509_09295.compositeObj_sr2FistaX_sub_le_general`
    (`Papers/arxiv_2509_09295/ParameterSchedule.lean`,
    `Papers/arxiv_2509_09295/ConvergenceAnalysis.lean`): establish the exact bound
    $A_k \ge \frac{k^2}{2 (L_g - \mu_g)}$ and sublinear constants $\frac{6 (L_g - \mu_g)}{k^2}$
    and $\frac{2 (L_g - \mu_g)}{k^2}$ for all $\mu_g < L_g$ with $\mu_g + \mu_h \ge 0$ (including
    $\mu_g < 0$).
  - `Papers.arxiv_2509_09295.quad_growth_le_sr2WeightSeq_of_nonneg` and
    `Papers.arxiv_2509_09295.compositeObj_sr2FistaX_sub_le_of_nonneg`: recover the verbatim
    Eq. (4) constants $\frac{6 L_g}{k^2}$ and $\frac{2 L_g}{k^2}$ whenever $0 \le \mu_g < L_g$.

## Source & Attribution

- **Title**: *A $\sqrt{2}$-accelerated FISTA for composite strongly convex problems*
- **Author(s)**: Kansei Ushiyama
- **Copyright**: Copyright © 2026 Kansei Ushiyama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.09295 (`arXiv:2509.09295v3`, revision dated `2026-08-06`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Kansei Ushiyama,
*A $\sqrt{2}$-accelerated FISTA for composite strongly convex problems* (`arXiv:2509.09295v3`,
`2026-08-06` revision), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2509_09295` and are built directly on
canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (general complete real inner
product spaces `H`, `EuclideanSpace ℝ (Fin d)`, `StrongConvexOn`, `TauCeti.IsProper`,
`TauCeti.GeodesicallyConvex`, `TauCeti.erealCompositeObj`, `TauCeti.compositeObj`,
`TauCeti.proximalMap`, `TauCeti.HasLipschitzGrad`, `VariationalAnalysis.innerFrechetSubdiff`,
`TauCeti.strongSubdifferential`, `Real.coth`, and `Real.scadPenalty`).

## Module Structure

- `Papers/arxiv_2509_09295.lean` — Root export module re-exporting all seven formalization modules.
- `Papers/arxiv_2509_09295/ItemOde.lean` — Continuous-time ITEM ODE, Lyapunov dissipation, and
  convergence bounds (Eqs. (2), (6), (7), Lemma 1, and Theorem 2 / Eqs. (10) and (3)).
- `Papers/arxiv_2509_09295/WeakDiscreteGradient.lean` — Hilbert Fréchet subdifferential calculus on
  `VariationalAnalysis.innerFrechetSubdiff`, composite proximal optimality, and weak discrete
  gradients (Eq. (14), Definition 1, Eq. (12), and Lemma 3).
- `Papers/arxiv_2509_09295/ParameterSchedule.lean` — Admissible step-size condition, closed-form
  `A_k` parameter schedule, growth bounds, $\sqrt{2}$ geometric acceleration rate, telescoping
  lemma, and counterexamples/repairs for Lemma 7 (Appendix B) and Theorem 6 / Eq. (4) (Eq. (17),
  Eq. (18), Lemma 8 in Appendix C, and Eq. (25)).
- `Papers/arxiv_2509_09295/DiscretizedScheme.lean` — Implicit discretized ITEM scheme, explicit SR2
  Strongly Convex FISTA (Algorithm 1), discrete Lyapunov monotonicity, local smoothness
  extension, and weak-to-strong convergence (Eq. (15), Lemma 5, Algorithm 1, Eq. (19), and Lemma 4).
- `Papers/arxiv_2509_09295/WeaklyConvexPenalties.lean` — Nonconvex MCP and SCAD (`Real.scadPenalty`)
  regularizers, weak convexity properties, and the $d = 10000$ synthetic MCP benchmark
  (Eq. (5) and Eq. (26)).
- `Papers/arxiv_2509_09295/ConvergenceAnalysis.lean` — Sharp one-step PEP Lyapunov contraction
  (`E_1`) and Theorem 6 convergence bounds for both the implicit ITEM scheme and explicit SR2
  Strongly Convex FISTA (Algorithm 1) (Theorem 6, Eqs. (24), (4), and (25)).
- `Papers/arxiv_2509_09295/BenchmarkAndCounterexample.lean` — Negative-$\mu_g$ objective-level
  counterexample for Theorem 6, Eq. (4), and Section 6 $d = 10000$ synthetic MCP
  benchmark convergence (Eq. (26)).

## Correspondence with `main.tex`

| Paper Reference | Description | Lean Declaration(s) |
| --- | --- | --- |
| Eqs. (2) & (6) | Continuous-time ITEM ODE (second-order & first-order systems) | `IsItemOdeSolution`, `IsSecondOrderItemOdeSolution` |
| Lemma 1 & Theorem 2 (Eqs. (7), (10), (3)) | Continuous-time ITEM Lyapunov dissipation & rates | `deriv_itemOdeLyapunov_nonpos`, `sub_le_tanh_mul_div_sinh_sq_of_isItemOdeSolution`, `sub_le_min_exp_inv_sq_of_isItemOdeSolution` |
| Eq. (14) | Composite proximal operator characterization | `smul_sub_mem_innerFrechetSubdiff_iff_eq_proximalMap`, `proximalMap_sub_quad_eq` |
| Definition 1 | Weak discrete gradient for composite objectives | `IsWeakDiscreteGradient` |
| Eq. (12) & Lemma 3 | Composite weak discrete gradient construction | `compositeWdg`, `isWeakDiscreteGradient_compositeWdg` |
| Eq. (17) & Eq. (18) | Admissible step condition & closed-form `A_k` schedule | `IsAdmissibleStepSeq`, `sr2WeightSeq`, `isAdmissibleStepSeq_sr2WeightSeq` |
| Eq. (15) & Lemma 5 | Implicit discretized ITEM scheme & identity | `IsItemSchemeStep`, `lemma5_norm_sq_cancel` |
| Algorithm 1 | Explicit SR2 Strongly Convex FISTA | `sr2StepWithSeq`, `sr2FistaX`, `sr2FistaV`, `isItemSchemeStep_sr2Fista` |
| Eq. (19) & Lemma 4 | Discrete Lyapunov function & monotonicity | `itemDiscreteLyapunov`, `itemDiscreteLyapunov_le_of_isWeakDiscreteGradient`, `antitone_itemDiscreteLyapunov_sr2Fista` |
| Section 5 | Local smoothness extension & gradient-norm non-bound | `itemDiscreteLyapunov_le_of_local_smoothness`, `not_exists_quad_upper_bound_norm` |
| Theorem 6 (Eq. (24)) | Implicit ITEM convergence bounds | `compositeObj_sub_le_tanh_div_of_isItemSchemeStep_seq`, `compositeObj_sub_le_tanh_mul_div_sinh_sq_of_isItemSchemeStep_seq`, `compositeObj_sub_le_three_div_of_isItemSchemeStep_seq`, `compositeObj_sub_le_one_div_of_isItemSchemeStep_seq_zero` |
| Theorem 6 (Eq. (4)) & Eq. (25) | SR2 Strongly Convex FISTA convergence rates & $\sqrt{2}$ rate | `itemDiscreteLyapunov_one_le_e1Fac`, `compositeObj_sr2FistaX_sub_le_exp_rate`, `compositeObj_sr2FistaX_sub_le_general`, `compositeObj_sr2FistaX_sub_le_of_nonneg`, `compositeObj_sr2FistaX_sub_le_strongly_convex_case`, `not_cord21_of_neg_mu_g` |
| Appendix A | Weak-to-strong convergence of implicit ITEM steps | `isLimitItemSchemeStep_and_isMinOn_proximalMap_inv` |
| Appendix B (Lemma 7) | Well-definedness of explicit proximal step | `one_add_mul_sr2ProxStep_pos_of_nonneg`, `one_add_mul_sr2ProxStep_pos_of_isAdmissibleStepSeq`, `not_lemma7_unconstrained_of_neg_mu_g` |
| Appendix C (Lemma 8) | Telescoping square-root sum bound & $\sqrt{2}$ rate inequality | `telescoping_sqrt_bound`, `lemma8_sqrt_two_rate_ineq` |
| Eq. (5) & Section 6 (Eq. (26)) | MCP/SCAD (`Real.scadPenalty`) penalties & $d = 10000$ benchmark | `mcpPenalty`, `convexOn_scadPenalty_add_sq`, `strongConvexOn_scadPenalty`, `not_convexOn_scadPenalty`, `ushiyamaBenchmarkG`, `ushiyamaBenchmarkH`, `ushiyamaBenchmarkMinimizer`, `ushiyamaBenchmark_prox_reformulation`, `ushiyamaBenchmark_sr2Fista_convergence` |

## Scope

Every definition, lemma, proposition, theorem, and corollary in `main.tex`
is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s. In Section 6, the mathematical
problem (Eq. (26)), weak convexity parameters, unique minimizer, proximal operator
reformulation, and convergence rate guarantee are formalized; numerical solver timing curves
displayed in Figure 1 are empirical experiments outside the scope of mathematical theorems.
Two minor hypotheses/constants in the source text are documented with formal counterexamples and
adjusted formulations in `## Formalization Notes`.
