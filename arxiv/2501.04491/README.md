# FITS³ for Non-Lipschitz Group Sparse Least-Squares Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A fast iterative thresholding and support-and-scale shrinking algorithm (fits3) for non-lipschitz group sparse optimization (i): the case of least-squares fidelity*
- **Author(s)**: Yanan Zhao, Qiaoli Dong, Yufei Zhao, Chunlin Wu
- **Copyright**: Copyright © 2025 Yanan Zhao, Qiaoli Dong, Yufei Zhao, Chunlin Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04491 (`arXiv:2501.04491v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical theory of the Fast Iterative Thresholding and
Support-and-Scale Shrinking algorithm (`FITS³`) for non-convex, non-Lipschitz group-sparse
least-squares minimization
$$\min_{x \in \mathbb{R}^n} \mathcal{E}(x) := \frac{1}{2}\|Ax - b\|_2^2 + \alpha \sum_{g_i \in \mathcal{G}} \psi(\|x_{g_i}\|_p)$$
from `arXiv:2501.04491v1` (`FITS3-group.tex`).

All declarations live inside `namespace Papers.arxiv_2501_04491` across the modules under
[`Papers/arxiv_2501_04491/`](Papers/arxiv_2501_04491/). Every theorem and lemma is verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
axioms or megatheorems.

## Module Map

| Module | Source Coverage (`FITS3-group.tex`) | Key Formalized Declarations |
| --- | --- | --- |
| [`GroupModel.lean`](Papers/arxiv_2501_04491/GroupModel.lean) | Sec. 2 (group partition, matrix norms, Lemmas 1–2) | `opNorm`, `gramOpNorm`, `GroupPartition`, `lpNorm`, `groupLpNorm`, `groupSupport`, `lpNorm_le_of_le`, `lpNorm_le_normSuccConst_mul` |
| [`Regularizer.lean`](Papers/arxiv_2501_04491/Regularizer.lean) | Sec. 2 (Assumption 2.1, Remark 2.1(i), objective $\mathcal{E}$, Lyapunov $\mathcal{H}$) | `IsRegularizer`, `isRegularizer_rpow`, `isRegularizer_log_rpow`, `IsRegularizer.lipschitzOn_deriv`, `regDeriv2Inv`, `objective`, `exists_isMinOn_objective`, `lyapunovH`, `lyapunovHWithLp`, `exists_lsc_assumption21_not_continuousOn` |
| [`AbstractInertialKL.lean`](Papers/arxiv_2501_04491/AbstractInertialKL.lean) | Sec. 4 (abstract inertial Kurdyka–Łojasiewicz descent engine) | `summable_norm_sub_and_tendsto_of_inertial_kl_descent`, `summable_norm_sub_and_tendsto_of_inertial_kl_descent_withLp` |
| [`LyapunovKL.lean`](Papers/arxiv_2501_04491/LyapunovKL.lean) | Sec. 4 (Remark 4: semialgebraicity & rational $\ell_2$–$\ell_{p,q}$ KL instances) | `isSemialgebraicEReal_lyapunovH_of_objective`, `isSubdiffKLFun_lyapunovH_of_isSemialgebraicEReal_objective`, `isRegularizer_and_isSubdiffKLFun_rat_rpow`, `isSubdiffKLFun_lyapunovH_one_rat_rpow`, `isSubdiffKLFun_lyapunovH_two_rat_rpow` |
| [`Subdifferential.lean`](Papers/arxiv_2501_04491/Subdifferential.lean) | Sec. 2 (Remark 2.1(ii), limiting subdifferential of $\mathcal{E}$, stationarity, $\partial \mathcal{H}$) | `lpNormGrad`, `MemRegLpSubdiff`, `mem_limitingSubdiff_reg_lpNorm_iff`, `mem_limitingSubdiff_objective_iff`, `IsStationaryPoint`, `isStationaryPoint_of_isLocalMin`, `mem_limitingSubdiff_lyapunovH_iff` |
| [`LowerBound.lean`](Papers/arxiv_2501_04491/LowerBound.lean) | Sec. 3 (Theorem 1, group-support inclusion corollaries, counterexample) | `lowerBoundKappa`, `lower_bound_theory`, `lower_bound_theory_rpow`, `groupSupport_subset_of_lpNorm_sub_lt_lowerBoundKappa`, `exists_counterexample_source_lowerBound_gt_two` |
| [`Algorithm.lean`](Papers/arxiv_2501_04491/Algorithm.lean) | Sec. 3–4 (`FITS³` operators, separable block subproblems, closed-form $p \in \{1, 2\}$ solvers, Remark 3) | `groupThreshold`, `thresholdSupport`, `fits3Z`, `surrogateF`, `surrogateJGroup`, `strongConvexOn_surrogateJGroup`, `isMinOn_surrogateJGroup_one_iff_eq_softThreshold`, `isMinOn_surrogateJGroup_two_iff_eq_groupShrink`, `tBar`, `tBar_zero`, `IsFITS3Sequence`, `fits3ExactSeqL1`, `fits3ExactSeqL2` |
| [`ConvergenceLemmas.lean`](Papers/arxiv_2501_04491/ConvergenceLemmas.lean) | Sec. 4 (support stabilization, Lemmas 3–4) | `IsSupportStabilized`, `exists_isSupportStabilized`, `lyapunovH_sufficient_decrease`, `lemma_bound_sufficient_decrease`, `upperBoundC`, `lowerBoundC`, `lemma_bound_theory` |
| [`Convergence.lean`](Papers/arxiv_2501_04491/Convergence.lean) | Sec. 4 (Lemmas 5–6, Theorem 2, Remark 4 corollaries, domain witness) | `relErrGamma1`, `relErrGamma2`, `relErrGamma3`, `lemma_relative_error_condition`, `lemma_stationary_point`, `thm_global_convergence`, `thm_global_convergence_of_isSemialgebraicEReal`, `thm_global_convergence_rat_rpow`, `thm_global_convergence_exactSeqL1_rat_rpow`, `thm_global_convergence_exactSeqL2_rat_rpow`, `exists_nontrivial_fits3_global_convergence_witness` |

## Scope & Mathematical Notes

- **Verified scope**: All mathematical definitions, assumptions, remarks, lemmas, and theorems in
  Sections 2–4 of `arXiv:2501.04491v1` (Lemmas 1–2, Assumption 2.1, Remark 2.1, Theorem 1,
  Algorithm 1 / `FITS³`, Remark 3, Lemmas 3–6, Theorem 2, and Remark 4) are formalized
  and proved under standard Lean axioms.
- **Theorem 1 (`p > 2`) repair**: For $p > 2$, the source preprint (`FITS3-group.tex`, line 514)
  places $(\#g_i)^{1 - 2/p}$ in the denominator instead of the numerator. `LowerBound.lean`
  formalizes a concrete counterexample (`exists_counterexample_source_lowerBound_gt_two`) refuting
  the stated formula and proves the sharp corrected bound in `lower_bound_theory`; see
  [Formalization Notes](#formalization-notes).
- **Assumption 2.1 continuity at `0`**: The paper's proofs in Section 4 explicitly invoke
  continuity of $\mathcal{E}$ and $\mathcal{H}$ (`FITS3-group.tex`, lines 1215, 1217, 1659, 1673).
  Since continuity at $0$ is not implied by the explicit clauses of Assumption 2.1 even under
  lower semicontinuity (see `exists_lsc_assumption21_not_continuousOn` in
  [`Regularizer.lean`](Papers/arxiv_2501_04491/Regularizer.lean)), `IsRegularizer` makes
  `ContinuousOn ψ (Set.Ici 0)` explicit; see [Formalization Notes](#formalization-notes).
- **Non-theorem content**: Section 5 of the paper consists solely of numerical experiments, tables,
  and empirical performance plots for synthetic and real-world group-sparse recovery tasks, which
  contain no mathematical theorem statements and are outside formalization scope.

## Formalization Notes

This note records mathematical discrepancies found in the compiled text of
Yanan Zhao, Qiaoli Dong, Yufei Zhao, and Chunlin Wu,
*"A fast iterative thresholding and support-and-scale shrinking algorithm (FITS³) for
non-Lipschitz group sparse optimization (I): the case of least-squares fidelity"*,
`arXiv:2501.04491v1` (`FITS3-group.tex`).

### 1. Theorem 1 (`FITS3-group.tex`, line 514): misplaced group-size factor for $p > 2$

- **Compiled statement**: For a local minimizer $x^*$ of
  $$\mathcal{E}(x) = \frac{1}{2}\|Ax - b\|_2^2 + \alpha \sum_{g_i \in \mathcal{G}} \psi(\|x_{g_i}\|_p)$$
  and any group $g_i \in \mathcal{G}$ with $x^*_{g_i} \neq 0$, the paper states for $p > 2$ that
  $$\|x^*_{g_i}\|_p \ge (\psi'')^{-1}\!\left(\frac{-\|A\|_2^2}{\alpha\,(\#g_i)^{1 - 2/p}}\right).$$
- **Mathematical cause**: For $p > 2$, Hölder's inequality gives
  $\|v\|_2^2 \le (\#g_i)^{1 - 2/p} \|v\|_p^2$ (Lemma 2), so along the radial scaling
  $t \mapsto x^* + (t - 1) x^*_{\{g_i\}}$ the second-order necessary condition at $t = 1$ yields
  $$0 \le \|A x^*_{\{g_i\}}\|_2^2 + \alpha \psi''(\|x^*_{g_i}\|_p) \|x^*_{g_i}\|_p^2
    \le \|A\|_2^2 \|x^*_{g_i}\|_2^2 + \alpha \psi''(\|x^*_{g_i}\|_p) \|x^*_{g_i}\|_p^2
    \le \left(\|A\|_2^2 (\#g_i)^{1 - 2/p} + \alpha \psi''(\|x^*_{g_i}\|_p)\right) \|x^*_{g_i}\|_p^2.$$
  Dividing by $\alpha \|x^*_{g_i}\|_p^2 > 0$ gives
  $\psi''(\|x^*_{g_i}\|_p) \ge -\|A\|_2^2 (\#g_i)^{1 - 2/p} / \alpha$, placing $(\#g_i)^{1 - 2/p}$
  in the **numerator**, not the denominator. Since $\psi''$ is strictly increasing on $(0, \infty)$
  and negative, moving $(\#g_i)^{1 - 2/p} > 1$ to the denominator makes the argument of
  $(\psi'')^{-1}$ less negative and yields a strictly larger (and invalid) claimed lower bound.
- **Verified counterexample**: `Papers.arxiv_2501_04491.exists_counterexample_source_lowerBound_gt_two`
  in [`LowerBound.lean`](Papers/arxiv_2501_04491/LowerBound.lean) constructs an instance satisfying all standing
  assumptions: $m = 1 < n = 4$, $r = 1$ single group of size $\#g_0 = 4$,
  $A = [1, 1, 1, 1]$ ($\|A\|_2 = 2$), $b = [43 / (36\sqrt{2})] \neq 0$, $\alpha = 1$, $p = 4 > 2$,
  $\psi(t) = \sqrt{t}$, and local minimizer
  $x^* = \frac{1}{9\sqrt{2}}(1, 1, 1, 1)^\top \neq 0$. Here
  $$\|x^*_{g_0}\|_4 = \frac{1}{9} < \frac{1}{4} = (\psi'')^{-1}\!\left(\frac{-\|A\|_2^2}{\alpha\,(\#g_0)^{1 - 2/4}}\right) = (\psi'')^{-1}(-2),$$
  refuting the printed $p > 2$ bound, while the corrected lower bound evaluates to
  $(\psi'')^{-1}(-8) = \left(\frac{1}{32}\right)^{2/3} = 2^{-10/3} = \frac{1}{8\sqrt[3]{2}} \approx 0.09921 < \frac{1}{9}$.
- **Repaired statement**: `Papers.arxiv_2501_04491.lower_bound_theory` in
  [`LowerBound.lean`](Papers/arxiv_2501_04491/LowerBound.lean) proves the sharp bound with
  $$\kappa_i = \begin{cases}
    (\psi'')^{-1}\!\left(\dfrac{-\|A\|_2^2}{\alpha}\right), & 1 \le p \le 2,\\[8pt]
    (\psi'')^{-1}\!\left(\dfrac{-\|A\|_2^2\,(\#g_i)^{1 - 2/p}}{\alpha}\right), & p > 2,
  \end{cases}$$
  matching `lowerBoundKappa`, together with the $\psi(t) = t^q$ specialization
  `lower_bound_theory_rpow` and the group-support inclusion corollaries
  `groupSupport_subset_of_dist_lt_lowerBoundKappa` and
  `groupSupport_subset_of_lpNorm_sub_lt_lowerBoundKappa`. (This correction does not affect
  Section 4's convergence analysis, which is parameterized by an arbitrary threshold $\tau$.)

### 2. Assumption 2.1 (`FITS3-group.tex`, lines 306–312): explicit continuity at `0` in `IsRegularizer`

- **Compiled statement & usage**: Assumption 2.1 lists $\psi : [0, \infty) \to [0, \infty)$
  continuous on $(0, \infty)$ (in fact $C^2$ on $(0, \infty)$), concave, $\psi(0) = 0$,
  coercive ($\lim_{t \to \infty} \psi(t) = \infty$), $\lim_{t \to 0^+} \psi'(t) = +\infty$, and
  $\psi''$ increasing on $(0, \infty)$, without explicitly stating continuity at $0$, while
  Section 4 (`FITS3-group.tex`, lines 1215, 1217, 1659, 1673) explicitly invokes continuity of
  $\mathcal{E}$ and $\mathcal{H}$ on all of $\mathbb{R}^n$ and $\mathbb{R}^n \times \mathbb{R}^n$.
- **Why continuity at `0` is not automatic**: Even assuming lower semicontinuity on $[0, \infty)$,
  the explicit clauses of Assumption 2.1 do **not** imply continuity at $0$ (and hence do not
  imply continuity of $\mathcal{E}$ or $\mathcal{H}$). The function
  $$\psi(t) = \begin{cases} 0, & t \le 0, \\ 1 + \sqrt{t}, & t > 0 \end{cases}$$
  satisfies $\psi(0) = 0$, nonnegativity, `LowerSemicontinuousOn ψ (Set.Ici 0)`, concavity on
  $[0, \infty)$, coercivity, $C^2$-smoothness on $(0, \infty)$, $\lim_{t \to 0^+} \psi'(t) = \infty$,
  and monotonicity of $\psi''$ on $(0, \infty)$, yet has a jump discontinuity at $0$.
- **Formalization choice**: `Papers.arxiv_2501_04491.IsRegularizer` in
  [`Regularizer.lean`](Papers/arxiv_2501_04491/Regularizer.lean) explicitly includes
  `continuousOn : ContinuousOn ψ (Set.Ici 0)` so that continuity of $\mathcal{E}$ and
  $\mathcal{H}$ holds faithfully throughout Section 4; the necessity of this condition is
  formally proved in `Papers.arxiv_2501_04491.exists_lsc_assumption21_not_continuousOn`.
