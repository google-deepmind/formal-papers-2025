# Formalization of `arXiv:2510.22715v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two statement discrepancies in the compiled source preprint
`nesterovcriticalregimes20260914.tex` (`arXiv:2510.22715v3`) were
identified during formalization and verified with formal counterexamples and adjusted formulations in
[`Papers/arxiv_2510_22715/LyapunovBoundedness.lean`](Papers/arxiv_2510_22715/LyapunovBoundedness.lean):

1. **Omitted step-size factor $\lambda$ in Equations (13)–(14) and Proposition 1 (Section 2.2):**
   In `nesterovcriticalregimes20260914.tex`, Algorithm 1 uses step size $0 < \lambda \le 1 / L_{\nabla f}$,
   whereas Equations (13)–(14) define the mechanical and Lyapunov energies without
   the factor $\lambda$:
   $$W_{k} \coloneq f(x_{k}) - f_{*} + \tfrac{1}{2} \|x_{k} - x_{k-1}\|^{2}, \qquad \mathcal{E}_{z,k} \coloneq t_{k}^{2} (f(x_{k}) - f_{*}) + \tfrac{1}{2} \|z_{k} - z\|^{2}.$$
   When $\lambda \ne 1$, neither sequence is necessarily nonincreasing, and the unscaled bound
   $f(x_{k}) - f_{*} \le \mathcal{E}_{z,1} / t_{k}^{2}$ in Proposition 1(ii) can fail:
   - On $\mathcal{H} = \mathbb{R}$ with $f(x) = \tfrac{1}{8} x^{2}$ ($L_{\nabla f} = \tfrac{1}{4}$),
     $\lambda = 4 \le 1 / L_{\nabla f}$, $\theta = 0$ (classical Nesterov sequence), $x_{0} = 1$, and
     $x_{1} = 2$, every standing hypothesis holds while $W_{1} = 1 < 2 = W_{2}$
     (formalized in `Papers.arxiv_2510_22715.exists_unscaledStepEnergy_not_antitone`).
   - On $\mathcal{H} = \mathbb{R}$ with $f(x) = x^{2}$ ($L_{\nabla f} = 2$),
     $\lambda = \tfrac{1}{20} \le 1 / L_{\nabla f}$, $\theta = \tfrac{1}{2}$ (Chambolle–Dossal sequence
     with $\alpha = 3$), $x_{0} = 0$, $x_{1} = 1$, and $z = 0$, every standing hypothesis holds while
     $\mathcal{E}_{0,1} = \tfrac{3}{2} < \tfrac{1747}{800} = \mathcal{E}_{0,2}$ and
     $\mathcal{E}_{0,1} / t_{2}^{2} = \tfrac{2}{3} < \tfrac{81}{100} = f(x_{2}) - f_{*}$
     (formalized in `Papers.arxiv_2510_22715.exists_unscaledLyapunovEnergy_not_antitone_and_rate_false`).
   - **Repair:** Weighting the function-value gap by $\lambda$ as
     $W_{\lambda,k} \coloneq \lambda (f(x_{k}) - f_{*}) + \tfrac{1}{2} \|x_{k} - x_{k-1}\|^{2}$ and
     $\mathcal{E}_{\lambda,z,k} \coloneq \lambda t_{k}^{2} (f(x_{k}) - f_{*}) + \tfrac{1}{2} \|z_{k} - z\|^{2}$
     restores monotonicity for all $k \ge 1$ and yields
     $0 \le f(x_{k}) - f_{*} \le \mathcal{E}_{\lambda,z,1} / (\lambda t_{k}^{2}) \le 4 \mathcal{E}_{\lambda,z,1} / (\lambda (1 - \theta)^{2} (k + 1)^{2})$
     (formalized in `Papers.arxiv_2510_22715.antitoneOn_stepEnergy`,
     `Papers.arxiv_2510_22715.antitoneOn_lyapunovEnergy`, and
     `Papers.arxiv_2510_22715.sub_optVal_le_lyapunovEnergy_div`).

2. **Initial index $k = 1$ in Proposition 2(ii) / Equation (16) when $x_{0} \ne x_{1}$ (Section 2.2):**
   Proposition 2(ii) (Equation (16)) states that for every $k \ge 1$,
   $$\|x_{k} - x_{k-1}\| \le \frac{\sqrt{2}\,(2\sqrt{\mathcal{E}_{z,1}} + \theta\sqrt{W_{1}})}{t_{k}}.$$
   Because $t_{1} = 1$ gives $z_{1} = x_{1}$ (independent of $x_{0}$), at $k = 1$ the right-hand side
   depends on $x_{1} - x_{0}$ only through $\theta \sqrt{W_{1}}$ and can vanish when $\theta = 0$ even
   when $x_{0} \ne x_{1}$:
   - On $\mathcal{H} = \mathbb{R}$ with $f(x) = \tfrac{1}{2} x^{2}$ ($L_{\nabla f} = 1$), $\lambda = 1$,
     $\theta = 0$ (classical Nesterov sequence), $x_{0} = 1$, $x_{1} = 0$, and $z = 0$, we have
     $z_{1} = x_{1} = 0$, so $\mathcal{E}_{0,1} = 0$ and $\theta \sqrt{W_{1}} = 0$, giving right-hand side
     $0 < 1 = \|x_{1} - x_{0}\|$
     (formalized in `Papers.arxiv_2510_22715.exists_velocity_bound_false_at_one`).
   - **Repair:** The bound in Equation (16) with $\lambda$-weighted energies
     $W_{\lambda,1}$ and $\mathcal{E}_{\lambda,z,1}$ holds unconditionally for all $k \ge 2$ for arbitrary
     $x_{0}, x_{1} \in \mathcal{H}$ (`Papers.arxiv_2510_22715.norm_accelIter_sub_pred_le_div_of_two_le`),
     holds for all $k \ge 1$ when $x_{0} = x_{1}$
     (`Papers.arxiv_2510_22715.norm_accelIter_sub_pred_le_div_of_eq_init`), and holds for all $k \ge 1$
     and arbitrary $x_{0}, x_{1} \in \mathcal{H}$ if $\theta \sqrt{W_{\lambda,1}}$ is replaced by
     $\sqrt{W_{\lambda,1}}$ (`Papers.arxiv_2510_22715.norm_accelIter_sub_pred_le_div_all`).

## Source & Attribution

- **Title**: *The Iterates of Nesterov's Accelerated Algorithm Converge in The Critical Regimes*
- **Author(s)**: Radu Ioan Boț, Jalal Fadili, Dang-Khoa Nguyen
- **Copyright**: Copyright © 2026 Radu Ioan Boț, Jalal Fadili, Dang-Khoa Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.22715v3 (`arXiv:2510.22715v3`); arXiv math.OC (2025; v3 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Radu Ioan Boț, Jalal Fadili, and Dang-Khoa
Nguyen, *"The Iterates of Nesterov's Accelerated Algorithm Converge in The Critical Regimes"*
(`arXiv:2510.22715v3`, source file `nesterovcriticalregimes20260914.tex`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization establishes weak convergence in a real Hilbert space $\mathcal{H}$ of the iterates
$(x_{k})_{k \ge 0}$ generated by Nesterov's accelerated gradient algorithm (`Algorithm 1`) and its
proximal-gradient extension (`FISTA`) for minimizing a convex smooth function $f : \mathcal{H} \to \mathbb{R}$
(respectively a composite convex objective $f + g$) in the critical momentum regimes
$$t_{k+1}^{2} - t_{k}^{2} = (1 - \theta) t_{k+1} + \theta t_{k}, \qquad 0 \le \theta < 1, \quad t_{1} = 1,$$
covering both Nesterov's classical sequence ($\theta = 0$, $t_{k+1} = \tfrac{1 + \sqrt{1 + 4 t_{k}^{2}}}{2}$)
and the Chambolle–Dossal critical sequence ($t_{k} = 1 + \tfrac{k - 1}{\alpha - 1}$ with $\alpha = 3$,
$\theta = \tfrac{1}{2}$), as well as the weaker subquadratic regime $t_{k+1}^{2} - t_{k}^{2} \le t_{k+1}$
($t_{1} = 1$, $t_{k} \ge 1$) and the extrapolated Ravine sequence $(y_{k})_{k \ge 1}$.

## Module Map

- [`Papers/arxiv_2510_22715.lean`](Papers/arxiv_2510_22715/): Root umbrella importing all four submodules.
- [`Papers/arxiv_2510_22715/MomentumWeights.lean`](Papers/arxiv_2510_22715/MomentumWeights.lean): Critical-regime weight sequences
  (`IsCriticalWeightSeq`, `criticalWeightSeq`), classical Nesterov (`nesterovWeightSeq`) and
  Chambolle–Dossal (`chambolleDossalSeq 3`) instances, linear growth lower bounds (`Lemma 1`), cumulative
  and ergodic simplex weights ($s_{k}$, $\theta_{k,i}$), the subquadratic regime (`IsSubquadraticWeightSeq`),
  and the discrete linear recurrence limit lemma (`tendsto_of_sub_smul_recurrence`).
- [`Papers/arxiv_2510_22715/LyapunovBoundedness.lean`](Papers/arxiv_2510_22715/LyapunovBoundedness.lean): `Algorithm 1` primal
  and extrapolated sequences (`accelIter`, `extrapIter`), anchor sequence ($z_{k}$) and ergodic
  convex-combination identity (`Lemma 2`, `Remark 2`), step-size-weighted mechanical and Lyapunov energy
  monotonicity and $O(1 / k^{2})$ objective convergence (`Proposition 1`), iterate boundedness, velocity
  decay, and weak cluster-point optimality (`Proposition 2`), together with formal counterexamples and
  repairs for the two source discrepancies documented in `## Formalization Notes`.
- [`Papers/arxiv_2510_22715/WeakConvergence.lean`](Papers/arxiv_2510_22715/WeakConvergence.lean): Algebraic energy-difference and
  squared-distance identities (`Section 2.3`), Stolz–Cesàro convergence of $R_{k} = h_{z,k} - h_{v,k}$,
  uniqueness of weak cluster points, weak convergence of `Algorithm 1` iterates in the critical regimes
  (`Theorem 1`, `tendsto_weakSpace_accelIter`) and subquadratic regime (`Remark 3(iii)`), and weak
  convergence of the extrapolated Ravine iterates (`Remark 3(i)`).
- [`Papers/arxiv_2510_22715/ProximalGradientFISTA.lean`](Papers/arxiv_2510_22715/ProximalGradientFISTA.lean): Composite convex
  minimization $\min_{x \in \mathcal{H}} \{f(x) + g(x)\}$ via the accelerated proximal-gradient algorithm
  (`FISTA`, `Section 2.4`), composite Lyapunov energy monotonicity, $O(1 / t_{k}^{2})$ objective rate,
  boundedness, weak convergence (`tendsto_weakSpace_fistaIter`, `tendsto_weakSpace_fistaIter_of_isCritical`),
  and non-vacuity witnesses verifying joint satisfiability of all hypotheses on any nontrivial real
  Hilbert space.
- `## Formalization Notes`: Detailed account of two minor statement discrepancies
  in `arXiv:2510.22715v3` along with their verified Lean counterexamples and adjusted formulations.
