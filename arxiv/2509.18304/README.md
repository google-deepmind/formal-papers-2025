# Convergence, Duality and Well-Posedness in Convex Bilevel Optimization (`arXiv:2509.18304v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Convergence, Duality and Well-Posedness in Convex Bilevel Optimization*
- **Author(s)**: Khanh-Hung Giang-Tran, Nam Ho-Nguyen, Fatma Kılınç-Karzan, Lingqing Shen
- **Copyright**: Copyright © 2025 Khanh-Hung Giang-Tran, Nam Ho-Nguyen, Fatma Kılınç-Karzan, Lingqing Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.18304 (`arXiv:2509.18304v2`); arXiv `math.OC` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of `arXiv:2509.18304v2` (*Convergence, Duality and Well-Posedness in Convex Bilevel Optimization*), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper analyzes simple convex bilevel optimization problems
$$\min_{x \in X_g} f(x), \quad \text{where } X_g := \arg\min_{z \in X} g(z),$$
on a finite-dimensional Euclidean space $E$, establishing:
1. **Duality–convergence equivalence**: strong Lagrange duality ($d^* = f^*$, without requiring dual multiplier attainment) for the value-function reformulation $\min_{x \in X}\{f(x) : g(x) \le g^*\}$ is equivalent to ensuring that every sequence $\{x_t\} \subset X$ with $\limsup_{t \to \infty} f(x_t) \le f^*$ and $\lim_{t \to \infty} g(x_t) = g^*$ satisfies $\lim_{t \to \infty} f(x_t) = f^*$.
2. **Sufficient regularity conditions**: lower-level metric proximity ($\mathrm{Dist}(x_t, X_g) \to 0$ whenever $g(x_t) \to g^*$) implies strong duality (under subgradient/differentiability regularity at a bilevel optimum) without guaranteeing iterate convergence to $X^*$, whereas compactness of $X^*$ (under lower semicontinuity of $f, g$ on $X$) is equivalent to generalized and strong generalized Levitin-Polyak well-posedness and implies quantified convergence $\mathrm{Dist}(x_t, X^*) \to 0$.

## Module Map

- [`Papers/arxiv_2509_18304.lean`](Papers/arxiv_2509_18304/): root export module re-exporting all submodules.
- [`Papers/arxiv_2509_18304/Basic.lean`](Papers/arxiv_2509_18304/Basic.lean): optimal values (`lowerOptVal`, `bilevelOptVal`), solution sets (`lowerOptSet`, `bilevelOptSet`, bridged to `Optimization.lowerLevelArgminSet` and `Optimization.simpleBilevelSolSet`), standing solvability assumptions (`IsBilevelSolvable`), asymptotic sequence predicates (`IsWeakAsymptoticSeq`, `IsStrongAsymptoticSeq`, `IsSolutionConvergentSeq`) and suboptimality-rate lemmas (`isWeakAsymptoticSeq_of_suboptimality_rates`), value-function Lagrangian dual (`lagrangeDualFn`, `lagrangeDualVal`, `HasStrongDuality`), regularity conditions (`HasProximityCondition`, `HasCompactOptimalSet`), and Levitin-Polyak well-posedness definitions (`IsLPWellPosed`, `IsGeneralizedLPWellPosed`, `IsStrongGeneralizedLPWellPosed`).
- [`Papers/arxiv_2509_18304/DualityEquivalence.lean`](Papers/arxiv_2509_18304/DualityEquivalence.lean): dual-value approximating sequence construction (`exists_dual_value_sequence`), equivalence of strong duality and asymptotic objective convergence (`strongDuality_iff_forall_weakAsymptoticSeq_strong`), and the 2D super-optimality counterexample (`counterExampleSet`, `counterExampleF`, `counterExampleG`, `exists_weakAsymptoticSeq_not_strong_counterExample`, `not_hasStrongDuality_counterExample`).
- [`Papers/arxiv_2509_18304/WellPosedness.lean`](Papers/arxiv_2509_18304/WellPosedness.lean): strong duality under lower-level proximity (`hasStrongDuality_of_hasProximityCondition`, `hasStrongDuality_of_hasProximityCondition_of_hasFDerivAt`, `hasStrongDuality_of_hasProximityCondition_of_hasFDerivWithinAt`), the 3D proximity-without-iterate-convergence counterexample (`exists_strongAsymptoticSeq_not_solutionConvergent_proximityCounter`, `infDist_proximityCounter_bilevelOptSet`), compactness–well-posedness equivalence (`compactOptimalSet_equivalence`, `hasStrongDuality_of_hasCompactOptimalSet`), quantified error bounds (`quantifiedBoundFn`, `quantified_solution_convergence`), and the joint non-vacuity witness (`exists_wellPosed_bilevel_instance`).
- [`Papers/arxiv_2509_18304/Errata.lean`](Papers/arxiv_2509_18304/Errata.lean): compiling counterexamples documenting boundary-regularity hypotheses for Propositions 1 and 2 in `arXiv:2509.18304v2`.

## Statement Correspondence (`arXiv:2509.18304v2`)

| Source item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Equations (1)–(2) (Section 1) | `lowerOptVal`, `lowerOptSet`, `bilevelOptVal`, `bilevelOptSet` | Bridged to `PaperLib.Optimization.Bilevel.SimpleBilevel` |
| Equation (3) (Section 1) | `lowerOptSet_eq_sublevel` | Exact sublevel characterization $\{x \in X : g(x) \le g^*\} = X_g$ |
| Equation (4) (Section 1) | `isWeakAsymptoticSeq_of_suboptimality_rates` | Suboptimality rate guarantees imply `IsWeakAsymptoticSeq` |
| Assumption 1 (Section 1) | `IsBilevelSolvable` | Convexity on `X`, finite optimal values, nonempty closed `X_g` and `X^*` |
| Equations (5), (7), (8) (Section 2) | `IsWeakAsymptoticSeq`, `IsStrongAsymptoticSeq`, `IsSolutionConvergentSeq` | Uses `EReal` for `limsup` so sequences tending to $-\infty$ are exact |
| Example 1, Equation (6) (Section 2) | `exists_weakAsymptoticSeq_not_strong_counterExample`, `not_hasStrongDuality_counterExample` | Formalized on `EuclideanSpace ℝ (Fin 2)` |
| Equation (9) (Section 2) | `lagrangeDualFn`, `lagrangeDualVal`, `lagrangeDualVal_le_bilevelOptVal` | Includes monotonicity of $q(\lambda)$ on $[0, \infty)$ and weak duality $d^* \le f^*$ |
| Definition 1 (Section 2) | `HasStrongDuality` | Strong duality $d^* = f^*$ |
| Theorem 1 (Section 2) | `strongDuality_iff_forall_weakAsymptoticSeq_strong` | Formalized unconditionally under `IsBilevelSolvable` |
| Lemma 1 (Section 2) | `exists_dual_value_sequence` | Covers both $d^* > -\infty$ and $d^* = -\infty$ |
| Conditions 1–2 (Section 3) | `HasProximityCondition`, `HasCompactOptimalSet` | Proximity to $X_g$ and compactness of $X^*$ |
| Proposition 1 (Section 3) | `hasStrongDuality_of_hasProximityCondition`, `hasStrongDuality_of_hasProximityCondition_of_hasFDerivAt`, `hasStrongDuality_of_hasProximityCondition_of_hasFDerivWithinAt` | Explicitly includes supporting-subgradient / differentiability regularity used in the proof (see `## Formalization Notes`) |
| Example 2 (Section 3) | `exists_strongAsymptoticSeq_not_solutionConvergent_proximityCounter`, `infDist_proximityCounter_bilevelOptSet` | Formalized on `EuclideanSpace ℝ (Fin 3)` |
| Definition 2 (Section 3) | `IsLPWellPosed`, `IsGeneralizedLPWellPosed`, `IsStrongGeneralizedLPWellPosed` | LP, generalized LP, and strong generalized LP well-posedness |
| Proposition 2 (Section 3) | `compactOptimalSet_equivalence`, `hasStrongDuality_of_hasCompactOptimalSet` | Includes lower semicontinuity of $f, g$ on $X$ (see `## Formalization Notes`) |
| Corollary 1 (Section 3) | `quantifiedBoundFn`, `quantified_solution_convergence` | Direct constructive proof of the error-bound function $c(\alpha, \beta)$ |
| Joint non-vacuity witness | `exists_wellPosed_bilevel_instance` | Concrete 2D instance satisfying all regularity, duality, and well-posedness conditions |

## Formalization Notes

Two boundary-regularity hypotheses are used implicitly in the proofs of Propositions 1 and 2 in `main.tex` (`arXiv:2509.18304v2`):

1. **Subgradient regularity at a bilevel optimum in Proposition 1 (Section 3, `main.tex:230-247`)**:
   - In the proof (`main.tex:237`), the authors invoke a finite gradient/subgradient $\nabla f(x^*)$ at a bilevel minimizer $x^* \in X^*$ via $f(x_t) - f(x^*) \ge \nabla f(x^*)^\top (x_t - x^*)$. When $X$ has boundary points in $X^*$ and $f : X \to \mathbb{R}$ is real-valued and convex on $X$ without extending convexly to an open neighborhood of $X^*$, the subdifferential $\partial_X f(x^*)$ can be empty and strong duality can fail even when Condition 1 holds.
   - **Compiling counterexample**: `Papers.arxiv_2509_18304.erratum_prop_dist_g_strong_duality_counterexample` (`Papers/arxiv_2509_18304/Errata.lean`) on `EuclideanSpace ℝ (Fin 2)` with $X = \{(x_1, x_2) \in \mathbb{R}^2 : x_1 \ge 0,\ x_2 \ge 0\}$, $f(x_1, x_2) = -2\sqrt{x_1 x_2}$, and $g(x_1, x_2) = x_2$, where `IsBilevelSolvable` and `HasProximityCondition` hold ($X^* = X_g = \mathbb{R}_+ \times \{0\}$, $f^* = g^* = 0$), yet $d^* = -\infty < 0 = f^*$ and $x_t = ((t+1)^3, 1/(t+1)) \in X$ satisfies `IsWeakAsymptoticSeq` with $f(x_t) \to -\infty$.
   - **Repaired statements**: `Papers.arxiv_2509_18304.hasStrongDuality_of_hasProximityCondition` (`Papers/arxiv_2509_18304/WellPosedness.lean`) adds the supporting-subgradient hypothesis at some $x^* \in X^*$, with specializations `hasStrongDuality_of_hasProximityCondition_of_hasFDerivAt` and `hasStrongDuality_of_hasProximityCondition_of_hasFDerivWithinAt` for Fréchet differentiability and relative-to-$X$ Fréchet differentiability.

2. **Lower semicontinuity on $X$ in Proposition 2 (Section 3, `main.tex:269-288`)**:
   - In the proof (`main.tex:285`), the authors infer $g(\bar{x}) \le \liminf_{k \to \infty} g(x_{t_k})$ and $f(\bar{x}) \le \liminf_{k \to \infty} f(x_{t_k})$ along a convergent sequence $x_{t_k} \to \bar{x} \in X$. A real-valued convex function on a closed convex set $X$ with boundary need not be lower semicontinuous at boundary points of $X$ unless closedness / lower semicontinuity on $X$ is assumed.
   - **Compiling counterexamples**: `Papers.arxiv_2509_18304.erratum_prop_compact_equivalence_counterexample`, `not_isStrongGeneralizedLPWellPosed_erratum2`, and `not_isGeneralizedLPWellPosed_erratum2` (`Papers/arxiv_2509_18304/Errata.lean`) on `EuclideanSpace ℝ (Fin 2)` with $X = [0, 1]^2$, $g(x_1, x_2) = x_2$, and $f(x_1, x_2) = x_1 + \mathbf{1}_{x_2 = 0}$, where `IsBilevelSolvable` and `HasCompactOptimalSet` hold ($X^* = \{(0, 0)\}$, $f^* = 1$, $g^* = 0$), yet $d^* = 0 < 1 = f^*$ and $y_t = (1, 1/(t+1)) \in X$ satisfies `IsStrongAsymptoticSeq` (and `IsWeakAsymptoticSeq`) with no subsequence converging to $X^*$.
   - **Repaired statements**: `Papers.arxiv_2509_18304.compactOptimalSet_equivalence`, `hasStrongDuality_of_hasCompactOptimalSet`, and `quantified_solution_convergence` (`Papers/arxiv_2509_18304/WellPosedness.lean`) include `LowerSemicontinuousOn f X` and `LowerSemicontinuousOn g X`.

3. **Minor typographical notes in `main.tex`**:
   - In the proof of Lemma 1 (`main.tex:185`), "$d^* > -\infty$ and $d^* = \infty$" stands for "$d^* > -\infty$ and $d^* = -\infty$" (`main.tex:196` treats $d^* = -\infty$).
   - In the proof of Theorem 1 (`main.tex:206`), $z_t$ appears twice where $x_t$ is intended.
