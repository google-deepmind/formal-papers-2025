# Hybrid Nehari–Schauder Type Fixed Point Results and Applications (`arXiv:2512.05054`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Hybrid Nehari-Schauder type fixed point results and applications* by Radu Precup and Andrei Stan (`arXiv:2512.05054`, `math.FA`, 2025).

## Formalization Notes

The notes below record a mathematical statement discrepancy identified while formalizing Radu Precup and Andrei Stan, *Hybrid Nehari-Schauder type fixed point results and applications* (`arXiv:2512.05054`, `bjourdoc.tex`), together with the corresponding Lean 4 counterexamples and amended statement.

### 1. Section 3, Condition `(H5)` and Invariance $T_2(K_1 \times B_R) \subseteq B_R$

- **Source location**: `arXiv:2512.05054` (`bjourdoc.tex`, Section 3 `\section{Application}`, lines 755–767).
- **Source statement**: For a given radius $R > 0$, $B_R = \{u \in C([0,1], \mathbb{R}) : |u|_\infty \le R\}$, nonnegative continuous kernels $k_1, k_2 \in C([0,1]^2, \mathbb{R})$, and $\alpha_3 = \max_{t \in [0,1]} \int_0^1 k_2(t, \theta)\, d\theta$, condition `(H5)` states:
  > For every $x \ge 0$ and any $y$ with $|y| \le R$, one has $g(x, y) \le \alpha$, where $\alpha < \frac{1}{\alpha_3}$.
  >
  > From `(H5)`, one clearly has $T_2(K_1 \times D) \subset D$ ($D = B_R$).
- **Note**: Estimating the supremum norm $|T_2(u, v)|_\infty = \max_{t \in [0,1]} \left|\int_0^1 k_2(t, \theta) g(u(\theta), v(\theta))\, d\theta\right| \le R$ on $K_1 \times B_R$ requires both:
  1. the ball-radius factor $R$ in the upper bound on $\alpha$ (namely $\alpha \alpha_3 \le R$, i.e., $\alpha \le R / \alpha_3$ when $\alpha_3 > 0$, rather than $\alpha < 1 / \alpha_3$), and
  2. a two-sided bound $|g(x, y)| \le \alpha$ (since $g \in C(\mathbb{R}^2, \mathbb{R})$ is not assumed nonnegative in line 702, unlike $f$).

  Under the literal condition `HasLiteralUpperBoundH5`, both the invariance $T_2(K_1 \times B_R) \subseteq B_R$ and the existence of a fixed point $(u, v) \in K_1 \times B_R$ of system `(3.1)` can fail even when all standing assumptions and `(H1)`–`(H5)` hold:
  - **Positive-$g$ counterexample ($R = 1/4$)**: Taking $k_1 \equiv k_2 \equiv 1$, $\Phi \equiv 1$, $[a, b] = [0, 1]$, $c_1 = 1$ (so $\alpha_1 = \alpha_2 = \alpha_3 = 1$), $R = 1/4$, $f(x, y) = x^2 \ge 0$, and $g(x, y) \equiv 1/2 > 0$ with $\alpha = 1/2 < 1 = 1/\alpha_3$, every standing assumption and `(H1)`–`(H5)` holds literally, yet $T_2(u, v) \equiv 1/2 \notin B_{1/4}$ for all $(u, v)$, so $T_2(K_1 \times B_{1/4}) \nsubseteq B_{1/4}$ and `(3.1)` has no solution in $K_1 \times B_{1/4}$. Formalized as `Papers.arxiv_2512_05054.exists_counterexample_literalH5_invariance_and_fixedPoint` in [`IntegralExamples.lean`](Papers/arxiv_2512_05054/IntegralExamples.lean).
  - **Unit-ball sign counterexample ($R = 1$)**: Even when $R = 1$, taking the same data with $g(x, y) \equiv -2 \le 1/2 < 1 = 1/\alpha_3$ satisfies all standing assumptions and `(H1)`–`(H5)` literally, yet $T_2(u, v) \equiv -2 \notin B_1$ for all $(u, v)$, again refuting both $T_2(K_1 \times B_1) \subseteq B_1$ and solution existence in $K_1 \times B_1$. Formalized as `Papers.arxiv_2512_05054.exists_counterexample_literalH5_negative_g` in [`IntegralExamples.lean`](Papers/arxiv_2512_05054/IntegralExamples.lean).
- **Formalized statement**: Replacing `(H5)` with `Papers.arxiv_2512_05054.HasRepairedBoundH5` in [`IntegralSystem.lean`](Papers/arxiv_2512_05054/IntegralSystem.lean) — requiring a constant $\alpha \in \mathbb{R}$ with $\alpha \alpha_3 \le R$ (in particular $\alpha < R / \alpha_3$ when $\alpha_3 > 0$, see `hasRepairedBoundH5_of_lt_div`) and $|g(x, y)| \le \alpha$ for all $x \ge 0$ and $|y| \le R$ — restores both the invariance $T_2(K_1 \times B_R) \subseteq B_R$ (`mapsTo_integralOp_second_closedBall`) and the full Section 3 existence theorem (`exists_solution_integralSystem`).

## Source & Attribution

- **Title**: *Hybrid Nehari-Schauder type fixed point results and applications*
- **Author(s)**: Radu Precup, Andrei Stan
- **Copyright**: Copyright © 2025 Radu Precup, Andrei Stan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.05054 (`arXiv:2512.05054v2`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable definition, proposition, lemma, corollary, remark, and theorem across Sections 1–3 of `arXiv:2512.05054` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, and zero open-conjecture hypotheses:

- **Section 1 (Preliminaries on the fixed-point index)**: The local fixed-point index $\mathrm{ind}_C(T, U)$ on closed convex subsets of real normed linear spaces is constructed over the Granas–Dugundji ANR fixed-point index (`Dynamics.anrFixedPointIndex`), establishing existence, homotopy invariance, and constant-map normalization.
- **Section 2 (Hybrid Nehari–Schauder and Nehari–Schaefer fixed-point theorems)**:
  - *Section 2.1*: Non-degenerate cones $K_1 \subset X_1$, completely continuous operators, scaling-zero comparison functionals $\mathcal{F}$, positive homogeneity and joint continuity of the radial Nehari scaling map $s : (K_1 \setminus \{0\}) \times D \to (0, \infty)$, divergence $s(u_n, v_n) \to +\infty$ as $u_n \to 0$, relative openness, boundedness, and relative-frontier identity $\partial_{K_1 \times D} U = U_b$, and the hybrid Nehari--Schauder fixed-point theorem (`exists_fixedPoint_nehariSchauder`, `exists_fixedPoint_nehariBoundary_nehariSchauder`). All abstract results in Section 2 hold over arbitrary real normed spaces (`NormedAddCommGroup` and `NormedSpace ℝ`), generalizing real Banach spaces without requiring completeness.
  - *Section 2.2*: Single-equation Nehari fixed-point corollary (`exists_fixedPoint_nehariCone`), exact recovery of the classical Hilbert-space Nehari manifold $\mathcal{N}_K = \{u \in K \setminus \{0\} : \langle dE(u), u \rangle_{\mathbb{R}} = 0\}$ for $C^1$ energy functionals via Riesz gradients (`hilbertNehariSet_eq_classicalNehariManifold`, `exists_criticalPoint_nehariHilbert`), and the continuous linear Banach-to-Hilbert embedding functional (`embeddedHilbertFunctional`).
  - *Section 2.3*: Hybrid Nehari–Schaefer fixed-point theorem (`exists_fixedPoint_nehariSchaefer`, `exists_fixedPoint_nehariBoundary_nehariSchaefer`) combining Nehari-type scaling conditions on $T_1$ with a Leray–Schauder boundary condition on $T_2$ over $\overline{B}_R(0)$ via radial retraction.
- **Section 3 (Application to nonlinear Hammerstein integral systems)**: Complete continuity of the Hammerstein integral operators $T_1, T_2$ on $C([0,1], \mathbb{R}) \times C([0,1], \mathbb{R})$ via Atkinson–Fredholm kernel compactness (`isCompletelyContinuousOn_integralOp`), the Harnack-type cone $K_1 \subset C([0,1], \mathbb{R})$, the $L^2([0,1])$-type comparison functional $\mathcal{F}$, kernel constants $\alpha_1, \alpha_2, \alpha_3$, conditions `(H1)`–`(H5)` together with the sharp amended condition `HasRepairedBoundH5` (see `## Formalization Notes`), verification of invariance, `(h2)`, and `(h1)`, the Section 3 existence theorem (`exists_solution_integralSystem`), power-law nonlinearities $|x|^p f_1(y)$ ($p > 1$, `powerLawNonlinearity`), and explicit concrete witnesses.

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Umbrella | [`Papers/arxiv_2512_05054.lean`](Papers/arxiv_2512_05054/) | Re-exports all modules below in `namespace Papers.arxiv_2512_05054` |
| Section 1 (`Proposition 1.1`, lines 193–226) | [`FixedPointIndex.lean`](Papers/arxiv_2512_05054/FixedPointIndex.lean) | `convexFixedPointIndex`, `exists_fixedPoint_of_convexFixedPointIndex_ne_zero`, `convexFixedPointIndex_homotopy`, `convexFixedPointIndex_const` |
| Section 2.1 (`Proposition 2.1`, `Remark 2.2`, `Lemma 2.3`, `Proposition 2.4`, `Remark 2.5`, `Theorem 2.6`) | [`NehariSchauder.lean`](Papers/arxiv_2512_05054/NehariSchauder.lean) | `IsNondegenerateCone`, `HasScalingZeroProperty`, `FixedPoint.IsCompletelyContinuousOn`, `HasUniqueNehariScale`, `nehariScale`, `nehariScale_smul`, `continuous_nehariScale`, `nehariBoundary`, `nehariOpenSet`, `nehariBoundary_eq_zero_locus`, `tendsto_nehariScale_atTop_of_tendsto_zero`, `isOpen_nehariOpenSet`, `isBounded_nehariOpenSet`, `frontier_nehariOpenSet_eq_nehariBoundary`, `exists_fixedPoint_nehariSchauder` |
| Sections 2.2–2.3 (`Corollary 2.7`, eqs. `(2.9)`--`(2.12)`, `Remark 2.8`, `Theorem 2.9`) | [`NehariSchaefer.lean`](Papers/arxiv_2512_05054/NehariSchaefer.lean) | `exists_fixedPoint_nehariCone`, `hilbertNehariFunctional`, `classicalNehariManifold`, `hilbertNehariSet_eq_classicalNehariManifold`, `exists_criticalPoint_nehariHilbert`, `embeddedHilbertFunctional`, `exists_fixedPoint_nehariSchaefer`, `exists_witness_nehariSchauder`, `exists_witness_nehariCone`, `exists_witness_criticalPoint_nehariHilbert`, `exists_witness_nehariSchaefer` |
| Section 3 (system `(3.1)`, `(H1)`–`(H5)`, invariance, `(h2)`, `(h1)`, existence theorem) | [`IntegralSystem.lean`](Papers/arxiv_2512_05054/IntegralSystem.lean) | `subintervalSet`, `integralOp`, `isCompletelyContinuousOn_integralOp`, `harnackCone`, `integralNehariFunctional`, `kernelAlpha1`, `kernelAlpha2`, `kernelAlpha3`, `HasHarnackKernelH1`, `ExistsZeroRatioBoundH2`, `HasInfinityRatioBoundH3`, `HasStrictMonoRatioH4`, `HasLiteralUpperBoundH5`, `HasRepairedBoundH5`, `mapsTo_integralOp_second_closedBall`, `mapsTo_integralOp_first_harnackCone`, `hasSphereScaleBounds_integralOp`, `hasUniqueNehariScale_integralOp`, `exists_solution_integralSystem` |
| Section 3 (`Remark 3.1` on power-law $f$, literal `(H5)` counterexamples, concrete witness) | [`IntegralExamples.lean`](Papers/arxiv_2512_05054/IntegralExamples.lean) | `exists_counterexample_literalH5_invariance_and_fixedPoint`, `exists_counterexample_literalH5_negative_g`, `powerLawNonlinearity`, `existsZeroRatioBoundH2_powerLawNonlinearity`, `hasInfinityRatioBoundH3_powerLawNonlinearity`, `hasStrictMonoRatioH4_powerLawNonlinearity`, `exists_witness_integralSystem` |
