# Graphical Global Optimization for Nonconvex Regularization Functions (`arXiv:2505.03899v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the graphical global optimization framework introduced by Danial Davarnia and Mohammadreza Kiaghadi for parameter estimation of statistical models with nonconvex regularization and norm-bounding constraints, formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Omitted absolute value in Proposition 2(i)

- **Source location**: `sample_paper.tex`, Section 3, `arXiv:2505.03899v1`, item (i).
- **Description**: For $p \in (0, \infty)$, the printed statement of Proposition 2(i) writes $\eta_i(x_i) = x_i^p$ without taking the absolute value $|x_i|^p$. On negative coordinates $x_i < 0$, the raw power $x_i^p$ is either negative (for example at $p = 1$, where $x_i^1 = x_i < 0$) or outside the intended real nonnegative scale-function range (Definition 1 requires $\eta_i : \mathbb{R} \to \mathbb{R}_+$ and antitone monotonicity on $(-\infty, 0]$), and the equivalence $\|x\|_p \le \beta \iff \sum_{i=1}^n x_i^p \le \beta^p$ fails. By contrast, the authors' proof in the compiled Supplementary Materials (Section 7.2, Proof of Proposition 2) explicitly uses $\eta_i(x_i) = |x_i|^p$.
- **Lean counterexample**: In `Papers/arxiv_2505_03899/ScaleFunction.lean`, `Papers.arxiv_2505_03899.not_isUnivariateScale_raw_pow_one` proves $\neg\,\mathrm{IsUnivariateScale}(x \mapsto x^1)$, and `Papers.arxiv_2505_03899.not_lpNorm_one_iff_raw_pow_one` exhibits $x = (-1) \in \mathbb{R}^1$ and $\beta = 1/2$ satisfying $\sum_{i=1}^1 x_i^1 \le (1/2)^1$ while $\|x\|_1 = 1 \not\le 1/2$.
- **Amended formalization**: `Papers.arxiv_2505_03899.lpScaleComponent` defines $\eta_i(x_i) = |x_i|^p$, `isUnivariateScale_lpScaleComponent` proves it is a univariate scale component for all $p > 0$, and `lpNorm_le_iff_scaleEval_le` proves $\|x\|_p \le \beta \iff \sum_{i=1}^n |x_i|^p \le \beta^p$ for all $p > 0$ and $\beta \ge 0$.

### 2. Partition-index offset in Remark 1 width control

- **Source location**: `sample_paper.tex`, Section 4.1, `arXiv:2505.03899v1`, in conjunction with Section 2 and Algorithm 1.
- **Description**: In the 1-indexed convention of Section 2 and Algorithm 1, node layers are $\mathcal{U}_1, \dots, \mathcal{U}_{n+1}$ and variable $x_i$ corresponds to arc layer $\mathcal{A}_i$ and domain partition $L_i$, so outgoing transitions from $\mathcal{U}_k$ to $\mathcal{U}_{k+1}$ iterate over $j \in L_k$. In Remark 1, when the number of nodes reaches width limit $W$ at node layer $k$ ($\mathcal{U}_k$), the printed sentence states that setting $|L_{k+1}| = 1$ guarantees that the number of nodes at layer $k + 1$ ($\mathcal{U}_{k+1}$) will not exceed $W$. Literally, $|L_{k+1}| = 1$ constrains transitions from $\mathcal{U}_{k+1}$ to $\mathcal{U}_{k+2}$, leaving $|\mathcal{U}_{k+1}|$ unconstrained by $|L_{k+1}|$.
- **Lean counterexample**: In `Papers/arxiv_2505_03899/RelaxedDD.lean`, `Papers.arxiv_2505_03899.algDD_layerWidth_succ_not_le_of_next_card_one` constructs a valid 3-dimensional $\ell_1$ partition on $[-7, 8]^3$ (matching Figure 1 on the first two coordinates and using the single interval $[-7, 8]$ on coordinate $3$) such that layer `1` (the second 1-indexed node layer) reaches width `3` and the next coordinate partition `L 2` has cardinality `1`, while layer `2` (the third node layer) still expands to width `6 > 3`.
- **Amended formalization**: `Papers.arxiv_2505_03899.algDD_layerWidth_succ_le_of_card_one` and `Papers.arxiv_2505_03899.algDD_layerWidth_succ_le_of_le` in `Papers/arxiv_2505_03899/AlgorithmDD.lean` show that setting $|L_k| = 1$ (0-indexed `Fintype.card (L k) = 1`) guarantees `layerWidth ⟨k.1 + 1, _⟩ ≤ layerWidth k.castSucc ≤ W`.

## Source & Attribution

- **Title**: *A Graphical Global Optimization Framework for Parameter Estimation of Statistical Models with Nonconvex Regularization Functions*
- **Author(s)**: Danial Davarnia, Mohammadreza Kiaghadi
- **Copyright**: Copyright © 2025 Danial Davarnia, Mohammadreza Kiaghadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03899 (`arXiv:2505.03899v1`); Proceedings of The 28th International Conference on Artificial Intelligence and Statistics (AISTATS), 2025, PMLR 258:3484-3492
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All formalizable theoretical definitions, algorithms, propositions, and concrete examples in the compiled paper (`arXiv:2505.03899v1`, including the compiled Supplementary Materials) are formalized inside `namespace Papers.arxiv_2505_03899` under standard Lean axioms:

- **Scale functions & statistical regularizers (Section 3, Equation (3) in Section 6)**: Univariate and separable multivariate scale functions (`IsUnivariateScale`, `IsScaleFamily`, `IsScaleFunction`), integral SCAD and MCP penalties and their Fundamental Theorem of Calculus equivalences to piecewise-quadratic forms (`Proposition 1`), $\ell_p$ ($p > 0$) and $\ell_0$ norm-bounding scale reformulations (`Proposition 2`), lower semicontinuity results, and the SCAD-penalized regression objective (`Equation (3)`).
- **Layered decision diagrams (Section 2)**: Finite layered decision diagrams (`DecisionDiagram`), node/arc layer partitions, incident arc sets $\delta^+(u)$ and $\delta^-(u)$, diagram width, root-to-terminal paths (`RTPath`), encoded solution sets $\mathrm{Sol}(\mathcal{D})$ (`solSet`), network flow double-counting identities, and hyper-rectangle corner convex hulls.
- **DD-based convexification (Section 4.1)**: The top-down decision diagram relaxation (`Algorithm 1` / `algDD`), convex-hull containment $\mathrm{conv}(\mathcal{F}) \subseteq \mathrm{conv}(\mathrm{Sol}(\mathcal{D}))$ (`Proposition 3`), singleton-partition width bounds and state-underestimating node-merging relaxations (`Remark 1`, across `AlgorithmDD.lean` and `RelaxedDD.lean`), and the 3-dimensional $\ell_1$ witness of `Figure 1`.
- **Outer approximation & cut separation (Section 4.2)**: Unit-flow polytope projection characterization $\mathrm{proj}_x \mathcal{G}(\mathcal{D}) = \mathrm{conv}(\mathrm{Sol}(\mathcal{D}))$ (`Proposition 4`), projection-cone linear programming separation duality (`Proposition 5`), the subgradient separation algorithm and valid separating cut certificate (`Algorithm 2`), and explicit separation witnesses.
- **Spatial branch-and-cut convergence (Section 5)**: Single-interval decision diagrams (`singleIntervalDD`), monotonicity under box refinement (`Proposition 6`), Hausdorff convergence to $\{\tilde{x}\}$ when $\eta(\tilde{x}) \le \beta$ and finite-step emptiness when $\eta(\tilde{x}) > \beta$ under lower semicontinuity (`Proposition 7`), and concrete 2D convergence/pruning witnesses.

Section 6 Tables 1 and 2 report empirical Julia/JuMP/CPLEX benchmark timings on external UCI and Kaggle datasets and are not mathematical claims; the mathematical regression objective `(3)` and parameter regimes $(\lambda, \gamma) = (1, 3)$ are formalized in `ScaleFunction.lean`.

## Module Mapping

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 (`sec: Background on DDs`) | `DecisionDiagram.lean` | `DecisionDiagram`, `RTPath`, `solSet`, `width`, `boxCorners`, `convexHull_boxCorners_eq_boxSet` |
| Section 3 (`def:scale`, `prop:scad`, `prop:norm scale`), Section 6 (`eq:regression`) | `ScaleFunction.lean` | `IsUnivariateScale`, `scaleEval`, `IsScaleFamily`, `IsScaleFunction`, `scadIntegralComponent`, `mcpIntegralComponent`, `lpScaleComponent`, `l0ScaleComponent`, `scadRegressionObj` |
| Section 4.1 (`alg: DD`, `prop:convex hull`, `rem:relaxed DD`) | `AlgorithmDD.lean` | `feasibleSet`, `stateStep`, `algDD`, `prop_convexHull`, `StateBoundDD`, `algDD_layerWidth_succ_le_of_le` |
| Section 4.1 (`rem:relaxed DD`, `fig:alg1`) | `RelaxedDD.lean` | `MergedNode`, `StateBoundDD.mergeNodes`, `figAlg1DD`, `algDD_layerWidth_succ_not_le_of_next_card_one` |
| Section 4.2 (`prop:Behle`, `prop:separation`, `alg:subgradient`) | `OuterApproximation.lean` | `DecisionDiagram.flowPolytopeProj`, `prop_behle`, `DecisionDiagram.IsProjConeRay`, `prop_separation_iff`, `prop_separation_ray`, `subgradientRun`, `subgradientRun_valid_separating_cut` |
| Section 5 (`prop:spatial BB`, `prop:convergence`) | `SpatialBranchAndCut.lean` | `singleIntervalDD`, `totalStateStep`, `prop_spatialBB`, `prop_convergence_mem`, `prop_convergence_notMem`, `prop_convergence` |
