# Convergence of Gradient-Based Training for Linear Graph Neural Networks (`arXiv:2501.14440v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Convergence of gradient based training for linear Graph Neural Networks* by Dhiraj Patel, Anton Savostianov, and Michael T. Schaub (`arXiv:2501.14440v1`).

## Source & Attribution

- **Title**: *Convergence of gradient based training for linear Graph Neural Networks*
- **Author(s)**: Dhiraj Patel, Anton Savostianov, Michael T. Schaub
- **Copyright**: Copyright © 2025 Dhiraj Patel, Anton Savostianov, Michael T. Schaub (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14440 (`arXiv:2501.14440v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper analyzes continuous-time gradient flow and discrete-time gradient descent training of deep linear Graph Neural Networks (GNNs) for semi-supervised node regression under mean-squared loss:

1. **Linear GNNs and Matrix Preliminaries (Section 2)**: Defines graph shift operators $S$ sharing the off-diagonal sparsity pattern of a simple graph $G = (V, E)$, deep linear GNN message passing $f(X, \bm{W}) = W_{H+1} X_H$ with $X_\ell = W_\ell X_{\ell-1} S$, the semi-supervised mean-squared loss $\mathcal{L}(\bm{W}) = \frac{1}{m} \|f(X, \bm{W})_{*\mathcal{I}} - Y\|_F^2$ ($m = \bar{n} d_y$), Kronecker least-squares identities, full-rank perturbation and product singular-value bounds, and smallest nonzero singular-value coercivity.
2. **Gradient Flow Convergence (Section 3)**: Proves exponential convergence of continuous-time gradient flow $\dot{W}_\ell = -\partial \mathcal{L} / \partial W_\ell$ to a global minimizer via Chatterjee's local Polyak–Łojasiewicz ball-trapping theorem, depending on the smallest nonzero singular value $\sigma_{\mathrm{small}}((X S^H)_{*\mathcal{I}})$ (allowing rank-deficient feature-shift matrices) and the initial singular-value product $\beta$.
3. **Minimum-Energy Optimization and Balanced Flows (Section 4)**: Characterizes the unique minimum-Frobenius-norm least-squares solution $Y (X S^H)_{*\mathcal{I}}^\dagger$, proves that balanced factorizations ($W_\ell W_\ell^\top = W_{\ell+1}^\top W_{\ell+1}$) globally minimize total weight energy $\sum_{\ell=1}^{H+1} \|W_\ell\|_F^2$, proves conservation of balancedness and input-subspace alignment along gradient flow, refutes and sharply repairs three minor typos in Theorem 4.4 / Eq. (4.4) and line 680 (`BalancedFlowCounterexamples.lean`), and proves exponential convergence of balanced gradient flow to the minimum-energy pseudoinverse factorization.
4. **Discrete-Time Gradient Descent (Section 5)**: Proves geometric convergence and logarithmic iteration complexity $O(\log(1/\varepsilon))$ for fixed-stepsize gradient descent.

*(Section 6 reports numerical experiments on synthetic random graph models and CDC climate data and contains no formal theorem statements.)*

## Module Structure

- [`Papers/arxiv_2501_14440/Defs.lean`](Papers/arxiv_2501_14440/Defs.lean): Core definitions (`IsGraphShiftOperator`, `Weights`, `layerRep`, `linearGNN`, `weightProduct`, `IsNonIncreasingHidden`, `IsFullRank`, `minSingularValue`, `smallestPosSingularValue`, `matrixMoorePenrose`, `colSpaceProj`, `trainingLoss`, `optimalTrainingLoss`, `relativeLoss`, `partialGradLoss`, `IsGradientFlow`, `gradDescentIter`, `IsBalanced`, `weightEnergy`, `IsMinEnergyFactorization`).
- [`Papers/arxiv_2501_14440/MatrixPreliminaries.lean`](Papers/arxiv_2501_14440/MatrixPreliminaries.lean): Example 2.2 (`optimalTrainingLoss_eq_colSpaceProj`), Lemmas 2.3–2.5, $C^\infty$ smoothness (`contDiff_lossOnWeightVec`), and explicit partial-gradient formulas (`partialGradLoss_eq`, `norm_partialGradLoss_first_sq_ge`).
- [`Papers/arxiv_2501_14440/GradientFlow.lean`](Papers/arxiv_2501_14440/GradientFlow.lean): Theorem 3.2 (`chatterjee_localPL_gradientFlow`), Theorem 3.1 (`gradientFlow_convergence`, `gradientFlow_convergence_of_zero_first_layer`), Remark 3.3 (`diagonal_init_convergence`), and Remark 3.4 witness (`gradientFlow_rankDeficient_shift_witness`).
- [`Papers/arxiv_2501_14440/EnergyOptimization.lean`](Papers/arxiv_2501_14440/EnergyOptimization.lean): Minimum-norm least-squares pseudoinverse uniqueness (`linearLeastSquares_minFrobNorm_unique`), Eq. (4.1) (`isMinEnergyFactorization_implies_weightProduct_eq`), Remark 4.3 (`isBalanced_singularValue_eq`), and Theorem 4.2 (`isMinEnergyFactorization_of_isBalanced`).
- [`Papers/arxiv_2501_14440/BalancedFlowInvariants.lean`](Papers/arxiv_2501_14440/BalancedFlowInvariants.lean): Conservation of balancedness (`isBalanced_of_isGradientFlow`) and column-space alignment (`firstWeight_mul_one_sub_colSpaceProj_eq_zero_of_isGradientFlow`), SVD Condition-2 equivalence (`firstWeight_mul_one_sub_colSpaceProj_eq_zero_iff_leftSingular`), and limit pseudoinverse characterization (`weightProduct_eq_mul_matrixMoorePenrose_of_relLoss_zero`).
- [`Papers/arxiv_2501_14440/BalancedFlow.lean`](Papers/arxiv_2501_14440/BalancedFlow.lean): Balanced local PŁ inequality (`localPL_balanced_relativeLoss_on_closedBall`), repaired Theorem 4.4 (`balanced_gradientFlow_convergence`, `balanced_gradientFlow_convergence_of_leftSingularMatrix`), and repaired line 680 bound (`balanced_init_singularValue_le_pseudoinverse`).
- [`Papers/arxiv_2501_14440/BalancedFlowCounterexamples.lean`](Papers/arxiv_2501_14440/BalancedFlowCounterexamples.lean): Counterexamples to un-repaired Eq. (4.4) (`printed_eq_bal_init_cond_exponent_counterexample`, `printed_eq_bal_init_cond_dim_counterexample`) and line 680 (`printed_line680_pseudoinverse_counterexample`), plus non-vacuity witness (`balanced_gradientFlow_convergence_witness`).
- [`Papers/arxiv_2501_14440/GradientDescent.lean`](Papers/arxiv_2501_14440/GradientDescent.lean): Theorem 5.1 (`gradDescent_convergence`, `gradDescent_convergence_of_zero_first_layer`), Remark 5.2 (`relativeLoss_lt_of_log_lt`, `gradDescent_iter_complexity`), and non-vacuity witness (`gradDescent_convergence_witness`).
- Supporting general optimization module: [`PaperLib/Optimization/FirstOrder/LocalPLBall.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/LocalPLBall.lean).

## Source-to-Lean Correspondence

| Paper Item (`A07_paper1.tex`) | Lean Declaration (`Papers.arxiv_2501_14440.*`) |
| :--- | :--- |
| Graph shift operator & examples (Sec. 2.1, lines 175–208) | `IsGraphShiftOperator`, `selfLoopAdjMatrix`, `rowNormSelfLoopShift`, `colNormSelfLoopShift`, `symNormSelfLoopShift` |
| Definition 2.1, Eq. (2.1) (Linear GNN) | `Weights`, `layerRep`, `linearGNN`, `weightProduct` |
| Eq. (2.2) (Semi-supervised training loss) | `trainingLoss`, `optimalTrainingLoss`, `relativeLoss` |
| Example 2.2, Eq. (2.3) (Kronecker least squares) | `matrixFrobNorm_linearGNN_sub_eq_kronecker`, `optimalTrainingLoss_eq_colSpaceProj` |
| Lemma 2.3 | `isFullRank_of_matrixFrobNorm_sub_lt`, `minSingularValue_add_ge` |
| Lemma 2.4 | `minSingularValue_mul_ge`, `isFullRank_mul` |
| Lemma 2.5 | `smallestPosSingularValue_colSpaceProj_mul_le`, `smallestPosSingularValue_mul_matrixFrobNorm_colSpaceProj_le` |
| Theorem 3.2 | `chatterjee_localPL_gradientFlow`, `chatterjee_localPL_gradientFlow_on_weights` |
| Theorem 3.1 | `gradientFlow_convergence`, `gradientFlow_convergence_of_zero_first_layer` |
| Remark 3.3 | `diagonalInitWeights`, `diagonal_init_convergence` |
| Remark 3.4 (Rank-deficient data/shift) | `smallestPosSingularValue_pos_iff`, `gradientFlow_rankDeficient_shift_witness` |
| Eq. (4.1) | `linearLeastSquares_minFrobNorm_unique`, `isMinEnergyFactorization_implies_weightProduct_eq` |
| Eq. (4.2) (Minimum-energy weight optimization) | `weightEnergy`, `IsMinEnergyFactorization` |
| Definition 4.1 (Balanced weight collection) | `IsBalanced` |
| Theorem 4.2 & Remark 4.3 | `isMinEnergyFactorization_of_isBalanced`, `isBalanced_singularValue_eq` |
| Theorem 4.4 (Condition 3 / Eq. (4.4) repaired) | `balanced_gradientFlow_convergence`, `balanced_gradientFlow_convergence_of_leftSingularMatrix`, `balanced_gradientFlow_convergence_witness` |
| Line 680 singular-value bound (repaired) | `balanced_init_singularValue_le_pseudoinverse` |
| Theorem 5.1 | `gradDescent_convergence`, `gradDescent_convergence_of_zero_first_layer`, `gradDescent_convergence_witness` |
| Remark 5.2 (Iteration complexity) | `relativeLoss_lt_of_log_lt`, `gradDescent_iter_complexity` |

## Formalization Notes

Three minor typographical discrepancies in Section 4 of `A07_paper1.tex` (`arXiv:2501.14440v1`) were identified during formalization, verified via explicit compiling counterexamples on genuine linear GNN carriers under all standing and local hypotheses in `BalancedFlowCounterexamples.lean`, and sharply repaired in `BalancedFlow.lean`:

1. **Eq. (4.4) in Theorem 4.4, Condition 3: Exponent $2H$ vs. $2H + 2$ (`A07_paper1.tex:619`, `arXiv:2501.14440v1`):**
   The printed inequality writes $L(\bm{W}(0)) \le \frac{1}{4^{H+1} m} \sigma_{\underline{k}}^{2H}(W_1(0)) \sigma_{\mathrm{small}}^2((X S^H)_{*\mathcal{I}})$. Combining the balanced local PŁ constant $\alpha = \frac{4}{4^H m} \sigma_{\underline{k}}^{2H}(W_1(0)) \sigma_{\mathrm{small}}^2((X S^H)_{*\mathcal{I}})$ with the ball-trapping factor $r^2 / 4 = \sigma_{\underline{k}}^2(W_1(0)) / 16$ raises the exponent of $\sigma_{\underline{k}}(W_1(0))$ from $2H$ to $2H + 2$.
   - *Counterexample*: `Papers.arxiv_2501_14440.printed_eq_bal_init_cond_exponent_counterexample` (on a connected 2-node graph with $S = I + A$, $H = 1$, $d = (1, 1, 1)$, $X = [100, 0]$, $\mathcal{I} = \{0\}$, $Y = [-1]$, $W_1(0) = W_2(0) = [1/10]$, all hypotheses of Theorem 4.4 hold with exponent $2H = 2$, yet the unique gradient flow converges to the saddle point $0$ with excess loss $1 > 0$).
   - *Sharp repair*: `Papers.arxiv_2501_14440.balanced_gradientFlow_convergence` and `Papers.arxiv_2501_14440.balanced_gradientFlow_convergence_of_leftSingularMatrix` use exponent $2H + 2$.

2. **Theorem 4.4, Condition 3: Normalization factor $m = \bar{n} d_x$ vs. $m = \bar{n} d_y$ (`A07_paper1.tex:621`, `arXiv:2501.14440v1`):**
   Line 621 writes $m = \bar{n} d_x$, whereas the training loss and gradient flow throughout the paper (`A07_paper1.tex:216, 380, 628`) use $m = \bar{n} d_y$.
   - *Counterexample*: `Papers.arxiv_2501_14440.printed_eq_bal_init_cond_dim_counterexample` (with $H = 1$, $d_x = 1$, $d_1 = d_y = 64$, $\bar{n} = 1$, all hypotheses of Theorem 4.4 hold with the repaired exponent $2H + 2 = 4$ and $m_{\mathrm{printed}} = \bar{n} d_x = 1$, yet the unique gradient flow converges to $0$ with excess loss $1/64 > 0$).
   - *Sharp repair*: `Papers.arxiv_2501_14440.balanced_gradientFlow_convergence` uses $m = \bar{n} d_y$ consistently.

3. **Section 4: Omitted Moore–Penrose pseudoinverse $\dagger$ in singular-value bound (`A07_paper1.tex:680`, `arXiv:2501.14440v1`):**
   Line 680 prints $\sigma_{\underline{k}}(W_\ell(0)) \le 2\,\sigma_{\underline{k}}^{\frac{1}{H+1}}(Y (X S^H)_{*\mathcal{I}})$, omitting the pseudoinverse $\dagger$ on $(X S^H)_{*\mathcal{I}}$ (which is needed both for dimensional compatibility when $\bar{n} \neq d_x$ and for the limit product $Y (X S^H)_{*\mathcal{I}}^\dagger$).
   - *Counterexample*: `Papers.arxiv_2501_14440.printed_line680_pseudoinverse_counterexample` ($H = 1$, $d = (1, 1, 1)$, $(XS)_{*\mathcal{I}} = [1/16]$, $Y = [1]$, $W_1(0) = W_2(0) = [4]$ satisfies repaired Theorem 4.4 with $L(\bm{W}(0)) = 0$, yet $\sigma_1(W_1(0)) = 4 > 1/2 = 2\,\sigma_1(Y (XS)_{*\mathcal{I}})^{1/2}$).
   - *Sharp repair*: `Papers.arxiv_2501_14440.balanced_init_singularValue_le_pseudoinverse` restores $\dagger$ to prove $\sigma_{\underline{k}}(W_\ell(0)) \le 2\,\sigma_{\underline{k}}^{\frac{1}{H+1}}(Y (X S^H)_{*\mathcal{I}}^\dagger)$.
