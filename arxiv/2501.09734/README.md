# Random Subspace Cubic-Regularization Methods, with Applications to Low-Rank Functions (`arXiv:2501.09734v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five mathematical discrepancies identified in the compiled text of `arXiv:2501.09734v1` (*Random Subspace Cubic-Regularization Methods, with Applications to Low-Rank Functions*, Coralia Cartis, Zhen Shao, Edward Tansley), together with compiling Lean 4 counterexamples and amended statements in `Papers/arxiv_2501_09734/`.

1. **Printed iteration-count threshold in Theorem 4.1, Corollary 4.1, Theorem 5.1, and Theorem 5.2 (`main.tex:718`, `main.tex:800`, `main.tex:871`, `main.tex:973`)**
   - **Location**: Theorem 4.1 (`main.tex:695-726`), Corollary 4.1 (`main.tex:777-808`), Theorem 5.1 (`main.tex:848-879`), and Theorem 5.2 (`main.tex:951-981`).
   - **Note**: The additive step-size term inside the `N` lower bound is printed as `(4 C_l (\log 16 + r + 1)) / (1 + c)` rather than `\tau_\alpha / (1 + c)` (as required by Theorem 2.1). Because `4 C_l (\log 16 + r + 1)` does not depend on `\gamma_1`, choosing `\gamma_1` sufficiently close to `1` makes `\tau_\alpha` arbitrarily larger than the printed threshold, leaving all iterations `k \le N` with `\alpha_k > \alpha_{\mathrm{low}}` and unsuccessful. In addition, in Theorems 5.1 and 5.2, burn-in or rank-increasing iterations before the sketch dimension meets the embedding threshold can shift the step-size exponent, so the additive `+ (4 C_l (\log 16 + r + 1) - 1)` / `+ (r + 1)` term outside `g(\delta_1)[\cdots]` does not account for step-size drift during those iterations.
   - **Counterexample**: `Papers.arxiv_2501_09734.exists_counterexample_firstOrder_printed_N_bound` (`FirstOrderAndLowRank.lean`) proves that for every `C_l > 0`, there exist a scaled-Gaussian R-ARC execution (`\kappa_T = 0`), a low-rank `C^2` objective `f(y) = -\sin(2 y_0)` (`d = r = 1`, `L_H = 8`, `f^* = -1`), and an iteration count `N` satisfying all printed hypotheses (including the printed `N` bound) for which `\mathbb{P}(\min_{k \le N} \|\nabla f(x_{k+1})\|_2 \le 1) = 0 < 1 - e^{-7 \delta_1^2 N / 16}`.
   - **Formalization**: `measureReal_rarc_firstOrder_convergence` and `measureReal_rarc_lowRank_firstOrder_convergence` (`FirstOrderAndLowRank.lean`) use `\tau_\alpha / (1 + c)` (with `4 C_l (\log 16 + r + 1) \le l`). `measureReal_rarcd_linear_firstOrder_convergence` and `measureReal_rarcd_adaptive_firstOrder_convergence` (`DynamicSketch.lean`) use `(\tau_\alpha + c B) / (1 + c)` inside `g(1/8, \delta_1)[\cdots]` with `B = \lceil 4 C_l (\log 16 + r + 1) \rceil - 1` and `B = r + 1`, respectively, yielding the stronger probability bound `1 - e^{-7 \delta_1^2 N / 16}`.

2. **Non-monotonicity of the second-order decrease function `h(\epsilon_H, \alpha_k)` when `\kappa_S > 0` (`main.tex:1119-1125`, `main.tex:1437-1448`)**
   - **Location**: Lemma 6.3 (Section 6.1, `main.tex:1119-1125`) and Lemma 6.11 (Section 6.2, `main.tex:1437-1448`).
   - **Note**: Both lemmas assert that `h(\epsilon_H, \alpha_k) = \frac{\theta \epsilon_H^3}{3 \alpha_k} [2 S_{\max}^2 / \alpha_k + \kappa_S]^{-3}` (respectively multiplied by `m(\epsilon_S, r, l, \kappa_H)^3`) satisfies Assumption 3, which requires `h` to be non-decreasing in its second argument. Because `\alpha_k^2 / (2 S_{\max}^2 + \kappa_S \alpha_k)^3` attains a maximum at `\alpha_k = 4 S_{\max}^2 / \kappa_S` and strictly decreases thereafter, `h` is not globally non-decreasing in `\alpha_k` whenever `\kappa_S > 0`.
   - **Counterexample**: `Papers.arxiv_2501_09734.exists_counterexample_secondOrderDecreaseFn_not_monotone` and `Papers.arxiv_2501_09734.exists_counterexample_fullSpaceSecondOrderDecreaseFn_not_monotone` (`SecondOrderSubspace.lean`) show that for every `\theta, S_{\max}, \kappa_S, \epsilon_H > 0` (and `m > 0`), `h(\epsilon_H, 8 S_{\max}^2 / \kappa_S) < h(\epsilon_H, 4 S_{\max}^2 / \kappa_S)`.
   - **Formalization**: `subspaceSecondOrderCappedDecreaseFn` and `fullSpaceSecondOrderCappedDecreaseFn` (`SecondOrderAndSketchDefs.lean`) define `\min(h(\epsilon_H, \min(\alpha, \alpha_{\max})), h(\epsilon_H, \alpha_{\max}))`, which satisfies Assumption 3 for all `\kappa_S \ge 0` (`SecondOrderSubspace.lean`, `SecondOrderFullSpace.lean`) and coincides with the uncapped formula on `(0, \alpha_{\max}]` whenever `\kappa_S \alpha_{\max} \le 4 S_{\max}^2` (including `\kappa_S = 0`).

3. **Transpose placement in the probability display of Theorem 6.1 (`main.tex:1182`)**
   - **Location**: Theorem 6.1 (Section 6.1, `main.tex:1152-1186`, display at `main.tex:1182`).
   - **Note**: The final probability display prints `\lambda_{\min}(S_k^T \nabla^2 f(x_k) S_k) \ge -\epsilon_H` instead of `\lambda_{\min}(S_k \nabla^2 f(x_k) S_k^T) \ge -\epsilon_H` (from the Section 6.1 subspace criticality criterion, `main.tex:1004`). For `l \ne d` the product `S_k^T \nabla^2 f(x_k) S_k` is not dimensionally conformable, and even when `l = d` the two matrices need not share the same minimum eigenvalue.
   - **Counterexample**: `Papers.arxiv_2501_09734.exists_counterexample_subspace_transpose_typo` (`SecondOrderSubspace.lean`) exhibits `2 \times 2` matrices `H = \mathrm{diag}(-1, 0)` and `S = [[0, 0], [1, 0]]` (`\|S\|_2 = 1`) with `\lambda_{\min}(S H S^T) = -1 < -1/2` while `\lambda_{\min}(S^T H S) = 0 \ge -1/2`.
   - **Formalization**: `measureReal_rarc_subspaceSecondOrder_convergence` (`SecondOrderSubspace.lean`) uses `\lambda_{\min}(S_k \nabla^2 f(x_k) S_k^T) \ge -\epsilon_H`.

4. **Omitted complement in the failure-probability formula of Lemma 6.8 (`main.tex:1338-1340`)**
   - **Location**: Lemma 6.8 (Section 6.2, `main.tex:1335-1344`), referenced by Theorem 6.2 (`main.tex:1498`).
   - **Note**: The union-bound expression prints `\delta_S = (0.9999)^{r-1}(1 - 2 e^{-l \epsilon_S^2 / C}) + \delta_S^{(2)}`, omitting `1 -` around the first term (which is the success lower bound from Lemma 6.7, not its failure probability).
   - **Counterexample**: `Papers.arxiv_2501_09734.exists_counterexample_fullSpace_deltaS_typo` (`SecondOrderFullSpace.lean`) proves that for every `C \ge 1`, the printed expression is strictly negative at `(r, l, \epsilon_S, \delta_S^{(2)}) = (1, 1, 1/100, 1/16)` (forcing `1 - \delta_S > 1`, impossible for any probability measure) and exceeds `1` at `(1, l, 1/2, 1/16)` for large `l`.
   - **Formalization**: `IsRARCSecondOrderExecution.satisfiesTrueProbAssumption_fullSpace` and `measureReal_rarc_fullSpaceSecondOrder_convergence` (`SecondOrderFullSpace.lean`) use `\delta_S = (1 - (9999/10000)^{r-1}(1 - 2 e^{-l \epsilon_S^2 / C})) + \delta_S^{(2)}`.

5. **Unconditional all-iteration gradient lower bound in Appendix B Definition B.1 and Theorem B.1 (`main.tex:1775-1785`, `main.tex:1889-1902`)**
   - **Location**: Definition B.1 (Appendix B, `main.tex:1775-1785`) and Theorem B.1 (`main.tex:1889-1902`).
   - **Note**: Definition B.1 includes `\|S_k \nabla f(x_k)\|_2^2 \ge (1 - \epsilon_S) \epsilon^2` unconditionally at every iteration `k`, and Theorem B.1 assumes Assumption 1 holds for all `k \in \mathbb{N}` with `\delta_S < c / (c + 1)^2` on an objective bounded below by `f^*`. Because every true successful iteration forces a fixed positive decrease `h(\epsilon, \alpha_k) > 0` regardless of whether criticality has already been reached, these hypotheses are jointly unsatisfiable.
   - **Counterexample**: `Papers.arxiv_2501_09734.not_satisfiesTrueProbAssumption_sparseHessian` (`SparseHessian.lean`) proves `False` from the joint hypotheses of Theorem B.1 with unconditional all-iteration `IsSparseHessianTrueIter`.
   - **Formalization**: `IsSparseHessianTrueIterBeforeCrit` (`SecondOrderAndSketchDefs.lean`) restricts `\|S_k \nabla f(x_k)\|_2^2 \ge (1 - \epsilon_S) \epsilon^2` to pre-critical iterates (`\epsilon < \|\nabla f(x_k)\|_2`), giving the non-vacuous theorem `measureReal_rarc_sparseHessianBeforeCrit_convergence` with concrete moving witness `exists_nontrivial_sparseHessianBeforeCrit_witness` (`SparseHessian.lean`).

## Source & Attribution

- **Title**: *Random Subspace Cubic-Regularization Methods, with Applications to Low-Rank Functions*
- **Author(s)**: Coralia Cartis, Zhen Shao, Edward Tansley
- **Copyright**: Copyright © 2025 Coralia Cartis, Zhen Shao, Edward Tansley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09734 (`arXiv:2501.09734v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder contains a Lean 4 formalization of the mathematical theory in `arXiv:2501.09734v1` — all definitions, lemmas, propositions, theorems, and corollaries across Sections 1–6 and Appendices A–B — proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. All declarations live inside `namespace Papers.arxiv_2501_09734` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `Matrix`, `Matrix.Norms.L2Operator`, `Matrix.scaledGaussianMatrixMeasure`, `TauCeti.HasLipschitzHessian`, `Matrix.IsHermitian.eigenvaluesInc`, `ProbabilityTheory.haarOrthogonalMeasure`).

Empirical benchmark experiments and CUTEst numerical plots (Section 7, Appendix C, and Appendix D) are non-theorem experimental evaluations and are outside the scope of formal mathematical proof. Several source discrepancies identified during formalization (each accompanied by a compiling counterexample and adjusted formulation) are documented in `## Formalization Notes`.

## Module Map

| Module | Source sections | Main results |
|:--- |:--- |:--- |
| `Papers/arxiv_2501_09734/Defs.lean` | §§1–4 | Subspace embeddings, scaled Gaussian matrices, low-rank functions, generic framework (Algorithm 1, Assumptions 1–4), R-ARC (Algorithm 2), first-order true iterations and decrease function. |
| `Papers/arxiv_2501_09734/SecondOrderAndSketchDefs.lean` | §§5–6, Apps. A–B | Dynamic R-ARC-D (Algorithm 3), adaptive rank update, `minSymmEigenvalue`, subspace/full-space second-order criticality, alternative sketching ensembles, sparse-Hessian true iterations. |
| `Papers/arxiv_2501_09734/GenericFramework.lean` | §2 | Step-size threshold (Lemma 2.1), piecewise-linear Lyapunov potential and sequential-Chernoff complexity bound (Theorem 2.1, Remark 2.1), plus burn-in and predictable-exception extensions. |
| `Papers/arxiv_2501_09734/GaussianSketching.lean` | §§1, 4.2, 5.1, 6.2 | JL lemma (Lemma 1.1), Gaussian operator-norm tail (Lemma 4.3), one-sided subspace embedding (Lemma 4.4, `C_l = 144`), orthogonal invariance (Lemma 5.1), polynomial zero locus (Lemma 5.2), almost-sure rank preservation (Lemma 5.3), and second-order column concentration / orthogonality (Lemmas 6.5–6.7, Corollary 6.1). |
| `Papers/arxiv_2501_09734/ModelCalculus.lean` | §§4.1–4.4, 6.1, App. B | Exact gradient/Hessian calculus for the cubic model, Lemmas 4.1, 4.2, 4.6, 4.7, 4.8, 6.2, and B.1, and low-rank function characterization and Hessian rank bound (Lemmas 4.9 and 4.10). |
| `Papers/arxiv_2501_09734/FirstOrderAndLowRank.lean` | §§4.2–4.4 | First-order Assumption 1 (Lemma 4.5), `O(ε^{-3/2})` first-order complexity (Theorem 4.1), low-rank specialization (Corollary 4.1), counterexample to the printed `N` bound, and joint non-vacuity witness. |
| `Papers/arxiv_2501_09734/DynamicSketch.lean` | §5 | Dynamic R-ARC-D linear sketch increase (Theorem 5.1), almost-sure rank-increase lemma (Lemma 5.4), adaptive sketch-size convergence (Theorem 5.2), and joint non-vacuity witness. |
| `Papers/arxiv_2501_09734/SecondOrderSubspace.lean` | §6.1 | Subspace second-order convergence (`O(ε_H^{-3})`, Theorem 6.1), monotonicity repair via `subspaceSecondOrderCappedDecreaseFn`, and counterexamples for `κ_S > 0` non-monotonicity and the transpose typo. |
| `Papers/arxiv_2501_09734/SecondOrderFullSpace.lean` | §6.2 | Spectral rank-`r` decomposition, full-space second-order Assumption 1 (Lemma 6.8), sketched negative curvature (Lemma 6.10), full-space convergence (Theorem 6.2) and low-rank specialization, counterexample to the omitted complement in `δ_S`, and joint non-vacuity witness. |
| `Papers/arxiv_2501_09734/AlternativeSketches.lean` | App. A | Structural, norm, orthogonality, and probability-law existence theorems for `s`-hashing, `s`-hashing variant, scaled sampling, SRHT, HRHT, Haar orthogonal, and scaled Haar ensembles. |
| `Papers/arxiv_2501_09734/SparseHessian.lean` | App. B | Sparse-Hessian decrease lemma (Lemma B.2), Theorem B.1, Remark B.1 (positive-probability zero sketching for row-sparse Hessians), vacuity proof for unconditional all-iteration Assumption 1, and non-vacuous pre-criticality repair with explicit moving witness. |
| `Papers/arxiv_2501_09734.lean` | Entrypoint | Public umbrella importing all eleven submodules. |
