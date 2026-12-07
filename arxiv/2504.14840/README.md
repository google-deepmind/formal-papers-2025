# Formalization of `arXiv:2504.14840v1` — *Spectral Properties of the Gramian of Finite Ultrametric Spaces*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Positivity Hypothesis $p > 0$ for the Minimum-Eigenvalue Eigenspace (`main.tex`, Section 5, Theorem 5.2 & Corollary 5.3, lines 273–296; Section 6, lines 311–313)

- **Compiled source location (`arXiv:2504.14840v1`)**:
  - `main.tex`, Section 5: Theorem 5.2 (lines 273–275) and Corollary 5.3 (lines 294–296).
  - `main.tex`, Section 6 (lines 311–313).
- **Mathematical note**:
  In Section 4 (`main.tex`, line 181), the function $\gamma(p)$ is introduced under the assumption $p > 0$, and Corollary 4.6 (line 237) states $\lambda_{\min}(G_p) = \alpha_1^p / 2$ for $p > 0$. In Section 5, Theorem 5.2 and Corollary 5.3 do not restate an explicit condition on $p$, although the proof of Theorem 5.2 invokes Theorem 4.3, which relies on the strict inequalities $\alpha_1^p < \dots < \alpha_\ell^p$ for $p > 0$, and both Section 5 results fail at $p = 0$ in general. In Section 6 (lines 311–313), for the seven-point ultrametric space $X = \{x_0, \dots, x_6\}$ with distance matrix $D$ having $\alpha_1 = 1$ and four distinct nonzero distances $\{1, 2, 3, 4\}$, the text observes that $\lambda_{\min}(G_p) = 1/2$ for all $p \ge 0$ and then states that $\{e_2 - e_1, e_4 - e_3, e_6 - e_5\}$ is a basis for the eigenspace $E$ of $G_p$ corresponding to $1/2$.

  Under Footnote 1's convention $0^0 = 0$ (`main.tex`, line 56), the minimum-eigenvalue formula $\lambda_{\min}(G_p) = \alpha_1^p / 2$ does continue to hold at $p = 0$ for every nondegenerate finite ultrametric space (`Papers.arxiv_2504_14840.minEigenvalue_gramian_eq_of_nonneg` and `Papers.arxiv_2504_14840.minEigenvalue_gramian_robertsonLabelling`), since $G_0 = \frac{1}{2}(I_n + J_n)$ has minimum eigenvalue $1/2 = \alpha_1^0 / 2$ whenever $n \ge 2$. However, at $p = 0$ all nonzero distances collapse to $d_X(x_i, x_j)^0 = 1$, so the eigenspace of $G_0$ for eigenvalue $1/2$ is the $(n - 1)$-dimensional zero-sum hyperplane $\{\eta \in \mathbb{R}^n : \sum_{i=1}^n \eta_i = 0\}$ rather than $\pi(F)$. On the seven-point nondegenerate ultrametric space of Section 6 ($n = 6$, $r = 3$ coteries of size $2$, $x_0 \in X_0$), at $p = 0$ the eigenspace of $G_0$ for $1/2$ has dimension $5$ rather than $3$, and contains $\eta = (1, 0, -1, 0, 0, 0)^T \notin \pi(F)$.
- **Counterexample & sharp statements in Lean**:
  - Concrete counterexample at $p = 0$ on the Section 6 seven-point nondegenerate ultrametric space `Papers.arxiv_2504_14840.RobertsonExample` (`Papers/arxiv_2504_14840/Eigenspace.lean`):
    - `Papers.arxiv_2504_14840.minEigenvalue_gramian_robertsonLabelling`: `(gramian robertsonLabelling p).minEigenvalue = 1 / 2` for all $p \ge 0$.
    - `Papers.arxiv_2504_14840.robertsonZeroCounterexample_mem_eigenspace`: `(![1, 0, -1, 0, 0, 0] : Fin 6 → ℝ) ∈ Module.End.eigenspace (gramian robertsonLabelling 0).mulVecLin (1 / 2)`.
    - `Papers.arxiv_2504_14840.robertsonZeroCounterexample_not_mem_span_basis`: `(![1, 0, -1, 0, 0, 0] : Fin 6 → ℝ) ∉ Submodule.span ℝ (Set.range robertsonBasisVec)`.
    - `Papers.arxiv_2504_14840.eigenspace_gramian_robertsonLabelling_zero_ne`: `Module.End.eigenspace (gramian robertsonLabelling 0).mulVecLin (1 / 2) ≠ coterieProjSubspace robertsonLabelling`.
    - `Papers.arxiv_2504_14840.finrank_eigenspace_gramian_robertsonLabelling_zero`: `Module.finrank ℝ (Module.End.eigenspace (gramian robertsonLabelling 0).mulVecLin (1 / 2)) = 5`.
  - Sharp $p > 0$ theorems proved in full generality (`Papers/arxiv_2504_14840/Eigenspace.lean`, alongside the $p = 0$ eigenspace characterization `Papers.arxiv_2504_14840.mem_eigenspace_gramian_zero_iff` and `Papers.arxiv_2504_14840.finrank_eigenspace_gramian_zero` in `Papers/arxiv_2504_14840/Gramian.lean`):
    - `Papers.arxiv_2504_14840.eigenspace_gramian_minEigenvalue_eq` (Theorem 5.2 for `0 < p`),
    - `Papers.arxiv_2504_14840.finrank_eigenspace_gramian_of_mem_nonCoterieSet` and `Papers.arxiv_2504_14840.finrank_eigenspace_gramian_of_mem_biUnion_coteries` (Corollary 5.3 for `0 < p`),
    - `Papers.arxiv_2504_14840.robertsonEigenspaceBasis` and `Papers.arxiv_2504_14840.finrank_eigenspace_gramian_robertsonLabelling` (Section 6 basis and dimension $3$ for `0 < p`).

## Source & Attribution

- **Title**: *Spectral Properties of the Gramian of Finite Ultrametric Spaces*
- **Author(s)**: Gavin Robertson
- **Copyright**: Copyright © 2025 Gavin Robertson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.14840 (`arXiv:2504.14840v1`, `main.tex`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2504_14840/*.lean`, together with `README.md`, are an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This directory contains a Lean 4 formalization of `arXiv:2504.14840v1` across Sections 1–6:

- **Namespace**: All paper-specific declarations are placed inside `namespace Papers.arxiv_2504_14840` across the modules under [`Papers/arxiv_2504_14840/`](Papers/arxiv_2504_14840/).
- **Metric-geometry foundations**: Builds on [`PaperLib/Topology/MetricSpace/NegativeType/`](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/Topology/MetricSpace/NegativeType) (`Metric.distPow`, `Metric.IsPNegativeType`, `Metric.IsStrictPNegativeType`, `Metric.supremalPNegativeType`, Schoenberg's Hilbert-space embedding theorem, strict exponent monotonicity, and Faver et al.'s ultrametric characterization $\wp_X = \infty \iff X \text{ is ultrametric}$), extended in [`NegativeTypeGap.lean`](Papers/arxiv_2504_14840/NegativeTypeGap.lean) with injective-tuple characterizations, Li–Weston's affine-independent Hilbert-space embedding theorem, the Doust–Weston $p$-negative type gap $\Gamma_X(p)$, and Li–Weston's quantitative $[p, p + \epsilon)$ exponent extension.
- **Formalization notes**: One positivity scope note on $p > 0$ for the eigenspace identification in Section 5 and the explicit basis in Section 6 (as contrasted with $p = 0$) is documented with a compiling counterexample on the paper's Section 6 seven-point ultrametric space in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2504.14840v1`) | Lean Module(s) | Formalized Content |
|:--- |:--- |:--- |
| Section 1 (Def. 1.1, Thm. 1.2, $\wp_X$, $\Gamma_X(p)$, $[p, p + \epsilon)$) | `PaperLib/Topology/MetricSpace/NegativeType/Basic.lean`, `PaperLib/Topology/MetricSpace/NegativeType/Schoenberg.lean`, `Papers/arxiv_2504_14840/NegativeTypeGap.lean` | `Metric.distPow`, `Metric.IsPNegativeType`, `Metric.IsStrictPNegativeType`, `isPNegativeType_iff_forall_injective`, `isStrictPNegativeType_iff_forall_injective_eq_zero`, `Metric.isPNegativeType_iff_exists_hilbert_embedding`, `isStrictPNegativeType_iff_exists_hilbert_affineIndependent`, `Metric.IsPNegativeType.isStrictPNegativeType_of_lt`, `Metric.supremalPNegativeType`, `negativeTypeGap`, `isStrictPNegativeType_iff_negativeTypeGap_pos`, `liWestonEpsilon`, `isStrictPNegativeType_of_mem_Ico_liWestonEpsilon` |
| Section 1 (Def. 1.3, Rem. 1.4, line 103) | `Papers/arxiv_2504_14840/Gramian.lean` | `gramian`, `exists_gramian_ne_of_perm`, `isPNegativeType_iff_posSemidef_gramian`, `isStrictPNegativeType_iff_posDef_gramian`, `isStrictPNegativeType_iff_minEigenvalue_gramian_pos` |
| Section 2 (Defs. 2.1–2.3, Cor. 2.4) | `Papers/arxiv_2504_14840/Gramian.lean` | `weightVectors`, `IsAllowableSet`, `gamma`, `gapFun`, `gramianAllowableSet`, `isAllowableSet_gramianAllowableSet`, `gapFun_gramianAllowableSet_eq_minEigenvalue` |
| Section 3 (Defs. 3.1 & 3.3, lines 173–175) | `Papers/arxiv_2504_14840/Ultrametric.lean`, `Papers/arxiv_2504_14840/NegativeTypeGap.lean`, `PaperLib/Topology/MetricSpace/NegativeType/Ultrametric.lean` | Mathlib's `IsUltrametricDist`, `minPosDist`, `IsCoterie`, `exists_isCoterie`, `IsCoterie.eq_or_disjoint`, `coteries`, `nonCoterieSet`, `Metric.isStrictPNegativeType_of_isUltrametricDist`, `Metric.supremalPNegativeType_eq_top_iff_isUltrametricDist`, `negativeTypeGap_pos_of_isUltrametricDist` |
| Section 4 (Thm. 4.1, Thm. 4.3, Def. 4.4, Rem. 4.5, Cor. 4.6) | `Papers/arxiv_2504_14840/Ultrametric.lean`, `Papers/arxiv_2504_14840/MinEigenvalue.lean` | `gammaCoeff`, `gamma_eq_sum_gammaCoeff`, `eq_gammaCoeff_of_forall_pos_gamma_eq`, `sum_gammaCoeff_tail_nonneg`, `sum_gammaCoeff_eq_sum_sq`, `minPosDist_rpow_le_gamma`, `gamma_eq_minPosDist_rpow_iff`, `IsDegenerate`, `IsNondegenerate`, `exists_perm_isNondegenerate`, `minEigenvalue_gramian_eq`, `minEigenvalue_gramian_eq_of_nonneg`, `exists_isDegenerate_minEigenvalue_ne` |
| Section 5 (Thm. 5.1, Thm. 5.2, Cor. 5.3) | `Papers/arxiv_2504_14840/MinEigenvalue.lean`, `Papers/arxiv_2504_14840/CoterieSubspace.lean`, `Papers/arxiv_2504_14840/Eigenspace.lean` | `forall_gammaCoeff_pos_eq_zero_iff`, `zeroSumHyperplane`, `zeroSumProjEquiv`, `coterieZeroSubspace`, `coterieProjSubspace`, `coterieZeroBasis`, `eigenspace_gramian_minEigenvalue_eq`, `eigenspaceGramianBasis`, `finrank_eigenspace_gramian_of_mem_nonCoterieSet`, `finrank_eigenspace_gramian_of_mem_biUnion_coteries` |
| Section 6 (lines 304–314) | `Papers/arxiv_2504_14840/Ultrametric.lean`, `Papers/arxiv_2504_14840/CoterieSubspace.lean`, `Papers/arxiv_2504_14840/Eigenspace.lean` | `RobertsonExample`, `robertsonLabelling`, `minPosDist_robertsonExample`, `coteries_robertsonExample`, `isNondegenerate_robertsonLabelling`, `minEigenvalue_gramian_robertsonLabelling`, `robertsonEigenspaceBasis`, `finrank_eigenspace_gramian_robertsonLabelling` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2504_14840.Eigenspace'
```
