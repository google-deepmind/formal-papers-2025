# Monotonic Normalized Heat Diffusion for Distance-Regular Graphs with Classical Parameters of Diameter 3

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Shiping Liu, Heng Zhang
- **Title**: *Monotonic normalized heat diffusion for distance-regular graphs with classical parameters of diameter $3$*
- **Preprint / Journal**: [`arXiv:2505.04314`](https://arxiv.org/abs/2505.04314), DOI [`10.1007/s00373-025-02969-8`](https://doi.org/10.1007/s00373-025-02969-8), *Graphs and Combinatorics* (2025)
- **Umbrella module**: `Papers.arxiv_2505_04314` (`Papers/arxiv_2505_04314.lean`)

## Scope

Every definition, proposition, lemma, theorem, and proof in the compiled source of `arXiv:2505.04314` is formalized unconditionally inside `namespace Papers.arxiv_2505_04314` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero open conjectures.

Reusable graph-theoretic foundations were placed in `PaperLib`:
- `PaperLib.Combinatorics.SpectralGraph.HeatKernel` — Laplacian spectral projections, the continuous-time graph heat kernel $H_t = e^{-t L}$, the normalized heat kernel $r_t(u, v) = H_t(u, v) / H_t(u, u)$, and the monotonic normalized heat diffusion (`HasMonotonicNormalizedHeatDiffusion`) predicate.
- `PaperLib.Combinatorics.SimpleGraph.ClassicalParameters` — rank-one Gaussian binomial coefficients, classical parameter intersection arrays, parameter integrality and exclusion $b \in \mathbb{Z} \setminus \{0, -1\}$ for $D \ge 3$, and the classical adjacency spectrum $\theta_i = b_i / b^i - \begin{bmatrix} i \\ 1 \end{bmatrix}_b$.

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2505_04314.Defs` | Sections 2.1–2.2 (Lemmas 1–3) & Section 3 (Remark 3, Eq. (20)) | `heatRatioDerivNum`, `monotoneOn_normalizedHeatKernel_iff_heatRatioDerivNum_nonneg`, `heatRatioDerivNum_zero_nonneg`, `spectralDelta`, `spectralWronskian`, `heatRatioDerivNum_eq_four_eigenvalues`, `lapSpectralProj_eq_lagrange`, `spectralDelta_one_eq` / `two_eq` / `three_eq`, `spectralWronskian_eq_lagrange`, `lapMatrix_sq_offDiag_of_regular`, `lapMatrix_sq_sub_mul_nonneg_of_not_adj` |
| `Papers.arxiv_2505_04314.FourEigenvalues` | Section 3 (Lemma 5, Remark 2, Theorem 2, Remark 4), Section 4 (Proposition 2), & Section 4.1 (Eqs. (25) and (32)) | `formalDelta_wronskian_identity`, `spectralDelta_wronskian_identity`, `monotoneOn_normalizedHeatKernel_of_four_eigenvalues`, `bipartite_four_eigenvalues_relations`, `bipartite_lapMatrix_sq_sub_mul_nonneg`, `lapMatrix_sq_of_isDistanceRegular`, `spectralDelta_of_isDistanceRegular`, `spectralWronskian_scaled_of_isDistanceRegular` |
| `Papers.arxiv_2505_04314.DiameterThree` | Sections 2.3–2.4 (Proposition 1, Eqs. (13)–(14), Lemma 4, Remark 1) & Section 4 (Lemmas 6–7) | `adjSpectrum_eq_classicalAdjEigenvalue`, `classicalDiam3_intersection_numbers`, `alpha_nonneg_of_hasClassicalParameters`, `alpha_lt_neg_one_of_hasClassicalParameters`, `classicalDiam3_param_bounds`, `card_eq_classicalDiam3`, `lapSpectrumFinset_eq_classicalGamma`, `eigenvalue_sum_sub_nonneg_of_hasClassicalParameters_three`, `lapMatrix_sq_sub_mul_nonneg_of_adj_of_hasClassicalParameters_three` |
| `Papers.arxiv_2505_04314.PositiveBase` | Section 4.1 (Lemmas 8–9, Theorem 1 for $b \ge 1$) | `spectralDelta_nonneg_of_one_le_b`, `spectralWronskian_estimates_of_one_le_b`, `hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three_of_one_le` |
| `Papers.arxiv_2505_04314.NegativeBase` | Section 4.2 (Lemmas 10–11, Theorem 1 for $b \le -2$) | `spectralDelta_nonneg_of_b_le_neg_two`, `spectralWronskian_estimates_of_b_le_neg_two`, `hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three_of_le_neg_two` |
| `Papers.arxiv_2505_04314.Antipodal` | Section 5 (Theorem 3) | `isAntipodal_iff_bVal_two_eq_one_and_cVal_three_eq`, `exists_antipodal_diam3_params`, `lapSpectrumFinset_eq_antipodalMu`, `hasMonotonicNormalizedHeatDiffusion_of_isAntipodal_diam_three`, `hasMonotonicNormalizedHeatDiffusion_of_isTaylorGraph`, `hasMonotonicNormalizedHeatDiffusion_cubeThreeGraph` |
| `Papers.arxiv_2505_04314.ClassicalDiffusion` | Section 1 (Theorem 1, classical families from Brouwer–Cohen–Neumaier Tables 6.1–6.2) and finite witnesses | `hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three`, `hasClassicalParameters_uniformHammingGraph_three_three` ($H(3, 3)$), `hasClassicalParameters_johnsonGraph_fin_six_three` ($J(6, 3)$), `cubeThree_hasClassicalParameters_and_MNHD` ($Q_3$), `hasMonotonicNormalizedHeatDiffusion_cycleGraph_six` ($C_6$) |

## Source & Attribution

- **Title**: *Monotonic normalized heat diffusion for distance-regular graphs with classical parameters of diameter $3$*
- **Author(s)**: Shiping Liu, Heng Zhang
- **Copyright**: Copyright © 2025 Shiping Liu, Heng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.04314 (`arXiv:2505.04314v2`); DOI: https://doi.org/10.1007/s00373-025-02969-8; *Graphs and Combinatorics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
