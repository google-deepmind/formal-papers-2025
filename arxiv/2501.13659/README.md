# Reduced Digital Nets (`arXiv:2501.13659v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vishnupriya Anupindi and Peter Kritzer, *"Reduced digital nets"* (`arXiv:2501.13659v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Strict-net upper bound in Section 3, Lemma 1 (Eq. (19))**
   - **Location in source**: Section 3, Lemma 1, Eq. (19) (lines 508–511 of `Row_red_250123_arXiv.tex` in `arXiv:2501.13659v1`).
   - **Source statement**: For a strict digital $(t, m, s)$-net $\mathcal{P}$ derived from a digital $(t, s)$-sequence over $\mathbb{F}_b$ ($m \ge t$) with reduction indices $0 = w_1 \le \dots \le w_s$, Lemma 1 asserts
     $$\rho_m\left(\widetilde{C}_1^{(m)}, \dots, \widetilde{C}_s^{(m)}\right) \le \max\{0, m - \max\{t, w_s\}\}.$$
   - **Note**: Because different coordinates use distinct reduction indices $w_1 \le \dots \le w_s$, zeroing the last $w_j$ columns of $C_j^{(m)}$ can break a linear dependence among the first rows of distinct generating matrices and strictly increase $\rho_m$ above $m - t$ whenever $0 < w_s < t$.
   - **Counterexample (`Papers.arxiv_2501_13659.colRowReduce_strict_counterexample`)**: Take $b = 2$, $m = 3$, $t = 2$, $s = 2$, and $w = (0, 1)$, and define infinite generating matrices $C_1, C_2 \in \mathbb{F}_2^{\mathbb{N}_0 \times \mathbb{N}_0}$ (`Papers.arxiv_2501_13659.counterexampleSeqMatrices`) with rows
     $$\mathbf{c}_0^{(1)} = \mathbf{e}_0 + \mathbf{e}_2,\quad \mathbf{c}_1^{(1)} = \mathbf{e}_1 + \mathbf{e}_3 + \mathbf{e}_4 + \mathbf{e}_5,\quad \mathbf{c}_2^{(1)} = \mathbf{e}_2 + \mathbf{e}_3,\quad \mathbf{c}_{i+3}^{(1)} = \mathbf{e}_{i+5} + \mathbf{e}_{i+7}\ (i \ge 0),$$
     $$\mathbf{c}_0^{(2)} = \mathbf{e}_0 + \mathbf{e}_2 + \mathbf{e}_3,\quad \mathbf{c}_1^{(2)} = \mathbf{e}_1,\quad \mathbf{c}_2^{(2)} = \mathbf{e}_2 + \mathbf{e}_4 + \mathbf{e}_6,\quad \mathbf{c}_3^{(2)} = \mathbf{e}_4,\quad \mathbf{c}_{i+4}^{(2)} = \sum_{r \ge 6} \binom{r-6}{i}\mathbf{e}_r\ (i \ge 0).$$
     For every $m' \ge 2$, $\rho_{m'}(C_1^{(m')}, C_2^{(m')}) \ge m' - 2$, so $(C_1, C_2)$ generates a digital $(2, 2)$-sequence over $\mathbb{F}_2$. At $m = 3$, $\mathbf{c}_0^{(1)}$ and $\mathbf{c}_0^{(2)}$ both truncate to $\mathbf{e}_0 + \mathbf{e}_2$, giving $\rho_3(C_1^{(3)}, C_2^{(3)}) = 1 = 3 - 2$ (a strict digital $(2, 3, 2)$-net). After zeroing the last $w_j$ rows and columns, $\widetilde{C}_1^{(3)}$ retains rows $\mathbf{e}_0 + \mathbf{e}_2, \mathbf{e}_1, \mathbf{e}_2$ while $\widetilde{C}_2^{(3)}$ has rows $\mathbf{e}_0, \mathbf{e}_1, \mathbf{0}$, so every choice of $d_1 + d_2 = 2$ yields linearly independent rows and $\rho_3(\widetilde{C}_1^{(3)}, \widetilde{C}_2^{(3)}) = 2 > 1 = \max\{0, 3 - \max\{2, 1\}\}$.
   - **Adjusted formulation (`Papers.arxiv_2501_13659.linearIndepParam_colRowReduceMatrices_strict_repair`)**: Under the hypotheses of Lemma 1, the sharp general upper bound is $\rho_m(\widetilde{C}_1^{(m)}, \dots, \widetilde{C}_s^{(m)}) \le \max\{0, m - w_s\}$ (which is attained in the counterexample above), with equality $\rho_m(\widetilde{C}_1^{(m)}, \dots, \widetilde{C}_s^{(m)}) = \max\{0, m - \max\{t, w_s\}\}$ when $w_s = 0$.

## Source & Attribution

- **Title**: *Reduced digital nets*
- **Author(s)**: Vishnupriya Anupindi, Peter Kritzer
- **Copyright**: Copyright © 2025 Vishnupriya Anupindi, Peter Kritzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.13659 (`arXiv:2501.13659v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The formalization covers every mathematical definition, theorem, proposition, lemma, corollary, and proof in `arXiv:2501.13659v1` (Sections 1–3) on digital nets and sequences over prime fields $\mathbb{F}_b \cong \mathbb{Z}/b\mathbb{Z}$, together with the underlying Niederreiter linear-independence equivalence and Faure–Kritzer weighted star discrepancy bounds:

- **Row-reduced digital nets (Section 2, Theorem 1)**: Sharp two-sided bounds
  $\max\{0, m - \max\{t, w_s\}\} \le \rho_m(\widetilde{C}_1^{(m)}, \dots, \widetilde{C}_s^{(m)}) \le \max\{0, m - w_s\}$
  and minimal quality parameter upper bound $\widetilde{t} \le \min\{m, \max\{t, w_s\}\}$, together with the rank-one outer-product decomposition $XA = \sum_{j=1}^s \boldsymbol{\xi}_j \mathbf{a}_j$, grid quantization of row-reduced coordinates to multiples of $b^{-(m - \min\{m, w_j\})}$, and $b^{m - \min\{m, w_j\}}$-periodicity of column-reduced coordinates (Remarks 1–2).
- **Projections of row-reduced digital nets (Section 2.2, Corollary 1)**: Coordinate-projection quality parameter bounds $\widetilde{t}_{\mathfrak{u}} \le \min\{m, \max\{w_{\overline{\mathfrak{u}}}, t_{\mathfrak{u}}\}\}$ for all nonempty $\mathfrak{u} \subseteq \{1, \dots, s\}$.
- **Weighted star discrepancy error analysis (Section 2.3)**: Three-way subset split over active coordinates $[s^*] = \{j : w_j < m\}$, product-weight upper bound on inactive subsets $\mathfrak{u} \not\subseteq [s^*]$, and explicit Faure–Kritzer weighted star discrepancy bound in terms of $(t_{\mathfrak{u}})$ and $(w_j)$.
- **Column-row reduced digital nets (Section 3, Lemma 1 & Remark 4)**: Two-sided bounds on $\rho_m$ and $\widetilde{t} \le \min\{m, w_s + t\}$ for symmetric column-row reductions derived from digital $(t, s)$-sequences, generalization to asymmetric row and column reduction indices $(w_j^r, w_j^c)$, and an explicit counterexample and adjusted formulation for the strict-net inequality in Lemma 1 (see `## Formalization Notes`).

Section 4 of the preprint reports empirical Julia wall-clock timing plots rather than mathematical assertions and is outside the mathematical scope.

## Module Map

- `Papers/arxiv_2501_13659.lean`: Root entry module re-exporting all paper modules.
- `Papers/arxiv_2501_13659/Defs.lean`: QMC quadrature approximation, node matrix, reduction indices, row/column/column-row/asymmetric reduced generating matrices, active coordinate set `s*`, projected digital nets, and product weights.
- `Papers/arxiv_2501_13659/RowReduced.lean`: Theorem 1 (`linearIndepParam_rowReduceMatrices_bounds`, `minQualityParam_rowReduceMatrices_le`), outer-product decomposition (`nodeMatrix_mul_eq_sum_outer`), grid quantization (`rowReduce_coord_mem_grid`), periodicity (`colReduce_coord_periodic`), and Corollary 1 (`linearIndepParam_proj_rowReduceMatrices_bounds`, `projMinQualityParam_rowReduceMatrices_le`).
- `Papers/arxiv_2501_13659/ErrorAnalysis.lean`: Weighted star discrepancy decomposition and explicit product-weight error bounds (`weightedStarDiscrepancy_rowReduced_le_split`, `productWeight_le_of_not_subset_active`, `weightedStarDiscrepancy_singleton_active_le`, `weightedStarDiscrepancy_multi_active_le`, `weightedStarDiscrepancy_rowReduced_le`).
- `Papers/arxiv_2501_13659/ColRowReduced.lean`: Lemma 1 (`linearIndepParam_colRowReduceMatrices_bounds`, `minQualityParam_colRowReduceMatrices_le`) and Remark 4 (`linearIndepParam_asymmetricColRowReduceMatrices_bounds`, `minQualityParam_asymmetricColRowReduceMatrices_le`).
- `Papers/arxiv_2501_13659/StrictNetCounterexample.lean`: Strict-net counterexample and adjusted formulation for Lemma 1 (`counterexampleSeqMatrices`, `colRowReduce_strict_counterexample`, `linearIndepParam_colRowReduceMatrices_strict_repair`).
