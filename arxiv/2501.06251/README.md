# Under the Hood of a Carbon Footprint Calculator (`arXiv:2501.06251`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Under the hood of a carbon footprint calculator** by Indira Chatterji, Ariadna Fossas Tenas, and Elise Raphael (`arXiv:2501.06251`, `v2`, revision submitted `2025-09-19`, updated `2025-09-22`).

## Formalization Notes

Formalization notes for *Under the hood of a carbon footprint calculator* by Indira Chatterji, Ariadna Fossas Tenas, and Elise Raphael (`arXiv:2501.06251`, `v2`, revision submitted `2025-09-19`, updated `2025-09-22`, file `SympaCO2.tex`).

### 1. Transpose Conjugation in Added-Value Attribution (`SympaCO2.tex`, Subsection *Added value*, lines 118–122)

#### Compiled source statement

In `SympaCO2.tex` (`arXiv:2501.06251`, lines 118–122), given direct emission intensity $F = (e_i / t_i)$, technical coefficient matrix $A = C D_T^{-1}$ (Definition 1, lines 62–68), and added-value vector $V = (v_1, \dots, v_n)$ satisfying $t_i = v_i + \sum_{j=1}^n c_{ji}$ (line 58), the note defines the *total systemic vector*

$$Y = F (I - A^t)^{-1}$$

and states that $\langle Y, V \rangle = |E|$.

#### Mathematical explanation

Because $A = C D_T^{-1}$ (Definition 1) and $D_T = \mathrm{diag}(t_1, \dots, t_n)$ is diagonal, transposition reverses the product order:

$$A^t = (C D_T^{-1})^t = D_T^{-1} C^t, \qquad C^t = D_T A^t.$$

Consequently, the closed-economy input balance $t_i = v_i + \sum_{j=1}^n c_{ji}$ rewrites in vector form as

$$V = T - C^t \mathbf{1} = D_T \mathbf{1} - D_T A^t \mathbf{1} = D_T (I - A^t) \mathbf{1},$$

rather than $(I - A^t) T = (I - A^t) D_T \mathbf{1}$. Pairing $Y = F (I - A^t)^{-1}$ with $V$ therefore leaves an exact commutator term (`Papers.arxiv_2501_06251.dotProduct_systemicVector_addedValue_sub_totalFootprint`):

$$\langle Y, V \rangle - |E| = \left\langle Y, \, (A^t D_T - D_T A^t) \mathbf{1} \right\rangle.$$

When $D_T$ and $A^t$ do not commute (for $n \ge 2$ with distinct sector outputs $t_i$), $\langle Y, V \rangle$ need not equal $|E|$.

#### Lean counterexample under all standing closed-economy assumptions

In `Papers/arxiv_2501_06251/SystemicFootprint.lean`, consider the strictly positive two-sector closed economy (`counterexampleTransactions`, `counterexampleDemand`, `counterexampleAddedValue`, `counterexampleTotal`, `counterexampleEmissions`):

$$C = \begin{pmatrix} 1 & 2 \\ 1 & 1 \end{pmatrix}, \quad D = \begin{pmatrix} 1 \\ 6 \end{pmatrix}, \quad V = \begin{pmatrix} 2 \\ 5 \end{pmatrix}, \quad T = \begin{pmatrix} 4 \\ 8 \end{pmatrix}, \quad E = \begin{pmatrix} 4 \\ 16 \end{pmatrix}.$$

Every entry of $C, D, V, T, E$ is strictly positive (`counterexampleTransactions_pos`, `counterexampleDemand_pos`, `counterexampleAddedValue_pos`, `counterexampleTotal_pos`, `counterexampleEmissions_pos`), both closed-economy equations $t_i = \sum_j c_{ij} + d_i = v_i + \sum_j c_{ji}$ hold (`counterexample_output_balance`, `counterexample_input_balance`), all row and column sums of $A = \begin{pmatrix} 1/4 & 1/4 \\ 1/4 & 1/8 \end{pmatrix}$ are strictly below $1$ so both $I - A$ and $I - A^t$ are invertible (`counterexample_row_sum_lt_one`, `counterexample_col_sum_lt_one`, `isUnit_one_sub_counterexample_technicalMatrix`, `isUnit_one_sub_counterexample_technicalMatrix_transpose`), and consumer attribution holds (`dotProduct_totalIntensity_counterexampleDemand`: $\langle X, D \rangle = 20 = |E|$). Yet for $Y = F (I - A^t)^{-1} = \frac{1}{19}(44, 56)$:

$$\langle Y, V \rangle = \frac{44 \cdot 2 + 56 \cdot 5}{19} = \frac{368}{19} \ne 20 = |E|,$$

verified in Lean as `Papers.arxiv_2501_06251.dotProduct_systemicVector_counterexampleAddedValue` and `Papers.arxiv_2501_06251.dotProduct_systemicVector_counterexample_ne` (and extended to every $n \ge 2$ in `Papers.arxiv_2501_06251.exists_pos_closed_economy_systemicVector_ne_totalFootprint_of_two_le`).

#### Sharp amended statements proved in Lean

1. **Supply-side (Ghosh) allocation formulation for arbitrary sector totals**: Defining the supply-side allocation coefficient matrix $B = C^t D_T^{-1} = D_T A^t D_T^{-1}$ (`allocationMatrix`, with entries $b_{ij} = c_{ji} / t_j$) gives $V = (I - B) T$ (`addedValue_eq_one_sub_allocationMatrix_mulVec`), and the value-added intensity vector

   $$\widetilde{Y} = F (I - B)^{-1} = E (I - A^t)^{-1} D_T^{-1}$$

   (`valueAddedIntensity`, `valueAddedIntensity_eq_vecMul_transpose_inv`) satisfies $\langle \widetilde{Y}, V \rangle = |E|$ for all $n$ and all nonzero sector totals $T$ (`dotProduct_valueAddedIntensity_addedValue`, `dotProduct_valueAddedIntensity_addedValue_of_pos_addedValue`, `dotProduct_valueAddedIntensity_addedValue_of_pos_demand`). On the two-sector economy above, $\widetilde{Y} = \frac{1}{19}(60, 52)$ and $\langle \widetilde{Y}, V \rangle = \frac{120 + 260}{19} = 20 = |E|$ (`dotProduct_valueAddedIntensity_counterexampleAddedValue`).
2. **Commutation / uniform-output sufficiency for literal $Y$**: Whenever $D_T$ commutes with $A^t$ — in particular when all sectors have equal total output ($t_i = t_j$ for all $i, j$) or when $n \le 1$ — the literal vector $Y = F (I - A^t)^{-1}$ coincides with $\widetilde{Y}$ and satisfies $\langle Y, V \rangle = |E|$ (`dotProduct_systemicVector_addedValue_of_comm`, `dotProduct_systemicVector_addedValue_of_const_total`, `dotProduct_systemicVector_addedValue_of_le_one`).

## Source & Attribution

- **Title**: *Under the hood of a carbon footprint calculator*
- **Author(s)**: Indira Chatterji, Ariadna Fossas Tenas, Elise Raphael
- **Copyright**: Copyright © 2025 Indira Chatterji, Ariadna Fossas Tenas, Elise Raphael (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.06251 (`arXiv:2501.06251v2`, `v2`, revision submitted `2025-09-19`, updated `2025-09-22`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, and quantitative remark in `SympaCO2.tex` (`arXiv:2501.06251`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external assumptions. Subsections *Waste*, *Corporations*, and *Concretely* are qualitative discussions of greenhouse-gas accounting conventions and data collection without formal mathematical claims.

All declarations reside in `namespace Papers.arxiv_2501_06251` and operate directly on `Matrix (Fin n) (Fin n) ℝ` and `Fin n → ℝ`.

## Section-to-Module Mapping

| Source subsection (`SympaCO2.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| *Basic Input-Output* (lines 41–74), Definition 1 | `Papers/arxiv_2501_06251/InputOutput.lean` | `technicalMatrix`, `technicalMatrix_eq_mul_diagonal_inv`, `technicalMatrix_mulVec_total`, `demand_eq_one_sub_technicalMatrix_mulVec`, `totalFootprint_demand_eq_totalFootprint_addedValue`, `directConsumerFootprint_eq_row_mul_col` |
| *Footprints* (lines 75–94), Definition 2 | `Papers/arxiv_2501_06251/InputOutput.lean` | `totalFootprint`, `directIntensity`, `directIntensity_eq_vecMul_diagonal_inv`, `directConsumerFootprint`, `totalIntensity`, `totalIntensity_eq_tsum_of_row_sum_lt_one`, `totalIntensity_eq_tsum_of_col_sum_lt_one`, `totalIntensity_technicalMatrix_eq_tsum_of_pos_addedValue`, `totalIntensity_technicalMatrix_eq_tsum_of_pos_demand` |
| Consumer footprint attribution (lines 96–108), Proposition 1 | `Papers/arxiv_2501_06251/InputOutput.lean` | `dotProduct_totalIntensity_demand`, `dotProduct_totalIntensity_demand_of_pos_demand`, `dotProduct_totalIntensity_demand_of_pos_addedValue`, `exists_two_sector_closed_economy_benchmark` |
| Generic invertibility remark (line 95) & *Inverses* (line 115) | `Papers/arxiv_2501_06251/SystemicFootprint.lean` | `isOpen_setOf_isUnit_one_sub`, `dense_setOf_isUnit_one_sub`, `isOpen_setOf_isUnit_matrix`, `dense_setOf_isUnit_matrix`, `exists_close_matrices_large_leontief_inv_dist`, `exists_close_closed_economies_large_inv_and_intensity_dist` |
| *Added value* (lines 117–123) | `Papers/arxiv_2501_06251/SystemicFootprint.lean` | `systemicVector`, `dotProduct_systemicVector_addedValue_sub_totalFootprint`, `dotProduct_systemicVector_addedValue_of_comm`, `dotProduct_systemicVector_addedValue_of_const_total`, `dotProduct_systemicVector_counterexample_ne`, `exists_pos_closed_economy_systemicVector_ne_totalFootprint_of_two_le`, `allocationMatrix`, `valueAddedIntensity`, `valueAddedIntensity_eq_vecMul_transpose_inv`, `dotProduct_valueAddedIntensity_addedValue` |
