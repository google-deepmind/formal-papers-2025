# Geometric Data Valuation via Leverage Scores (`arXiv:2511.02100v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Geometric Data Valuation via Leverage Scores*
- **Author(s)**: Rodrigo Mendoza-Smith
- **Copyright**: Copyright © 2025 Rodrigo Mendoza-Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02100 (`arXiv:2511.02100v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all theoretical definitions, equations, propositions, lemmas, and theorems in `main.tex` (`arXiv:2511.02100v1`, Section 1 and Appendices A–B), proved completely with zero `sorry`s.

- **Statement precision notes & counterexamples**: Three statements in the preprint require precision refinements to hold unconditionally (equal Euclidean row norms for subspace-span symmetry in Theorem 1, specifying the D-optimality utility in Proposition 2, and multiplicative rather than additive sample complexity in Theorem 3). Both the repaired theorems and compiling counterexamples to the unrefined statements under standard Lean axioms are formalized and documented under [Formalization Notes](#formalization-notes) below.
- **Empirical section**: Section 2 (`main.tex:348-373`, Figure 1) describes an empirical MNIST active learning experiment and contains no mathematical theorems.

## Formalization Notes

Three statements in `main.tex` (`arXiv:2511.02100v1`) require minor precision refinements in their unrefined wording and are formalized alongside compiling standard-Lean-axioms counterexamples and sharp repairs:

1. **Theorem 1 (`main.tex:230-238`, Appendix A `main.tex:390-427`) — Equal row norms required for subspace-span symmetry**:
   Theorem 1 asserts that for a full-column-rank matrix $\mathbf{X} \in \mathbb{R}^{n \times d}$, the normalized leverage valuation $\pi_i = \ell_i / \sum_{j=1}^n \ell_j$ satisfies symmetry, efficiency, and dummy-player nullity for the subspace-span utility $U(S) = \mathrm{span}\{\mathbf{x}_i : i \in S\}$.
   Unrestricted span-symmetry fails for collinear datapoints of unequal Euclidean norm: if $\mathbf{x}_j = c\,\mathbf{x}_i$ with $|c| \ne 1$, then $\mathrm{span}(S \cup \{i\}) = \mathrm{span}(S \cup \{j\})$ for all $S \subseteq [n] \setminus \{i, j\}$, so $i$ and $j$ are symmetric with respect to $U$ (and its normalized dimension $\tilde{U}(S) = \dim U(S)/d$), yet $\ell_j = c^2 \ell_i \ne \ell_i$ whenever $\mathbf{x}_i \ne \mathbf{0}$. For $\mathbf{X} = \begin{pmatrix} 1 \\ 2 \end{pmatrix} \in \mathbb{R}^{2 \times 1}$ (`rank(X) = 1 = d`), both rows span $\mathbb{R}$, yet $\pi_1 = 1/5$ while $\pi_2 = 4/5$.
   - *Formalization*: Normalized efficiency (`isNormalizedAllocation_leverageValuation`, `isEfficientAllocation_leverageValuation_normalizedSpan`) and dummy-player nullity (`isDummyAllocation_leverageValuation_span`, `isDummyAllocation_leverageValuation_normalizedSpan`) are proved unconditionally. Symmetry is proved under equal Euclidean row norms (`leverageValuation_eq_of_spanSymmetric_of_norm_eq`, `isSymmetricAllocation_leverageValuation_span_of_equal_norm`) with joint-hypothesis witness `leverageValuation_axioms_witness_fin_three`, alongside the `X = [1; 2]` disproofs `not_isSymmetricAllocation_leverageValuation_span_fin_two` and `not_isSymmetricAllocation_leverageValuation_normalizedSpan_fin_two` in `Papers/arxiv_2511_02100/ShapleyAxioms.lean`.

2. **Proposition 2 (`main.tex:283-287`) — Utility specification for ridge-leverage symmetry**:
   Proposition 2 states that for full column rank $\mathbf{X} \in \mathbb{R}^{n \times d}$ and $\lambda > 0$, $\pi^{(\lambda)}$ satisfies symmetry and efficiency, without naming the utility function $U$ inside the proposition statement (while introducing $U_{\mathrm{D}}(S) = \log\det(\mathbf{X}_S^\top \mathbf{X}_S + \lambda \mathbf{I}_d)$ and $U_{\mathrm{A}}(S) = -\mathrm{Tr}((\mathbf{X}_S^\top \mathbf{X}_S + \lambda \mathbf{I}_d)^{-1})$ nearby). For the span utility $U_{\mathrm{span}}$ of Theorem 1, symmetry again fails on $\mathbf{X} = \begin{pmatrix} 1 \\ 2 \end{pmatrix}$ with $\lambda = 1$ ($\pi_1^{(1)} = 1/5 \ne 4/5 = \pi_2^{(1)}$), whereas for the D-optimality utility $U_{\mathrm{D}}$ (and its surplus-normalized form), symmetry holds unconditionally for every real matrix $\mathbf{X}$ and $\lambda > 0$ via $1 - \ell_i^{(\lambda)} = \det(\mathbf{X}_{[n]\setminus\{i\}}^\top \mathbf{X}_{[n]\setminus\{i\}} + \lambda \mathbf{I}_d)/\det(\mathbf{X}^\top \mathbf{X} + \lambda \mathbf{I}_d)$.
   - *Formalization*: `isNormalizedAllocation_ridgeLeverageValuation`, `isEfficientAllocation_ridgeLeverageValuation_normalizedDOptimal`, `isEfficientAllocation_ridgeLeverageValuation_normalizedAOptimal`, `isSymmetricAllocation_ridgeLeverageValuation_dOptimal`, `isSymmetricAllocation_ridgeLeverageValuation_normalizedDOptimal`, `ridgeLeverageValuation_axioms_witness_fin_three`, and `not_isSymmetricAllocation_ridgeLeverageValuation_span_fin_two` in `Papers/arxiv_2511_02100/ShapleyAxioms.lean`.

3. **Theorem 3 (`main.tex:315-342` & `main.tex:633`) — Multiplicative vs. additive sample complexity**:
   In the Matrix Chernoff union bound $2d \exp(-c m \varepsilon^2 / k_\lambda) \le \delta$, solving for $m$ yields a product $m \ge C\,\frac{k_\lambda \log(2d/\delta)}{\varepsilon^2}$ (or $C\,\frac{(k_\lambda + 1)\log(2d/\delta)}{\varepsilon^2}$ when $k_\lambda$ may be small), whereas `main.tex:330` and `main.tex:633` typeset a sum $k_\lambda + \log(2d/\delta)$. For $\mathbf{X} = \sqrt{10}\,\mathbf{I}_d$, $\lambda = 1$, $\varepsilon = 1/4$, $\delta = 1/5$, we have $k_\lambda = \frac{10}{11}d$, so the additive threshold grows as $\Theta(d)$, whereas by the coupon-collector lower bound $\Omega(d \log d)$ samples are required to hit every coordinate at least once.
   - *Formalization*: `probReal_epsilonCloseRidgeFull` and `probReal_epsilonCloseRidgeFull_of_statDim_ge_one` prove the full four-part conclusion under multiplicative sample complexity, with `Fin 2 × Fin 2` witness `epsilonCloseRidgeFull_witness_fin_two` and the full-column-rank disproof `not_epsilonCloseRidgeFull_additive_sample_complexity` for every constant $C > 0$ in `Papers/arxiv_2511_02100/DecisionQuality.lean`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2511_02100` across the five modules in [`Papers/arxiv_2511_02100/`](Papers/arxiv_2511_02100/):

- [`Papers/arxiv_2511_02100/Valuation.lean`](Papers/arxiv_2511_02100/Valuation.lean): unregularized leverage scores `leverageValuationScore` (Eq. (6)), normalized leverage valuation `leverageValuation` (Eq. (7)), normalized ridge leverage valuation `ridgeLeverageValuation` (Eq. (9)), strict interval bounds (`ridgeLeverageScore_mem_Ioo`, `statDim_mem_Ioo`), polar orthonormalization identities (`∑ i, ℓ_i = d`, `0 ≤ ℓ_i ≤ 1`), coalition utilities (`spanUtility`, `dOptimalUtility`, `aOptimalUtility`), rank-one marginal gain formulas, and grand-coalition surplus positivity (`dOptimalUtility_univ_sub_empty_pos`, `aOptimalUtility_univ_sub_empty_pos`).
- [`Papers/arxiv_2511_02100/ShapleyAxioms.lean`](Papers/arxiv_2511_02100/ShapleyAxioms.lean):
  - Bridge to cooperative-game Shapley axioms and uniqueness (Eqs. (1)–(5)).
  - Theorem 1 (Appendix A) on efficiency, dummy-player nullity, and norm-invariant symmetry of `leverageValuation`, Proposition 2 on normalized efficiency and D-optimality symmetry of `ridgeLeverageValuation`, `Fin 3 × Fin 2` joint-hypothesis witnesses, and explicit `Fin 2` separation witnesses.
- [`Papers/arxiv_2511_02100/MatrixConcentration.lean`](Papers/arxiv_2511_02100/MatrixConcentration.lean): real symmetric Matrix Chernoff tail bounds for `eps ∈ [0, 1]` in both general and exact-expectation forms (Theorem 4), exponential scalar factor inequalities (Lemma 5), and unique variational characterization and ellipsoid-norm contraction of ridge regression (Lemma 6).
- [`Papers/arxiv_2511_02100/Perturbation.lean`](Papers/arxiv_2511_02100/Perturbation.lean): sketched ridge regression definitions (`sketchedDesignMatrix`, `sketchedTargetVector`, `sketchedRidgeGram`, `sketchedRidgeRhs`, `sketchedRidgeEstimator`, `dualEllipsoidNorm`) and deterministic `(1 ± ε)` Loewner perturbation bounds for (A) and (Q) (Appendix B proof of Theorem 3).
- [`Papers/arxiv_2511_02100/DecisionQuality.lean`](Papers/arxiv_2511_02100/DecisionQuality.lean): high-probability `(1 ± ε)` Loewner approximation and `O(ε)` / `O(ε²)` parameter and excess-risk guarantees for ridge-leverage subsampling (Theorem 3), coupon-collector disproof of additive sample complexity, and a `Fin 2 × Fin 2` non-vacuity witness.

## Statement-to-Declaration Map

| Compiled TeX Reference | Lean Declaration(s) |
| :--- | :--- |
| Equations (1)–(5) & uniqueness | `shapleyValue_satisfies_axioms`, `eq_shapleyValue_of_axioms` |
| Equation (6) | `leverageValuationScore`, `sum_leverageValuationScore_eq_card`, `leverageValuationScore_le_one` |
| Equation (7) | `leverageValuation`, `leverageValuation_eq_div_card`, `sum_leverageValuation_eq_one` |
| Equation (9) & interval bounds | `Matrix.ridgeLeverageScore`, `ridgeLeverageScore_mem_Ioo`, `statDim_mem_Ioo`, `ridgeLeverageValuation`, `sum_ridgeLeverageValuation_eq_one` |
| D- and A-optimality increments (Section 1) | `dOptimalUtility_insert_sub`, `dOptimalUtility_insert_sub_pos`, `dOptimalUtility_univ_sub_empty_pos`, `aOptimalUtility_insert_sub`, `aOptimalUtility_insert_sub_pos`, `aOptimalUtility_univ_sub_empty_pos` |
| Theorem 1 (Appendix A) | `isNormalizedAllocation_leverageValuation`, `isEfficientAllocation_leverageValuation_normalizedSpan`, `isDummyAllocation_leverageValuation_span`, `isDummyAllocation_leverageValuation_normalizedSpan`, `leverageValuation_eq_of_spanSymmetric_of_norm_eq`, `isSymmetricAllocation_leverageValuation_span_of_equal_norm`, `leverageValuation_axioms_witness_fin_three`, `not_isSymmetricAllocation_leverageValuation_span_fin_two`, `not_isSymmetricAllocation_leverageValuation_normalizedSpan_fin_two`, `leverageValuation_ne_shapleyValue_normalizedSpan_fin_two` |
| Proposition 2 | `isNormalizedAllocation_ridgeLeverageValuation`, `isEfficientAllocation_ridgeLeverageValuation_normalizedDOptimal`, `isEfficientAllocation_ridgeLeverageValuation_normalizedAOptimal`, `isSymmetricAllocation_ridgeLeverageValuation_dOptimal`, `isSymmetricAllocation_ridgeLeverageValuation_normalizedDOptimal`, `ridgeLeverageValuation_pos_of_row_ne_zero`, `ridgeLeverageValuation_axioms_witness_fin_three`, `not_isSymmetricAllocation_ridgeLeverageValuation_span_fin_two` |
| Theorem 3 (Appendix B) | `dualEllipsoidNorm_sketchedRidgeRhs_sub_le_of_loewner`, `ellipsoidNorm_sketchedRidgeEstimator_sub_le_of_loewner`, `ridgeObj_sketchedRidgeEstimator_sub_le_of_loewner`, `probReal_epsilonCloseRidgeFull`, `probReal_epsilonCloseRidgeFull_of_statDim_ge_one`, `not_epsilonCloseRidgeFull_additive_sample_complexity`, `epsilonCloseRidgeFull_witness_fin_two` |
| Theorem 4 | `matrixChernoff_maxEigenvalue_rpow`, `matrixChernoff_minEigenvalue_rpow`, `matrixChernoff_maxEigenvalue_rpow_exact`, `matrixChernoff_minEigenvalue_rpow_exact`, `matrixChernoff_maxEigenvalue_exp_div_three`, `matrixChernoff_minEigenvalue_exp_div_two` |
| Lemma 5 | `scalarFactor_upper_le_exp`, `scalarFactor_lower_le_exp` |
| Lemma 6 | `ridgeSolution`, `isMinOn_ridgeSolution`, `ridgeSolution_eq_of_isMinOn`, `ridgeSolution_realizable_eq_inv_gram`, `ridgeSolution_realizable_eq`, `ellipsoidNorm_ridgeSolution_le` |
