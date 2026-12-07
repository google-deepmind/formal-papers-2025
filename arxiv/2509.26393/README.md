# Exact Bias of Linear TRNG Correctors: Spectral Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maciej Skorski, Francisco-Javier Soto, and Onur Günlü, *"Exact Bias of Linear TRNG Correctors: Spectral Approach"* (`arXiv:2509.26393v2`, `ISITmain.tex`), inside `namespace Papers.arxiv_2509_26393`.

## Source & Attribution

- **Title**: *Exact Bias of Linear TRNG Correctors: Spectral Approach*
- **Author(s)**: Maciej Skorski, Francisco-Javier Soto, Onur Günlü
- **Copyright**: Copyright © 2026 Maciej Skorski, Francisco-Javier Soto, Onur Günlü (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26393 (`arXiv:2509.26393v2`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source manuscript (`ISITmain.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, theorems, and corollaries in `ISITmain.tex` (`arXiv:2509.26393v2`) — Proposition 1, Theorem 2, Corollary 1, Theorem 3, Corollary 2, Theorem 4, Corollary 3, Proposition 5, Theorem 6, and the Section 4.5 optimality discussion — together with the log-sum-exp weight polynomial evaluation (`Finset.logSumExp`), the Reed–Muller ($\mathrm{RM}(3,8)$, $\mathrm{RM}(3,7)$, $\mathrm{RM}(3,9)$, $\mathrm{RM}(2,8)$, $\mathrm{RM}(2,9)$) and narrow-sense binary BCH ($[127, 50, 27]$, $[255, 47, 85]$) code parameter and $\ell_1$ security-band theorems (Section 5), are formalized and proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical scatter plots over an external ~20,000-code dataset (Figure 4), gate-equivalent hardware cost estimates (Figure 5), and OEIS table lookups (`A018895`, `A146953`, `A097479`, `A151933`) are empirical plotting workflows whose algebraic code parameters and security bounds are proved directly from their algebraic definitions. Additional supporting modules formalize the random-code ensemble analysis (`RandomCodes.lean`), boundary/edge-case witnesses (`ErrataCounterexamples.lean`), and the $[7, 4, 3]$ Hamming code benchmark (`NumericalAndExamples.lean`).

## Formalization Notes

1. **Full-rank hypothesis in Theorem 4 and Corollary 3 (Section 4.3)**:
   - In `ISITmain.tex` (v2), Section 4.3, Theorem 4, and Corollary 3 explicitly assume $\mathrm{rank}(G) = k$. In Lean, `l2_distance_of_rank_eq` and `l2_iid_of_rank_eq` in [`SpectralNormBounds.lean`](Papers/arxiv_2509_26393/SpectralNormBounds.lean) match Theorem 4 and Corollary 3 directly under `G.rank = k`.
   - `l2_distance`, `l2_distance_eq_offset_add_nonzero`, and `l2_iid` generalize these identities to arbitrary-rank matrices $G \in \mathbb{F}_2^{k \times n}$ by including the additive offset $2^{-\mathrm{rank}(G)} - 2^{-k}$ from the $2^{k - \mathrm{rank}(G)} - 1$ nonempty subsets $S \subseteq [k]$ with $c_S = 0$.
   - `erratum1_l2_distance_counterexample` and `erratum1_l2_iid_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2509_26393/ErrataCounterexamples.lean) exhibit a rank-deficient $2 \times 2$ matrix $G_1$ ($\mathrm{rank}(G_1) = 1 < 2$) with $p_0 = p_1 = 1/2$, witnessing that the full-rank assumption $\mathrm{rank}(G) = k$ is necessary for the simplified formulas.

2. **Non-degeneracy hypotheses in Theorem 6 (Section 4.4)**:
   - `l1_bounds` in [`SpectralNormBounds.lean`](Papers/arxiv_2509_26393/SpectralNormBounds.lean) makes explicit the implicit non-degeneracy hypotheses `0 < k` and `0 < δ` so that the denominator $W_G(\delta) - 1$ in the lower bound $\frac{W_G(\delta^2) - 1}{W_G(\delta) - 1} \le \|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1$ is strictly positive (`l1_lower_mul_bound` states the division-free inequality for all `δ`).

3. **Supporting random-code ensemble analysis (`RandomCodes.lean`, `ErrataCounterexamples.lean`)**:
   - [`RandomCodes.lean`](Papers/arxiv_2509_26393/RandomCodes.lean) formalizes the $H$-model and $G$-model random-code ensemble analysis supporting Section 4.5 (and originally detailed in v1 Appendix A, omitted from `ISITmain.tex` v2 due to page limits).
   - Over uniform $G \in \mathbb{F}_2^{k \times n}$ with i.i.d. $\mathrm{Bern}(q)$ inputs ($\delta = 1 - 2q$), `gModel_expected_l2_eq` proves the exact $G$-model expectation $(1 - 2^{-k}) 2^{-n}(1 + \delta^2)^n$, and `abs_gModel_expected_l2_sub_hModel_le_inv_two_pow` bounds its difference from the $H$-model expectation $2^{-n}((1 + \delta^2)^n - 1)$ by $2^{-n}$ whenever $(1 + \delta^2)^n \le 2^k$. `erratum2_gModel_expected_l2_counterexample` and `erratum2_gModel_expected_l2_gap_tendsto` record the $k = 1$, $\delta = 1$ boundary behavior.
   - For `chebyshevRelBound`, `tendsto_chebyshevRelBound_zero_of_gt` proves exponential decay to $0$ when $R_0 > R_c(\delta) := 1 - \log_2\!\left(\frac{(1+\delta^2)^2}{1+\delta^4}\right)$, and `tendsto_chebyshevRelBound_atTop_of_lt` (with witness `erratum3_chebyshev_threshold_counterexample` at $\delta = 1/2$, $R_0 = 1/3$) proves divergence to $+\infty$ when $R_0 < R_c(\delta)$.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2509.26393.lean` | Top-level umbrella module re-exporting all formalization submodules. |
| [`Papers/arxiv-2509.26393/FourierDistribution.lean`](Papers/arxiv_2509_26393/FourierDistribution.lean) | Binary sign characters, bias, Walsh–Fourier transform, Plancherel $\ell_2$ distance isometry against `PMF.uniformFintype`, general output distribution, and independent-Bernoulli polynomial formula. |
| [`Papers/arxiv-2509.26393/SpectralNormBounds.lean`](Papers/arxiv_2509_26393/SpectralNormBounds.lean) | Exact $\ell_\infty$ min-entropy condensing bounds, full-rank and general-rank $\ell_2$ distance identities, rank-deficiency obstruction, two-sided $\ell_1$ / TV bounds, and security/small-$\delta$/GV corollaries. |
| [`Papers/arxiv-2509.26393/NumericalAndExamples.lean`](Papers/arxiv_2509_26393/NumericalAndExamples.lean) | Log-sum-exp weight polynomial evaluation (via `Finset.logSumExp`), comparison against prior sum-of-biases $\ell_1$ bounds, binary Reed–Muller $\mathrm{RM}(r, m)$ extractors, and explicit $[7, 4, 3]$ Hamming code enumerator. |
| [`Papers/arxiv-2509.26393/BCHCodes.lean`](Papers/arxiv_2509_26393/BCHCodes.lean) | Narrow-sense binary BCH codes via `Coding.bchCode`, `Coding.bchGenPoly`, and `Coding.bchDefiningSet`, $k \ge n - m t$ and $d \ge 2t + 1$ bounds, $[127, 50, 27]$ and $[255, 47, 85]$ benchmark codes, and unconditional witnesses. |
| [`Papers/arxiv-2509.26393/RandomCodes.lean`](Papers/arxiv_2509_26393/RandomCodes.lean) | Random parity-check ($H$-model) and random generator ($G$-model) ensembles via `ProbabilityTheory.uniformMatrixPMF`, `ProbabilityTheory.pmfExpect`, and `ProbabilityTheory.pmfVar`, GV bounds, weight-shell covariance/variance bounds, average squared $\ell_2$ distance, Chebyshev concentration, and critical rate threshold. |
| [`Papers/arxiv-2509.26393/ErrataCounterexamples.lean`](Papers/arxiv_2509_26393/ErrataCounterexamples.lean) | Explicit concrete boundary witnesses on genuine carriers for rank-deficient $\ell_2$ extraction and random-code ensemble edge cases. |

## Source-to-Lean Correspondence

| Source Reference (`arXiv:2509.26393v2`, `ISITmain.tex`) | Lean Declaration(s) in `Papers.arxiv_2509_26393` |
| :--- | :--- |
| Section 1 (`Y = GX`) | `correctorMap`, `outputDist` |
| Section 1.1 (`Main Contributions`) / Section 4.4 | `l1_lower_weak_bound` |
| Section 2 (`Related Work`: Zhou et al. & comparison) | `l1Norm_sub_uniform_le_sum_abs_exp`, `l1Norm_sub_uniform_le_eval_sub_one`, `sqrt_eval_sq_sub_one_le_eval_sub_one`, `sqrt_eval_sq_sub_one_lt_eval_sub_one_of_two_le_rank` |
| Section 3 (`Preliminaries`: Fourier expansion, Plancherel) | `bitSign`, `bitBias`, `rowCombo`, `parityChar`, `bitsFourierCoeff`, `bitsFourier_inversion`, `bitsFourier_parseval` |
| Proposition 1 (Section 3) | `distance_isometry` |
| Theorem 2 (Section 4.1) | `output_dist_eq_sum_exp`, `output_dist_eq_sum_bias` |
| Corollary 1 (Section 4.1) | `dist_iid`, `bitsFourierCoeff_outputDist_indepBernoulli` |
| Theorem 3 (Section 4.2) | `extremalBiasInput`, `outputDist_indepBernoulli_le`, `outputDist_indepBernoulli_attained`, `linfty_bound` |
| Corollary 2 (Section 4.2) | `linfty_iid` |
| Theorem 4 (Section 4.3, with `rank(G) = k` & general-rank extension) | `l2_distance_of_rank_eq`, `l2_distance`, `l2_distance_eq_offset_add_nonzero`, `erratum1_l2_distance_counterexample` |
| Corollary 3 (Section 4.3, with `rank(G) = k` & general-rank extension) | `l2_iid_of_rank_eq`, `l2_iid`, `erratum1_l2_iid_counterexample` |
| Proposition 5 (Section 4.4) | `l1_matrixrank` |
| Theorem 6 (Section 4.4) | `l1_upper_bound`, `l1_lower_mul_bound`, `l1_bounds` |
| Section 5 (`\sqrt{W_G(\delta^2) - 1} \le 2^{-s}` security criterion) | `security_criterion_of_sqrt_le` |
| Section 4.5 (`Optimality Discussion`: small-bias asymptotics & GV tightness) | `minDist_term_le_eval_weightPolynomial_sub_one`, `tendsto_eval_weightPolynomial_sub_one_div_pow`, `tendsto_l1_ratio_lower_nhdsWithin`, `tendsto_l1_ratio_upper_nhdsWithin`, `two_pow_sub_mul_choose_le_one_of_gv`, `weightDistribution_minDist_le_of_binomial_le_gv`, `pow_le_two_pow_neg_iff_div_logb_le`, `pow_nat_le_two_pow_neg_iff_div_logb_le`, `security_criterion_of_card_and_minDist` |
| Section 5 (`Numerical Evaluations`: Reed–Muller codes, Figures 1 and 3) | `reedMullerCodeFin`, `finrank_reedMullerCode_zmod_two`, `reedMullerExtractorGenerator`, `reedMullerExtractorGenerator_l1_bounds`, `reedMuller_three_eight_parameters`, `reedMuller_three_seven_parameters`, `reedMuller_three_nine_parameters`, `reedMuller_two_eight_parameters`, `reedMuller_two_nine_parameters`, `reedMuller_three_eight_joint_nonvacuity_witness` |
| Section 5 (`Numerical Evaluations`: Binary BCH codes, Figure 2) | `bchGenPoly`, `binaryBCHCode`, `bchGenPoly_natDegree_eq_card_bchDefiningSet`, `le_finrank_binaryBCHCode`, `bch_design_distance_le_hammingMinDist`, `bchExtractorGenerator_l1_bounds`, `bch_127_50_27_parameters`, `bch_255_47_85_parameters`, `bch_127_50_27_joint_nonvacuity_witness`, `bch_255_47_85_joint_nonvacuity_witness`, `bch_127_50_27_unconditional_witness`, `bch_255_47_85_unconditional_witness` |
| Section 5 (`Numerical Evaluations`: log-sum-exp evaluation of $W_G$) | `activeWeights`, `Finset.logSumExp`, `logSumExp_eq_add_logSumExp_sub`, `logSumExp_eq_sup'_add_logSumExp_sub`, `evalWeightPolyLogSumExp`, `evalWeightPolyLogSumExp_eq`, `evalWeightPolyLogSumExp_grid_eq`, `eval_weightPolynomial_eq_one_add_logSumExp_pos` |
| Supporting random-code analysis (Section 4.5 / v1 Appendix A): GV distance & expected weights | `hModel_expected_weightDistribution`, `hModel_expected_weightDistribution_le_one_of_gv`, `hModel_gilbert_varshamov`, `hModel_gilbert_varshamov_hammingMinDist`, `gModel_gilbert_varshamov` |
| Supporting random-code analysis (Section 4.5 / v1 Appendix A): Average squared $\ell_2$ distance | `hModel_expected_l2`, `gModel_expected_l2_eq`, `gModel_expected_l2_sub_hModel_eq`, `abs_gModel_expected_l2_sub_hModel_le`, `abs_gModel_expected_l2_sub_hModel_le_inv_two_pow`, `gModel_expected_l2_sub_hModel_formula`, `erratum2_gModel_expected_l2_counterexample`, `erratum2_gModel_expected_l2_gap_tendsto` |
| Supporting random-code analysis (Section 4.5 / v1 Appendix A): Variance & Chebyshev concentration | `hModel_cov_weightDistribution_eq_zero`, `hModel_var_weightDistribution_le`, `hModel_var_l2_eq`, `hModel_var_l2_le`, `hModel_chebyshev_rel_bound`, `chebyshevCriticalRate`, `tendsto_chebyshevRelBound_zero_of_gt`, `tendsto_chebyshevRelBound_atTop_of_lt`, `erratum3_chebyshev_threshold_counterexample`, `randomCodes_joint_nonvacuity_witness` |
| Supporting benchmark (v1 Appendix B): $[7, 4, 3]$ Hamming code test | `hamming74Generator`, `hamming74ParityCheck`, `weightDistribution_hamming74`, `eval_weightPolynomial_hamming74`, `eval_weightPolynomial_hamming74_test_deltas`, `evalWeightPolyLogSumExp_hamming74_test_deltas`, `hamming74_joint_nonvacuity_witness` |
