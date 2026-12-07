# Bayesian Despeckling of Structured Sources (`arXiv:2501.11860v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the sound mathematical definitions, lemmas, theorems, corollaries, and
proofs of Ali Zafari and Shirin Jalali, *"Bayesian Despeckling of Structured Sources"*,
`arXiv:2501.11860v2` (2025). Theorem 1 and Corollary 1 as literally stated for the
support-constrained BD-QMAP optimizer over $\mathcal{X}^n = [x_m, x_M]^n$ are refuted under the
paper's standing assumptions in `Papers.arxiv_2501_11860.thm1_constrained_counterexample`; both
results are proved in full for the unconstrained Genie-Aided ML estimator analyzed in Section 4 and
Section 5.2 (`Papers.arxiv_2501_11860.thm_MSE_lower_bound` and
`Papers.arxiv_2501_11860.cor_mse_bound_convergence`), with all displayed-formula and statement-scope
discrepancies and repairs documented upfront and in `## Formalization Notes`.

## Scope

- **Formalized mathematical content**: All well-posed mathematical definitions, optimization
  formulations, derivations, lemmas, and theorems in Sections 1.3, 2, 3.1, 3.2, 4, 5.1, and 5.2 of
  `arXiv:2501.11860v2` — including Remark 1 / Viterbi dynamic programming optimality for BD-QMAP$_b$,
  closed-form symbol-by-symbol thresholding for structured memoryless sources, repaired Lemma 1
  (piecewise constant BD-QMAP segment reduction), Lemma 2 (two-sided Chernoff tail bounds for sums
  of i.i.d. `Geometric(q_0)` random variables), Robbins' Stirling bounds and `1 / 4 + O(T⁻¹)`
  asymptotics, Theorem 1 and Corollary 1 for the Section 4 / Section 5.2 Genie-Aided ML
  despeckler, and explicit counterexamples to the literal support-constrained Theorem 1 / Corollary 1
  bounds (`thm1_constrained_counterexample`) and literal formulas in Eq. (5), Eq. (7) (Lemma 1),
  Eq. (28), and the Section 5.1 BD-QMAP$_b$ display.
- **Empirical / numerical section boundary**: Empirical PSNR simulation plots and filter comparison
  tables in Section 5.3 (`Table I`, `Figures 1–3`) are numerical experiments rather than
  mathematical claims and are outside theorem scope.

## Formalization Notes

During formalization of Ali Zafari and Shirin Jalali, *"Bayesian Despeckling of Structured
Sources"*, `arXiv:2501.11860v2`, six displayed-formula or statement-scope discrepancies required
clarification, counterexamples, and repaired statements under the paper's standing assumptions:

1. **Constant $\eta$ in Eq. (5) (Section 3.2)**:
   - Expanding the $k = 2$ Q-MAP regularizer $(\lambda / b) c_{\mathbf{w}}([u^n]_b)$ for the
     stationary 1-Markov source with uniform slab on $M = 2^b$ quantization cells yields per-jump
     penalty $\lambda (1 + \frac{1}{b}(-\log_2 q_0 + \log_2(1 - q_0 + q_0 2^{-b})))$ (or
     $\frac{\lambda}{b}(\ln M - \ln q_0 + \ln(1 - q_0 + q_0/M))$ in natural logarithms), whereas
     the text immediately following Eq. (5) writes
     $\eta = -\lambda \log q_0 - \log(1 - q_0 + q_0 2^{-b})$ inside $\lambda + \frac{1}{b}\eta$,
     omitting $\lambda$ on the second logarithm and reversing its sign. Disproved in both $\log_2$
     and $\ln$ (including an $\arg\min$ reversal) in
     `Papers.arxiv_2501_11860.eq_QMAP_Markov_main_eta_counterexample` and
     `Papers.arxiv_2501_11860.eq_QMAP_Markov_main_argmin_counterexample` (`MarkovOptimization.lean`);
     repaired in `Papers.arxiv_2501_11860.markov_k2_regularizer_eq_jumpCount` and
     `Papers.arxiv_2501_11860.markov_k2_bdqmapQuantizedObj_eq`.
2. **Segment reduction in Lemma 1, Eqs. (7)–(8) (Section 3.2 and Section 4.1)**:
   - In Lemma 1 (Eqs. (7)–(8)) and its proof in Section 4.1:
     (a) Eq. (7) omits $\eta$ in $\frac{n}{n-1}(\lambda + \frac{1}{b}) k$
     (`Papers.arxiv_2501_11860.lemma1_missing_eta_counterexample`);
     (b) Section 4.1 (Eq. (10)) identifies $N_J([u^n]_b)$ with $N_J(u^n)$, whereas distinct
     continuous coordinates sharing a $b$-bit cell satisfy $N_J([u^n]_b) = 0 < N_J(u^n)$
     (`Papers.arxiv_2501_11860.lemma1_unquantized_counterexample`); and
     (c) Eq. (8), $\hat{X}_i^{(2,b)} = \sqrt{\frac{1}{n_j} \sum_{l \in \mathcal{I}_j} Y_l^2}$, is
     the unconstrained minimizer over $(0, \infty)$ rather than over $\mathcal{X} = [x_m, x_M]$
     when the segment RMS exits $[x_m, x_M]$
     (`Papers.arxiv_2501_11860.lemma1_unclamped_support_counterexample`).
     Repaired on both $(0, \infty)^n$ and $[x_m, x_M]^n$ (plus the quantized grid `Xb^n`) in
     `Papers.arxiv_2501_11860.lemma1_unconstrained_repaired`,
     `Papers.arxiv_2501_11860.lemma1_interval_repaired`,
     `Papers.arxiv_2501_11860.bdqmapQuantizedObj_markov_eq`,
     `Papers.arxiv_2501_11860.lemma1_markov_unconstrained_bridge`,
     `Papers.arxiv_2501_11860.lemma1_markov_interval_bridge`, and
     `Papers.arxiv_2501_11860.lemma1_markov_quantizedGrid_bridge` (`MarkovSegmentReduction.lean`).
3. **Lower-tail renewal shift in Eq. (28) (Section 4.2)**:
   - For $k(n) \sim \mathrm{Binomial}(n - 1, q_0)$ and i.i.d. $\mathrm{Geometric}(q_0)$ segment
     lengths $T_1, T_2, \dots \ge 1$, `{k(n) ≤ m - 1}` corresponds to `{∑_{i=1}^m T_i ≥ n}`
     (shifted by $+1$ relative to `⌊n q_0 (1 - ε)⌋`), whereas Eq. (28) writes
     `ℙ(k(n) ≤ n q_0 (1 - ε)) = ℙ(∑_{i=1}^{⌊n q_0 (1 - ε)⌋} T_i > n)` and bounds it without
     the $+1$ shift. Disproved at $n = 2, q_0 = 3/4, \epsilon = 1/3$ in
     `Papers.arxiv_2501_11860.eq_P_Ec_2_counterexample` and repaired in
     `Papers.arxiv_2501_11860.binomial_ge_eq_sum_shiftedGeometric` and
     `Papers.arxiv_2501_11860.binomial_jumpCount_le_tail` (`GeometricTail.lean`).
4. **Support-constrained vs. Genie-Aided ML estimation, explicit $\upsilon_n$ guards, and `T = 1, 2` / `c_2` constants in Theorem 1 (Eq. (9)) and Corollary 1 (Section 3.2 and Section 4.2)**:
   - Theorem 1 (Eq. (9), `main.tex:346-365`) and Corollary 1 (`main.tex:400-408`) state the MSE
     lower bound for the solution $\hat{X}^n$ of the support-constrained BD-QMAP optimization Eq. (5)
     over $\mathcal{X}^n = [x_m, x_M]^n$ with known jump count $k(n)$. However, every
     $[x_m, x_M]^n$-valued estimator has MSE at most $(x_M - x_m)^2$, which is strictly smaller than
     the stated lower bound when $x_M - x_m$ is small relative to $x_m$ (`[x_m, x_M] = [1, 1001/1000]`,
     `q_0 = 1/1000`). Disproved under all standing hypotheses for all measurable $[x_m, x_M]^n$-valued
     estimators in `Papers.arxiv_2501_11860.thm1_constrained_counterexample` and explicitly for a
     measurable known-$k(n)$ constrained BD-QMAP minimizer in
     `Papers.arxiv_2501_11860.thm1_constrained_bdqmap_counterexample` (`MSEBound.lean`). Consistent
     with Section 4.2 (`main.tex:594-767`), Section 5.2 (`main.tex:926-929`), and Figure 2
     (`main.tex:956`), the proof bounds the unconstrained Genie-Aided ML despeckler
     `genieMLEstimator`, formalized in `Papers.arxiv_2501_11860.thm_MSE_lower_bound` (with
     explicit domain/totalization guards `0 < ε < 1`, `1 ≤ n q_0 (1 - ε)`, and `1 ≤ n q_0 ε`
     ensuring `⌊n q_0 (1 ± ε)⌋₊ ≥ 1`, `t_1 > 0`, `t_2 > 0`, and `1 - ε > 0` in `upsilonTerm`),
     `Papers.arxiv_2501_11860.thm_MSE_lower_bound_sharp` (untruncated bound for all `n ≥ 1`
     without `ε`), `Papers.arxiv_2501_11860.thm_MSE_lower_bound_renewal`, and
     `Papers.arxiv_2501_11860.cor_mse_bound_convergence` (discharging all `ε_n = (n q_0)^{-1/4}`
     guards eventually). Both the sharpened `T = 1, 2` linear constant `c_1 = 3 - √(2 / π) - √π`
     (`Papers.arxiv_2501_11860.thm1_c1_gamma_eval`, since `Γ(3/2) = √π / 2`) and the printed
     constant `3 - √(2 / π) - 2 √π` (`Papers.arxiv_2501_11860.thm_MSE_lower_bound_paper_c1`), as
     well as the printed Corollary 1 `- q_0^2 c_2` sign (`main.tex:404` vs `+ q_0^2 c_2` at
     `main.tex:350`, `cor1_paper_lt_sharp`), are proved.
5. **Fidelity sum lower limit in the Section 5.1 BD-QMAP$_b$ display (vs. Eq. (3) in Section 2)**:
   - The unnumbered BD-QMAP$_b$ optimization display in Section 5.1 begins the sum at $i = k$,
     dropping the first $k - 1$ log-likelihood fidelity terms whenever $k \ge 2$, whereas the
     surrounding text defines BD-QMAP$_b$ by restricting Eq. (3) to $\mathcal{X}_b^n$ across all
     $n$ observations. Disproved for both unit weights and genuine `qmapWeights` in
     `Papers.arxiv_2501_11860.eq_qmap_b_despeckle_index_counterexample` and
     `Papers.arxiv_2501_11860.eq_qmap_b_despeckle_index_qmapWeights_counterexample`, and
     reconciled in `Papers.arxiv_2501_11860.trellisObj_eq_prefix_add_trellisTailObj`,
     `Papers.arxiv_2501_11860.bdqmapDiscreteObj_eq_trellisObj`,
     `Papers.arxiv_2501_11860.viterbiCost_min_eq_bdqmapDiscreteObj_min`, and
     `Papers.arxiv_2501_11860.viterbiCost_min_eq_bdqmapDiscreteObj_qmapWeights_min`
     (`ViterbiTrellis.lean`).
6. **Finite-$b$ first quantization cell $(x_m, x_m + 2^{-b})$ in Section 3.1 (`main.tex:294-314`)**:
   - At finite quantization precision $b$, every $u \in (x_m, x_m + 2^{-b})$ quantizes to
     $[u]_b = x_m$ and incurs zero regularization penalty in `bdqmapQuantizedObj`, so any
     $|Y_i| \in (x_m, x_m + 2^{-b})$ achieves strictly smaller objective at $|Y_i|$ than at $x_m$
     (`Papers.arxiv_2501_11860.memoryless_small_b_interior_gap`), matching the paper's `"assuming
     that b is large"` qualification (`main.tex:305`). Exact `IsBdqmapMinimizer` optimality of
     `memorylessSymbolEstimator` holds over `([x_m, x_M) \ (x_m, x_m + 2^{-b}))^n`
     (`Papers.arxiv_2501_11860.memorylessSymbolEstimator_minimizes_bdqmapQuantizedObj`) and over the
     full finite $b$-bit quantized grid `Xb^n` without any excluded cell
     (`Papers.arxiv_2501_11860.memorylessSymbolEstimator_minimizes_on_quantizedSet`). Over the full
     un-excised domain `[x_m, x_M)^n`, `memorylessSymbolEstimator` achieves `O(2^{-b})`
     near-optimality (`Papers.arxiv_2501_11860.memorylessSymbolEstimator_nearOptimal_Ico`), and for
     $M = 2^b$ and sufficiently large $b$ the first-cell observation restriction `hy_dom` holds
     automatically for all $|Y_i| \in [x_m, x_M)$
     (`Papers.arxiv_2501_11860.memoryless_hy_dom_of_large_b`, `MemorylessThresholding.lean`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Quantization.lean` | `b`-bit quantization (`quantize`, `quantizedSet`), `k`-th order empirical distribution (`empDist`), speckle Gaussian log-likelihood (`hasLaw_mul_stdGaussian_pi`, `neg_log_gaussianPDFReal_prod_eq`), BD-QMAP and BD-QMAP$_b$ objectives (`bdqmapQuantizedObj`, `bdqmapObj`, `IsBdqmapMinimizer`, `IsBdqmapDiscreteMinimizer`, `bdqmapMinimizer_le_discreteMinimizer`, and `nonvacuity_bdqmapMinimizer_le_discreteMinimizer`). |
| `ViterbiTrellis.lean` | Finite-state trellis decomposition (`trellisObj`, `trellisTailObj`, `trellisObj_eq_prefix_add_trellisTailObj`, `bdqmapDiscreteObj_eq_trellisObj`), index-range counterexamples for the Section 5.1 BD-QMAP$_b$ display (`eq_qmap_b_despeckle_index_counterexample`, `eq_qmap_b_despeckle_index_qmapWeights_counterexample`), and exact Viterbi dynamic programming optimality (`viterbiCost_min_eq_trellisObj_min`, `viterbiCost_min_eq_bdqmapDiscreteObj_min`, `viterbiCost_min_eq_bdqmapDiscreteObj_qmapWeights_min`). |
| `MemorylessThresholding.lean` | Structured memoryless `k = 1` source (`memorylessAtomMixture`, `memoryless_k1_cell_probs`, `memoryless_k1_cell_probs_pos`, `memoryless_k1_regularizer_eq`, `memoryless_bdqmapQuantizedObj_eq`), thresholding interval (`thresholdInterval`, `memorylessSymbolObj`, `memorylessSymbolEstimator`, `memorylessSymbolEstimator_isMinimizer`, `memorylessSymbolEstimator_isMinimizer_Icc`), large-`b` `γ(b) = O(1/b)` and penalty convergence (`memoryless_gamma_isBigO`, `memorylessPenalty_tendsto`), global BD-QMAP optimality bridge (`memorylessSymbolEstimator_minimizes_bdqmapQuantizedObj`, `nonvacuity_memorylessSymbolEstimator_minimizes_bdqmapQuantizedObj`), full-domain `O(2^{-b})` near-optimality (`memorylessSymbolEstimator_nearOptimal_Ico`), discrete-grid optimality (`memorylessSymbolEstimator_minimizes_on_quantizedSet`), large-`b` first-cell discharge (`memoryless_hy_dom_of_large_b`), and finite-`b` interior gap (`memoryless_small_b_interior_gap`). |
| `GeometricTail.lean` | Positive-support `Geometric(q_0)` measure (`ProbabilityTheory.shiftedGeometricMeasure`), moment generating function (`mgf_shiftedGeometricMeasure`), Lemma 2 Chernoff bounds (`geometric_sum_ge_tail`, `geometric_sum_le_tail`, `geometric_sum_two_sided_tail`), and binomial jump-count tails (`binomial_ge_eq_sum_shiftedGeometric`, `binomial_jumpCount_ge_tail`, `binomial_jumpCount_le_tail`, `eq_P_Ec_2_counterexample`). |
| `ChiStirling.lean` | Single-segment ML speckle MSE (`speckleSegmentMSE`, `speckleSegmentMSE_eq`), Robbins' two-sided Gamma bounds (`robbins_gamma_bounds`, `gamma_ratio_le_robbins`, `speckleSegmentMSE_ge_robbins`), and `1 / 4 + O(T⁻¹)` tail asymptotics (`robbins_asymptotic_quarter`). |
| `MarkovOptimization.lean` | Stationary reversible 1-Markov atom-mixture kernel (`markovAtomKernel`, `isReversible_markovAtomKernel`, `invariant_markovAtomKernel`, `hasLaw_markovPair_of_markovChainLaw`), `k = 2` quantized cell probabilities & jump-count regularizer (`markov_k2_cell_probs`, `markov_k2_regularizer_eq_jumpCount`, `markov_k2_bdqmapQuantizedObj_eq`), Eq. (5) counterexamples (`eq_QMAP_Markov_main_eta_counterexample`, `eq_QMAP_Markov_main_argmin_counterexample`), and segment run decomposition (`exists_runDecomposition`). |
| `MarkovSegmentReduction.lean` | Scalar segment minimization (`scalar_segObj_ge_unconstrained`, `scalar_segObj_ge_clamped`), repaired Lemma 1 (`lemma1_unconstrained_repaired`, `lemma1_interval_repaired`), BD-QMAP bridges (`bdqmapQuantizedObj_markov_eq`, `lemma1_markov_unconstrained_bridge`, `lemma1_markov_interval_bridge`, `lemma1_markov_quantizedGrid_bridge`, `nonvacuity_lemma1_markov_quantizedGrid_bridge`), and three Lemma 1 counterexamples (`lemma1_unquantized_counterexample`, `lemma1_missing_eta_counterexample`, `lemma1_unclamped_support_counterexample`). |
| `RenewalCoupling.lean` | Geometric segment-MSE series bounds (`tsum_speckleSegmentMSE_geom_ge`, `tsum_speckleSegmentMSE_geom_le`) and deterministic coin-flip run decomposition of randomized Markov chains (`boolRuns`, `chainOfBool`, `exists_piecewiseConstSeq_chainOfBool`, `randomizedChain_eq_chainOfBool`). |
| `PrefixRenewal.lean` | Injective prefix renewal coupling on finite Bernoulli sequences (`bernoulli_segMSE_sum_ge`) and Chernoff-truncated geometric segment-MSE lower bound (`truncated_geom_segMSE_sum_ge`). |
| `RenewalMSE.lean` | Genie-Aided ML estimator (`genieMLEstimator`, `genieML_pathMSE_eq`, `genieMLEstimator_minimizes_fixedPartition_nll`), exact Fubini/Bernoulli MSE identity (`genieML_mse_eq_bernoulli`), `Binomial(n - 1, q_0)` jump-count law (`hasLaw_jumpCount_markovChain`), canonical Markov-speckle process (`exists_canonicalMarkovSpeckleProcess`), and support-constrained MSE upper bound (`constrained_estimator_mse_le`). |
| `BernoulliAsymptotics.lean` | Segment-MSE Cauchy-Schwarz subadditivity (`speckleSegmentMSE_subadditive`), Fekete block-splitting lower bound (`bernoulli_segMSE_ge_limit`), and Corollary 1 `O(n^{-1/4})` asymptotics of `υ_n` (`upsilonTerm_isBigO`, `cor_log_bound`, `cor_omega1`, `cor_omega2`). |
| `MSEBound.lean` | Repaired Theorem 1 (`thm_MSE_lower_bound`, `thm_MSE_lower_bound_paper_c1`, `thm_MSE_lower_bound_renewal`, `thm_MSE_lower_bound_sharp`), Corollary 1 (`cor_mse_bound_convergence`), Robbins tail evaluation (`integral_robbinsTailTerm_shiftedGeometricMeasure`), joint-hypothesis witness (`nonvacuity_thm_MSE_lower_bound`), and support-constrained / known-`k(n)` BD-QMAP counterexamples (`thm1_constrained_counterexample`, `thm1_constrained_bdqmap_counterexample`). |

## Source & Attribution

- **Title**: *Bayesian Despeckling of Structured Sources*
- **Author(s)**: Ali Zafari, Shirin Jalali
- **Copyright**: Copyright © 2025 Ali Zafari, Shirin Jalali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11860 (`arXiv:2501.11860v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
