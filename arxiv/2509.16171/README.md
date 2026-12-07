# Analyzing and Improving a Classical Betti Number Estimation Algorithm (`arXiv:2509.16171v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Julien Sorci, *"Analyzing and improving a classical Betti
number estimation algorithm"* (`arXiv:2509.16171v1`). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2509_16171`.

## Source & Attribution

- **Title**: *Analyzing and improving a classical Betti number estimation algorithm*
- **Author(s)**: Julien Sorci
- **Copyright**: Copyright © 2025 Julien Sorci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16171 (`arXiv:2509.16171v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **Mathlib**: `Geometry.PreAbstractSimplicialComplex` / `Geometry.AbstractSimplicialComplex`,
  `SimpleGraph.IsClique`, `Matrix.IsHermitian.spectral_theorem`,
  `Real.geom_mean_le_arith_mean_weighted`, `ProbabilityTheory.variance`,
  `ProbabilityTheory.HasSubgaussianMGF`, `ProbabilityTheory.bernoulliMeasure`,
  `ProbabilityTheory.binomial`, `SimpleGraph.measurable_iff_adj`.
- **Cslib**: `Cslib.Probability.PMF.uniformOfFintype` (`ImprovedAlgorithm.lean`).
- **CslibFrontier**: `Cslib.Probability.MarkovChain` (`Defs.lean`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2509_16171.Defs` | Simplicial complexes, clique complex, `KSimplex`, boundary & Laplacian operators, Betti numbers, `k`-simplex graph `G(S_k)`, matrix `H`, path Markov chain (`Cslib.Probability.MarkovChain`), `pathMeasure`, `pathEstimator` (`f_k`), and `IsEpsEtaEstimate`. |
| `Papers.arxiv_2509_16171.Laplacian` | `∂_k ∘ ∂_{k+1} = 0`, Hodge theorem (`β_k = dim ker Δ_k`), Theorem 1 (`thm_lap_entries`), spectral bounds `0 ≤ Δ_k ≤ n I`, eigenvalues of `H` in `[0, 1]`, and normalized trace in `[0, 1]`. |
| `Papers.arxiv_2509_16171.MarkovChain` | Unbiasedness `\mathbb{E}[f_k] = \frac{1}{|S_k|}\mathrm{tr}(H^\ell) \in [0, 1]`, Theorem 4 (column `1`-norm, repaired transition matrix + counterexample, degree bounds), and column `1`-norm upper bounds. |
| `Papers.arxiv_2509_16171.VarianceBounds` | Theorems 2 and 3 (Hoeffding & Chebyshev), Theorem 5 (second-moment & variance bounds, Chebyshev sample complexity), symmetrized spectral lower bound, Corollary 6, and Corollary 7 (with counterexample & repair). |
| `Papers.arxiv_2509_16171.Examples` | Example 1 (complete `(k + 1)`-partite graph), Example 2 (disjoint union of `(k + 1)`-cliques), and Corollary 7 joint-hypothesis witness. |
| `Papers.arxiv_2509_16171.ImprovedAlgorithm` | Algorithm 1 (`CBNE`), Lemma 8 (with counterexample & sharp repairs), Algorithm 2 (`CBNE-Var`), and Theorem 9 (unconditional correctness & sample complexity). |
| `Papers.arxiv_2509_16171.RandomGraphs` | Independent-edge random graph measure on `SimpleGraph (Fin n)`, disjoint-edge mutual independence, clique conditioning, and multiplicative Chernoff lower-tail bound. |
| `Papers.arxiv_2509_16171.MultipartiteER` | Definition 3 (`G_{n,k,p}`), Lemma 10 (conditional binomial degree law), and finite-`n` Lemma 11 degree-concentration bounds. |
| `Papers.arxiv_2509_16171.MultipartiteVariance` | Greedy nonemptiness of `S_k`, asymptotic Lemma 11, Theorem 12 (fixed-`\ell` and growing-`\ell`), Example 3 (with counterexample & repair), and Theorem 12 witness. |
| `Papers.arxiv_2509_16171.GeneralER` | Definition 4 (`G_{n,p}`), Lemma 13 (`deg(σ) - d_up(σ)` decomposition, mutual independence, and 3-point law), and Lemma 14 (conditional expectation & Hoeffding concentration). |
| `Papers.arxiv_2509_16171.GeneralERComplexity` | Theorem 15 (refutation for `2^{4/3} > 5/2` and both sharp repairs) and Theorem 15 joint-hypothesis witness. |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2509_16171`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (`(\epsilon, \eta)`-estimate, L121–127) | `IsEpsEtaEstimate`, `isEpsEtaEstimate_iff` |
| Eq. (1) (`(\epsilon, \eta)`-estimate inequality, L123–126) | `IsEpsEtaEstimate`, `isEpsEtaEstimate_iff` |
| Hodge theorem & normalized Betti number (L114–120, 128–132) | `boundaryMapC_comp_succ`, `ker_combLaplacianC_eq_inf`, `bettiNumber_eq_finrank_ker_combLaplacianC`, `normalizedBettiNumber` |
| Theorem 1 (combinatorial Laplacian entries, L134–144) | `thm_lap_entries`, `laplacianMatrix_apply_diag`, `laplacianMatrix_apply_adj`, `laplacianMatrix_apply_other` |
| Spectral bounds & unbiasedness of `f_k` (L146–169) | `laplacianMatrix_quad_nonneg`, `laplacianMatrix_quad_le_n`, `matrixH_eigenvalues_mem_Icc`, `normalizedTrace_matrixH_pow_mem_Icc`, `expectation_pathEstimator_eq_normalizedTrace`, `expectation_pathEstimator_mem_Icc` |
| Algorithm 1 (`CBNE`, L171–184, 212) | `simplexMarkovChain`, `pathMeasure`, `pathEstimator`, `cbneMeanEstimator`, `abs_pathEstimator_le`, `cbne_hoeffding_isEpsEtaEstimate` |
| Theorem 2 (Hoeffding inequality, L188–194) | `hoeffding_inequality`, `hoeffding_iid_mean` |
| Theorem 3 (Chebyshev inequality, L196–202) | `chebyshev_inequality`, `chebyshev_strict_lt`, `isEpsEtaEstimate_iid_mean_of_chebyshev` |
| Problem (second-moment bounds, L215–217) | Addressed by `secondMoment_ge_lower_bound`, `secondMoment_le_upper_bound`, `secondMoment_le_general`, `secondMoment_le_cliqueComplex` |
| Definition 2 (`k`-simplex graph `G(S_k)`, L224–226) | `simplexGraph`, `simplexGraph_adj_iff`, `simplexDeg`, `minSimplexDeg`, `maxSimplexDeg` |
| Theorem 4 (Markov chain & simplex graph properties, L230–248) | `colOneNormH_eq`, `transitionMatrix_eq`, `transitionMatrix_literal_formula_counterexample`, `simplexDeg_le_general`, `maxSimplexDeg_le_general`, `simplexDeg_le_cliqueComplex`, `maxSimplexDeg_le_cliqueComplex` |
| Theorem 5 (second-moment & variance bounds, L274–285) | `secondMoment_ge_lower_bound`, `secondMoment_le_upper_bound`, `variance_pathEstimator_le_upper_bound`, `cbne_chebyshev_sample_complexity` |
| Example 1 (complete `(k + 1)`-partite graph, L321–332) | `completeKPartiteGraph`, `completeKPartite_hasComplexDim`, `completeKPartite_upDegree_eq_zero`, `completeKPartite_simplexDeg_eq`, `completeKPartite_colOneNormH`, `completeKPartite_secondMoment_bounds` |
| Example 2 (disjoint union of `(k + 1)`-cliques, L334–341) | `disjointCliqueUnionGraph`, `disjointCliqueUnion_hasComplexDim`, `disjointCliqueUnion_secondMoment_eq` |
| Corollary 6 (L346–355) | `colOneNormH_le_k_add_two`, `colOneNormH_le_n`, `colOneNormH_cliqueComplex_le`, `colOneNormH_cliqueComplex_le_two`, `secondMoment_le_general`, `secondMoment_le_cliqueComplex` |
| Corollary 7 (asymptotic variance bounds, L370–375) | `secondMoment_bounds_of_dim_eq`, `variance_le_of_dim_eq`, `cor_var_bounds_asymp_counterexample`, `cor_var_bounds_asymp`, `witness_cor_var_bounds_asymp` |
| Lemma 8 (Stage-1 variance estimation samples, L397–407) | `varianceBoundMean`, `uniformSimplexMeasure`, `varianceBoundEstimator`, `lem_betti2_num_samples_counterexample`, `varianceBoundEstimator_isEpsEtaEstimate_of_lt_half`, `varianceBoundEstimator_isEpsEtaEstimate` |
| Algorithm 2 (`CBNE-Var`, L462–480) & Theorem 9 (L425–435) | `cbneVarSimplexSamples`, `cbneVarPathSamples`, `cbneVarOutputMeasure`, `cbneVar_isEpsEtaEstimate`, `cbneVar_continuous_tradeoff`, `cbneVar_sampleComplexity_of_good_event`, `cbneVar_expected_sampleComplexity`, `cbneVar_sampleComplexity_general`, `cbneVar_sampleComplexity_clique` |
| Definition 3 (`G_{n,k,p}`, L494–497) | `multipartiteEdgeProb`, `multipartiteERMeasure`, `IsKPartiteGraph`, `IsTransversal`, `multipartiteER_prob_isKPartiteGraph`, `multipartiteER_prob_isClique` |
| Lemma 10 (L501–506) | `multipartiteER_cond_simplexDeg_eq_binomial` |
| Lemma 11 (multipartite degree concentration, L523–526) | `multipartiteER_prob_exists_low_deg_le`, `multipartiteER_prob_exists_low_deg_le_general`, `multipartiteER_prob_empty_kSimplices_le`, `multipartiteER_almostAlways_minDeg_ge_of_delta`, `multipartiteER_almostAlways_minDeg_ge` |
| Theorem 12 (exponential variance on `G_{n,k,p}`, L561–567) | `multipartiteER_almostAlways_variance_exponential_fixed_ell`, `multipartiteER_almostAlways_variance_exponential_as_ell`, `witness_multipartite_theorem12` |
| Example 3 (L589–594) | `one_sub_inv_pow_lt_exp_neg_one`, `one_sub_inv_pow_ge_quarter`, `example_multipartite_exp_variance_exists` |
| Definition 4 (`G_{n,p}`, L601–604) | `erdosRenyiMeasure`, `erdosRenyi_prob_isClique` |
| Lemma 13 (`deg(σ) - d_up(σ)` distribution, L608–615) | `isAllButOneAdj`, `isAllAdj`, `erVertexContrib`, `simplexDeg_sub_upDegree_eq_sum_erVertexContrib`, `generalER_erVertexContrib_iIndepFun`, `generalER_erVertexContrib_prob_one`, `generalER_erVertexContrib_prob_neg_one`, `generalER_erVertexContrib_prob_zero`, `generalER_cond_erVertexContrib_law` |
| Lemma 14 (general Erdős–Rényi degree concentration, L629–640) | `generalER_erVertexContrib_integral`, `generalER_cond_expectation_deg_sub_upDegree`, `generalER_prob_exists_dev_ge_le`, `generalER_almostAlways_deg_sub_upDegree_near_mean` |
| Theorem 15 (L670–672) | `two_rpow_four_thirds_gt_five_halves`, `cbneVar_clique_not_O_two_point_five_pow`, `generalER_almostAlways_secondMoment_le`, `generalER_almostAlways_cbneVar_sampleComplexity`, `witness_generalER_theorem15` |

## Formalization Notes

During formalization of `arXiv:2509.16171v1`, local adjustments, domain clarifications, and sharp
repairs were made to several statements in the source preprint; in every case all downstream
results remain valid and are proved unconditionally under standard Lean axioms, alongside explicit
compiling counterexamples to the literal unadjusted wording where applicable:

1. **Algorithm 1, Hoeffding factor `2` (`main.tex:177, 212`)**:
   Algorithm 1 (`main.tex:177`) and the discussion at `main.tex:212` write
   `N_p = \frac{\ln(2/\eta)}{\epsilon^2} C^{2\ell}` (using `\max(f_k)^2` rather than
   `(\max(f_k) - \min(f_k))^2`). Because `f_k(\overline{\sigma}) \in [-C^\ell, C^\ell]` has
   interval width `2 C^\ell`, Hoeffding's inequality (`Theorem 2`, `main.tex:188-194`) gives the
   tail bound `2 \exp(-2 N_p \epsilon^2 / (2 C^\ell)^2) = 2 \exp(-N_p \epsilon^2 / (2 C^{2\ell}))`.
   Requiring this bound to be strictly less than `\eta` (Definition 1, `main.tex:125`) yields
   `2 C^{2\ell} \epsilon^{-2} \ln(2/\eta) < N_p`
   (`Papers.arxiv_2509_16171.cbne_hoeffding_isEpsEtaEstimate`).

2. **Theorem 4(b), diagonal transition probability (`main.tex:242`)**:
   The display writes `P_{\sigma\sigma} = \frac{n - d_{\mathrm{up}}(\sigma) - k}{n + \deg(\sigma) - d_{\mathrm{up}}(\sigma) - k - 1}`,
   omitting the `- 1` in the numerator coming from `(I - \frac{1}{n}\Delta_k)_{\sigma\sigma} = 1 - \frac{1}{n}(d_{\mathrm{up}}(\sigma) + k + 1)`
   (Theorem 1, `main.tex:137`, and the paper's own proof at `main.tex:264`). With the `- 1` omitted,
   the row sum exceeds `1` whenever the denominator `n + \deg(\sigma) - d_{\mathrm{up}}(\sigma) - k - 1`
   is positive — in particular whenever `d_{\mathrm{up}}(\sigma) + k + 1 < n` (which is exact for
   denominator positivity, since `d_{\mathrm{up}}(\sigma) + k + 1 = n` forces `\deg(\sigma) = 0`
   and a zero denominator; concrete counterexample on the single-edge complex with `n = 3, k = 1`:
   `Papers.arxiv_2509_16171.transitionMatrix_literal_formula_counterexample`). The exact formula
   `P_{\sigma\sigma} = \frac{n - d_{\mathrm{up}}(\sigma) - k - 1}{n + \deg(\sigma) - d_{\mathrm{up}}(\sigma) - k - 1}`
   is proved under `d_{\mathrm{up}}(\sigma) + k + 1 < n` in
   `Papers.arxiv_2509_16171.transitionMatrix_eq`.

3. **Corollary 7, asymptotic variance lower bound (`main.tex:374, 385`)**:
   The statement deduces `\mathrm{Var}[f_k] \in \Omega((1 + \delta(S_k)/n)^\ell)` from
   `\dim(\Gamma) = k` and `k \in o(n)` alone. However, when `\delta(S_k) = 0`, the variance can
   vanish identically while `(1 + \delta(S_k)/n)^\ell = 1` (counterexample on a single `1`-simplex
   in `Fin n` for every `n \ge 3`:
   `Papers.arxiv_2509_16171.cor_var_bounds_asymp_counterexample`). The second-moment lower bound
   `\mathbb{E}[|f_k|^2] \in \Omega((1 + \delta(S_k)/n)^\ell)` holds unconditionally, and adding the
   condition `\delta(S_k) \in \Omega(n)` noted in the paper's subsequent remark (`main.tex:385`)
   together with `\ell \ge 1` (since for `\ell = 0`, `f_k \equiv 1` has zero variance) yields the
   variance lower bound (`Papers.arxiv_2509_16171.cor_var_bounds_asymp`, with non-degenerate witness
   `Papers.arxiv_2509_16171.witness_cor_var_bounds_asymp`).

4. **Lemma 8 & Theorem 9, Stage-1 threshold and integer sample rounding (`main.tex:399, 428, 432, 468, 473`)**:
   Lemma 8 (`main.tex:399`) asserts that `N_s \ge (C^{2\ell}/\epsilon)^2 \ln(1/\eta)` suffices for
   `\hat{V}` to be an `(\epsilon, \eta)`-estimator for any `\epsilon, \eta > 0`. When
   `\eta \in [1/2, 1)`, the two-sided Hoeffding bound `2 \exp(-2 N_s \epsilon^2 / C^{4\ell})` can
   exceed `\eta` at this threshold, and for `N_s = 1` on the clique complex of `K_3 \sqcup K_2` on
   `Fin 5` with `C = 1`, `\epsilon = 1/25`, `\eta = 999/1000` (where
   `(C^{2\ell}/\epsilon)^2 \ln(1/\eta) = 625 \ln(1000/999) < 1 = N_s`), the failure probability is
   `1 > 999/1000` (`Papers.arxiv_2509_16171.lem_betti2_num_samples_counterexample`). Both natural
   repairs hold: keeping the paper's threshold under `0 < \eta < 1/2`
   (`Papers.arxiv_2509_16171.varianceBoundEstimator_isEpsEtaEstimate_of_lt_half`), or using the
   standard Hoeffding threshold `N_s > \frac{1}{2}(C^{2\ell}/\epsilon)^2 \ln(2/\eta)` for all
   `\epsilon, \eta > 0` (`Papers.arxiv_2509_16171.varianceBoundEstimator_isEpsEtaEstimate`).
   In Algorithm 2 (`main.tex:468, 473`) and Theorem 9 (`main.tex:428, 432`), the real-valued sample
   counts `N_s` and `N_p(\hat{V})` are formalized as natural numbers via `Nat.ceil`
   (`cbneVarSimplexSamples`, `cbneVarPathSamples`), which adds `+ 2` (`1` per ceiling) to the
   good-event and expected total sample complexity upper bounds
   (`Papers.arxiv_2509_16171.cbneVar_sampleComplexity_of_good_event`,
   `Papers.arxiv_2509_16171.cbneVar_expected_sampleComplexity`,
   `Papers.arxiv_2509_16171.cbneVar_sampleComplexity_general`,
   `Papers.arxiv_2509_16171.cbneVar_sampleComplexity_clique`), while Algorithm 2's unconditional
   `(\epsilon, \eta)`-correctness (`Papers.arxiv_2509_16171.cbneVar_isEpsEtaEstimate`) holds
   directly for all `N_s \ge 1` and all `\epsilon, \eta > 0`.

5. **Example 3, direction of the `(1 - 1/k)^k` inequality (`main.tex:590`)**:
   The text writes that for `p = 1 - 1/k`, `p^k \ge 1/e`. In fact `(1 - 1/k)^k < e^{-1}` strictly
   for every positive integer `k \ge 1`
   (`Papers.arxiv_2509_16171.one_sub_inv_pow_lt_exp_neg_one`), while for all `k \ge 2`,
   `(1 - 1/k)^k \ge 1/4` (`Papers.arxiv_2509_16171.one_sub_inv_pow_ge_quarter`), which still gives
   `p^k \in \Omega(1)`. Moreover, using the spectral lower bound
   (`Papers.arxiv_2509_16171.secondMoment_ge_spectral_lower_bound`) with `(118/100)^2 > 1 + e^{-1}`,
   the conclusion of Example 3 — existence of `(k + 1)`-partite graphs on `n` vertices with
   `\mathrm{Var}[f_k] \in \Omega((1 + 1/e)^\ell)` — holds in full for all `k_n \ge 2` with
   `k_n \in o(n / \log n)` (`Papers.arxiv_2509_16171.example_multipartite_exp_variance_exists`).

6. **Theorem 15, Algorithm 2 sample-complexity base on `G_{n,p}` (`main.tex:671, 687`)**:
   Under `k \in o(n / (\log n)^2)` and `p \in o(k^{-1/k})`, the proof correctly establishes that
   the second moment `\mathbb{E}[|f_k|^2]` is almost always at most `2.5^\ell` (in fact
   `(1 + \delta)^{2\ell}` for any `\delta > 0`, `Papers.arxiv_2509_16171.generalER_almostAlways_secondMoment_le`),
   but then states Algorithm 2's sample complexity as `\mathcal{O}(\frac{1}{\eta\epsilon^2} 2.5^\ell)`.
   Because Algorithm 2 for clique complexes (`C = 2`, Theorem 9) takes
   `N_s = \lceil 2^{4\ell/3} \epsilon^{-4/3} \eta^{-2/3} \rceil` Stage-1 samples and
   `2^{4/3} > 5/2` (`(5/2)^3 = 125/8 < 16 = (2^{4/3})^3`,
   `Papers.arxiv_2509_16171.two_rpow_four_thirds_gt_five_halves`), Stage 1 alone is not
   `\mathcal{O}_\ell(\frac{1}{\eta\epsilon^2} 2.5^\ell)`
   (`Papers.arxiv_2509_16171.cbneVar_clique_not_O_two_point_five_pow`). The sharp sample
   complexity achieved by Algorithm 2 on `G_{n,p}` (formalized for `\epsilon, \eta \in (0, 1]` and
   nonempty `S_{k_n}`, witnessed non-vacuous in `Papers.arxiv_2509_16171.witness_generalER_theorem15`)
   is `\mathcal{O}(\frac{1}{\eta\epsilon^2} 2^{4\ell/3})`
   (`Papers.arxiv_2509_16171.generalER_almostAlways_cbneVar_sampleComplexity`), which still
   strictly improves exponentially over `CBNE`'s `4^\ell` bound.
