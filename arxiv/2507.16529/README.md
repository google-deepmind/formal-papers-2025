# Bayesian Causal Discovery: Posterior Concentration and Optimal Detection (`arXiv:2507.16529v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bayesian causal discovery: Posterior concentration and optimal detection*
- **Author(s)**: Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, Urbashi Mitra
- **Copyright**: Copyright © 2025 Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, Urbashi Mitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16529 (`arXiv:2507.16529v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation (`README.md`, including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all theoretical definitions, constructions, lemmas, propositions, theorems, and proofs in `arXiv:2507.16529v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Section 2 (Bayesian Linear Causal Model & Exact Marginalization)**: DAG space $\mathcal{G}_d$, matrix parameterizations $m(S, \mathbf{w})$ and $M(S, X)$, nilpotency and unipotent invertibility of $I - A$, equivariant Gaussian SEM laws, Peters–Bühlmann equal-variance identifiability, causal minimality, exact Gaussian marginalization of $\pi(S \mid \mathbf{X}^n)$, and full conditional parameter density $\pi(\mathbf{w} \mid S, \mathbf{X}^n)$.
- **Section 3 & Appendix A (Binary Linear Causal Model)**: Exact Gaussian SEM KL divergence $D(P_{S'} \| P_S) = \frac{1}{2}[\|(I - S)(I - S')^{-1}\|_F^2 - d]$, sharp minimum divergence $\min_{S \neq G} D(P_G \| P_S) = 1/2$ for $2 \le d$, and almost-sure exponential posterior concentration $\pi(S^* \mid \mathbf{X}^n) = 1 - \exp(-n/2 + O(\sqrt{n \log \log n}))$.
- **Section 4 & Appendices B–C (General Linear Causal Model)**: Neumann-series $L^2$-operator norm bounds, classical least-squares projection and uniqueness (`argmin`), almost-sure law of the iterated logarithm asymptotics for $\Sigma_w^{(j)}(S, \mathbf{X}^n)$, $T^{(j)}(S, \mathbf{X}^n)$, and $\mu_w^{(j)}(S, \mathbf{X}^n)$, posterior log-odds asymptotics for non-subgraphs and single-edge supergraphs, almost-sure exponential posterior concentration for maximal DAGs ($2 \le d$), and almost-sure consistency with $\Omega(n^{-1/2})$ lower-rate tail bounds for non-maximal DAGs.
- **Section 5 (Neyman–Pearson Optimal Edge Detection)**: Undirected skeleton $\boldsymbol{\chi}(S) = S + S^\top$, false positive and false negative error rates $\varepsilon_n^+, \varepsilon_n^-$, conditional mixture probability measures and Lebesgue densities $p_{ij,n}, q_{ij,n}$, and equivalence between the likelihood-ratio optimal detector and the posterior edge-absence threshold test.
- **Section 6 & Joint-Hypothesis Witnesses**: Section 6 consists of numerical Monte Carlo simulation plots; the paper's two concrete three-node benchmark matrices $A_1^*$ (maximal) and $A_2^*$ (non-maximal) in Equations (26)–(27) are formalized as causally minimal examples in `EdgeDetection.lean`, and unconditional joint-hypothesis witnesses instantiating Theorems 1, 2, 3 and Proposition 3 on canonical `Measure.infinitePi` Gaussian SEM processes are formalized in `Witnesses.lean`.

## Formalization Notes

1. **Noise-variance scaling in $T_\infty^{(j)}(S)$ (Section 4, Proposition 1, `arXiv:2507.16529v1`)**:
   Both display formulas for $T_\infty^{(j)}(S)$ in Section 4 (Proposition 1) omit the $\sigma^{-2}$ scaling factor (printing $\sigma^2$ in front of the quadratic form in the first display and omitting $\sigma^{-2}$ in front of the minimum residual variance in the second display), whereas the derivations in Appendix B (Proof of Proposition 1) and Appendix C (Proof of Lemma 4) correctly divide by $\sigma^2$. `Papers.arxiv_2507_16529.limitTBlock` defines $T_\infty^{(j)}(S)$ with $(\sigma^2)^{-1}$. On `CausalDAG 2` with the single-edge DAG $0 \to 1$, weight $1$, and noise scale $\sigma = 2$, `Papers.arxiv_2507_16529.counterexample_limitTBlock_scaling` verifies that `limitTBlock` equals $1$ whereas the unscaled and $\sigma^2$-scaled formulas equal $4$ and $16$, and `Papers.arxiv_2507_16529.disproof_prop1_limitTBlock_scaling` refutes almost-sure convergence of $T^{(1)}(S, \mathbf{X}^n) / n$ to $4$ or $16$ under the i.i.d. Gaussian SEM process `Measure.infinitePi`.

2. **Prior normalization factor, single-edge log-odds shift, and non-maximal convergence-rate prefactor (Section 2.2 / Eq. (8), Lemma 5, and Theorem 3, `arXiv:2507.16529v1`)**:
   Writing the posterior $\pi(S \mid \mathbf{X}^n)$ with $\propto$ in Section 2.2 (Eq. (8)) omits the model-dependent prior normalization factor $\sigma_w^{-\|S\|_0}$ arising from the product of independent $N(0, \sigma_w^2)$ priors over the $\|S\|_0$ active edges of $S$ (`Papers.arxiv_2507_16529.disproof_eq8_unnormalized_posterior_ratio`). Together with the $O(1)$ residual-variance determinant factor in $\frac{1}{2}(\log|\Sigma_w^{(j)}(S^+, \mathbf{X}^n)| - \log|\Sigma_w^{(j)}(S^*, \mathbf{X}^n)|) = -\frac{1}{2}\log n + O(1)$, this shifts the asymptotic log-odds between $S^+$ and $S^*$ in Lemma 5 by $c_0 = \log \kappa$, where
   $$\kappa = \frac{\sigma}{\sigma_w \sqrt{\mathbb{E}\big[(X(k) - \beta^{*\top} P_{j_0}(S^*, X))^2\big]}} > 0.$$
   Consequently, Lemma 5 holds with limiting shift $c_0 = \log \kappa$ (`Papers.arxiv_2507_16529.log_posterior_ratio_non_maximal_ae`, whereas `Papers.arxiv_2507_16529.disproof_lemma5_unit_shift` refutes a zero shift under all paper hypotheses), and in Theorem 3, while $\pi(S^* \mid \mathbf{X}^n) \to 1$ almost surely (`Papers.arxiv_2507_16529.semPosterior_tendsto_one_ae`), the lower bound on $1 - \pi(S^* \mid \mathbf{X}^n)$ holds with leading constant $\kappa$ (`Papers.arxiv_2507_16529.non_maximal_posterior_lower_rate_ae` and `Papers.arxiv_2507_16529.non_maximal_posterior_consistency_and_lower_rate_ae`) rather than identically $1$ for all $\sigma, \sigma_w > 0$. On `CausalDAG 2` with the non-maximal empty DAG $\bot$, `Papers.arxiv_2507_16529.counterexample_non_maximal_kappa_eq_quarter` proves $\kappa = 1/4 < 1$ at $(\sigma, \sigma_w) = (1, 4)$, `Papers.arxiv_2507_16529.counterexample_balanced_sample_rate_lt_one` proves $\sqrt{2m}(1 - \pi(\bot \mid \mathbf{x}_{2m})) \to \sqrt{2}/2 < 1$ on the balanced orthogonal sample sequence $\mathbf{x}_{2m}$, and `Papers.arxiv_2507_16529.disproof_thm3_unit_rate_constant` refutes $(3/4)/\sqrt{n} \le 1 - \pi(\bot \mid \mathbf{X}^n)$ almost surely eventually under the i.i.d. Gaussian SEM process.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_16529.lean` | Root umbrella importing all ten formalization submodules |
| `Papers/arxiv_2507_16529/Model.lean` | DAG space `CausalDAG d`, `adjMatrix`, `semMatrix`, `parentVec`, `weightMatrix`, `IsMaximal`, nilpotency, `semLaw`, identifiability (`eq_of_semLaw_eq`), and `IsCausallyMinimal` |
| `Papers/arxiv_2507_16529/Posterior.lean` | `semLikelihood`, `weightPriorPDF`, `semPosteriorPrecisionBlock`, `semPosteriorSigmaBlock`, `semPosteriorBBlock`, `semPosteriorMuBlock`, `semPosteriorTBlock`, `semMarginalLikelihood_eq`, `semWeightPosteriorPDF_eq`, and `semPosterior` |
| `Papers/arxiv_2507_16529/BinaryCase.lean` | `binaryPosterior`, `frobeniusSq`, `toReal_klDiv_semLaw`, `sInf_frobeniusSq_adjMatrix_eq`, `sInf_klDiv_semLaw_adjMatrix_eq`, `binaryPosterior_concentrates_ae`, and `binaryPosterior_concentrates_ae_of_hasLaw` |
| `Papers/arxiv_2507_16529/Asymptotics.lean` | `isUnit_one_sub_of_opNorm_lt_one`, `opNorm_inv_one_sub_le`, `opNorm_inv_one_sub_sub_one_le`, `integral_sub_inner_sq_eq`, `integral_sub_inner_sq_eq_min_iff`, `tendsto_nsmul_semPosteriorSigmaBlock_ae`, `exists_abs_semPosteriorTBlock_sub_le_ae`, `tendsto_semPosteriorMuBlock_ae`, `isLeast_and_unique_limitMuBlock`, and `limitMuBlock_eq_true_weights` |
| `Papers/arxiv_2507_16529/GeneralLogOdds.lean` | `log_semPosterior_div_eq`, `semPosterior_eq_inv_one_add_sum`, `sum_limitTBlock_sub_self_eq_neg_klDiv`, `klDiv_limitSemMatrix_pos_of_not_le`, `log_posterior_ratio_not_le_ae`, `addParentResidualVar`, `addParentResidualVar_pos`, and `log_posterior_ratio_non_maximal_ae` |
| `Papers/arxiv_2507_16529/GeneralCase.lean` | `maximal_posterior_concentrates_ae`, `semPosterior_tendsto_one_ae`, `non_maximal_posterior_lower_rate_ae`, and `non_maximal_posterior_consistency_and_lower_rate_ae` |
| `Papers/arxiv_2507_16529/EdgeDetection.lean` | `undirectedSupport`, `falsePositiveRate`, `falseNegativeRate`, `lintegral_nullEdgeMixtureDensity_eq`, `lintegral_altEdgeMixtureDensity_eq`, `posteriorEdgeAbsentProb`, `optimalDetector_iff_posteriorEdgeAbsentProb`, `exampleMaximalDAG3`, and `exampleNonMaximalDAG3` |
| `Papers/arxiv_2507_16529/Witnesses.lean` | Canonical i.i.d. Gaussian SEM process `semProcessMeasure` and unconditional joint-hypothesis witnesses for Theorems 1, 2, 3 and Proposition 3 |
| `Papers/arxiv_2507_16529/Counterexamples.lean` | Genuine-carrier counterexamples and refutations on `CausalDAG 2` for Proposition 1 scaling, Eq. (8) normalization, and balanced-sample non-maximal rate `κ < 1` |
| `Papers/arxiv_2507_16529/RateCounterexamples.lean` | Probabilistic i.i.d.-Gaussian refutations on `CausalDAG 2` for Lemma 5 (`disproof_lemma5_unit_shift`) and Theorem 3 (`disproof_thm3_unit_rate_constant`) |

A reusable library module `PaperLib/Probability/Concentration/SubGammaLil.lean` provides the scalar and multivariate Gaussian quadratic-form upper laws of the iterated logarithm used in the asymptotic concentration proofs.

## Statement Correspondence

| Source Reference | Lean Declaration (`Papers.arxiv_2507_16529`) |
| :--- | :--- |
| Section 2.1 (Eqs. (1)–(3)) | `CausalDAG`, `CausalDAG.semMatrix`, `CausalDAG.weightMatrix`, `semLaw`, `eq_of_semLaw_eq`, `IsCausallyMinimal` |
| Section 2.2 (Eqs. (4)–(8)) | `semPosteriorPrecisionBlock`, `semPosteriorBBlock`, `semPosteriorMuBlock`, `semPosteriorTBlock`, `semMarginalLikelihood_eq`, `semWeightPosteriorPDF_eq`, `semPosterior` |
| Theorem 1 | `binaryPosterior_concentrates_ae`, `binaryPosterior_concentrates_ae_of_hasLaw` |
| Lemma 1 & Lemma 3 | `toReal_klDiv_semLaw_adjMatrix`, `toReal_klDiv_semLaw` |
| Lemma 2 | `exists_adjMatrix_frobeniusSq_eq_add_one`, `sInf_frobeniusSq_adjMatrix_eq`, `sInf_klDiv_semLaw_adjMatrix_eq` |
| Proposition 1 | `tendsto_nsmul_semPosteriorSigmaBlock_ae`, `exists_abs_semPosteriorTBlock_sub_le_ae` |
| Proposition 2 (Eq. (16)) | `tendsto_semPosteriorMuBlock_ae`, `isLeast_and_unique_limitMuBlock`, `limitMuBlock_eq_true_weights` |
| Lemma 4 | `log_posterior_ratio_not_le_ae` |
| Lemma 5 | `log_posterior_ratio_non_maximal_ae` |
| Theorem 2 | `maximal_posterior_concentrates_ae` |
| Theorem 3 | `semPosterior_tendsto_one_ae`, `non_maximal_posterior_lower_rate_ae`, `non_maximal_posterior_consistency_and_lower_rate_ae` |
| Proposition 3 | `lintegral_nullEdgeMixtureDensity_eq`, `lintegral_altEdgeMixtureDensity_eq`, `optimalDetector_iff_posteriorEdgeAbsentProb` |
| Lemma 6 | `integral_sub_inner_sq_eq`, `isLeast_integral_sub_inner_sq`, `integral_sub_inner_sq_eq_min_iff` |
| Lemma 7 | `opNorm_inv_one_sub_le`, `opNorm_inv_one_sub_sub_one_le` |
