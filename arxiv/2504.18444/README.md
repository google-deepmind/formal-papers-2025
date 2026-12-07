# Boosting-Enabled Robust System Identification of Partially Observed LTI Systems Under Heavy-Tailed Noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Vinay Kanakeri and Aritra Mitra**, *"Boosting-Enabled Robust System Identification of Partially Observed LTI Systems Under Heavy-Tailed Noise"* (`arXiv:2504.18444v1`).

## Formalization Notes

The notes below record two constant-scaling and parameter-regime discrepancies found during the formalization of `arXiv:2504.18444v1` (Vinay Kanakeri and Aritra Mitra, *"Boosting-Enabled Robust System Identification of Partially Observed LTI Systems Under Heavy-Tailed Noise"*, `arXiv_V1.tex`), together with their compiled Lean 4 probabilistic counterexamples in `Papers/arxiv_2504_18444/Witnesses.lean` and amended statements in `Papers/arxiv_2504_18444/BoostingMain.lean`.

### 1. Lemma 4 (Eq. (14), Section 4, lines 337–365)

- **Source location**: `arXiv_V1.tex`, lines 337–365 (Lemma 4, Eq. (14)).
- **Source statement**: Fixing $q = 1/8$ in Eq. (13) (where $C_1 = 2\sqrt{3} \, T^{1.5}\sqrt{pm}$ and $C_2 = 2\sqrt{3} \, \|F\|_2 T^{2.5}\sqrt{nm}$ are fixed from lines 308–328), Lemma 4 states that for $\delta \in (0, 1)$ and $K \ge \lceil 32 \log(1/\delta) \rceil$, with probability at least $1 - \delta$,
  $$\|\hat{G} - G\| \le \left(\frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\right) \sqrt{\frac{p \log(1/\delta)}{N}}.$$
- **Note**:
  In the proof of Lemma 4 (lines 344–364), the authors set $\varepsilon = \sqrt{8/M} (\sigma_v C_1 + \sigma_w C_2) / \sigma_u$ and $\alpha = 1/4$, so $C_{1/4} = 3 / (2\sqrt{2})$ (`minskerConst_one_fourth`), and prove that with probability at least $1 - \exp(-K/32) \ge 1 - \delta$,
  $$\|\hat{G} - G\|_2 \le \|\hat{G} - G\|_F \le C_{1/4} \sqrt{p} \varepsilon = 3 \left(\frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\right) \sqrt{\frac{p}{M}} = 3 \left(\frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\right) \sqrt{\frac{p K}{N}}$$
  where $N = M K$.
  1. If $K$ is allowed to be an arbitrary integer satisfying $K \ge \lceil 32 \log(1/\delta) \rceil$, then $K / N = 1 / M$ need not be bounded by a multiple of $\log(1/\delta) / N$; one needs $K = \lceil 32 \log(1/\delta) \rceil$ as stated in line 364 of the proof and in Theorem 1 (line 293).
  2. Even when $K = \lceil 32 \log(1/\delta) \rceil$ and $\delta \le e^{-1/32}$, substituting $K = \lceil 32 \log(1/\delta) \rceil$ into $3 \sqrt{p K / N}$ introduces the numerical factor $3 \sqrt{\lceil 32 \log(1/\delta) \rceil / \log(1/\delta)} \ge 3\sqrt{32} = 12\sqrt{2} > 1$, which must either be retained explicitly or absorbed into the universal constants $c_1, c_2$ of $C_1, C_2$ in Eq. (9) of Theorem 1.
- **Compiled probabilistic counterexamples** (in `Papers/arxiv_2504_18444/Witnesses.lean`):
  - `Papers.arxiv_2504_18444.lemma_boosting_unscaled_counterexample` constructs a probability space $(\Omega, P)$ with $\delta = e^{-1} \le e^{-1/32}$, $K = \lceil 32 \log(1/\delta) \rceil = 32$, and $N = M K$ satisfying the $q = 1/8$ pre-boosting spectral-norm bound, while the geometric median violates the unscaled spectral-norm bound in Eq. (14) everywhere (success probability $0 < 1 - \delta$).
  - `Papers.arxiv_2504_18444.lemma_boosting_large_K_counterexample` proves that for any fixed universal multiplier $c > 0$ and $\delta = e^{-1} \le e^{-1/32}$, allowing arbitrary $K \ge \lceil 32 \log(1/\delta) \rceil$ fails in spectral norm with success probability $0 < 1 - \delta$ once $K > c^2$.
- **Repaired formalization** (in `Papers/arxiv_2504_18444/BoostingMain.lean`):
  - `Papers.arxiv_2504_18444.lemma_boosting_exponential` proves the exact bound $3 \frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u} \sqrt{\frac{p K}{N}}$ for all $\delta > 0$ and $K \ge \lceil 32 \log(1/\delta) \rceil$ with $N = M K$.
  - `Papers.arxiv_2504_18444.lemma_boosting` proves the logarithmic bound $24 \frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u} \sqrt{\frac{p \log(1/\delta)}{N}}$ when $K = \lceil 32 \log(1/\delta) \rceil$, $N = M K$, and $\delta \in (0, e^{-1/32}]$ (where $\lceil 32 \log(1/\delta) \rceil \le 64 \log(1/\delta)$).

### 2. Theorem 1 (Eq. (8)–(9), Section 4, lines 281–294) as $\delta \to 1^-$

- **Source location**: `arXiv_V1.tex`, lines 281–294 (Theorem 1, Eq. (8)–(9)).
- **Source statement**: For any $\delta \in (0, 1)$, $K = \lceil 32 \log(1/\delta) \rceil$, $M \ge c_4 (mT)^2 (\tilde{\sigma}_u^4 / \sigma_u^4)$, and $N = M K$, with probability at least $1 - \delta$,
  $$\|\hat{G} - G\| \le \left(\frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\right) \sqrt{\frac{p \log(1/\delta)}{N}},$$
  where $C_1 = c_1 T^{1.5}\sqrt{pm}$ and $C_2 = c_2 \|F\| T^{2.5}\sqrt{nm}$ for universal constants $c_1, c_2, c_4$.
- **Note**:
  When $\delta \in (e^{-1/32}, 1)$, we have $0 < 32 \log(1/\delta) < 1$, so $K = \lceil 32 \log(1/\delta) \rceil = 1$ and the total rollout count $N = M K = M$ is independent of $\delta$. As $\delta \to 1^-$, the right-hand side of Eq. (8) tends to $0$ because $\log(1/\delta) \to 0^+$, whereas for an odd number $M = 2\lceil c_4 \rceil + 1$ of i.i.d. Rademacher rollouts the single-bucket OLS error satisfies $\|\hat{G}(\omega) - G\|_2 = |\frac{1}{M}\sum_{\ell=1}^M v_\ell(\omega) u_\ell(\omega)| \ge 1/M$ everywhere. Thus no $\delta$-independent universal constants $c_1, c_2, c_4$ can make Eq. (8) hold across $\delta \in (e^{-1/32}, 1)$. In the standard small-failure-probability regime $\delta \in (0, e^{-1/32}]$ (i.e. $32 \log(1/\delta) \ge 1$), $\lceil 32 \log(1/\delta) \rceil \le 64 \log(1/\delta)$, so universal constants $c_1 = 48\sqrt{3}$, $c_2 = 48\sqrt{3}$, and $c_4 = 96$ suffice.
- **Compiled probabilistic counterexample**: `Papers.arxiv_2504_18444.thm_markov_parameters_large_delta_counterexample` in `Papers/arxiv_2504_18444/Witnesses.lean` constructs, for any positive $c_1, c_2, c_4 > 0$, a concrete Rademacher probability space $(\Omega, P)$ with odd $M = 2\lceil c_4 \rceil + 1$, $K = 1$, $N = M$, and $\delta \in (e^{-1/32}, 1)$ satisfying all Theorem 1 hypotheses, for which $\mathbb{P}(\|\hat{G} - G\|_2 \le \mathrm{Err}(\delta)) = 0 < 1 - \delta$.
- **Repaired formalization** (in `Papers/arxiv_2504_18444/BoostingMain.lean`):
  - `Papers.arxiv_2504_18444.thm_markov_parameters_general` proves the exact $K$-bucket bound $3 \frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u} \sqrt{\frac{p K}{N}}$ for all $\delta > 0$ and $K \ge \lceil 32 \log(1/\delta) \rceil$.
  - `Papers.arxiv_2504_18444.thm_markov_parameters` proves the exact form of Eq. (8) with universal constants $c_1 = 48\sqrt{3}$, $c_2 = 48\sqrt{3}$, and $c_4 = 96$ for all $\delta \in (0, e^{-1/32}]$ and $K = \lceil 32 \log(1/\delta) \rceil$.

## Source & Attribution

- **Title**: *Boosting-Enabled Robust System Identification of Partially Observed LTI Systems Under Heavy-Tailed Noise*
- **Author(s)**: Vinay Kanakeri, Aritra Mitra
- **Copyright**: Copyright © 2025 Vinay Kanakeri, Aritra Mitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.18444 (`arXiv:2504.18444v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

All definitions, intermediate equations, lemmas, Theorem 1, Problem 1, formalization notes repairs and counterexamples, and non-vacuity witnesses in `arXiv:2504.18444v1` are formalized inside `namespace Papers.arxiv_2504_18444` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external `megatheorem` dependencies.

| Module | Contents | Source References (`arXiv:2504.18444v1`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_18444/Defs.lean` | Partially observed LTI dynamics (`ltiState`, `ltiOutput`), zero initial state (Assumption 2, `ltiState_eq_sum`, `ltiOutput_eq_sum`), Markov parameters `markovParameters` ($G$) and noise transfer matrix `noiseTransferMatrix` ($F$), single-rollout Toeplitz identity $y^{(i)} = G U^{(i)} + F W^{(i)} + v^{(i)}$ (`rolloutOutputMatrix_eq`), bucketed data identity $Y_j = G U_j + F W_j + V_j$ (`bucketOutputMatrix_eq`), right pseudo-inverse `rightPseudoInverse` ($U_j^\dagger$), bucket OLS estimator `bucketOLSEstimator` ($\hat{G}_j$), submultiplicative error inequality (`spectralNorm_bucketOLSEstimator_sub_le`), least-squares optimality (`frobenius_norm_sq_bucket_residual_le`), and Frobenius geometric-median boosting (`boostedMarkovEstimator`) | Sections 2–4 (Eq. (1)–(2), Eq. (5)–(7), Eq. (10)) |
| `Papers/arxiv_2504_18444/Preliminaries.lean` | Scalar Frobenius variance statistic `matrixVar` on canonical `Matrix.matrixExpectation`, Lemma 5 (`matrixVar_eq_expectation_norm_sq_sub`, `matrixVar_sum`, `expectation_frobenius_norm_sq_sum_eq`), rank-1 outer product expectation via canonical `Matrix.vecMulVec` (`expectation_frobenius_norm_sq_vecMulVec_indep`), random-matrix Markov inequalities (`measureReal_frobenius_norm_sq_ge_le`, `measureReal_frobenius_norm_ge_le`), and Lemma 6 (`lemma_geometric_median`: Minsker's Frobenius geometric-median breakdown lemma) | Appendix A (Lemma 5, Lemma 6) |
| `Papers/arxiv_2504_18444/Invertibility.lean` | Heavy-tailed second-moment noise model (`IsSecondMomentSeq`, Assumption 1), fourth-moment input excitation model (`IsFourthMomentInputSeq`), mutual independence (`AreMutuallyIndepSeqs`), Gram decomposition of $U_j U_j^\top$ (`bucketInputMatrix_mul_transpose_eq_sum_vecMulVec`), Weyl lower bound via the last time slice (`minEigenvalue_last_slice_le_bucketInputMatrix_mul_transpose`), centered perturbation (`lastSliceCenteredPerturbation`, `eqn_den_1`, `eqn_den_2`), and Lemma 1 (`lemma_invertibility`) | Section 2 (Eq. (3)–(4)), Section 4 (Lemma 1), Appendix B.1 (Eq. (16)–(17)) |
| `Papers/arxiv_2504_18444/NoiseBounds.lean` | Block decomposition and Markov inequality for $W_j U_j^\top$ (`processNoiseCrossBlock`, `frobenius_norm_sq_bucketProcessNoise_mul_transpose`, `expectation_frobenius_norm_sq_processNoiseCrossBlock`, `eqn_num_1`), Lemma 2 (`lemma_process_noise`), block decomposition and Markov inequality for $V_j U_j^\top$ (`measNoiseCrossBlock`, `frobenius_norm_sq_bucketMeasNoise_mul_transpose`, `expectation_frobenius_norm_sq_measNoiseCrossBlock`, `eqn_num_2`), Lemma 3 (`lemma_measurement_noise`), dimension/system constants `markovConstC1` and `markovConstC2`, and single-bucket pre-boosting OLS error bound (`bound_before_boosting`) | Section 4 (Lemma 2, Eq. (11), Lemma 3, Eq. (12)–(13)), Appendix B.1.1 (Eq. (18)), Appendix B.1.2 (Eq. (19)) |
| `Papers/arxiv_2504_18444/BoostingMain.lean` | Entrywise measurability of matrix inversion and `bucketOLSEstimator`, Minsker constant $C_{1/4} = 3 / (2\sqrt{2})$ (`minskerConst_one_fourth`), breakdown implications `(a)–(c)` (`eqn_boosting_proof_1`), Lemma 4 (`lemma_boosting_exponential`, `lemma_boosting`), Theorem 1 (`thm_markov_parameters_general`, `thm_markov_parameters`) in both spectral norm and Frobenius norm (Remark 1), and Problem 1 solution (`problem_robust_sysID`) | Section 2 (Problem 1), Section 4 (Theorem 1, Eq. (8)–(9), Remark 1, Lemma 4, Eq. (14)–(15)) |
| `Papers/arxiv_2504_18444/Witnesses.lean` | Probabilistic formalization notes counterexamples (`lemma_boosting_unscaled_counterexample`, `lemma_boosting_large_K_counterexample`, `thm_markov_parameters_large_delta_counterexample`) and non-degenerate multi-step MIMO joint non-vacuity witness (`exists_heavy_tailed_lti_sysid_witness`, $T = n = m = p = 2$, $F \ne 0$, $C_2 > 0$) | Section 4 (Lemma 4, Theorem 1) |
