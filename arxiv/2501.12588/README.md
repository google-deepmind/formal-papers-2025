# Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation (`arXiv:2501.12588v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, and theorems in:

- **Authors**: Aditya Narayan Ravi, Ilan Shomorony
- **Title**: *Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation*
- **Preprint**: [`arXiv:2501.12588` (v1)](https://arxiv.org/abs/2501.12588) (`cs.IT` / `math.IT`, January 2025)
- **Root module**: [`Papers/arxiv_2501_12588.lean`](Papers/arxiv_2501_12588/) (`Papers.arxiv_2501_12588`)

## Formalization Notes

During formalization of [`arXiv:2501.12588v3`](https://arxiv.org/abs/2501.12588), three intermediate arguments in Section IV-B and Appendices A-B required local repairs while leaving both main theorems (Theorem 2 and Theorem 3) intact:

1. **Lemma 1 (`Proof_of_thm_1/proof.tex:278-290` and `Appendix/FPupperbound.tex:138-151`, `arXiv:2501.12588v3`)**:
   - Lemma 1 asserts $f(\gamma) := \Pr(\tilde{u}_1 = 1 \mid X_1 = \gamma, U_1 = 0) \le r_n^\gamma$ for all $\gamma \ge 1$, applying Jensen's inequality to the concave function $\Phi(A) = 1 - 2^A$ at $\gamma = 1$ and raising both sides to the $\gamma$-th power ($f(\gamma) = \mathbb{E}[g(U^n)^\gamma \mid U_1 = 0]$ rather than $\mathbb{E}[g(U^n) \mid U_1 = 0]^\gamma$, and $A \mapsto (1 - 2^A)^\gamma$ is not concave on $(-\infty, 0)$ for $\gamma \ge 2$).
   - **Counterexample & resolution**: Part 1 (monotonicity in $\gamma$) and Part 2 at $\gamma = 1$ are proved unconditionally (`condCompMaskProb_antitone`, `condCompMaskProb_one_le`), and an explicit finite counterexample for $\gamma = 2$ ($m = 2$, $C = 2$, $p_1 = p_2 = \beta = 1/2$, $k' = 1/500$) is proved in [`FalsePositiveBound.lean`](Papers/arxiv_2501_12588/FalsePositiveBound.lean) (`Papers.arxiv_2501_12588.lem_nonIncreasing_part2_counterexample`). The achievability proof bypasses the $\gamma \ge 2$ step via block-level selection ($p_2 = 1$) in Phase 1 (`prob_twoStageDecoder_true_of_uninfectedBlock_le`).
2. **Lemma 2 rate threshold (`Proof_of_thm_1/proof.tex:325` and `Appendix/testlowerbound.tex:77,150`, `arXiv:2501.12588v3`)**:
   - In `Appendix/testlowerbound.tex:77`, dividing by $k = k'/\beta$ gives the asymptotic threshold $(k' + (k - k')/C)/(k(-\nu \log(1 - e^{-\nu}))) = (\beta + (1 - \beta)/C)/(-\nu \log(1 - e^{-\nu}))$. However, `Proof_of_thm_1/proof.tex:325` omits the $1/k$ factor in the second term, writing $-\beta / (\nu \log(1 - e^{-\nu})) + (k' - k)/(C \nu \log(1 - e^{-\nu}))$, and `Appendix/testlowerbound.tex:150` both omits $1/k$ and reverses the numerator sign ($+(k - k')/(\cdots)$).
   - **Counterexample & resolution**: When $k < 1$, rates strictly above the literal `proof.tex:325` and `testlowerbound.tex:150` formulas make `paperErrorUpperBound` diverge to $+\infty$ for every $\varepsilon \in [0, 1)$ (`tendsto_atTop_paperErrorUpperBound_of_lt` and `lemma2_threshold_omits_inv_k_counterexample` at $k' = 1/4, \beta = 1/2, C = 2, \nu = \ln 2, \tau = (11/16)/\ln 2$ in [`AsymptoticLimits.lean`](Papers/arxiv_2501_12588/AsymptoticLimits.lean)). Accordingly, `tendsto_paperErrorUpperBound` and `exists_eps_tendsto_paperErrorUpperBound` formalize the repaired `testlowerbound.tex:77` threshold $\beta + (1 - \beta)/C$.
3. **Lemma 2 single-phase $p_2 = 1 - 1/n$ (`Proof_of_thm_1/proof.tex:317-328` and `Appendix/testlowerbound.tex:59-61`, `arXiv:2501.12588v3`)**:
   - Lemma 2 sets $p_1 = \nu C / (n\tilde{q})$ and $p_2 = 1 - 1/n$ in a single-phase two-stage test matrix and concludes $\Pr(\mathcal{E}) \to 0$. For fixed $C \ge 2$, whenever an uninfected item $i_0$ shares a block with an infected item $i_1$ (an event whose probability under `markovInfectionPMF` converges to $1$ by `tendsto_prob_exists_inBlockBurstStart` in [`MarkovConcentration.lean`](Papers/arxiv_2501_12588/MarkovConcentration.lean)), setting $p_2 = 1 - 1/n$ implies that across $T = O(\log^2 n)$ tests every test containing $i_0$ also contains $i_1$ with probability at least $p_2^T = (1 - 1/n)^T \to 1$ (`tendsto_one_sub_inv_pow_of_le_log_sq`). Hence the conditional false-positive probability given an infected blockmate, and thus the total single-phase error probability $\Pr(\mathcal{E})$, converges to $1$ rather than $0$.
   - **Disproof, counterexample & resolution**: Both the full asymptotic disproof under Lemma 2's parameter schedule and `markovInfectionPMF` prior (`tendsto_randomGroupTestErrorProb_lemma2SinglePhase_one`, `not_tendsto_randomGroupTestErrorProb_lemma2SinglePhase_zero` for all $k' > 0$, $0 < \beta < 1$, $C \ge 2$, $\nu > 0$, $0 < \varepsilon < 1$, $\tau > 0$) and an explicit finite counterexample ($m = 2$, $C = 2$, $T = 2$, $p_1 = 1/2$, $p_2 = 3/4$, $\varepsilon = 1/2$, $u = (0,1,0,0)$, conditional false-positive probability $\ge 9/64$) are proved in [`SinglePhaseCounterexample.lean`](Papers/arxiv_2501_12588/SinglePhaseCounterexample.lean) (`Papers.arxiv_2501_12588.singlePhase_p2_one_sub_inv_counterexample`). Theorem 3 (Achievability) is proved via a repaired non-adaptive two-phase per-item design (`twoPhaseMatrixPMF`, `twoPhaseDecoder` in [`TwoPhaseScheme.lean`](Papers/arxiv_2501_12588/TwoPhaseScheme.lean)): Phase 1 runs block-level selection ($p_2 = 1$) for $T_1 \sim \tau n q_n \log_2 n$ tests to screen out uninfected blocks, and Phase 2 runs $T_2 = \lceil \ln^{3/2} n \rceil = o(\log^2 n)$ independent $\mathrm{Bernoulli}(p_2')$ COMP tests across all $n$ items (`isPerItemAchievableRate_of_gt_nu` in [`Achievability.lean`](Papers/arxiv_2501_12588/Achievability.lean), `achievability_minGroupTestingRate` in [`MainResults.lean`](Papers/arxiv_2501_12588/MainResults.lean)).

## Scope & Overview

This formalization covers all compiled mathematical definitions, intermediate lemmas, converse and achievability proofs, and appendix arguments from `arXiv:2501.12588v3` (up to `\end{document}` across `isit_main_spatial.tex` and its active `\input`/`\include` files):

1. **Markovian Infection Model & Achievable Rates (Section II, Definition 1)**:
   - Stationary 2-state Markov infection process $U^n \in \{0,1\}^n$ with transition rates $p_{0,1} = \alpha_n = k' \log_2 n / n$ and $p_{1,0} = \beta \in (0, 1)$, stationary defective probability $q_n = \alpha_n / (\alpha_n + \beta) \sim (k'/\beta) \log_2 n / n$, and very-sparse scaling $n q_n = o(n^\theta)$ for every $\theta > 0$ (Section II).
   - Achievable testing rates $\tau = \lim_{n \to \infty} T(n) / (n q_n \log_2 n)$, per-item achievable testing rates, equivalence with randomized test-matrix ensembles, and the minimal group testing rate $\tau^*$.
2. **Markovian Counting Concentration**:
   - Second-moment variance bounds and Chebyshev tail concentration for infection burst starts $B(U^n)$, in-block burst starts, total defective items, and infected blocks of fixed size $C$.
3. **Information-Theoretic Strong Converse (Section III, Theorem 2, Appendix C)**:
   - Exact base-2 Shannon entropy chain rule $H_2(U^n) = H_2(U_1) + (n - 1) H_2(U_2 \mid U_1)$ and asymptotic scaling $\lim_{n \to \infty} H_2(U^n) / (n q_n \log_2 n) = \beta$.
   - Sample-path probability bound $\mathbb{P}(U^n = u) \le \alpha_n^{B(u)}$, strong converse $\tau \ge \beta$ for every achievable rate $\tau$, and Theorem 2: $\tau^* \ge \beta$.
4. **Error Analysis, Conditional COMP Masking, and Asymptotic Achievability (Section III, Theorem 3, Section IV, Appendices A-B)**:
   - Union bound over per-item errors, false-negative / false-positive decomposition, and false-negative binary-KL Chernoff bound (Section IV-B).
   - Conditional COMP masking probability $f(\gamma) = \Pr(\tilde{u}_1 = 1 \mid X_1 = \gamma, U_1 = 0)$ (Lemma 1, Section IV-B and Appendix A): monotonicity in $\gamma$ (Part 1), single-test upper bound $f(1) \le r_n$, and explicit counterexample for $\gamma = 2$ (Formalization Note #1).
   - Quadratic binary-KL lower bound $D(p(1-\varepsilon) \parallel p) \ge p\varepsilon^2 / 2$ (Appendix B), asymptotic limits and $1/k$ threshold sharpness of Lemma 2 (Section IV-B and Appendix B, Formalization Note #2), rate optimization of $-\nu \ln(1 - e^{-\nu})$ at $\nu = \ln 2$, and full asymptotic disproof of single-phase $p_2 = 1 - 1/n$ (Formalization Note #3).
   - Repaired two-phase non-adaptive block-item testing and per-item decoding scheme, finite-block-size achievability for every $C \ge 1$, diagonalization closure as $C \to \infty$, and Theorem 3: $\tau^* \le \beta / \ln 2$, establishing $\tau^* \in [\beta, \beta / \ln 2]$.

## Module Map

| Module | Source Section(s) | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2501_12588/Defs.lean) | Sec. II (Def. 1), Sec. IV-A & IV-B (block infection prob. $\tilde{q}$) | `markovAlpha`, `markovStationaryQ`, `markovAsymptoticQ`, `isLittleO_mul_markovAsymptoticQ_rpow`, `markovInfectionPMF`, `IsAchievableRate`, `IsPerItemAchievableRate`, `minGroupTestingRate`, `blockInfectionProb`, `twoStageMatrixPMF`, `twoStageDecoder`, `isPerItemDecoder_twoStageDecoder` |
| [`MarkovConcentration.lean`](Papers/arxiv_2501_12588/MarkovConcentration.lean) | Sec. II, Sec. IV-B, App. C | `burstStartCount`, `inBlockBurstStartCount`, `infectedBlockCount`, `sum_toReal_defectiveCount_sub_sq_le`, `sum_toReal_burstStartCount_sub_sq_le`, `sum_toReal_inBlockBurstStartCount_sub_sq_le`, `sum_toReal_infectedBlockCount_sub_sq_le`, `tendsto_prob_burstStartCount_lt`, `tendsto_prob_infectedBlockCount_gt`, `tendsto_prob_exists_inBlockBurstStart` |
| [`Converse.lean`](Papers/arxiv_2501_12588/Converse.lean) | Sec. III (Thm. 2), App. C | `pmfShannonEntropyBits_twoStatePrefixPMF`, `tendsto_entropy_bits_div_asymptoticQ_logb`, `toReal_markovInfectionPMF_le_pow_burstStartCount`, `IsAchievableRate.le_rate`, `converse_minGroupTestingRate` |
| [`FalsePositiveBound.lean`](Papers/arxiv_2501_12588/FalsePositiveBound.lean) | Sec. IV-B (Lem. 1), App. A | `randomGroupTestErrorProb_twoStageDecoder_fn_fp_le`, `prob_twoStageDecoder_false_of_infected_le`, `condCompMaskProb`, `condCompMaskProb_antitone`, `condCompMaskProb_one_le`, `lem_nonIncreasing_part2_counterexample`, `prob_twoStageDecoder_true_of_uninfectedBlock_le` |
| [`AsymptoticLimits.lean`](Papers/arxiv_2501_12588/AsymptoticLimits.lean) | Sec. IV-B (Lem. 2), App. B | `binaryKLDiv_sub_mul_ge`, `lemma2P1`, `lemma2P2`, `lemma2R`, `paperErrorUpperBound`, `tendsto_paperErrorUpperBound`, `exists_eps_tendsto_paperErrorUpperBound`, `tendsto_atTop_paperErrorUpperBound_of_lt`, `lemma2_threshold_omits_inv_k_counterexample`, `neg_mul_log_one_sub_exp_neg_le`, `neg_mul_log_one_sub_exp_neg_log_two` |
| [`SinglePhaseCounterexample.lean`](Papers/arxiv_2501_12588/SinglePhaseCounterexample.lean) | Sec. IV-B (Lem. 2), App. B | `singlePhase_blockPair_fp_lower_bound`, `singlePhase_infectedBlock_fp_lower_bound`, `tendsto_one_sub_inv_pow_of_le_log_sq`, `tendsto_randomGroupTestErrorProb_lemma2SinglePhase_one`, `not_tendsto_randomGroupTestErrorProb_lemma2SinglePhase_zero`, `singlePhase_p2_one_sub_inv_counterexample` |
| [`TwoPhaseScheme.lean`](Papers/arxiv_2501_12588/TwoPhaseScheme.lean) | Sec. IV-A & IV-B | `extendPhase1Matrix`, `twoPhaseMatrixPMF`, `twoPhaseDecoder`, `isPerItemDecoder_twoPhaseDecoder`, `prob_compScreen_true_of_uninfected_le`, `randomGroupTestErrorProb_twoPhase_le` |
| [`Achievability.lean`](Papers/arxiv_2501_12588/Achievability.lean) | Sec. IV-B, App. B | `isPerItemAchievableRate_of_gt_nu`, `isPerItemAchievableRate_of_gt_div_log_two` |
| [`MainResults.lean`](Papers/arxiv_2501_12588/MainResults.lean) | Sec. III (Thm. 2, Thm. 3) | `isPerItemAchievableRate_of_tendsto`, `isPerItemAchievableRate_div_log_two`, `achievability_minPerItemGroupTestingRate`, `achievability_minGroupTestingRate`, `minGroupTestingRate_mem_Icc` |

Reusable paper-independent infrastructure is factored into `PaperLib.InformationTheory.Coding.GroupTesting` and `PaperLib.Probability.MarkovChain.TwoState`.

## Source & Attribution

- **Title**: *Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation*
- **Author(s)**: Aditya Narayan Ravi, Ilan Shomorony
- **Copyright**: Copyright © 2025 Aditya Narayan Ravi, Ilan Shomorony (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12588 (`arXiv:2501.12588v3`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
