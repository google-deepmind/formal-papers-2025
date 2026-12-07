# Improved ALOHA-based URA with Index Modulation (`arXiv:2505.01728v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Linjie Yang, Pingzhi Fan, Zhiguo Ding, and Jingqiu Gao, *"Improved ALOHA-based URA with Index Modulation: Efficient Decoding and Analysis"* (`arXiv:2505.01728v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies and convention/domain clarifications identified in the compiled LaTeX source (`main.tex`, `arXiv:2505.01728v1`) during formalization, together with formal counterexamples and the amended statements proved in `Papers/arxiv_2505_01728/`.

1. **BPSK data length formula in Eq. (6) vs. Section II/VI text and Table I (`main.tex`, lines 251 vs. 220, 780–781, and Table I)**:
   - *Source statement*: Eq. (6) writes $L_{bd} = L_{bs} - L_{bp} - L_{bI}$, whereas Section II (line 220) states that the concatenated codeword $\mathbf{c}_u$ has length $L_{bs} + 1$ with pilot length $L_p = L_{bp} + L_{bI}$ (line 131), and Section VI (lines 780–781) and Table I set $L_{bs} = 70$, $L_{bp} = 14$, $L_{bI} = 9$, $L_p = 23$, and $L_{bd} = L_{bs} + 1 - L_{bp} - L_{bI} = 48$.
   - *Counterexample & repair*: Under Table I parameters, Eq. (6) yields $70 - 14 - 9 = 47 \ne 48$ and $L_p + L_{bd} = 70 \ne L_{bs} + 1$ (`eq6_table1_mismatch` in `ErrataCounterexamples.lean`). We formalize `bpskDataLength lbs lbp lbI = lbs + 1 - lbp - lbI` in `SystemModel.lean`, satisfying `pilotCodewordLength_add_bpskDataLength` and `eq6_repaired_table1_exact`.

2. **Non-strict threshold $\xi_i \ge 0$ in the detected pilot set (`main.tex`, Section III.A, line 313)**:
   - *Source statement*: Section III.A defines the detected active pilot index set as $\hat{\mathcal{U}}_{n_s}^a = \{i \mid \xi_i \ge 0,\; 1 \le i \le 2^{L_{bp}}\}$.
   - *Counterexample & repair*: Because the CB-ML coordinate step $d_0 \leftarrow \max\{\dots, -\xi_t\}$ maintains $\xi_i \ge 0$ for all $1 \le i \le 2^{L_{bp}}$ (`cbmlOptimalStep_nonneg_add`), the non-strict condition $\xi_i \ge 0$ selects all $2^{L_{bp}}$ codebook indices even when $\xi = 0$ (`section3a_ge_zero_selects_all_pilots` in `ErrataCounterexamples.lean`). We formalize `detectedPilotSet` using strict positivity $0 < \xi_i$ (`section3a_repaired_gt_zero_empty_at_zero`).

3. **Omitted channel vector $\hat{\mathbf{g}}_u$ in the SIC update (`main.tex`, Section III.D, Eq. (16), line 379)**:
   - *Source statement*: Eq. (16) writes $\mathbf{Y} \leftarrow \mathbf{Y} - \hat{\mathbf{s}}_u^{AP} \otimes [\hat{\mathbf{a}}_{i_u}, \hat{\mathbf{s}}_u^{\mathrm{BPSK}}]$, omitting the estimated channel vector $\hat{\mathbf{g}}_u \in \mathbb{C}^M$ shown explicitly in Eq. (8) and Fig. 2 (the decoding process diagram).
   - *Counterexample & repair*: Subtracting the unweighted outer product $\mathbf{1}_M \otimes \mathbf{x}_u$ leaves a nonzero residual whenever $\mathbf{g}_u \ne \mathbf{1}_M$ (`eq16_unweighted_sic_residual_nonzero` in `ErrataCounterexamples.lean`). In `HardDecisionDecoder.lean`, `sicSubtractSignal` includes $\hat{\mathbf{g}}_u$ and cancels the decoded user's contribution identically (`sicSubtractSignal_exact`, `eq16_repaired_sic_exact`).

4. **Unrestricted sub-slot minimization in Algorithm 1 (`main.tex`, Section IV, Algorithm 1, lines 5–7)**:
   - *Source statement*: Line 5 selects $n_s = \arg\min_{1 \le n_s \le N_{\mathrm{slot}}} |\hat{\mathcal{U}}_{n_s}^a|$ over all sub-slots, and lines 6–7 terminate (`Break`) whenever $|\hat{\mathcal{U}}_{n_s}^a| > M$ or $|\hat{\mathcal{U}}_{n_s}^a| = 0$.
   - *Counterexample & repair*: Whenever at least one sub-slot is idle ($|\hat{\mathcal{U}}_{n_s}^a| = 0$) while another sub-slot carries $1 \le |\hat{\mathcal{U}}_{n'_s}^a| \le M$ decodable users, the global minimum attains $0$ and triggers premature termination (`alg1_unrestricted_argmin_premature_break` in `ErrataCounterexamples.lean`). In `HardDecisionDecoder.lean`, `selectMinLoadSubslot` and `hdShouldStop` restrict the minimum to `nonemptySubslots`.

5. **Omitted $(N_a^{n_s} + 1)$-th unit-diagonal constraint in Eqs. (23)–(25) (`main.tex`, Section IV-B, lines 536, 546, 556)**:
   - *Source statement*: For the $(N_a^{n_s} + 1) \times (N_a^{n_s} + 1)$ lifted matrix $\mathbf{C}$, Eqs. (23)–(25) specify the diagonal constraint $\mathbf{C}[n, n] = 1$ only for $1 \le n \le N_a^{n_s}$, omitting the slack-coordinate diagonal entry $\mathbf{C}[N_a^{n_s} + 1, N_a^{n_s} + 1] = 1$.
   - *Counterexample & repair*: Without $\mathbf{C}[N_a^{n_s} + 1, N_a^{n_s} + 1] = 1$, a rank-1 PSD matrix $\mathbf{C} = \mathbf{w}\mathbf{w}^T$ with $\mathbf{w} = (1, \dots, 1, 0)$ satisfies $\mathbf{C}[n, n] = 1$ for $1 \le n \le N_a^{n_s}$ without factoring as $\mathbf{c}\mathbf{c}^T$ for $\mathbf{c} \in \{+1, -1\}^{N_a^{n_s} + 1}$ (`sdr_omitted_last_diag_false_rank1`), and taking $\mathbf{w}_t = (1, t)$ makes the SDR trace objective tend to $-\infty$ (`sdr_omitted_last_diag_unbounded_below` in `ErrataCounterexamples.lean`). Including all $N_a^{n_s} + 1$ diagonal entries (`IsSDPRelaxationFeasible`) restores `rankOne_psd_unitDiag_iff` and `sdr_le_bqp_sInf`.

6. **Sharpened domain hypotheses for Proposition 1 (`main.tex`, Section V.A & Appendix A, Eqs. (28)–(31), (43)–(44))**:
   - *Source statement*: Proposition 1 states that when $K N_a > M N_{\mathrm{slot}}$, $\gamma_t$ is an increasing function of both the peeling step $t$ and the sub-slot count $N_{\mathrm{slot}}$.
   - *Domain adjustment*: In Appendix A, Eq. (43) checks $t = 1$ vs. $t = 2$ under $K N_a > M N_{\mathrm{slot}}$, but as peeling progresses the remaining active user count $N_a - t$ decreases, so monotonicity across general steps $t_1 < t_2$ requires $M N_{\mathrm{slot}} < K (N_a - (t_2 - 1))$ (`atLeastOneDecodableProb_strictMono_peeling`). Likewise, for monotonicity with respect to $N_{\mathrm{slot}}$ at $n$ remaining users, the condition $K N_a > M N_{\mathrm{slot}}$ cannot hold for arbitrarily large $N_{\mathrm{slot}}$ and $K / N_{\mathrm{slot}}$ must lie in $(0, 1)$; accordingly, `atLeastOneDecodableProb_strictMonoOn_nSlot` proves strict monotonicity on the domain `k < x ∧ M * x < k * n` with `M + 1 ≤ n` (and `atLeastOneDecodableProb_lt_succ_nSlot` gives the corresponding discrete step).

7. **Transpose orientation $\mathbf{Y}_{n_s}^{p\,T}$ in Eq. (11) (`main.tex`, Section III.A, Eqs. (8)–(9) and (11))**:
   - *Source statement*: Eq. (8) defines $\mathbf{Y}_{n_s} \in \mathbb{C}^{M \times (L_{bs}+1)}$, so the pilot slice $\mathbf{Y}_{n_s}^p = \mathbf{Y}_{n_s}[:, 1:L_p]$ has dimension $M \times L_p$, whereas Eq. (11) multiplies the $N_a^{n_s} \times L_p$ matrix $(\mathbf{A}[:, \hat{\mathcal{U}}_{n_s}^a])^T$ on the left of $\mathbf{Y}_{n_s}^p$.
   - *Convention alignment*: In `HardDecisionDecoder.lean`, `mmseChannelEstimate` applies the normal-equation pseudoinverse $(\mathbf{A}_U^T \mathbf{A}_U)^{-1} \mathbf{A}_U^T$ to `Ypᵀ` (of dimension $L_p \times M$), matching Eq. (11) dimensionally and yielding exact noiseless recovery (`mmseChannelEstimate_noiseless`). We also provide the complex Hermitian variant `mmseChannelEstimateHermitian` and its noiseless recovery theorem `mmseChannelEstimateHermitian_noiseless`.

## Source & Attribution

- **Title**: *Improved ALOHA-based URA with Index Modulation: Efficient Decoding and Analysis*
- **Author(s)**: Linjie Yang, Pingzhi Fan, Zhiguo Ding, Jingqiu Gao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2505.01728 (`arXiv:2505.01728v1`); arXiv cs.IT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, encoder/decoder constructions, analytical propositions, and asymptotic complexity bounds of `arXiv:2505.01728v1` (Sections II–V, Proposition 1, Algorithm 1, Appendix A, and the analytical metric and coherence-duration formulas of Section VI) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Monte Carlo simulation curves in Section VI (Figs. 5–11) are empirical numerical evaluations and are not claimed as analytical theorems.

## Module Structure

- [`Papers/arxiv_2505_01728.lean`](Papers/arxiv_2505_01728/) — Root export module re-exporting all five submodules.
- [`Papers/arxiv_2505_01728/SystemModel.lean`](Papers/arxiv_2505_01728/SystemModel.lean) — Section II (Eqs. (1)–(8), Fig. 1, Table I):
  - Dimension parameters `imBitLength`, `pilotCodewordLength`, `bpskDataLength`, `channelUseCount`, `transmissionRate`, and `normalizedLoad`, together with Table I evaluations (`N_slot = 33, K = 2, L_bs = 70, L_bp = 14, L_bI = 9, L_bd = 48, L_p = 23, N_cu = 2343`).
  - Little-endian binary/decimal conversions (`bitsToNat`, `natToBits`), `pilotIndex`, antipodal BPSK modulation/demodulation (`bpskMod`, `bpskDemod`), codeword concatenation (`concatCodeword`), $K$-sparse access pattern pool (`accessPatternPool`, `imToAccessPattern`), and Kronecker spreading (`spreadSignal`, `encodeUserSignal`).
  - Noiseless single-user encoder injectivity (`encodeUserSignal_injective`) and MIMO uplink per-sub-slot slice decomposition (`subSlotSlice_mimoReceivedSignal`).
- [`Papers/arxiv_2505_01728/HardDecisionDecoder.lean`](Papers/arxiv_2505_01728/HardDecisionDecoder.lean) — Section III (Eqs. (9)–(18), Fig. 2), Algorithm 1, and Section VI metrics:
  - Covariance-based ML (CB-ML) rank-one covariance updates (`cbmlCovariance_update_eq`) and Sherman–Morrison inverse maintenance (`cbmlCovariance_update_inv`), positive definiteness (`cbmlCovariance_posDef`), and nonnegativity preservation (`cbmlOptimalStep_nonneg_add`).
  - MMSE/least-squares channel estimation (`mmseChannelEstimate`, `mmseChannelEstimateHermitian`) and noiseless exact recovery (`mmseChannelEstimate_noiseless`, `mmseChannelEstimateHermitian_noiseless`).
  - Exact ML superposed codeword decomposition (`mlScdObjective`, `mlScdOptimal`) and unique noiseless recovery under linearly independent channel vectors (`mlScdOptimal_noiseless_eq`).
  - Pilot-matching IM demodulation (`matchedSubslots_unique_recovery`), successive interference cancellation (`sicSubtractSignal_exact`), finite termination of Algorithm 1 (`hdDecoder_terminates`), Gaussian CLT idle-sub-slot energy detection bounds (`idleDetectionProbApprox`, `idleFalseAlarmBoundApprox`, `idleFalseAlarm_sum_le_first`), frame error rate (`frameErrorRate`), and channel estimation NSE (`channelEstNSE`).
- [`Papers/arxiv_2505_01728/CollisionAndSDR.lean`](Papers/arxiv_2505_01728/CollisionAndSDR.lean) — Section IV (Eqs. (19)–(27), Fig. 3):
  - Two-user CS pilot collision resolution across no-overlap (`noOverlapPairingCost_eq_zero_iff`), partial-overlap (`partialOverlapCost_eq_zero_iff`), and complete-overlap (`completeOverlap_same_support`) regimes.
  - Complex-to-real stacking (`stackComplexVec`, `stackComplexMat`, `complex_sqNorm_sub_mulVec_eq_real`) and binary quadratic programming homogenization (`bqpAugMatrix`, `bqpAug_quadForm_eq`, `bqp_inhomog_eq_homog_inf`).
  - Matrix trace lifting (`quadForm_eq_trace_vecMulVec`), rank-1 unit-diagonal PSD characterization (`rankOne_psd_unitDiag_iff`), semi-definite relaxation lower bounds (`sdr_le_bqp_min`, `sdr_le_bqp_sInf`), and Gaussian randomization sign projection and candidate selection (`gaussian_randomization_sign_feasible`, `gaussian_randomization_best_candidate`).
- [`Papers/arxiv_2505_01728/PerformanceAnalysis.lean`](Papers/arxiv_2505_01728/PerformanceAnalysis.lean) — Section V (Eqs. (28)–(42), Proposition 1), Appendix A (Eqs. (43)–(44)), and Section VI coherence calculations:
  - Proposition 1 strict monotonicity of the decodable sub-slot probability $\gamma_t$ with respect to peeling step $t$ (`atLeastOneDecodableProb_lt_pred`, `atLeastOneDecodableProb_strictMono_peeling`) and continuous/discrete sub-slot count $N_{\mathrm{slot}}$ (`atLeastOneDecodableProb_strictMonoOn_nSlot`, `atLeastOneDecodableProb_lt_succ_nSlot`) under the sharpened domain conditions documented in `## Formalization Notes`, plus non-vacuity verification at Table I parameters (`proposition1_table1_witness`).
  - Finite-length and Poisson Tanner-graph check-node and right-edge distributions (`sum_rightEdgeDist_eq_one`, `hasSum_rightEdgePoisson_one`), density evolution recursion (`deStepMode`, `deUnprunedProb`, `deThroughput`), invariant bounds, and monotonicity in $t$ and $M$ (`deUnprunedProb_antitone`, `deThroughput_mono_M`).
  - Polynomial vs. exponential decoder complexity dominance (`decoderComplexity_eventually_lt_sparseGraph`) and channel coherence duration evaluations (`coherenceSymbols_3kmh`, `coherenceSymbols_30kmh`).
- [`Papers/arxiv_2505_01728/ErrataCounterexamples.lean`](Papers/arxiv_2505_01728/ErrataCounterexamples.lean) — Compiling counterexamples and adjusted formulations for the five compiled TeX discrepancies documented in `## Formalization Notes`.
