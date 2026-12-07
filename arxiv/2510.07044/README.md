# Robustness of Covariance Estimators with Application in Activity Detection

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hendrik Bernd Zarucha, Peter Jung, and Giuseppe Caire, *"Robustness of Covariance Estimators with Application in Activity Detection"* (`arXiv:2510.07044v2`).

## Formalization Notes

The notes below record compiled mathematical discrepancies identified during the Lean 4 formalization of Hendrik Bernd Zarucha, Peter Jung, and Giuseppe Caire, *"Robustness of Covariance Estimators with Application in Activity Detection"* (`arXiv:2510.07044v2`), together with compiling counterexamples satisfying all standing assumptions and verified repairs under standard Lean axioms.

---

### 1. Literal Prime-Phase Codebook Construction in Theorem 5

- **Compiled source location (`arXiv:2510.07044v2`)**: `Sections/result_activity_detection.tex`, lines 36–51 (proof of Theorem 5, Eq. (9), citing H. B. Zarucha and P. Jung, *"Non-negative sparse recovery at minimal sampling rate"*, `arXiv:2409.00503` [NNLR, Proposition 3.11]).
- **Source statement**: For any $M, N \in \mathbb{N}$, taking $N' := \max\{M^2 - N, 0\}$ and $\pi_m$ the $m$-th prime, the matrix $A \in \mathbb{C}^{M \times N}$ with entries
  $$a_{m,n} = m^{-\frac{1}{2}} \exp\!\left(i \sqrt{\frac{\pi_m}{\pi_{M+1}}} \frac{\pi}{N + N' + 1 - M^2} (n - 1 + N')\right)$$
  defines $\mathcal{A}(z) = \sum_{n=1}^N a_n a_n^H z_n$ satisfying the signed kernel condition of order $S$ for all $S \le \lceil \frac{1}{2} M^2 \rceil - 1$.
- **Note**: For every row $m$, the entrywise modulus $|a_{m,n}|^2 = m^{-1}$ is independent of the column index $n$. Consequently, for any real vector $v \in \mathbb{R}^N$, all $M$ diagonal entries of $\mathcal{A}(v)$ vanish simultaneously whenever $\sum_{n=1}^N v_n = 0$. The remaining $\frac{1}{2} M(M - 1)$ strictly upper-triangular complex entries impose at most $M(M - 1)$ real linear constraints, so $\mathcal{A}(v) = 0$ imposes at most $1 + M(M - 1) = M^2 - M + 1$ real linear equations on $v \in \mathbb{R}^N$. Whenever $N > M^2 - M + 1$, there exists $v \in \ker(\mathcal{A}) \cap \mathbb{R}^N \setminus \{0\}$. At $(M, N, S) = (3, 8, 4)$, we have $4 \le \lceil \frac{1}{2} \cdot 3^2 \rceil - 1 = 4$ and $M^2 - M + 1 = 7 < 8 = N$; since the negative-coordinate sets of $v$ and $-v$ are disjoint inside $\{1, \dots, 8\}$, at least one of $v$ or $-v$ has at most $4$ strictly negative entries, contradicting the signed kernel condition of order $S = 4$.
- **Formal counterexample ([SampleRate.lean](Papers/arxiv_2510_07044/SampleRate.lean))**:
  - `Papers.arxiv_2510_07044.paperDefACodebook` defines the literal matrix $A \in \mathbb{C}^{M \times N}$ from Eq. (9).
  - `Papers.arxiv_2510_07044.not_hasSignedKernelCondition_paperDefACodebook_three_eight_four` proves:
    `(4 : ℤ) ≤ ⌈(1 / 2 : ℝ) * (3 : ℝ) ^ 2⌉ - 1 ∧ ¬ HasSignedKernelCondition (codebookOp (paperDefACodebook 3 8)) 4`.
- **Verified repair ([SampleRate.lean](Papers/arxiv_2510_07044/SampleRate.lean))**:
  - `Papers.arxiv_2510_07044.exists_codebook_hasSignedKernelCondition` proves Theorem 5 unconditionally for all $M, N \in \mathbb{N}$ and all $S \le \lceil \frac{1}{2} M^2 \rceil - 1$ via a real-analytic Chebyshev / Descartes-sign construction (`lacunaryVec`) whose column norms vary strictly across $n$.

---

### 2. Factor-of-4 Identification in the Proof of Theorem 20

- **Compiled source location (`arXiv:2510.07044v2`)**: `Sections/proof_signed_kernel_condition.tex`, lines 148–167 (proof of Theorem 20, specifically line 150), referring to the definition of $\delta_{\mathrm{skc}}$ in Theorem 20 (lines 108–141) and Theorem 17 (`Sections/proof_trace_log_det_estimation.tex`, lines 199–226).
- **Source statement**: In the proof of Theorem 20, setting $\delta_{\mathrm{tld}}$ to be the trace-log-det modulus of Theorem 17, line 150 asserts
  $$\delta_{\mathrm{skc}}(\epsilon) = \delta_{\mathrm{tld}}\!\left(\frac{\tau(\mathcal{A})}{2}\epsilon\right)$$
  and applies Theorem 17 with tolerance $\frac{\tau(\mathcal{A})}{2}\epsilon$ to compensate for the factor $\frac{2}{\tau(\mathcal{A})}$ in the NNLR robustness bound of Theorem 19.
- **Note**: Comparing the definition of $\delta_{\mathrm{skc}}$ in Theorem 20 directly against $\delta_{\mathrm{tld}}$, the first branch inside $\delta_{\mathrm{skc}}(\epsilon)$ carries factor $\frac{(1 - \ln 2) M^{-1} \tau(\mathcal{A})}{\ln 2}$ instead of $\frac{(1 - \ln 2) M^{-1}}{2 \ln 2} \cdot \frac{\tau(\mathcal{A})}{2}$ (4 times larger), and the second branch is $\tau(\mathcal{A})\epsilon$ instead of $\frac{1}{2} \cdot \frac{\tau(\mathcal{A})}{2}\epsilon$ (4 times larger). Thus $\delta_{\mathrm{skc}}(\epsilon)$ is identically equal to $\delta_{\mathrm{tld}}(2\tau(\mathcal{A})\epsilon)$ for every $\epsilon \in \mathbb{R}$, rather than $\delta_{\mathrm{tld}}(\frac{\tau(\mathcal{A})}{2}\epsilon)$. For every sufficiently small $\epsilon > 0$ (where the linear branch governs the minimum), $\delta_{\mathrm{skc}}(\epsilon) = 4 \, \delta_{\mathrm{tld}}(\frac{\tau(\mathcal{A})}{2}\epsilon) \ne \delta_{\mathrm{tld}}(\frac{\tau(\mathcal{A})}{2}\epsilon)$. Simply invoking Theorem 19 with the factor $2 / \tau(\mathcal{A})$ in its NNLR robustness bound would only establish $\Vert z - x\Vert_2 \le 4\epsilon$.
- **Formal counterexamples ([ActivityDetection.lean](Papers/arxiv_2510_07044/ActivityDetection.lean))**:
  - `Papers.arxiv_2510_07044.skcRobustDelta_eq_traceLogDetRobustDelta` proves `skcRobustDelta A_op S Sigma x hX β η ε = traceLogDetRobustDelta hX β η (2 * robustnessConstant A_op S * ε)` identically.
  - `Papers.arxiv_2510_07044.exists_skcRobustDelta_ne_traceLogDetRobustDelta_half` proves for every admissible `(A_op, S, Sigma, x, hX, β, η)` that there exists `r > 0` such that for all `ε ∈ Ioo 0 r`, `skcRobustDelta A_op S Sigma x hX β η ε = 4 * traceLogDetRobustDelta hX β η (robustnessConstant A_op S / 2 * ε)` and `skcRobustDelta A_op S Sigma x hX β η ε ≠ traceLogDetRobustDelta hX β η (robustnessConstant A_op S / 2 * ε)`.
  - `Papers.arxiv_2510_07044.exists_concrete_skcRobustDelta_ne_traceLogDetRobustDelta_half` gives a concrete inhabited `(M, N, S) = (3, 8, 4)` witness satisfying all standing assumptions of Theorem 20 where the equality fails by the factor of $4$.
- **Verified repair ([ActivityDetection.lean](Papers/arxiv_2510_07044/ActivityDetection.lean))**:
  - The stated Theorem 20 and its verbatim formula `skcRobustDelta` remain unconditionally valid without altering the definition of $\delta_{\mathrm{skc}}$: `Papers.arxiv_2510_07044.relaxedML_error_le_of_skcRobustDelta` establishes $\Vert x - z\Vert_2 \le \epsilon$ directly from $\Vert W - (\mathcal{A}(x) + \Sigma)\Vert_{2 \to 2} \le \delta_{\mathrm{skc}}(\epsilon)$ by pairing the sharp factor-$1$ SKC bound $\tau(\mathcal{A})\Vert z - x\Vert_2 \le \Vert\mathcal{A}(z - x)\Vert_{2 \to 2}$ (`robustnessConstant_le_div`) with the asymmetric trace-log-det inequality `traceLogDet_asym_ineq`. Furthermore, `traceLogDetRobustDelta_half_le_skcRobustDelta` records $\delta_{\mathrm{tld}}(\frac{\tau(\mathcal{A})}{2}\epsilon) \le \delta_{\mathrm{skc}}(\epsilon)$ for $\epsilon \ge 0$.

---

### 3. Matrix-Inverse Initialization in `Algorithm:coord_desc` for Nonzero $x^0$

- **Compiled source location (`arXiv:2510.07044v2`)**: `Sections/result_coordinate_descent.tex`, line 22 (`Algorithm:coord_desc`, citing A. Fengler et al., *IEEE Trans. Inf. Theory*, 2021) and Theorem 8 (lines 43–63), together with `Sections/proof_coordinate_descent.tex`, lines 125–126.
- **Source statement**: `Algorithm:coord_desc` accepts an arbitrary non-negative initialization $x^0 \in \mathbb{R}_+^N$ (line 16) and initializes $\Sigma' \leftarrow \Sigma^{-1}$ (line 22). The proof of Theorem 8 (`Sections/proof_coordinate_descent.tex`, lines 125–126) states that at the end of every inner iteration, $\Sigma' = (\Sigma + \sum_{n=1}^N a_n a_n^H x_n)^{-1}$.
- **Note**: For $x^0 = 0$, $(\Sigma + \sum_{n=1}^N x^0_n a_n a_n^H)^{-1} = \Sigma^{-1}$, and the Sherman–Morrison recurrence preserves the invariant. For $x^0 \in \mathbb{R}_+^N \setminus \{0\}$ (such as the NNLS warm-start mentioned in `Sections/numerics_deterministic.tex`, line 49), initializing $\Sigma' \leftarrow \Sigma^{-1}$ violates the invariant at $j = 0$, decoupling the step size from the true inverse matrix so that iterates need not decrease the objective and can converge to a non-stationary limit point.
- **Formal counterexample ([CoordinateDescent.lean](Papers/arxiv_2510_07044/CoordinateDescent.lean))**:
  - `Papers.arxiv_2510_07044.not_stationary_coordDescSeqRaw_nonzero_init` constructs an explicit `1 × 1` instance ($M = N = K = 1$, $A = (1)$, $\Sigma = (1)$, $Y = (2)$ with $\frac{1}{K} Y Y^H = (4)$, $S = 0 \le \lceil \frac{1}{2} M^2 \rceil - 1 = 0$, $\mathrm{rank}(Y) = 1 = M$, $\sigma = \mathrm{id}$, and $x^0 = (1) \in \mathbb{R}_+^1$) satisfying all hypotheses of Theorem 8. Under the verbatim initialization `coordDescSeqRaw` ($\Sigma'_0 = \Sigma^{-1} = 1$), the sequence equals the constant vector $(4)$ for every $j \ge 1$ (`MapClusterPt (EuclideanSpace.single 0 4) atTop ...`), which is proved to be neither a stationary point (`¬ IsStationaryPointOnNonneg ...`) nor a coordinate-wise global minimum (`¬ IsCoordWiseGlobalMin ...`), whereas the true unique minimizer on $\mathbb{R}_+^1$ is $(3)$.
- **Verified repair ([CoordinateDescent.lean](Papers/arxiv_2510_07044/CoordinateDescent.lean))**:
  - Initializing $\Sigma' \leftarrow (\Sigma + \sum_{n=1}^N x^0_n a_n a_n^H)^{-1}$ (`coordDescSeq`) restores the Sherman–Morrison invariant across all steps (`coordDescState_invariant`), and `Papers.arxiv_2510_07044.coordDescSeq_clusterPt_stationary_and_coordMin` proves Theorem 8 for all initializations $x^0 \in \mathbb{R}_+^N$.
  - For $x^0 = 0$, the verbatim algorithm agrees identically with `coordDescSeq` (`coordDescSeqRaw_zero_init_eq`), and `Papers.arxiv_2510_07044.coordDescSeqRaw_zero_init_clusterPt_stationary_and_coordMin` proves Theorem 8 under the unmodified initialization of `Algorithm:coord_desc`.

## Source & Attribution

- **Title**: *Robustness of Covariance Estimators with Application in Activity Detection*
- **Author(s)**: Hendrik Bernd Zarucha, Peter Jung, Giuseppe Caire
- **Copyright**: Copyright © 2025 Hendrik Bernd Zarucha, Peter Jung, Giuseppe Caire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07044 (`arXiv:2510.07044v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized results in `Papers.arxiv_2510_07044` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external `megatheorem` axioms.

- **Formalized mathematical content**: All definitions, lemmas, propositions, theorems, algorithms, and thresholding remarks compiled up to `\end{document}` in the source archive (`arXiv:2510.07044v2`), together with a joint non-vacuity witness at `(M, N, S) = (3, 8, 4)` (`joint_nonvacuity_activity_detection`) and compiling counterexamples and repairs for three statement/proof discrepancies recorded in `## Formalization Notes`.
- **Non-theorem content outside formalization scope**: Section `Simulations` (`Sections/numerics_deterministic.tex`, Figures 1(a)–1(d)) reports numerical Matlab/CVX experiments rather than mathematical theorems and is not formalized. Passing prose discussion of external literature bounds in `Sections/number_of_receive_antennas.tex` (such as citing `[Theorem 5.2]{NNLR}` for an upper bound on $\tau(\mathcal{A})$) is also excluded, whereas the paper's own inverse-quadratic antenna-threshold scaling is formalized (`adErrorsNNLSThreshold_eventually_inv_sq`, `adErrorsMLThreshold_eventually_inv_sq`).
- **Norm convention note**: In `Sections/proof_concentration_argument.tex` (line 243), the proof prose mentions the spectral norm $\Vert\cdot\Vert_{2 \to 2}$ for the NNLS robustness constant, whereas `Sections/introduction.tex` (Eq. (3)), `Sections/proof_concentration_argument.tex` (lines 272–285), and `Sections/number_of_receive_antennas.tex` (lines 63–64) use the Frobenius norm $\Vert\cdot\Vert_2$ matching `nnlsFrobObj` and `adErrorsNNLS_prob_ge`. Since $\Vert A\Vert_{2 \to 2} \le \Vert A\Vert_F$, both the theorem statement and the Frobenius-norm concentration proof are sound as formalized.

## Module Map

| Module | Mathematical Content & Key Declarations | Source Correspondence (`arXiv:2510.07044v2`) |
|:--- |:--- |:--- |
| [Papers/arxiv_2510_07044.lean](Papers/arxiv_2510_07044/) | Public umbrella exporting all eight submodules in `Papers.arxiv_2510_07044` | `AAATexMe.tex` |
| [Defs.lean](Papers/arxiv_2510_07044/Defs.lean) | `sortedEig`, `sandwichMatrix`, `covEstimatorObj`, `IsSufficientlyNiceTuple`, `IsSufficientlyConvexTuple`, `traceLogDetGenerator`, `traceLogDetObj`, `HasSignedKernelCondition`, `robustnessConstant`, `codebookOp`, `nnlsFrobObj`, `relaxedMLObj`, `coordDescSeq`, `coordDescSeqRaw`, `IsCoordWiseGlobalMin`, `IsStationaryPointOnNonneg` | `Definition:tuple_nice`, `Definition:tuple_convex`, `Definition:skc`, `Definition:robustness_constant`, `Algorithm:coord_desc` |
| [SufficientlyNice.lean](Papers/arxiv_2510_07044/SufficientlyNice.lean) | `levelSet_ev_bound_one`, `exists_covEstimator_minimizer`, `levelSet_ev_bound_two`, `isCompact_posDef_subtype_opNormBall`, `covEstimatorObj_le_of_opNorm_le_niceDelta3`, `exists_covEstimatorObj_continuity_modulus`, `niceRobustDelta`, `opNorm_sub_le_of_niceRobustDelta`, `exists_robust_modulus_of_sufficientlyNice` | Lemma 9, Lemma 10, Lemma 11, Proposition 12, Theorem 13 |
| [SufficientlyConvex.lean](Papers/arxiv_2510_07044/SufficientlyConvex.lean) | `IsSufficientlyConvexTuple.toSufficientlyNiceTuple`, `IsSufficientlyConvexTuple.linear_scaling`, `convexRobustDelta`, `opNorm_sub_le_of_convexRobustDelta`, `convexRobustDelta_eventually_linear`, `exists_linear_error_bound_of_sufficientlyConvex`, `covariance_robust`, `covariance_robust_convex_linear` | Lemma 14, Theorem 15, Theorem 3 |
| [TraceLogDet.lean](Papers/arxiv_2510_07044/TraceLogDet.lean) | `lambertW_neg_log_four_div_four`, `lambertWNeg_neg_log_four_div_four`, `isSufficientlyConvexTuple_traceLogDet`, `traceLogDetObj_eq_covEstimatorObj_add_log_det`, `traceLogDetObj_eq_self_iff`, `traceLogDetRobustDelta`, `exists_traceLogDet_minimizer`, `opNorm_sub_le_of_traceLogDet_minimizer`, `exists_traceLogDet_robust_modulus` | Lemma 16, Theorem 17 |
| [SampleRate.lean](Papers/arxiv_2510_07044/SampleRate.lean) | `hasSignedKernelCondition_iff_diff_inter_ker_eq_zero`, `robustnessConstant_pos`, `nnlr_error_bound_of_hasSignedKernelCondition`, `isCompact_nnlr_levelSet`, `isClosed_add_image_nonnegVecSet`, `col_ne_zero_of_hasSignedKernelCondition`, `exists_codebook_hasSignedKernelCondition`, `paperDefACodebook`, `not_hasSignedKernelCondition_paperDefACodebook_three_eight_four` | Theorem 5, Eq. (9), Theorem 19, Lemma 23, Lemma 24 |
| [Concentration.lean](Papers/arxiv_2510_07044/Concentration.lean) | `maxDiagRe`, `exists_sampleCov_concentration_constant`, `hasLaw_and_iIndepFun_measurement_cols` | Lemma 22, Theorem 6 (signal-plus-noise model) |
| [ActivityDetection.lean](Papers/arxiv_2510_07044/ActivityDetection.lean) | `skcRobustDelta`, `skcRobustDelta_eq_traceLogDetRobustDelta`, `exists_skcRobustDelta_ne_traceLogDetRobustDelta_half`, `relaxedML_error_le_of_skcRobustDelta`, `hasSignedKernelCondition_iff_unique_traceLogDet_minimizer`, `adErrorsNNLSThreshold`, `adErrorsNNLSThreshold_eventually_inv_sq`, `adErrorsNNLS_prob_ge`, `adErrorsMLThreshold`, `adErrorsMLThreshold_eventually_inv_sq`, `adErrorsRelaxedML_prob_ge`, `thresholding_supports_eq_of_norm_sub_le`, `adThresholdingNNLS_prob_ge`, `adThresholdingRelaxedML_prob_ge`, `joint_nonvacuity_activity_detection`, `exists_concrete_skcRobustDelta_ne_traceLogDetRobustDelta_half` | Theorem 20, Theorem 21, Theorem 6, `Remark:thresholding`, `Section:number_of_receive_antennas` |
| [CoordinateDescent.lean](Papers/arxiv_2510_07044/CoordinateDescent.lean) | `hasFDerivAt_relaxedMLObj`, `isCoordWiseGlobalMin_imp_isStationaryPointOnNonneg`, `isCompact_relaxedML_levelSet`, `relaxedMLObj_coordDescUpdate_le`, `coordDescState_invariant`, `coordDescSeq_clusterPt_stationary_and_coordMin`, `coordDescSeqRaw_zero_init_clusterPt_stationary_and_coordMin`, `not_stationary_coordDescSeqRaw_nonzero_init` | Lemma 24, `Algorithm:coord_desc`, Theorem 8 |
