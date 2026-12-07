# Realizing Fully-Connected Layers Over the Air via Reconfigurable Intelligent Surfaces (`arXiv:2505.01170v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, channel rank analysis, stochastic Gaussian noise reductions, optimization subproblems, and alternating optimization convergence guarantees of `arXiv:2505.01170v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement and formula discrepancies encountered while formalizing `arXiv:2505.01170v2` (*Realizing Fully-Connected Layers Over the Air via Reconfigurable Intelligent Surfaces* by Meng Hua, Chenghong Bian, Haotian Wu, and Deniz Gündüz) from `AirFC_Conference.tex`, together with the corresponding amended formulations and self-contained counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2505_01170/ErrataCounterexamples.lean).

---

### 1. Single-RIS LoS Rank Equality Requires Overlapping Element Support (Section II.B, Eq. (2), `AirFC_Conference.tex:123–125`)

- **Preprint statement (`arXiv:2505.01170v2`)**: For single-RIS line-of-sight (LoS) channels $H_1 \in \mathbb{C}^{M \times N}$ and $H_2 \in \mathbb{C}^{N \times M}$ of rank $1$ and diagonal unit-modulus phase-shift matrix $\Theta$, Eq. (2) writes
  $$\mathrm{rank}(H_2 \Theta H_1) = \min\{\mathrm{rank}(H_1), \mathrm{rank}(H_2)\} = 1.$$
- **Note**: Submultiplicativity always yields the upper bound $\mathrm{rank}(H_2 \Theta H_1) \le \min\{\mathrm{rank}(H_1), \mathrm{rank}(H_2)\} = 1$, which already suffices for the preprint's rank-deficiency conclusion $\mathrm{rank}(H_2 \Theta H_1) \ll \mathrm{rank}(W)$. However, exact equality $\mathrm{rank}(H_2 \Theta H_1) = 1$ fails when the active reflecting-element supports of $H_2$ and $H_1$ are disjoint, in which case $H_2 \Theta H_1 = 0$ has rank $0$ for every diagonal $\Theta$.
- **Formalized repair & counterexample**:
  - `singleRIS_rank_le`, `singleRIS_precoded_rank_le`, and `singleRIS_los_rank_le_one` (`ChannelModel.lean`) prove the unconditional upper bound $\le 1$.
  - `exists_unitModulus_singleRIS_rank_eq_one` (`ChannelModel.lean`) proves that if $\mathrm{rank}(H_1) = \mathrm{rank}(H_2) = 1$ and there exists an index $k$ with both $(H_2)_{:,k} \ne 0$ and $(H_1)_{k,:} \ne 0$, then a unit-modulus phase vector $\theta$ achieves $\mathrm{rank}(H_2 \mathrm{diag}(\theta) H_1) = 1$.
  - `erratum_singleRIS_los_disjoint_support` (`ErrataCounterexamples.lean`) exhibits rank-one outer-product channels $H_1 = b v^H$ and $H_2 = u a^H$ in $\mathbb{C}^{2 \times 2}$ for which $H_2 \mathrm{diag}(\theta) H_1 = 0$ (rank $0 \ne 1$) for all unit-modulus $\theta$.

---

### 2. Aggregated Block-Matrix Rank vs. Summed Per-Surface Channel Rank (Section II.B, Eqs. (4)–(5), `AirFC_Conference.tex:136–146`)

- **Preprint statement (`arXiv:2505.01170v2`)**: After writing $H = \hat{H}\,\mathrm{diag}(\Theta_1, \dots, \Theta_L)\,\bar{H}$ with block-concatenated matrices $\hat{H} = [\hat{H}_1, \dots, \hat{H}_L]$ and $\bar{H} = [\bar{H}_1^T, \dots, \bar{H}_L^T]^T$ in Eq. (3), Eqs. (4)–(5) write elementwise sums $\sum_{i=1}^L \hat{H}_i$ and $\sum_{i=1}^L \bar{H}_i$:
  $$\mathrm{rank}(H) \le \min\left\{\mathrm{rank}\left(\sum_{i=1}^L \hat{H}_i\right), \mathrm{rank}\left(\sum_{i=1}^L \bar{H}_i\right)\right\}, \qquad \mathrm{rank}\left(\sum_{i=1}^L \hat{H}_i\right) = \mathrm{rank}\left(\sum_{i=1}^L \bar{H}_i\right) = L.$$
- **Note**: Even under equal surface sizes $m_i = M/L$ where the matrix sums are dimensionally defined, per-surface RIS array responses can cancel across surfaces in $\sum_{i=1}^L \hat{H}_i$ and $\sum_{i=1}^L \bar{H}_i$ while the phase-shifted sum $H(\theta) = \sum_{i=1}^L \hat{H}_i \Theta_i \bar{H}_i$ has strictly larger rank. As indicated by the text ("the ranks of the aggregated channel matrices"), the intended matrices in Eqs. (4)–(5) are the block-concatenated channels $\hat{H}$ and $\bar{H}$ from Eq. (3), and rank $L$ under rank-one LoS channels holds when the $L$ steering vectors are linearly independent and each RIS response vector is nonzero.
- **Formalized repair & counterexample**:
  - `effectiveChannel_rank_le_min_agg` and `effectiveChannel_rank_le_sum_min` (`ChannelModel.lean`) establish $\mathrm{rank}(H(\theta)) \le \min(\mathrm{rank}(\hat{H}), \mathrm{rank}(\bar{H}))$ and $\mathrm{rank}(H(\theta)) \le \sum_{i=1}^L \min(\mathrm{rank}(\hat{H}_i), \mathrm{rank}(\bar{H}_i))$.
  - `aggRxChannel_rank_eq_of_los`, `aggTxChannel_rank_eq_of_los`, `effectiveChannel_rank_le_of_los`, and `exists_unitModulus_effectiveChannel_rank_eq_of_los` (`ChannelModel.lean`) prove $\mathrm{rank}(\hat{H}) = \mathrm{rank}(\bar{H}) = L$, $\mathrm{rank}(H(\theta)) \le L$, and unit-modulus achievability of $\mathrm{rank}(H(\theta)) = L$ under linearly independent steering vectors and overlapping per-surface element support.
  - `erratum_multiRIS_sum_rank_lt_effective_rank` (`ErrataCounterexamples.lean`) constructs a rank-one LoS `MultiRISSystem` with $N = L = 2$, $m_i = 1$, linearly independent steering vectors, and unit-modulus $\theta$ satisfying $\mathrm{rank}(\hat{H}_0 + \hat{H}_1) = \mathrm{rank}(\bar{H}_0 + \bar{H}_1) = 1 < 2 = \mathrm{rank}(H(\theta))$.

---

### 3. Matrix Factor Order in the Optimal Receive Combiner Formula (Section III.2, Eq. (18), `AirFC_Conference.tex:240–244`)

- **Preprint statement (`arXiv:2505.01170v2`)**: Minimizing $\|F_2 \bar{\Upsilon} - W\|_F^2 + \sigma^2 \mathrm{tr}(F_2 F_2^H)$ with $\bar{\Upsilon} = \hat{H} \Theta \bar{H} F_1$, Eq. (18) writes
  $$F_2^{\mathrm{opt}} = (\bar{\Upsilon} \bar{\Upsilon}^H + \sigma^2 I_N)^{-1} W \bar{\Upsilon}^H$$
  (and line 240 refers to differentiating with respect to $F_1^*$ rather than $F_2^*$).
- **Note**: Setting the Wirtinger derivative with respect to $F_2^*$ to zero yields the right-multiplied normal equation $F_2 (\bar{\Upsilon} \bar{\Upsilon}^H + \sigma^2 I_N) = W \bar{\Upsilon}^H$, whose unique solution for $\sigma^2 > 0$ places the inverse on the right:
  $$F_2^{\mathrm{opt}} = W \bar{\Upsilon}^H (\bar{\Upsilon} \bar{\Upsilon}^H + \sigma^2 I_N)^{-1}.$$
  Because $W \bar{\Upsilon}^H$ and $(\bar{\Upsilon}\bar{\Upsilon}^H + \sigma^2 I_N)^{-1}$ need not commute when $N \ge 2$, left-multiplying by the inverse is suboptimal in general.
- **Formalized repair & counterexample**:
  - `combinerOpt`, `combinerOpt_eq`, `isMinOn_combinerSubproblem_combinerOpt`, and `eq_combinerOpt_of_isMinOn` (`CombinerAndRIS.lean`) formalize the unique global minimizer $W \bar{\Upsilon}^H (\bar{\Upsilon}\bar{\Upsilon}^H + \sigma^2 I_N)^{-1}$ for $\sigma^2 > 0$.
  - `erratum_combiner_order_strictly_suboptimal` (`ErrataCounterexamples.lean`) exhibits a feasible $N = 2$ `MultiRISSystem` instance ($\sigma^2 = 1$, $P_{\max} = 2$) where $(\bar{\Upsilon}\bar{\Upsilon}^H + \sigma^2 I_2)^{-1} W \bar{\Upsilon}^H$ attains objective value $2$, strictly larger than the optimal value $3/2$ achieved by `combinerOpt`.

---

### 4. Linear-Term Sign in the RIS Majorization–Minimization Update (Section III.3, Eqs. (25)–(26), `AirFC_Conference.tex:288–297`)

- **Preprint statement (`arXiv:2505.01170v2`)**: Substituting the quadratic upper bound $v^H \Omega v \le \lambda_{\max} M - 2\,\mathrm{Re}\{v^H (\lambda_{\max} I_M - \Omega) v^r\} + (v^r)^H (\lambda_{\max} I_M - \Omega) v^r$ (Eq. (24)) into $v^H \Omega v - 2\,\mathrm{Re}\{v^T \varphi\} + \mathrm{tr}(W W^H)$ (Eq. (23a)), Eqs. (25)–(26) write
  $$\min_v \; -2\,\mathrm{Re}\left\{v^H \left((\lambda_{\max} I_M - \Omega) v^r - \varphi^*\right)\right\}, \qquad v^{\mathrm{opt}} = e^{j \arg\left((\lambda_{\max} I_M - \Omega) v^r - \varphi^*\right)}$$
  (with constraint line (25b) cross-referencing Eq. (24) in place of the unit-modulus constraint $|v_i| = 1$, and Eq. (20) printing $H_1^H, H_2^H$ before correcting them to $\bar{H}^H, \hat{H}^H$ in Eq. (21)).
- **Note**: Since $\mathrm{Re}(v^T \varphi) = \mathrm{Re}(v^H \varphi^*)$, adding $-2\,\mathrm{Re}(v^T \varphi)$ to $-2\,\mathrm{Re}\{v^H (\lambda_{\max} I_M - \Omega) v^r\}$ produces $+ \varphi^*$ inside the inner product:
  $$-2\,\mathrm{Re}\left\{v^H \left((\lambda_{\max} I_M - \Omega) v^r + \varphi^*\right)\right\}, \qquad v^{\mathrm{opt}} = e^{j \arg\left((\lambda_{\max} I_M - \Omega) v^r + \varphi^*\right)}.$$
  Using $-\varphi^*$ reverses the linear alignment term and can strictly increase the objective of `(P1)`.
- **Formalized repair & counterexample**:
  - `risMajorizer`, `risPhaseOpt`, `risPhaseOpt_entrywise`, `isMinOn_risMajorizer_risPhaseOpt`, and `airFCObj_risPhaseOpt_spectral_le` (`CombinerAndRIS.lean`) formalize the surrogate and phase alignment with $+\varphi^*$, establishing global majorizer optimality on `{θ | IsUnitModulusRIS θ}` and monotone descent of `airFCObj`.
  - `erratum_ris_phase_sign_strictly_suboptimal` (`ErrataCounterexamples.lean`) exhibits a feasible $N = 2$ `MultiRISSystem` instance ($\sigma^2 = 1$, $P_{\max} = 4$) where the $-\varphi^*$ formula globally maximizes `risMajorizer` over unit-modulus phases and increases `airFCObj` from $4$ to $10$, whereas `risPhaseOpt` decreases `airFCObj` from $4$ to $2$.

---

### Minor Notation Note: Singular Slackness Test in Section III.1, Eq. (13) (`AirFC_Conference.tex:209–212`)

Eq. (13) writes $\|(\Upsilon^H \Upsilon)^{-1} \Upsilon^H W\|_F^2 - P_{\max} < 0$ when testing $\lambda^{\mathrm{opt}} = 0$. In LoS or multi-RIS scenarios with $L < N$, $\Upsilon^H \Upsilon$ is singular, and at equality $\| \Upsilon^+ W \|_F^2 = P_{\max}$ the multiplier $\lambda^{\mathrm{opt}} = 0$ already satisfies complementary slackness (case 1 on line 208). In `PrecoderSubproblem.lean`, `precoderOptLambda` and `precoderOpt` test $\|\Upsilon^+ W\|_F^2 \le P_{\max}$ using the Moore–Penrose pseudoinverse `Matrix.pinv`, which handles arbitrary rank and boundary equality while reducing to $(\Upsilon^H \Upsilon)^{-1} \Upsilon^H W$ whenever $\Upsilon^H \Upsilon$ is invertible (`precoderOpt_eq_inv_of_isUnit`).

## Source & Attribution

- **Title**: *Realizing Fully-Connected Layers Over the Air via Reconfigurable Intelligent Surfaces*
- **Author(s)**: Meng Hua, Chenghong Bian, Haotian Wu, Deniz Gündüz
- **Copyright**: Copyright © 2025 Meng Hua, Chenghong Bian, Haotian Wu, Deniz Gündüz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.01170 (`arXiv:2505.01170v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2505_01170/` reside in `namespace Papers.arxiv_2505_01170` and are verified under standard Lean axioms with zero custom axioms or external megatheorems. All analytical definitions, derivations, and algorithmic guarantees in Sections II–IV of `arXiv:2505.01170v2` are formalized; the empirical MNIST and Fashion-MNIST neural-network classification experiments in Section IV are numerical simulations rather than mathematical theorems, while the analytical Rician fading channel model (Eq. (27)) and real-to-complex / complex-to-real (`R2C`/`C2R`) Euclidean isometry layers introduced in Section IV are included. Four minor statement discrepancies in the preprint (repaired with explicit hypotheses or corrected matrix order/sign) are documented with concrete counterexamples in `## Formalization Notes` and `ErrataCounterexamples.lean`.

### Reusable Prerequisites in `PaperLib` and `TauCeti`

The paper's matrix least-squares, Frobenius-ball duality, complex Gaussian noise, and unit-torus majorization–minimization arguments build on shared carriers and theorems:

- `TauCeti.Analysis.Matrix.Frobenius`: Frobenius inner product and norm on complex matrices.
- `TauCeti.Probability.Distributions.Gaussian.ProperComplex.{Basic,Affine,Moments}`: circularly symmetric proper complex Gaussian measures $\mathcal{CN}(m, C)$ and exact first/second moment identities.
- `PaperLib.Optimization.FrobeniusLeastSquares.TikhonovSpectral`: left-multiplication Frobenius Tikhonov functional, spectral norm trajectory, strict antitonicity on $(0, \infty)$, upper bound $\sqrt{\|A^H W\|_F^2 / P}$, and Moore–Penrose pseudoinverse limit as $\lambda \to 0^+$.
- `PaperLib.Optimization.FrobeniusLeastSquares.TikhonovBall`: global optimality and KKT Lagrange multiplier existence/uniqueness on Frobenius balls $\{X : \|X\|_F^2 \le P\}$ (slack and active regimes) and conjugate-transpose duality for right-multiplication Tikhonov / linear MMSE problems.
- `PaperLib.Optimization.FrobeniusLeastSquares.TorusQuadraticMM`: Hermitian quadratic majorization–minimization on the complex unit torus $\mathbb{T}^M$, spectral and trace curvature bounds, closed-form phase alignment $\exp(j \arg c_i)$, and trace–Hadamard diagonal compression.

## Module Structure

- [`ChannelModel.lean`](Papers/arxiv_2505_01170/ChannelModel.lean) — **Section II.A–B & Section IV**:
  - Digital complex fully-connected layer $y = W x + b$ (`digitalFCLayer`).
  - Multi-RIS MIMO system (`MultiRISSystem`), equal element partition (`equalPartitionElements`), unit-modulus phase constraint (`IsUnitModulusRIS`), block-concatenated channels $\bar{H}, \hat{H}$, block-diagonal phase matrix $\Theta = \mathrm{diag}(\Theta_1, \dots, \Theta_L)$, and effective channel factorization $H(\theta) = \sum_{i=1}^L \hat{H}_i \Theta_i \bar{H}_i = \hat{H} \Theta \bar{H}$ (`effectiveChannel_eq_agg_mul`).
  - Single-RIS and multi-RIS rank bounds (`singleRIS_rank_le`, `singleRIS_precoded_rank_le`, `effectiveChannel_rank_le_min_agg`, `effectiveChannel_rank_le_sum_min`) and rank-one LoS full-rank achievability $\mathrm{rank}(H(\theta)) = L$ (`aggRxChannel_rank_eq_of_los`, `aggTxChannel_rank_eq_of_los`, `effectiveChannel_rank_le_of_los`, `exists_unitModulus_effectiveChannel_rank_eq_of_los`).
  - Rician fading channel (`ricianChannel`, `ricianChannel_power_weights`, `tendsto_ricianChannel_atTop`) and `R2C`/`C2R` Euclidean norm-preserving linear equivalence (`r2cLinearEquiv`, `r2cEuclideanIsometry`).
- [`ProblemFormulation.lean`](Papers/arxiv_2505_01170/ProblemFormulation.lean) — **Section II.C & Section III Reductions**:
  - Over-the-air received signal $y = F_2(H(\theta) F_1 x + n) + b$ (`airFCReceivedSignal`) and complex AWGN measure $n \sim \mathcal{CN}(0, \sigma^2 I_N)$ (`complexAWGNMeasure`).
  - Exact Bochner-integral identities $\mathbb{E}_n[\|F_2 n\|_2^2] = \sigma^2 \mathrm{tr}(F_2 F_2^H) = \sigma^2 \|F_2\|_F^2$ (`integral_mulVec_norm_sq_complexAWGN`, `integral_mulVec_norm_sq_complexAWGN_eq_trace`) and expected squared signal error $\mathbb{E}_n[\|y - (Wx + b)\|_2^2] = \|(F_2 H(\theta) F_1 - W)x\|_2^2 + \sigma^2 \|F_2\|_F^2$ (`airFC_expected_signal_error`).
  - Imitation error problem `(P1)` (`airFCObj`, `airFCObj_eq_stochastic`, `AirFCFeasible`) and exact reductions to the precoder (`airFCObj_eq_precoderObj`), combiner (`airFCObj_eq_combinerObj`), and RIS Hadamard–quadratic (`airFCObj_eq_risQuadObj`) subproblems.
- [`PrecoderSubproblem.lean`](Papers/arxiv_2505_01170/PrecoderSubproblem.lean) — **Section III.1 (Eqs. (9)–(16))**:
  - QCQP Lagrangian $\mathcal{L}(F_1, \lambda)$ (`precoderLagrangian`), damped closed-form candidate $F_1(\lambda) = (\Upsilon^H \Upsilon + \lambda I_N)^{-1} \Upsilon^H W$ (`precoderCand`), eigendecomposition power trajectory (`precoderCand_norm_sq_eq_spectral`), strict monotonicity (`precoderCand_norm_sq_strictAnti`), and bisection upper bound $\lambda^{\mathrm{up}}$ (`precoderSpectralUpperBound`, `precoderSpectralUpperBound_eq`).
  - Optimal dual variable $\lambda^{\mathrm{opt}}$ (`precoderOptLambda`) and global precoder minimizer `precoderOpt` satisfying feasibility (`precoderOpt_norm_sq_le`), complementary slackness (`precoderOpt_complementary_slackness`), nonsingular slack closed form (`precoderOpt_eq_inv_of_isUnit`), and global optimality over $\{F_1 : \|F_1\|_F^2 \le P_{\max}\}$ (`isMinOn_precoderSubproblem_precoderOpt`, `eq_precoderOpt_of_isMinOn_active`).
- [`CombinerAndRIS.lean`](Papers/arxiv_2505_01170/CombinerAndRIS.lean) — **Section III.2–3 (Eqs. (17)–(26))**:
  - Unique global MMSE receive combiner $F_2^{\mathrm{opt}} = W \bar{\Upsilon}^H (\bar{\Upsilon}\bar{\Upsilon}^H + \sigma^2 I_N)^{-1}$ (`combinerOpt`, `isMinOn_combinerSubproblem_combinerOpt`, `eq_combinerOpt_of_isMinOn`).
  - RIS phase-shift majorizer (`risMajorizer`), spectral ($\lambda_{\max}(\Omega)$) and trace ($\mathrm{Re}(\mathrm{tr}\,\Omega)$) curvature bounds (`risCurvatureBound`, `risTraceBound`), closed-form unit-modulus phase update (`risPhaseOpt`, `risPhaseOpt_entrywise`), global minimization of the surrogate (`isMinOn_risMajorizer_risPhaseOpt`), and monotone descent of `airFCObj` (`airFCObj_risPhaseOpt_spectral_le`, `airFCObj_risPhaseOpt_trace_le`).
- [`AlternatingOptimization.lean`](Papers/arxiv_2505_01170/AlternatingOptimization.lean) — **Section III.4 (Algorithm 1)**:
  - Alternating optimization iteration (`aoStep`, `aoStepTrace`, `aoIterate`), feasibility preservation (`aoIterate_feasible`, `aoIterate_feasible_of_pos`), three-block descent chain (`aoStep_block_descent`), monotone objective convergence (`aoIterate_obj_antitone`, `aoIterate_obj_tendsto`), finite-time termination for any positive threshold $\varepsilon > 0$ (`aoIterate_stopping_criterion`), and concrete two-RIS LoS full-rank strict-descent witnesses (`airFC_multiRIS_LoS_witness`, `airFC_active_power_LoS_witness`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2505_01170/ErrataCounterexamples.lean) — **Counterexamples for Repaired Discrepancies**:
  - Concrete `MultiRISSystem` and matrix counterexamples (`erratum_singleRIS_los_disjoint_support`, `erratum_multiRIS_sum_rank_lt_effective_rank`, `erratum_combiner_order_strictly_suboptimal`, `erratum_ris_phase_sign_strictly_suboptimal`) accompanying `## Formalization Notes`.
