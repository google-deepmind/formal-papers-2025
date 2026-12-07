# Formalization of `arXiv:2512.18600v1`: 3D Rainbow Beamforming for Wideband LEO Satellite Communications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During formalization of Juha Park, Seokho Kim, Wonjae Shin, and H. Vincent Poor, *Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D Rainbow Beamforming Approach* (`arXiv:2512.18600v1`), four minor statement discrepancies in intermediate or remark equations were identified and verified by concrete counterexamples in [`Errata.lean`](Papers/arxiv_2512_18600/Errata.lean) (proved under standard Lean axioms).

### 1. Missing Factor of $\pi$ in the Phase Residual $\delta_m^{(n_x,n_y)}$ (Section III-B)

- **Source location**: `arXiv:2512.18600v1`, Section III-B, inline definition of $\delta_m^{(n_x,n_y)}$ immediately preceding Eq. (15).
- **Printed statement** (for $1$-indexed $n_x \in \{1,\dots,N_x\}$, $n_y \in \{1,\dots,N_y\}$, $m \in \{1,\dots,M\}$):
  $$\delta_m^{(n_x,n_y)} \triangleq -\angle\alpha^{(m)} + \frac{f_m}{f_{\mathrm{c}}}\bigl((n_x - 1)u_{\mathrm{des}}^{(m)} + (n_y - 1)v_{\mathrm{des}}^{(m)}\bigr).$$
- **Note**: In Section II-B (Eqs. (2)–(3)), the URA steering vector $\mathbf{a}^{(m)}(u, v) = \mathbf{a}_x^{(m)}(u) \otimes \mathbf{a}_y^{(m)}(v)$ carries a factor of $\pi$ in its exponent, namely $-j\pi\frac{f_m}{f_{\mathrm{c}}}\bigl((n_x - 1)u + (n_y - 1)v\bigr)$ (written $(i_x u + i_y v)$ in $0$-based `Fin Nx × Fin Ny` indices). Omitting $\pi$ from $\delta_m^{(n_x,n_y)}$ breaks the identity between $F(\boldsymbol{\alpha}, \mathbf{T}, \boldsymbol{\Phi}) = \sum_{m=1}^M \mathrm{Re}\bigl((\alpha^{(m)})^* \mathbf{a}^{(m)}(u_{\mathrm{des}}^{(m)}, v_{\mathrm{des}}^{(m)})^{\mathrm{H}} \mathbf{w}^{(m)}(\mathbf{T}, \boldsymbol{\Phi})\bigr)$ (Eq. (11)) and the antenna-element sum decomposition (Eq. (15)), so the phase-shifter update $\phi^{\star(n_x,n_y)} = -\angle S(\boldsymbol{\alpha}, \tau^{(n_x,n_y)})$ (Eq. (16)) fails to maximize $F(\boldsymbol{\alpha}, \mathbf{T}, \boldsymbol{\Phi})$.
- **Amended formula**:
  $$\delta_m^{(n_x,n_y)} \triangleq -\angle\alpha^{(m)} + \pi\frac{f_m}{f_{\mathrm{c}}}\bigl((n_x - 1)u_{\mathrm{des}}^{(m)} + (n_y - 1)v_{\mathrm{des}}^{(m)}\bigr).$$
- **Lean verification**: [`deltaPhase`](Papers/arxiv_2512_18600/RainbowBeamforming.lean) implements the repaired $0$-indexed formula so [`rainbowObjectiveF_eq_sum_elemSubcarrierSum`](Papers/arxiv_2512_18600/RainbowBeamforming.lean) and [`rainbowObjectiveF_eq_sum_cos`](Papers/arxiv_2512_18600/RainbowBeamforming.lean) hold identically; [`erratum_deltaPhase_missing_pi`](Papers/arxiv_2512_18600/Errata.lean) exhibits a $2 \times 1$ URA counterexample (`Nx = 2, Ny = 1, M = 1, fc = 1, df = 1, uDes = 1, vDes = 0`, `InUVDisk 1 0`) where `rainbowObjectiveF` equals $0$, the unscaled formula `unscaledObjectiveF` equals $1 + \cos 1 > 0$, and the phase shift computed without $\pi$ is strictly suboptimal for `rainbowObjectiveF`.

### 2. Direction of Inequality and Convergence Scope in Remark 1 (Section III-B)

- **Source location**: `arXiv:2512.18600v1`, Section III-B, Remark 1.
- **Printed statement**: States that $F(\boldsymbol{\alpha}, \mathbf{T}, \boldsymbol{\Phi})$ is "bounded below by $M N_{\mathrm{rx}}$" and uses this together with monotone increase of $F$ to conclude convergence of Algorithm 1 "to a local optimum".
- **Note**: First, because $\sum_{m=1}^M \lVert \mathbf{w}^{(m)}(\mathbf{T}, \boldsymbol{\Phi}) - \alpha^{(m)} \mathbf{a}^{(m)}(u_{\mathrm{des}}^{(m)}, v_{\mathrm{des}}^{(m)})\rVert^2 = 2 M N_{\mathrm{rx}} - 2 F(\boldsymbol{\alpha}, \mathbf{T}, \boldsymbol{\Phi}) \ge 0$ (Eq. (11)) and each iteration of Algorithm 1 monotonically increases $F(\boldsymbol{\alpha}, \mathbf{T}, \boldsymbol{\Phi})$, convergence requires an **upper** bound on $F$, and indeed $M N_{\mathrm{rx}}$ is the tight upper bound whereas $-M N_{\mathrm{rx}}$ is the tight lower bound. Second, bounded monotonicity alone guarantees convergence of the objective value sequence $F^{(t)}$ to a limit $L \le M N_{\mathrm{rx}}$ (and correspondingly convergence of the least-squares error sequence), rather than convergence of the iterates $(\boldsymbol{\alpha}^{(t)}, \mathbf{T}^{(t)}, \boldsymbol{\Phi}^{(t)})$ to a local optimum; [`algorithm1Iter_converges`](Papers/arxiv_2512_18600/RainbowBeamforming.lean) and [`algorithm1Iter_error_converges`](Papers/arxiv_2512_18600/RainbowBeamforming.lean) formalize this objective-value convergence.
- **Formalized statement**:
  $$-M N_{\mathrm{rx}} \le F(\boldsymbol{\alpha}, \mathbf{T}, \boldsymbol{\Phi}) \le M N_{\mathrm{rx}}.$$
- **Lean verification**: Proved in [`rainbowObjectiveF_bounds`](Papers/arxiv_2512_18600/RainbowBeamforming.lean) and used to establish [`algorithm1Iter_converges`](Papers/arxiv_2512_18600/RainbowBeamforming.lean); refuted as a lower bound on a $1 \times 1$ URA (`Nx = 1, Ny = 1, M = 1`) with unit-modulus $\alpha^{(1)} = -1$ in [`erratum_remark1_upper_bound`](Papers/arxiv_2512_18600/Errata.lean), where `rainbowObjectiveF` evaluates to $-1 < 1 = M N_{\mathrm{rx}}$.

### 3. Intermediate Periodicity and Fraction Steps in Appendix A (Proof of Proposition 1)

- **Source location**: `arXiv:2512.18600v1`, Appendix A, Eqs. (49) and (50).
- **Printed statements**:
  $$\tau^{\star(n_x+1,n_y)} - \tau^{\star(n_x,n_y)} = \frac{u_{\mathrm{des}}^{(p)} f_p - u_{\mathrm{des}}^{(q)} f_q}{2 f_{\mathrm{c}}(f_p - f_q)} + \frac{\beta}{2\pi(f_p - f_q)},$$
  $$\tau^{\star(n_x+1,n_y)} - \tau^{\star(n_x,n_y)} = u_{\mathrm{des}}^{(p)} + \frac{u_{\mathrm{des}}^{(p)} - u_{\mathrm{des}}^{(q)}}{2 f_{\mathrm{c}}(f_p - f_q)} f_q + \frac{\beta}{2\pi(f_p - f_q)}.$$
- **Note**: First, passing from $e^{-j 2\pi(f_p - f_q)\Delta\tau} = e^{-j\frac{\pi}{f_{\mathrm{c}}}(f_p u_{\mathrm{des}}^{(p)} - f_q u_{\mathrm{des}}^{(q)})}$ (Eq. (48)) via $2\pi$-periodicity divides $2\pi\beta$ by $2\pi(f_p - f_q)$, cancelling $2\pi$ to yield $+\frac{\beta}{f_p - f_q}$ rather than $+\frac{\beta}{2\pi(f_p - f_q)}$. Second, rewriting $\frac{u_{\mathrm{des}}^{(p)} f_p - u_{\mathrm{des}}^{(q)} f_q}{2 f_{\mathrm{c}}(f_p - f_q)}$ via $\frac{ax - by}{x - y} = a + \frac{a - b}{x - y}y$ retains the factor $\frac{1}{2 f_{\mathrm{c}}}$ on the first term, giving $\frac{u_{\mathrm{des}}^{(p)}}{2 f_{\mathrm{c}}}$ rather than $u_{\mathrm{des}}^{(p)}$. Proposition 1 itself holds without modification and is proved in full generality in [`exists_infeasible_desiredMapping`](Papers/arxiv_2512_18600/RainbowBeamforming.lean).
- **Amended formulas**:
  $$\tau^{\star(n_x+1,n_y)} - \tau^{\star(n_x,n_y)} = \frac{u_{\mathrm{des}}^{(p)} f_p - u_{\mathrm{des}}^{(q)} f_q}{2 f_{\mathrm{c}}(f_p - f_q)} + \frac{\beta}{f_p - f_q} = \frac{u_{\mathrm{des}}^{(p)}}{2 f_{\mathrm{c}}} + \frac{u_{\mathrm{des}}^{(p)} - u_{\mathrm{des}}^{(q)}}{2 f_{\mathrm{c}}(f_p - f_q)} f_q + \frac{\beta}{f_p - f_q}.$$
- **Lean verification**: [`appendixA_periodicity_repaired`](Papers/arxiv_2512_18600/Errata.lean) and [`appendixA_fraction_repaired`](Papers/arxiv_2512_18600/Errata.lean) prove the amended identities, while [`erratum_appendixA_algebra`](Papers/arxiv_2512_18600/Errata.lean) refutes both directions of the printed periodicity relation and the printed fraction rewrite on valid positive OFDMA subcarrier frequencies (`fc = 2, df = 1, M = 2`) and UV-disk directions (`InUVDisk 0 0`, `InUVDisk 1 0`).

### 4. Summation Index Swap in the Section IV-C Lagrangian

- **Source location**: `arXiv:2512.18600v1`, Section IV-C, Eq. (22) for $L(\mathbf{B}, \mathbf{P})$.
- **Printed statement**:
  $$\sum_{m=1}^M \mu_k\left(\sum_{k=1}^K p_k^{(m)} - P_k\right).$$
- **Note**: In Problem (21) (power budget constraint Eq. (21c)), each user $k \in \{1,\dots,K\}$ is subject to the per-user power budget $\sum_{m=1}^M p_k^{(m)} \le P_k$ with Lagrange multiplier $\mu_k \ge 0$, matching the partial derivative Eq. (24), stationarity condition Eq. (26), and complementary slackness condition Eq. (28). In the printed Lagrangian, the outer sum is over $m$ with an unbound index $k$ on $\mu_k$ and $P_k$ while the inner sum runs over $k$.
- **Amended formula**:
  $$\sum_{k=1}^K \mu_k\left(\sum_{m=1}^M p_k^{(m)} - P_k\right).$$
- **Lean verification**: [`jspaLagrangian`](Papers/arxiv_2512_18600/ResourceAllocation.lean) uses the repaired per-user power multiplier sum; [`jspaLagrangian_eq_repairedPowerSum`](Papers/arxiv_2512_18600/Errata.lean) and [`erratum_lagrangian_index_swap`](Papers/arxiv_2512_18600/Errata.lean) verify that `jspaLagrangian` matches the repaired sum while the printed sum differs on $K = 2, M = 1$ with $P = [1, 2]$.

## Source & Attribution

- **Title**: *Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D Rainbow Beamforming Approach*
- **Author(s)**: Juha Park, Seokho Kim, Wonjae Shin, H. Vincent Poor
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2512.18600 (`arXiv:2512.18600v1`, submitted 2025-12-21, updated 2025-12-23, `cs.IT` / `math.IT`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2512_18600.lean`, `Papers/arxiv_2512_18600/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2512.18600v1`. Mathematical statements, definitions, and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Axioms**: Every theorem, proposition, lemma, and counterexample in `Papers.arxiv_2512_18600` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Scope**: Formalizes the mathematical content of Sections I–V and Appendix A of `arXiv:2512.18600v1` (numerical simulation plots and empirical runtime benchmarks in Section V are outside theorem scope, while all analytical formulas, baseline beamformers, MaxCH allocation, active user ratio, and utilized power identities in Section V are formalized): OFDMA subcarrier and UV-plane geometry, 3D URA Kronecker steering vectors, Rician channel fading and proper complex Gaussian post-beamforming noise variance, JPTA analog beamforming, Proposition 1 (infeasibility of arbitrary 3D rainbow beam-direction mappings for $M \ge 3$ subcarriers, plus sharpness for $M \le 2$), the least-squares rainbow beamforming reformulation and Algorithm 1 alternating maximization with monotone convergence and 1D grid-search approximation bounds (Remark 2), the Rician ergodic rate Jensen upper bound and $\kappa \to \infty$ deterministic LOS limit, continuous relaxation and KKT optimality of the JSPA problem via MFCQ, Proposition 2 (exclusive subcarrier allocation) and water-filling power allocation, Algorithm 2 (Greedy JSPA) discrete feasibility and iteration cardinality invariant (Remark 3), Section V path-loss/noise/baseline models, and concrete intended-domain joint witnesses.
- **Formalization notes**: Four minor statement discrepancies in intermediate or remark equations of `arXiv:2512.18600v1` are documented with concrete Lean 4 counterexamples and amended statements in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2512_18600/Errata.lean).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`SystemModel.lean`](Papers/arxiv_2512_18600/SystemModel.lean) | Section II | `subcarrierFreq`, `uvOfSpherical`, `InUVDisk`, `uraSteering`, `uraSteering_eq_kronecker`, `channelVec`, `IsRicianGain`, `ricianGain_secondMoment_eq`, `jptaBeamformer`, `beamGain`, `beamGain_le`, `slotSumThroughput`, `timeAvgSumThroughput` |
| [`RainbowBeamforming.lean`](Papers/arxiv_2512_18600/RainbowBeamforming.lean) | Section III & Appendix A | `HasFullBeamGain`, `exists_infeasible_desiredMapping` (Prop. 1), `exists_hasFullBeamGain_of_le_two`, `rainbowLeastSquaresError`, `rainbowObjectiveF`, `rainbowObjectiveF_bounds`, `optimalAlpha`, `optimalPhi`, `optimalTTD`, `algorithm1Iter_monotone`, `algorithm1Iter_converges` |
| [`ResourceAllocation.lean`](Papers/arxiv_2512_18600/ResourceAllocation.lean) | Section IV-A–C | `avgChannelSNR`, `ergodicRateUpperBound`, `ergodicRate_le_upperBound`, `DiscreteJSPAFeasible`, `RelaxedJSPAFeasible`, `sSup_discreteJSPA_eq_sSup_relaxedJSPA`, `jspaLagrangian`, `IsJSPAKKTPoint`, `jspaNonlinearProgram_hasMFCQ`, `proposition2_exclusiveSubcarrierAllocation`, `isJSPAKKTPoint_waterFilling` |
| [`GreedyJSPA.lean`](Papers/arxiv_2512_18600/GreedyJSPA.lean) | Section IV-D | `waterFillDemand`, `waterFillLevel`, `waterFillLevel_spec`, `waterFillLevel_unique`, `waterFillPower`, `waterFillPower_isMax`, `greedySelectUser`, `greedyJSPAAssign`, `greedyJSPAAssignPrefix_card`, `greedyJSPABinary`, `greedyJSPAPower`, `greedyJSPA_discreteFeasible` |
| [`SignalAndNoise.lean`](Papers/arxiv_2512_18600/SignalAndNoise.lean) | Sections II-C, III-B, IV-A, IV-C | `passbandJPTASignal_eq_baseband`, `receivedPostBFSignal_exclusive`, `noiseCovMatrix`, `jptaPostBFNoise_secondMoment_eq`, `elemSubcarrierSum_norm_sub_le`, `gridSearch_approx_bound`, `ricianErgodicRate_le_upperBound`, `ricianGain_meanSq_sub_los_eq`, `ricianGain_meanSq_sub_los_tendsto_zero`, `mem_optimalUserSet_iff_rate_max`, `isJSPAKKTPoint_subcarrier_argmax`, `isJSPAKKTPoint_power_argmax`, `isJSPAKKTPoint_power_argmax_iff_subcarrier_argmax` |
| [`PerformanceEvaluation.lean`](Papers/arxiv_2512_18600/PerformanceEvaluation.lean) | Sections I-A & V | `freeSpaceChannelPower`, `thermalNoisePower`, `IsMaxGainDirection`, `exists_isMaxGainDirection`, `beamDirectionError`, `bhSquintBeamformer`, `bhSquintBeamformer_eq_centerSteering_all`, `bhNoSquintBeamformer`, `beamSharingBeamformer`, `maxCH_discreteFeasible`, `activeUserCount`, `activeUserRatio`, `totalUtilizedPower_greedyJSPA`, `intendedDomain_rainbowBF_witness`, `intendedDomain_jspa_witness` |
| [`Errata.lean`](Papers/arxiv_2512_18600/Errata.lean) | Sections III-B, IV-C & Appendix A | `erratum_deltaPhase_missing_pi`, `erratum_remark1_upper_bound`, `appendixA_periodicity_repaired`, `appendixA_fraction_repaired`, `erratum_appendixA_algebra`, `jspaLagrangian_eq_repairedPowerSum`, `erratum_lagrangian_index_swap` |
