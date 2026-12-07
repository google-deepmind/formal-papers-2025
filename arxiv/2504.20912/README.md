# Secrecy-Sensing Optimization of RIS-Assisted Full-Duplex ISAC Networks (`arXiv:2504.20912v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elmehdi Illi, Ahmad Bazzi, Marwa Qaraqe, and Ali Ghrayeb, *"On the Secrecy-Sensing Optimization of RIS-assisted Full-Duplex Integrated Sensing and Communication Network"*, `arXiv:2504.20912v1`.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified while formalizing Elmehdi Illi, Ahmad Bazzi, Marwa Qaraqe, and Ali Ghrayeb, *"On the Secrecy-Sensing Optimization of RIS-assisted Full-Duplex Integrated Sensing and Communication Network"*, `arXiv:2504.20912v1` (`Paper_VF.tex`). Each entry includes a compiling counterexample on genuine system carriers and the corresponding corrected formulation.

---

### 1. Remark 4 (Section II-C, Eqs. (33)–(34)): Radar Cross-Section Factor $\rho_l$ vs. $\rho_l^2$ in Echo SINR

- **Compiled Location**: Section II-C, Remark 4, Eqs. (33)–(34).
- **Statement in Source**: Eq. (34) writes
  $$\gamma_{\mathrm{echo}}^{(l)} = \frac{\rho_l\,\mathrm{Tr}[\mathbf{H}_{BE_l}\mathbf{C}_s]\,\mathbf{f}_l^H \widetilde{\mathbf{h}}_{E_l B}\widetilde{\mathbf{h}}_{E_l B}^H \mathbf{f}_l}{\mathcal{L}_{BRE_l}\,\mathbf{f}_l^H \mathbf{R}_l \mathbf{f}_l}.$$
- **Note**: By Eq. (30) and the two-way target echo channel definition $\mathbf{H}_{BE_l B} = \rho_l \widetilde{\mathbf{h}}_{E_l B} \widetilde{\mathbf{h}}_{BE_l}$ (between Eqs. (17) and (19)), where $\widetilde{\mathbf{h}}_{BE_l} = \mathbf{h}_{BE_l} / \sqrt{\mathcal{L}_{BRE_l}}$, expanding $\mathbf{H}_{BE_l B}\mathbf{C}_s\mathbf{H}_{BE_l B}^H$ carries $\rho_l^2$ rather than $\rho_l$.
- **Counterexample and formalization**:
  - Counterexample: [`echoSINR_linear_rho_counterexample`](Papers/arxiv_2504_20912/Metrics.lean) exhibits unit channels with $\rho_l = 2$, where `echoSINR` equals $4$, whereas the linear-$\rho_l$ formula evaluates to $2 \neq 4$.
  - Repair: [`echoSINR_eq_proportional_targetSensingPower`](Papers/arxiv_2504_20912/Metrics.lean) proves the exact identity with $\rho_l^2$.

---

### 2. Problem $P_3$ (Section III-B.2, Eq. (41)): Omission of the Epigraph Sensing Power Constraint $P_s^{(l)} \ge \alpha$

- **Compiled Location**: Section III-B.2, Problem $P_3$, Eq. (41).
- **Statement in Source**: When reformulating Problem $P_2$ (Eq. (36)) into Problem $P_3$ (Eq. (41)), the epigraph lower bound $P_s^{(l)} = \mathrm{Tr}[\mathbf{H}_{BE_l}\mathbf{C}_s] \ge \alpha$ (Eq. (36f)) is omitted from the constraint list of $P_3$, leaving $\alpha$ unconstrained in the remaining inequalities. (In addition, Eq. (41e) swaps the dummy summation index $k$ with $h$.)
- **Note**: Without $P_s^{(l)} \ge \alpha$, any transmit tuple $(\mathbf{p}, \{\mathbf{W}_j\}, \mathbf{C}_z)$ satisfying the communication SINR and power-budget constraints satisfies the printed constraints of $P_3$ for arbitrarily large $\alpha \in \mathbb{R}$, making $\max \alpha = +\infty$ even when the physical target sensing power $P_s^{(l)}$ is bounded by $P_{\max}$.
- **Counterexample and formalization**:
  - Counterexample: [`p3_omitted_sensing_bound_unbounded`](Papers/arxiv_2504_20912/Optimization.lean) constructs a feasible transmit configuration with `targetSensingPower = 1` that satisfies all printed constraints of $P_3$ for arbitrarily large $\alpha > M$ ($M \in \mathbb{R}$).
  - Repair: [`IsFeasibleP3`](Papers/arxiv_2504_20912/Optimization.lean) retains `∀ l, α ≤ targetSensingPower HBE Cs l`, and [`exists_isFeasibleP2_iff_isFeasibleP3`](Papers/arxiv_2504_20912/Optimization.lean) proves exact feasibility equivalence between $\exists \mathbf{r},\, P_2(\mathbf{r}, \mathbf{p}, \mathbf{W}, \mathbf{C}_z, \mathbf{q}, \alpha)$ and $P_3(\mathbf{p}, \mathbf{W}, \mathbf{C}_z, \alpha)$.

---

### 3. SCA Taylor Constraint (Section III-B.2, Eqs. (43) & (44b)): Inequality Direction of the Linearized Uplink SINR Bound

- **Compiled Location**: Section III-B.2, Eq. (43) and Problem $P_4^{(n)}$, Eq. (44b).
- **Statement in Source**: The source writes the first-order Taylor approximation (Eq. (42))
  $$\mathbf{h}_{V_k B}^H \mathbf{D}_k^{-1} \mathbf{h}_{V_k B} \ge 2\mathbf{h}_{V_k B}^H [\mathbf{D}_k^{(n)}]^{-1}\mathbf{h}_{V_k B} - \mathbf{h}_{V_k B}^H [\mathbf{D}_k^{(n)}]^{-1} \mathbf{D}_k [\mathbf{D}_k^{(n)}]^{-1}\mathbf{h}_{V_k B}$$
  and then writes the surrogate constraint (Eq. (43)) as
  $$\frac{\gamma_B^{(\min)}}{p_k} - 2\mathbf{h}_{V_k B}^H [\mathbf{D}_k^{(n)}]^{-1}\mathbf{h}_{V_k B} + \mathbf{h}_{V_k B}^H [\mathbf{D}_k^{(n)}]^{-1}\mathbf{D}_k[\mathbf{D}_k^{(n)}]^{-1}\mathbf{h}_{V_k B} \ge 0.$$
  (Eq. (44b) also writes $\mathbf{h}_{V_k B}^H$ on the right instead of $\mathbf{h}_{V_k B}$.)
- **Note**: Because the Taylor right-hand side is a global *lower* bound on $\mathbf{h}_{V_k B}^H \mathbf{D}_k^{-1} \mathbf{h}_{V_k B}$ (by convexity of $\mathbf{D} \mapsto \mathbf{h}^H \mathbf{D}^{-1} \mathbf{h}$ on $\mathbf{D} \succ 0$), requiring the lower bound to be $\ge \gamma_B^{(\min)} / p_k$ corresponds to $f_k(\mathbf{p}, \{\mathbf{W}_j\}, \mathbf{C}_z) \le 0$ (a convex sublevel set of the convex function $f_k$ established in Theorem 1), whereas $f_k \ge 0$ reverses the inequality direction, produces a non-convex superlevel set, and admits points that violate the true uplink SINR threshold $\gamma_B^{(\min)}$.
- **Counterexample and formalization**:
  - Counterexample: [`scaSurrogateFn_superlevel_counterexample`](Papers/arxiv_2504_20912/Optimization.lean) constructs an explicit scalar system with $\gamma_B^{(\min)} = 2$, $p_1 = 1/2 > 0$, $D_1^{(n)} = 1$, and $D_1 = 1$ (with $h_{V_1 B} = 1$, $\sigma_{n,B}^2 = 1$, $\mathbf{W}_1 = 0$, $\mathbf{C}_z = 0$) where `scaSurrogateFn ≥ 0` holds ($2/(1/2) - 2 + 1 = 3 \ge 0$) while the true optimal uplink SINR is $(1/2) \cdot 1 = 1/2 < 2 = \gamma_B^{(\min)}$.
  - Repair: [`convexOn_scaSurrogateFn`](Papers/arxiv_2504_20912/Optimization.lean) formalizes Theorem 1 (convexity of `scaSurrogateFn`), and [`scaSurrogateFn_nonpos_imp_optUlBsSINR_ge`](Papers/arxiv_2504_20912/Optimization.lean) proves that `scaSurrogateFn ≤ 0` soundly guarantees `optUlBsSINR ≥ γBmin` and defines the convex inner approximation [`IsFeasibleP4`](Papers/arxiv_2504_20912/Optimization.lean).

---

### 4. Section III-B.3 SDP Lifting (Problem $P_5$, Eq. (49) & Eq. (50)): Gram Matrix Orientation, Missing Factors, and Multi-Target Cross-Echo Terms

- **Compiled Location**: Section III-B.3, Problem $P_5$ (Eq. (49)) and Eq. (50).
- **Discrepancies**:
  1. **Row-vector Gram orientation (Eq. (49))**: In Section II-A, $\mathbf{q} \in \mathbb{C}^{1 \times N}$ is defined as a row vector. Its $N \times N$ Hermitian rank-one Gram matrix satisfying $|\mathbf{q}\overline{\mathbf{h}}|^2 = \mathrm{Tr}[\mathbf{Q}(\overline{\mathbf{h}}\overline{\mathbf{h}}^H)]$ is $\mathbf{Q} = \mathbf{q}^H \mathbf{q}$ (`risGramMatrix q = outerRow q`), whereas $\mathbf{q}\mathbf{q}^H$ is a $1 \times 1$ scalar and $\mathbf{q}^T \mathbf{q}^*$ conjugates the quadratic form.
  2. **Constraint (C4) (Eq. (49e))**: The source omits the transmit power factor $p_{k'}$ before $\mathrm{Tr}[\mathbf{Q}\overline{\mathbf{H}}_{V_{k'}E_l}]$ in the eavesdropper interference sum and omits the right-hand side $0$ in $\le 0$.
  3. **Constraint (C5) (Eq. (49f))**: The source writes $\mathrm{Tr}[\mathbf{Q}\mathbf{G}_{BE_l}] \ge \alpha$ instead of $\mathrm{Tr}[\mathbf{Q}\mathbf{S}_{BE_l}] \ge \alpha$ with $\mathbf{S}_{BE_l} = \overline{\mathbf{H}}_{BE_l}\mathbf{C}_s\overline{\mathbf{H}}_{BE_l}^H$ (since $\mathbf{G}_{BE_l}$ is not defined in Section III-B.3).
  4. **Uplink interference matrix $\mathbf{E}_k(\mathbf{Q})$ (Eq. (50))**: The target echo sum omits $\rho_l^2$ before $\mathrm{Tr}[\mathbf{Q}\overline{\mathbf{H}}_{BE_l}\mathbf{C}_s\overline{\mathbf{H}}_{BE_l}^H]$ and expands $\mathbf{H}_{BEB}\mathbf{C}_s\mathbf{H}_{BEB}^H = (\sum_{l=1}^L \mathbf{H}_{BE_l B})\mathbf{C}_s(\sum_{l=1}^L \mathbf{H}_{BE_l B})^H$ diagonally without the cross-target echo terms $\mathbf{H}_{BE_l B}\mathbf{C}_s\mathbf{H}_{BE_{l'} B}^H$ ($l \neq l'$) when $L \ge 2$.
- **Counterexample and formalization**:
  - Counterexamples: [`row_gram_conjugation_counterexample`](Papers/arxiv_2504_20912/PhaseOptimization.lean) shows for $N = 2$, $\mathbf{q} = [1, i]$, and $\overline{\mathbf{h}} = [1, i]^T$ that $|\mathbf{q}\overline{\mathbf{h}}|^2 = 0 = \mathrm{Tr}[(\mathbf{q}^H\mathbf{q})(\overline{\mathbf{h}}\overline{\mathbf{h}}^H)]$, whereas $\mathrm{Tr}[(\mathbf{q}^T\mathbf{q}^*)(\overline{\mathbf{h}}\overline{\mathbf{h}}^H)] = 4$. [`risUlCovMatrix_multiTarget_crossEcho_counterexample`](Papers/arxiv_2504_20912/PhaseOptimization.lean) shows for $L = 2$ targets that the true echo interference covariance `ulInterferenceCov` has entry $5$ whereas the diagonal sum `risUlCovMatrix` evaluates to $3$.
  - Repairs: [`risUlCovMatrix`](Papers/arxiv_2504_20912/PhaseOptimization.lean) and [`IsFeasibleP5`](Papers/arxiv_2504_20912/PhaseOptimization.lean) incorporate the exact Hermitian Gram lifting, power factors, and $\rho_l^2$ scaling, and [`isFeasibleP5_iff_isFeasibleP3_of_subsingleton`](Papers/arxiv_2504_20912/PhaseOptimization.lean) proves exact feasibility equivalence with $P_3$ for single-target scenarios ($L \le 1$).

---

### 5. Minor Index Typos and Two-Way Echo Channel Equivalence (Section II-A, II-C, III-B.1)

- **Compiled Location**: Section II-A (Eqs. (13), (17)–(18)), Section II-C (Eq. (31)), and Section III-B.1 (Eq. (39)).
- **Notes**:
  - Eq. (17) writes $p_h$ in the numerator for user $k$, and Eqs. (31) and (39) write upper summation index $H$ in place of the number of uplink users $K$; the formalization uses $p_k$ and sums over all uplink users (`ιUL`).
  - Between Eqs. (17) and (19), the single-target and multi-target two-way echo channels are written as $\mathbf{H}_{BEB} = \widetilde{\mathbf{F}}_{EB}\mathrm{diag}(\boldsymbol{\rho})\widetilde{\mathbf{F}}_{BE}$ and $\mathbf{H}_{BE_l B} = \rho_l \widetilde{\mathbf{h}}_{E_l B}\widetilde{\mathbf{h}}_{BE_l}$, while Eq. (13) sums $\sum_{l=1}^L \mathbf{H}_{BE_l B}\mathbf{s}$; [`totalEchoChannel_eq_sum_targetEchoChannel`](Papers/arxiv_2504_20912/ChannelModel.lean) proves the exact matrix identity connecting both expressions.

## Source & Attribution

- **Title**: On the Secrecy-Sensing Optimization of RIS-assisted Full-Duplex Integrated Sensing and Communication Network
- **Author(s)**: Elmehdi Illi, Ahmad Bazzi, Marwa Qaraqe, Ali Ghrayeb
- **Copyright**: Copyright © 2025 Elmehdi Illi, Ahmad Bazzi, Marwa Qaraqe, Ali Ghrayeb (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2504.20912> (`arXiv:2504.20912v1`; `arXiv cs.IT`, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Pursuant to Section 5 of the Creative Commons Attribution 4.0 International Public License, the source work and this adapted formalization are provided "as-is" and "as-available" without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation translating the mathematical definitions, propositions, remarks, theorem, optimization reformulations, and algorithmic subproblems of `arXiv:2504.20912v1` into machine-checked Lean 4 code. No endorsement by the original authors is implied.

## Scope

- Every compiled mathematical definition, system-model equation, Remark 1–4, optimization problem ($P_1$, $P_2$, $P_3$, $P_4^{(n)}$, $P_5$, $P_6^{(g)}$), Theorem 1 (convexity of the SCA uplink SINR surrogate), and Algorithm 1 subproblem step in `Paper_VF.tex` is formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical simulation plots (Section IV, Figures 2–7) are empirical Monte Carlo benchmarks rather than mathematical theorems and are outside the formal scope. For Algorithm 1, the formalization establishes exact per-subproblem convexity (`convexOn_scaSurrogateFn`, `convex_feasibleSetP6`), fixed-point consistency (`isFeasibleP6_fixedPoint_imp_isFeasibleP5`), rank-one spectral extraction (`rankOnePrincipalApprox_eq_self_of_rank_le_one`), second-moment randomization covariance recovery (`gaussianRandomizationSample_covariance`), and outer-iteration structural invariants (`aoOuterStep_wellFormed`); global convergence of the non-convex alternating heuristic is not claimed in the source paper.
- Minor typographical and sign/dimension discrepancies identified in `Paper_VF.tex` are documented with compiling genuine-carrier counterexamples and exact repairs in `## Formalization Notes`.

## Module Inventory

| Module | Lines | Summary |
|:--- |:---: |:--- |
| [Papers/arxiv-2504.20912.lean](Papers/arxiv_2504_20912/) | 55 | Top-level entry module re-exporting all submodules. |
| [ChannelModel.lean](Papers/arxiv_2504_20912/ChannelModel.lean) | 701 | ULA/RIS steering vectors, Rician channels, RIS phase matrix, free-space RIS & echo path loss, cascaded channels, residual self-interference, and transmit covariance. |
| [Metrics.lean](Papers/arxiv_2504_20912/Metrics.lean) | 732 | Downlink/uplink user and eavesdropper SINRs, worst-case secrecy capacities, Remark 1 collinearity vs. RIS separability, RIS radar beampattern (Remark 2), AN trade-off (Remark 3), target sensing power, and radar echo SINR (Remark 4). |
| [Optimization.lean](Papers/arxiv_2504_20912/Optimization.lean) | 1230 | Problems $P_1, P_2, P_3, P_4^{(n)}$, epigraph and SINR-threshold reformulations, MMSE receive combiner & radar echo filter optimality, SCA Taylor surrogate, and Theorem 1 convexity (`convexOn_scaSurrogateFn`). |
| [PhaseOptimization.lean](Papers/arxiv_2504_20912/PhaseOptimization.lean) | 1385 | RIS-factored cascaded channels, unit-modulus to rank-one Gram matrix SDP equivalence, RIS-lifted uplink covariance $\mathbf{E}_k(\mathbf{Q})$, problems $P_5$ and $P_6^{(g)}$, rank-one spectral extraction, phase randomization, Algorithm 1 step, and multi-antenna joint feasibility witness. |

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2504.20912v1`) | Lean 4 Declaration (`Papers.arxiv_2504_20912`) |
|:--- |:--- |
| Section II-A, Eqs. (2)–(9) | `dlCascadedChannel`, `risPathLoss`, `ricianChannel`, `risNodeLoS`, `risSteering`, `ulaSteering`, `row_risSteering_eq_kronecker` |
| Section II-A, Eqs. (11)–(19) | `dlUserSINR`, `dlEveSINR`, `ulInterferenceCov`, `posDef_ulInterferenceCov`, `ulBsSINR`, `ulEveSINR`, `siChannel`, `echoPathLoss`, `targetEchoChannel`, `totalEchoChannel_eq_sum_targetEchoChannel` |
| Section II-B, Eqs. (20)–(23) | `shannonCap`, `secrecyRate`, `dlSecrecyCapacity`, `ulSecrecyCapacity` |
| Section II-A, Remark 1 | `collinear_dl_secrecyRate_eq_zero`, `exists_ris_angular_separability` |
| Section II-C, Eqs. (24)–(28) & Remark 2 | `risBeampattern`, `risBeampattern_eq_trace`, `risAzimuthBeampattern`, `risBeampattern_twoDim_eq` |
| Section II-C, Remark 3 | `an_degrades_eve_and_boosts_sensing` |
| Section II-C, Eqs. (29)–(34) & Remark 4 | `targetSensingPower`, `echoInterferenceCov`, `echoSINR`, `echoSINR_eq_proportional_targetSensingPower` |
| Section III-A, Problems $P_1, P_2$ (Eqs. (35)–(37)) | `minTargetSensingPower`, `epigraph_minTargetSensingPower_iff`, `IsFeasibleP1`, `IsFeasibleP2`, `dlSecrecyCapacity_ge_of_sinr_bounds`, `ulSecrecyCapacity_ge_of_sinr_bounds`, `isFeasibleP2_imp_isFeasibleP1` |
| Section III-B.1, Eqs. (38)–(40) & Section II-C, Eq. (32) | `optReceiveCombiner`, `optUlBsSINR`, `ulBsSINR_optReceiveCombiner`, `ulBsSINR_le_optUlBsSINR`, `echoSINR_rankOne_le_opt`, `echoSINR_rankOne_optFilter_isEigenvector` |
| Section III-B.2, Problem $P_3$ (Eq. (41)) | `IsFeasibleP3`, `exists_isFeasibleP2_iff_isFeasibleP3` |
| Section III-B.2, Eqs. (42)–(43) & **Theorem 1** | `scaTaylorLowerBound`, `scaTaylorLowerBound_eq_taylor`, `scaTaylorLowerBound_le_invQuad`, `scaSurrogateFn`, `convexOn_scaSurrogateFn`, `scaSurrogateFn_nonpos_imp_optUlBsSINR_ge` |
| Section III-B.2, Problem $P_4^{(n)}$ (Eq. (44)) | `IsFeasibleP4`, `isFeasibleP4_imp_isFeasibleP3` |
| Section III-B.3, Eqs. (45)–(48) | `dlBarChannel`, `ulBarChannel`, `dlCascadedChannel_eq_vecMul_dlBarChannel`, `ulCascadedChannel_eq_mulVec_ulBarChannel` |
| Section III-B.3, Problems $P_5, P_6^{(g)}$ & Eq. (50) (Eqs. (49)–(52)) | `risGramMatrix`, `exists_unitModulusPhase_iff_posSemidef_diag_one_rank_one`, `risUlCovMatrix`, `posDef_risUlCovMatrix`, `risUlCovMatrix_eq_ulInterferenceCov_of_subsingleton`, `IsFeasibleP5`, `isFeasibleP5_iff_isFeasibleP3_of_subsingleton`, `IsFeasibleP6`, `convex_feasibleSetP6`, `isFeasibleP6_fixedPoint_imp_isFeasibleP5` |
| Section III-B.3, Spectral rank-one extraction, Gaussian randomization & Algorithm 1 | `rankOnePrincipalApprox`, `rankOnePrincipalApprox_eq_self_of_rank_le_one`, `gaussianRandomizationSample`, `gaussianRandomizationSample_covariance`, `unitPhaseProj`, `zeroForcingBeamformer`, `aoInitialPhase`, `aoOuterStep`, `aoOuterStep_wellFormed`, `exists_multiAntenna_joint_feasible_P1_P2` |
