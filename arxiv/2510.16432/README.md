# Cluster-Wise Processing in Fronthaul-Aware Cell-Free Massive MIMO Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zahra Mobini, Ahmet Hasim Gokceoglu, Li Wang, Gunnar Peters, Hyundong Shin,
and Hien Quoc Ngo, *"Cluster-wise processing in fronthaul-aware cell-free massive MIMO systems"*,
`arXiv:2510.16432v1` (source file `Final_Submission.tex`), verified
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *Cluster-wise processing in fronthaul-aware cell-free massive MIMO systems*
- **Author(s)**: Zahra Mobini, Ahmet Hasim Gokceoglu, Li Wang, Gunnar Peters, Hyundong Shin, Hien Quoc Ngo
- **Copyright**: Copyright © 2025 Zahra Mobini, Ahmet Hasim Gokceoglu, Li Wang, Gunnar Peters, Hyundong Shin, Hien Quoc Ngo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16432 (`arXiv:2510.16432v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every mathematical definition, formulation equivalence, convexity statement, WMMSE optimality
characterization, and per-cycle block-coordinate-descent monotonicity result across Sections II–V of
`arXiv:2510.16432v1` is formalized inside `namespace Papers.arxiv_2510_16432` under standard Lean
axioms, using canonical Mathlib carriers (`EuclideanSpace ℂ (Fin L)`, `Finpartition`,
`MeasureTheory.Measure`, `Matrix.PosSemidef`, `Matrix.PosDef`, `ConvexOn`, and `Real.logb`):

- **Section II (System Architecture, Uplink Training, Downlink & Fronthaul)**: Formalizes disjoint
  processing clusters (`ClusterPartition`, bridged via `ClusterPartition.toFinpartition`),
  centralized (`S = 1`) and distributed (`S = M`) specializations (Remarks 1–2), orthonormal pilot
  capacity (`K ≤ τu`), linear MMSE channel-estimate second moment and optimality, downlink
  received-signal decomposition, eCPRI fronthaul capacity equivalence to `\sum a_{mk} \le K_{\max}`,
  and modulation-constrained spectral efficiency upper bounds.
- **Section III (Instantaneous CSI Cluster-Wise WMMSE)**: Formalizes instantaneous SINR/SE and
  cluster-wise SLINR/pseudo-SE, centralized reduction and cluster-local invariance, post-processing
  rate capping, mixed-integer to `\bar{\mathbf{q}}` equivalence (`prob19_prob25_sSup_eq`),
  reweighted `\ell_1` tangent majorization, Proposition 1 (`proposition1_wmmse_equiv`,
  `proposition1_global_opt_iff`), QCQP convexity, and Algorithm 1 BCD monotonicity.
- **Section IV (Statistical CSI Cluster-Wise WMMSE)**: Formalizes hardening-based network SE and
  cluster-wise SLINR/pseudo-SE, PSD matrices `statB`/`statF` and phase-aligned denominator
  positivity, cluster-wise MMSE precoding kernels and nonsingularity, mixed-integer `\ell_0`
  equivalence (`statProb44_l0_equiv`), statistical WMMSE equivalence, QCQP convexity, and
  Algorithm 2 BCD monotonicity.
- **Section V (Cluster Selection, Benchmarks & Fronthaul Constants)**: Formalizes max-`β` processing
  cluster selection (`selectClusterMaxBeta`, `clusterPartitionOfBeta`), Benchmark 1/2 equal-power
  allocation feasibility under `1 ≤ Pmax` (since Eq. (54) uses a unit numerator `1 / \max_m \sum_k a_{mk}`),
  exact Table I fronthaul constants (`10` Gbps → `Kmax = 8`, `6` Gbps → `Kmax = 5`, `M_mo = 32` → `≤ 5`
  bits/s/Hz), and a unified multi-cluster non-vacuity witness (`joint_multiCluster_nonvacuity`).
  Empirical Monte Carlo performance plots and runtime measurements (Figs. 2–9 and Table II) are
  numerical experiments outside mathematical proof scope.

Six formula and hypothesis discrepancies identified during formalization (conjugation/outer-product
notation in Section III Eqs. (33), (34), and (36a), missing phase-alignment condition in Eq. (40),
singular Hadamard MMSE kernel in Eq. (42), and omitted nonnegativity `\tilde{p}_{mk} \ge 0` in
Problems (45) and (50)) are documented with repairs and formal counterexample theorems in
[Formalization Notes](#formalization-notes). Note also that Algorithms 1 and 2 in `Final_Submission.tex` (lines 825 and
1033) print `< \xi` rather than `\ge \xi` in their `\While` convergence guard; our theorems
formalize the exact per-cycle monotonicity step (`algorithm1_bcd_monotone` and
`algorithm2_bcd_monotone`).

## Module Map

- [Papers/arxiv_2510_16432.lean](Papers/arxiv_2510_16432/): Umbrella export module importing all
  five formalization modules.
- [Defs.lean](Papers/arxiv_2510_16432/Defs.lean): `ClusterPartition` and `Finpartition` bridge, centralized/distributed/multi-AP
  partitions, channel/pilot/MMSE operators, downlink signal decomposition terms, and eCPRI
  fronthaul definitions.
- [SystemModel.lean](Papers/arxiv_2510_16432/SystemModel.lean): Remarks 1–2 special cases, `exists_orthonormal_pilots_iff`,
  `mmseChannelEst_component_second_moment`, `mmseChannelEst_mse_le`,
  `expected_apTransmitSignal_norm_sq`, `receivedSignal_decomp`,
  `fronthaul_constraint_iff_sum_le_kMax`, and `le_modulationRateUpperBound_iff`.
- [InstantaneousWMMSE.lean](Papers/arxiv_2510_16432/InstantaneousWMMSE.lean): Instantaneous SINR/SLINR/pseudo-SE,
  `prob19_to_prob25`, `prob25_to_prob19`, `prob19_prob25_sSup_eq`, `log_norm_sq_majorize`,
  `expected_pseudoMse_eq`, `proposition1_wmmse_equiv`, `proposition1_global_opt_iff`,
  `convexOn_qcqpObj`, `convex_weightedFronthaul_set`, `algorithm1_bcd_monotone`, and Section III
  errata counterexamples (`erratum_literal_mse_nonreal`, `erratum_literal_uOpt_increases_mse`,
  `erratum_literal_qcqp_scalar_mismatch`).
- [StatisticalWMMSE.lean](Papers/arxiv_2510_16432/StatisticalWMMSE.lean): Statistical SE/SLINR/pseudo-SE,
  `statB_posSemidef`, `statF_posSemidef`, `IsPhaseAligned`, `statSlinrDenom_ge_sigmaSq`,
  `hermitianMMSEKernel_posDef`, `userUniformMMSEKernel_isUnit`, `statProb44_l0_equiv`,
  `stat_wmmse_equiv`, `convexOn_statQcqpObj`, `convex_stat_feasible`, `algorithm2_bcd_monotone`,
  and Section IV errata counterexamples (`erratum_stat_slinr_denom_neg`,
  `erratum_literal_mmse_kernel_singular`, `erratum_stat_wmmse_missing_nonneg`).
- [NetworkBenchmarks.lean](Papers/arxiv_2510_16432/NetworkBenchmarks.lean): `clusterBetaSum`, `selectClusterMaxBeta`,
  `clusterPartitionOfBeta`, `benchmarkEpaPower`, `benchmarkEpa_feasible`,
  `benchmarkEpa_isFeasibleProb19`, `table1_fronthaul_kMax_eq`, `table1_fronthaul_kMax_6Gbps_eq`,
  `table1_fronthaul_equiv_eight`, `table1_modulationRateUpperBound_le`, and
  `joint_multiCluster_nonvacuity`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2510_16432'
lake exe axioms --module 'Papers.arxiv_2510_16432'
```

## Formalization Notes

All citations refer to `Final_Submission.tex` (`arXiv:2510.16432v1`).
Every discrepancy listed below is paired with a repaired definition or hypothesis in the main
formalization and a formal counterexample theorem verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Un-conjugated `u_k^2` and conjugate-order mismatch in Eq. (33) (`Final_Submission.tex:759–767`)

- **Source statement**: Eq. (33) expands $e_k = \mathbb{E}\{|u_k \bar{r}_k - x_k|^2\}$ with the
  complex square $u_k^2$ (rather than $|u_k|^2$) multiplying the positive-real variance sum, and
  omits the Hermitian transpose on $\mathbf{g}_{s,k}$ / $\mathbf{g}_{s,j}$ in
  $\mathbf{g}_{s,k} \bar{\mathbf{q}}_{s,j} \bar{\mathbf{q}}_{s,j}^H \mathbf{g}_{s,k}^H$ and
  $-2\operatorname{Re}\{u_k \mathbf{g}_{s,k} \bar{\mathbf{q}}_{s,k}\}$.
- **Counterexample**: `Papers.arxiv_2510_16432.erratum_literal_mse_nonreal` (`InstantaneousWMMSE.lean`)
  instantiates `centralizedPartition 1 1` with unit channel/precoder vectors and $u_0 = 1 + i$,
  showing that the literal expression with $u_0^2$ has nonzero imaginary part ($4 \ne 0$) and is
  not a valid real-valued MSE, whereas the repaired `pseudoMse` evaluates to $3 \in \mathbb{R}$.
- **Formalization repair**: `pseudoMse` uses $|u_k|^2 = \|u_k\|^2$ and the complex inner product
  `clusterInner P g qBar s k k`, proved exact in `expected_pseudoMse_eq`.

---

### 2. Conjugation inconsistency between Eq. (33) and Eq. (34) (`Final_Submission.tex:759–784`)

- **Source statement**: Eq. (33) writes $e_k = \mathbb{E}\{|u_k \bar{r}_k - x_k|^2\}$ with cross
  term $-2\operatorname{Re}\{u_k \mathbf{g}_{s,k} \bar{\mathbf{q}}_{s,k}\}$, while Eq. (34)
  gives $u_k^{\mathrm{opt}} = C^{-1} \mathbf{g}_{s,k} \bar{\mathbf{q}}_{s,k}$ without complex
  conjugation. Under $u_k \bar{r}_k$, minimizing over $u_k$ requires conjugating either the receiver
  weight ($\mathbb{E}\{|\bar{u}_k \bar{r}_k - x_k|^2\}$) or the cross term ($C^{-1} (\mathbf{g}_{s,k}^H \bar{\mathbf{q}}_{s,k})^*$).
- **Counterexample**: `Papers.arxiv_2510_16432.erratum_literal_uOpt_increases_mse` (`InstantaneousWMMSE.lean`)
  instantiates `centralizedPartition 1 1` with `clusterInner = i` and $C = 2$: substituting the
  un-conjugated `uOpt = i / 2` into the literal cross term yields MSE $5/2 > 1$, strictly worse
  than $u = 0$, whereas `pseudoMse` (using `star (u k)`) attains its minimum $1/2$ at `uOpt`.
- **Formalization repair**: `expected_pseudoMse_eq`, `uOpt`, and `pseudoMse_uOpt_le` consistently use
  the conjugate-linear equalizer residual `star (u k) * pseudoReceivedSignal ... - x ω k`.

---

### 3. Scalar inner product $\mathbf{g}_{s,j}^H \mathbf{g}_{s,j}$ instead of outer product in Eq. (36a) (`Final_Submission.tex:802–805`)

- **Source statement**: For column vectors $\mathbf{g}_{s,j} \in \mathbb{C}^{L|\mathcal{C}_s|\times 1}$
  (`Final_Submission.tex:740`), the QCQP quadratic kernel in Eq. (36a) is written with
  $\mathbf{g}_{s,j}^H \mathbf{g}_{s,j}$ (a scalar norm squared $\|\mathbf{g}_{s,j}\|_2^2$) rather
  than the outer-product matrix $\mathbf{g}_{s,j} \mathbf{g}_{s,j}^H$, and repeats $u_j^2$ for
  $|u_j|^2$.
- **Counterexample**: `Papers.arxiv_2510_16432.erratum_literal_qcqp_scalar_mismatch`
  (`InstantaneousWMMSE.lean`) constructs orthogonal unit vectors $g, \bar{q} \in \mathbb{C}^2$ on
  `centralizedPartition 1 1`, showing that the scalar-norm product gives $1$ whereas `qcqpObj`
  (using `‖clusterInner‖^2`) equals $0$.
- **Formalization repair**: `qcqpObj` uses `‖clusterInner P g qBar s j k‖^2` and `‖u j‖^2` with
  `star (u k)`, proved identical to `wmmseObj` up to $\bar{\mathbf{q}}$-constants in
  `wmmseObj_eq_qcqpObj_add_const`.

---

### 4. Missing phase alignment for Eq. (40) statistical SLINR denominator positivity (`Final_Submission.tex:878–897`)

- **Source statement**: Eq. (40) defines $\tilde{d}_{ik} = |\mathbb{E}\{\mathbf{g}_{\ell k}^H \mathbf{q}_{\ell k}\}|$
  (and analogously $d_{mk} = |\mathbb{E}\{\mathbf{g}_{mk}^H \mathbf{q}_{mk}\}|$ in network-wide
  Eq. (38) at lines 848–868) with the absolute value inside the sum $\tilde{\mathbf{d}}_k^T \tilde{\mathbf{p}}_k$
  and sets $\tilde{p}_{ik} = a_{\ell k}\sqrt{\eta_{\ell k}} \ge 0$, without requiring the expectations
  $\mathbb{E}\{\mathbf{g}_{\ell k}^H \mathbf{q}_{\ell k}\}$ to share a common non-negative real phase.
  Without phase alignment (or putting $|\cdot|$ outside $\sum_m \tilde{p}_{mk} \mathbb{E}\{\mathbf{g}_{mk}^H \mathbf{q}_{mk}\}$),
  constructive interference is overestimated by $(\tilde{\mathbf{d}}_k^T \tilde{\mathbf{p}}_k)^2$
  even when signals from different APs cancel in $\tilde{\mathbf{p}}_k^T \tilde{\mathbf{B}}_{kk} \tilde{\mathbf{p}}_k$.
- **Counterexample**: `Papers.arxiv_2510_16432.erratum_stat_slinr_denom_neg` (`StatisticalWMMSE.lean`)
  constructs a two-AP single-user system (`centralizedPartition 2 1`) with unit-norm precoders
  ($\|\mathbf{q}_{mk}\|_2 = 1$) and nonnegative $\tilde{p} \ge 0$, yielding
  `statSlinrDenom = -399 < 0`.
- **Formalization repair**: `IsPhaseAligned` requires $\mathbb{E}[\langle \mathbf{g}_{mk}, \mathbf{q}_{mk}\rangle] \in \mathbb{R}_{\ge 0}$,
  under which `phaseAligned_statB_ge_dotProduct_sq`, `statSlinrDenom_ge_sigmaSq`, `statSlinr_nonneg`,
  `stat_wmmse_equiv`, and `algorithm2_bcd_monotone` hold unconditionally.

---

### 5. Singularity of the Hadamard-scaled MMSE precoding kernel in Eq. (42) (`Final_Submission.tex:918–928`)

- **Source statement**: Eq. (42) writes the cluster-wise MMSE precoding matrix as
  $\widetilde{\mathbf{Q}}_s = \widehat{\mathbf{G}}_s \big((\widetilde{\mathbf{P}}_s \circ \widehat{\mathbf{G}}_s)^H \widehat{\mathbf{G}}_s + \sigma^2 \mathbf{I}_{|\mathcal{U}_s|}\big)^{-1}$.
  Because $\widetilde{\mathbf{P}}_s$ depends independently on AP index $m$ and user index $k$,
  $(\widetilde{\mathbf{P}}_s \circ \widehat{\mathbf{G}}_s)^H \widehat{\mathbf{G}}_s$ is generally
  neither Hermitian nor positive semidefinite, so adding $\sigma^2 \mathbf{I}$ for $\sigma^2 > 0$
  does not guarantee invertibility.
- **Counterexample**: `Papers.arxiv_2510_16432.erratum_literal_mmse_kernel_singular` (`StatisticalWMMSE.lean`)
  exhibits a two-AP, two-user, two-antenna configuration (`centralizedPartition 2 2`, $L = 2$) with
  binary nonnegative `p`, nonzero `collectiveEstChannel`, and $\sigma^2 = 2 > 0$ such that
  `(literalMMSEKernel Ghat Ptilde 2).det = 0`.
- **Formalization repair**: `hermitianMMSEKernel` ($\mathbf{A}^H \mathbf{A} + \sigma^2 \mathbf{I}$) is
  proved strictly positive definite (`hermitianMMSEKernel_posDef`) and nonsingular
  (`hermitianMMSEKernel_isUnit`) for all $\sigma^2 > 0$, and the user-uniform kernel
  `userUniformMMSEKernel` ($\mathrm{diag}(\mathbf{p}) \widehat{\mathbf{G}}_s^H \widehat{\mathbf{G}}_s + \sigma^2 \mathbf{I}$)
  is proved nonsingular for all $\mathbf{p} \ge 0$ and $\sigma^2 > 0$ (`userUniformMMSEKernel_isUnit`).

---

### 6. Omitted nonnegativity constraint $\tilde{p}_{mk} \ge 0$ in Problem (45) / Problem (50) (`Final_Submission.tex:959–1011`)

- **Source statement**: Problem (44) requires $\eta_{mk} \ge 0$ and
  $a_{mk} \in \{0, 1\}$, restricting $\tilde{p}_{mk} = a_{mk}\sqrt{\eta_{mk}} \ge 0$. However, the
  reformulated WMMSE Problem (45) and QCQP Problem (50) omit $\tilde{p}_{mk} \ge 0$, retaining only quadratic power and
  fronthaul bounds on $\tilde{p}_{mk}^2$. When $\tilde{\mathbf{B}}_{kk}$ has nonzero off-diagonal
  entries and $\tilde{\mathbf{d}}_k$ has disparate weights, allowing negative $\tilde{p}_{mk}$
  strictly increases the achievable SLINR and decreases the MSE beyond the true nonnegative feasible
  optimum.
- **Counterexample**: `Papers.arxiv_2510_16432.erratum_stat_wmmse_missing_nonneg` (`StatisticalWMMSE.lean`)
  constructs a 4-point probability space (`Measure (Fin 4)`), `centralizedPartition 2 1`, unit-norm
  precoders ($\|\mathbf{q}_{mk}\|_2 = 1$), and phase-aligned channel/precoder pairs
  (`IsPhaseAligned`) with a power-feasible allocation $p_{\mathrm{neg}} = (-9/10, 1)$ that strictly
  beats every nonnegative allocation $p \ge 0$ in both `statSlinr` ($8281/2000$ vs. $< 2$) and
  optimal `statMse`.
- **Formalization repair**: Both `statProb44_l0_equiv` and `convex_stat_feasible` explicitly enforce
  `0 ≤ p k m`.
