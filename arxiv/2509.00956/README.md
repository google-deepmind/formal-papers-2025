# Sinkhorn Distributionally Robust Linear Quadratic Control (`arXiv:2509.00956v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled preprint `arXiv:2509.00956v2` (`main.tex`), together with machine-checked counterexamples in [`Errata.lean`](Papers/arxiv_2509_00956/Errata.lean) and exact repairs verified inside `namespace Papers.arxiv_2509_00956`.

### 1. Minimum Feasibility Radius of the Sinkhorn Ambiguity Set (Eq. (3), `main.tex:338-342`, `355`)

- **Source statement**: For $\mathbb{P} \sim \mathcal{N}(0, \hat{\Sigma})$ and Gaussian reference measure $\nu \sim \mathcal{N}(0, \Sigma)$ with $\hat{\Sigma}, \Sigma \in \mathbb{S}_{++}^d$ and $\varepsilon > 0$, Section 2 (Eq. (3)) asserts that the minimum of $W_\varepsilon(\mathbb{P}, \mathbb{Q})$ over $\mathbb{Q}$ is attained at $\mathbb{P} * \mathcal{N}(0, \frac{\varepsilon}{2} I)$ and equals
  $$\underline{\rho} = \frac{\varepsilon}{2}\left(\operatorname{Tr}\!\left(\Sigma^{-1}\!\left(\hat{\Sigma} + \frac{\varepsilon}{2} I\right)\right) - d + \log|\Sigma| - d \log\!\left(\frac{\varepsilon}{2}\right)\right).$$
- **Note**: The cited formula from [del2020statistical, Theorem 2.4] assumes a Lebesgue reference measure rather than the Gaussian reference $\nu \sim \mathcal{N}(0, \Sigma)$. Under $\nu \sim \mathcal{N}(0, \Sigma)$, the exact minimizer of $W_\varepsilon(\mathbb{P}, \mathbb{Q})$ over zero-mean probability measures is $\mathcal{N}(0, M^\star)$ with covariance `minSinkhornCov` $M^\star = A \hat{\Sigma} A + \frac{\varepsilon}{2} A$ for $A = \Sigma (\Sigma + \frac{\varepsilon}{2} I)^{-1}$, and the exact minimum value is `trueMinRadius`
  $$\underline{\rho}_{\mathrm{exact}} = \frac{\varepsilon}{2}\left(\operatorname{Tr}\!\left(\left(\Sigma + \frac{\varepsilon}{2} I\right)^{-1} \hat{\Sigma}\right) + \log\!\left|\Sigma + \frac{\varepsilon}{2} I\right| - d \log\!\left(\frac{\varepsilon}{2}\right)\right).$$
  Consequently, $\underline{\rho}$ is neither a lower bound nor an upper bound on $\underline{\rho}_{\mathrm{exact}}$ in general.
- **Formal counterexamples**:
  - `Papers.arxiv_2509_00956.claimedMinRadius_counterexample` (`Errata.lean`): At $d = 1$, $\Sigma = 1$, $\hat{\Sigma} = 1$, $\varepsilon = 2$, we have $\underline{\rho} = 1 < \frac{1}{2} + \log 2 = \underline{\rho}_{\mathrm{exact}}$, so `sinkhornAmbiguitySet` and `gelbrichMatrixSet` are both empty at $\rho = \underline{\rho}$.
  - `Papers.arxiv_2509_00956.claimedMinRadius_not_tight_above` (`Errata.lean`): At $d = 1$, $\Sigma = 1$, $\hat{\Sigma} = 4$, $\varepsilon = 2$, we have $\underline{\rho}_{\mathrm{exact}} = 2 + \log 2 < 3 < 4 = \underline{\rho}$, so `sinkhornAmbiguitySet` is already nonempty at $\rho = 3 < \underline{\rho}$.
- **Verified repair**: `Papers.arxiv_2509_00956.trueMinRadius`, `Papers.arxiv_2509_00956.minSinkhornCov`, `Papers.arxiv_2509_00956.sinkhornAmbiguitySet_nonempty_iff`, and `Papers.arxiv_2509_00956.gelbrichMatrixSet_nonempty_iff` in [`GelbrichAmbiguity.lean`](Papers/arxiv_2509_00956/GelbrichAmbiguity.lean) establish exact nonemptiness for all $\varepsilon \ge 0$ if and only if $\rho \ge \underline{\rho}_{\mathrm{exact}}$, and [`NashEquilibrium.lean`](Papers/arxiv_2509_00956/NashEquilibrium.lean) uses `trueMinRadius ≤ ρ` in `theorem1_nash`.

### 2. Compactness of the Gelbrich Covariance Set at $\varepsilon = 0$ (Lemma 1, `main.tex:843-914`)

- **Source statement**: Lemma 1 claims that for $\hat{\Sigma} \in \mathbb{S}_{++}^d$, $\rho \ge 0$, and finite $\varepsilon \ge 0$, the set $\mathcal{D} = \{M \in \mathbb{S}_{++}^d : G_\varepsilon(\hat{\Sigma}, M) \le \rho\}$ is convex and compact.
- **Note**: While convexity holds for all $\varepsilon \ge 0$ (`convex_gelbrichMatrixSet`), compactness fails when $\varepsilon = 0$. At $\varepsilon = 0$, the entropic $-\frac{\varepsilon}{2}\log|M|$ barrier disappears and $G_0(\hat{\Sigma}, M)$ reduces to the squared Bures–Wasserstein distance, so a sequence in $\mathcal{D}$ can converge to a singular positive semidefinite matrix outside $\mathbb{S}_{++}^d$.
- **Formal counterexample**:
  - `Papers.arxiv_2509_00956.gelbrichMatrixSet_not_compact_at_zero` (`Errata.lean`): At $d = 1$, $\Sigma = 1$, $\hat{\Sigma} = 1$, $\varepsilon = 0$, $\rho = 1$, every scalar matrix $c \cdot 1$ with $c \in (0, 1]$ lies in `gelbrichMatrixSet 1 1 0 1` (since $G_0(1, c) = (1 - \sqrt{c})^2 < 1$), so $0$ belongs to its closure without lying in the set; hence the set is not closed in $\mathbb{S}^1$ and not compact.
- **Verified repair**: `Papers.arxiv_2509_00956.isCompact_gelbrichMatrixSet` in [`GelbrichGeometry.lean`](Papers/arxiv_2509_00956/GelbrichGeometry.lean) proves compactness for all strictly positive regularizations $0 < \varepsilon$. Moreover, [`GelbrichZeroClosure.lean`](Papers/arxiv_2509_00956/GelbrichZeroClosure.lean) establishes convexity, compactness, and positive-definite Loewner lifting on the positive-semidefinite closure `gelbrichMatrixSetPSD`, which enables [`NashEquilibrium.lean`](Papers/arxiv_2509_00956/NashEquilibrium.lean) to establish Theorem 1 (`theorem1_nash`) for all $0 \le \varepsilon$ including $\varepsilon = 0$. (In addition, lines 895–908 of `main.tex` contain minor algebraic slips in the proof display—writing $-d\log|\Sigma|\log\lambda_{\max}(M)$ in place of $-d\log\lambda_{\max}(M)$ and $\lambda_{\max}(\hat{\Sigma})$ in place of $\lambda_{\max}(\Sigma)$ in the $\operatorname{Tr}(\Sigma^{-1}M)$ bound—which are avoided in the formal proof.)

### 3. Conic SDP Reformulation in Appendix Proposition 5 (`main.tex:1036-1246`)

Proposition 5 reformulates Eq. (10) into a conic program by introducing auxiliary matrices $E_{x_0}, E_{w_t} \in \mathbb{S}_+^d$ and $E_{v_t} \in \mathbb{S}_+^p$. The compiled statement has two mathematical discrepancies:

1. **Omitted strict positive-definiteness constraints $E - \frac{\varepsilon}{4} I \succ 0$ (`main.tex:1049-1068, 1231-1239`)**:
   - The proposition enforces only $E_{x_0}, E_{w_t} \in \mathbb{S}_+^d$, $E_{v_t} \in \mathbb{S}_+^p$, and the Schur-complement LMI without requiring $E_{x_0} - \frac{\varepsilon}{4} I \succ 0$, $E_{w_t} - \frac{\varepsilon}{4} I \succ 0$, and $E_{v_t} - \frac{\varepsilon}{4} I \succ 0$. In even dimension, $E - \frac{\varepsilon}{4} I$ can be negative definite while $|E - \frac{\varepsilon}{4} I| > 0$, making the scalar log-determinant inequality strictly weaker than $G_\varepsilon(\hat{\Sigma}, M) \le \rho$.
   - **Formal counterexample**: `Papers.arxiv_2509_00956.prop5_missing_posdef_counterexample` (`Errata.lean`): In dimension $n = 2$ with $S = I_2$, $S_1 = I_2$, $\varepsilon = 4$, $\rho = 7/2$, $M = \frac{1}{16} I_2$, and $E = 0$, all standing assumptions, $M \succ 0$, $E \succeq 0$, the Schur LMI, and the scalar inequality (with $|E - \frac{\varepsilon}{4} I| = |-I_2| = 1$) hold, even though $\rho < G_\varepsilon(S_1, M)$.

2. **Dimension and reference-covariance mismatch in the $V_t$ constraint (`main.tex:1066-1068`)**:
   - For $V_t \in \mathbb{S}_{++}^p$, the constraint writes $d \log(\frac{\varepsilon}{2})$ instead of $p \log(\frac{\varepsilon}{2})$ and uses a uniform reference covariance $\Sigma$ across $x_0, w_t, v_t$ instead of distinct reference covariances $\Sigma_x, \Sigma_w \in \mathbb{S}_{++}^d$ and $\Sigma_v \in \mathbb{S}_{++}^p$. Whenever $d \neq p$, the $d$-dimensional scalar inequality can render feasible Gelbrich sets infeasible.
   - **Formal counterexample**: `Papers.arxiv_2509_00956.prop5_dim_mismatch_counterexample` (`Errata.lean`): With $d = 1$, $p = 2$, $\varepsilon = 4$, $S_v = I_2$, $\hat{V}_t = I_2$, and $\rho = 7/2$, `gelbrichMatrixSet Sv Vhat ε ρ` is nonempty, yet no $V \succ 0$ and $E \succeq 0$ with $E - \frac{\varepsilon}{4}I \succ 0$ and the Schur LMI can satisfy the $d$-dimensional scalar inequality.

- **Verified repair**: `Papers.arxiv_2509_00956.entropyRegGelbrich_le_iff_lmi`, `Papers.arxiv_2509_00956.ConicProgramFeasible`, `Papers.arxiv_2509_00956.conicProgramFeasible_iff`, and `Papers.arxiv_2509_00956.traceLowerValue_eq_conicProgramValue` in [`ConicReformulation.lean`](Papers/arxiv_2509_00956/ConicReformulation.lean) add `(E - (ε / 4) • 1).PosDef`, use $p \log(\frac{\varepsilon}{2})$ and `Sv` for $V_t$, and enforce the block-diagonal structure `stackedCovW X₀ W` and `stackedCovV V` for `0 < ε`.

### 4. Minor Editorial & Index Typos

The following minor notational slips in `main.tex` were silently corrected in the formalization:

- **Theorem 1, part 1 (`main.tex:923`)**: The equation references for $\overline{p}^\star$ and $\underline{d}^\star$ are swapped ($\overline{p}^\star$ is Eq. (14), while $\underline{d}^\star$ is Eq. (9)).
- **Appendix Proposition 5 (`main.tex:1046-1047, 1073-1080, 1229`)**: Lines `1073–1080` write $I_n$ instead of $I_d$; lines `1046–1047` leave the block-diagonal decomposition $\mathbf{W} = \operatorname{diag}(X_0, W_0, \dots, W_{T-1})$ and $\mathbf{V} = \operatorname{diag}(V_0, \dots, V_{T-1})$ implicit; and line `1229` writes $\hat{W}_{t+1}$ in place of $\hat{W}_t$.

## Source & Attribution

- **Title**: *On the Global Optimality of Linear Policies for Sinkhorn Distributionally Robust Linear Quadratic Control*
- **Author(s)**: Riccardo Cescon, Andrea Martin, Giancarlo Ferrari-Trecate
- **Copyright**: Copyright © 2026 Riccardo Cescon, Andrea Martin, Giancarlo Ferrari-Trecate (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00956 (`arXiv:2509.00956v2`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical results of `arXiv:2509.00956v2` (`main.tex`) in Lean 4 inside `namespace Papers.arxiv_2509_00956`, using strictly **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

The main theorem establishes that the infinite-dimensional discrete-time finite-horizon Sinkhorn distributionally robust LQG zero-sum game admits a pure Nash equilibrium $(\pi^\star, \mathbb{P}^\star)$, where $\pi^\star$ is a causal linear measurement-feedback policy globally optimal over all causal Borel-measurable policies and $\mathbb{P}^\star$ is an independent zero-mean Gaussian product distribution.

## Scope & Repaired Assumptions

- **Covered formal content**: Every compiled mathematical definition, remark, proposition, lemma, theorem, corollary, and appendix SDP/conic reformulation in Sections 2–4 and the Appendix of `arXiv:2509.00956v2`.
- **Definition 2 absolute continuity & generalized reference covariances**:
  - `sinkhornAmbiguitySet` includes Definition 2's absolute-continuity condition $Q \ll \nu = \mathcal{N}(0, S)$ (`main.tex:270-271`), which is automatic for finite Sinkhorn discrepancy when $0 < \varepsilon$ and ensures Corollary 1 (`sinkhornAmbiguitySet_subset_gelbrichAmbiguitySet`) holds for all $0 \le \varepsilon$ including $\varepsilon = 0$.
  - Rather than restricting to a single uniform reference covariance $\Sigma$ across all exogenous signals (`main.tex:280, 318, 355`), the formalization strictly generalizes to distinct positive-definite reference covariances `Sx, Sw : Matrix (Fin d) (Fin d) ℝ` and `Sv : Matrix (Fin p) (Fin p) ℝ` (recovering the paper's uniform choice whenever `Sx = Sw` in dimension $d = p$, and resolving the $d \ne p$ dimension issue in Proposition 5).
- **Amended conditions** (explicit counterexamples to the unamended statements are formalized in [`Errata.lean`](Papers/arxiv_2509_00956/Errata.lean) and detailed in `## Formalization Notes`):
  - Nonemptiness of the Sinkhorn and Gelbrich ambiguity sets (`gelbrichMatrixSet_nonempty_iff`, `sinkhornAmbiguitySet_nonempty_iff`, `covMatrixSetW_nonempty_iff`, `covMatrixSetV_nonempty_iff`) holds for all $0 \le \varepsilon$ using the exact minimum divergence threshold `trueMinRadius` rather than the formula in Eq. (3).
  - Compactness of `gelbrichMatrixSet` (Lemma 1) and the conic reformulation (Proposition 5) require strict entropic regularization $0 < \varepsilon$ (Lemma 1 compactness fails at $\varepsilon = 0$ as proved in `Errata.lean`, and Proposition 5 uses $\log(\varepsilon / 2)$). By working on the compact convex positive-semidefinite closure `covMatrixSetWPSD ×ˢ covMatrixSetVPSD` at $\varepsilon = 0$ and lifting any PSD saddle covariance in the Loewner order to a strictly positive-definite covariance in `covMatrixSetW ×ˢ covMatrixSetV` (`GelbrichZeroClosure.lean`), `theorem1_nash` and all companion minimax duality and Nash equilibrium theorems in [`NashEquilibrium.lean`](Papers/arxiv_2509_00956/NashEquilibrium.lean) hold for all $0 \le \varepsilon$, including the unregularized 2-Wasserstein boundary $\varepsilon = 0$.
  - Appendix Proposition 5 includes the strict positive-definiteness conditions $E - \frac{\varepsilon}{4} I \succ 0$ and uses the measurement dimension $p$ and measurement reference covariance $S_v$ in the measurement-noise constraint.
- **Out of scope**: Section 5's empirical MATLAB/YALMIP/MOSEK numerical simulation histograms (`fig:plots`) and the qualitative prose remark at the end of Section 4.3 citing an external limiting characterization as $\varepsilon \to \infty$.

## Module Map

| Module | Source Correspondence | Key Declarations (`Papers.arxiv_2509_00956.*`) |
| --- | --- | --- |
| [`PurifiedLQG.lean`](Papers/arxiv_2509_00956/PurifiedLQG.lean) | Sec. 3 (Eq. (4)), Sec. 4.1, Appendix | `LtvPlant`, `CausalPolicyFn`, `IsCausalPolicy`, `toPurifiedPolicy`, `ofPurifiedPolicy`, `stackedG`, `stackedH`, `stackedC`, `stackedD`, `stackedQ`, `stackedR`, `causalLinSubmodule`, `strictUpperSubmodule`, `toOutputLinGain`, `feedback_inversion_trajectory` |
| [`SinkhornGelbrich.lean`](Papers/arxiv_2509_00956/SinkhornGelbrich.lean) | Sec. 2 (Eq. (1), Remark 1, Definition 3), Prop. 1, Prop. 3 | `sinkhornCost`, `sinkhornDiscrepancy`, `sinkhornDiscrepancy_ref_change`, `gelbrichD`, `entropyRegGelbrich`, `optimalSinkhornCoupling`, `sinkhornDiscrepancy_gaussian_eq`, `entropyRegGelbrich_le_sinkhornDiscrepancy` |
| [`GelbrichAmbiguity.lean`](Papers/arxiv_2509_00956/GelbrichAmbiguity.lean) | Sec. 2 (Eq. (3)), Sec. 4.2 (Corollary 1) | `sinkhornAmbiguitySet`, `gelbrichMatrixSet`, `gelbrichAmbiguitySet`, `sinkhornAmbiguitySet_subset_gelbrichAmbiguitySet`, `trueMinRadius`, `trueMinRadius_zero`, `minSinkhornCov`, `sinkhornAmbiguitySet_nonempty_iff`, `gelbrichMatrixSet_nonempty_iff` |
| [`GelbrichGeometry.lean`](Papers/arxiv_2509_00956/GelbrichGeometry.lean) | Sec. 4.3 (Lemma 1) | `convex_gelbrichMatrixSet`, `exists_trace_upperBound_gelbrichMatrixSet`, `exists_posDef_lowerBound_gelbrichMatrixSet`, `isCompact_gelbrichMatrixSet` |
| [`GelbrichZeroClosure.lean`](Papers/arxiv_2509_00956/GelbrichZeroClosure.lean) | Sec. 4.3 (`ε = 0` closure & lifting for Theorem 1) | `gelbrichMatrixSetPSD`, `convex_gelbrichMatrixSetPSD`, `isCompact_gelbrichMatrixSetPSD`, `exists_posDef_ge_of_mem_gelbrichMatrixSetPSD`, `covMatrixSetWPSD`, `covMatrixSetVPSD`, `isCompact_covMatrixSetWPSD`, `isCompact_covMatrixSetVPSD`, `exists_posDef_ge_of_mem_covMatrixSetWPSD`, `exists_posDef_ge_of_mem_covMatrixSetVPSD`, `traceObjective_mono_of_posSemidef` |
| [`ExogenousTrace.lean`](Papers/arxiv_2509_00956/ExogenousTrace.lean) | Sec. 3 (Eq. (5)), Sec. 4.1–4.2 (Eqs. (7), (8), (9), (14)) | `ExogSpace`, `exogProductMeasure`, `productSinkhornSet`, `gaussianSinkhornSet`, `productGelbrichSet`, `covMatrixSetW`, `covMatrixSetV`, `trajCost`, `expectedCostENNReal`, `purifiedAffinePolicy`, `primalValueENNReal`, `dualValueENNReal`, `lowerBoundValueENNReal`, `upperBoundValueENNReal`, `traceObjective`, `expectedCostENNReal_purifiedAffinePolicy` |
| [`TraceReformulation.lean`](Papers/arxiv_2509_00956/TraceReformulation.lean) | Sec. 4.1 (Prop. 2, Eq. (10)), Sec. 4.2 (Prop. 4, Eq. (15)) | `upperBoundValueENNReal_eq_traceUpperValue`, `exists_kkt_multiplier_of_posDef`, `exists_optimal_purifiedAffinePolicy_of_gaussian`, `lowerBoundValueENNReal_eq_traceLowerValue` |
| [`NashEquilibrium.lean`](Papers/arxiv_2509_00956/NashEquilibrium.lean) | Sec. 4.3 (Theorem 1) | `convex_covMatrixSetW`, `convex_covMatrixSetV`, `isCompact_covMatrixSetW`, `isCompact_covMatrixSetV`, `covMatrixSetW_nonempty_iff`, `covMatrixSetV_nonempty_iff`, `traceLowerValue_eq_traceUpperValue`, `exists_isSaddlePointOn_traceObjective`, `exists_isNashEquilibriumOn_traceObjective`, `nash_equilibrium_infinite_game`, `exists_optimal_linear_policy`, `exists_optimal_gaussian_adversary`, `theorem1_nash` |
| [`ConicReformulation.lean`](Papers/arxiv_2509_00956/ConicReformulation.lean) | Appendix (Prop. 5) | `innerDualFeasible`, `innerDualObjective`, `inner_dual_weak_duality`, `isGreatest_innerDualObjective`, `inner_dual_strong_duality`, `entropyRegGelbrich_le_iff_lmi`, `ConicProgramFeasible`, `conicProgramFeasible_iff`, `conicProgramValue`, `traceLowerValue_eq_conicProgramValue` |
| [`Errata.lean`](Papers/arxiv_2509_00956/Errata.lean) | Sec. 2 (Eq. (3)), Sec. 4.3 (Lemma 1), Appendix (Prop. 5) | `claimedMinRadius_counterexample`, `claimedMinRadius_not_tight_above`, `gelbrichMatrixSet_not_compact_at_zero`, `prop5_missing_posdef_counterexample`, `prop5_dim_mismatch_counterexample` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2509_00956.NashEquilibrium' --module 'Papers.arxiv_2509_00956.ConicReformulation'
```
