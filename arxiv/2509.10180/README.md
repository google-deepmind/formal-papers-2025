# Convergence to Equilibrium for Fully Discretizations of Nonlocal Cahn-Hilliard Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Title**: *Convergence to equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation*
- **Author(s)**: Danni Zhang, Dongling Wang
- **Source**: https://arxiv.org/abs/2509.10180 (`arXiv:2509.10180v1`, `NCHV3.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)

All discrepancies documented below are backed by compiled, zero-`sorry` Lean 4 counterexample and non-vacuity theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Untruncated vs. Truncated Steady-State System in Theorems 3.9 and 4.5

### Source Statements (`NCHV3.tex`, lines 735–737 and 972–974)
- **Theorem 3.9 (Section 3.3, lines 735–737)**: States that for the first-order stabilized semi-implicit scheme SSI1 (Eq. (3.28)), which evolves using the truncated potential derivative $F_K'(u_h^n)$ (`truncPotentialDeriv K`), the limit $(u_h^\infty, \mu_h^\infty)$ of $(u_h^n, \mu_h^n)$ is a solution of the **untruncated** steady-state problem Eq. (3.8) (`IsSteadyState`), where $\mu_h^\infty = (u_h^\infty)^3 - u_h^\infty + \varepsilon^2 (J * 1) u_h^\infty - \varepsilon^2 (J \circledast u_h^\infty)$.
- **Theorem 4.5 (Section 4.2, lines 972–974)**: Makes the identical claim for the second-order linear implicit scheme 2LI (Eq. (4.16)), which evaluates $2 F_K'(u_h^n) - F_K'(u_h^{n-1})$ using the truncated potential $F_K$, concluding that $(u_h^\infty, \mu_h^\infty)$ solves the **untruncated** steady-state equation Eq. (3.8) (`IsSteadyState`).

### Mathematical Cause
Passing to the limit $u_h^n \to u_h^\infty$, $\mu_h^n \to \mu_h^\infty$ in the SSI1 or 2LI scheme yields the **truncated** steady-state system (`IsTruncSteadyState`):
$$-\Delta_h \mu_h^\infty = 0, \qquad \mu_h^\infty = F_K'(u_h^\infty) + \varepsilon^2 (J * 1) u_h^\infty - \varepsilon^2 (J \circledast u_h^\infty), \qquad (u_h^\infty \| \mathbf{1}) = (u_h^0 \| \mathbf{1}).$$
For $K > 1$, $F_K'(s) = (3K^2 - 1)s - 2K^3 \operatorname{sgn}(s)$ for $|s| > K$, which strictly differs from $F'(s) = s^3 - s$ whenever $|s| > K$ (`(s - K)^2 (s + 2K) > 0` for $s > K$). Whenever an equilibrium profile of $E_{K,h}$ attains $\max_p |u_h^\infty(p)| > K$ — which occurs even for zero-mean initial data when the smooth positive periodic kernel $J$ concentrates mass near the origin so that $(J * 1) - \lambda_{\max}(A_J) < 0$ is sufficiently negative — the stationary trajectory $u_h^n \equiv u_h^\infty$, $\mu_h^n \equiv \mu_h^\infty$ satisfies every hypothesis of Theorems 3.9 and 4.5 (including zero mean $(u_h^0 \| \mathbf{1}) = 0$, $C^\infty$ $L$-periodic positive even kernel $J$, uniform convolution-Laplacian constant $C_J > 0$, $\beta = 3K^2 - 1 < (\gamma_0 + 1)/3$, and $\tau < \frac{2(\gamma_0 + 1 - 3\beta)}{C_J \varepsilon^4}$), converges to $(u_h^\infty, \mu_h^\infty)$, and solves `IsTruncSteadyState`, yet violates `IsSteadyState` (Eq. (3.8)). The untruncated Eq. (3.8) holds when the converged profile satisfies the a posteriori $L^\infty$ bound $\|u_h^\infty\|_\infty \le K$.

### Compiled Lean 4 Disproofs, Non-Vacuity Witnesses, and Amended Theorems
- **Explicit zero-mean counterexample & public disproof for Theorem 3.9** (`Papers/arxiv_2509_10180/SteadyStateErrata.lean`):
  - `Papers.arxiv_2509_10180.exists_ssi1Seq_zeroMean_counterexample` ($N = 3$, $L = 1$, $\varepsilon = 1$, $K = 21/20$, $\beta = 3K^2 - 1$, $S = \beta$, $J_{\mathrm{cont}}(x, y) = \frac{1673152}{56265}\bigl(\frac{1 + \cos(2\pi x)}{2}\bigr)^5 + \frac{10249}{150040}$, $u_{\mathrm{err}}(0, j) = 11/10 > K$, $u_{\mathrm{err}}(1, j) = u_{\mathrm{err}}(2, j) = -11/20$)
  - `Papers.arxiv_2509_10180.not_every_ssi1Seq_limit_isSteadyState`
- **Explicit zero-mean counterexample & public disproof for Theorem 4.5** (`Papers/arxiv_2509_10180/SteadyStateErrata.lean`):
  - `Papers.arxiv_2509_10180.exists_twoLISeq_zeroMean_counterexample`
  - `Papers.arxiv_2509_10180.not_every_twoLISeq_limit_isSteadyState`
- **Sharp repaired convergence theorems & conditional untruncated corollaries**:
  - `Papers.arxiv_2509_10180.ssi1Seq_tendsto_truncSteadyState` and `Papers.arxiv_2509_10180.ssi1Seq_tendsto_steadyState_of_abs_le` (`Papers/arxiv_2509_10180/SemiImplicitSSI1.lean`)
  - `Papers.arxiv_2509_10180.twoLISeq_tendsto_truncSteadyState`, `Papers.arxiv_2509_10180.twoLISeq_tendsto_steadyState_of_abs_le`, and `Papers.arxiv_2509_10180.IsTruncSteadyState.isSteadyState_of_abs_le` (`Papers/arxiv_2509_10180/TwoLIScheme.lean`, `Papers/arxiv_2509_10180/VariationalReduction.lean`)

---

### 2. Omitted $\varepsilon^2 h^2$ Factor in the Concave Energy Component of Eq. (3.20)

### Source Statement (`NCHV3.tex`, lines 550–551)
In Section 3.2 (Eq. (3.20), `NCHV3.tex`, lines 550–551), the discrete energy $E_h(u_h)$ from Section 3.1 (`discreteEnergy`) is split as $E_h(u_h) = E_{c,h}(u_h) - E_{e,h}(u_h)$ with
$$E_{c,h}(u_h) = \frac{1}{4}\|u_h\|_4^4 + \frac{1}{4}|\Omega| + \frac{2\varepsilon^2 [J \circledast \mathbf{1}]}{2}\|u_h\|_2^2, \qquad E_{e,h}(u_h) = \frac{1}{2}\|u_h\|_2^2 + \frac{\varepsilon^2 [J \circledast \mathbf{1}]}{2}\|u_h\|_2^2 + \frac{1}{2}(u_h \| J \circledast u_h).$$
Comparing against the discrete energy $E_h(u_h)$ (`discreteEnergy`), where the nonlocal interaction term is $-\frac{\varepsilon^2 h^2}{2}(u_h \| [J \circledast u_h])$ (and matching the convex-splitting chemical potential in Section 3.2, line 562, which differentiates $E_{e,h}$ to obtain $\varepsilon^2 [J \circledast u_h^n]$ under the inner product $h^2 (v_h \| w_h)$), the factor $\varepsilon^2 h^2$ in front of $\frac{1}{2}(u_h \| J \circledast u_h)$ was omitted on line 551. Whenever $\varepsilon^2 h^2 \ne 1$ and $(u_h \| [J \circledast u_h]) \ne 0$, the unscaled formula fails to satisfy $E_h(u_h) = E_{c,h}(u_h) - E_{e,h}(u_h)$.

### Compiled Lean 4 Disproof, Non-Vacuity Witness, and Amended Identity
- **Public disproof & non-vacuity witness** (`Papers/arxiv_2509_10180/ConvexSplitting.lean`):
  - `Papers.arxiv_2509_10180.not_discreteEnergy_eq_convex_sub_unscaledConcave`
  - `Papers.arxiv_2509_10180.exists_convexSplitting_unscaled_counterexample`
- **Repaired convex-concave decomposition** (`Papers/arxiv_2509_10180/ConvexSplitting.lean`):
  - `Papers.arxiv_2509_10180.discreteEnergyConvex`, `Papers.arxiv_2509_10180.discreteEnergyConcave`, and `Papers.arxiv_2509_10180.discreteEnergy_eq_convex_sub_concave`

---

### 3. Minor Harmless Notation Clarifications (No Statement Change Needed)

- **Theorem 4.4 (`NCHV3.tex`, Section 4.2, line 945)**: The modified energy definition writes $E_{K,h}(u_h, v_h)$ with two arguments on the right-hand side of $\widetilde{E}_{K,h}(u_h, v_h) = E_{K,h}(u_h, v_h) + \frac{\beta}{2}\|v_h\|_2^2 + \frac{1}{4\tau}\|v_h\|_{-1}^2$; as confirmed by the proof of Theorem 4.4 and Remark 4.1 (`NCHV3.tex`, line 1018), this denotes the unary truncated energy $E_{K,h}(u_h)$ (`truncDiscreteEnergy L ε K J u_h`).
- **Eq. (2.6) (`NCHV3.tex`, line 286)**: Writes $[f \circledast \phi]_{i,j}$ on the left-hand side for the cell-centered convolution evaluated on $\mathcal{C}_{N \times N}$ (`gridConv L f φ`).

See `## Formalization Notes` above for full mathematical details and theorem references:

1. **Theorems 3.9 and 4.5 (`NCHV3.tex`, lines 735–737 and 972–974)**: Both theorems assert that the limit $(u_h^\infty, \mu_h^\infty)$ of the truncated-potential schemes SSI1 and 2LI solves the *untruncated* steady-state system Eq. (3.8) (`IsSteadyState`), whereas passing to the limit yields the *truncated* steady-state system `IsTruncSteadyState` with $F_K'(u_h^\infty)$. Disproved on zero-mean initial data in `not_every_ssi1Seq_limit_isSteadyState` and `not_every_twoLISeq_limit_isSteadyState`, and repaired by `ssi1Seq_tendsto_truncSteadyState`, `ssi1Seq_tendsto_steadyState_of_abs_le`, `twoLISeq_tendsto_truncSteadyState`, and `twoLISeq_tendsto_steadyState_of_abs_le`.
2. **Eq. (3.20) (`NCHV3.tex`, line 551)**: Omits the scaling factor $\varepsilon^2 h^2$ before $\frac{1}{2}(u_h \| J \circledast u_h)$ in the concave energy component $E_{e,h}(u_h)$. Disproved in `not_discreteEnergy_eq_convex_sub_unscaledConcave` and repaired in `discreteEnergy_eq_convex_sub_concave`.

## Source & Attribution

- **Title**: *Convergence to equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation*
- **Author(s)**: Danni Zhang, Dongling Wang
- **Copyright**: Copyright © 2025 Danni Zhang, Dongling Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10180 (`arXiv:2509.10180v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` (`## Formalization Notes`) file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, zero-`sorry` Lean 4 formalization of Danni Zhang and Dongling Wang, *Convergence to equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation* (`arXiv:2509.10180v1`, `NCHV3.tex`), proved entirely from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

The paper analyzes the long-time convergence to a single equilibrium point $(u_h^\infty, \mu_h^\infty)$ as $n \to \infty$ (for fixed spatial mesh size $h = L/N > 0$ and time step $\tau > 0$) of five fully discrete finite-difference spatial and temporal discretizations of the periodic 2D nonlocal Cahn-Hilliard equation with double-well Ginzburg-Landau potential $F(s) = \frac{1}{4}(s^2 - 1)^2$ and quadratic-tail truncated potential $F_K(s)$:

1. **Backward Euler (`BE`, Section 3.1)**: First-order implicit scheme (`IsBackwardEulerStep`, `IsBackwardEulerSeq`), uniquely solvable and energy-stable for $\tau \le \frac{2\gamma_0}{C_J \varepsilon^4}$, with full-sequence convergence to `IsSteadyState` proved via the real-analytic Łojasiewicz inequality on the zero-mean subspace.
2. **Convex Splitting (`CS`, Section 3.2)**: First-order Eyre convex-splitting scheme (`IsConvexSplittingStep`, `IsConvexSplittingSeq`), unconditionally uniquely solvable and unconditionally energy-dissipative for all $\tau > 0$, with full-sequence convergence to `IsSteadyState`.
3. **Stabilized Semi-Implicit (`SSI1`, Section 3.3)**: First-order linear stabilized scheme (`IsSSI1Step`, `IsSSI1Seq`) with truncated potential $F_K$, unconditionally uniquely solvable for $S \ge 0$, unconditionally energy-dissipative on $E_{K,h}$ for $S \ge \beta/2$, and full-sequence convergent to `IsTruncSteadyState` via the semi-algebraic Łojasiewicz inequality for $F_K$.
4. **Modified Second-Order BDF2 (`BDF2`, Section 4.1)**: Two-step nonlinear implicit scheme (`IsBDF2Step`, `IsBDF2Seq`) with modified energy $\widetilde{E}_h(u, v) = E_h(u) + \frac{1}{4\tau}\|u - v\|_{-1,h}^2$, uniquely solvable for $\tau \le \frac{2\gamma_0}{C_J \varepsilon^4}$, modified-energy dissipative and convergent to `IsSteadyState` for $\tau < \frac{2\gamma_0}{C_J \varepsilon^4}$.
5. **Second-Order Linear Implicit (`2LI`, Section 4.2)**: Two-step linear scheme (`IsTwoLIStep`, `IsTwoLISeq`) with truncated potential $F_K$ and modified energy $\widetilde{E}_{K,h}(u, v) = E_{K,h}(u) + \frac{1}{4\tau}\|u - v\|_{-1,h}^2 + \frac{3\beta}{4}\|u - v\|^2$, unconditionally uniquely solvable, and modified-energy dissipative and convergent to `IsTruncSteadyState` for $\beta < \frac{\gamma_0 + 1}{3}$ and $\tau < \frac{2(\gamma_0 + 1 - 3\beta)}{C_J \varepsilon^4}$.

In addition, Remark 3.1 (Merlet-Pierre uniform-in-$\tau$ discrete Lyapunov stability near strict local energy minimizers for BE, CS, and SSI1), Remark 4.1 (strict monotonicity of modified energies in $\tau$), general single-step and infinite-trajectory existence/uniqueness producer theorems for all five schemes, concrete dynamic (`u 1 ≠ u 0`) converging trajectory witnesses for all five schemes, and compiled counterexamples + adjusted formulations for two source-paper discrepancies (documented in `README.md` (`## Formalization Notes`)) are fully formalized.

## Module Architecture

| Module | Description |
|:--- |:--- |
| `Papers/arxiv_2509_10180.lean` | Root umbrella re-exporting all 11 formalization submodules. |
| `Papers/arxiv_2509_10180/GridOperators.lean` | Section 2 staggered periodic grids (`CellGrid N`, `VertexGrid N`, `EdgeXGrid N`, `EdgeYGrid N`), discrete derivatives (`gradX`, `gradY`, `diffX`, `diffY`, `divH`, `laplacianH`), summation by parts (Proposition 2.1), norms (`l2Norm`, `l4Norm`, `h1SemiNorm`), inverse negative Laplacian `invNegLaplacian` and $\|\cdot\|_{-1}$ (`hMinus1Norm`), periodic convolution `gridConv` and `convOne`, and Lemmas 2.1–2.2. |
| `Papers/arxiv_2509_10180/LojasiewiczConvergence.lean` | Definition 3.1 (`SatisfiesLojasiewiczAt`), real-analytic Łojasiewicz inequality (Theorem 3.1, `satisfiesLojasiewiczAt_of_analyticAt`), abstract gradient-like convergence (Theorem 3.2, `tendsto_of_lojasiewicz_gradient_descent`, `tendsto_of_analytic_gradient_descent`, `tendsto_of_semialgebraic_gradient_descent`), Assumption 3.1 (`HasBoundedSecondDeriv`), quadratic-tail truncation `truncPotential` Eq. (3.27), semi-algebraic Łojasiewicz inequality (Theorem 3.8), and `truncPotentialVec` (Lemma 3.1). |
| `Papers/arxiv_2509_10180/SpectralMatrices.lean` | Explicit node sets (`edgeNodeSet`, `cellNodeSet`, `extCellNodeSet`), discrete gradient `gradH`, matrix representations `negLaplacianMatrix` ($A_h$) and `nonlocalMatrix` ($A_J$), discrete Fourier diagonalization (`laplacianEigenvalue`, `nonlocalEigenvalue`), nonlocal spectral gap `nonlocalGap` ($\gamma_0$), and uniform $h$-independent convolution-Laplacian constant `convLaplacianConst` ($C_J$) proving Equations (3.5)–(3.6). |
| `Papers/arxiv_2509_10180/VariationalReduction.lean` | Discrete chemical potentials (`chemPotential`, `truncChemPotential`), energies (`discreteEnergy`, `truncDiscreteEnergy`) and coercivity bounds, steady-state predicates (`IsSteadyState`, `IsTruncSteadyState`, `IsTruncSteadyState.isSteadyState_of_abs_le`), zero-mean Euclidean reduction (`toReduced`, `fromReduced`), real-analyticity and gradient of `reducedEnergy`, $C^{1,1}$ regularity and semi-algebraicity of `truncReducedEnergy`, and coercive monotone critical-point existence/uniqueness. |
| `Papers/arxiv_2509_10180/BackwardEuler.lean` | Section 3.1 Backward Euler scheme (`IsBackwardEulerStep`, `IsBackwardEulerSeq`, `IsBackwardEulerMatrixStep`), unique solvability (`existsUnique_backwardEulerStep`, `exists_backwardEulerSeq`), energy dissipation (`IsBackwardEulerStep.energy_dissipation`, Theorem 3.3), and convergence to steady state (`backwardEulerSeq_tendsto_steadyState`, Theorem 3.4). |
| `Papers/arxiv_2509_10180/ConvexSplitting.lean` | Section 3.2 Convex Splitting scheme (`IsConvexSplittingStep`, `IsConvexSplittingSeq`, `IsConvexSplittingMatrixStep`), disproof and scaled repair of Eq. (3.20) (`not_discreteEnergy_eq_convex_sub_unscaledConcave`, `discreteEnergy_eq_convex_sub_concave`), unconditional unique solvability and energy dissipation (Theorem 3.5), and convergence to steady state (`convexSplittingSeq_tendsto_steadyState`, Theorem 3.6). |
| `Papers/arxiv_2509_10180/SemiImplicitSSI1.lean` | General linear nonlocal elliptic solver (`existsUnique_linearNonlocalStep`), Section 3.3 SSI1 scheme (`IsSSI1Step`, `IsSSI1Seq`, `IsSSI1MatrixStep`), unconditional unique solvability (`existsUnique_ssi1Step`, `exists_ssi1Seq`), energy dissipation (`IsSSI1Step.energy_dissipation`, Theorem 3.7), and repaired convergence to truncated/untruncated steady state (`ssi1Seq_tendsto_truncSteadyState`, `ssi1Seq_tendsto_steadyState_of_abs_le`, Theorem 3.9). |
| `Papers/arxiv_2509_10180/LyapunovStability.lean` | Remark 3.1 discrete Merlet-Pierre Lyapunov stability uniform as $\tau \to 0^+$ (`uniform_lyapunov_stability_of_localMin_lojasiewicz`) instantiated for BE (`backwardEuler_localMin_uniform_stable`), CS (`convexSplitting_localMin_uniform_stable`), and SSI1 (`ssi1_localMin_uniform_stable`). |
| `Papers/arxiv_2509_10180/BDF2Scheme.lean` | Section 4.1 modified BDF2 scheme (`bdf2_stencil_identity`, `IsBDF2Step`, `IsBDF2Seq`, `IsBDF2MatrixStep`, `isBDF2Step_iff_backwardEulerStep`), unique solvability (`existsUnique_bdf2Step`, `exists_bdf2Seq`, Theorem 4.1), modified energy `bdf2ModifiedEnergy` and dissipation (`IsBDF2Step.energy_dissipation`, Theorem 4.2), product Łojasiewicz exponent preservation (`satisfiesLojasiewiczAt_bdf2ReducedModifiedEnergy_zero`, Eq. (4.15)), and convergence to steady state (`bdf2Seq_tendsto_steadyState`, Theorem 4.3). |
| `Papers/arxiv_2509_10180/TwoLIScheme.lean` | Section 4.2 second-order linear implicit scheme 2LI (`IsTwoLIStep`, `IsTwoLISeq`, `IsTwoLIMatrixStep`), unconditional unique solvability (`existsUnique_twoLIStep`, `exists_twoLISeq`), modified energy `twoLIModifiedEnergy` and dissipation (`IsTwoLIStep.energy_dissipation`, Theorem 4.4), semi-algebraic Łojasiewicz preservation (`satisfiesLojasiewiczAt_twoLIReducedModifiedEnergy_zero`), repaired convergence (`twoLISeq_tendsto_truncSteadyState`, `twoLISeq_tendsto_steadyState_of_abs_le`, Theorem 4.5), and Remark 4.1 (`bdf2ModifiedEnergy_strictAnti_tau`, `twoLIModifiedEnergy_strictAnti_tau`). |
| `Papers/arxiv_2509_10180/SteadyStateErrata.lean` | Explicit $3 \times 3$ zero-mean counterexamples and disproofs for Theorems 3.9 and 4.5 (`exists_ssi1Seq_zeroMean_counterexample`, `not_every_ssi1Seq_limit_isSteadyState`, `exists_twoLISeq_zeroMean_counterexample`, `not_every_twoLISeq_limit_isSteadyState`), together with concrete non-degenerate dynamic (`u 1 ≠ u 0`) converging trajectory witnesses for all five schemes (`exists_dynamic_backwardEulerSeq_converging`, `exists_dynamic_convexSplittingSeq_converging`, `exists_dynamic_ssi1Seq_converging`, `exists_dynamic_bdf2Seq_converging`, `exists_dynamic_twoLISeq_converging`). |

## Paper-to-Lean Result Mapping

| Source Item (`NCHV3.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2509_10180`) | Module |
|:--- |:--- |:--- |
| Section 2.1 Grid Spaces & Difference Operators, Eqs. (2.1)–(2.7) | `edgeNodeSet`, `cellNodeSet`, `extCellNodeSet`, `CellGrid`, `VertexGrid`, `EdgeXGrid`, `EdgeYGrid`, `gradX`, `gradY`, `diffX`, `diffY`, `divH`, `gradH`, `laplacianH` | `GridOperators.lean`, `SpectralMatrices.lean` |
| Proposition 2.1 (Summation by parts & discrete Green identities) | `summation_by_parts_grad`, `summation_by_parts_laplacian`, `periodicGhostEquiv` | `GridOperators.lean` |
| Section 2.1 Discrete $H^{-1}_h$ Operator $(-\Delta_h)^{-1}$ & Norms | `zeroMeanSubspace`, `invNegLaplacian`, `hMinus1Norm` | `GridOperators.lean` |
| Section 2.2 Discrete Periodic Convolution & Matrix Forms, Eqs. (2.6)–(2.15) | `gridConv`, `convOne`, `IsEvenVertex`, `negLaplacianMatrix`, `nonlocalMatrix`, `laplacianEigenvalue`, `nonlocalEigenvalue` | `GridOperators.lean`, `SpectralMatrices.lean` |
| Lemma 2.1 (Symmetry & Young-type bound) | `gridConv_inner_symm`, `abs_cellInner_gridConv_le` | `GridOperators.lean` |
| Lemma 2.2 (Convolution-difference estimate & discrete Young bound) | `neg_two_mul_gridStep_sq_cellInner_gridConv_laplacianH_le`, `convLaplacianConst`, `convLaplacianConst_pos`, `convLaplacianConst_spec` | `GridOperators.lean`, `SpectralMatrices.lean` |
| Section 3 Discrete Energy, Spectral Gap $\gamma_0$ & Steady States, Eqs. (3.2)–(3.8) | `chemPotential`, `discreteEnergy`, `nonlocalGap`, `gridStep_sq_cellInner_gridConv_le`, `IsSteadyState`, `IsTruncSteadyState` | `SpectralMatrices.lean`, `VariationalReduction.lean` |
| Definition 3.1 (Łojasiewicz inequality) | `SatisfiesLojasiewiczAt` | `LojasiewiczConvergence.lean` |
| Theorem 3.1 (Real-analytic Łojasiewicz inequality) | `satisfiesLojasiewiczAt_of_analyticAt` | `LojasiewiczConvergence.lean` |
| Theorem 3.2 (Gradient-like descent convergence under Łojasiewicz) | `tendsto_of_lojasiewicz_gradient_descent`, `tendsto_of_analytic_gradient_descent`, `tendsto_of_semialgebraic_gradient_descent` | `LojasiewiczConvergence.lean` |
| Section 3.1 Backward Euler Scheme, Eqs. (3.11)–(3.12) | `IsBackwardEulerStep`, `IsBackwardEulerSeq`, `IsBackwardEulerMatrixStep`, `isBackwardEulerMatrixStep_iff_step` | `BackwardEuler.lean` |
| Theorem 3.3 (BE unique solvability & energy dissipation) | `IsBackwardEulerStep.mass_conservation`, `existsUnique_backwardEulerStep`, `exists_backwardEulerSeq`, `IsBackwardEulerStep.energy_dissipation` | `BackwardEuler.lean` |
| Theorem 3.4 (BE convergence to steady state) | `backwardEulerSeq_tendsto_steadyState` | `BackwardEuler.lean` |
| Section 3.2 Convex Splitting Scheme & Eq. (3.20) (disproved & repaired) | `IsConvexSplittingStep`, `IsConvexSplittingSeq`, `IsConvexSplittingMatrixStep`, `not_discreteEnergy_eq_convex_sub_unscaledConcave`, `exists_convexSplitting_unscaled_counterexample`, `discreteEnergyConvex`, `discreteEnergyConcave`, `discreteEnergy_eq_convex_sub_concave` | `ConvexSplitting.lean` |
| Theorem 3.5 (CS unconditional unique solvability & energy dissipation) | `IsConvexSplittingStep.mass_conservation`, `existsUnique_convexSplittingStep`, `exists_convexSplittingSeq`, `IsConvexSplittingStep.energy_dissipation` | `ConvexSplitting.lean` |
| Theorem 3.6 (CS unconditional convergence to steady state) | `convexSplittingSeq_tendsto_steadyState` | `ConvexSplitting.lean` |
| Assumption 3.1 & Truncated Potential $F_K$, Eq. (3.27) | `HasBoundedSecondDeriv`, `truncPotential`, `truncPotentialDeriv`, `contDiff_truncPotential`, `hasBoundedSecondDeriv_truncPotential` | `LojasiewiczConvergence.lean` |
| Section 3.3 Stabilized Semi-Implicit Scheme SSI1, Eq. (3.28) | `IsSSI1Step`, `IsSSI1Seq`, `IsSSI1MatrixStep`, `existsUnique_ssi1Step`, `exists_ssi1Seq` | `SemiImplicitSSI1.lean` |
| Theorem 3.7 (SSI1 energy dissipation on $E_{K,h}$) | `IsSSI1Step.energy_dissipation_sharp`, `IsSSI1Step.energy_dissipation` | `SemiImplicitSSI1.lean` |
| Theorem 3.8 (Semi-algebraic Łojasiewicz inequality & $F_K$ semi-algebraicity) | `satisfiesLojasiewiczAt_of_isSemialgebraicMap`, `isSemialgebraicMap_truncReducedEnergy` | `LojasiewiczConvergence.lean`, `VariationalReduction.lean` |
| Lemma 3.1 (Nonnegativity, $C^2$, and semi-algebraicity of $F_{K,M}$) | `truncPotentialVec`, `truncPotentialVec_nonneg`, `contDiff_truncPotentialVec`, `isSemialgebraicMap_truncPotentialVec` | `LojasiewiczConvergence.lean` |
| Theorem 3.9 (SSI1 convergence: literal Eq. (3.8) disproved; repaired to `IsTruncSteadyState`) | `not_every_ssi1Seq_limit_isSteadyState`, `exists_ssi1Seq_zeroMean_counterexample`, `ssi1Seq_tendsto_truncSteadyState`, `ssi1Seq_tendsto_steadyState_of_abs_le` | `SteadyStateErrata.lean`, `SemiImplicitSSI1.lean` |
| Remark 3.1 (Uniform-in-$\tau$ discrete Lyapunov stability at strict local minimizers) | `uniform_lyapunov_stability_of_localMin_lojasiewicz`, `backwardEuler_localMin_uniform_stable`, `convexSplitting_localMin_uniform_stable`, `ssi1_localMin_uniform_stable` | `LyapunovStability.lean` |
| Section 4.1 Modified BDF2 Scheme, Eqs. (4.1)–(4.8) | `bdf2_stencil_identity`, `IsBDF2Step`, `IsBDF2Seq`, `IsBDF2MatrixStep`, `isBDF2Step_iff_backwardEulerStep` | `BDF2Scheme.lean` |
| Theorem 4.1 (BDF2 unique solvability) | `existsUnique_bdf2Step`, `exists_bdf2Seq` | `BDF2Scheme.lean` |
| Theorem 4.2 (BDF2 modified-energy dissipation) | `bdf2ModifiedEnergy`, `IsBDF2Step.energy_dissipation_sharp`, `IsBDF2Step.energy_dissipation`, `IsBDF2Seq.modifiedEnergy_antitone` | `BDF2Scheme.lean` |
| Theorem 4.3 & Eq. (4.15) (BDF2 Łojasiewicz preservation & convergence to steady state) | `satisfiesLojasiewiczAt_pair_zero_of_posDef_quad`, `satisfiesLojasiewiczAt_bdf2ReducedModifiedEnergy_zero`, `bdf2Seq_tendsto_steadyState` | `BDF2Scheme.lean` |
| Section 4.2 Second-Order Linear Implicit Scheme 2LI, Eqs. (4.16)–(4.19) | `IsTwoLIStep`, `IsTwoLISeq`, `IsTwoLIMatrixStep`, `existsUnique_twoLIStep`, `exists_twoLISeq` | `TwoLIScheme.lean` |
| Theorem 4.4 (2LI modified-energy dissipation) | `twoLIModifiedEnergy`, `IsTwoLIStep.energy_dissipation_sharp`, `IsTwoLIStep.energy_dissipation`, `IsTwoLISeq.modifiedEnergy_antitone` | `TwoLIScheme.lean` |
| Theorem 4.5 (2LI convergence: literal Eq. (3.8) disproved; repaired to `IsTruncSteadyState`) | `not_every_twoLISeq_limit_isSteadyState`, `exists_twoLISeq_zeroMean_counterexample`, `satisfiesLojasiewiczAt_twoLIReducedModifiedEnergy_zero`, `twoLISeq_tendsto_truncSteadyState`, `twoLISeq_tendsto_steadyState_of_abs_le` | `SteadyStateErrata.lean`, `TwoLIScheme.lean` |
| Remark 4.1 (Modified energies strictly decrease with $\tau$) | `bdf2ModifiedEnergy_strictAnti_tau`, `twoLIModifiedEnergy_strictAnti_tau` | `TwoLIScheme.lean` |
| Non-degenerate dynamic (`u 1 ≠ u 0`) converging witnesses for all 5 schemes | `exists_dynamic_backwardEulerSeq_converging`, `exists_dynamic_convexSplittingSeq_converging`, `exists_dynamic_ssi1Seq_converging`, `exists_dynamic_bdf2Seq_converging`, `exists_dynamic_twoLISeq_converging` | `SteadyStateErrata.lean` |
