# Formalization of `arXiv:2508.19965`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *High-order nonuniform time-stepping and MBP-preserving linear schemes for the time-fractional Allen-Cahn equation*
- **Author(s)**: Bingyin Zhang, Hong Wang, Hongfei Fu
- **Copyright**: Copyright © 2025 Bingyin Zhang, Hong Wang, Hongfei Fu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.19965 (`arXiv:2508.19965v2`, 2025; arXiv math.NA)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers the analytical theorems, scheme definitions, convergence and solvability results, and stability/maximum-bound principle proofs of `arXiv:2508.19965v2` (`tFAC_sESAV_MBP.tex`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three verified statement discrepancies in the source preprint are documented with explicit compiling counterexamples under standard Lean axioms in [Formalization Notes](#formalization-notes) and [`Papers.arxiv_2508_19965.ErrataAndWitnesses`](Papers/arxiv_2508_19965/ErrataAndWitnesses.lean):

1. Theorem 2.5 (Eq. (2.19)): the non-strict inequality fails uniqueness at equality for $\kappa > 0$ (`erratum_cover_L1_tau_contraction_factor_one`, `erratum_cover_L1_tau_equality_nonunique`); the theorem is proved under the sharp strict condition $<$.
2. Lemma 4.1(i): the uniform $\tau_n$ / $[t_{n-1}, t_n]$ lower bound fails for $k < n$ (`erratum_l21_dc_part1_counterexample`); the formalization uses the repaired local-step bound with $\tau_k$ and $[t_{k-1}, t_k]$.
3. Remark 6 (Eq. (4.11)): the history sum moved to the right-hand side of the $L2$-$1_\sigma$-sESAV matrix-vector reformulation carries a minus sign rather than a plus sign (`erratum_sch_L21_3_sign_mismatch`); `IsL21UniformForm` and `l21StepN_iff_l21UniformForm` use the corrected minus sign.

Two additional scope notes apply:

- **Explicit threshold $r_* = 4036 / 10000$ in Lemma 4.2 and Theorems 4.4 / 4.6**: In the staged `arXiv:2508.19965v2` source (`tFAC_sESAV_MBP.tex`), Lemma 4.2 states $r_k \ge r_*(\alpha)$ with $r_*(\alpha) \in (0.3865, 0.4037)$ for $\alpha \in (0, 1)$ without an explicit nonlinear root equation. `lem_L21_DC_positive_1D` establishes that existential statement via the uniform constant `l21RatioThreshold = 4036 / 10000`, and `lem_L21_DC_positive_2D`, `thm_energy_L21`, and `thm_energy_un_L21` are proved at `4036 / 10000` (as well as the corollary at `4 / 7`, matching the condition already required by Theorem 4.3 in Theorems 4.4–4.7).
- **Staged `arXiv:2508.19965v2` scope & numerical experiments**: Sections 3 and 4.4 (and their figures and tables) report Matlab simulations and empirical convergence tables outside formal theorem scope. The formalization matches the staged `arXiv:2508.19965v2` source (`tFAC_sESAV_MBP.tex`), which contains Remarks 1–7 (Sections 2.1, 2.2, 4.1, and 4.3; no `L1-sESAV-EOP` / EOP post-processing remark appears in `v1`).

## Reused Mathematical Prerequisites (`PaperLib/`)

Paper-independent analytical and numerical-analysis foundations live in `PaperLib/`:

- `PaperLib.Analysis.SpecialFunctions.CaputoExtremum`: Caputo fractional derivative extremum principles (`caputoDeriv_nonneg_of_isMaxOn`, `caputoDeriv_nonpos_of_isMinOn`).
- `PaperLib.NumericalAnalysis.FiniteDifference.PeriodicMaxPrinciple`: 2D periodic finite-difference Laplacian `periodicLaplacian2DMatrix`, discrete inner products and norms (`periodicInner`, `periodicNormSq`, `periodicGradNormSq`), discrete Green and weighted energy identities, implicit resolvent contractivity, and explicit CFL bounds.
- `PaperLib.NumericalAnalysis.TimeIntegration.NonuniformCaputoL1`: nonuniform $L1$ Caputo discrete convolution kernels (`l1Kernel`, `l1Caputo`), monotonicity, history bounds, and positive semidefiniteness.
- `PaperLib.NumericalAnalysis.TimeIntegration.CaputoL21Sigma.{Kernel,Monotonicity,Energy,Dissipation}`: nonuniform $L2$-$1_\sigma$ Caputo kernel definitions, monotonicity/diagonal dominance, and discrete gradient energy dissipation inequalities.

## Paper Module Map (`Papers.arxiv_2508_19965`)

- `Papers/arxiv_2508_19965/ContinuousMBP.lean`: `IsPotentialMonotone`, double-well and Flory–Huggins potentials, and continuous MBP (`continuous_mbp_tFAC`, Theorem 2.1).
- `Papers/arxiv_2508_19965/ContinuousSAV.lean`: `(A1)`–`(A3)` (`IsAuxFunctional`), continuous free/modified energies and SAV reformulation equivalence under $L^1(0, T)$-integrable pairing (`IsContSAVSystem`, `sav_system_iff_tFAC`), Remark 1 Taylor bounds, and `cutOffAuxFunctional`.
- `Papers/arxiv_2508_19965/ExtrapolationError.lean`: nonuniform extrapolation truncation error and graded-mesh $\mathcal{O}(N^{-\min\{2, \gamma\iota\}})$ bounds (`extrapError_nonuniform_bound`, `extrapError_graded_bound`, Lemma 2.2 / Appendix A).
- `Papers/arxiv_2508_19965/Defs.lean`: grid norms, discrete energy, sESAV ratios, $L1$-sESAV and balanced/unbalanced $L2$-$1_\sigma$-sESAV scheme predicates, `lem_MBP_left` (Lemma 2.3), `lem_MBP_right` (Lemma 2.4), and `strictDiagDom_scalar_sub_smul_periodicLaplacian2DMatrix`.
- `Papers/arxiv_2508_19965/L1Scheme.lean`: unique solvability, predictor iteration convergence, Algorithm 1 well-posedness, unconditional energy stability, and unconditional MBP for $L1$-sESAV (Theorems 2.5, 2.7, 2.8, Remark 4, Lemma 2.6).
- `Papers/arxiv_2508_19965/L21Predictor.lean`: `lem_L21_DC`, `lem_L21_DC_positive_1D`, `lem_L21_DC_positive_2D`, and first-step predictor convergence `lem_L21_iter` (Lemmas 4.1–4.2, Theorem 4.3 / Appendix B).
- `Papers/arxiv_2508_19965/L21Scheme.lean`: uniform matrix-vector reformulation, SPD/strict diagonal dominance, unique solvability, discrete energy stability, and conditional MBP for balanced $L2$-$1_\sigma$-sESAV (Remark 6 / Eq. (4.11), Theorems 4.4–4.5).
- `Papers/arxiv_2508_19965/UnbalancedL21Scheme.lean`: unique solvability, discrete energy stability, and penalty-sharpened MBP for unbalanced $L2$-$1_\sigma$-sESAV (Theorems 4.6–4.7, Remark 7).
- `Papers/arxiv_2508_19965/ErrataAndWitnesses.lean`: counterexamples for all three source discrepancies and joint non-vacuity witnesses (`doubleWell_joint_hypotheses_inhabited`, `floryHuggins_joint_hypotheses_inhabited`).

## Formalization Notes

All discrepancies below refer to the compiled LaTeX source `tFAC_sESAV_MBP.tex` (`arXiv:2508.19965v2`, 2025). Each discrepancy has an explicit counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2508_19965/ErrataAndWitnesses.lean`.

### 1. Non-strict inequality at equality in Theorem 2.5 (Eq. (2.19))

- **Location**: Section 2.2, Theorem 2.5, Eq. (2.19) (and its proof).
- **Discrepancy**: Theorem 2.5 states in Eq. (2.19) that if
  $\tau_1 \le (\kappa m \Gamma(2 - \alpha))^{-1/\alpha}$,
  then the contraction factor satisfies $\ell_{\mathcal{T}} = \frac{2\kappa m}{A_0^{(1)} + \kappa m} < 1$ and the nonlinear first-step predictor equation Eq. (2.9) has a unique solution. At equality $\tau_1 = (\kappa m \Gamma(2 - \alpha))^{-1/\alpha}$ (with $\kappa > 0$), $A_0^{(1)} = \kappa m$, so $\ell_{\mathcal{T}} = 1$ rather than $< 1$, and uniqueness can fail even when the reaction $f \in C^1(\mathbb{R})$ satisfies all standing assumptions.
- **Counterexamples**:
  - `Papers.arxiv_2508_19965.erratum_cover_L1_tau_contraction_factor_one` proves $\ell_{\mathcal{T}} = 1$ at $\alpha = 1/2$, $m = 1$, $\kappa = 1$, $\tau_1 = \Gamma(3/2)^{-2}$.
  - `Papers.arxiv_2508_19965.erratum_cover_L1_tau_equality_nonunique` exhibits an explicit odd $C^1$ reaction `erratumReaction` satisfying `IsPotentialMonotone Set.univ erratumReaction 1` and $|f'(u)| \le 1$ on $[-1, 1]$ for which every constant grid function $c \in [-1/8, 1/8]$ solves `IsL1PredSolution` on `ZMod 2 × ZMod 2` with $\phi^0 = 0$.
- **Repair in formalization**: `Papers.arxiv_2508_19965.l1PredContractionFactor_lt_one` and `Papers.arxiv_2508_19965.thm_cover_L1_iter` (in `L1Scheme.lean`) require strict $\tau_1 < (\kappa m \Gamma(2 - \alpha))^{-1/\alpha}$ when $\kappa > 0$ (and allow arbitrary $\tau_1 > 0$ when $\kappa = 0$). All downstream $L1$-sESAV theorems (`thm_energy_L1`, `thm_MBP_L1`, `alg_l1_wellPosed`) are formalized under this sharp condition.

### 2. Step-index typo in Lemma 4.1(i)

- **Location**: Section 4, Lemma 4.1(i).
- **Discrepancy**: Part (i) of Lemma 4.1 prints
  $B_{n-k}^{(n)} \ge \frac{4}{11 \tau_n} \int_{t_{n-1}}^{t_n} \omega_{1-\alpha}(t_n - s)\,ds = \frac{4}{11 \Gamma(2-\alpha)\tau_n^\alpha}$
  for all $1 \le k \le n$. For $k < n$, the kernel weight decays with $(t_{n-\varsigma} - t_k)^{-\alpha}$ and can fall strictly below $\frac{4}{11\Gamma(2-\alpha)\tau_n^\alpha}$ even on a uniform mesh satisfying $r_j = 1 \ge 4/7$.
- **Counterexample**: `Papers.arxiv_2508_19965.erratum_l21_dc_part1_counterexample` proves on the uniform mesh $t_j = j$ with $\alpha = 1/2$, $n = 4$, and $k = 1$ that all ratios satisfy $r_j \ge 4/7$, yet
  $B_3^{(4)} < \frac{4}{11 \Gamma(2 - \alpha) \tau_4^\alpha} = \frac{4}{11 \tau_4} \int_{t_3}^{t_4} \omega_{1-\alpha}(t_4 - s)\,ds$.
- **Repair in formalization**: Following the cited source (Liao et al., *J. Comput. Phys.* 2020), `NumericalAnalysis.l21Kernel_ge_four_elevenths_l1Kernel` (in `PaperLib/NumericalAnalysis/TimeIntegration/CaputoL21Sigma/Monotonicity.lean`) and `Papers.arxiv_2508_19965.lem_L21_DC` (in `L21Predictor.lean`) state the lower bound for $1 \le k \le n$ with the local step size $\tau_k$ and local interval $[t_{k-1}, t_k]$ (matching $\frac{4}{11\Gamma(2-\alpha)\tau_n^\alpha}$ at $k = n$). Only the $k = n$ diagonal bound is needed in Theorems 4.3, 4.5, and 4.7.

### 3. Sign typo on the history sum in Remark 6 (Eq. (4.11))

- **Location**: Section 4, Remark 6, Eq. (4.11).
- **Discrepancy**: Rewriting the $L2$-$1_\sigma$-sESAV scheme equation in the matrix-vector form of Eq. (4.11) (within Remark 6) requires moving the history sum $\sum_{k=1}^{n-1} B_{n-k}^{(n)} \nabla_\tau \phi^k$ from the left-hand side to the right-hand side, which introduces a minus sign `- \sum_{k=1}^{n-1} B_{n-k}^{(n)} \nabla_\tau \phi^k` (as printed correctly for the $L1$ scheme in Eq. (2.22)). Eq. (4.11) in Remark 6 instead prints `+ \sum_{k=1}^{n-1} B_{n-k}^{(n)} \nabla_\tau \phi^k`.
- **Counterexample**: `Papers.arxiv_2508_19965.erratum_sch_L21_3_sign_mismatch` constructs an explicit solution of `IsL21StepN` at $n = 2$ on `ZMod 2 × ZMod 2` with $t_j = j$, $\alpha = 1/2$, $\phi^0 = 0$, $\phi^1 = 1$, and $f = V = 0$, showing that it satisfies `IsL21UniformForm` (with `- \sum`) while the printed `+ \sum` right-hand side differs at $(0, 0)$ by $2 B_1^{(2)} > 0$.
- **Repair in formalization**: `Papers.arxiv_2508_19965.IsL21UniformForm` (`Defs.lean`) and `Papers.arxiv_2508_19965.l21StepN_iff_l21UniformForm` (`L21Scheme.lean`) use the corrected minus sign, matching the $L2$-$1_\sigma$-sESAV scheme equation and all downstream proofs.
