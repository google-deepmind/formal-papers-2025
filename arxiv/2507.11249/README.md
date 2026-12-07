# Linear Regression with Gaussian Model Uncertainty (`arXiv:2507.11249v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results and algorithm analysis in Ruohai Guo, Jiang Zhu,
Xing Jiang, and Fengzhong Qu, *"Fast and Efficient Implementation of the Maximum Likelihood
Estimation for the Linear Regression with Gaussian Model Uncertainty"* (`arXiv:2507.11249v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `main_SP.tex`
of `arXiv:2507.11249v1`.

## Source & Attribution

- **Title**: *Fast and Efficient Implementation of the Maximum Likelihood Estimation for the Linear Regression with Gaussian Model Uncertainty*
- **Author(s)**: Ruohai Guo, Jiang Zhu, Xing Jiang, Fengzhong Qu
- **Copyright**: Copyright © 2025 Ruohai Guo, Jiang Zhu, Xing Jiang, Fengzhong Qu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11249 (`arXiv:2507.11249v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**: All mathematical definitions, derivations, propositions, strong duality, KKT characterizations, and algorithm optimality theorems in Sections 2 and 3 of `arXiv:2507.11249v1` (`main_SP.tex`), namely:
  - **Section 2**: Marginalized Gaussian measurement law `y ~ N(H x, (σ_e^2 ‖x‖_2^2 + σ_ε^2) I_M)` derived from independent entries `E_{mn} ~ N(0, σ_e^2)` and `ε_m ~ N(0, σ_ε^2)`, its exact Lebesgue density (`multivariateGaussianPDFReal`), negative log-likelihood identity `f(y; x)`, and equivalence between global MLE optimality (`IsMLE`) and maximizing the Gaussian likelihood density.
  - **Section 3 (SVD & Lifting Equivalence)**: Full-SVD coordinate transformation, economy residual identity `‖ỹ_{R+1:M}‖_2^2 = ‖ỹ‖_2^2 - ‖ỹ_{1:R}‖_2^2`, and exact equivalence across `x̃`, slack `(u, t)`, sign-aligned `(o, t)`, and lifted `(w, z)` problems.
  - **Section 3 (Proposition 1, Strong Duality & KKT)**: Block Hessian `∇² q(w, z)`, Schur-complement vanishing and positive semidefiniteness (`PosSemidef`), convexity of `q(w, z)` and of the lifted objective `liftedObj`, explicit Slater interior point, strong Lagrangian duality (`strong_duality_lifted`), and KKT necessity/sufficiency covering both interior (`IsInteriorKKT`) and boundary (`IsGeneralKKT`) modes.
  - **Sections 3.1–3.2 (Cases `ν = 0` & `ν ≠ 0`, Proposition 2, Tikhonov Identity)**: Complete KKT characterizations for `R ≤ N - 1` and `R = N`, threshold `S` and `g(0)` sign equivalence, derivative formula `g'(ν)` and strict monotonicity of `g(ν)` on `(-λ_R^2 / (2 σ_e^2), ∞)`, root existence and uniqueness in `(0, M/2]` and `(-λ_R^2 / (2 σ_e^2), 0)` (with sharp minimal-singular-mode condition), both algebraic forms and `ν = 0` consistency of `x̃*(ν*)`, and the regularized normal-equation identity `x̂_ML = (Hᵀ H + 2 ν* σ_e^2 I_N)⁻¹ Hᵀ y`.
  - **Section 3 (Algorithm 1 `GRV-ML`) & Unconditional Solvability**: Optimality for all four `GRV-ML` branches, Case 1 multiplicity for `S > 0`, and unconditional estimator `grvMLEstimator` covering all boundary regimes when `1 ≤ M`, `σ_e^2 > 0`, and `σ_ε^2 > 0`.
  - **Section 4 Archetypes & Formalization notes**: Exact rational/algebraic non-vacuity witnesses for all four theoretical regimes (`Examples 1–5` archetypes) and compiling counterexamples for the three source statement discrepancies recorded in `## Formalization Notes`.
- **Numerical simulations (Section 4)**: The floating-point contour plots, Monte Carlo histograms, and empirical CRB/NMSE/bias curves in Section 4 (`Figures 1–10`) are empirical simulation evaluations rather than mathematical theorems; exact algebraic regime archetypes corresponding to Examples 1–5 are formalized in [`CounterexamplesAndWitnesses.lean`](Papers/arxiv_2507_11249/CounterexamplesAndWitnesses.lean).

## Module Structure

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2507_11249/Defs.lean) | §2 (`\label{eqnoise}`–`\label{fxydef}`), §3 (`\label{defxy}`–`\label{Rnufunc}`) | `eqNoiseVar`, `measurementLaw`, `mleNegLogLikelihood`, `IsMLE`, `rotVec`, `unrotVec`, `rotatedMleObj`, `slackObjH`, `symObjG`, `quadTermQ`, `hessianMatrixQ`, `liftedObj`, `IsInteriorKKT`, `IsGeneralKKT`, `thresholdS`, `dualResidualG`, `dualResidualGDeriv` |
| [`Equivalence.lean`](Papers/arxiv_2507_11249/Equivalence.lean) | §2 (`L217`–`\label{fxydef}`), §3 (`\label{HSVD}`–`\label{optfunczw}`, `L700`) | `hasLaw_measurementLaw_of_indep`, `measurementLaw_eq_withDensity`, `neg_log_multivariateGaussianPDFReal_measurementLaw`, `isMLE_iff_isMaxOn_multivariateGaussianPDFReal`, `mleNegLogLikelihood_eq_rotatedMleObj`, `tailNormSq_eq_sub_prefixNormSq`, `liftedOptimal_iff_rotatedMle_min`, `isMLE_recoverRotXFromLifted_of_isLiftedOptimal` |
| [`ConvexityAndKKT.lean`](Papers/arxiv_2507_11249/ConvexityAndKKT.lean) | §3 Prop. 1 (`\label{henssian}`–`\label{part2}`), Slater & KKT (`L346–366`) | `schurComplement_hessianMatrixQ_eq_zero`, `posSemidef_hessianMatrixQ`, `convexOn_quadTermQ`, `convexOn_liftedObj`, `exists_slater_liftedFeasible`, `strong_duality_lifted`, `isLiftedOptimal_iff_exists_isGeneralKKT` |
| [`KKTCaseNuZero.lean`](Papers/arxiv_2507_11249/KKTCaseNuZero.lean) | §3 (`\label{etaiall}`–`\label{wi0}`), §3.1 (`\label{subcasenu0}`–`L507`) | `nu_nonneg_of_rank_lt`, `kkt_nu_zero_characterization`, `isGeneralKKT_nu_zero_of_thresholdS_nonneg`, `liftedObj_nuZeroW_le_of_mem_liftedDomain` |
| [`KKTCaseNuNonzero.lean`](Papers/arxiv_2507_11249/KKTCaseNuNonzero.lean) | §3.2 Prop. 2, `\label{zwnu}`–`\label{Sg0}` | `thresholdS_eq_dualResidualG_zero_div`, `hasDerivAt_dualResidualG`, `strictMonoOn_dualResidualG`, `dualResidualG_zero_neg_of_root_pos`, `existsUnique_root_dualResidualG_Ioc`, `isGeneralKKT_of_dualResidualG_eq_zero`, `reconstructRotXNuNonzero_castLE_eq_div_add`, `reconstructRotXNuNonzero_zero_castLE`, `unrotVec_reconstructRotXNuNonzero_eq_tikhonov` |
| [`KKTSolver.lean`](Papers/arxiv_2507_11249/KKTSolver.lean) | §3.2 forward KKT, critical-pole boundary & general solvability | `kkt_nu_nonzero_characterization`, `dualResidualGCrit`, `isGeneralKKT_boundaryCrit_of_dualResidualGCrit_nonneg`, `exists_isGeneralKKT` |
| [`Algorithm.lean`](Papers/arxiv_2507_11249/Algorithm.lean) | §3 Algorithm 1 | `svdRankLam`, `grvML_case1_isMLE`, `grvML_case1_exists_distinct_isMLE`, `grvML_case2_existsUnique_nu_and_isMLE`, `grvML_case3_isMLE`, `grvML_case4a_existsUnique_nu_and_isMLE`, `grvML_case4b_existsUnique_nu_and_isMLE`, `isMLE_grvMLEstimator` |
| [`CounterexamplesAndWitnesses.lean`](Papers/arxiv_2507_11249/CounterexamplesAndWitnesses.lean) | §4.2 regime archetypes & `## Formalization Notes` counterexamples | `counterexample_prop2_no_root_when_min_mode_zero`, `counterexample_eta_pos_when_prefix_mode_zero`, `counterexample_line591_g0_neg_when_nu_pos`, `witness_regime1_rank_lt_thresholdS_pos`, `witness_regime2_rank_lt_thresholdS_neg`, `witness_regime3_rank_eq_thresholdS_zero`, `witness_regime4_rank_eq_thresholdS_nonzero` |

## 1. Boundary condition in Proposition 2 and Algorithm 1 Step 27 (`R = N`, `S > 0`, `ỹ_R = 0`)

- **Source location**: `main_SP.tex`, Section 3.2, Proposition `\label{prop2}` (lines 576–589) and
  Algorithm 1 `\label{algor}`, Step 27 `\label{stepcase4}` (lines 686–688).
- **Note**: Proposition `\label{prop2}` states without an active-mode condition
  on `ỹ` (other than the standing remark `ỹ ≠ 0` at lines 426 and 556) that `g(ν)` has a root
  `g(ν) = 0` in `(-λ_R^2 / (2 σ_e^2), M / 2]`, asserting in line 584 that
  `\lim_{ν → -λ_R^2 / (2 σ_e^2)^+} g(ν) = -∞`. Correspondingly, Algorithm 1
  solves `g(ν*) = 0` on `(-λ_R^2 / (2 σ_e^2), 0)` whenever `R = N` and `S > 0`.
  When `ỹ_j = 0` for every index `j` attaining the smallest positive singular value `λ_j = λ_R`
  (which can occur with `ỹ ≠ 0`, `R = N`, and `S > 0`), the singular terms at `-λ_R^2 / (2 σ_e^2)`
  have zero numerator, so `g` extends continuously from the right to `-λ_R^2 / (2 σ_e^2)` with a
  finite limit `dualResidualGCrit`. If `dualResidualGCrit ≥ 0`, then `g(ν) > 0` on the entire
  interval `(-λ_R^2 / (2 σ_e^2), ∞)`, so `g(ν) = 0` has no root there; instead, the lifted KKT
  optimum occurs on the boundary `ν* = -λ_R^2 / (2 σ_e^2)` with `w_j* > 0` permitted on minimal
  singular modes (`ỹ_j = 0`), yielding distinct antipodal global MLEs rather than the single
  Tikhonov vector `(Hᵀ H + 2 ν* σ_e^2 I_N)⁻¹ Hᵀ y`. (Note also that Proposition `\label{prop2}`
  implicitly assumes `R ≥ 1` so `λ_R` is defined; the `R = 0` case `H = 0` is handled separately.)
- **Counterexample**:
  [`counterexample_prop2_no_root_when_min_mode_zero`](Papers/arxiv_2507_11249/CounterexamplesAndWitnesses.lean) constructs
  `M = 3`, `N = 2`, `H = diag(2, 1)` (`H.rank = 2 = N`, `λ = [2, 1]`),
  `y = [2, 0, 4]ᵀ ≠ 0` (`ỹ = [2, 0, 4]ᵀ ≠ 0`), and `σ_e^2 = σ_ε^2 = 1`, verifying
  `tailNormSq 2 ỹ = 16`, `thresholdS = 5 / 8 > 0`, `dualResidualG ... ν > 0` for every
  `ν > -1 / 2` (so no root exists in `(-1 / 2, 3 / 2]`), and two distinct global MLEs
  `[4 / 3, ±4 / 3]ᵀ`.
- **Repaired formalization**:
  [`existsUnique_root_dualResidualG_Ioc`](Papers/arxiv_2507_11249/KKTCaseNuNonzero.lean) and
  [`grvML_case4b_existsUnique_nu_and_isMLE`](Papers/arxiv_2507_11249/Algorithm.lean) include the sharp active-mode
  hypothesis `∃ j₀, λ j₀ = λ_R ∧ ỹ_{j₀} ≠ 0` (yielding `g(ν) → -∞` at `-λ_R^2 / (2 σ_e^2)^+`),
  while [`isGeneralKKT_boundaryCrit_of_dualResidualGCrit_nonneg`](Papers/arxiv_2507_11249/KKTSolver.lean) and
  [`isMLE_grvMLEstimator`](Papers/arxiv_2507_11249/Algorithm.lean) cover the boundary pole unconditionally.

## 2. Dual multiplier `η_j` when a prefix rotated observation vanishes (`ỹ_j = 0`)

- **Source location**: `main_SP.tex`, Section 3.1, Eq. `\label{etaj0}` (lines 426–429), and
  Section 3.2, Eq. `\label{etaj0wi0}` (lines 556–559).
- **Note**: Assuming only `ỹ ≠ 0` (since a non-degenerate continuous Gaussian
  observation is nonzero almost surely), lines 426–429 and 556–559 deduce `w_{1:R} ≠ 0` and assert
  `η_j = 0` for all `j = 1, 2, ..., R`. However, `ỹ ≠ 0` does not prevent an individual coordinate
  `ỹ_j` (`1 ≤ j ≤ R`) from vanishing. When `ỹ_j = 0` (and `ν ≠ -λ_j^2 / (2 σ_e^2)`), optimality
  forces `w_j = 0`, and KKT stationarity becomes `(1 / 2) λ_j^2 + ν σ_e^2 - η_j = 0`, giving
  `η_j = (1 / 2) λ_j^2 + ν σ_e^2 > 0` whenever `ν ≥ 0` (so `η_j ≠ 0`). The primal formulas for
  `w_j*`, `z*`, `g(ν)`, and `x̃*` remain unaffected because `ỹ_j = 0` zeroes out the corresponding
  terms.
- **Counterexample**:
  [`counterexample_eta_pos_when_prefix_mode_zero`](Papers/arxiv_2507_11249/CounterexamplesAndWitnesses.lean) constructs
  `M = 2`, `N = 2`, `H = diag(1, 0)` (`H.rank = 1 < N = 2`), `y = [0, 4]ᵀ ≠ 0`
  (`ỹ = [0, 4]ᵀ ≠ 0` with `ỹ_0 = 0`), and `σ_e^2 = σ_ε^2 = 1`, proving that
  `(w*, z*) = ([0, 7 / 8]ᵀ, 1 / 8)` is the unique lifted optimum, no `(ν, η)` satisfies
  `IsInteriorKKT`, and every `IsGeneralKKT` multiplier satisfies `ν = 0` and `η_0 = 1 / 2 ≠ 0`.
- **Repaired formalization**:
  [`IsGeneralKKT`](Papers/arxiv_2507_11249/Defs.lean), [`kkt_nu_zero_prefix_mode`](Papers/arxiv_2507_11249/KKTCaseNuZero.lean), and
  [`kkt_nu_nonzero_prefix_mode`](Papers/arxiv_2507_11249/KKTSolver.lean) separate interior modes `ỹ_j ≠ 0` (`w_j > 0`,
  `η_j = 0`) from boundary modes `ỹ_j = 0` (`w_j = 0`, `η_j = (1 / 2) λ_j^2 + ν σ_e^2`).

## 3. Sign of `g(0)` when `ν* > 0` in Subsection 3.2.1 (`main_SP.tex`, line 591)

- **Source location**: `main_SP.tex`, Section 3.2.1, line 591.
- **Note**: Following Proposition `\label{prop2}`, line 591 writes:
  *"According to (\ref{etainu}), it can be concluded that `ν > 0` in this case. This implies that
  `g(0) > 0`. Therefore, the search interval for the optimal value `ν*` can be further narrowed to
  `(0, M / 2]`."* Because `g` is strictly increasing on `[0, ∞)` and `g(ν*) = 0`, a strictly
  positive root `ν* > 0` implies `g(0) < g(ν*) = 0` (i.e., `g(0) < 0`), not `g(0) > 0`. Note that
  the paper itself states the correct sign later at line 651 (*"if `S < 0`, implying `g(0) < 0`,
  the interval can be narrowed to `(0, M / 2]`"*).
- **Disproof & counterexample**:
  [`dualResidualG_zero_neg_of_root_pos`](Papers/arxiv_2507_11249/KKTCaseNuNonzero.lean) proves universally that for any
  `0 ≤ σ_e^2`, `0 < σ_ε^2`, `λ_j > 0`, and `ν* > 0` with `g(ν*) = 0`, necessarily `g(0) < 0`
  (so `¬ (0 < g(0))`), and [`counterexample_line591_g0_neg_when_nu_pos`](Papers/arxiv_2507_11249/CounterexamplesAndWitnesses.lean)
  exhibits a concrete rank-deficient instance (`M = 1`, `N = 2`, `H = [1, 0]`, `y = [2] ≠ 0`,
  `σ_e^2 = σ_ε^2 = 1`) with `ν* ∈ (0, 1 / 2]`, `g(ν*) = 0`, and `g(0) < 0`.
- **Repaired formalization**:
  [`existsUnique_root_dualResidualG_Ioc_zero_half_M`](Papers/arxiv_2507_11249/KKTCaseNuNonzero.lean) and
  [`grvML_case2_existsUnique_nu_and_isMLE`](Papers/arxiv_2507_11249/Algorithm.lean) use the corrected sign `g(0) < 0`
  (matching line 651) to narrow the root interval to `(0, M / 2]`.
