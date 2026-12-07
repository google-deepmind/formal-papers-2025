# Formalization of `arXiv:2509.12613v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of *Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems* by Abhishek Chakraborty and Angelia Nedić (`arXiv:2509.12613v3`, `main.tex`).

## Source & Attribution

- **Title**: *Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems*
- **Author(s)**: Abhishek Chakraborty, Angelia Nedić
- **Copyright**: Copyright © 2026 Abhishek Chakraborty, Angelia Nedić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12613 (`arXiv:2509.12613v3`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Mathematical scope**: All mathematical assumptions, definitions, algorithms (`Algorithm 1`–`3`), lemmas, theorems, worked examples (`Example 1`–`2`), analytical remarks, the set-valued extension (Section 7), and Appendix A from `main.tex` (`arXiv:2509.12613v3`) are formalized strictly inside `namespace Papers.arxiv_2509_12613`, together with:
  - a concrete analytical Section 8 constrained two-player zero-sum matrix game witness ([`ZeroSumGame.lean`](Papers/arxiv_2509_12613/ZeroSumGame.lean)) establishing joint non-vacuity of Assumptions 1–6 and all single-valued Korpelevich/Popov rate bounds on a nontrivial 4D product probability space, and
  - a strictly multi-valued joint non-vacuity witness ([`SetValuedWitness.lean`](Papers/arxiv_2509_12613/SetValuedWitness.lean)) instantiating the Section 7 set-valued Korpelevich and Popov rate theorems.
- **Discrepancies and repairs**: Five statement discrepancies identified in `main.tex` (`arXiv:2509.12613v3`) are documented with compiling standard-Lean-axiom counterexamples in [Formalization Notes](#formalization-notes) ([`Errata.lean`](Papers/arxiv_2509_12613/Errata.lean)). Every discrepancy admits a clean repair preserving the full downstream theory: both the sharpened/repaired theorems and the downstream convergence rate theorems (Sections 4–7) are proved in full.
- **Empirical / numerical artifacts excluded from formal scope**: Wall-clock runtime comparisons (`Table 1`), empirical 5-run plot curves and 1500-point Monte Carlo gap approximation (`Figure 1`), random QR-factorization sampling of test matrices in Section 8, the empirical reformulated P-OpEx baseline (`Algorithm 4` in Appendix B, for which no convergence theorem is stated in the paper), and prose introduction/conclusion text (Sections 1 and 9) are numerical/experimental or expository prose rather than formal theorems and are outside the formalized theorem scope; Section 8 is instead verified analytically on a concrete fixed payoff matrix `A = !![2, 0; 0, 3]` and explicit convex quadratic constraints.

## Module Architecture

| Module | Role |
| :--- | :--- |
| [`Papers/arxiv_2509_12613.lean`](Papers/arxiv_2509_12613/) | Public umbrella exporting all 17 submodules |
| [`Defs.lean`](Papers/arxiv_2509_12613/Defs.lean) | Constraint/feasible sets, convexity & subgradient bounds, gap functions, Polyak step, Algorithms 1–3 |
| [`Sequences.lean`](Papers/arxiv_2509_12613/Sequences.lean) | `lem_seq`, `cappedStep` bounds, telescoping inverse-square sums, Gamma & log schedule integrals |
| [`MeasurabilityBounds.lean`](Papers/arxiv_2509_12613/MeasurabilityBounds.lean) | `feasFilt`, measurability, lower semicontinuity, diameter bounds, Bochner integrability, oracle moments |
| [`InfiniteConstraints.lean`](Papers/arxiv_2509_12613/InfiniteConstraints.lean) | Section 4 Lemma 4 (`lem_inf_const`), Examples 1–2 (`example1_assumption5`, `example2_assumption5`), Appendix A (`not_mfcq_expectationReformulation`) |
| [`FeasibilityUpdates.lean`](Papers/arxiv_2509_12613/FeasibilityUpdates.lean) | Pathwise and conditional contraction (`thm_inf_updates_*`) and geometric distance decay (`lem_inf_geom_*`) |
| [`InfeasibilityGap.lean`](Papers/arxiv_2509_12613/InfeasibilityGap.lean) | Expected gap decomposition, `lem_inf_gap_bd` (i)–(ii), max-capped and log-schedule infeasibility bounds |
| [`KorpelevichCore.lean`](Papers/arxiv_2509_12613/KorpelevichCore.lean) | Projected error sequence (`lem_new_seq`), `lem_Kor1`, `lem_Kor2`, 3-stage filtration & general weighted bound |
| [`Korpelevich.lean`](Papers/arxiv_2509_12613/Korpelevich.lean) | `lem_Kor_normal_avg`, `thm_Kor1_capped`, `thm_Kor1_decay_of_le`, `thm_Kor1_const_*`, `rem_sample_root_growth` |
| [`KorpelevichInvAvg.lean`](Papers/arxiv_2509_12613/KorpelevichInvAvg.lean) | `thm_Kor2_capped`, `thm_Kor2_of_le`, `rem_infeas_conv_inv_avg`, `rem_Kor_parameter_free*` |
| [`PopovCore.lean`](Papers/arxiv_2509_12613/PopovCore.lean) | `popovErr`, `lem_Popov1`, `lem_Popov2_diff`, `lem_Popov2`, Popov 3-stage filtration, L2 orthogonality |
| [`Popov.lean`](Papers/arxiv_2509_12613/Popov.lean) | `thm_Popov`, `popov_infeas_general`, `popov_infeas_root_growth`, `popov_log_schedule_infeas`, `korpelevich_log_schedule_infeas` |
| [`SetValuedCore.lean`](Papers/arxiv_2509_12613/SetValuedCore.lean) | Section 7 set-valued VI setup, `dualGapMV`, `modDualGapMV`, compact-graph attainment, `lem_Kor2_mv`, `lem_Popov2_diff_mv` |
| [`SetValuedKorpelevich.lean`](Papers/arxiv_2509_12613/SetValuedKorpelevich.lean) | Section 7 set-valued infeasibility (`setValued_infeas_part1/2`) and Algorithm 1 rates (`thm_Kor1_mv_*`, `thm_Kor2_mv_*`) |
| [`SetValuedPopov.lean`](Papers/arxiv_2509_12613/SetValuedPopov.lean) | Section 7 set-valued Algorithm 3 rates (`thm_Popov_mv`) and set-valued infeasibility wrappers (`popov_infeas_mv`, `korpelevich_infeas_mv`) |
| [`SetValuedWitness.lean`](Papers/arxiv_2509_12613/SetValuedWitness.lean) | Strictly multi-valued joint non-vacuity witness (`setValued_joint_nonvacuity`) for Section 7 Korpelevich and Popov rates |
| [`Errata.lean`](Papers/arxiv_2509_12613/Errata.lean) | Compiling counterexamples for Notes 1–4 and `1/2 < a < 1` log-schedule convergence proofs (Note 5) |
| [`ZeroSumGame.lean`](Papers/arxiv_2509_12613/ZeroSumGame.lean) | Section 8 zero-sum game, Slater global error bound, `Measure.pi` independence, and `zeroSumGame_joint_nonvacuity` |

## Source-to-Lean Correspondence

| Source item (`main.tex`, `arXiv:2509.12613v3`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Eq. `\eqref{VI_problem}`, Sec. 2 (L337–341) | `constraintSet`, `feasibleSet`, `GameTheory.IsVariationalInequalitySol`, `GameTheory.isVariationalInequalitySol_iff_minty` | Reuses canonical `GameTheory` VI definitions |
| Assumptions 1–4 (`asum_closed_set`, `asum_bounded_Y`, `asum_map_growth`, `asum_monotone`, L346–388) | Explicit hypotheses + `continuous_of_convexOn_univ`, `hilbertSubdiff_nonempty_of_continuous`, `exists_uniform_subgrad_bound_of_finite`, `GameTheory.IsMonotoneOperatorOn` | Uniform `M_g` (`\eqref{subgrad_norm_bd}`) proved for finite `α` and assumed for infinite `α` per Assumption 2 (L360) |
| Lemma 1 `\label{lem_seq}` (L399–423) | `sum_invSqrt_ge`, `sum_invSqrt_sq_le`, `sum_sqrt_ge`, `lem_seq` | Full diminishing step-size summation bounds |
| Algorithm 1 (`algo_Kor_method`, L443–455) & `\eqref{errors}` (L463) | `korpelevichU`, `korpelevichV`, `korpelevichX`, `korErr₁`, `korErr₂` | Pathwise extragradient + feasibility updates |
| Lemma 2 `\label{lem_Kor1}` (L471–479) | `lem_Kor1` | Exact one-step pathwise bound (`w₁, w₂, w₃ > 0`) |
| Lemma 3 `\label{lemma:basiter}` (L530–538) | `polyakFeasStep`, `polyak_feas_one_step` | One-step Polyak feasibility decrease |
| Algorithm 2 (`algo_proj_steps`, L551–569) | `feasDirection`, `feasStep`, `feasIter` | Guarded fallback `d₀ ≠ 0` when `g_a^+(z) = 0` |
| Assumption 5 (`asum-regularmod`, L583–586), `\eqref{sigma_algebra}` (L647–650), `\eqref{quantity-q}` (L653–655) | Explicit regularity `hc_reg`, `korFiltU`/`korFiltMid`/`korFiltV`, `popovFiltX`/`popovFiltU`/`popovFiltV` | Repaired 3-stage filtrations (see Note 1) |
| Lemma 4 `\label{lem_inf_const}` (L596–615) | `supPosConstraint`, `lem_inf_const`, `lem_inf_const_rv` | Infinite-constraint verification of Assumption 5 with `c = γbar² / (p₀ ρ²)` |
| Examples 1 & 2 (L619–623) | `example1_assumption5`, `example2_assumption5` | Uncountable (`c = 8/9`) and countable (`c = 16/27`) infinite-constraint witnesses |
| Theorem 1 `\label{thm_inf_updates}` (L659–671) | `feasIter_norm_sq_le`, `thm_inf_updates_pathwise`, `thm_inf_updates_condExp_sum`, `thm_inf_updates_condExp_norm` | Pathwise and conditional expectation contraction |
| Lemma 5 `\label{lem_inf_geom}` (L738–746) | `lem_inf_geom_sq`, `lem_inf_geom_dist`, `integral_infDist_sq_le`, `integral_infDist_le` | Conditional & unconditional geometric decay |
| Lemma 6 `\label{lem_new_seq}` (L775–785) | `projErrSeq`, `lem_new_seq` | Auxiliary projected error sequence `h_k ∈ S` |
| Lemma 7 `\label{lem_Kor2}` (L796–803) | `lem_Kor2`, `lem_Kor2_unbounded` | Combined Korpelevich + feasibility one-step bound |
| Eq. `\eqref{bounded_map_eq}` (L845) & Assumption 6 (`asum_stoc_error`, L875–880) | `boundedOpConst`, `norm_le_boundedOpConst`, unbiasedness & variance hypotheses | Reuses `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep` |
| Gap functions `\eqref{dg_gap}`, `\eqref{mod_dual_gp}`, `\eqref{avg_pt}`, `\eqref{inf_rel}` (L901–924) | `dualGap`, `modDualGap`, `weightedAvg`, `projectedWeightedAvg`, `infeasTerm`, `infeasTermPaper`, `integral_modDualGap_le_add_infeasTerm` | Repaired `infeasTerm` puts `|·|` inside `sSup` (see Note 2) |
| Lemma 8 `\label{lem_inf_gap_bd}` (L928–939) & max schedule (L972–975) | `lem_inf_gap_bd_part1`, `lem_inf_gap_bd_part2`, `infeasTerm_max_schedule_le` | Gamma-integral bound and `min` max-schedule bound |
| Lemma 9 `\label{lem_Kor_normal_avg}` (L1001–1007) | `lem_Kor_normal_avg` | Expected modified dual-gap inequality (`γ_k = α_k`) |
| Theorem 2 `\label{thm_Kor1}` (L1053–1062) | `thm_Kor1_capped`, `thm_Kor1_decay_of_le`, `thm_Kor1_const_capped`, `thm_Kor1_const_of_le` | General capped bounds + literal bounds under `hα_le` (Note 3) |
| Remark `\label{rem_sample_root_growth}` (L1077–1090) | `rem_sample_root_growth_general`, `rem_sample_root_growth_weighted`, `rem_sample_root_growth` | Arbitrary and `⌈k^(1/r)⌉` infeasibility bounds |
| Theorem 3 `\label{thm_Kor2}` (L1110–1116) | `thm_Kor2_capped`, `thm_Kor2_of_le` | Inverse step-size weighting (`γ_k = α_k⁻¹`), `O(1/√T)` |
| Remark `\label{rem_infeas_conv_inv_avg}` (L1170–1176) | `rem_infeas_conv_inv_avg_general`, `rem_infeas_conv_inv_avg` | `O(1/T)` infeasibility under `γ_k = α_k⁻¹` |
| Remark `\label{rem_Kor_parameter_free}` (L1179–1181) | `rem_Kor_parameter_free`, `rem_Kor_parameter_free_infeas` | Uncapped diminishing step sizes (`αbar > 0`) |
| Algorithm 3 (`algo_Popov_method`, L1198–1210), `\eqref{error_Popov}` (L1221) | `popovU`, `popovV`, `popovX`, `popovErr` | Single-evaluation Popov + feasibility updates |
| Lemma 10 `\label{lem_Popov1}` (L1233–1241) | `lem_Popov1` | Pathwise one-step Popov bound |
| Lemma 11 `\label{lem_Popov2}` (L1297–1329) | `lem_Popov2_diff`, `lem_Popov2` | Sharp coefficient `5` on `‖b̄_{k+1}‖^2` and cross-term preserving `lem_Popov2_diff` (Note 4) |
| Theorem 4 `\label{thm_Popov}` (L1335–1352) | `popov_expectation_normal_avg`, `popov_expectation_inv_avg`, `thm_Popov` | All three rate regimes (`γ_k = α_k`, constant uniform, `γ_k = α_k⁻¹`) |
| Popov infeasibility bounds (L1371–1379) | `popov_infeas_general`, `popov_infeas_root_growth` | Arbitrary and `⌈k^(1/r)⌉` bounds for Algorithm 3 |
| Logarithmic sample-size remark (L1381–1393) | `popov_log_schedule_infeas`, `korpelevich_log_schedule_infeas`, `erratum_log_schedule_infeas_converges_*` | Piecewise bounds (`a > 1`, `a < 1`, `a = 1`) and `1/2 < a < 1` convergence (Note 5) |
| Section 7 Set-valued Mappings (`sec:multi_valued_F`, L1405–1473) | `IsSetValuedVISol`, `IsSetValuedMintySol`, `IsSetValuedMonotoneOn`, `IsSetValuedGrowthOn`, `boundedSetValuedOpConst`, `dualGapMV`, `modDualGapMV`, `exists_eq_dualGapMV_of_isCompact_graph`, `integral_modDualGapMV_le_add_mul_norm`, `lem_Kor2_mv`, `lem_Popov2_diff_mv`, `setValued_infeas_part1/2`, `thm_Kor1_mv_*`, `thm_Kor2_mv_*`, `thm_Popov_mv`, `setValued_joint_nonvacuity` | Full set-valued extension of `thm_Kor1`, `thm_Kor2`, `thm_Popov` + strictly multi-valued witness |
| Section 8 Zero-sum game (`sec:simulation`, L1480–1600) | `boxSet4`, `quadFun`, `slater_infDist_sq_le_of_convex`, `gameOp`, `gameStochOp`, `gameMeasure`, `zeroSumGame_joint_nonvacuity` | Concrete 4D non-vacuity witness for Assumptions 1–6 and all main theorems |
| Appendix A (`app_flaw`, L1639–1664) | `expectationReformulation`, `expectationReformulation_nonneg`, `not_exists_strict_slater_expectationReformulation`, `zero_mem_hilbertSubdiff_expectationReformulation`, `not_mfcq_expectationReformulation` | Absence of strict Slater point, `0 ∈ ∂ψ̄(x^*)`, and failure of `\eqref{MFCQ}` |

## Canonical Library Reuse

- Real Hilbert spaces and Euclidean 4D/2D strategy spaces: `[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]` and `EuclideanSpace ℝ (Fin 4)` (`Mathlib.Analysis.InnerProductSpace.PiL2`).
- Metric projection, subdifferentials, and variational inequality solutions: `Optimization.metricProj` (`PaperLib.Optimization.TrustRegion.ProjectedGradient`), `Optimization.hilbertSubdiff` (`PaperLib.Optimization.FirstOrder.BregmanIteration`), and `GameTheory.IsVariationalInequalitySol`, `GameTheory.IsMonotoneOperatorOn`, `GameTheory.isVariationalInequalitySol_iff_minty` (`PaperLib.Optimization.GameTheory.VariationalInequality`).
- Probability and conditional expectations: `MeasureTheory.condExp`, `ConvexOn.map_condExp_le_univ`, `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep` (`TauCeti.Probability.Independence.CondExp`), `MeasureTheory.Measure.pi`, `ProbabilityTheory.gaussianReal`, and `ProbabilityTheory.iIndepFun_pi`.
- Special functions: `Real.Gamma`, `Real.Gamma_eq_integral`, and `Real.Gamma_add_one` (`Mathlib.Analysis.SpecialFunctions.Gamma.Basic`, `Mathlib.MeasureTheory.Integral.Gamma`).

## Formalization Notes

All five items below refer to compiled claims in `main.tex` (`arXiv:2509.12613v3`). Each item is backed by a compiling `sorry`-free theorem in `Papers/arxiv_2509_12613/Errata.lean` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and in every case the discrepancy is repaired so that all downstream convergence theorems in Sections 4–7 hold in full.

---

### 1. Filtrations and First-Step Measurability for Algorithms 1 and 3

- **Source location**: Section 4 (`main.tex` lines 647–650, `\eqref{sigma_algebra}`) and Section 6 (`main.tex` lines 1215–1218, specifically line 1217).
- **Discrepancy**:
  1. In Section 4 (`\eqref{sigma_algebra}`), setting `ℱ₀ = σ(x₀)` and `ℱ_k = σ(ℱ₀, {ω_t^i : 1 ≤ t ≤ k}, {ξ_t¹, ξ_t² : 1 ≤ t ≤ k+1})` leaves `v₁ = Π_Y[x₀ - α₀ Fhat(u₁, ξ₁²)]` depending on `(ξ₁¹, ξ₁²)`, so `v₁` is not `ℱ₀`-measurable—even though Theorem `\label{thm_inf_updates}` conditions on `ℱ_{k-1}` at `k = 1` with `v₁` treated as `ℱ₀`-measurable and `ω₁^i` independent of `ℱ₀` and preceding `ω₁^j`.
  2. In Section 6 (`main.tex` lines 1215–1218, line 1217), setting `ℱ₀ = σ(x₀)` and `ℱ_k = σ(ℱ₀, {ω_t^i : 1 ≤ t ≤ k}, {ξ_t : 1 ≤ t ≤ k+1})` omits `ξ₀` from every `ℱ_k`. Because Algorithm 3 defines `u₁ = Π_Y[x₀ - α₀ Fhat(u₀, ξ₀)]` with `u₀ = x₀`, the iterates `u₁`, `v₁`, and `x₁` depend on `ξ₀` and fail to be measurable with respect to this literal filtration at any index `k`.
- **Disproof theorems**: `Papers.arxiv_2509_12613.erratum_korpelevich_not_F0_measurable` and `Papers.arxiv_2509_12613.erratum_popov_litFilt_not_measurable` (`Errata.lean`, using `popovLitFilt`) exhibit concrete two-point probability spaces satisfying all standing independence and oracle hypotheses where `v₁` (Korpelevich) fails `m₀`-measurability and `u₁, v₁, x₁` (Popov) fail `popovLitFilt m₀ ξ ω Nseq k`-measurability for all `k`.
- **Formalization repair**: `KorpelevichCore.lean` and `PopovCore.lean` formalize the exact three-stage filtrations (`korFiltU`, `korFiltMid`, `korFiltV` and `popovFiltX`, `popovFiltU`, `popovFiltV`), where `ξ_k¹` / `ξ_k²` (and `ξ₀`, `ξ_k` for Popov) are adjoined prior to `v_k` and before the inner feasibility loop `feasFilt`. All conditional expectations and downstream theorems hold cleanly under these filtrations, and `game_korFilt_indep` / `game_popovFilt_indep` (`ZeroSumGame.lean`) verify all independence hypotheses on the Section 8 product space.

---

### 2. Placement of the Absolute Value in the Infeasibility Violation Term

- **Source location**: Section 5 (`main.tex` lines 920–924, `\eqref{inf_rel}`; Cauchy–Schwarz bound at line 945, `\eqref{terminfes_error}`).
- **Discrepancy**: Relation `\eqref{inf_rel}` defines `V(x̂_k) = |max_{x ∈ S} ⟨F(x), x̂_k - x̃_k⟩|` (with the absolute value outside the supremum, formalized as `infeasTermPaper`) and claims `𝔼[Ĝ(x̂_k)] ≤ 𝔼[G(x̃_k)] + 𝔼[V(x̂_k)]`. Because `max_{x ∈ S} ⟨F(x), x̂_k - x̃_k⟩` can equal `0` (or be negative) even while `max_{x ∈ S} ⟨F(x), x̂_k - x⟩` is negative with larger magnitude, the triangle inequality for `Ĝ(x̂_k) = |sup_{x ∈ S} ⟨F(x), x̂_k - x⟩|` requires bounding `|⟨F(x), x̂_k - x̃_k⟩|` uniformly over `x ∈ S`.
- **Disproof theorem**: `Papers.arxiv_2509_12613.erratum_infeasTermPaper_refuted` (`Errata.lean`) sets `H = EuclideanSpace ℝ (Fin 2)`, `Y = [-1, 1] × [0, 1]`, `g _ z = -z 0` (so `S = [0, 1] × [0, 1]`), `F(z) = (1 - z₁, z₀ + 1)`, and `x̂ = (-1, 0)`, yielding `x̃ = (0, 0)`, `dualGap S F x̃ = 0`, `infeasTermPaper S F x̂ x̃ = 0`, and `modDualGap S F x̂ = 1`.
- **Formalization repair**: `Defs.lean` defines `infeasTerm S F xHat xTil = sSup { r | ∃ x ∈ S, r = |⟪F x, xHat - xTil⟫| }` with the absolute value inside the supremum. With `infeasTerm`, both the gap decomposition `modDualGap_le_dualGap_add_infeasTerm` (`integral_modDualGap_le_add_infeasTerm`) and the Cauchy–Schwarz bound `infeasTerm ≤ B * ‖x̂_k - x̃_k‖` (used in `lem_inf_gap_bd` at `main.tex` line 945) hold without exception, preserving all downstream bounds and rates. (In Section 7, `main.tex` lines 1455–1461 directly use `B_mv * 𝔼[‖x̂_k - x̃_k‖]`, which avoids this issue and is proved directly as `integral_modDualGapMV_le_add_mul_norm` in `SetValuedCore.lean`.)

---

### 3. Step-Size Threshold Condition in Theorems `thm_Kor1` and `thm_Kor2`

- **Source location**: Section 5.1 (`main.tex` lines 1053–1062, constant step at line 1060) and Section 5.2 (`main.tex` lines 1110–1116).
- **Discrepancy**: In Theorems `\label{thm_Kor1}` and `\label{thm_Kor2}`, the step sizes are capped at `c_step = √(1 - w₄) / (√2 L)`:
  - `α_k = min(αbar / √(k+1), c_step)` (diminishing), or
  - `α_k = min(αbar / √T, c_step)` (constant).
  For arbitrary `αbar > 0` without a threshold assumption (`αbar ≤ √(1 - w₄) / L` for diminishing steps, or `αbar / √T ≤ c_step` for constant steps), the cap `c_step` can be active at all steps up to `T`, making `∑ α_k` strictly smaller than `αbar √T / √2`, `α_T⁻¹` larger than `√(T+1) / αbar`, and `∑ α_k⁻¹` larger than the uncapped `1/αbar` estimate. Consequently, all three uncapped rate inequalities as literally written in `thm_Kor1` and `thm_Kor2` can fail when `αbar` exceeds the threshold. (Separately, in the constant-step inequality of `thm_Kor1` at line 1060, Lemma `lem_Kor_normal_avg` yields a sharp factor `1 / 2` on the second term, which trivially implies the paper's stated coefficient `1`.)
- **Disproof theorem**: `Papers.arxiv_2509_12613.erratum_thm_Kor1_Kor2_uncapped_refuted` (`Errata.lean`) sets `H = ℝ`, `Y = [0, 1]`, `F = 1`, `L = 1/100`, `w₄ = 1 - 10⁻¹⁶`, `αbar = 2/5`, `T = 100`, satisfying every hypothesis of `thm_Kor1` and `thm_Kor2` other than the step-size threshold; all three left-hand expectations exceed `99 / 100` while all three uncapped right-hand bounds are strictly `< 4 / 5`.
- **Formalization repair**: `Korpelevich.lean`, `KorpelevichInvAvg.lean`, and `SetValuedKorpelevich.lean` prove both:
  1. general bounds valid for every `αbar > 0` (`thm_Kor1_capped`, `thm_Kor1_const_capped`, `thm_Kor2_capped`, and their `*_mv_capped` set-valued counterparts), and
  2. the exact paper bounds under the explicit threshold hypotheses `αbar ≤ √(1 - w₄) / L` or `αbar / √T ≤ √(1 - w₄) / (√2 L)` (`thm_Kor1_decay_of_le`, `thm_Kor1_const_of_le`, `thm_Kor2_of_le`, and their `*_mv_*_of_le` set-valued counterparts).

---

### 4. Variance Coefficient in Lemma `lem_Popov2`

- **Source location**: Section 6 (`main.tex` lines 1297–1329, statement line 1302, proof lines 1323–1328).
- **Discrepancy**: At lines 1323–1326, Lemma `lem_Popov1` with `w₁ = w₂ = 1/2` and `w₄ = 1` yields coefficient `4` on `(‖b̄_{k+1}‖² + ‖b̄_k‖²) α_k²`, leaving `2 α_k ⟨b̄_{k+1}, u_{k+1} - x⟩`. Invoking Lemma `lem_new_seq` at line 1328 via `2 α_k ⟨b̄_{k+1}, h_k - x⟩ ≤ ‖h_k - x‖² - ‖h_{k+1} - x‖² + α_k² ‖b̄_{k+1}‖²` adds an extra `α_k² ‖b̄_{k+1}‖²`, yielding sharp pathwise coefficient `5` on `‖b̄_{k+1}‖²` (and `4` on `‖b̄_k‖²`) rather than `4`.
- **Disproof theorem**: `Papers.arxiv_2509_12613.erratum_lem_Popov2_coeff_four_refuted` (`Errata.lean`) exhibits a 2D closed-disk instance satisfying every hypothesis of `lem_Popov2` and `h₀ ∈ S`, where the literal inequality with coefficient `4` fails with `rhsFour - lhs = -2625551 / 1225000000000 < 0` while the repaired inequality `rhsFive` holds.
- **Formalization repair**: `PopovCore.lean` proves `lem_Popov2` with `5 ‖b̄_{k+1}‖² + 4 ‖b̄_k‖²`. Furthermore, keeping `b̄_{k+1} - b̄_k` unsplit in `lem_Popov2_diff` (`lem_Popov2_diff_mv` in `SetValuedCore.lean`) (`2 ‖b̄_{k+1} - b̄_k‖² + ‖b̄_{k+1}‖²`) and taking expectations using zero-mean orthogonality `𝔼[⟨b̄_{k+1}, b̄_k⟩] = 0` (`popov_expectation_weighted`, `popov_expectation_weighted_mv`) yields total variance bound `5 σ² ≤ 8 σ²`, so both `thm_Popov` and `thm_Popov_mv` hold verbatim with the paper's `8 σ²` constant.

---

### 5. Logarithmic-Schedule Infeasibility Convergence When `1 / 2 < a < 1`

- **Source location**: Section 6 Remark (`main.tex` lines 1381–1393, specifically line 1392).
- **Discrepancy**: For `N_k = ⌈log_m(k+1)⌉` (`m > 1`) and `a = ln(1/(1-q)) / (2 ln m)`, the bound derived in the remark for step-size-weighted averaging `γ_k = α_k = αbar / √(k+1)` when `a < 1` is of order `O(T^{1/2 - a})` (since `max_t α_t / ∑ α_t = O(1/√T)` and `∑ (1-q)^{N_t / 2} = O(T^{1 - a})`). The remark states at line 1392 that *"the infeasibility term may fail to converge when `1/2 < a < 1`"*. In fact, whenever `1/2 < a < 1`, the exponent `1/2 - a` is strictly negative, so the expected infeasibility term necessarily converges to `0` at rate `O(T^{1/2 - a})` for both the modified Popov and modified Korpelevich methods.
- **Formalized proofs**: `Papers.arxiv_2509_12613.erratum_log_schedule_infeas_converges_popov` and `Papers.arxiv_2509_12613.erratum_log_schedule_infeas_converges_korpelevich` (`Errata.lean`), building on the full piecewise bounds `popov_log_schedule_infeas` and `korpelevich_log_schedule_infeas` (`Popov.lean`), prove `Filter.Tendsto ... Filter.atTop (nhds 0)` whenever `1 / 2 < a < 1`.
