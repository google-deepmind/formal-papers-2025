# The Iterates of FISTA Converge Even Under Inexact Computations and Stochastic Gradients (`arXiv:2511.12665v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Saverio Salzo, *"The iterates of FISTA converge even under inexact computations and stochastic gradients"* (`arXiv:2511.12665v4`, compiled source `Iterates_of_Inexact_FISTA_v4.tex`, 2026-10-23), built on `Mathlib`, `TauCeti`, and `PaperLib` inside `namespace Papers.arxiv_2511_12665`.

## Formalization Notes

The notes below record one minor index-boundary discrepancy identified while formalizing Saverio Salzo, *"The iterates of FISTA converge even under inexact computations and stochastic gradients"* (`arXiv:2511.12665v4`, compiled source `Iterates_of_Inexact_FISTA_v4.tex`, 2026-10-23).

---

### 1. Eq. (3.55) in Remark 3.16 (lines 1712–1717 of `arXiv:2511.12665v4`): `k = 0` Evaluation of the Polynomial-Logarithmic Stepsize

- **Source statement** (`arXiv:2511.12665v4`, `Iterates_of_Inexact_FISTA_v4.tex`, lines 1712–1717; with `\mathbb{N}` including `0` per Section 1.3, line 335): In Remark 3.16 (Eq. (3.55)), the polynomial-logarithmic stepsize schedule is written for `k \in \mathbb{N}` as
  $$\gamma_k = \frac{\gamma}{k^q (1 + \log k)^r}, \qquad q > 0,\ r \ge 0.$$
- **Note**: At `k = 0`, `0^q = 0` for every `q > 0`, so the denominator `k^q (1 + \log k)^r` vanishes and the displayed fraction is undefined at `k = 0` (whereas Algorithm 1.5, line 532, requires `\gamma_0 > 0`).
- **Formalized counterexample**: Proved in `polylog_denom_zero_at_zero` (`Papers/arxiv_2511_12665/Witnesses.lean`), showing `((0 : ℕ) : ℝ) ^ q * (1 + Real.log ((0 : ℕ) : ℝ)) ^ r = 0` for every `q > 0` and `r : ℝ`.
- **Formalization resolution**: In `stochFISTA_polylog_cond_iff`, `stochFISTA_polylog_rate`, `stochFISTA_polylog_optimal_rate`, and `stochFISTA_polylog_critical_half_rate` (`Papers/arxiv_2511_12665/StochasticLogRates.lean`), the displayed stepsize formula is imposed for `1 \le k`, while `0 < \gamma_0` and antitonicity `\gamma_{k+1} \le \gamma_k` are provided by `IsInexactStochFISTA` (matching the remark's `k \ge 1` summation formulas in lines 1732–1752).

## Source & Attribution

- **Title**: *The iterates of FISTA converge even under inexact computations and stochastic gradients*
- **Author(s)**: Saverio Salzo
- **Copyright**: Copyright © 2026 Saverio Salzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12665 (`arXiv:2511.12665v4`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2511.12665v4`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete coverage**: All formalizable definitions, propositions, lemmas, theorems, corollaries, and analytical remarks from Sections 1–3 and Appendix A of `Iterates_of_Inexact_FISTA_v4.tex` (`arXiv:2511.12665v4`) are formalized without `sorry`.
- **Minor source note**: One `k = 0` denominator edge case in the polynomial-logarithmic stepsize display (Eq. (3.55) in Remark 3.16) is documented with a formalized counterexample (`polylog_denom_zero_at_zero`) in `## Formalization Notes`.

## Source Correspondence

| Source Reference (`Iterates_of_Inexact_FISTA_v4.tex`, `arXiv:2511.12665v4`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Problem (1.1) & Assumption 1 | `optSet`, `optVal`, `IsCompositeAssump` | `Defs.lean` |
| Definition 1.1 (`≃_δ prox`) & Proposition 1.2 | `IsInexactProx`, `inexactProx_scaled_norm_sub_le`, `exists_inexactProx_scaled_epsSubdiff`, `inexactProx_scaled_properties` | `Defs.lean` |
| Algorithm 1.3 (Eq. (1.2)) & `G_γ` | `IsInexactFISTA`, `exactGradMap` | `Defs.lean` |
| Assumption 2 & `Ĝ_γ`, `Ĝ^δ_γ` | `stochGradMap`, `inexactStochGradMap`, `IsStochOracleBase`, `IsStochOracleAssump` | `StochasticDefs.lean` |
| Remark 1.4 (items (i)–(v)) | `IsStochOracleBase.integrable_sq_stochGradMap`, `sampleLoss_interpolation_of_zero_sigma`, `isStochOracleAssump_vi_singleton_zero`, `isStochOracleAssump_vi_iff_of_pos_mem`, `isStochOracleAssump_zero_reg_iff`, `isStochOracleAssump_of_variance_growth` | `StochasticOracle.lean` |
| Natural filtration `ℱ_k` & Algorithm 1.5 (Eq. (1.7)) | `naturalHistFiltration`, `indep_zeta_naturalHistFiltration`, `stochFistaState`, `stochFistaX`, `stochFistaY`, `IsInexactStochFISTA`, `isInexactStochFISTA_stochFista` | `StochasticDefs.lean` |
| Fact 2.1 & Remark 2.2 | `tendsto_of_succ_sub_le` | `BasicFacts.lean` |
| Fact 2.3 | `discrete_bihari_lasalle` | `BasicFacts.lean` |
| Fact 2.4 & Remark 2.5 | `opial_weak_converge`, `opial_weak_converge_of_inner_tendsto` | `BasicFacts.lean` |
| Fact 2.6 | `tendsto_of_add_mul_sub` | `BasicFacts.lean` |
| Fact 2.7 | `robbins_siegmund_ae_tendsto` | `BasicFacts.lean` |
| Section 3.1 `φ` analysis, Proposition 3.1 & Remark 3.2 (items (i)–(iii)) | `varphi`, `half_lt_varphi_sub`, `varphi_sub_strictAntiOn`, `tendsto_varphi_sub_atTop`, `isNesterovWeightSeq_iff_varphi`, `isNesterovWeightSeq_succ_le_add_one`, `isNesterovWeightSeq_le_add_one`, `isNesterovWeightSeq_and_monotone_iff`, `beta_momentum_bounds`, `nesterovWeight_sandwich_of_step`, `isNesterovWeightSeq_rpow`, `nesterovWeight_bounds`, `rpow_param_bounds`, `monotone_isNesterovWeightSeq_trichotomy` | `ParametersAndPrep.lean` |
| Lemma 3.3 | `inexactProxGrad_descent_ineq`, `inexactProxGrad_ereal_descent_ineq` | `ParametersAndPrep.lean` |
| Lemma 3.4 | `recurrence_sqrt_bound`, `recurrence_sqrt_tendsto` | `ParametersAndPrep.lean` |
| Lemma 3.5 | `stoch_opial_ae_inner_tendsto`, `stoch_opial_ae_weak_tendsto` | `StochasticOpial.lean` |
| **Theorem 3.6** | `inexactFISTA_rate`, `inexactFISTA_converge` | `DeterministicFISTA.lean` |
| Remark 3.7 | `inexactFISTA_rpow_decay`, `inexactFISTA_zero_alpha_eq_proxGrad`, `inexactFISTA_converge_of_step_sandwich` | `DeterministicRemarks.lean` |
| Remark 3.8 (critical `α = 1` regime) | `inexactFISTA_critical_rate` | `DeterministicRemarks.lean` |
| Remark 3.9 (Villa–Salzo `e_k = 0` regime) | `inexactFISTA_epsSubdiff_converge`, `inexactFISTA_epsSubdiff_rpow_decay` | `DeterministicRemarks.lean` |
| Remark 3.10 | `aujolDossal_isNesterovWeightSeq`, `inexactFISTA_aujolDossal_converge` | `DeterministicRemarks.lean` |
| Remark 3.11 (Appendix A) | `inexactFISTA_relative_error_converge` | `DeterministicRemarks.lean` |
| Lemma 3.12 | `stochGradMap_inner_err_sandwich`, `stochGradMap_sq_integral_le_of_mem_optSet`, `inexactStochGradMap_inner_err_bound` | `StochasticOracle.lean` |
| **Theorem 3.13** (rate and iterate convergence) | `stochEnergy_condExp_and_int`, `stochFISTA_rate`, `stochFISTA_converge` | `StochasticKernel.lean`, `StochasticFISTA.lean` |
| Remark 3.14 (`σ = 0` interpolation regime) | `stochFISTA_interpolation_rate`, `stochFISTA_interpolation_converge`, `stochFISTA_interpolation_exact_prox` | `StochasticRates.lean` |
| **Corollary 3.15** | `isStochOracleAssump_of_uniform_variance`, `stochFISTA_bounded_variance` | `StochasticRates.lean` |
| Remark 3.16 (including Eq. (3.55), polynomial-logarithmic schedules) | `stochFISTA_polylog_cond_iff`, `stochFISTA_polylog_rate`, `stochFISTA_polylog_optimal_rate`, `sum_inv_mul_one_add_log_rpow_le`, `stochFISTA_polylog_critical_half_rate` | `StochasticLogRates.lean` |
| Non-vacuity witnesses & sharp counterexamples | `l2Seq_not_finiteDimensional`, `isCompositeAssump_l2Seq`, `witness_deterministic_fista`, `witness_stochastic_fista_polylog`, `chambolleDossalWeight_one_not_nesterov`, `polylog_denom_zero_at_zero` | `Witnesses.lean` |
