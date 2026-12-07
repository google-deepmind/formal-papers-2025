# Formalization of `arXiv:2512.15296v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title:** Explicit Solution to a government debt reduction problem: a stochastic control approach
- **Authors:** Claudia Ceci, Luca Semerari
- **Source:** [https://arxiv.org/abs/2512.15296](https://arxiv.org/abs/2512.15296) (`arXiv:2512.15296v1`)
- **Lean root module:** [`Papers/arxiv_2512_15296.lean`](Papers/arxiv_2512_15296/) (`Papers.arxiv_2512_15296`)

## Overview and Scope

This Lean 4 package formalizes the stochastic control model, value function properties, Hamilton–Jacobi–Bellman (HJB) verification theorem, explicit supercritical and subcritical value functions, and Zvonkin-transformation strong existence of the threshold feedback policy from Claudia Ceci and Luca Semerari (`arXiv:2512.15296v1`), while formally refuting Proposition 2.7(iv) (`main.tex:388–391`) on canonical Wiener space (`Papers.arxiv_2512_15296.not_valueFunction_convexOn_of_brownian`, `Papers.arxiv_2512_15296.not_valueFunction_convexOn_counterexample`).

Every sound definition, assumption, lemma, proposition, and theorem in Sections 2–3 and Appendix A is formalized and verified under standard Lean axioms with zero megatheorem axioms. Specifically, the minor coefficient typo in Lemma 3.4 / Eq. (3.19) (`main.tex:710`) is recorded with a concrete counterexample (`printed_particularCoeff_fails_ode`) and repaired throughout all downstream proofs, and Proposition 2.7(iv) (convexity of the value function `v(x)` for general convex running cost `h`) is disproved under all standing hypotheses. Proposition 3.6 does not depend on Proposition 2.7(iv) because strict monotonicity of `x ↦ x V'(x)` is established directly from the closed-form solution (`subcritical_switch_strictMonoOn`), so zero downstream theorems are omitted.

## Module Structure

- `Model.lean`: Admissible fiscal policies (`IsAdmissiblePolicy`), bounded GDP growth rate (`IsBoundedGrowthRate`), explicit controlled debt-to-GDP process (`debtRatio`), critical discount threshold (`growthRateUpperBound`), uncontrolled explosion (`uncontrolled_debtRatio_expectation_tendsto_atTop`), and pathwise / `m`-th moment bounds (`debtRatio_rpow_ge`, `debtRatio_rpow_le`, `integral_debtRatio_rpow_le`).
- `ValueFunction.lean`: Polynomial cost growth (`HasPolynomialCostBound`), discounted objective functional (`costFunctional`), value function (`valueFunction`), finiteness and integrability (`integrable_discounted_cost`, `abs_costFunctional_le`), structural properties of Proposition 2.7(i)–(iii) (`valueFunction_ge_neg_div`, `liminf_valueFunction_nhdsGT_zero_ge`, `tendsto_valueFunction_nhdsGT_zero_ge`, `exists_tendsto_valueFunction_nhdsGT_zero_ge`, `valueFunction_le_poly`, `valueFunction_monotoneOn`), and fixed-control convexity Eq. (2.17) (`costFunctional_separable_convexOn`).
- `ConvexityCounterexample.lean`: Explicit Wiener-space counterexample refuting Proposition 2.7(iv) under all standing assumptions (`not_valueFunction_convexOn_of_brownian`, `not_valueFunction_convexOn_counterexample`).
- `LinearODE.lean`: Linear GDP growth rate (`linearGdpGrowth`), Euler–Cauchy characteristic roots (`charRootNeg`, `charRootPos`), repaired particular coefficient (`particularCoeff`), ODE solutions (`particularSol`, `generalHjbSol`), Lemma 3.2 (`particularSol_solves_ode`), repaired Lemma 3.4 (`generalHjbSol_solves_ode`), counterexample to the printed denominator (`printed_particularCoeff_fails_ode`), and Lemma 3.5 (`subcritical_roots_properties`).
- `ItoRepresentation.lean`: Markov generator (`markovGenerator`), `nnvolume`/Lebesgue integration bridges, and Itô process representations of `log(X_t^{u, x})`, `X_t^{u, x}`, and `w(X_t^{u, x})` (`isItoProcess_log_debtRatio`, `isItoProcess_debtRatio`, `isItoProcess_comp_debtRatio`).
- `StoppedIdentity.lean`: Integration by parts (`exp_neg_mul_integral_ibp`), running-maximum moment envelopes (`integrable_iSup_exponentialMartingale`, `debtRatio_rpow_le_runningMax`, `abs_w_debtRatio_le_runningMax`), simultaneous localization (`exists_simultaneous_localization`), and finite-horizon stopped expectation identity (`finite_horizon_stopped_identity`).
- `Verification.lean`: Theorem 3.1 HJB Verification Theorem (`verification_le_costFunctional_of_single`, `verification_lower_bound_of_admissible`, `verification_le_valueFunction`, `verification_eq_costFunctional_of_admissible`, `verification_eq_valueFunction_of_feedback`).
- `SupercriticalSolution.lean`: Supercritical (`α > 1`) explicit value function (`supercriticalValue`), HJB verification (`supercriticalValue_solves_hjb`), Proposition 3.3 (`supercritical_valueFunction_eq`), and zero-cost specialization (`supercritical_valueFunction_eq_zero_cost`).
- `SubcriticalThreshold.lean`: Subcritical (`0 < α < 1`) threshold (`subcriticalThreshold`), smooth-pasting coefficients (`subcriticalCoeff₁`, `subcriticalCoeff₂`), left/right branches, candidate value function (`subcriticalValue`), threshold feedback rule (`subcriticalFeedback`), threshold positivity (`subcriticalThreshold_pos`), and coefficient negativity (`subcriticalCoeffs_neg`).
- `SubcriticalRegularity.lean`: Order-2 smooth pasting (`subcritical_smooth_pasting`), `C^2((0, ∞))` regularity (`contDiffOn_subcriticalValue`), and polynomial growth bound (`subcriticalValue_polyBound`).
- `SubcriticalHJB.lean`: Direct monotonicity of `y ↦ y V'(y)` without convexity (`subcritical_switch_at_threshold`, `subcritical_second_switch_pos`, `subcritical_switch_strictMonoOn`) and HJB verification for `k > 0` (`subcriticalValue_solves_hjb`) and `k = 0` (`subcritical_zero_cost_solves_hjb`).
- `ThresholdScale.lean`: Zvonkin scale homeomorphism `S_K` (`zvonkinScale`, `zvonkinInv`), `C^2` smooth decomposition (`zvonkinH`), globally Lipschitz transformed SDE coefficients (`zvonkinTildeDrift`, `zvonkinTildeDiff`, `isLipschitzBrownianSDECoeff_zvonkin`), and smooth hyperbolic regularization `ρ_ε` (`rhoReg`, `contDiff_rhoReg`).
- `ThresholdOccupation.lean`: Smoothed-modulus Itô estimate (`psiReg`) proving zero occupation time at the switching threshold (`ae_ne_zero_of_zvonkinSDE`).
- `ThresholdSDE.lean`: Zvonkin inverse SDE representation (`zvonkinInv_strongBrownianSDESolution_ae_eq`) and strong existence of an admissible threshold feedback policy (`exists_admissible_threshold_feedback`).
- `SubcriticalSolution.lean`: Proposition 3.6 (`subcritical_valueFunction_eq`, `subcritical_valueFunction_eq_of_bounded`), Remark 3.7 (`subcritical_valueFunction_eq_zero_cost`, `subcritical_valueFunction_eq_zero_cost_of_bounded`), and canonical Wiener-space non-vacuity witnesses (`subcritical_nonvacuity_witness`, `supercritical_nonvacuity_witness`).

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2512_15296.*`) |
| --- | --- |
| Def. 2.2 (lines 259–261) | `IsAdmissiblePolicy`, `isAdmissiblePolicy_iff` |
| Assump. 2.3 (lines 271–278) | `IsBoundedGrowthRate`, `isBoundedGrowthRate_iff` |
| Eqs. (2.1), (2.3) (lines 229, 285) | `debtRatio`, `isItoProcess_debtRatio` |
| Eq. (2.4) & divergence (lines 289–293) | `debtRatio_zero_control_eq_gbm`, `uncontrolled_debtRatio_expectation_tendsto_atTop` |
| Eqs. (2.5)–(2.7) (lines 296–312) | `growthRateUpperBound`, `debtRatio_rpow_ge`, `debtRatio_rpow_le`, `integral_debtRatio_rpow_le` |
| Assump. 2.4 (lines 315–326) | `HasPolynomialCostBound`, `hasPolynomialCostBound_iff` |
| Eqs. (2.2), (2.8) (lines 265, 334) | `costFunctional`, `valueFunction` |
| Prop. 2.5 (lines 337–352) | `integrable_discounted_cost`, `abs_costFunctional_le` |
| Prop. 2.7(i)–(iii) (lines 375–387) | `valueFunction_ge_neg_div`, `liminf_valueFunction_nhdsGT_zero_ge`, `tendsto_valueFunction_nhdsGT_zero_ge`, `exists_tendsto_valueFunction_nhdsGT_zero_ge`, `valueFunction_le_poly`, `valueFunction_monotoneOn` |
| Eq. (2.17) (lines 459–463) | `costFunctional_separable_convexOn` |
| Prop. 2.7(iv) (lines 388–391) | Refuted: `not_valueFunction_convexOn_of_brownian`, `not_valueFunction_convexOn_counterexample` |
| Eq. (3.1) (lines 496–504) | `markovGenerator` |
| Thm. 3.1 (lines 509–527) | `verification_le_valueFunction`, `verification_eq_valueFunction_of_feedback` |
| Linear GDP growth `g(u) = g₀ - α u` (Section 3, line 546) | `linearGdpGrowth` |
| Lemma 3.2 & Eq. (3.10) (lines 592–603; App. A) | `particularCoeff`, `particularSol`, `particularSol_solves_ode` |
| Prop. 3.3 (lines 610–612) | `supercriticalValue`, `supercritical_valueFunction_eq`, `supercritical_valueFunction_eq_zero_cost` |
| Lemma 3.4 & Eq. (3.19) (lines 666–688; App. A) | `charRootNeg`, `charRootPos`, `generalHjbSol`, `generalHjbSol_solves_ode`, `printed_particularCoeff_fails_ode` |
| Lemma 3.5 (lines 716–717; App. A) | `subcritical_roots_properties` |
| Prop. 3.6 & Eqs. (3.20)–(3.23) (lines 724–775) | `subcriticalThreshold`, `subcriticalCoeff₁`, `subcriticalCoeff₂`, `subcriticalValue`, `subcriticalFeedback`, `subcritical_smooth_pasting`, `contDiffOn_subcriticalValue`, `subcritical_switch_strictMonoOn`, `subcriticalValue_solves_hjb`, `exists_admissible_threshold_feedback`, `subcritical_valueFunction_eq`, `subcritical_valueFunction_eq_of_bounded` |
| Remark 3.7 (lines 1219–1221) | `subcriticalThreshold_zero_cost`, `subcritical_zero_cost_solves_hjb`, `subcritical_valueFunction_eq_zero_cost` |
| Table 1 baseline parameters (lines 1231–1250) | `subcritical_nonvacuity_witness` |

## Formalization Notes

- **Proposition 2.7(iv) (`main.tex:388–391, 451–490`, `arXiv:2512.15296v1`):** For fixed `u ∈ 𝒰`, `x ↦ J(x, u)` is indeed convex when `h` is convex (`costFunctional_separable_convexOn`, Eq. (2.17)). However, the proof at lines 476–482 uses the inequality `inf_u (θ J(x, u) + (1 - θ) J(x', u)) ≤ θ inf_u J(x, u) + (1 - θ) inf_u J(x', u)`, which reverses the general inequality for infima; in fact, when `h(x) = x`, each `x ↦ J(x, u)` is affine and `v(x)` is concave, yielding strict non-convexity whenever optimal controls differ across `x`. On canonical Wiener space, under all standing hypotheses of Proposition 2.7 (with `r = 1/2`, `σ = 1`, `U₁ = U₂ = 1`, `g ≡ 0`, `k = 1`, `λ = 3`, and nonnegative increasing convex disutility `h(x) = x`), `v(1019/200) ≥ 3257/2400 > 2503/2100 ≥ (1/20) v(100) + (19/20) v(1/10)`, so `v` is not convex on `(0, ∞)` (`Papers.arxiv_2512_15296.not_valueFunction_convexOn_of_brownian`, `Papers.arxiv_2512_15296.not_valueFunction_convexOn_counterexample`). No downstream results were omitted as a result: although the heuristic derivation preceding Eq. (3.11) (`main.tex:616`, illustrated in Figure 1 `figures/b.png`) cites Proposition 2.7(iv) to argue that `x v'(x)` is increasing, Proposition 3.6 (`main.tex:724–775`) is formalized unconditionally by proving strict monotonicity of `y ↦ y V'(y)` directly from the closed-form expression (`Papers.arxiv_2512_15296.subcritical_switch_strictMonoOn`).
- **Lemma 3.4 and Eq. (3.19) (`main.tex:684, 710, 1532`, `arXiv:2512.15296v1`):** The manuscript prints the denominator of the particular-solution coefficient `ζ` as `(1/2) σ² (m - 1) m + μ (m - 1) - λ` with `μ (m - 1)` instead of `μ m`, whereas Lemma 3.2 / Eq. (3.10) (`main.tex:600`) and the first ODE substitution step in Appendix A (`main.tex:1456, 1508`) give `(1/2) σ² (m - 1) m + μ m - λ`. `Papers.arxiv_2512_15296.printed_particularCoeff_fails_ode` exhibits an explicit failure of the printed coefficient to solve the ODE under Assumption 2.4(ii) (`(1/2) σ² (m - 1) m + μ m - λ = -1 < 0` at `μ = 1, σ = 1, λ = 4, m = 2, C = 1, Ū = 0`), and all downstream declarations use the repaired `particularCoeff`.
- **Upper exponent in Eq. (2.5) (`main.tex:299`, `arXiv:2512.15296v1`):** The displayed bound prints `R` in place of the constant real interest rate `r` used in Eqs. (2.1) and (2.7); `debtRatio_rpow_le` uses `r`.
- **Threshold feedback admissibility (Section 3, Proposition 3.6, `main.tex:630–636, 767–773`):** Strong existence of an admissible control `u_opt ∈ 𝒰` solving the discontinuous-drift feedback SDE `u_opt_t = u^*(X_t^{u_opt, x})` is proved via Zvonkin's scale transformation `zvonkinScale`, regularized `C^2` inversion without local time (`ThresholdScale.lean`, `ThresholdSDE.lean`), and vanishing occupation time at the threshold (`ThresholdOccupation.lean`).
- **Section 4 numerical plots (`main.tex:1226–1425`):** Empirical simulation figures (`figures/output.png`, `figures/comp.png`, `figures/value.png`, `figures/proc.png`) are omitted; the baseline parametrization in Table 1 is verified symbolically in `subcritical_nonvacuity_witness`.

## Source & Attribution

- **Title:** Explicit Solution to a government debt reduction problem: a stochastic control approach
- **Authors:** Claudia Ceci, Luca Semerari
- **Copyright:** Original paper copyright (c) 2025 the author(s)
- **Source:** [https://arxiv.org/abs/2512.15296](https://arxiv.org/abs/2512.15296) (`arXiv:2512.15296v1`)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer (CC BY 4.0 §5):** The source material and this adapted work are provided as-is without warranties of any kind.
- **Adaptation & non-endorsement notice:** This directory is an AI-generated Lean 4 formalization adapting the mathematical statements and proofs of the source paper under CC BY 4.0. No endorsement by the original authors is implied.
