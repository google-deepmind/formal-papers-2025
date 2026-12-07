# Formalization of `arXiv:2506.10354`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Revisiting mean estimation over $\ell_p$ balls: Is the MLE optimal?** (`arXiv:2506.10354`) inside `namespace Papers.arxiv_2506_10354`, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero external theorem postulates.

## Source & Attribution

- **Title**: *Revisiting mean estimation over $\ell_p$ balls: Is the MLE optimal?*
- **Author(s)**: Liviu Aolaritei, Michael I. Jordan, Reese Pathak, Annie Ulichney
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2506.10354 (`arXiv:2506.10354v2`); arXiv math.ST (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Cited background bounds—including the Donoho–Johnstone / Johnstone $\ell_p$ minimax rate (`thm:known-result-GSM`), local $\ell_1$ Gaussian width (`[GorLitMenPaj07]`), Gaussian small-ball and order-statistic bounds (`[GorLitSchWer06]`, `[BakGenLed14]`), and convex MLE variance optimality (`[KurPutRak23]`)—are established constructively in Lean.
- **Carriers**: Parameter sets and observations use `EuclideanSpace ℝ (Fin d)`, Gaussian laws `ProbabilityTheory.stdGaussian` and `multivariateGaussian`, and canonical carriers and foundations from `Mathlib`, `TauCeti`, and `PaperLib` (`Convex.lpNorm`, `ProbabilityTheory.gaussianWidthSet`, `Real.softThreshold`, and `EuclideanSpace.softThreshold`).
- **Non-theorem content**: Section 5 (`sec:experiment-details`) and Figures 1–3 (`figs/f-plot-p-range.tex`, `figs/regime1.tex`, `figs/regime2.tex`, `figs/f-prop1-fig.tex`) present schematic region diagrams and Monte Carlo simulation curves illustrating the proved theoretical rates and bounds; all mathematical statements referenced in those sections and captions are formalized.
- **Proof notes relative to preprint prose**:
  - In `main.tex:1430`, the lemma for $p \in (1, 2)$ carries the LaTeX label `lem:upper-bound-p-in-(0,1)`; it is formalized for $p \in (1, 2)$ as `mleRisk_unitLpBall_le_of_mem_Icc` and `mleRisk_unitLpBall_le_of_one_lt_lt_two`.
  - Theorem 1 Case (ii) ($1 \le p \le \underline{p}(d)$) bypasses the intermediate display $\sigma^2 d \le \tilde{\varepsilon}^2$ (`main.tex:1063`) via direct Hölder and exponent bounds covering all $p \in [1, \underline{p}(d)]$ (including $p = 1$).
  - Lemma `lem:small-ball` (`EasyLower`) and Lemma `lem:noise-term-lower-bound` (`HardLower`, handling all $d \ge 4$ including $4 \le d \le 7$) use self-contained Birnbaum–Komatsu Gaussian tail bounds, Kaas–Buhrman binomial median inequalities, exact uniform/Beta order-statistic integrals, and Paley–Zygmund concentration.
  - Scaled general-radius bounds (`cor:general-radii-optimal`) also cover the non-convex range $p \in (0, 1)$ directly via argmin optimality without assuming projection uniqueness.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2506_10354` (`Papers/arxiv_2506.10354.lean`) | Root export importing all paper modules |
| `MeasurableProj` | Dyadic Borel-measurable Euclidean projection `mleProj` onto closed nonempty sets, variational inequality, firm nonexpansiveness |
| `Defs` | `Convex.lpNorm` bridge helpers (`lpNorm_zero_eq_card`, `lpNorm_ofReal`, `lpNorm_smul_of_ne_zero`), `lpBall`, `unitLpBall`, `hardSparseBall`, `isoGaussian`, `isoGaussianPi`, `mleRisk`, `minimaxMSE`, `mleCompRatio`, $n$-sample risks, `symmetral`, `localSupremum`, `gaussianWidthSet_eq_integral_localSupremum` (`ProbabilityTheory.gaussianWidthSet`), `epsStarSq`, `controlFn`, `lowerP`, `holderConjReal` bounds |
| `LpGeometry` | $\ell_p$ norm comparisons, Hölder and (quasi)triangle inequalities, ball closedness/compactness/convexity, radii, explicit $p \in \{0, \infty\}$ projections (`hardSparseRestrict`, `clipProj`) |
| `Basic` | Affine/product representations of `isoGaussian`, KL divergence, Le Cam and Fano minimax lower bounds, ball rescaling, exact $n$-sample reductions (`eqn:minimax-reduction-to-single-obs`, `eqn:mle-risk-reduction-to-single-obs`) |
| `Variational` | Proximal shrinkage $\Psi_{p,\lambda}$, data-dependent $\lambda^\star$, Lemma `lem:var-characterization` (`mleProj_unitLpBall_apply`), dual identity $\lambda^\star = \|Y - \Pi(Y)\|_q$ |
| `ConvexUpper` | Lemmas `lem:pointwise-risk-bound`, `lem:second-to-first`, Prop `prop:convex-upper` (`mleRisk_le_convex_upper`), Lemma `lem:upper-bound-p-in-(0,1)` |
| `MinimaxEquivalence` | Lemma `lem:trivial-lower-bound` and Lemma `lem:equivalent-versions-of-the-minimax-rate` (`sq_le_minimaxMSE_128991`) |
| `VarianceBound` | Proposition `prop:variance-of-mle` (`variance_mleProj_le`), symmetric unbiasedness and origin rate-optimality (`estimatorRisk_mleProj_zero_le`) |
| `MinimaxRateLower` | Minimax lower bounds (`c_ℓ = 1/868`) for all $p \in (0, \infty]$ and $p = 0$ sparse balls |
| `MinimaxRateUpper` | Soft-thresholding (`Real.softThreshold`, `EuclideanSpace.softThreshold`) minimax upper bound (`c_u = 6`), Theorem `thm:known-result-GSM`, display `eqn:minimax-risk-p`(i)-(ii) |
| `SparseUpper` | Lemma `lem:maximal-ineq-norm`, Prop `prop:mle-risk-bound-sparse`(i)-(ii), Lemmas `lem:weak-sparse-upper-mle-bound` and `lem:bound-on-loc-complexity`, $\ell_1$ local Gaussian width bound, display `eqn:minimax-risk-p-0` |
| `EasyLower` | Lemma `lem:small-ball` ($D \ge 44$) and Proposition `prop:suboptimality-of-erm-easy` ($1/16$ at $\theta^\star = e_0$) |
| `HardLower` | Lemma `lem:monotonicity-risk`, Lemma `lem:noise-term-lower-bound`, Lemma `lem:suboptimality-of-erm-hard`, Proposition `prop:suboptimality-of-erm-hard` ($3/409600$) |
| `OptimalRegimes` | Near-$\ell_1$ convex bound, Theorem 1 (`thm:cases-where-mle-is-optimal`), Corollary 1 (`cor:general-radii-optimal`), Corollary 3 (`cor:n-samples-optimal`), scaled and $n$-sample minimax rate formulas |
| `SuboptimalRegimes` | Theorem 2 (`thm:cases-where-mle-is-suboptimal`) Parts (i)-(ii), Corollary 2 (`cor:general-radii-suboptimal`), Corollary 4 (`cor:n-samples-suboptimal`) |
| `MainTheorems` | Examples 1 and 2 (`example_log_suboptimality`, `example_poly_suboptimality`) and joint non-vacuity checks across all main results |

## Correspondence Map (`main.tex`)

- **Minimax rates (`eqn:minimax-risk-p`, Theorem `thm:known-result-GSM`, general radii, $n$ samples)**: `thm_known_result_GSM`, `eqn_minimax_risk_p_two_le`, `eqn_minimax_risk_p_lt_two`, `eqn_minimax_risk_p_zero`, `eqn_minimax_risk_p_general_radii_two_le`, `eqn_minimax_risk_p_general_radii_lt_two`, `eqn_minimax_risk_n_obs_two_le`, `eqn_minimax_risk_n_obs_lt_two`, `eqn_minimax_risk_n_obs_zero`
- **Theorem 1 (`thm:cases-where-mle-is-optimal`)**: `thm_cases_where_mle_is_optimal` (Cases (i)–(iv) via `mleCompRatio_unitLpBall_two_le`, `mleCompRatio_unitLpBall_le_lowerP`, `mleCompRatio_unitLpBall_outer_noise`, `mleCompRatio_hardSparseBall`)
- **Theorem 2 (`thm:cases-where-mle-is-suboptimal`)**: `thm_cases_where_mle_is_suboptimal_i`, `thm_cases_where_mle_is_suboptimal_ii`, `thm_cases_where_mle_is_suboptimal_ii_excess`
- **Propositions 1–5**:
  - `prop:suboptimality-of-erm-easy` → `estimatorRisk_mleProj_unitLpBall_single_ge`, `mleRisk_unitLpBall_ge_of_lowerP_le`, `mleRisk_unitLpBall_toReal_ge_of_lowerP_le`
  - `prop:suboptimality-of-erm-hard` → `mleRisk_unitLpBall_hard_lower`, `mleRisk_unitLpBall_hard_lower_of_one_lt_lt_two`
  - `prop:variance-of-mle` → `variance_mleProj_le`, `integral_mleProj_zero_eq_zero`, `estimatorRisk_mleProj_zero_le`
  - `prop:convex-upper` → `mleRisk_le_convex_upper`
  - `prop:mle-risk-bound-sparse` → `mleRisk_hardSparseBall_le`, `mleRisk_unitLpBall_le_of_lt_one`, `supRisk_argmin_unitLpBall_le_of_lt_one`
- **Corollaries 1–4 & Examples 1–2**: `cor_general_radii_optimal`, `cor_general_radii_suboptimal_i`, `cor_general_radii_suboptimal_ii`, `cor_n_samples_optimal`, `cor_n_samples_suboptimal_i`, `cor_n_samples_suboptimal_ii`, `example_log_suboptimality`, `example_poly_suboptimality`
- **Key structural and probability lemmas**: `mleProj_unitLpBall_apply` (`lem:var-characterization`), `mleRisk_unitLpBall_le_of_mem_Icc` (`lem:upper-bound-p-in-(0,1)`), `small_ball_lpNorm_lower` (`lem:small-ball`), `estimatorRisk_mleProj_hardSparse_ge` (`lem:suboptimality-of-erm-hard`), `noiseTerm_lower_prob` (`lem:noise-term-lower-bound`), `mleRisk_mono` (`lem:monotonicity-risk`), `mleRisk_le_pointwise_bound` (`lem:pointwise-risk-bound`), `localPhi_moment_comparison` (`lem:second-to-first`), `mleRisk_unitLpBall_le_epsSparseSq_min` (`lem:weak-sparse-upper-mle-bound`), `localSparseSet_inclusions` & `second_moment_localSparseSup_bounds` (`lem:bound-on-loc-complexity`), `integral_iSup_norm_sq_stdGaussian_le` (`lem:maximal-ineq-norm`), `minimaxMSE_ge_trivial` (`lem:trivial-lower-bound`), `sq_le_minimaxMSE_128991` (`lem:equivalent-versions-of-the-minimax-rate`)
- **$n$-sample & scaling reductions + explicit MLE formulas**: `nSampleMinimaxMSE_eq`, `nSampleMleRisk_eq`, `nSampleMleCompRatio_eq`, `minimaxMSE_smul`, `mleRisk_smul_of_convex`, `mleCompRatio_smul_of_convex`, `mleProj_lpBall_top`, `isMinOn_hardSparseRestrict`
- **Joint non-vacuity checks**: `nonvacuity_thm_cases_where_mle_is_optimal`, `nonvacuity_thm_cases_where_mle_is_suboptimal`, `nonvacuity_prop_easy_lower`, `nonvacuity_prop_hard_lower`, `nonvacuity_prop_variance_bound`, `nonvacuity_example_log_suboptimality`, `nonvacuity_example_poly_suboptimality`
