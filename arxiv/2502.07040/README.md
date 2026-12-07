# High-Order BUG Dynamical Low-Rank Integrators Based on Explicit Runge–Kutta Methods

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fabio Nobile and Sébastien Riffaud, *High-order BUG dynamical low-rank
integrators based on explicit Runge--Kutta methods*, `arXiv:2502.07040v7`
(`https://arxiv.org/abs/2502.07040`).

## Source & Attribution

- **Title**: *High-order BUG dynamical low-rank integrators based on explicit Runge--Kutta methods*
- **Author(s)**: Fabio Nobile, Sébastien Riffaud
- **Copyright**: Copyright © 2026 Fabio Nobile, Sébastien Riffaud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07040 (`arXiv:2502.07040v7`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2502_07040.lean` — root export module (`Papers.arxiv_2502_07040`).
- `Papers/arxiv_2502_07040/Defs.lean` — rank-`r` factored matrix states (`FactoredState`),
  tangent-space projection (`tangentProj`, `factoredTangentProj`), Koch–Lubich ODE, and the
  first-order rank-augmented Euler BUG integrator (`eulerBugStep`, Algorithm 1, Section 2.1).
- `Papers/arxiv_2502_07040/RKBUG.lean` — explicit Runge–Kutta BUG integrator (`rkBugStages`,
  `rkBugStep`, `rkBugRollout`, Algorithm 2, Section 2.2), augmented-basis rank bounds
  (Section 2.4), full-rank exactness, and Appendix A explicit Butcher tableaux
  (`rkBugForwardEuler` through `rkBugClassicRK4`, `appendixA_tableaus_orders`).
- `Papers/arxiv_2502_07040/TrajectoryBounds.lean` — standing local Lipschitz regularity
  (`HasLipschitzRHS`, Assumption 1), nonautonomous exact flow `exactFlow` and Gronwall/Lipschitz
  estimates (Lemma 3), projected-ODE bound (Proposition 1), stage and step trajectory deviations
  (Lemmas 1–2, Proposition 2), and compact neighborhood `V_r` (`rkBugNeighborhood`).
- `Papers/arxiv_2502_07040/ButcherLocalError.lean` — literal vs. localized joint smoothness
  (`HasFlowTimeDeriv`, `HasSmoothFlowRHS`), Faà di Bruno elementary-differential majorants, and
  within-domain explicit Runge–Kutta Taylor remainder estimate
  (`norm_explicitStep_local_error_within_le`).
- `Papers/arxiv_2502_07040/RKLocalError.lean` — local truncation error bound for explicit
  Runge–Kutta methods on bounded balls under `HasLipschitzRHS` and `HasSmoothFlowRHS`
  (`rk_local_error_le`, `rk_local_error_le_closedBall`, Proposition 5).
- `Papers/arxiv_2502_07040/ErrorEstimation.lean` — Galerkin vs. tangent-space projection
  comparison (Proposition 3), localized tangent-projection error `ε_r` (`tangentProjErr`),
  SVD truncation bounds (Proposition 4) and localized truncation rate `γ_r` (`truncationErrRate`),
  and stage-wise local error bound (`stage_error_le`, `stage_error_le_of_stages_ball`, Lemma 4).
- `Papers/arxiv_2502_07040/Counterexamples.lean` — counterexamples illustrating necessity of joint
  smoothness in Assumption 2 (`not_rk_local_error_of_literal_A2`) and bounded domains in
  Proposition 5 (`not_rk_local_error_unbounded_Z`).
- `Papers/arxiv_2502_07040/Convergence.lean` — one-step local error bound (Theorem 1,
  `rkBug_local_error_bound`), global error bound via Lady Windermere's fan (Theorem 2,
  `rkBug_global_error_bound`), order-`p` convergence regimes and full-rank limit (Remark 2,
  `rkBug_order_p_regime`, `rkBug_full_rank_order_p`), Sections 4.1–4.3 differential operators and
  initial data (Allen–Cahn, Lyapunov, DNLS), and non-vacuous RK4 convergence witnesses
  (`nonvacuous_rk4_bug_convergence`, `nonvacuous_lyapunov_rk4_convergence`).
- `Papers/arxiv_2502_07040/ConservativeAndAdaptive.lean` — conservative RK-BUG integrator with
  enriched basis `V_cons` and exact linear invariant conservation (Algorithm 3, Section 2.3)
  and rank-adaptive truncation strategy (Section 3.4).
- `Papers/arxiv_2502_07040/VlasovSBP.lean` — 1D1V Vlasov–Poisson conservative RK-BUG mass and
  momentum conservation (Section 4.4) and spatial periodic / velocity bounded-domain second-order
  SBP upwind operators and discrete IBPs (Appendix B).

## Scope

- Formalizes all algorithms, assumptions, propositions, lemmas, remarks, main local and global
  convergence theorems, conservative and rank-adaptive extensions, Appendix A tableaux, Appendix B
  SBP upwind schemes, and Sections 4.1–4.4 benchmark models and conservation theorems of
  `arXiv:2502.07040v7`. Numerical experiment plots in Section 4 (`fig:allen-cahn_*`,
  `fig:lyapunov_*`, `fig:dnls_*`, `fig:vlasov_*`) report empirical RKF45 simulation outputs and are
  represented via the formalized operators, initial data, exact conservation laws, and non-vacuous
  convergence witnesses.

## Formalization Notes

- **Joint `C^p` flow-RHS condition in Assumption 2 (`main.tex:542-545`)**: Literal Assumption 2
  requires only that time derivatives of the exact flow `t ↦ Φ_F^{t₀ → t}(Z)` be continuous up to
  order `p` (`HasFlowTimeDeriv`). As witnessed by
  `Papers.arxiv_2502_07040.not_rk_local_error_of_literal_A2` on
  `F(t, Z) = min(√(max t 0), 1) • E` at `p = 1`, continuous flow time derivatives do not prevent
  `t`-singularities in `F` from spoiling the `O(h^{p+1})` explicit Runge–Kutta local error bound
  (Proposition 5). Proposition 5, Theorem 1, and Theorem 2 therefore use the localized joint
  regularity condition `HasSmoothFlowRHS p T_end F`
  (`ContDiffOn ℝ p (Function.uncurry F) (Set.Icc 0 T_end ×ˢ Set.univ)`), which covers both
  autonomous problems and the nonautonomous smooth matrix ODEs in Section 4.
- **Bounded-domain localization in Proposition 5 (`main.tex:903-913`)**: Isolated Proposition 5
  omits an explicit bounded domain restriction on `Z`, whereas without a bounded ball hypothesis
  the error constant `C_L` need not be uniform over unbounded `Z` even for globally `C^∞`,
  globally bounded-Lipschitz RHSs (witnessed by
  `Papers.arxiv_2502_07040.not_rk_local_error_unbounded_Z`). In `arXiv:2502.07040v7`,
  Propositions 1–2 (Section 3.1, `main.tex:527, 701-717`) automatically confine exact and RK–BUG
  trajectories to the compact neighborhood `V_r` (`rkBugNeighborhood`), which matches
  `rk_local_error_le` (`closedBall 0 R`) and `rk_local_error_le_closedBall`.

## Paper-to-Lean Correspondence

| Paper reference (`arXiv:2502.07040v7`) | Lean declaration(s) |
| --- | --- |
| §2.1, Eqs. (3)–(8), Algorithm 1 | `FactoredState`, `tangentProj`, `factoredTangentProj`, `hasDerivAt_kochLubich_factored`, `eulerBugStep`, `eulerBugRollout` |
| §2.2, Eq. (9), Algorithm 2 | `rkBugStages`, `rkBugStep`, `rkBugRollout`, `rkBugStep_forwardEulerTableau_eq_eulerBugStep` |
| §2.2 / §2.4 Rank bounds (`2rs`, `2ri`) & full-rank exactness | `rank_rkBugAugmentedStep_le`, `rank_rkBugAugmentedStage_le_of_ne_zero`, `rkBugStages_eq_explicitStagesNonauto_of_min_le`, `rkBugStep_eq_explicitStepNonauto_of_min_le`, `rkBugRollout_eq_explicitRollout_of_min_le` |
| §2.3 Conservative variant, Algorithm 3 | `ConsFactoredState`, `consRkBugInit`, `hasDerivAt_consRkBug_local_conservation`, `consRkBugStep`, `consRkBugRollout`, `consRkBugRollout_invariant_eq`, `consRkBug_nonvacuous_conservation` |
| §3.1 Assumption 1 | `HasLipschitzRHS` |
| §3.1 Assumption 2 | `HasFlowTimeDeriv` (literal), `HasSmoothFlowRHS` (localized joint `C^p`) |
| §3.1 Proposition 1 | `projected_ode_bound`, `projected_ode_bound_le_neighborhoodRadius` |
| §3.1 Lemmas 1–2 | `rkBugStages_sub_init_le`, `rkBugStep_sub_init_le` |
| §3.1 Proposition 2 & `V_r` | `rkBugRollout_sub_init_le`, `rkBugNeighborhood`, `rkBugRollout_mem_closedBall_neighborhoodRadius`, `rkBugRollout_sub_init_lt_neighborhoodRadius` |
| §3.1 Lemma 3 | `exactFlow_lipschitz`, `exactFlow_zero_lipschitz` |
| §3.2 Proposition 3 & `ε_r` | `galerkin_proj_error_le_tangent_final`, `galerkin_proj_error_le_tangent_stage`, `tangentProjErr`, `norm_sub_factoredTangentProj_le_tangentProjErr_of_mem_ball`, `tangentProjErr_eq_zero_of_min_le` |
| §3.2 Proposition 4 & `γ_r` | `truncation_error_final_le`, `truncation_error_stage_le`, `truncationErrRate`, `truncationErrRate_le_uniform`, `truncationErrRate_eq_zero_of_min_le` |
| §3.2 Proposition 5 | `rk_local_error_le`, `rk_local_error_le_closedBall` |
| §3.3 Lemma 4 | `stage_error_le_of_stages_ball`, `stage_error_le` |
| §3.3 Theorem 1 | `rkBug_local_error_bound_of_stages_ball`, `rkBug_local_error_bound` |
| §3.3 Theorem 2 | `rkBug_global_error_bound` |
| §3.3 Remark 2 (`main.tex:1144`) | `rkBug_order_p_regime`, `rkBug_full_rank_order_p` |
| §3.4 Rank-adaptive strategy | `AdaptiveState`, `adaptiveTruncRank`, `adaptiveTol`, `adaptiveRkBugStep`, `adaptiveRkBugRollout`, `adaptiveRkBugStage_trunc_error_le`, `adaptiveRkBugStep_trunc_error_le`, `adaptiveRkBug_nonvacuous` |
| §§4.1–4.3 Benchmark models & RK4 witnesses | `allenCahnRHS`, `lyapunovRHS`, `schrodingerRHS`, `nonvacuous_rk4_bug_convergence`, `lyapunovRHS_hasLipschitzRHS`, `lyapunovRHS_hasSmoothFlow`, `nonvacuous_lyapunov_rk4_convergence` |
| §4.4 Vlasov–Poisson conservation | `vlasovAdvectionRHS`, `vlasovConsMatrix`, `rank_vlasovConsMatrix_eq_two`, `vlasovAdvectionRHS_mass_rate_eq_zero_of_boundary_zero`, `vlasov_consRkBug_mass_conservation`, `vlasov_consRkBug_momentum_conservation`, `vlasov_consRkBug_nonvacuous` |
| Appendix A | `rkBugForwardEuler`, `rkBugExplicitMidpoint`, `rkBugHeun`, `rkBugSSPRK3`, `rkBugHeunRK3`, `rkBugClassicRK4`, `appendixA_tableaus_orders` |
| Appendix B | `sbpPeriodicUpwindPlus`, `sbpPeriodicUpwindMinus`, `sbpPeriodic_discrete_ibp`, `sbpUpwindDPlus`, `sbpUpwindDMinus`, `sbpUpwind_discrete_ibp`, `sbpUpwind_discrete_ibp_minus` |
| Regularity counterexamples | `not_rk_local_error_of_literal_A2`, `not_rk_local_error_unbounded_Z` |
