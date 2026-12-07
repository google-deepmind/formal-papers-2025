# Multiplayer Federated Learning: Reaching Equilibrium with Less Communication

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all definitions, algorithms, lemmas, convergence theorems, assumption comparisons, and game-theoretic examples from `arXiv:2501.08263v2` (`2_arxiv.tex`), proved in `namespace Papers.arxiv_2501_08263` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Multiplayer Federated Learning: Reaching Equilibrium with Less Communication*
- **Author(s)**: TaeHo Yoon, Sayantan Choudhury, Nicolas Loizou
- **Copyright**: Copyright © 2025 TaeHo Yoon, Sayantan Choudhury, Nicolas Loizou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08263 (`arXiv:2501.08263v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Covers 100% of the compiled mathematical statements in `2_arxiv.tex`:
  - MpFL $n$-player game setup, Nash equilibrium equivalence, assumptions `(CVX)`, `(SM)`, `(BV)`, `(QSM)`, and `(SCO)`, and `PEARL-SGD` (Algorithm 1).
  - Main convergence guarantees: **Theorem 3.3** (deterministic constant step-size), **Theorem 3.4** (stochastic constant step-size, including the `τ = 1` SGDA specialization), **Corollary 3.5** (explicit non-asymptotic `Õ(1/T)` rate with `max 1 (log T)` factors), and **Theorem 3.6** (two-phase diminishing step-size).
  - All auxiliary proof lemmas of **Appendix C** (**Lemmas C.1–C.10**: one-round basic and local-update bounds, abstract SGD gradient-norm and iterate-difference bounds, and geometric recursion unrolling).
  - Personalized FL equivalence (Section 2.2), assumption comparisons `(COCO) → (CVX), (SM), (SCO)` and `(CVX) + μ-SM + M-Lip → (QSM), (SCO)` (`L_max ≤ M`, `q ≤ 1`), regularized bilinear minimax and quadratic `n`-player games (Section 4.1), distributed mobile robot control (Section 4.2, including the 5-robot parameter tuple), and the non-cocoercive, non-monotone, non-Lipschitz `2`-player and `n`-player (`n ≥ 3`) separation examples.
- **Axioms**: Every declaration depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Sharp Theorem 3.4 neighborhood constant**: The paper's stated bound in Theorem 3.4 carries `+ q / (2τ)` while an intermediate proof display in `2_arxiv.tex` temporarily displays a looser `+ √3 q / (2τ)` factor. By refining the cocoercive conditional expectation via `cocoercive_midpoint_ball` (`‖Δ - (L / 2) • u‖ ≤ (L / 2) ‖u‖`) in `SharpDrift.lean` and `RoundContraction.lean`, the formalization proves the exact stated `+ q / (2τ)` bound of Theorem 3.4 across all `τ ≥ 1`.
- **Conventions**: Corollary 3.5 (`Õ(1/T)`) is stated with explicit universal constants and `max 1 (Real.log T)` polylogarithmic factors (`16(1+q)^2`, `2(1+q)`, `16(1+q)`). Cocoercivity in the assumption comparisons uses the canonical `(1 / ℓ)`-cocoercivity definition `IsCocoercive (1 / ℓ) (jointGrad G)` (`‖F(x) - F(y)‖^2 ≤ ℓ ⟨F(x) - F(y), x - y⟩`) matching the paper's text and derivations. Empirical convergence plots in Section 4 (`plots/*.pdf`) are numerical illustrations and are not part of the formal theorem scope.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv_2501_08263.lean`](Papers/arxiv_2501_08263/) | Root export module for `Papers.arxiv_2501_08263`. |
| [`Defs.lean`](Papers/arxiv_2501_08263/Defs.lean) | `MpFLGame` on `PiLp 2 E`, `updatePlayer`, `IsEquilibrium` bridged to `GameTheory.IsNashEquilibrium`, `HasCVX`, `HasSM`, `HasQSM`, `HasSCO`, `Lmax`, `kappa`, `qParam`, `zeta`. |
| [`Algorithm.lean`](Papers/arxiv_2501_08263/Algorithm.lean) | `pearlDet`, `pearlStoch` (Algorithm 1), `HasStochBV` (`(BV)`), adaptedness & `L²(P)` integrability (`pearlStoch_stronglyMeasurable_memLp`), and `PUnit` deterministic reduction. |
| [`AbstractSGD.lean`](Papers/arxiv_2501_08263/AbstractSGD.lean) | `shiftFiltration`, `AbstractGradOracle`, and Appendix C **Lemmas C.4–C.5** (`sgd_one_step_grad_norm_sq_le`, `sgd_grad_norm_sq_le`). |
| [`AbstractSGDDiff.lean`](Papers/arxiv_2501_08263/AbstractSGDDiff.lean) | Appendix C **Lemmas C.6–C.9** (`sgd_det_diff_norm_le`, `sgd_noise_inner_grad_le`, `sgd_dist_to_init_sq_le`, `sgd_iterate_diff_sq_le`) and **Lemma C.10** (`recursion_unrolling`). |
| [`SharpDrift.lean`](Papers/arxiv_2501_08263/SharpDrift.lean) | `cocoercive_midpoint_ball`, `cocoercive_condExp_norm_le`, conditional `L¹ ≤ √(L²)`, and `sharp_drift_real_bound` closing Theorem 3.4 with `+ q / (2τ)`. |
| [`LocalBounds.lean`](Papers/arxiv_2501_08263/LocalBounds.lean) | Slice-oracle bridge, Appendix C **Lemma C.3** (`pearlStoch_round_grad_norm_sq_le`), **Lemma C.2** (`pearlStoch_round_coord_diff_sq_le`), and round-difference identities. |
| [`RoundBasic.lean`](Papers/arxiv_2501_08263/RoundBasic.lean) | Appendix C **Lemma C.1** (`pearlStoch_round_basic_bound`). |
| [`RoundDrift.lean`](Papers/arxiv_2501_08263/RoundDrift.lean) | Conditional second-moment step-0 bound, conditional drift norms, and aggregated cocoercive cross-term bound (`pearlStoch_round_cocoercive_cross_le`). |
| [`RoundContraction.lean`](Papers/arxiv_2501_08263/RoundContraction.lean) | Conditional and integrated one-round contraction inequalities (`pearlStoch_round_contraction_cond`, `pearlStoch_round_contraction_integral`). |
| [`Convergence.lean`](Papers/arxiv_2501_08263/Convergence.lean) | **Theorem 3.4** (`theorem_stochastic_local_GDA`), `τ = 1` specialization (`theorem_stochastic_local_GDA_tau_one`), **Theorem 3.3** (`theorem_deterministic_local_GDA`), and **Corollary 3.5** (`corollary_stochastic_plog_T_bound`). |
| [`DiminishingBounds.lean`](Papers/arxiv_2501_08263/DiminishingBounds.lean) | Two-phase `diminishingStep` schedule, `sq_mul_exp_neg_le`, `harmonic_ico_sum_le_log`, and Phase-1 constant-step bound `pearlStoch_phase1_bound`. |
| [`DiminishingStepsize.lean`](Papers/arxiv_2501_08263/DiminishingStepsize.lean) | Phase-2 `O(1/p)` round contraction recursion and **Theorem 3.6** (`theorem_stochastic_plog_diminishing_stepsize`). |
| [`AssumptionComparisons.lean`](Papers/arxiv_2501_08263/AssumptionComparisons.lean) | Equilibrium optimality bridge, Personalized FL equivalence (`pflGame`, `pflGlobalObj`, Section 2.2), `(COCO) → (CVX)+(SM)+(SCO)`, and Lipschitz–SM comparisons. |
| [`QuadraticGames.lean`](Papers/arxiv_2501_08263/QuadraticGames.lean) | Regularized bilinear minimax (`bilinearMinimaxGame`), quadratic `n`-player (`quadNPlayerGame`, Section 4.1), and distributed mobile robot control (`robotControlGame`, `robotControl5Game`, Section 4.2). |
| [`NonCocoerciveExamples.lean`](Papers/arxiv_2501_08263/NonCocoerciveExamples.lean) | Non-cocoercive, non-monotone, non-Lipschitz `2`-player and cyclic `n`-player (`n ≥ 3`) games satisfying `(CVX)`, `(SM)`, `(QSM)`, and `(SCO)`. |
