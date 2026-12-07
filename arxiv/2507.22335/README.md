# Team Variance Optimization of $n$-Player Stochastic Games with Separately Controlled Chains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Li Xia**, *"Team Variance Optimization of $n$-Player Stochastic Games with Separately Controlled Chains"* (`arXiv:2507.22335v1`, 2025-07-30), inside `namespace Papers.arxiv_2507_22335`.

## Formalization Notes

**Paper**: Li Xia, *"Team Variance Optimization of $n$-Player Stochastic Games with Separately Controlled Chains"*, `arXiv:2507.22335v1` (2025-07-30).

None.

## Source & Attribution

- **Title**: *Team Variance Optimization of n-Player Stochastic Games with Separately Controlled Chains*
- **Author(s)**: Li Xia
- **Copyright**: Copyright © 2025 Li Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22335 (`arXiv:2507.22335v1`, submitted 2025-07-30); arXiv `math.OC` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

Every mathematical definition, assumption, lemma, theorem, remark, algorithm, and application model in `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses.

In Section 4 (*Numerical Experiment*), the three-microgrid wind-and-battery stochastic game (Tables 1–2, exact wind transition matrices $\bm{P}_{g,1}, \bm{P}_{g,2}, \bm{P}_{g,3}$, battery capacity and charging/discharging constraints, wind-abandonment reward cap, verification of Assumptions 1 and 2, and ergodic vs. non-unichain feasible policy regimes) is formalized mathematically in `MicrogridModel.lean`; the empirical trajectory plots in Figure 2 (`fig_2`) are numerical illustrations rather than theorem statements.

## Module Map

All declarations reside in `namespace Papers.arxiv_2507_22335` and build on `Mathlib` and `PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost`:

| Module | Contents & Source Correspondence (`TeamVarianceGame_v3.tex`) |
|:--- |:--- |
| `ErgodicHistory.lean` | Finite ergodic MDPs (`IsErgodicMDP`), strict positivity of stationary distributions under all randomized/deterministic stationary policies, history-dependent local policy classes ($\mathcal{U}_i^{\mathrm{HR}}, \mathcal{U}_i^{\mathrm{MR}}, \mathcal{U}_i^{\mathrm{MD}}, \mathcal{U}_i^{\mathrm{SR}}, \mathcal{U}_i^{\mathrm{SD}}$), Derman–Strauch marginal equivalence, and average-cost optimality over $\mathcal{U}_i^{\mathrm{HR}}$ (Section 2). |
| `PseudoTeamVariance.lean` | Random-variable team mean, team variance, and pseudo team variance (Eqs. (5)–(8)), strict convexity and unique minimizer at the team mean (Lemma 1), quadratic shift identity (Eq. (9)), within-/between-player ANOVA identity (Eq. (10)), and bounded sample-path Cesàro expectation exchange (Section 3). |
| `TeamVariance.lean` | Long-run team mean, pseudo team variance, and team variance on Markov chains and MDPs (Eqs. (1)–(3), (11)–(12), (14)–(15)), Poisson potentials `playerPseudoPotential` and `teamPlayerPotential`, and Lemma 2 (Eqs. (16)–(17); Section 2 & Section 3). |
| `DecoupledChains.lean` | Separately controlled product transition kernels (`IsSeparatelyControlled`, Assumption 1) and decentralized local-history policies (`jointHistoryPolicy`, Assumption 2), proving exact marginalization of the joint product chain onto each player's local chain and coupled-to-decoupled equivalence of long-run team mean, pseudo variance, and variance (Section 2 & Section 3). |
| `BilevelEquilibrium.lean` | Bilevel optimization reformulation (Eqs. (4), (13), (18)–(21)), inner single-player average-cost MDP subproblems, Theorem 1 (equivalence between joint history-dependent team variance minimization and bilevel minimization over $y \in \mathbb{R}$), and Theorem 2 (existence of a globally optimal stationary deterministic policy profile that simultaneously forms pure, mixed, and history-dependent Nash equilibria; Section 2 & Section 3). |
| `PerformancePotential.lean` | Undiscounted Poisson bias characterization and long-run Cesàro potential expansion (Eq. (23)), together with the single-player pseudo-variance performance difference formula (Eq. (22); Section 3). |
| `Sensitivity.lean` | Team-variance performance difference formula (Eq. (24)), Remark 1 decentralized inner pseudo-variance improvement monotonicity (`teamVar_le_of_playerPseudoVar_le`, `teamVar_lt_of_playerPseudoVar_lt`), monotonic policy improvement rules (Theorem 3), and elementwise necessary optimality conditions (Theorem 4; Section 3). |
| `PolicyPerturbation.lean` | Mixed stationary perturbation policies $\delta_u^{u'}$, $L^1$ policy distance `policyL1Dist`, Lipschitz continuity of stationary distributions via `deviationMatrix`, and uniform $O(\|\pi' - \pi\|_1^2)$ quadratic Taylor remainder for `teamVar` on $\mathcal{U}^{\mathrm{SR}}$ (Section 3). |
| `VarianceDerivative.lean` | Closed-form right-hand directional derivative of team variance along mixed-policy rays (Eq. (26)) and multi-directional convex-simplex policy perturbations (Section 3). |
| `DecentralizedAlgorithm.lean` | Decentralized policy iteration (Algorithm 1, Eq. (25)), strict per-iteration reduction of `teamVar` and `jointTeamHistoryVar`, finite-iteration termination with explicit `< Fintype.card` bound, fixed-point equivalence with Eq. (27), directional derivative nonnegativity (Eq. (28)), and partition into `stationaryPerturbationSet` ($\tilde{\mathcal{U}}_{u^*}^{\mathrm{SD}}$, Eq. (29)) and its strict-ascent complement (Eq. (30); Section 3). |
| `MicrogridModel.lean` | Section 4 three-microgrid wind-and-battery energy management system (`Fin 3`, Tables 1–2, exact wind matrices $\bm{P}_{g,1}, \bm{P}_{g,2}, \bm{P}_{g,3}$), verification of `IsSeparatelyControlled`, ergodic vs. non-unichain feasible battery policies, and two-player strictly ergodic benchmarks witnessing joint non-vacuity of Theorems 1 and 2 (Section 4). |
| `MixedSpaceConvergence.lean` | Ray and convex-simplex first-order stationarity on $\tilde{\mathcal{U}}_{u^*}^{\mathrm{SD}}$, ray, uniform convex-simplex, and $L^1$-ball strict local minimality on $\mathcal{U}^{\mathrm{SD}} \setminus \tilde{\mathcal{U}}_{u^*}^{\mathrm{SD}}$ (and $\mathcal{U}^{\mathrm{SR}}$ when $\tilde{\mathcal{U}}_{u^*}^{\mathrm{SD}} = \{u^*\}$), full Theorem 5 synthesis, and a non-trivial strict-descent (`0 < L < 16`) benchmark of Algorithm 1 (Section 3). |
