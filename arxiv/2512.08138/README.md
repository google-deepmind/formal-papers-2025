# Robust Equilibria in Continuous Games (`arXiv:2512.08138v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, and Jose
Blanchet, *Robust equilibria in continuous games: From strategic to dynamic robustness*
(`arXiv:2512.08138v1`).

## Formalization Notes

This document records minor discrepancies identified during formalization of Kyriakos Lotidis,
Panayotis Mertikopoulos, Nicholas Bambos, and Jose Blanchet, *Robust equilibria in continuous games:
From strategic to dynamic robustness* (`arXiv:2512.08138v1`). Each item is a locally repairable
discrepancy; for each one, `Papers/arxiv-2512.08138/` proves both a counterexample to the literal
unqualified statement and the sharp amended statement (plus all downstream results).

---

### 1. Proposition (`prop:SPSA`) — $C^1$ regularity alone does not yield $O(\delta_n)$ SPSA bias

- **Source location**: `Appendix/App-Mirror.tex:165-174` (`arXiv:2512.08138v1`).
- **Source statement**: Standing assumptions specify only $C^1$ payoffs $u_i$ (`Body/Prelims.tex`),
  while Proposition (`prop:SPSA`) claims $\|\mathbb{E}[\hat v_n \mid \mathcal{F}_n] - v(x_n)\|_* =
  O(\delta_n)$ for the one-point SPSA estimator (`eq:SPSA`).
- **Note**: On a compact convex action space, $C^1$ regularity of $u_i$ implies uniform
  continuity of $\nabla u_i$, which yields $o(1)$ bias as $\delta \to 0$, but not $O(\delta)$.
  For $u(x) = \frac{2}{3} \max(x, 0)^{3/2}$ on $X = [0, 1]$ (which is $C^1$ on $\mathbb{R}$ with
  $\frac{1}{2}$-Hölder derivative $\sqrt{\max(x, 0)}$), the SPSA bias at $x = 0$ is
  $\Theta(\sqrt{\delta})$ rather than $O(\delta)$.
- **Formal counterexample**: `Papers.arxiv_2512_08138.exists_spsa_c1_bias_counterexample`
  (`Papers/arxiv-2512.08138/SpsaEstimator.lean`).
- **Formalization**: Assuming Lipschitz continuity of the payoff gradients $\nabla u_i$ on the
  feasible set $\mathcal{X}$ (i.e., $C^{1,1}$ payoffs), the bias satisfies
  $\|\mathbb{E}[\hat v_n \mid \mathcal{F}_n] - v^{\mathrm{tan}}(x_n)\| \le C_1 \delta_n$ and
  $\|\hat v_n\| \le C_2 / \delta_n$ (`ContinuousGame.norm_condExp_spsaEstimate_sub_le`,
  `ContinuousGame.exists_norm_spsaEstimate_le`), and all downstream payoff-based convergence and
  rate results in `ConvergenceSPSA.lean` (`thm:SPSA`) follow cleanly.

---

### 2. Proposition (`prop:noneq`) — Deterministic FTRL limits are variational-inequality solutions, not necessarily local Nash equilibria without concavity

- **Source location**: `Body/Dynamic.tex:13-17` and `Appendix/App-Dynamic.tex:153-182`
  (`arXiv:2512.08138v1`).
- **Source statement**: Proposition (`prop:noneq`) states that if deterministic FTRL
  ($\hat v_n = v(x_n)$) converges to $\bar x \in \mathcal{X}$, then $\bar x$ is a (Nash)
  equilibrium of $\mathcal{G}$, and the proof in `Appendix/App-Dynamic.tex:155` asserts that if
  $\bar x$ is not an equilibrium then there exists $p \in \mathcal{X}$ with
  $\langle v(\bar x), p - \bar x \rangle > 0$.
- **Note**: The first-order variational condition
  $\langle v(\bar x), p - \bar x \rangle \le 0$ for all $p \in \mathcal{X}$ is equivalent to
  (global or local) Nash equilibrium when each player's payoff is individually concave in their own
  action, but in general non-concave continuous games it is strictly weaker (critical / Stampacchia
  VI points include local minima and saddle points). For example, the single-player game with
  $u(x) = x^2$ on $X = [-1, 1]$ has $v(0) = 0$, so deterministic FTRL initialized at $y_0 = 0$
  stays identically at $x_n = 0$, which converges to $0$ even though $0$ is a strict global minimizer
  and not a local Nash equilibrium.
- **Formal counterexample**:
  `Papers.arxiv_2512_08138.exists_tendsto_ftrlPrimalDet_not_isLocalNashEquilibrium`
  (`Papers/arxiv-2512.08138/Impossibility.lean`).
- **Formalization**: Any limit $\bar x$ of deterministic FTRL satisfies the Stampacchia variational
  inequality (`ContinuousGame.isStampacchiaVI_of_tendsto_ftrlPrimalDet`); consequently, when the
  game is individually concave, $\bar x$ is a Nash equilibrium
  (`ContinuousGame.isNashEquilibrium_of_tendsto_ftrlPrimalDet`,
  `ContinuousGame.isLocalNashEquilibrium_of_tendsto_ftrlPrimalDet_of_concave`).

---

### 3. Auxiliary Lemma (`PIUNIQ`) — Uniqueness of parallel-projected subgradients at a relative-interior point requires differentiability along `affineSpan ℝ X`

- **Source location**: `Appendix/App-Dynamic.tex:215-218` (`arXiv:2512.08138v1`).
- **Source statement**: For $x_0 \in \mathrm{relint}(\mathcal{X})$ and
  $y, y' \in \partial h(x_0)$, the parallel projection $\Pi$ onto $\mathcal{P}^\perp$ satisfies
  $\Pi y \in \partial h(x_0)$ and $\Pi y = \Pi y'$.
- **Note**: Standing assumptions require only that the regularizer $h$ is continuous and
  strongly convex on $\mathcal{X}$, without assuming differentiability on $\mathrm{relint}(\mathcal{X})$.
  A continuous strongly convex regularizer can have a kink at an interior point: for
  $h(x) = |x - \frac{1}{2}| + \frac{1}{2} x^2$ on $X = [0, 1]$, we have
  $x_0 = \frac{1}{2} \in \mathrm{relint}(X)$ and $0, 1 \in \partial h(\frac{1}{2})$ with
  $\Pi(0) = 0 \ne 1 = \Pi(1)$.
- **Formal counterexample**:
  `Papers.arxiv_2512_08138.exists_mem_intrinsicInterior_parProj_ne_of_nonsmooth`
  (`Papers/arxiv-2512.08138/Impossibility.lean`).
- **Formalization**: Assuming $h$ is differentiable at $x_0$ along $\mathrm{affineSpan}\,\mathbb{R}\,X$
  (equivalently, $\partial h$ is single-valued modulo $\mathcal{P}$ at $x_0$, as holds for smooth
  regularizers on $\mathrm{relint}(\mathcal{X})$), we obtain both $\Pi y \in \partial h(x_0)$
  (`parProj_mem_regSubdiff`) and $\Pi y = \Pi y'$ (`parProj_eq_of_mem_regSubdiff`), as well as
  continuity of $\Pi y_n \to \Pi y^*$ along convergent sequences (`tendsto_parProj_of_mem_regSubdiff`)
  needed for Proposition (`prop:lim-interior`).

---

### 4. Lemma (`lem:farkas`) — Polyhedral active-coordinate separation requires identically zero coordinates to be included in $I$ (plus minor notation typos)

- **Source location**: `Appendix/App-Dynamic.tex:127-139` (`arXiv:2512.08138v1`).
- **Source statement**: For $\mathcal{X} = \{x \in \mathbb{R}^d : Ax = b,\, x \ge 0\}$ (written with
  a minor dimension typo "$b \in \mathbb{R}^d$" instead of $b \in \mathbb{R}^m$, and a trailing
  incomplete sentence "Then, there exists" on line 137), for every $x^* \in \mathcal{X}$ with
  active set $I^* = \{i : x^*_i = 0\}$, there exists $c \ge 1$ such that for every
  $I \subseteq I^*$, either (i) $I \ne \emptyset$ and some $i \in I^* \setminus I$ satisfies
  $x_i \le c \max_{j \in I} x_j$ on $\mathcal{X}$, or (ii) there exists $z \in \ker(A)$ with
  $\|z\| \le c$, $z_i = 0$ for $i \in I$, and $1 \le z_i \le c$ for $i \in I^* \setminus I$.
- **Note**: When $\mathcal{X}$ has a coordinate that is identically zero on all of
  $\mathcal{X}$, taking $I = \emptyset \subseteq I^*$ does not satisfy (i) (which requires $I \ne \emptyset$)
  or (ii) (since every $z \in \ker(A)$ must vanish on that coordinate, contradicting
  $z_i \ge 1$). Concretely, on the non-degenerate 1-dimensional polyhedron
  $\mathcal{X} = \{(0, 0, t, 1 - t) : t \in [0, 1]\} \subset \mathbb{R}^4$ defined by
  $x_1 = 0$, $x_2 = 0$, $x_3 + x_4 = 1$, $x \ge 0$, at $x^* = (0, 0, 0, 1)$ with active set
  $I^* = \{1, 2, 3\}$ and $I = \emptyset \subseteq I^*$, both branches fail for every $c \in \mathbb{R}$.
- **Formal counterexample**:
  `Papers.arxiv_2512_08138.exists_polyhedral_separation_counterexample_empty`
  (`Papers/arxiv-2512.08138/PolyhedralSeparation.lean`).
- **Formalization**: Assuming $I$ contains the identically-zero coordinates of $\mathcal{X}$, i.e.,
  $\mathrm{identZeroCoords}(\mathcal{X}) \subseteq I \subseteq \mathrm{activeCoords}(x^*)$ (and
  $b \in \mathbb{R}^m$), the dichotomy holds (`polyhedral_active_separation`), and the inductive
  consequence needed in the proof of Theorem (`thm:rate`) holds without losing generality
  (`activeCoords_forall_of_polyhedral_separation`, `DecomposableKernels.lean`,
  `ConvergenceRates.lean`).

---

### 5. Remark on Mirror Descent / SGA (`Body/Dynamic.tex:122`) — Noise amplitude $\pm 1$ leaves `x_n = 1` invariant under projected SGA

- **Source location**: `Body/Dynamic.tex:115-122` (`arXiv:2512.08138v1`).
- **Source statement**: For $u(x) = x$ on $X = [0, 1]$ with robust equilibrium $x^* = 1$, projected
  stochastic gradient ascent (`eq:SGA`) $x_{n+1} = \Pi_{[0,1]}(x_n + \gamma \hat v_n)$ is stated
  with $\hat v_n = 1 + U_n$ where $U_n \in \{-1, +1\}$ are i.i.d. Rademacher variables, and it is
  claimed that if $x_n = 1$ then $x_{n+1} = 1 - \gamma$ with probability $1/2$, preventing
  convergence to $1$ almost surely.
- **Note**: When $U_n \in \{-1, +1\}$, the signal satisfies $\hat v_n = 1 + U_n \in \{0, 2\}
  \ge 0$, so $x_{n+1} = \Pi_{[0,1]}(x_n + \gamma \hat v_n)$ is non-decreasing and keeps $x_n = 1$
  invariant; in fact, from any $x_0 \in [0, 1]$ and $\gamma > 0$, `SGA` with $U_n = \pm 1$
  converges to $1$ with probability $1$ (reaching $1$ in finitely many steps).
- **Formal counterexample**:
  `Papers.arxiv_2512_08138.measure_tendsto_sgaUnitInterval_unit_bernoulli_eq_one`
  (`Papers/arxiv-2512.08138/MirrorDescentContrast.lean`).
- **Formalization**: Taking symmetric Bernoulli noise $U_n \in \{-a, +a\}$ with any amplitude
  $a > 1$ (e.g., $a = 2$, so $\hat v_n = 1 - a < 0$ with probability $1/2$; for $a = 2$,
  $x_{n+1} = 1 - \gamma$ from $x_n = 1$ when $0 \le \gamma \le 1$), the second Borel–Cantelli lemma
  gives $\mathbb{P}(\lim_{n \to \infty} x_n = 1) = 0$ for every $x_0 \in [0, 1]$ and $\gamma > 0$
  (`measure_tendsto_sgaUnitInterval_bernoulli_eq_zero`,
  `exists_bernoulli_sgaUnitInterval_contrast`).

## Source & Attribution

- **Title**: *Robust equilibria in continuous games: From strategic to dynamic robustness*
- **Author(s)**: Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, Jose Blanchet
- **Copyright**: Copyright © 2025 Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, Jose Blanchet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08138 (`arXiv:2512.08138v1`); arXiv cs.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

- **Axioms**: Every declaration in `Papers/arxiv-2512.08138/` and the accompanying `PaperLib/`
  modules depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  zero megatheorems and zero conjecture axioms.
- **Coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, examples,
  and remarks of `arXiv:2512.08138v1` are formalized inside `namespace Papers.arxiv_2512_08138`
  and exported via `Papers/arxiv-2512.08138.lean`. Figures in the source preprint (`fig:dynamics`)
  are illustrative simulation plots only; no mathematical definitions or proofs depend on figures.
- **Minor repairable source discrepancies**: Five minor discrepancies in `arXiv:2512.08138v1` were
  identified during formalization (`prop:SPSA`, `prop:noneq`, `PIUNIQ`, `lem:farkas`, and the `SGA`
  remark). For every one, both a counterexample to the literal statement and the sharp repaired
  theorem (along with all downstream results) are proved; see [Formalization Notes](#formalization-notes) for details.
  In addition, Proposition (`prop:lim-interior`) tacitly assumes the feasible set is not a
  singleton (`exists_singleton_tendsto_ftrlPrimalSFO_eq_one` notes the trivial singleton case), and
  Theorem (`thm:rate`) holds almost surely on `{x_n → x*}`
  (`exists_sample_path_tendsto_logit_not_exp_rate` illustrates a null-measure sample path).

## Reusable `PaperLib` Modules

Three paper-independent Markov-chain modules were added to `PaperLib/` to support the
boundary-equilibrium dichotomy (`thm:lamperti` / `prop:lim-boundary`) under standard Lean axioms:

- `PaperLib/Probability/MarkovChain/LyapunovLocalization.lean`: Stopping-time localization and
  optional-stopping supermartingale bounds for real-valued discrete-time stochastic processes.
- `PaperLib/Probability/MarkovChain/LampertiRecurrence.lean`: Lamperti's recurrence criterion
  (`ProbabilityTheory.ae_frequently_lampertiDriftProcess_le`,
  `ProbabilityTheory.measureReal_tendsto_lampertiDriftProcess_atTop_eq_zero`): a nonnegative
  additive-drift process $X_{n+1} = \max(0, X_n + f(X_n) + \xi_n)$ with i.i.d. zero-mean noise
  having bounded $p$-th moment ($p > 2$) and drift $f(x) \le \sigma^2 / (2x)$ almost surely does
  not diverge to $+\infty$.
- `PaperLib/Probability/MarkovChain/LampertiDrift.lean`: Lamperti's transience/escape criterion
  (`ProbabilityTheory.ae_tendsto_lampertiDriftProcess_atTop_of_nonneg`,
  `ProbabilityTheory.ae_tendsto_lampertiDriftProcess_atTop_of_unbounded`): when $f(x) \ge c / (2x)$
  for some $c > \sigma^2$, the process diverges to $+\infty$ almost surely.

## Module Map (`Papers/arxiv-2512.08138/`)

| Module | Contents |
|:--- |:--- |
| `GamesAndEquilibria.lean` | `ContinuousGame` on `PiLp 2 E`, Nash & local Nash equilibria, Stampacchia VI, individual concavity, and uniform payoff-distance instability (`ex:collapse-1`, `ex:collapse-2`). |
| `StrategicRobustness.lean` | Tangent/polar cones, gradient-distance metric, `IsStrategicallyRobust` (`def:strat-robust`), TFAE geometric characterization (`thm:geometry`), and finitely generated cone cover (`lem:cone`). |
| `MartingaleBounds.lean` | Doob's maximal inequality (`thm:Doob`), discrete Burkholder–Davis–Gundy inequality (`thm:BDG`), and rescaled martingale tail bounds (`lem:BDG`). |
| `SpsaEstimator.lean` | One-point SPSA gradient estimator (`eq:SPSA`), norm & bias bounds (`prop:SPSA`), and $C^1$ counterexample. |
| `PolyhedralSeparation.lean` | Polyhedral active-coordinate separation lemma (`lem:farkas`) and empty-set counterexample. |
| `MirrorMaps.lean` | Strongly convex `Regularizer`, `mirrorMap`, `proxDom`, `IsSteep`/`IsNonSteep`, product regularizers, and dual sublevel convergence (`prop:aux-conv`). |
| `MirrorExamples.lean` | Euclidean (`ex:euclidean`), entropic/logit (`ex:logit`), and negative square-root regularizers on simplices and `[0, 1]`. |
| `Impossibility.lean` | FTRL recursion (`eq:FTRL`), deterministic FTRL limit characterization (`prop:noneq`), polar/parallel projection (`lem:polar`, `PIUNIQ`), and a.s. divergence from relative interior equilibria (`prop:lim-interior`). |
| `MirrorDescentContrast.lean` | Mirror descent (`eq:MD`), equivalence with FTRL for steep regularizers, and projected SGA (`eq:SGA`) on `[0, 1]`. |
| `ConvergenceSFO.lean` | High-probability local convergence of constant-step-size FTRL under stochastic first-order feedback (`thm:sfo`). |
| `DecomposableKernels.lean` | `DecomposableKernel`, rate function `rateFun`, steepness, and deterministic polyhedral drift rate bounds. |
| `ConvergenceRates.lean` | Explicit almost-sure convergence rates (`thm:rate`), end-to-end SFO polyhedral & simplex-logit rate theorems, and Gaussian null-event witness. |
| `SpsaDynamics.lean` | SPSA-driven FTRL dynamics, lifted dual process, bias/noise schedules, and growing-variance martingale tail bounds. |
| `ConvergenceSPSA.lean` | High-probability local convergence and polyhedral/logit rates under payoff-based SPSA feedback (`thm:SPSA`) + concrete probability-space witness. |
| `BoundaryConverse.lean` | Non-robust boundary equilibrium convergence/non-convergence dichotomy (`prop:lim-boundary`, `cl:dom-1`, `cl:dom-2`) + Gaussian witness. |

## Paper-to-Lean Correspondence

All paper declarations below are in `namespace Papers.arxiv_2512_08138` unless prefixed with
`PaperLib` or `ProbabilityTheory`.

| Paper Reference (`arXiv:2512.08138v1`) | Lean Declaration(s) |
|:--- |:--- |
| Continuous games, Nash & local Nash equilibria (`Body/Prelims.tex`) | `ContinuousGame`, `ContinuousGame.IsNashEquilibrium`, `ContinuousGame.IsLocalNashEquilibrium`, `ContinuousGame.IsStampacchiaVI`, `ContinuousGame.exists_isNashEquilibrium_of_isIndividuallyConcave` |
| Example (`ex:euclidean`, `Body/Prelims.tex:141`) | `euclideanReg`, `euclideanRegularizer`, `mirrorMap_euclideanRegularizer`, `isNonSteep_euclideanReg` |
| Example (`ex:logit`, `Body/Prelims.tex:153`) | `simplexSet`, `entropicReg`, `entropicRegularizer`, `logitMap`, `mirrorMap_entropicRegularizer`, `isSteep_entropicReg` |
| Uniform-distance instability & Examples 3–4 (`Body/Strategic.tex`) | `ContinuousGame.uniformGameDist`, `uniformGameDist_collapseGameOne`, `not_isLocalNashEquilibrium_collapseGameOne`, `uniformGameDist_collapseGameTwo`, `not_isLocalNashEquilibrium_collapseGameTwo`, `exists_uniformGameDist_lt_not_isLocalNashEquilibrium` |
| Definition (`def:strat-robust`, `Body/Strategic.tex:125`) | `ContinuousGame.gradGameDist`, `ContinuousGame.IsStrategicallyRobust` |
| Theorem (`thm:geometry`, `Body/Strategic.tex:160`) | `ContinuousGame.isStrategicallyRobust_tfae`, `ContinuousGame.isStrategicallyRobust_tfae_normalCone`, `ContinuousGame.isStrategicallyRobust_iff_mem_interior_normalCone`, `ContinuousGame.not_isStrategicallyRobust_of_mem_intrinsicInterior` |
| Proposition (`prop:noneq`, `Body/Dynamic.tex:14`) | `ContinuousGame.isStampacchiaVI_of_tendsto_ftrlPrimalDet`, `ContinuousGame.isNashEquilibrium_of_tendsto_ftrlPrimalDet`, `ContinuousGame.isLocalNashEquilibrium_of_tendsto_ftrlPrimalDet_of_concave`, `exists_tendsto_ftrlPrimalDet_not_isLocalNashEquilibrium` |
| Proposition (`prop:lim-interior`, `Body/Dynamic.tex:25`) + Remark | `ContinuousGame.measure_tendsto_ftrlPrimalSFO_eq_zero`, `ContinuousGame.measureReal_tendsto_ftrlPrimalSFO_eq_zero`, `ContinuousGame.measure_tendsto_ftrlPrimalSFO_eq_zero_of_dir_var_pos` |
| Theorem (`thm:sfo`, `Body/Dynamic.tex:55`) | `tendsto_sfoPlay_high_prob`, `tendsto_sfoPlay_high_prob_nhdsWithin_proxDom`, `tendsto_sfoPlay_high_prob_of_moment_bound`, `tendsto_sfoPlay_high_prob_nhdsWithin_proxDom_of_moment_bound` |
| Theorem (`thm:rate`, `Body/Dynamic.tex:81`) + Logit Remark | `DecomposableKernel`, `DecomposableKernel.rateFun`, `ae_rate_sfoPlay_of_polyhedral`, `ae_two_sided_rate_sfoPlay_of_polyhedral`, `ae_exp_rate_sfoPlay_of_simplex_logit`, `ContinuousGame.ae_rate_of_tendsto_and_sublinear_noise`, `ContinuousGame.ae_two_sided_rate_of_tendsto_and_sublinear_noise`, `ContinuousGame.ae_exp_rate_of_tendsto_simplex_logit`, `exists_sample_path_tendsto_logit_not_exp_rate` |
| Mirror Descent / SGA Remark (`eq:MD`, `eq:SGA`, `Body/Dynamic.tex:110-126`) | `mirrorDescentSeq`, `mirrorDescentSeq_eq_ftrlPrimal_of_isSteep`, `mirrorDescentSeq_unitIntervalEuclidean_eq_sgaUnitInterval`, `measure_tendsto_sgaUnitInterval_unit_bernoulli_eq_one`, `measure_tendsto_sgaUnitInterval_bernoulli_eq_zero`, `exists_bernoulli_sgaUnitInterval_contrast` |
| Theorem (`thm:SPSA`, `Body/Dynamic.tex:140`) | `tendsto_spsaPlay_high_prob`, `tendsto_spsaPlay_high_prob_nhdsWithin_proxDom`, `ae_rate_spsaPlay_of_polyhedral`, `ae_two_sided_rate_spsaPlay_of_polyhedral`, `ae_exp_rate_spsaPlay_of_simplex_logit`, `exists_spsa_convergence_witness` |
| Proposition (`prop:lim-boundary`, `Body/Dynamic.tex:197`) + Claims (`cl:dom-1`, `cl:dom-2`) | `boundaryConverseGame`, `not_isStrategicallyRobust_zero_boundaryConverseGame`, `entropicBoundaryDom_ge`, `measure_tendsto_ftrlPrimalSFO_entropic_eq_zero`, `sqrtBoundaryDom_ge`, `measure_tendsto_ftrlPrimalSFO_sqrt_eq_one`, `prop_lim_boundary_dichotomy`, `exists_boundaryConverse_gaussian_witness` |
| Lemma (`lem:cone`, `Appendix/App-Mirror.tex:86`) | `exists_fgCone_interior_subset_interior`, `exists_finset_unit_tangentCone_subset_hull_and_neg_inner` |
| Proposition (`prop:aux-conv`, `Appendix/App-Dynamic.tex:17`) | `Regularizer.tendsto_mirrorMap_of_tendsto_inner_atBot`, `Regularizer.exists_sublevel_norm_mirrorMap_sub_lt` |
| Proposition (`prop:SPSA`, `Appendix/App-Mirror.tex:166`) | `ContinuousGame.exists_norm_spsaEstimate_le`, `ContinuousGame.norm_condExp_spsaEstimate_sub_le`, `exists_spsa_c1_bias_counterexample` |
| Theorem (`thm:Doob`, `Appendix/App-Mirror.tex:210`) | `prob_partialSups_norm_gt_le`, `prob_partialSups_abs_gt_le`, `prob_partialSups_gt_le_doob_l1` |
| Theorem (`thm:BDG`, `Appendix/App-Mirror.tex:221`) | `integral_abs_martingale_rpow_le` |
| Lemma (`lem:BDG`, `Appendix/App-Dynamic.tex:79`) | `prob_partialSups_rescaled_martingale_gt_le`, `prob_partialSups_inner_rescaled_martingale_gt_le`, `prob_partialSups_norm_rescaled_martingale_gt_le` |
| Theorem (`thm:lamperti`, `Appendix/App-Mirror.tex:229`) | `ProbabilityTheory.ae_frequently_lampertiDriftProcess_le`, `ProbabilityTheory.measureReal_tendsto_lampertiDriftProcess_atTop_eq_zero`, `ProbabilityTheory.ae_tendsto_lampertiDriftProcess_atTop_of_nonneg`, `ProbabilityTheory.ae_tendsto_lampertiDriftProcess_atTop_of_unbounded` (`PaperLib/Probability/MarkovChain/{LampertiRecurrence,LampertiDrift}.lean`) |
| Lemma (`lem:farkas`, `Appendix/App-Dynamic.tex:128`) | `polyhedral_active_separation`, `activeCoords_forall_of_polyhedral_separation`, `exists_polyhedral_separation_counterexample_empty` |
| Lemmas (`lem:polar`, `PIUNIQ`, `Appendix/App-Dynamic.tex:205,215`) | `perpSpace_coe_eq_polarCone_of_mem_intrinsicInterior`, `parProj_mem_regSubdiff`, `parProj_eq_of_mem_regSubdiff`, `tendsto_parProj_of_mem_regSubdiff`, `exists_mem_intrinsicInterior_parProj_ne_of_nonsmooth` |
