# Formalization of *Nonstationary nonzero-sum Markov games under a probability criterion*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source evaluated: `N-Nonzero-Probability-Game-WG-v15.tex` (`arXiv:2505.10126v1`). The three items below identify claims in the compiled TeX that fail as literally stated under the paper's standing assumptions, together with compiling counterexamples and amended formulations in `Papers/arxiv_2505_10126/`.

---

### 1. Stage-$n$ ($n \ge 1$) claims on unreachable states under Assumption A

- **Compiled location**: Section 3, Assumption A, Theorem 1(b)–(c) (lines 413–640), Lemma 1 (lines 645–672), and Section 4, Theorem 2(a)–(b) (lines 683–858).
- **Issue**: Assumption A imposes $\mathbb{P}_\gamma^{\bm{\pi}}(\tau_D^n < \infty \mid H_n = h_n) = 1$ only on histories $h_n \in \mathbb{H}_n$ with $\mathbb{P}_\gamma^{\bm{\pi}}(H_n = h_n) > 0$. Because the initial distribution $\gamma$ is supported on $S_0 \times \mathbb{Q}^N$, any state $i \in S_n \setminus D$ ($n \ge 1$) that is unreachable from $S_0$ under all policies and action profiles has $\mathbb{P}_\gamma^{\bm{\pi}}(X_n = i) = 0$ for all $\gamma, \bm{\pi}$, leaving transitions out of $i$ completely unconstrained by Assumption A. For example, $i$ may have a deterministic self-loop ($p_m(i \mid i, \bm{a}) = 1$). Consequently, when evaluated on $(S_n \setminus D) \times \mathbb{Q}^N$ at unreachable $(n, i)$:
  - Comparison inequalities **Theorem 1(b)** and uniqueness in **Theorem 1(c)** fail ($u_n \equiv 1$ solves the Bellman equations on the self-loop while $F_n^k(i, \bm{\lambda}, \bm{\pi}) = 0$ for $\lambda^k > 0$).
  - Continuity in **Lemma 1** fails (mixing even $\epsilon > 0$ toward an exit action drops $F_1^0$ discontinuously from $0$ to $1$ on a deterministic Markov family converging to the stay-put policy).
  - Uniqueness in **Theorem 2(a)** (Eq. (19)) fails ($u_n \equiv 1$ satisfies the Bellman optimality equations, whereas $\hat{F}_1^0$ equals $1$ at $(2, \bm{\lambda})$ when exiting is available, so an intermediate Bellman solution also exists — here `stayBellmanSolution` has value $0 < 1$ on player $0$).
  - Note: **Theorem 1(a)** (at $n = 0$), the Bellman identity $F_n^k = T_{n,k}^{\bm{\phi}_n} F_{n+1}^k$ in **Theorem 1(c)**, and Nash equilibrium existence on $S_0 \times \mathbb{Q}^N$ in **Theorem 2(c)** still hold unconditionally under Assumption A.
- **Counterexample (`UnreachableStates.lean`)**: `unreachableStateGame` ($N = 2$, $S_0 = \{0, 1\}$, $S_{n+1} = \{0, 1, 2\}$, $D = \{0\}$; states $0, 1$ jump deterministically to $0 \in D$ in one step, while unreachable state $2 \in S_{n+1} \setminus D$ loops to $2$ on `false` and jumps to $0$ with reward $1$ on `true`) satisfies all standing hypotheses and `AssumptionA` (`unreachableStateGame_assumptionA`), yet violates:
  - Theorem 1(b)–(c) uniqueness (`theorem1bc_unreachable_counterexample`);
  - Lemma 1 continuity at stage $1$, state $2$ (`lemma1_unreachable_counterexample`);
  - Theorem 2(a) uniqueness (`theorem2a_uniqueness_unreachable_counterexample`).
- **Repairs**: All affected theorems hold cleanly under either of two natural repairs:
  1. Restrict stage-$n$ statements to states **reachable from $S_0$** (`IsReachableState`, used in `comparison_markov_le_of_isReachableState`, `comparison_markov_ge_of_isReachableState`, `eq_markovValue_of_bellman_of_isReachableState`, `continuous_markovValue_of_isReachableState`, `uniformContinuous_markovValue_of_isReachableState`, `theorem2a_of_isReachableState`, `theorem2b_of_isReachableState`).
  2. Strengthen Assumption A to require almost-sure finite hitting $\tau_D^n < \infty$ from every stage-$n$ initial state (`AssumptionATraj`, which holds whenever a summable minorization like Proposition 1 or Assumption B holds, giving `comparison_markov_le`, `comparison_markov_ge`, `eq_markovValue_of_bellman`, `continuous_markovValue`, `theorem2a_of_assumptionATraj`, `theorem2b_of_assumptionATraj`).

---

### 2. Algorithm A (Step-I/Step-II) and Theorem 3 finiteness / cardinality formula

- **Compiled location**: Section 5, Table for Algorithm A (lines 1065–1115) and Theorem 3 (lines 1120–1223).
- **Issues**:
  1. **Unbound index & possibly unbounded action cardinalities**: Step-I defines $K = \bigl[\frac{10 T(\epsilon) N \prod_{k \in I} (\max_{n \le T(\epsilon)} |A_n^k|)}{\epsilon}\bigr]^+ + 1$ using $|A_n^k|$ (unindexed by $i \in S_n \setminus D$), and Theorem 3 states $G(\epsilon) := \prod_{n=0}^{T(\epsilon)} (K + 1)^{\prod_{k \in I} |A_n^k(i)|}$ with free $i$. Because $S_n$ is denumerable (possibly infinite), a uniform finite bound $A_{\max}^k \ge |A_n^k(i)|$ for $n \le T(\epsilon)$, $i \in S_n \setminus D$ is needed for $K$ and the perturbation bound `(A3)`–`(A5)` to be finite.
  2. **Incorrect exponent at fixed $(n, i, \bm{\lambda})$**: At line 1218, the number of grid choices for player $k$ at fixed $(n, i, \bm{\lambda})$ is at most $(K + 1)^{|A_n^k(i)|}$, so the number of joint grid vectors $(\phi_{n,1}, \dots, \phi_{n,N})$ at $(n, i, \bm{\lambda})$ is bounded by $\prod_{k \in I} (K + 1)^{|A_n^k(i)|} = (K + 1)^{\sum_{k \in I} |A_n^k(i)|}$, rather than $(K + 1)^{\prod_{k \in I} |A_n^k(i)|}$ (which is strictly smaller for $N = 2, |A^1| = 1, |A^2| = 2$, where $K + 1 < (K + 1)^3$ whenever $K \ge 1$). Moreover, $G(\epsilon)$ omits the product over $(i, \bm{\lambda}) \in (S_n \setminus D) \times \mathbb{Q}^N$.
  3. **Infinite full Step-II search space**: Step-II assigns $1/K$-grid distributions at *every* $(i, \bm{\lambda}) \in (S_n \setminus D) \times \mathbb{Q}^N$ for $0 \le n \le T(\epsilon)$, and Step-III(c) checks stopping criterion `(c-1*)` over all $(S_0 \setminus D) \times \mathbb{Q}^N$. Because $\mathbb{Q}^N$ is infinite whenever $N \ge 1$, the full Step-II grid-policy space is infinite (`stepII_gridPolicy_infinite_of_nonempty`, witnessed even on the minimal finite game `stepIIWitnessGame` satisfying `AssumptionB (1 / 2)`), so blind enumeration cannot terminate in finitely many steps $G(\epsilon)$.
- **Counterexample (`Algorithm.lean`)**: `stepII_gridPolicy_infinite_of_nonempty` and `stepIIWitnessGame_assumptionB_and_infinite` prove `Infinite (StepIIGridPolicySpace T K)` for every $T \ge 0$ and $K \ge 1$ on `stepIIWitnessGame`.
- **Repairs (`Algorithm.lean`, `InsuranceExample.lean`)**:
  - Under `HasUniformTargetLowerBound β` and a uniform action-count bound `Amax`, stopping rule `(c-1*)` implies $\epsilon$-Nash (`isEpsNashEquilibrium_of_algoStop`) and a global $1/K$-grid solution exists (`exists_grid_algoStop_and_isEpsNashEquilibrium`).
  - Under one-step finite transition support (automatic when $S_n$ is finite), any finite query set $W_0 \subseteq (S_0 \setminus D) \times \mathbb{Q}^N$ extends to a finite transition-closed evaluation window $W = \{W_n\}_{n \le T(\epsilon)}$ (`exists_closedEvalWindow_of_finiteSupport`). Over $W$, the table space `GridWindowTable W T K` is genuinely finite with cardinality $\le \prod_{n=0}^{T} \prod_{(i,\bm{\lambda}) \in W_n} \prod_{k \in I} (K+1)^{|A_n^k(i)|}$ (`card_gridWindowTable_le`), and exhaustive finite search finds a grid policy satisfying `(c-1*)` and $\epsilon$-optimality on all initial queries in $W_0$ (`exists_finite_gridSearch_on_window`, instantiated on Example 2 in `insuranceGame_finite_gridSearch_point_one`).

---

### 3. Proposition 2(b) insufficient hypothesis for Condition C

- **Compiled location**: Section 6, Example 1, Proposition 2(b) (lines 1286–1302).
- **Issue**: Proposition 2(b) claims that under bounded capacities $M_n^k \le M_*^k < \infty$, conditions `(b1)` ($\inf_{n \ge 0} q_n^1(M_n^1) > 0$) and `(b2)` ($\sum_{n \ge 0} \sum_{m \ge M_n^k}^{\infty} \hat{q}_n^k(m) = \infty$ for $k = 2, 3$) imply Condition C ($\sum_{n=0}^{\infty} \beta_n = \infty$, where $\beta_n = q_n^1(M_n^1) s_2(n) s_3(n)$ and $s_k(n) := \sum_{m \ge M_n^k}^{\infty} \hat{q}_n^k(m)$). Wait-time tail series that each diverge individually need not have a divergent product: if $s_2(n) \asymp \frac{1}{n+1}$ and $s_3(n) \asymp \frac{1}{n+1}$, then $\sum_n s_2(n) = \infty$ and $\sum_n s_3(n) = \infty$, whereas $\beta_n \asymp \frac{1}{(n+1)^2}$ is summable.
- **Counterexample (`EnergyExample.lean`)**: `prop2bCounterexampleEnergyGame` sets $M_n^k = 1$, $q_n^1(1) = 1/2$, $g_n^k(0) = g_n^k(1) = 1/2$, and $q_n^k(m) = \frac{1/2}{(n+m)(n+m+1)}$ for $m \ge 1$ ($k = 2, 3$). Theorem `energyGame_prop2b_counterexample` proves that $M_n^k \le 1$, `(b1)`, the paper's special-case hypotheses for `(b2)`, and both divergences in `(b2)` hold, yet $\beta_n \le \frac{1}{8(n+1)^2}$ is summable, so Condition C fails.
- **Repairs (`EnergyExample.lean`)**: Requiring divergence of the product $\sum_{n=0}^{\infty} s_2(n) s_3(n) = \infty$ alongside $\inf_n q_n^1(M_n^1) > 0$ implies Condition C (`proposition2_b_repaired`); in particular, Condition C holds whenever one factor $s_k$ is bounded away from $0$ and the other diverges (`proposition2_b_repaired_of_inf_pos_left`, `proposition2_b_repaired_of_inf_pos_right`).

## Source & Attribution

- **Title**: *Nonstationary nonzero-sum Markov games under a probability criterion*
- **Author(s)**: Xin Guo, Xin Wen
- **Copyright**: Copyright © 2025 Xin Guo, Xin Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.10126 (`arXiv:2505.10126v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `N-Nonzero-Probability-Game-WG-v15.tex` (`arXiv:2505.10126v1`, 1,588 compiled lines up to `\end{document}`, excluding `%`-commented draft lines 859–1001).
- **Mathematical repairs & scope boundaries**:
  - Three compiled statements in the paper require additional hypotheses as written (full counterexamples and amended theorems are formalized and documented in `## Formalization Notes`):
    1. Stage-$n$ ($n \ge 1$) claims under Assumption A in **Theorem 1(b)–(c)**, **Lemma 1**, and **Theorem 2(a)–(b)** hold on all states **reachable from $S_0$** (`IsReachableState`), or unconditionally when `AssumptionA` is strengthened to prefix-invariant finite hitting (`AssumptionATraj`). **Theorem 1(a)** and **Theorem 2(c)** (existence of a Nash equilibrium on $S_0 \times \mathbb{Q}^N$) hold unconditionally under `AssumptionA`.
    2. **Algorithm A (Step-I/Step-II)** and **Theorem 3** require uniform finite action-count bounds ($A_{\max}^k$) and restriction to finite **closed evaluation windows** (`GridWindowTable`) in place of enumerating all Markov policies over $(S_n \setminus D) \times \mathbb{Q}^N$.
    3. **Proposition 2(b)** requires divergence of the product $\sum_{n=0}^{\infty} s_2(n) s_3(n)$ (or a uniform positive lower bound on one of the two factors alongside divergence of the other).
  - In **Example 2** (Section 6), Assumption B ($\beta = 0.4$), Nash equilibrium existence, all ten Table 1 horizon lengths $T(\epsilon)$ ($\epsilon \in \{0.1, \dots, 1.0\}$), $K(0.1) = 8001$, global $\epsilon$-Nash grid existence, and finite closed-window search at $(1, (2, 3))$ are formally verified. **Figure 1** (`f1.eps`, not present in the source archive) and **Table 2** (empirical numerical solver output) are numerical experiment displays outside formal theorem scope.

## Module Map

All declarations reside strictly inside `namespace Papers.arxiv_2505_10126` and are exported through [`Papers/arxiv_2505_10126.lean`](Papers/arxiv_2505_10126/).

| Module | Paper Section / Content | Key Lean Declarations |
| --- | --- | --- |
| [`Model.lean`](Papers/arxiv_2505_10126/Model.lean) | §2 Game model, $\mathbb{H}_n$, Def. 1 (Eqs. (1)–(4)) | `NonstationaryMarkovGame`, `History`, `Policy`, `MarkovPolicy`, `Multipolicy`, `MarkovMultipolicy`, `trajMeasure`, `condProb_stateRV_succ_eq` |
| [`Value.lean`](Papers/arxiv_2505_10126/Value.lean) | §2–3 Payoffs, Def. 2, Assumption A, Prop. 1, Remark 1, $\mathscr{U}_n^k$, $T_{n,k}^{\bm{a}}$, $T_{n,k}^{\bm{\phi}}$ | `tauD`, `valueFun`, `bestResponseValue`, `IsNashEquilibrium`, `markovValue`, `AssumptionA`, `AssumptionATraj`, `assumptionA_of_sum_diverge`, `criterionSet`, `stageActionOp`, `stageMixedOp` |
| [`Reachability.lean`](Papers/arxiv_2505_10126/Reachability.lean) | §3 Reachability from $S_0$ and finite hitting of $D$ | `IsReachableState`, `markovStartMeasure_tauD_lt_top_of_isReachableState`, `markovStartMeasure_tauD_lt_top` |
| [`Comparison.lean`](Papers/arxiv_2505_10126/Comparison.lean) | §3 Theorem 1(a)–(c) | `comparison_history_le`, `comparison_history_ge`, `comparison_markov_le[_of_isReachableState]`, `comparison_markov_ge[_of_isReachableState]`, `markovValue_bellman_eq`, `eq_markovValue_of_bellman[_of_isReachableState]` |
| [`Continuity.lean`](Papers/arxiv_2505_10126/Continuity.lean) | §3 Policy topology, compactness, Lemma 1 | `instUniformSpacePMF`, `compactSpace_markovMultipolicy`, `markovToReal`, `continuous_markovValue[_of_isReachableState]`, `uniformContinuous_markovValue[_of_isReachableState]` |
| [`NashExistence.lean`](Papers/arxiv_2505_10126/NashExistence.lean) | §4 $\hat{F}_n^k$, $u_n^m \uparrow u_n^*$, Theorem 2(a)–(c) via Fan–Glicksberg | `hatValue`, `stageOptOp`, `optIter`, `theorem2a[_of_isReachableState/_of_assumptionATraj]`, `continuous_hatValue`, `bestResponseCorr`, `theorem2b[_of_isReachableState/_of_assumptionATraj]`, `exists_markov_isNashEquilibrium` |
| [`UnreachableStates.lean`](Papers/arxiv_2505_10126/UnreachableStates.lean) | Counterexamples on unreachable states $i \in S_n \setminus D$ ($n \ge 1$) under Assumption A | `unreachableStateGame`, `unreachableStateGame_assumptionA`, `theorem1bc_unreachable_counterexample`, `lemma1_unreachable_counterexample`, `theorem2a_uniqueness_unreachable_counterexample` |
| [`Algorithm.lean`](Papers/arxiv_2505_10126/Algorithm.lean) | §5 Assumption B, Lemma 2, Def. 3 ($\epsilon$-Nash), Algorithm A, Theorem 3, window repair | `AssumptionB`, `HasUniformTargetLowerBound`, `infTargetTransProb`, `evalIter_sub_markovValue_abs_le`, `optIter_sub_hatValue_abs_le`, `IsEpsNashEquilibrium`, `algoPeriod`, `algoGridDiv`, `IsGridPMF`, `exists_isGridPMF_dist_lt`, `isEpsNashEquilibrium_of_algoStop`, `exists_grid_algoStop_and_isEpsNashEquilibrium`, `stepII_gridPolicy_infinite_of_nonempty`, `GridWindowTable`, `exists_finite_gridSearch_on_window` |
| [`EnergyExample.lean`](Papers/arxiv_2505_10126/EnergyExample.lean) | §6 Example 1, Condition C, Prop. 2 (counterexample + repair), Prop. 3, Remark 2 | `EnergyGame`, `EnergyGame.EnergyConditionC`, `proposition2_a`, `proposition2_b1_special`, `proposition2_b2_special`, `proposition2_b_repaired`, `energyGame_prop2b_counterexample`, `proposition3_exists_nashEquilibrium`, `remark2EnergyGame_properties`, `remark2PosRewardEnergyGame_properties` |
| [`InsuranceExample.lean`](Papers/arxiv_2505_10126/InsuranceExample.lean) | §6 Example 2, Table 1, finite closed-window search | `insuranceGame`, `insuranceGame_assumptionB`, `insuranceGame_infTargetTransProb_eq`, `insuranceGame_exists_nashEquilibrium`, `insuranceGame_table1_all`, `insuranceGame_algoGridDiv_point_one`, `insuranceGame_exists_grid_epsNash`, `insuranceGame_finite_gridSearch_point_one` |

## Upstream Carrier Reuse

- [`PaperLib.Probability.ProbabilityMassFunction.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/ProbabilityMassFunction/Basic.lean) (`IsProbDist`, `PMF.toProbDist`, `IsProbDist.toPMF`)
- [`PaperLib.Probability.ProbabilityMassFunction.ProductDistribution`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/ProbabilityMassFunction/ProductDistribution.lean) (`ProbabilityTheory.prodPMF`, `toReal_prodPMF_apply`)
- [`PaperLib.Probability.StochasticApproximation.StepSize`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticApproximation/StepSize.lean) (`polyStepSize`, `summable_polyStepSize_iff`)
- [`PaperLib.Topology.FixedPoint.FanGlicksberg`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/FanGlicksberg.lean) (`exists_isKakutaniFixedPtOn_of_continuousOn_injOn`)
- Mathlib `ProbabilityTheory.Kernel.traj` (Ionescu–Tulcea) and `TauCeti.Probability.Kernel.PMF`
