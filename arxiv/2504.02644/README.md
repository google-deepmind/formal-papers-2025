# Solving the Paint Shop Problem with Flexible Management of Multi-Lane Buffers Using Reinforcement Learning and Action Masking (`arXiv:2504.02644v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical model, integer linear programming formulation, separation and optimality theorems, action-masking framework, baseline heuristics, and evaluation metrics from Stappert, Lutz, Brammer, and Neumann (`arXiv:2504.02644v2`).

## Formalization Notes

All citations refer to the compiled LaTeX source `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`, submitted 2026-01-05, updated 2026-01-07, CC BY 4.0; stopping strictly at `\end{document}` on line 1927). All Lean declarations referenced below live in `namespace Papers.arxiv_2504_02644` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. ILP Equations (13), (14), (18)–(19), and (20)

- **Source location**: Section 3.1, lines 457–471, `arXiv:2504.02644v2`.
- **Note**:
  1. **Equation (13)** writes $(x_{t,i} = 1 \wedge B_{t,i,W} \neq 0) \Rightarrow B_{t+1,i,W} = B_{t+1,i,W}$, which is a tautology rather than preserving $B_{t,i,W}$.
  2. **Equation (14)** writes $(x_{t,i} = 1 \wedge B_{t,i,j} \neq 0 \wedge B_{t,i,j+1} = 0) \Rightarrow B_{t+1,i,j} = B_{t,i,j}$. Because FIFO lanes are right-aligned (all empty slots sit strictly left of all occupied slots), the antecedent $B_{t,i,j} \neq 0 \wedge B_{t,i,j+1} = 0$ never holds, while empty slots strictly left of the rightmost empty slot ($B_{t,i,j} = 0 \wedge B_{t,i,j+1} = 0$) are left unconstrained.
  3. **Equations (18) and (19)** restrict $t = 2, \dots, N$ and constrain $p_t$ instead of updating $p_{t+1}$ over $t = 1, \dots, 2N$, leaving $p_t$ unconstrained once $t > N$.
  4. **Equation (20)** writes $\lvert p_{t+1} - p_t \rvert \le C z_t$ for $t = 1, \dots, 2N - 1$ without guarding against $p_t = 0$. Since $p_1 = 0$ by Equation (6) and retrieved cars take colors in $\{1, \dots, C\}$, the first retrieval forces $z_t = 1$ and adds a spurious unit to the objective.
- **Lean counterexamples** (`Papers/arxiv_2504_02644/Linearization.lean`):
  - `exists_isLiteralILP_zero_colorChanges` constructs a `PaintShopILP 3 2 2 4` assignment ($C = 3, L = 2, W = 2, N = 4$) satisfying the literal ILP constraints (`IsLiteralILP`) for $c = [0, 1, 2, 0]$ with `literalObjective = 0` and `ilpColorChanges = 0`, whereas every complete valid episode incurs at least `1` color change.
  - `literalColorChange_penalizes_first_car` proves on $C = 3, L = 2, W = 2, N = 4$, $c = [0, 0, 0, 0]$ that any feasible assignment also satisfying unguarded Equation (20) incurs `1 ≤ literalObjective sol` and `1 ≤ ilpColorChanges sol`, despite every complete valid episode incurring `0` color changes.
  - `exists_isLiteralILP_first_car_penalized` and `literalILP_first_car_penalizes_all` prove on the multi-lane setting $C = 3, L = 2, W = 2, N = 5$, $c = [0, 0, 0, 0, 0]$ that `IsLiteralILP ![0, 0, 0, 0, 0]` is inhabited and every solution satisfies `1 ≤ literalObjective sol`, whereas every complete valid episode incurs `0` color changes.
- **Amended formulation** (`Papers/arxiv_2504_02644/ILP.lean`):
  `IsFeasibleILP` preserves $B_{t,i,W}$ when $B_{t,i,W} \neq 0$, preserves all non-inserted slots $(B_{t,i,j} \neq 0 \vee B_{t,i,j+1} = 0)$, updates $p_{t+1}$ across all $t \in \mathrm{Fin}\,(2N)$, and guards Equation (20) by $p_t \neq 0$. Under `IsFeasibleILP`, `scheduleOfILP_ilpOfSchedule`, `isFeasibleILP_ilpOfSchedule`, `isCompleteEpisode_scheduleOfILP`, and `exists_isFeasibleILP_ilpColorChanges_le_iff` establish an exact bijection and optimal-value equivalence between feasible ILP solutions and complete valid episodes.

---

### 2. Algorithm 1 (`alg:transition_storage`): Unshifted Upstream Loop

- **Source location**: Section 4.3, Algorithm 1, lines 573–576, `arXiv:2504.02644v2`.
- **Note**: Lines 573–576 specify `for all n = 2,...,N: e_{t+1,n} = e_{t,n}` followed by `e_{t+1,N} = 0`, leaving entries `1, ..., N - 1` unshifted rather than shifting left via $e_{t+1,n} = e_{t,n+1}$ as in Equation (7).
- **Lean counterexample** (`Papers/arxiv_2504_02644/Linearization.lean`):
  `alg1LiteralShift_counterexample` shows that for $C = 3, N = 3$ and upstream sequence $u = [1, 2, 3]$, the literal update `alg1LiteralShift u` fails to move cars `2` and `3` into positions `0` and `1` and overwrites car `3` with `0`, whereas `shiftUpstream u` shifts `[1, 2, 3]` to `[2, 3, 0]`.
- **Amended formulation** (`Papers/arxiv_2504_02644/Defs.lean`):
  `shiftUpstream` shifts $e_{t+1,n} = e_{t,n+1}$ for $n + 1 < N$ and sets $e_{t+1,N-1} = 0$, matching Equation (7) and preserving car conservation (`carMultiset_step_store`).

---

### 3. Corollary 1 (`thm:fast-track`): Finite-Horizon vs. Episodic Optimality

- **Source location**: Section 4.5–4.6, lines 829–833 (Equation (31)) and lines 855–858 (Corollary 1), `arXiv:2504.02644v2`.
- **Note**: Equation (31) defines optimality at state $s_t$ over fixed finite horizons $n$ (schedules of total length $n + 1$), and Corollary 1 states that fast-track actions are optimal in that sense. However, executing a fast-track store and its matching retrieval takes two steps within a fixed-$n$ horizon: when a short horizon ends before those steps match a longer sequence of buffered retrievals, an immediate retrieval can achieve strictly higher finite-horizon reward than starting with the fast-track store.
- **Lean counterexample** (`Papers/arxiv_2504_02644/Optimality.lean`):
  `fastTrack_not_finiteHorizonOptimal_counterexample` exhibits a 5-step valid schedule from `initState 3 2 3 5 ![0, 1, 1, 1, 0]` ($C = 3, L = 2, W = 3, N = 5$) reaching a well-formed state `s` (`buffer = ![![2, 2, 2], ![0, 0, 0]]`, `upstream = ![1, 0, 0, 0, 0]`, `currentColor = 1`) in which `.store 1` is a fast-track action (`IsFastTrack s (.store 1)`) and no greedy retrieval is available, yet at horizon `n = 2` (`3`-step trajectories) starting with `.retrieve 0` earns cumulative reward `2` whereas every `3`-step trajectory starting with `.store 1` earns at most `1`, proving `¬ IsFiniteHorizonOptimal s (.store 1)`.
- **Amended formulation** (`Papers/arxiv_2504_02644/Optimality.lean`):
  Under the episodic optimality criterion (`IsEpisodeOptimal`, optimizing cumulative reward over complete episodes that clear all upstream and buffered cars), `fastTrack_episodeOptimal` proves that every fast-track action from a well-formed state is episode-optimal.

---

### 4. Action Mask Boundary Guards in Equations (32)–(34)

- **Source location**: Section 4.6, Equations (32)–(34) (lines 843–878) and lines 902–908, `arXiv:2504.02644v2`.
- **Note**:
  1. **Equation (32) (`m^{GR}`)**: tests $p_t = B_{t,a,W}$ without requiring $B_{t,a,W} \neq 0$. Before the first retrieval ($p_t = 0$) with an empty lane ($B_{t,i,W} = 0$), the literal mask `mGRLiteral` triggers on empty retrievals and contradicts `mINV`.
  2. **Equation (33) (`m^{FT}`)**: checks $B_{t,a-L,1} = 0$ (only the leftmost slot is empty) instead of full-lane emptiness $\forall j, B_{t,a-L,j} = 0$, and omits $e_{t,1} \neq 0$. Hence `mFTLiteral` admits storing into a partially occupied non-empty lane when $B_{t,a-L,1} = 0$ and also triggers when the upstream sequence is empty ($e_{t,1} = 0 = p_t$), conflicting with `mINV`.
  3. **Equation (34) (`m^{GS}`)**: checks $\exists j \in \{2, \dots, W\},\, e_{t,1} = B_{t,a-L,j} \wedge B_{t,a-L,j-1} = 0$ without requiring $e_{t,1} \neq 0$. Once the upstream sequence is empty ($e_{t,1} = 0$) and a lane holds fewer than $W - 1$ cars (leaving two consecutive empty slots $0$), `mGSLiteral` enforces a storage action that `mINV` forbids.
- **Lean counterexamples** (`Papers/arxiv_2504_02644/ActionMasks.lean`):
  - `mGRLiteral_initState_deadlock`: on `initState 3 2 3 1 ![0]` ($L = 2 < C = 3$), `IsWellFormed` and `0 < remainingCars` hold, yet `maskAnd mINV mGRLiteral` assigns `0` to every action.
  - `mFTLiteral_fig2c_mismatch`: on the Figure 2c illustration state `fig2cState`, `mFTLiteral` admits `.store 0` into a partially filled lane, whereas `mFT` and `mInvGrFt` reject it.
  - `mFTLiteral_reachable_deadlock`: after `[.store 0]` from `initState 3 2 3 1 ![0]`, `maskAnd mINV mFTLiteral` forbids every action while a car remains in the buffer.
  - `mGSLiteral_reachable_deadlock` and `mAllLiteral_reachable_deadlock`: after `[.store 0, .retrieve 0, .store 0, .store 1]` from `initState 3 2 3 3 ![0, 1, 2]`, `maskAnd mINV mGSLiteral` and `mAllLiteral` forbid every action while cars remain in the buffer.
- **Amended formulation** (`Papers/arxiv_2504_02644/ActionMasks.lean`):
  `mGR`, `mFT`, and `mGS` include the non-emptiness and emptiness guards (`isValidRetrieve`, $\forall j, B_{t,i,j} = 0$, and $e_{t,1} \neq 0$), ensuring that `mINV`, `mInvGr`, `mInvGrFt`, and `mAll` are non-blocking on all non-terminal well-formed states with $L > 0, W > 0$ (`mINV_nonblocking`, `mInvGr_nonblocking`, `mInvGrFt_nonblocking`, `mAll_nonblocking`) and preserve episode optimality whenever greedy retrieval or fast-track is available (`mInvGr_episodeOptimal`, `mInvGrFt_episodeOptimal`, `mAll_episodeOptimal`).

---

### 5. Out-of-Distribution Linearly Decreasing Color Probabilities Sign

- **Source location**: Section 6.4, line 1582, `arXiv:2504.02644v2`.
- **Note**: Line 1582 writes $p_1 = \frac{1}{C} + d(C)\frac{C-1}{2}$ and $p_i - p_{i-1} = d(C)$ for $i = 2, \dots, C$, whereas the stated normalization of $p_1$, the footnote derivation $p_i = p_1 - (i - 1) d(C)$ (line 1583), and the positivity bound $d(C) < \frac{2}{C(C - 1)}$ correspond to decreasing differences $p_i - p_{i-1} = -d(C)$.
- **Lean counterexample** (`Papers/arxiv_2504_02644/Metrics.lean`):
  `linColorProbLiteral_sum_ne_one` evaluates the literal recurrence `linColorProbLiteral` at the paper's benchmark $C = 5, d(5) = 0.08$, obtaining $\sum_{i=0}^{4} p_i = 2.6 \neq 1$.
- **Amended formulation** (`Papers/arxiv_2504_02644/Metrics.lean`):
  `linColorProb` implements $p_i = \frac{1}{C} + d(C)\frac{C-1}{2} - i\,d(C)$ (`0`-indexed), satisfying `linColorProb_diff` ($p_{i+1} - p_i = -d$), `sum_linColorProb` ($\sum_i p_i = 1$ for $C > 0$), `linColorProb_pos_iff` ($\forall i,\, p_i > 0 \iff d < \frac{2}{C(C-1)}$ for $C > 1, d \ge 0$), and `linColorProb_benchmarks_pos` (strict positivity on $(5, 0.08)$, $(10, 0.02)$, and $(15, 0.008)$).

## Source & Attribution

- **Title**: *Solving the Paint Shop Problem with Flexible Management of Multi-Lane Buffers Using Reinforcement Learning and Action Masking*
- **Authors**: Mirko Stappert, Bernhard Lutz, Janis Brammer, Dirk Neumann
- **Copyright**: Copyright © 2026 Mirko Stappert, Bernhard Lutz, Janis Brammer, and Dirk Neumann (retained under the source license; no separate author copyright notice appears in `ps_ejor_arxiv_2.tex`).
- **Source**: <https://arxiv.org/abs/2504.02644> (`arXiv:2504.02644v2`, submitted 2026-01-05, updated 2026-01-07; DOI: `10.1016/j.ejor.2025.12.017`, *European Journal of Operational Research*).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL <https://creativecommons.org/licenses/by/4.0/>, full legal code <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: The original work and this adapted work are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2504_02644.lean`, `Papers/arxiv_2504_02644/*.lean`, and `Papers/arxiv_2504_02644/README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, claims, and proofs of the source preprint into Lean 4. No endorsement by or affiliation with the original authors, publisher, or copyright holders is implied.

## Scope

Every declaration in `Papers.arxiv_2504_02644` compiles with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms.

- **Formalized in Lean**:
  - Multi-lane FIFO buffer state space, discrete actions, ILP assignment carrier, lookahead, one-hot state encoding and injectivity, storage/retrieval transition dynamics, car conservation, and well-formedness invariants (`Defs.lean`).
  - Step rewards, schedule execution, downstream sequence extraction, color changes/matches, complete episodes, exact reward–color-change duality, and finite-horizon vs. episodic optimality (`Dynamics.lean`).
  - Flexible ILP formulation and exact bijection and optimality equivalence with complete valid schedules (`ILP.lean`).
  - Plastria normal-form linearization and non-degenerate multi-lane counterexamples to literal Equations (13), (14), (18)–(20) and Algorithm 1 (`Linearization.lean`).
  - Phase-restricted store-then-retrieve schedules, Example 1 (`2 × 2` separation), flexible dominance remark, and Theorem 1 establishing arbitrary color-change separation (`Separation.lean`).
  - Optimality of greedy retrieval (Theorem 2 under both finite-horizon and episodic criteria), finite-horizon counterexample for fast-track actions (Corollary 1 under Equation (31)), and episodic optimality of fast-track actions (`Optimality.lean`).
  - Conjunctive (`⊕`) and sequential (`>`) mask operators, individual and combined masks (`mINV`, `mGR`, `mFT`, `mGS`, `mInvGr`, `mInvGrFt`, `mAll`), non-blocking and optimality preservation, Figure 2a–d concrete state verifications, and deadlock counterexamples to literal Equations (32)–(34) (`ActionMasks.lean`).
  - PPO clipped/value/entropy objective properties, fill-rate bounds and `0.01` grid granularity separation on `8 × 10` buffers, deterministic greedy schedule completeness, MSA run-collapsing invariants and `(2W)^L` complexity bound, geometric cooling rescaling (`10h / 5min = 120`), and simulated annealing phase-segment permutation feasibility (`Baselines.lean`).
  - RPD/ARPD/mean color-change properties, maximum interior exclusive sequence lengths (`Figure 5`), and exponential/linear out-of-distribution color probabilities (`Metrics.lean`).
- **Outside Formal Proof Scope**:
  - Empirical RL training runs (PPO in Stable Baselines 3), commercial Gurobi ILP solver executions, C++14 MSA and simulated annealing runtime experiments, empirical tables and figures reporting benchmark measurements (Tables 2–6, Figures 3–5, and the CSV plot datasets), and nonparametric Friedman/Nemenyi significance tests (Sections 5.1, 5.3, 6.1–6.3, 6.5 empirical measurements).
  - Supplementary Appendices A–K cited in the preprint are external to `arXiv:2504.02644v2`; Theorems 1–2 and Corollary 1 (repaired for episodic optimality) are proved independently in Lean from the formal model.
  - Five source statement discrepancies in `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`) are recorded with Lean counterexamples and amended formulations in `## Formalization Notes`.

## Source-to-Module Mapping

All compiled mathematics is extracted from `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`, stopping strictly at `\end{document}` on line 1927). Declarations live in `namespace Papers.arxiv_2504_02644` and are re-exported by [`Papers/arxiv_2504_02644.lean`](Papers/arxiv_2504_02644/).

| Source section / item | Lines / labels | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Sec. 3.1 Parameters, states, initial state | `tbl:optim_problem`, Eqs. (1), (4)–(6) | `Defs.lean` | `PaintShopState`, `Action`, `initState`, `filledState`, `PaintShopILP`, `ilpColorChanges`, `IsWellFormed`, `fifoList`, `upstreamList`, `carMultiset`, `remainingCars` |
| Sec. 3.1 ILP formulation & schedule equivalence | Eqs. (1)–(20) | `ILP.lean` | `IsFeasibleILP`, `scheduleOfILP`, `ilpOfSchedule`, `scheduleOfILP_ilpOfSchedule`, `isFeasibleILP_ilpOfSchedule`, `isCompleteEpisode_scheduleOfILP`, `exists_isFeasibleILP_ilpColorChanges_le_iff`, `isEpisodeOptimal_scheduleOfILP_of_minimal` |
| Sec. 3.1 Plastria linearization & literal ILP / Alg. 1 notes | Eqs. (21)–(24), `alg:transition_storage` | `Linearization.lean` | `plastria_normalForm_iff`, `plastria_eq23_24_iff`, `literalObjective`, `IsLiteralILP`, `exists_isLiteralILP_zero_colorChanges`, `literalColorChange_penalizes_first_car`, `literalILP_first_car_penalizes_all`, `alg1LiteralShift`, `alg1LiteralShift_counterexample` |
| Sec. 3.2 Example 1, dominance, Theorem 1 | `section:Solution-quality`, lines 502–513 | `Separation.lean` | `IsStoreThenRetrieve`, `isCompleteEpisode_of_isStoreThenRetrieve`, `example1_flex_colorChanges`, `example1_str_colorChanges_ge_two`, `store_then_retrieve_arbitrarily_worse` |
| Sec. 4.1–4.3 State, one-hot, actions, transitions | Eqs. (25)–(27), `alg:transition_storage`, `alg:transition_retrieval` | `Defs.lean` | `lookahead`, `oneHot`, `oneHot_injective`, `oneHotState`, `oneHotState_injective`, `actionCodeEquiv`, `step`, `isWellFormed_step` |
| Sec. 4.4–4.5 Rewards & optimality definitions | Eqs. (28), (30), (31) | `Dynamics.lean` | `reward`, `run`, `cumReward`, `IsValidSchedule`, `downstreamSeq`, `colorChanges`, `IsCompleteEpisode`, `cumReward_add_colorChanges_of_isCompleteEpisode`, `IsFiniteHorizonOptimal`, `IsEpisodeOptimal` |
| Sec. 4.6 Theorem 2 (greedy retrieval) | `thm:greedy`, lines 835–838 | `Optimality.lean` | `IsGreedyRetrieve`, `greedy_retrieve_finiteHorizonOptimal`, `greedy_retrieve_episodeOptimal` |
| Sec. 4.6 Corollary 1 (fast-track) | `thm:fast-track`, lines 855–858 | `Optimality.lean` | `IsFastTrack`, `fastTrack_not_finiteHorizonOptimal_counterexample`, `fastTrack_episodeOptimal` |
| Sec. 4.6 Action masks & Figure 2a–d | Eqs. (29), (32)–(36), `fig:Action_mask_illustration` | `ActionMasks.lean` | `maskAnd`, `maskSeq`, `IsGreedyStore`, `mINV`, `mGR`, `mFT`, `mGS`, `mInvGr`, `mInvGrFt`, `mAll`, `mAll_nonblocking`, `mAll_episodeOptimal`, `fig2aState`–`fig2dState`, `mGRLiteral_initState_deadlock`, `mFTLiteral_reachable_deadlock`, `mAllLiteral_reachable_deadlock` |
| Sec. 4.7 PPO objective | Eqs. (37)–(39) | `Baselines.lean` | `ppoReturn`, `ppoAdvantage`, `ppoClip`, `ppoClipLoss`, `ppoValueLoss`, `ppoEntropy`, `ppoObjective` |
| Sec. 5.2 Greedy, fill rate, MSA, SA | lines 1000–1033, Sec. 6.2 line 1452 | `Baselines.lean` | `fillRate_grid_separation`, `fillRate_8x10_separation`, `greedySchedule_isCompleteEpisode`, `collapseRuns`, `colorChanges_collapseRuns`, `msaComplexity_le`, `saTemperature_rescale_120`, `phaseSegments`, `saNeighborhood_isCompleteEpisode` |
| Sec. 5.4 Performance metrics | Eqs. (40)–(42) | `Metrics.lean` | `rpd`, `arpd`, `meanColorChanges`, `one_le_colorChanges_of_distinct_colors` |
| Sec. 6.4 Out-of-distribution colors | lines 1581–1583 | `Metrics.lean` | `expColorProb`, `sum_expColorProb`, `linColorProb`, `sum_linColorProb`, `linColorProb_pos_iff`, `linColorProb_benchmarks_pos`, `linColorProbLiteral_sum_ne_one` |
| Sec. 6.5 Interior exclusive sequences | `fig:exclusive`, lines 1664–1898 | `Metrics.lean` | `interiorRuns`, `maxInteriorExclusiveLen`, `maxInteriorExclusiveLen_le_length`, `maxInteriorExclusiveLen_two_round_str` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2504_02644'
lake exe axioms --module 'Papers.arxiv_2504_02644'
```
