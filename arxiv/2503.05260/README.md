# Fair Center Clustering in Sliding Windows (`arXiv:2503.05260`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Fair Center Clustering in Sliding Windows* (`arXiv:2503.05260`), covering
the problem formulation, Algorithms 1–3 (`Update`, `Cleanup`, `Query`), Lemmas 1–3, Facts 1–2,
Theorem 1, Corollary 1, the repaired uniform-window forms of Theorems 2–3 paired with an
unconditional Euclidean counterexample to their literal current-window `D_{W_t}` statement, the
dimensionality-independent variant of Corollary 2, a self-contained proof of the sequential
3-approximation algorithm of Jones–Nguyen–Nguyen (ICML 2020), and an unconditional joint
non-vacuity witness. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fair Center Clustering in Sliding Windows*
- **Author(s)**: Matteo Ceccarello, Andrea Pietracaprina, Geppino Pucci, Francesco Visonà
- **Copyright**: Copyright © 2025 Matteo Ceccarello, Andrea Pietracaprina, Geppino Pucci, Francesco Visonà (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05260 (`arXiv:2503.05260v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2503_05260` across the standalone modules under
[`Papers/arxiv_2503_05260/`](Papers/arxiv_2503_05260/):

| Module | Summary |
| :--- | :--- |
| [`Preliminaries.lean`](Papers/arxiv_2503_05260/Preliminaries.lean) | Partition-matroid fair solutions, cluster radius & `OPT`, doubling dimension & iterated packing bound, sliding windows `W_t`, `TTL`, and geometric guess grid `Γ`. |
| [`CoresetAndSequential.lean`](Papers/arxiv_2503_05260/CoresetAndSequential.lean) | Coreset conditions `(C1)`–`(C2)`, Lemma 2 (`lem:coreset-conditions`), and an unconditional proof of the Jones–Nguyen–Nguyen (2020) 3-approximation fair center algorithm via maximum bipartite matching. |
| [`Algorithm.lean`](Papers/arxiv_2503_05260/Algorithm.lean) | Algorithm 1 (`Update`), Algorithm 2 (`Cleanup`), Algorithm 3 (`Query`), and exact memory and operation-cost models. |
| [`Invariants.lean`](Papers/arxiv_2503_05260/Invariants.lean) | Full inductive state invariants (`GuessInvariant`) and Lemma 1 (`lem:invariants`). |
| [`Approximation.lean`](Papers/arxiv_2503_05260/Approximation.lean) | Lemma 3 (`lem:misrep`), coreset validity (`valid_guess_coreset`), Theorem 1 (`thm:approx`), and Corollary 1. |
| [`SpaceAndTime.lean`](Papers/arxiv_2503_05260/SpaceAndTime.lean) | Fact 1 (`fact1`), Fact 2 (`fact2`), and the repaired uniform-window forms of Theorem 2 (`thm:space`) and Theorem 3 (`thm:time`). |
| [`SpaceCounterexample.lean`](Papers/arxiv_2503_05260/SpaceCounterexample.lean) | Unconditional Euclidean counterexample (`theorem_space_literal_counterexample`) refuting the literal current-window `D_{W_t}` form of Theorem 2. |
| [`DimIndependentDefs.lean`](Papers/arxiv_2503_05260/DimIndependentDefs.lean) | Modified `Update'`, `Cleanup'`, and `Query'` procedures, exact coupling to original validation state, and color-stratified top-`k_i` inductive invariants. |
| [`DimIndependent.lean`](Papers/arxiv_2503_05260/DimIndependent.lean) | Corollary 2 (`cor:gen`) and joint non-vacuity witness (`nonvacuity_main_theorems`). |

## Formalized Results

All line citations below refer to `main.tex` (`arXiv:2503.05260`):

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2503_05260` | Notes |
| :--- | :--- | :--- |
| Problem formulation, partition matroid, doubling dimension, sliding window (`§2`, `188–251`) | `fairMatroid`, `IsFairSolution`, `clusterRadius`, `optFairRadius`, `optFairRadiusReal`, `HasDoublingDim`, `doublingDim`, `doubling_packing_card_le`, `window`, `ttl`, `guessExponents`, `guessVal` | Reuses `Matroid.partitionMatroid` and `centerDist` |
| Algorithm 1 (`Update`, `alg:update`, `302–354`) | `expireState`, `updateValidationStep`, `updateCoresetStep`, `updateGuessStep`, `runGuess`, `totalWorkingMemory`, `totalUpdateCost` | Exact per-step memory and cost accounting |
| Algorithm 2 (`Cleanup`, `alg:cleanup`, `356–371`) | `cleanupState`, `cleanupState_cases` | Expunges oldest attractor on `k + 2` and points older than `t_min` on `k + 1` |
| Algorithm 3 (`Query`, `alg:query`, `395–416`) | `queryGreedyCluster`, `querySelectExp`, `querySolution`, `queryTotalCost` | Greedy `2γ`-separated validation scan followed by `alg` on `R_{γ̂}` |
| Lemma 1 (`lem:invariants`, `434–455`) | `lemma_invariants` (`Invariants.lean`) | Covers both `|AV_{γ,t}| ≤ k` and `|AV_{γ,t}| > k` suffix cases for `RV` (`4γ`) and `R` (`δγ`) |
| Lemma 2 (`lem:coreset-conditions`, `483–505`) | `IsCoreset`, `coreset_property_P1_sharp`, `coreset_property_P1`, `coreset_optFairRadiusReal_le`, `coreset_property_P2` (`CoresetAndSequential.lean`) | Proves both sharp `+ δγ` and paper's `+ 2δγ` `(P1)` forms plus `(P2)` |
| Lemma 3 (`lem:misrep`, `515–518`) | `attractedWindow`, `lemma_misrep` (`Approximation.lean`) | Maximal independent set property of `W_{γ,t}(a) ∩ R_{γ,t}` for valid `γ` |
| Theorem 1 (`thm:approx`, `532–541`) | `theorem_approx` (`Approximation.lean`) | `(α + ε)`-approximation for any `α`-approximate sequential fair center algorithm |
| Jones–Nguyen–Nguyen (ICML 2020) 3-approximation (`127–128`, `581`) | `jonesFairCenter`, `jonesFairCenter_isApproxFairCenterAlg` (`CoresetAndSequential.lean`) | Self-contained proof built on `Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching` |
| Corollary 1 (`582–584`) | `corollary_approx_three_plus_eps` (`Approximation.lean`) | `(3 + ε)`-approximation instantiating Theorem 1 with `jonesFairCenter` |
| Fact 1 (`fact1`, `600–602`) | `fact_validation_sizes` (`SpaceAndTime.lean`) | `|AV_{γ,t}| ≤ k + 1` and `|RV_{γ,t}| ≤ 2(k + 1)` |
| Fact 2 (`fact2`, `603–605`) | `fact_coreset_attractors_card` (`SpaceAndTime.lean`) | `|A_{γ,t}| ≤ 2(k + 1)(32 / δ)^{D_{W_t}}` with literal current-window `D_{W_t}` |
| Theorem 2 (`thm:space`, `587–594`) | `theorem_space` (`SpaceAndTime.lean`), `theorem_space_literal_counterexample` (`SpaceCounterexample.lean`) | Repaired with uniform window doubling dimension `D` over `t' ∈ W_t`; literal `D_{W_t}` refuted (see Formalization Notes) |
| Theorem 3 (`thm:time`, `624–637`) | `theorem_time_update`, `theorem_time_query` (`SpaceAndTime.lean`) | Explicit constants for update and query time under uniform window doubling dimension `D` |
| Corollary 2 (`cor:gen`, `641–650`) | `corollary_dim_independent_general`, `corollary_dim_independent` (`DimIndependent.lean`) | `(31 + 28ε)`-approximation, `O(k^2 log Δ / ε)` space/update, `O(k^2 log Δ / ε + T_alg(4 k^2))` query |
| Joint non-vacuity witness | `nonvacuity_main_theorems` (`DimIndependent.lean`) | Concrete 2-color real-line stream with `k = 2`, `n = 4`, `t = 5`, `0 < OPT`, `D = 2` |

## Upstream Library Reuse

This formalization directly builds on the following upstream declarations:

- `PaperLib.Combinatorics.Matroid.BasisExchange`: `PaperLib.Matroid.partitionMatroid` and
  `PaperLib.Matroid.partitionMatroid_indep_iff_of_subset` (used to define `fairMatroid` and prove
  basis characterization `fairMatroid_isBasis_finset_iff`).
- `CslibFrontier.Algorithms.Lean.KCenter.Basic`: `Cslib.Algorithms.Lean.KCenter.centerDist` and
  `Cslib.Algorithms.Lean.KCenter.length_le_card_of_pairwise_lt` (used for `clusterRadius` and the
  pigeonhole lower bound `lt_optFairRadiusReal_of_pairwise_lt`).
- `CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching`:
  `Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching`, `bipartiteMatching_correct`, `IsMatching`, and
  `IsMaxMatching` (used to construct and prove the 3-approximation `jonesFairCenter`).

## Formalization Notes

- **Theorems 2 and 3 (`thm:space`, `main.tex:587–618`, and `thm:time`, `main.tex:624–637`,
  `arXiv:2503.05260`) — Doubling dimension of earlier windows vs. current window `D_{W_t}`:**
  While Fact 1 (`fact_validation_sizes`) and Fact 2 (`fact_coreset_attractors_card`) hold literally
  for the doubling dimension `D_{W_t}` of the current window `W_t`, the orphan-counting step in the
  proof of Theorem 2 (`main.tex:606–616`) applies Fact 2 at an earlier insertion time
  `t(a_{i + k' + 1}) < t`, where the active window was `W_{t'}` rather than `W_t`. If an earlier
  window `W_{t'}` (`t - n < t' < t`) contained a high-dimensional configuration of `c`-attractors
  that subsequently expired while their `c`-representatives remained in `O_{γ,t}`, the current
  window `W_t` can collapse to a low-dimensional subset (`D_{W_t} ≤ 2`) while `|R_{γ,t}|` and the
  total working memory remain arbitrarily large.
  - **Unconditional counterexample:** `Papers.arxiv_2503_05260.theorem_space_literal_counterexample`
    (`SpaceCounterexample.lean`) proves under standard Lean axioms that for every `ε ∈ (0, 1)`,
    `β > 0`, `α ≥ 0`, and every multiplicative constant `C : ℝ`, there exists an injective stream
    in Euclidean space `EuclideanSpace ℝ (Fin (M + 1))` with one color (`Fin 1`, `cap = fun _ ↦ 2`,
    `k = 2`), attained minimum and maximum pairwise distances `0 < dmin ≤ dmax`, window length
    `n > 0`, and time `t > 0` such that `D_{W_t} ≤ 2` yet
    `C * k^2 * (log(dmax / dmin) / log(1 + β) + 3) * (c / ε)^{D_{W_t}} < totalWorkingMemory`.
  - **Sharp repair:** `Papers.arxiv_2503_05260.theorem_space`, `theorem_time_update`, and
    `theorem_time_query` (`SpaceAndTime.lean`) establish the exact claimed space and time bounds
    under a uniform upper bound `D` on `doublingDim (windowPoints stream n t')` across all windows
    `t' ∈ window n t` (respectively `t' ∈ window n (t - 1)` for `Update` at time `t`). All theorems
    in this repaired form, together with Theorem 1, Corollary 1, and Corollary 2, are jointly
    inhabited on a non-degenerate stream by `Papers.arxiv_2503_05260.nonvacuity_main_theorems`.

## Modeling & Implementation Notes

- **Ordering of `Cleanup` and coreset lookup in Algorithm 1:** In `Algorithm.lean`, `updateGuessStep`
  computes the eligible `c`-attractor set `E` after `updateValidationStep` (which invokes
  `cleanupState`), following the prose specification (`main.tex:382–391`) so that an arriving point
  cannot be attracted by a `c`-attractor just expunged by `Cleanup`. Similarly, replacing an active
  `v`-attractor's representative updates `RV_γ` by removing the previous `repV_γ(v)` and inserting
  the new arrival, matching `main.tex:264–270` and `main.tex:374–375`.
- **Fact 1 cardinality notation:** `main.tex:601` writes `RV_{γ,t} ≤ 2(k+1)` without cardinality bars
  around `RV_{γ,t}`; `fact_validation_sizes` formalizes the intended cardinality bound
  `(runGuess ...).rv.card ≤ 2 * (k + 1)`.
- **Corollary 2 `rvLatest` vs. `rvFair` separation:** In `DimIndependentDefs.lean`, `DimIndepState`
  maintains both `rvLatest` (one latest representative per `v`-attractor, `≤ 2(k + 1)` points) and
  the color-stratified `rvFair` (`≤ 2k(k + 1)` points). `Query'` runs the greedy `2γ`-validation
  loop on `rvLatest` so guess selection retains `O(k^2 log Δ / ε)` time (matching `main.tex:642`,
  "selecting the right guess `γ` as before"), and then invokes `alg` on `rvFair`.
- **Corollary 2 explicit constants and distinct-point model:** Setting `β = ε`, `δ = 4`, and
  `α = 3` (`jonesFairCenter`) yields the explicit approximation factor
  `3 + (1 + 2 · 3) · 4 · (1 + ε) = 31 + 28ε` (and `(9α + 4) + 4(1 + 2α)ε` for general `α`),
  matching the paper's `31 + O(ε)`. In the `OPT_{W_t} = 0` boundary case under `δ = 4`,
  `corollary_dim_independent_general` and `corollary_dim_independent` assume `0 < OPT_{W_t}` or
  distinct metric points in `W_t` (`∀ u v ∈ W_t, d u v = 0 → u = v`), which holds automatically
  when `W_t` is a set of points in a metric space as in `main.tex:191–196`. (Without this guard on a
  multiset allowing duplicate points with `d u v = 0` and `OPT_{W_t} = 0`, `4γ > dmin` can hold at
  the smallest guess; e.g., on `[0, 1, 1, 1]` with `k = 2`, `n = 4`, `dmin = dmax = 1`, `γ = 1`,
  the three arrivals at `1` evict the point at `0` from `rvFair`, giving radius `1 > 0`.)
