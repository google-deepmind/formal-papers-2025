# Computing the Saturation Throughput for Heterogeneous p-CSMA in a General Wireless Network (`arXiv:2503.09869v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, algorithmic analysis,
worked 3-node conflict-graph derivation, and network utility optimization framework from
Faezeh Dehghan Tarzjani and Bhaskar Krishnamachari, *"Computing the Saturation Throughput for
Heterogeneous p-CSMA in a General Wireless Network"* (`arXiv:2503.09869v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `new_main.tex` of
Faezeh Dehghan Tarzjani and Bhaskar Krishnamachari, *"Computing the Saturation Throughput for
Heterogeneous p-CSMA in a General Wireless Network"* (`arXiv:2503.09869v1`).

### 1. Algorithm 1 Throughput Accumulation (`new_main.tex`, lines 395–411)

- **Source statement**: In Algorithm 1 (`Throughput Calculation (G, p, T)`, `new_main.tex`,
  lines 396–398 and line 408), for each valid transmission vector $tx$, the pseudocode updates
  `succMat[s_t, i] ← succMat[s_t, i] + succP` whenever `tx_i = 1`, and then accumulates
  `throughput[i] ← throughput[i] + succMat[s, i] * π[s]` without multiplying by packet duration $T$.
- **Note**:
  1. Per Section III (`new_main.tex`, line 197), a transmission by node $i$ is successful only when
     node $i$ transmits **and** none of its conflict-graph neighbors $j \in N_G(i)$ transmit in the
     same slot (`succeeds G s tx i`). Checking only `tx_i = 1` accumulates total transmission
     attempt probability (including colliding slots) rather than collision-free success probability
     $R_i(s)$.
  2. Per Equation (17) (`new_main.tex`, line 359) and the closed-form 3-node expressions in
     Equation (18) (`new_main.tex`, lines 547–552), each successful transmission occupies $T$
     slots, requiring an overall factor of $T$:
     $S_i = T \sum_s \pi(s) R_i(s)$.
- **Counterexamples in Lean**: On the 2-node complete conflict graph $G = K_2$ (`Fin 2`) with
  packet duration $T = 3$ and symmetric access probabilities $p_0 = p_1 = 1/2$,
  `Papers.arxiv_2503_09869.algRawThroughput_k2_T3_stationary_ne` (in
  `Papers/arxiv_2503_09869/MarkovChain.lean`) constructs the exact stationary distribution
  $\pi$ of `algTransMatrix G p 3` and proves that Algorithm 1's literal loop evaluates to
  `algRawThroughput G p 3 π 0 = 1 / 5`, whereas the true saturation throughput is
  `saturationThroughput G p 3 π 0 = 3 / 10`. A point-mass example at state $(0, 0)$ is also
  proved in `Papers.arxiv_2503_09869.algRawThroughput_k2_T3_dirac_ne` (`1 / 2 ≠ 3 / 4`).
- **Resolution**: Updating `succMat[s, i]` only when `succeeds G s tx i` holds (i.e., $tx_i = 1$
  and $tx_j = 0$ for all $j \in N_G(i)$) and multiplying the stationary sum by $T$ yields
  `algCorrectedThroughput`, which is proved equal to `saturationThroughput G p T π i` for all
  graphs $G$, probability vectors $p$, durations $T \ge 1$, distributions $\pi$, and nodes $i$ in
  `Papers.arxiv_2503_09869.algCorrectedThroughput_eq_saturationThroughput`.

## Source & Attribution

- **Title**: *Computing the Saturation Throughput for Heterogeneous p-CSMA in a General Wireless Network*
- **Author(s)**: Faezeh Dehghan Tarzjani, Bhaskar Krishnamachari
- **Copyright**: Copyright © 2025 Faezeh Dehghan Tarzjani, Bhaskar Krishnamachari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09869 (`arXiv:2503.09869v1`); DOI: https://doi.org/10.1109/ICCCN65249.2025.11133870; 10.1109/ICCCN65249.2025.11133870
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, analytical propositions, theorems,
algorithmic constructions, and exact worked derivations in `new_main.tex`:

- **Problem Formulation & Renewal Expressions (Sections III–IV)**: Conflict graphs $G = (V, E)$,
  channel-sensing eligibility, collision-free transmission success, deterministic state update
  $S(t+1) = f(S(t), tx(t))$, exact Markov saturation throughput $S_i = T \sum_s \pi(s) R_i(s)$,
  classic complete-graph renewal expression, and neighborhood-based renewal approximation.
- **Markov Chain Property & General-$T$ Algorithm (Section V, Lemma 1 & Algorithm 1)**:
  Conditional-expectation and `IsMarkovChain` proofs for random recurrences
  $X_{n+1} = h_n(X_n, U_{n+1})$ with independent innovations, application to the heterogeneous
  $p$-CSMA state sequence, row-stochasticity of the general-$T$ transition matrix, exact
  product formula for $R_i(s)$, and equivalence of Algorithm 1's transition matrix with the
  exact transition kernel (together with a counterexample and correction for Algorithm 1's raw
  throughput loop; see `## Formalization Notes`).
- **Closed-Form Stationary Distribution for $T = 2$ (Section V, Theorem 1)**: Explicit unnormalized
  weights $w(s) = \prod_{i \in \mathcal{G}_1(s)} p_i \prod_{i \in \mathcal{G}_2(s)} (1 - p_i)$,
  strict positivity of the partition function $Z \ge 1$, full three-case detailed balance proof,
  stationarity $\pi \ᵥ* P = \pi$, and uniqueness of $\pi$ whenever $p_i \in (0, 1)$ for all $i$.
- **3-Node Non-Complete Conflict Graph Derivation (Sections III & V)**: Exact verification of the
  8-slot outcome trace on the path graph $0 - 1 - 2$, the $8 \times 8$ transition matrix,
  closed-form partition function $Z = 1 + q_1 p_2 + q_1 p_0 + p_1 + q_1 p_0 p_2$, closed-form
  saturation throughputs $S_0, S_1, S_2$, and exact comparison against the renewal formulas
  (e.g., at $p = (1/2, 1/2, 1/2), T = 2, \sigma = 1$, $S_0 = 6/17$ vs classic renewal $2/15$
  and neighborhood renewal $2/5$, and strict underestimation by both renewal expressions on
  asymmetric probabilities).
- **Network Utility Maximization (Section VI)**: Weighted utility objective
  $J(p) = \sum_i \alpha_i U(S_i(p))$, unit-interval box projection $[x]_{[0,1]} = \min(\max(x, 0), 1)$,
  box-feasibility invariance and variational fixed-point characterization of projected gradient
  ascent, and exact rational partial derivatives $\partial S_m / \partial p_i$ and chain-rule
  utility gradients for the 3-node topology.

*(Empirical Monte Carlo simulation tables and numerical plots in Section VII are experimental
illustrations rather than formal mathematical claims and are outside the theorem scope.)*

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2503_09869`](Papers/arxiv_2503_09869/) | Umbrella module re-exporting all submodules |
| [`Papers.arxiv_2503_09869.Defs`](Papers/arxiv_2503_09869/Defs.lean) | Conflict graph predicates, transition map `step`, `transMatrix`, `succProb`, `saturationThroughput`, and renewal formulas |
| [`Papers.arxiv_2503_09869.MarkovChain`](Papers/arxiv_2503_09869/MarkovChain.lean) | Lemma 1 (`isMarkovChain_randomRecurrence`), CSMA Markov chain (`isMarkovChain_csmaProcess`), stochasticity, `succProb_eq_prod`, and Algorithm 1 |
| [`Papers.arxiv_2503_09869.StationaryT2`](Papers/arxiv_2503_09869/StationaryT2.lean) | Theorem 1 (`stationaryDistT2_detailed_balance`, `stationaryDistT2_isStationary`, `stationaryDistT2_unique`) for $T = 2$ |
| [`Papers.arxiv_2503_09869.ThreeNodeExample`](Papers/arxiv_2503_09869/ThreeNodeExample.lean) | 3-node path graph ($0 - 1 - 2$) 8-slot trace, $8 \times 8$ matrix, closed-form throughputs, and renewal comparison |
| [`Papers.arxiv_2503_09869.UtilityOptimization`](Papers/arxiv_2503_09869/UtilityOptimization.lean) | Weighted utility $J(p)$, $[0, 1]$ projection, projected gradient ascent stationarity, and 3-node partial derivatives |
