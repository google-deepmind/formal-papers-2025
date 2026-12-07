# Temporal Exploration of Random Spanning Tree Models (`arXiv:2508.03361v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Baguley, Andreas Göbel, Nicolas Klodt, George Skretas, John
Sylvester, and Viktor Zamaraev, *Temporal Exploration of Random Spanning Tree Models*, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Samuel Baguley, Andreas Göbel, Nicolas Klodt, George Skretas, John
Sylvester, and Viktor Zamaraev, *Temporal Exploration of Random Spanning Tree Models*
(`arXiv:2508.03361v1`, https://arxiv.org/abs/2508.03361), verified under standard Lean axioms.

### 1. Boundary Condition `k < n` in Lemma 3.13 and Corollary 3.15

- **Source location**: `arXiv:2508.03361v1`, Section 3.3 (Lemma 3.13 and Corollary 3.15).
- **Note**: Both results quantify over all $k \in \mathbb{N}$ without requiring
  $k < n$, under the hypothesis that vertex $v \in [n]$ has at most $k$ vertices that are
  $(\tau, p)$-close to $v$. When $k \ge n$, every vertex of $[n]$ can be $(\tau, p)$-close to $v$,
  making the $(\tau, p)$-far vertex set $C$ empty; no snapshot can contain an edge with an endpoint
  in $C$, so the probability of a $(B, C)$-linking snapshot is $0 < 1 / 22$ (and in $r \ge 1$
  snapshots the count of linking snapshots is deterministically $0 < 9 r / 220$). Note that in the
  downstream application in Section 3.4, Lemma 3.13 and Corollary 3.15 are invoked with
  $k = \lfloor \sqrt{n} \rfloor < n$, where the condition holds.
- **Verified counterexamples**:
  - `Papers.arxiv_2508_03361.linking_dfsBall_far_counterexample_k_ge_card`
    (`Papers/arxiv_2508_03361/LinkingBall.lean`): on `Fin 2` ($n = 2$) with the Dirac distribution
    on the unique $2$-vertex tree $\top$, $p = 1 / 9$, $k = 2$, and $\tau = 44 = 22 k$, all standing
    and local hypotheses hold (`|(closeFinset)| \le 2`), yet `farFinset = ∅` and the linking
    probability equals $0 < 1 / 22$.
  - `Papers.arxiv_2508_03361.many_linking_snapshots_counterexample_k_ge_card`
    (`Papers/arxiv_2508_03361/LinkingBall.lean`): on the same $n = 2, k = 2$ instance with $r = 1$,
    the probability of seeing at least $9 r / 220$ linking snapshots is $0 < 1 - e^{-1 / 4400}$.
- **Verified repairs**:
  - `Papers.arxiv_2508_03361.prob_linking_dfsBall_far_ge`
    (`Papers/arxiv_2508_03361/LinkingBall.lean`): proves the $\ge 1 / 22$ linking lower bound under
    the sharp additional hypothesis `k < Fintype.card V`.
  - `Papers.arxiv_2508_03361.prob_few_linkingSnapshots_le` and
    `Papers.arxiv_2508_03361.prob_many_linkingSnapshots_ge`
    (`Papers/arxiv_2508_03361/LinkingBall.lean`): prove the $\le e^{-r / 4400}$ and
    $\ge 1 - e^{-r / 4400}$ concentration bounds under `k < Fintype.card V`.

### 2. Edge Count `3n - 2` vs. `3(n / 2) - 2` for Small Even `n` in Proposition 4.4

- **Source location**: `arXiv:2508.03361v1`, Section 4 (Proposition 4.4).
- **Note**: Proposition 4.4 states that for every even
  $n \ge 4$ and $q \in (0, 1)$, there exists a simple graph $G$ on $n$ vertices with $3 n - 2$
  edges carrying an RST lower bound for online exploration. In the proof, $G$ is constructed as the
  ladder graph on $n = 2 k$ vertices ($k = n / 2$ rungs and
  two rails of $k - 1$ edges each), which has $k + 2(k - 1) = 3 k - 2 = 3(n / 2) - 2$ edges rather
  than $3 n - 2$. For $n = 4$ and $n = 6$, no simple graph on $n$ vertices can have $3 n - 2$ edges
  because $3 \cdot 4 - 2 = 10 > 6 = \binom{4}{2}$ and $3 \cdot 6 - 2 = 16 > 15 = \binom{6}{2}$. For
  even $n \ge 8$, $3 n - 2 \le \binom{n}{2}$, so one can also pad the ladder graph with unused edges
  to obtain literally $3 n - 2$ edges while keeping the same spanning-tree distribution.
- **Verified counterexamples**:
  - `Papers.arxiv_2508_03361.not_exists_simpleGraph_three_mul_sub_two_edges_four`
    (`Papers/arxiv_2508_03361/OnlineLower.lean`): proves there is no `SimpleGraph (Fin 4)` with
    $3 \cdot 4 - 2 = 10$ edges.
  - `Papers.arxiv_2508_03361.not_exists_simpleGraph_three_mul_sub_two_edges_six`
    (`Papers/arxiv_2508_03361/OnlineLower.lean`): proves there is no `SimpleGraph (Fin 6)` with
    $3 \cdot 6 - 2 = 16$ edges.
- **Verified repairs**:
  - `Papers.arxiv_2508_03361.online_lower_bound_ladder`
    (`Papers/arxiv_2508_03361/OnlineLower.lean`): proves Proposition 4.4 for
    all even $n \ge 4$ on the ladder graph with $3(n / 2) - 2$ edges.
  - `Papers.arxiv_2508_03361.online_lower_bound_exact_edges_of_ge_eight`
    (`Papers/arxiv_2508_03361/OnlineLower.lean`): proves the literal $3 n - 2$ edge-count statement
    for all even $n \ge 8$.

## Source & Attribution

- **Title**: *Temporal Exploration of Random Spanning Tree Models*
- **Author(s)**: Samuel Baguley, Andreas Göbel, Nicolas Klodt, George Skretas, John Sylvester, Viktor Zamaraev
- **Copyright**: Copyright © 2025 Samuel Baguley, Andreas Göbel, Nicolas Klodt, George Skretas, John Sylvester, Viktor Zamaraev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03361 (`arXiv:2508.03361v1`); arXiv cs.DM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in
`arXiv:2508.03361v1` are formalized in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **General upper bound (Theorem 1.1)**: Every $n$-vertex Random Spanning Tree (RST) model
  can be explored within $O(n^{3/2})$ snapshots with probability at least $1 - e^{-n}$ (via
  $(\tau, p)$-closeness, the temporal DFS stable-or-diffuse dichotomy, linking balls, and
  $\Omega(\sqrt{n})$-sized close components).
- **Linear-in-edges upper bound (Theorem 1.2)**: Every RST model supported on spanning trees of a
  connected graph on $n$ vertices with $m$ edges satisfies $\mathrm{Texp}(\mathcal{G}) \le 54m$ with
  probability at least $1 - \exp(-c\, m^{1/6})$.
- **Uniform star models and online lower bounds**: Exact/asymptotic exploration bounds for uniform
  RST models on $k$ stars (including Theorem 5.3 and Corollary 5.9) and randomized online
  exploration lower bounds (Proposition A.5, Proposition 4.4, and Proposition 5.10).
- **Bounded-degree lower bound (Section 5.3)**: Existence of RST models supported on
  trees of maximum degree at most $d$ (with underlying graph of maximum degree $O(d^2)$) whose
  exploration time exceeds $\sqrt{d}\, n / 50$ with probability $1 - e^{-\Omega(n)}$.
- **Open conjectures**: Conjectures 1.1, 1.2, and 5.4
  are formalized as `Prop`-valued predicates (`DegreeUpperConjecture`, `GreedyApproxConjecture`,
  `HalfStarsConjecture`) in `Papers/arxiv_2508_03361/Basic.lean`.
- **Statement discrepancies**: Two boundary-condition discrepancies identified in the source
  preprint (`k < n` in Lemma 3.13 / Corollary 3.15, and edge count `3n - 2` vs.
  `3(n/2) - 2` in Proposition 4.4 for $n \in \{4, 6\}$) are documented with formal
  counterexamples and verified repairs in `## Formalization Notes`.

## Module Map

### Supporting Library Modules (`PaperLib/`)

- `PaperLib/Probability/Concentration/GeometricSumTail.lean`: Janson's exponential upper-tail
  inequality (Lemma A.2) for sums of independent geometric random variables and sequential
  waiting-time recurrence bounds.
- `PaperLib/Probability/Concentration/OrliczHoeffding.lean`: Sub-Gaussian Orlicz Hoeffding
  inequality (Theorem A.4) bridging tail bounds, `psiOrliczNorm 2`, and `HasSubgaussianMGF`.

### Paper Modules (`Papers/arxiv_2508_03361/`)

- `Papers/arxiv_2508_03361.lean`: Top-level umbrella re-exporting all 14 paper modules.
- `Papers/arxiv_2508_03361/Basic.lean`: Temporal graphs, walks, reachability, Lemma 2.1,
  exploration times, RST models, online algorithms, and open conjectures (Conjectures 1.1, 1.2,
  and 5.4).
- `Papers/arxiv_2508_03361/TemporalDFS.lean`: Closeness relation, static DFS ordering, temporal DFS
  (Algorithm 1), next-vertex distributions (Lemma 3.3, Observation 3.4, Lemma 3.5), and
  DFS balls (Observation 3.7).
- `Papers/arxiv_2508_03361/StableDiffuse.lean`: Phase 1 coin-flipping coupling (Claim 3.10),
  stable-or-diffuse dichotomy (Lemma 3.8), hit-or-escape (Lemma 3.11), and expected
  escape bound (Lemma 3.12).
- `Papers/arxiv_2508_03361/LinkingBall.lean`: Linking snapshots, next-vertex multiplicities
  (Claim 3.14), repaired Lemma 3.13 and Corollary 3.15, and $K_2$
  counterexamples.
- `Papers/arxiv_2508_03361/GeneralUpper.lean`: Theorem 3.2 and general
  $O(n^{3/2})$ upper bound (Theorem 1.1).
- `Papers/arxiv_2508_03361/MinSpanningTree.lean`: Inverse-probability edge weights, Kruskal MST
  bound, fast forest partition (Claim 4.1), and tree Euler tours.
- `Papers/arxiv_2508_03361/FastComponents.lean`: Sequential waiting bounds via Janson's inequality
  (Claim 4.2, Claim 4.3).
- `Papers/arxiv_2508_03361/LinearUpper.lean`: Auxiliary meta-trees and linear-in-edges upper bound
  (Theorem 1.2).
- `Papers/arxiv_2508_03361/OnlineLower.lean`: Randomized box-opening principle
  (Proposition A.5), ladder online lower bound (Proposition 4.4 + formalization note), and
  star online lower bound (Proposition 5.10).
- `Papers/arxiv_2508_03361/StarBottleneck.lean`: Generalized star bottleneck lemma
  (Lemma 5.1), collision stopping times, and non-centre visit times (Lemma 5.2).
- `Papers/arxiv_2508_03361/StarModels.lean`: Birthday-gap renewal law, expectation bounds,
  sub-Gaussian concentration (Lemma 5.5), and non-centre visit-time concentration
  (Corollary 5.6).
- `Papers/arxiv_2508_03361/StarCoupon.lean`: Coupon-collector concentration (Lemma 5.7) and
  star-centre visit-time concentration (Lemma 5.8).
- `Papers/arxiv_2508_03361/StarExploration.lean`: General $k$-star exploration bounds,
  relative concentration, $\lceil n/3 \rceil$-star tight bound (Theorem 5.3), and $n$-star
  $\Theta(n \ln n)$ bound (Corollary 5.9).
- `Papers/arxiv_2508_03361/DegreeLower.lean`: Bounded-degree chained-star tree lower bound
  (Section 5.3) and intended-domain non-vacuity checks.
- `## Formalization Notes`: Formal statement discrepancies, counterexamples, and
  verified repairs.
