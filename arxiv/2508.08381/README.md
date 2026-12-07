# Competitive Online Transportation Simplified

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Competitive Online Transportation Simplified* by Stephen Arndt,
Benjamin Moseley, Kirk Pruhs, and Marc Uetz (`arXiv:2508.08381v1`).

## Source & Attribution

- **Title**: *Competitive Online Transportation Simplified*
- **Author(s)**: Stephen Arndt, Benjamin Moseley, Kirk Pruhs, Marc Uetz
- **Copyright**: Copyright © 2025 Stephen Arndt, Benjamin Moseley, Kirk Pruhs, Marc Uetz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.08381 (`arXiv:2508.08381v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all compiled definitions, observations, lemmas, theorems, and structural
separations in `main.tex` (`arXiv:2508.08381v1`) unconditionally under standard Lean
axioms, using Mathlib's `MetricSpace` and `SimpleGraph` APIs together with
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree` (`SimpleGraph.IsMST`,
`SimpleGraph.exists_isMST`, `SimpleGraph.edgeWeightSum`).

- Every theorem for the Itinerant Car Problem (Theorem 6) and Online Transportation Problem
  (Theorem 7) is proved for arbitrary metric spaces `(X : Type u) [MetricSpace X]`, arbitrary
  `m > 0`, and arbitrary garage configurations `cfg : GarageConfig X m` (removing the paper's
  without-loss-of-generality distinct-location and unit-minimum-distance normalizations via
  co-located garage deduplication and explicit minimum-distance scaling `δ = minGarageDist`).
- Because the companion graphic `NotMPFS.pdf` referenced in Figure 1 is not present in the
  arXiv source bundle, the 5-vertex unit-capacity power-of-two star tree for the Section 3
  non-MPFS separation is reconstructed directly from the prose of Section 3 (`main.tex:563-586`).

## Main Results

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Conjecture 1 (`conj:2m-1`, L120–123) | `Papers.arxiv_2508_08381.KalyanasundaramPruhsConjecture` | Formal statement of the Kalyanasundaram–Pruhs `(2m - 1)`-competitiveness conjecture for deterministic OTP. |
| Section 1.2 (offline equivalence, L257–267) | `Papers.arxiv_2508_08381.ItinerantCarAlg.optCost_le_cost`, `ItinerantCarAlg.ofOnlineTransportation` | Offline optimal costs of ICP and OTP coincide; every feasible OTP algorithm embeds as a valid ICP algorithm with identical cost. |
| Observation 2 (`obs:inc`, L421–423) | `Papers.arxiv_2508_08381.observation_inc_active`, `Papers.arxiv_2508_08381.observation_inc` | When car `t` reaches walk level `ℓ ≥ 1` from garage `i`, every garage in `T_{ℓ-1}(i)` is full and every car parked there has walk level at most `ℓ - 1`. |
| Lemma 3 (`lemma:inc_count`, L426–428) | `Papers.arxiv_2508_08381.sum_two_pow_level_eq_bottleOpt`, `sum_zpow_level_sub_one_eq_bottleOpt_add`, `lemma_inc_count_literal_counterexample` | Sharp `ℓ(t) ≥ 1` equality `∑_{t : ℓ(t) ≥ 1} 2^(ℓ(t) - 1) = BottleOpt(J, T)`, exact discrepancy identity, and counterexample for the unguarded literal sum (see Formalization Notes). |
| Theorem 4 (`thm:icp_A`, L445–447) | `Papers.arxiv_2508_08381.algorithmA_cost_le`, `Papers.arxiv_2508_08381.algorithmA_valid_and_cost` | Algorithm `A` is valid on power-of-two tree metrics and incurs movement cost at most `(2m - 2) * BottleOpt(J, T)`. |
| Lemma 5 (`lem:bottle4`, L479–482) | `Papers.arxiv_2508_08381.lemma_bottle4`, `Papers.arxiv_2508_08381.lemma_bottle4_unit` | Bottleneck optimum bound `δ * BottleOpt(J, T) ≤ 4 * Opt(I, M)` (and `BottleOpt(J, T) ≤ 4 * Opt(I, M)` when `δ = 1`). |
| Theorem 6 (`thm:icp_B`, L500–502) | `Papers.arxiv_2508_08381.algorithmB_isCompetitive`, `Papers.arxiv_2508_08381.algorithmBOfInjective_isCompetitive` | Algorithm `B` is valid and `(8m - 7)`-competitive for the Itinerant Car Problem on every metric space with `m > 0` garages. |
| Theorem 7 (`thm:otp_main`, L535–538) | `Papers.arxiv_2508_08381.algorithmC_unique_occupancy_increase`, `algorithmC_occupancy_eq`, `algorithmC_cost_le`, `algorithmC_isCompetitive`, `algorithmCOfInjective_isCompetitive` | Algorithm `C` is well-defined, preserves exact garage occupancies relative to Algorithm `B`, satisfies `C(I) ≤ B(I)`, and is `(8m - 7)`-competitive for OTP. |
| Section 3 / Figure 1 (non-MPFS, L563–586) | `Papers.arxiv_2508_08381.algorithmC_not_hasMPFS` | On the 5-vertex unit-capacity power-of-two star tree with matching Eulerian tours, Algorithm `C` does not satisfy the MPFS property. |
| Intended-domain witness | `Papers.arxiv_2508_08381.witness_general_metric` | Joint non-vacuity witness on `ℝ` with `m = 3` distinct garages `![0, 1, 4]`, non-unit capacities `![2, 1, 2]`, and strictly positive `optCost`. |

## Modules

- `Papers/arxiv_2508_08381.lean`: Root module re-exporting all submodules.
- `Papers/arxiv_2508_08381/Defs.lean`: Core OTP/ICP definitions, feasibility, competitiveness, MPFS, and Conjecture 1.
- `Papers/arxiv_2508_08381/TreeMetric.lean`: Weighted trees, bottleneck distance, power-of-two trees, Eulerian tree tours, and the MST cycle property.
- `Papers/arxiv_2508_08381/CarRoute.lean`: Level-walk concatenation `carRoute` and the per-car `(2m - 2) * 2^(ℓ - 1)` route-cost bound.
- `Papers/arxiv_2508_08381/AlgorithmA.lean`: Algorithm `A` transition semantics, invariants `InvActive` / `InvDone`, ejection-chain triangle inequality, and unique occupancy increase.
- `Papers/arxiv_2508_08381/AnalysisA.lean`: Observation 2, Lemma 3 (sharp form, exact real discrepancy identity, and counterexample), Theorem 4, and `ItinerantCarAlg` packaging of Algorithm `A`.
- `Papers/arxiv_2508_08381/AlgorithmB.lean`: Nearest-garage rounding, MST construction via `SimpleGraph.exists_isMST`, power-of-two rounding, Lemma 5, and distinct-garage Algorithm `B`.
- `Papers/arxiv_2508_08381/AlgorithmBLift.lean`: Co-located garage deduplication, fiber lifting, and general Theorem 6 (`algorithmB_isCompetitive`).
- `Papers/arxiv_2508_08381/AlgorithmC.lean`: Generic ICP-to-OTP reduction, Algorithm `C`, Theorem 7 (`algorithmC_isCompetitive`), and the real-line joint witness.
- `Papers/arxiv_2508_08381/NotMPFS.lean`: Explicit 5-vertex star tree and proof of `algorithmC_not_hasMPFS`.

## Formalization Notes

- **Level-zero boundary term in Lemma 3 (`lemma:inc_count`, `main.tex:426-428`, `arXiv:2508.08381v1`):**
  The stated identity in `main.tex:426-428` writes
  $\sum_{t=1}^{k} 2^{\ell(t) - 1} = \mathrm{BottleOpt}(J, T)$ without restricting the sum to cars
  with $\ell(t) \ge 1$. Under the paper's specification of Algorithm `A` (`main.tex:383-384`),
  every car begins on the zero-length level-$0$ walk $W_0(i)$, and the first arriving car always
  parks immediately at its arrival garage at level $0$ (and cannot subsequently be ejected, since
  ejection requires strict inequality $j < b$). Over $\mathbb{R}$, a car with $\ell(t) = 0$
  contributes $2^{0 - 1} = 1/2$ to the unguarded sum while contributing $0$ to
  $\mathrm{BottleOpt}(J, T)$.
  - `Papers.arxiv_2508_08381.sum_zpow_level_sub_one_eq_bottleOpt_add` proves the exact real
    identity
    $$\sum_{t=1}^{k} 2^{\ell(t) - 1} = \mathrm{BottleOpt}(J, T) + \tfrac{1}{2} \lvert \{t : \ell(t) = 0\} \rvert.$$
  - `Papers.arxiv_2508_08381.lemma_inc_count_literal_counterexample` exhibits a 2-garage
    unit-edge power-of-two tree with unit capacities and $k = 2 = \sum_i c_i$ arrivals where
    every standing and local hypothesis holds yet the unguarded real sum strictly exceeds
    $\mathrm{BottleOpt}(J, T)$.
  - `Papers.arxiv_2508_08381.sum_two_pow_level_eq_bottleOpt` proves the sharply repaired
    identity restricting the sum to cars with $\ell(t) \ge 1$ (equivalently setting the level-$0$
    summand to $0$), which matches the proof's telescoping over $j \ge 0$ (`main.tex:432-442`).
    All downstream results — Theorem 4 (`thm:icp_A`), Lemma 5 (`lem:bottle4`), Theorem 6
    (`thm:icp_B`), and Theorem 7 (`thm:otp_main`) — hold verbatim without modification.
