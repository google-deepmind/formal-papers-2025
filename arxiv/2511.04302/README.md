# Two-Scale Frostman Measures (`arXiv:2511.04302v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Nicolás Angelini, Úrsula Molter
- **Title**: *Two-Scale Frostman Measures*
- **Preprint**: `arXiv:2511.04302v2` (https://arxiv.org/abs/2511.04302)

All definitions, intermediate lemmas, propositions, theorems, and proofs are formalized in
`namespace Papers.arxiv_2511_04302` on the canonical Euclidean space carrier
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2511_04302/Defs.lean` | Classical dyadic partition `𝒟_n` of `ℝ^d` (`dyadicCoord`, `dyadicCubeSet`, `dyadicAncestor`, `dyadicChildren`, `nearbyDyadicCubes`, `activeDyadicCubes`), Definition 2.1 countable-cover intermediate-dimension definitions (`lowerDiamBound`, `IsIntermediateCover`, `coverDiamSum`, `lowerIntermediateDimSet`, `lowerIntermediateDim`, `upperIntermediateDimSet`, `upperIntermediateDim`) paired with `PaperLib`'s `Metric.lowerIntermediateDim` and `Metric.upperIntermediateDim`, Definition 3.1 of dyadic branching number `𝒩_n(E)` and dyadic dimension `𝒟(E)` (`activeChildCount`, `dyadicMinBranching`, `dyadicDim`), Frostman measure predicates (`IsClassicalFrostmanMeasure`, `IsIntermediateFrostmanMeasure`, `twoScaleFrostmanBound`, `IsTwoScaleFrostmanMeasure`), and Question 3.1 (`TwoScaleLowerDimQuestion`, `TwoScaleHausdorffDimQuestion`). |
| `Papers/arxiv_2511_04302/Preliminaries.lean` | Classical Frostman's lemma equivalence (Eq. (1), `classical_frostman_closed_iff`, `exists_classicalFrostmanMeasure_of_lt_dimH`), closed axis-aligned cubes (`closedAxisCube`), Section 2 intermediate-dimension inequalities and `PaperLib` bridges (`upperIntermediateDim_le_upperBoxDim`, `lowerIntermediateDim_le_lowerBoxDim`, `dimH_le_lowerIntermediateDim`, `lowerIntermediateDim_eq_metric`, `upperIntermediateDim_eq_metric`, `upperIntermediateDim_le_of_isBounded`, `dimension_chain_of_isCompact`, `intermediateDims_zero_eq_zero_of_countable`), isolated-point vanishing of lower dimension (`lowerDim_eq_zero_of_hasIsolatedPoint`), and Section 3 dyadic dimension comparisons (`dyadicDim_le_lowerDim`, `dyadicDim_eq_zero_of_isCompact_dim_one`, `dyadicDim_lt_lowerDim_unitCube_one`). |
| `Papers/arxiv_2511_04302/DyadicConstruction.lean` | Section 3 dyadic measure construction: branching products `Φ_{m+1}(Q)` (`dyadicBranchingProd`, `rpow_le_dyadicBranchingProd`), initial level-`m` dyadic weights `μ_m` and inductive proportional capping `μ_{m-k}` (`dyadicInitWeight`, `dyadicCappedWeight`, `dyadicLevelMass`, `sum_dyadicCappedWeight_le`, `exists_saturated_dyadicAncestor`), maximal saturated dyadic covers and total mass lower bounds (`div_lt_sum_dyadicCappedWeight_of_cover_lower_bound`), and Prokhorov weak-* extraction of intermediate and two-scale `(δ, s, t)`-Frostman Radon probability measures (`exists_intermediateFrostmanMeasure_of_cover_lower_bound`, `exists_twoScaleFrostmanMeasure_of_cover_lower_bound`). |
| `Papers/arxiv_2511_04302/MainResults.lean` | Proposition 1.1 (Eq. (2), `proposition_1_1_lower`, `proposition_1_1_upper`, `proposition_1_1`), Theorem 3.2 (Eq. (4), `theorem_3_2_upper`, `theorem_3_2_lower`, `theorem_3_2`) and the unnumbered Introduction Theorem (Eq. (3), `intro_main_theorem`), Question 3.1 hierarchy (`twoScaleLowerDimQuestion_of_twoScaleHausdorffDimQuestion`), and concrete joint non-vacuity on the compact alternating binary Cantor set `alternatingDyadicCantorSet ⊆ EuclideanSpace ℝ (Fin 2)` (`dyadicDim_alternatingDyadicCantorSet`, `theorem_3_2_nonvacuous_on_alternatingDyadicCantorSet`). |

## Conditional Hypotheses

Open Question 3.1 is formalized as two named `Prop` definitions (`TwoScaleLowerDimQuestion` and
`TwoScaleHausdorffDimQuestion`) rather than assumed as an axiom.

## Source & Attribution

- **Title**: *Two-Scale Frostman Measures*
- **Author(s)**: Nicolas Angelini, Ursula Molter
- **Copyright**: Copyright © 2025 Nicolas Angelini, Ursula Molter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.04302 (`arXiv:2511.04302v2`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records mathematical discrepancies, minor typographical alignments, and convention
clarifications identified in the source preprint `Two-Scale_Frostman_Measures__2_.tex`
(`arXiv:2511.04302v2`), together with their formal counterexamples and repairs in
`namespace Papers.arxiv_2511_04302`.

### 1. Section 3, Proof of Theorem 3.2 (line 311): Inductive Capping Formula vs. Monotonicity Eq. (8)

- **Compiled source location**: `Two-Scale_Frostman_Measures__2_.tex`, Section 3, proof of
  Theorem 3.2, line 311 and Eq. (8) (line 326).
- **Statement in `arXiv:2511.04302v2`**:
  In the inductive step from `μ_{m-k}` to `μ_{m-k-1}` (line 311), for `Q ∈ 𝒟_n` with `n ≥ m - k`,
  the paper writes `μ_{m-k-1}(Q) = 2^{-(m-k-1)t} / Φ_{m-k}(Q)` when
  `μ_{m-k}(Q^{*(n-(m-k-1))}) > 2^{-(m-k-1)t}`, and `μ_{m-k}(Q)` otherwise, and then asserts in
  Eq. (8) (line 326) that `μ_{m-ℓ}(·) ≤ μ_{m-ℓ+1}(·) ≤ … ≤ μ_m(·)`.
- **Mathematical analysis**:
  At step `k = 0` (passing from `μ_m` to `μ_{m-1}`, line 269), all active level-`m` children of
  `Q^{*(n-(m-1))} ∈ 𝒟_{m-1}` carry equal weight `2^{-mt}`, so dividing the cap `2^{-(m-1)t}` by
  `Φ_m(Q)` coincides with scaling `μ_m(Q)` proportionally by
  `2^{-(m-1)t} / μ_m(Q^{*(n-(m-1))}) < 1`. However, for `k ≥ 1`, different active level-`(m-k)`
  children of `P = Q^{*(n-(m-k-1))} ∈ 𝒟_{m-k-1}` can have unequal weights under `μ_{m-k}` (if one
  child was capped at step `k - 1` while another was not). Replacing `μ_{m-k}(Q)` by the uniform
  branching ratio `2^{-(m-k-1)t} / Φ_{m-k}(Q)` can then strictly increase the weight of an
  uncapped child, violating `μ_{m-k-1}(Q) ≤ μ_{m-k}(Q)` in Eq. (8).
- **Formal counterexample**:
  In `Papers/arxiv_2511_04302/DyadicConstruction.lean`,
  `Papers.arxiv_2511_04302.line311CounterexampleSet` and
  `Papers.arxiv_2511_04302.line311_literal_formula_violates_monotonicity` exhibit a compact
  3-point subset of `[0, 1) ⊂ ℝ^1` at base level `m = 2` with `2^{-t} = 2/3` for which
  `P = [0, 1) ∈ 𝒟_0` has two active level-`1` children `P_1 = [0, 1/2)` (with 2 active level-`2`
  children) and `P_2 = [1/2, 1)` (with 1 active level-`2` child `Q_{2,1}`). After step `k = 0`,
  `μ_1(P_1) = 2/3` and `μ_1(P_2) = μ_1(Q_{2,1}) = 4/9`, so `μ_1(P) = 10/9 > 1 = 2^0`, while the
  literal formula of line 311 assigns `2^0 / Φ_1(Q_{2,1}) = 1/2 > 4/9 = μ_1(Q_{2,1})`.
- **Formal repair**:
  In `Papers/arxiv_2511_04302/DyadicConstruction.lean`, `rescaleDyadicWeight` and
  `dyadicCappedWeight` perform proportional capping
  `μ_{m-k-1}(Q) = μ_{m-k}(Q) · (2^{-(m-k-1)t} / μ_{m-k}(Q^{*(n-(m-k-1))}))` whenever
  `μ_{m-k}(Q^{*(n-(m-k-1))}) > 2^{-(m-k-1)t}` (which agrees with `2^{-(m-1)t} / Φ_m(Q)` at
  `k = 0`). Under proportional capping, Eq. (7) (`sum_dyadicCappedWeight_le`), Eq. (8)
  (`dyadicCappedWeight_anti`, `dyadicLevelMass_anti`), saturation propagation
  (`exists_saturated_dyadicAncestor`), and Theorem 3.2 (`theorem_3_2`) hold unconditionally.

### 2. Section 3, Definition 3.1 (lines 135, 197–203) in Dimension `d = 1`: Half-Open Dyadic Partition and `𝒟(E) = 0`

- **Compiled source location**: `Two-Scale_Frostman_Measures__2_.tex`, Section 2 (line 135) and
  Section 3, Definition 3.1 (lines 197–203) and Theorem 3.2 (lines 208–214).
- **Statement in `arXiv:2511.04302v2`**:
  Line 135 defines `𝒟_n` as the partition of `ℝ^d` into half-open disjoint dyadic cubes, and
  Definition 3.1 defines `𝒩_n(E) = min_{Q ∈ 𝒟_n} #{Q' ∈ 𝒟_{n+1} : Q' ∩ (E ∩ Q) ≠ ∅}` (over active
  cubes `Q ∈ 𝒟_n` intersecting `E`) and `𝒟(E) = liminf_{n → ∞} (log 𝒩_n(E) / log 2)`.
- **Mathematical analysis**:
  In dimension `d = 1`, for every nonempty compact set `E ⊂ ℝ^1`, the maximum `x^* = max E ∈ E`
  lies in a unique half-open level-`n` dyadic interval `Q_n = [m_n 2^{-n}, (m_n + 1) 2^{-n})`.
  Because the binary expansion of `x^*` in half-open intervals cannot have digit `1` for all
  sufficiently large `n`, there exist infinitely many levels `n` such that
  `x^* < (m_n + 1/2) 2^{-n}`. At every such level `n`, `E ∩ Q_n` is contained entirely in the
  left child `[2 m_n 2^{-(n+1)}, (2 m_n + 1) 2^{-(n+1)})`, so `𝒩_n(E) = 1` for infinitely many
  `n`, and consequently `𝒟(E) = 0` for every compact set `E ⊂ ℝ^1` under half-open dyadic
  intervals. In dimensions `d ≥ 2`, by contrast, compact subsets of `[0, 1)^d` can alternate
  branching coordinates across even and odd dyadic levels so that `𝒩_n(E) ≥ 2` for all `n ∈ ℕ`
  and `𝒟(E) ≥ 1 > 0` under the exact half-open dyadic partition `𝒟_n`.
- **Formal verification**:
  - `Papers.arxiv_2511_04302.dyadicDim_eq_zero_of_isCompact_dim_one` in
    `Papers/arxiv_2511_04302/Preliminaries.lean` proves that `𝒟(E) = 0` for every compact subset
    `E ⊂ EuclideanSpace ℝ (Fin 1)` under the half-open dyadic partition, and
    `dyadicDim_lt_lowerDim_unitCube_one` deduces `𝒟([0, 1]) = 0 < 1 = dim_L([0, 1])` (confirming
    line 402 that the reverse inequality to `𝒟(E) ≤ dim_L E` does not hold).
  - `Papers.arxiv_2511_04302.alternatingDyadicCantorSet`,
    `Papers.arxiv_2511_04302.dyadicDim_alternatingDyadicCantorSet`, and
    `Papers.arxiv_2511_04302.theorem_3_2_nonvacuous_on_alternatingDyadicCantorSet` in
    `Papers/arxiv_2511_04302/MainResults.lean` construct a compact subset of
    `EuclideanSpace ℝ (Fin 2)` with `𝒩_n(E) = 2` for all `n ∈ ℕ` and `𝒟(E) = 1 > 0`, proving that
    all hypotheses of Theorem 3.2 are jointly satisfied under the half-open dyadic partition.

### 3. Minor Domain Conventions and Typographical Alignments

- **Standing convention `θ ≤ 1` in the Introduction Theorem and Theorem 3.2**:
  In the `.tex` source, both the unnumbered Introduction Theorem (Section 1, line 114) and
  Theorem 3.2 (Section 3, line 208) write `θ > 0` without repeating `θ ≤ 1`, whereas
  `θ`-intermediate dimensions are defined for `0 ≤ θ ≤ 1` in Definition 2.1 (and for `θ > 1` and
  `δ ∈ (0, 1)`, the coarse-scale interval `[δ^{1/θ}, δ]` is empty). The formalization explicitly
  includes `θ ≤ 1` in `intro_main_theorem`, `theorem_3_2_upper`, `theorem_3_2_lower`, and
  `theorem_3_2`, matching Definition 2.1 and Proposition 1.1.
- **Omitted `s ≤ t` in the lower-intermediate branch of the Introduction Theorem and radius typo in Eq. (4)**:
  In the lower-intermediate-dimension branch of the unnumbered Introduction Theorem (Section 1,
  line 125), the condition `s ≤ t` is omitted, although it is stated in the
  upper-intermediate-dimension branch (line 115) and in both branches of Theorem 3.2 (lines 209
  and 213); `intro_main_theorem` includes `s ≤ t` in both branches. In Eq. (4) of Theorem 3.2
  (Section 3, line 210), the second branch prints `δ ∈ [δ^{1/θ}, δ]` instead of
  `r ∈ [δ^{1/θ}, δ]` (as in Eq. (3)); `IsTwoScaleFrostmanMeasure` and `twoScaleFrostmanBound`
  formalize the intended radius range `r ∈ [δ^{1/θ}, δ]`.
- **Inequality direction `s ≤ t` in Question 3.1**:
  In Question 3.1 (Section 3, line 404), the `.tex` source writes `t ≤ s`, reversing the
  two-scale exponent ordering `s ≤ t` used throughout the paper. Both
  `TwoScaleLowerDimQuestion` and `TwoScaleHausdorffDimQuestion` in
  `Papers/arxiv_2511_04302/Defs.lean` formalize the intended condition `s ≤ t`.
- **Intermediate dimensions via `PaperLib`, countable covers, and `θ = 0` convention in Definition 2.1**:
  Definition 2.1 uses canonical `ℝ≥0∞`-valued intermediate dimensions (`Metric.lowerIntermediateDim` and `Metric.upperIntermediateDim` from `PaperLib.Topology.MetricSpace.IntermediateDimension.Basic`) matching `dimH`, `Metric.lowerDim`, and `Metric.lowerBoxDim`/`Metric.upperBoxDim`, agreeing with `dimH` at `θ = 0` (`Metric.lowerIntermediateDim_zero`, `Metric.upperIntermediateDim_zero`, and `intermediateDims_zero_eq_zero_of_countable` in `Preliminaries.lean`) and with the indexed/countable `[δ^{1/θ}, δ]` diameter-window formulation for `θ ∈ (0, 1]` (`Metric.lowerIntermediateDim_euclidean_eq_iInf_indexed_diam`, `Metric.upperIntermediateDim_euclidean_eq_iInf_indexed_diam`). In `Defs.lean`, `IsIntermediateCover`, `lowerIntermediateDimSet`, `lowerIntermediateDim`, `upperIntermediateDimSet`, and `upperIntermediateDim` quantify over countable covers `{U_i}_{i ∈ I}` (`Countable I`) with `lowerDiamBound δ 0 = 0` guarding `δ^{1/θ}` at `θ = 0`, and `coverDiamSum` (`∑' i, |U_i|^s`) paired with `Summable`; in `Preliminaries.lean`, `lowerIntermediateDim_eq_metric` and `upperIntermediateDim_eq_metric` prove they coincide with `Metric.lowerIntermediateDim` and `Metric.upperIntermediateDim` on bounded sets for `θ ∈ (0, 1]`.
