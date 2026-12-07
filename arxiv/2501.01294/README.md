# Minimum Degree in Simplicial Complexes (`arXiv:2501.01294v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Reiher and Bjarne Schülke, *Minimum degree in simplicial
complexes* (`arXiv:2501.01294v1`). Every definition, construction, fact, lemma, claim, remark,
example, corollary, and theorem of Sections 1–6 is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with all declarations inside `namespace Papers.arxiv_2501_01294`.

## Formalization Notes

### 1. Singleton in `𝒬₃` in Case 2 (`|A| = 2`) of Claim 5.10 (Section 5 Peeling Estimate)

- **Source location**: `main.tex` (`arXiv:2501.01294v1`), Section 5
  ("Mountains"), Case 2 (`|A| = 2`) of Claim 5.10 (the peeling claim
  preceding Claim 5.11), lines 2114–2120 (within lines
  2019–2151).
- **Note**: In Case 2 (`|A| = 2`, `x ∈ A ⊆ K`, `d ≥ 5`), the proof defines
  `𝒬 = {L : x ∈ L ⊆ K and L ∉ 𝔅₁}` and partitions `𝒬 = 𝒬₁ ⊔ 𝒬₂ ⊔ 𝒬₃` with
  - `𝒬₁ = {L ∈ 𝒬 : A ⊆ L and |L| ≥ 4}`,
  - `𝒬₂ = {L ∈ 𝒬 : A ⊆ L and |L| ≤ 3}`,
  - `𝒬₃ = {L ∈ 𝒬 : A ⊈ L}`,
  setting `ε = |𝒬₁|`. It then asserts that Claim 5.5(iv) (`K^(2) ⊆ 𝔅₁`) implies `|L| ≥ 3` for
  every `L ∈ 𝒬₃`, and that `L ↦ L ∪ A` defines an injection `𝒬₃ → 𝒬₁`, concluding `|𝒬₃| ≤ ε`.
  However, because every edge of a mountain `𝔅₁` has cardinality at least `2`, `{x} ∉ 𝔅₁` always
  holds; since `x ∈ {x} ⊆ K` and `A` (`|A| = 2`) is not a subset of `{x}`, the singleton `{x}`
  always belongs to `𝒬₃` (`singleton_mem_q3_and_card_lt_three`), has cardinality `1 < 3`, and maps
  under `L ↦ L ∪ A` to `A ∉ 𝒬₁` (`|A| = 2 < 4`). Thus neither `∀ L ∈ 𝒬₃, |L| ≥ 3` nor
  `|𝒬₃| ≤ ε` holds in general.
- **Counterexample (`Papers.arxiv_2501_01294.peeling_case_two_counterexample`)**: Take `d = 5`,
  `m = 3`, `t = 1`, `V = {0, 1, …, 9}`, `K = {0, 1, 2, 3, 4, 5}`, `K' = {0, 1, 6, 7, 8, 9}`,
  `A = {0, 1}`, `x = 0`, `f = 0`, and `𝔅₁` whose edge set consists of all `2`-to-`5`-element
  subsets of `K` except `K \ {1}` together with all `2`-to-`5`-element subsets of `K'` except
  `K' \ {1}`. This construction satisfies all satisfiable standing Section 5 assumptions—namely
  `IsMountainTupleValid 5 3 V 𝔅 0` (every vertex in `K ∩ K'` has degree `57` or `59`, and every
  vertex outside `K ∩ K'` has degree `29 = 2^5 - 3`), `∀ F ∈ 𝔅₁.edges, |F| ≤ 5`, and Claim 5.2's
  inclusion-maximal degree condition (`∀ M` maximal in `𝔅₁`, `|M| = 5` contains at least three
  vertices of degree `≤ 29`)—as well as all local hypotheses of Claim 5.10 (`K` and `K'` are
  distinct `(5, 3)`-conglomerates with `A ⊆ K ∩ K'`, `max 2 (|K ∩ K'| - 1) = 2 ≤ |A| ≤ 3`, and
  `x ∈ A`). Yet `𝒬 = {{0}, K \ {1}, K}`, `𝒬₁ = {K}` (`ε = 1`), and `𝒬₃ = {{0}, K \ {1}}`, so
  `{0} ∈ 𝒬₃` has `|{0}| = 1 < 3` and `|𝒬₃| = 2 > 1 = ε`.
- **Adjusted formulation and downstream impact (`Papers.arxiv_2501_01294.peeling_case_two_repair` and
  `sdiff_le_eps_add_of_card_eq_two`)**: Removing `{x}` from `𝒬₃` restores `|L| ≥ 3` for all
  `L ∈ 𝒬₃ \ {{x}}`, so `L ↦ L ∪ A` maps `𝒬₃ \ {{x}}` injectively into `𝒬₁`, giving
  `|𝒬₃ \ {{x}}| ≤ ε` and `|𝒬₃| ≤ ε + 1`. Together with `|𝒬₂| ≤ 1`, this yields
  `δ = |𝒬| ≤ 2ε + 2` (in place of `δ ≤ 2ε + 1`). Combined with Claim 5.5(iii) (`δ ≤ 2m - 1`), one
  obtains `2(δ - ε) ≤ δ + 2 ≤ 2m + 1`, whence by integrality/parity `δ - ε ≤ m`, preserving the
  conclusion `d_{𝔅₁'}(x) ≥ 2^d - m` of Claim 5.10 and all downstream theorems (Claim 5.11,
  Theorem 5.1, and Theorem 1.1) intact.

## Source & Attribution

- **Title**: *Minimum degree in simplicial complexes*
- **Author(s)**: Christian Reiher, Bjarne Schülke
- **Copyright**: Copyright © 2025 Christian Reiher, Bjarne Schülke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01294 (`arXiv:2501.01294v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: Sections 1–6 in full, including Theorem 1.1 (`alpha_two_pow_sub_eq`:
  `α(2^d - m) = (2^(d + 1) - m) / (d + 1)` for `1 ≤ m ≤ d`), Theorem 1.2 (`alpha_eleven_eq`:
  `α(11) = 53 / 10`), Theorem 5.1 (`mountain_bound`), and Theorem 6.1 (`beyond_mountain_bound`),
  together with joint non-vacuity and equality witnesses (`isMountainTupleValid_truncatedPowerComplex`
  and `isBeyondValid_beyondComplex_four`).
- **Carrier bridge**: `FinSimplicialComplex` is canonically bridged to Mathlib's
  `PreAbstractSimplicialComplex` via `FinSimplicialComplex.equivFinitePreAbstractSimplicialComplex`.
- **Non-theorem prose boundaries**: The Section 1 overview table summarizing previously known values
  of `α(d)` for `d ≤ 16` from earlier literature and the informal introductory mention of `α(17)`
  and `α(20)` as unproved future-work checks are outside the paper's theorems (`α(5)`, `α(11)`,
  `α(2^d - 1)`, `α(2^d - 2)`, and `α(2^d - m)` for `1 ≤ m ≤ d` are all proved here).
- **Note**: One intermediate step adjustment in Case 2 of Claim 5.10
  (`main.tex`, lines 2115–2120) is documented with a compiling counterexample and adjusted formulation in
  `## Formalization Notes`.

## Module Map

| Module | Sections / Contents | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2501_01294.lean`](Papers/arxiv_2501_01294/) | Umbrella re-export | Imports all 11 modules |
| [`Defs.lean`](Papers/arxiv_2501_01294/Defs.lean) | §1, §5–6 foundational carriers | `FinSimplicialComplex`, `equivFinitePreAbstractSimplicialComplex`, `admissibleSet`, `alpha`, `Mountain`, `toMountain` |
| [`UpperBounds.lean`](Papers/arxiv_2501_01294/UpperBounds.lean) | §2 existence of `α` & Constructions 1–3 | `alpha_isGreatest`, `powerComplex`, `truncatedPowerComplex`, `beyondComplex`, `alpha_two_pow_sub_le`, `alpha_eleven_le` |
| [`Inequalities.lean`](Papers/arxiv_2501_01294/Inequalities.lean) | §3.1 elementary inequalities | `exists_eq_of_sum_two_pow_sub_one_ge`, `two_pow_sub_one_div_two_mul_ge`, `dmqrr_first`, `dmqrr_second`, `cor_ineq2` |
| [`Katona.lean`](Papers/arxiv_2501_01294/Katona.lean) | §3.2 colex initial segments, Katona & Frankl | `colexInitSegOn`, `IsMComplex`, `IsMComplex.weighted_katona`, `beta_le_alpha`, `alpha_two_pow_sub_one_eq`, `alpha_two_pow_sub_two_eq` |
| [`AlphaFive.lean`](Papers/arxiv_2501_01294/AlphaFive.lean) | §3.3 weighted `d = 5` case | `half_sum_add_card_edges_gt`, `alpha_five_eq` |
| [`LocalLemmas.lean`](Papers/arxiv_2501_01294/LocalLemmas.lean) | §4 local complex weight bounds | `sum_inv_card_add_one_ge_of_card_vertices_eq`, `sum_inv_card_add_one_ge_of_card_vertices_gt`, `exists_sum_inv_card_add_one_ge_of_card_vertices_gt`, `sum_inv_card_add_one_ge_simple` |
| [`Conglomerates.lean`](Papers/arxiv_2501_01294/Conglomerates.lean) | §5 conglomerates & peeled/split mountains | `IsConglomerate`, `IsConglomerate.card_inter_le_one_of_four`, `peeledMountain`, `splitMountain`, `degree_peeledMountain_ge` |
| [`MountainWeights.lean`](Papers/arxiv_2501_01294/MountainWeights.lean) | §5 vertex weights & isolated conglomerate sums | `IsMountainTupleValid`, `three_le_filter_degree_le_of_minimal`, `IsConglomerate.sum_mountainVertexWeight_ge` |
| [`Mountains.lean`](Papers/arxiv_2501_01294/Mountains.lean) | §5 intersection, averaging, Theorems 5.1 & 1.1 | `IsConglomerate.card_inter_le_one`, `sum_mountainVertexWeight_div_conglomerateCount_ge`, `mountain_bound`, `isMountainTupleValid_truncatedPowerComplex`, `alpha_two_pow_sub_eq`, `peeling_case_two_counterexample`, `peeling_case_two_repair` |
| [`NewRegimesQuadruples.lean`](Papers/arxiv_2501_01294/NewRegimesQuadruples.lean) | §6 multi-weight setup & quadruple intersection | `beyondObjective`, `IsBeyondValid`, `IsBeyondMinimal`, `card_le_four_of_mem_first`, `card_inter_le_one_of_isQuadruple` |
| [`NewRegimes.lean`](Papers/arxiv_2501_01294/NewRegimes.lean) | §6 quadruple averaging, Theorems 6.1 & 1.2 | `quadrupleCount`, `sum_beyondVertexWeight_div_quadrupleCount_ge`, `beyond_mountain_bound`, `isBeyondValid_beyondComplex_four`, `alpha_eleven_eq` |
