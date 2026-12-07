# Deterministic Lifting Theorems for One-Way Number-on-Forehead Communication (`arXiv:2506.12420`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Guangxu Yang and Jiapeng Zhang, *Deterministic Lifting Theorems
for One-Way Number-on-Forehead Communication* (`arXiv:2506.12420`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Deterministic Lifting Theorems for One-Way Number-on-Forehead Communication*
- **Author(s)**: Guangxu Yang, Jiapeng Zhang
- **Copyright**: Copyright © 2025 Guangxu Yang, Jiapeng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12420 (`arXiv:2506.12420v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture hypotheses (not kernel axioms):** `Papers.arxiv_2506_12420.RandomizedOneWayNOFLiftingConjecture` (`Papers/arxiv_2506_12420/Defs.lean`) formalizes Conjecture 5.1 (`DISJ.tex:134-140`) as a `Prop` definition; no theorem proof depends on it.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2506_12420` and build directly on canonical
communication-complexity carriers from `Cslib` and `CslibFrontier` (`NOF.View`, `NOF.view`,
`NOF.IsCylinder`, `NOF.IsCylinderIntersection`, `NOF.cylinderIntersection`, `NOF.discrepancy`,
`NOF.PublicCoin`, `Cslib.RandomizedCost`, `Cslib.Communication.equality`,
`Cslib.Communication.disjointness`, and `Cslib.BitString.signVal`):

- **`Papers/arxiv_2506_12420/Defs.lean`**: Two-party one-way (`OneWayTwoParty`, `occ`, `orcc`),
  `(k + 1)`-player one-way NOF (`OneWayNOF`, `occNOF`, `orccNOF`, `orccNOFPromise`), and two-round
  NOF (`TwoRoundNOF`, `twoRoundNOF`) models; cylinder-intersection slicing of one-way NOF leaves
  (`OneWayNOF.isCylinderIntersection_leaf_slice`); sharp distinct-rows characterization of `occ`
  (`occ_eq_clog_numDistinctRows`, `occ_le_iff_numDistinctRows_le`) and compiling witness for
  Lemma 2.2 (`lemma_one_way_literal_counterexample`); lifted problems (`LiftedInput`,
  `liftNOF`, `occNOF_liftNOF_le_occ`, `orccNOFPromise_liftNOF_le`); prime-field `GIP` (`gipField`,
  `gipMod2`), `indexFun`, `modifiedIndex`, `disjointness3`, and
  `RandomizedOneWayNOFLiftingConjecture`.
- **`Papers/arxiv_2506_12420/Bipartite.lean`**: Bipartite common-neighborhood averaging lemmas
  (`bipartite_common_neighborhood_expect`, `large_intersection_expect`, `exists_large_intersection`)
  and the Hamming-distance common-neighborhood lemma (`hammingDist`, `card_hammingDist_eq`,
  `hamming_ball_tail_le`, `exists_hamming_far_common_neighborhood`).
- **`Papers/arxiv_2506_12420/Disperser.lean`**: Additive character sums over `ZMod q` (`addCharField`),
  Cauchy–Schwarz cylinder-elimination bound (`gip_character_expect_pow_le`,
  `norm_sum_addCharField_gip_le`), prime-field `GIP` disperser over cylinder intersections
  (`gip_disperser_sharp`, `gip_disperser`), uniform NOF discrepancy bound (`discrepancy_gipMod2_le`),
  and the `Ω(n / 2 ^ (k + 1))` public-coin randomized NOF lower bound for `gipMod2`
  (`randomized_nof_gipMod2_lower_bound`, `exists_odd_prime_of_bitLength`,
  `gipMod2_randomized_nof_corollary`).
- **`Papers/arxiv_2506_12420/Lifting.lean`**: Deterministic one-way NOF lifting theorem
  (`occ_le_two_mul_occNOF_add_two`, `main_theorem_universal`, `main_theorem_all_primes`),
  deterministic vs. randomized one-way NOF separation for `EQ ∘ GIP` (`occ_equality_zmod`,
  `orccNOF_liftNOF_equality_le`, `det_vs_rand_oneWayNOF_separation`), one-round vs. two-round
  deterministic NOF separation for `Ind ∘ GIP` (`occ_modifiedIndex_ge`,
  `twoRoundNOF_liftNOF_modifiedIndex_le`, `oneRound_vs_twoRound_NOF_separation`), and concrete
  joint-hypothesis non-vacuity witness (`nonvacuity_witness_prime5`).
- **`Papers/arxiv_2506_12420/Disjointness.lean`**: Density-increment projection machinery (`D0Set`,
  `DsingleSet`, `card_D0Set`, `rectDensity`, `projectRect`, `projectRect_disjoint_Dsingle`,
  `projection_card_increment`, `projection_density_increment`), rectangle pseudorandomness
  (`rectangle_pseudorandom`), and the linear deterministic one-way three-party NOF lower bound for
  set disjointness (`depth_disjointness3_lower_bound`, `occNOF_disjointness3_linear_lower_bound`,
  `occNOF_disjointness3_lower_bound`).
- **`Papers/arxiv_2506_12420.lean`**: Umbrella module re-exporting all five submodules.

## Statement Correspondence

| Source item (`arXiv:2506.12420`) | Lean declaration (`Papers.arxiv_2506_12420.*`) |
| :--- | :--- |
| Lemma 2.2 (`Preliminaries.tex:12-14`) | `occ_eq_clog_numDistinctRows`, `occ_le_iff_numDistinctRows_le`, `lemma_one_way_literal_counterexample` |
| Theorem 1.3 (`Introduction.tex:42-47`, `proof.tex:12-70`) | `occ_le_two_mul_occNOF_add_two`, `main_theorem_universal`, `main_theorem_all_primes` |
| Theorem 1.4 (`EQ ∘ GIP` det vs. rand, `Introduction.tex:62-64`) | `occ_equality_zmod`, `orccNOF_liftNOF_equality_le`, `det_vs_rand_oneWayNOF_separation` |
| Theorem 1.6 (`Ind ∘ GIP` 1-round vs. 2-round, `Introduction.tex:82-84`) | `occ_modifiedIndex_ge`, `twoRoundNOF_liftNOF_modifiedIndex_le`, `oneRound_vs_twoRound_NOF_separation` |
| Theorem 1.7 (`Introduction.tex:89-91`, `DISJ.tex:18-128`) | `depth_disjointness3_lower_bound`, `occNOF_disjointness3_linear_lower_bound`, `occNOF_disjointness3_lower_bound` |
| Lemma 3.1 (`proof.tex:37-42`) | `large_intersection_expect`, `exists_large_intersection` |
| Leaf slice is cylinder intersection (Section 3, `proof.tex:53`) | `OneWayNOF.isCylinderIntersection_leaf_slice` |
| Lemma 3.2 (`proof.tex:59-65`, `proof.tex:149-181`) | `gip_character_expect_pow_le`, `gip_disperser_sharp`, `gip_disperser` |
| Lemma 3.3 (`proof.tex:83-89`) | `bipartite_common_neighborhood_expect` |
| Corollary 3.4 (`proof.tex:183-189`) | `discrepancy_gipMod2_le`, `randomized_nof_gipMod2_lower_bound`, `exists_odd_prime_of_bitLength`, `gipMod2_randomized_nof_corollary` |
| Lemma 4.2 (`DISJ.tex:37-43`) | `hamming_ball_tail_le`, `exists_hamming_far_common_neighborhood` |
| Lemma 4.3 / Theorem A.1 (`DISJ.tex:90-95`, `appendix.tex:5-12`) | `rectangle_pseudorandom` |
| Conjecture 5.1 (`DISJ.tex:134-140`) | `RandomizedOneWayNOFLiftingConjecture` |
| Fact A.4 (`appendix.tex:55-61`) | `projectRect_disjoint_Dsingle` |
| Lemma A.5 (`appendix.tex:65-70`) | `projection_card_increment`, `projection_density_increment` |

## Formalization Notes

- **Lemma 2.2 (`Preliminaries.tex:12-14`, `arXiv:2506.12420`)**: The source preprint states
  that `OCC(f) = C` if and only if the communication matrix `M(f)` contains `2^C` distinct rows.
  When the total number of distinct rows of `f` is not a power of two, both directions of this
  literal biconditional fail. Specifically, for the equality function on `ZMod 3`, the communication
  matrix has `3` distinct rows and `occ equality = 2`, so: (1) `occ equality = 2` holds even though
  no subset of `ZMod 3` has `2^2 = 4` pairwise distinct rows, and (2) `ZMod 3` contains a subset of
  size `2^1 = 2` with pairwise distinct rows even though `occ equality ≠ 1`. This is formalized under
  standard Lean axioms in `Papers.arxiv_2506_12420.lemma_one_way_literal_counterexample`. The
  exact characterization is `occ f = Nat.clog 2 (numDistinctRows f)`
  (`Papers.arxiv_2506_12420.occ_eq_clog_numDistinctRows`), equivalently
  `occ f ≤ c ↔ numDistinctRows f ≤ 2 ^ c` (`Papers.arxiv_2506_12420.occ_le_iff_numDistinctRows_le`).
  All subsequent lifting proofs use this exact characterization without affecting any main theorem.
- **Parameter regimes**: In Theorem 1.3 (`Introduction.tex:42-47`), the notation
  `k, r ≥ 2^{k+1}` is formalized with the intended `k ≥ 1` and `r ≥ 2 ^ (k + 1)`, proving both the
  universal-constant bound `occ f ≤ 4 * occNOF (liftNOF f (gipField q r k))` whenever
  `(k - 1) ^ 2 < q` (`main_theorem_universal`) and the all-primes bound
  `occ f ≤ max 4 (Nat.clog 2 ((k - 1) ^ 2)) * occNOF (liftNOF f (gipField q r k))`
  (`main_theorem_all_primes`). In Corollary 3.4 (`proof.tex:183-189`), the formalized
  statement `gipMod2_randomized_nof_corollary` assumes `n ≥ 3` (ensuring `m = n / 2 ^ (k + 1) ≥ 12`
  so an odd `m`-bit prime exists via Bertrand's postulate, `exists_odd_prime_of_bitLength`).
