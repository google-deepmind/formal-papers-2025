# Towards Efficient Hash Maps in Functional Array Languages (`arXiv:2508.11443`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of William Henrich Due, Martin Elsman, and Troels Henriksen,
*Towards Efficient Hash Maps in Functional Array Languages* (`arXiv:2508.11443v1`).

All definitions, algorithmic derivations, equivalence proofs, complexity bounds, counterexamples,
and module interfaces are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

> **Scope note**: Every algorithmic construction (Sections 2.1--2.5), expected `O(n)` work bound
> (Sections 2.3.3 and 2.6), and Section 3 key/slice/map interface equivalence is formalized and
> proved faithfully. Two discrepancies in `arXiv:2508.11443v1` are documented with compiling
> counterexamples and sharp repairs below:
> 1. A display-equation typo in `segcollisions` (`main.tex:507`: `flat = sum shape` instead of
>    `flat = sum sshape`, contradicting the prose at `main.tex:512-513`), repaired in
>    `segCollisions`.
> 2. The claimed `O(log n)` expected span of the flattened/sortless Level-2 construction
>    (`main.tex:668-672, 1290-1291`), which is formally refuted in
>    `Papers.arxiv_2508_11443.not_expectedFlattenedSpan_bigO_log` and replaced by matching
>    `O((log n)²)` upper and `Ω((log n)²)` lower bounds.

## Source & Attribution

- **Title**: *Towards Efficient Hash Maps in Functional Array Languages*
- **Author(s)**: William Henrich Due, Martin Elsman, Troels Henriksen
- **Copyright**: Copyright © 2025 William Henrich Due, Martin Elsman, Troels Henriksen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11443 (`arXiv:2508.11443v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization builds directly on canonical upstream libraries rather than duplicating
standard data structures or probabilistic lemmas:

* **`TauCeti.Algebra.BigOperators.Finset.PartialSum`**: `presum` is defined directly in terms of
  `TauCeti.prefixSum`, matching the paper's exclusive prefix-sum usage throughout Sections 2.2--2.5.
* **`CslibFrontier.DataStructure.Dictionary.PerfectHashing.{Table,Construction}`**:
  `TwoLevelConstruction.lean` establishes an exact correspondence (`toPerfectHashing_slot_eq`,
  `toPerfectHashing_runLookup_eq_hashSetMember`) between the paper's flat-array lookup and
  `Cslib.DataStructure.Dictionary.PerfectHashing`, and `Analysis.lean` reuses
  `Cslib.DataStructure.Dictionary.PerfectHashing.Family`.
* **`CslibFrontier.Probability.{HashFamily.Collisions,Product,Concentration}`**:
  `Analysis.lean` builds the `O(n)` expected work bound directly on
  `Cslib.Probability.IsTwoUniversal.tsum_sum_card_filter_sq_le` and
  `Cslib.Probability.IsTwoUniversal.prob_not_injOn_le_half`, and builds the `Ω((log n)²)`
  expected span lower bound on `Cslib.Probability.PMF.pi` and Hoeffding's inequality
  `Cslib.Probability.PMF.pi_sum_le_mean_sub`.
* **`CslibFrontier.Algorithms.Lean.Query.BinarySearch`**:
  `Interface.lean` implements `mk_arraymap`'s binary search directly via
  `Cslib.Algorithms.Lean.lowerBound`, `lowerBound_spec`, and
  `Cslib.Query.countQueries_lowerBoundQ_le`.

Note on Figure 1 (`main.tex:242-339`): `segor` is typed as `[m]int → [n]bool → [n]bool` in the
summary table (`main.tex:261`), whereas its actual uses in `segcollisions` (`main.tex:509, 518`)
and `segresult` (`main.tex:537`) require segmented reduction `[m]int → [n]bool → [m]bool`
returning one Boolean per segment. `Vocabulary.lean` formalizes `segor` as this segmented
reduction. Likewise, `Interface.lean` models Futhark's `with ctx = ... with key = ... with uint = ...`
module refinements as type parameters of `KeyInterface` and `MapInterface`, and makes the RNG
state (Figure 6, `main.tex:1048`) an explicit `SeedSchedule`.

## Module Overview & Paper Map

All public declarations live in `namespace Papers.arxiv_2508_11443` and are re-exported by
`Papers/arxiv_2508_11443.lean`.

| Paper Section / Figure | Source Lines | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| §2.1 Data-parallel vocabulary (Fig. 1) | `main.tex:242-339` | `Vocabulary.lean` | `presum`, `hist`, `groupby`, `dpSort`, `repiota`, `segor`, `scatter`, `dpSort_zip_eq_flatten_groupby` |
| §2.2 Two-level hash set & hash map | `main.tex:340-373` | `TwoLevelConstruction.lean` | `HashConstruction`, `twoLevelHash`, `isWellFormed_of_nonempty`, `isCollisionFree_iff_secondary_injOn`, `hashSetMember_eq_decide_mem`, `hashMapLookup_eq_some_iff`, `toPerfectHashing_runLookup_eq_hashSetMember` |
| §2.3 Functional construction (`make_1`, `make_2`) | `main.tex:374-426` | `Flattened.lean` | `levelTwoHashes`, `hasCollision`, `make2FuelFrom`, `make1Functional`, `make1Functional_isCollisionFree` |
| §2.4 Flattened construction (`segmake_2`, `segmake'_2`) | `main.tex:443-594` | `Flattened.lean` | `segHashesFlat`, `segCollisionsLiteral`, `segCollisions`, `segCollisionsLiteral_misses_collision`, `segMake2AuxFlat_spec`, `make1Flat_eq_make1Functional_on_nonempty` |
| §2.5 Sortless construction | `main.tex:595-654` | `Sortless.lean` | `segHashesSortless`, `segMake2AuxSortless`, `make1Sortless`, `segMake2AuxSortless_eq_segMake2AuxFlat`, `make1Sortless_eq_make1Flat`, `make1Sortless_isCollisionFree`, `derivation_nonvacuity_witness` |
| §§2.3.3 & 2.6 Expected work (`O(n)`) & span (`Θ((log n)²)`) | `main.tex:427-442, 655-673, 1288-1291` | `Analysis.lean` | `expected_sum_sq_bucket_sizes_le`, `bucketFailProb_le_half`, `expected_bucket_trials_le_two`, `expectedLevelTwoWork_le`, `expectedTotalWork_linear`, `single_round_segor_span_le`, `expected_rounds_upper_le`, `expected_span_upper_le`, `uniformHashFamily_isTwoUniversal`, `expectedFlattenedSpan_lower_bound`, `not_expectedFlattenedSpan_bigO_log` |
| §§3.1--3.3 Key, map, and slice interfaces (Figs. 2--4) | `main.tex:674-941` | `Interface.lean` | `KeyInterface`, `KeyInterface.IsValid`, `MapInterface`, `Slice`, `mkSliceKey`, `mkSliceKey_isValid`, `u8Key`, `i32Key`, `strKey`, `strKey_equiv_iff` |
| §3.4 `mk_arraymap`, `mk_hashmap`, equivalence & concrete modules (Figs. 5--7) | `main.tex:943-1098` | `Interface.lean` | `mkArrayMap`, `arrayMapLookup_fromArrayNodup_eq_some_iff`, `arrayMapLookup_query_bound`, `arrayMapLookupSwapped_eq_of_unit`, `arrayMapLookupSwapped_fails_on_strKey`, `mkHashMap`, `hashMapLookup_fromArrayNodup_eq_some_iff`, `hashMap_lookup_eq_arrayMap_lookup`, `hashMap_fromArray_lookup_eq_arrayMap_fromArray_lookup`, `i32ArrayMap`, `i32HashMap`, `stringHashMap`, `interface_nonvacuity_witness` |

## Formalization Notes

1. **Display equation for `segcollisions` (`main.tex:507`, `arXiv:2508.11443v1`)**:
   The display listing for `segcollisions` at `main.tex:507` writes `let flat = sum shape`,
   whereas the immediately following explanation (`main.tex:512-513`) states that `flat` is
   computed "by squaring every element of `shape` and summing it" (`let flat = sum sshape`).
   Using `sum shape` truncates the collision-counting histogram so collisions at secondary hash
   indices `≥ sum shape` are dropped. `Papers.arxiv_2508_11443.segCollisionsLiteral_misses_collision`
   exhibits a concrete counterexample (`shape = [2]`, `hashes = [2, 2]`) where the literal formula
   returns `[false]` while `segCollisions` (using `flat = sum sshape`) returns `[true]`. All
   subsequent theorems in `Flattened.lean` and `Sortless.lean` use the repaired `segCollisions`
   matching the prose specification. Minor parameter typos in the surrounding pseudocode
   (`auxiliary keys' ishape'` at `main.tex:576`, `skeys` at `main.tex:587`, and `okeys` at
   `main.tex:626`) are likewise resolved in `segMake2AuxFlat`, `make1Flat`, and
   `segHashesSortless`.

2. **Expected span of synchronous flattened/sortless `segmake'_2` (`main.tex:668-672, 1290-1291`,
   `arXiv:2508.11443v1`)**:
   Section 2.6 bounds the span of each call to `segor` by `O(log n)` (`main.tex:668-669`) and
   states that the overall expected span of the sortless algorithm is `O(log n)`
   (`main.tex:670-672`, repeated in the Conclusions at `main.tex:1290-1291`). However,
   `segmake'_2` executes synchronous recursive rounds until every bucket succeeds. Under the
   canonical 2-universal uniform hash family `uniformHashFamily n`
   (`Papers.arxiv_2508_11443.uniformHashFamily_isTwoUniversal`), Level 1 creates at least
   `n / 16` size-2 buckets with probability at least `1 / 8`
   (`Papers.arxiv_2508_11443.prob_sizeTwoCount_ge`); each size-2 bucket remains active through
   round `t` independently with probability `4^(-t)`, so by Hoeffding's inequality
   (`Cslib.Probability.PMF.pi_sum_le_mean_sub`) the active flat table size remains at least
   `2^(⌊log₂ n⌋ / 2)` for `Ω(log n)` synchronous rounds, forcing cumulative `segor` span
   `Ω((log n)²)` (`Papers.arxiv_2508_11443.expectedFlattenedSpan_lower_bound`) and formally
   refuting the `O(log n)` expected span bound
   (`Papers.arxiv_2508_11443.not_expectedFlattenedSpan_bigO_log`), unconditionally under
   standard Lean axioms. Conversely, combining the deterministic per-round span `≤ 2 ⌊log₂ n⌋ + 2`
   (`Papers.arxiv_2508_11443.single_round_segor_span_le`) with the `≤ ⌊log₂ n⌋ + 3` expected
   round count (`Papers.arxiv_2508_11443.expected_rounds_upper_le`) gives the matching
   `O((log n)²)` upper bound (`Papers.arxiv_2508_11443.expected_span_upper_le`) for every
   2-universal hash family, establishing the sharp bound `Θ((log n)²)` with no downstream results
   omitted.
