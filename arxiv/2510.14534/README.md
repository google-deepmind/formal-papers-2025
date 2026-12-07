# Formalization of *A Non-Constructive Proof of Cantor's Theorem* (`arXiv:2510.14534`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Target source: Saeed Salehi, *A Non-Constructive Proof of Cantor's Theorem*, `arXiv:2510.14534`
(`Non-Constr--Cantor-arxiv.tex`, submitted 2025-10-16).

None. Every compiled theorem, construction, proof argument, and remark in
`Non-Constr--Cantor-arxiv.tex` formalized directly without
statement modifications or formalization notes.

## Source & Attribution

- **Title**: *A Non-Constructive Proof of Cantor's Theorem*
- **Author(s)**: Saeed Salehi
- **Copyright**: Copyright © 2025 Saeed Salehi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14534 (`arXiv:2510.14534v1`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete formalization of `Non-Constr--Cantor-arxiv.tex` (submitted `2025-10-16`; no version suffix `vN` is present in the local license metadata) proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Every formalizable theorem, construction, proof argument, and remark from the compiled source is formalized faithfully in Lean 4 on canonical `Mathlib` carriers (`Set α`, `Set.powerset`, `Finset α`, `Fintype`, `IndexedPartition`, `Setoid.IsPartition`, `Set.encard`, and `Cardinal`).

## Module Structure

- [`Papers/arxiv_2510_14534.lean`](Papers/arxiv_2510_14534/): Root module re-exporting all results of the paper (`Papers.arxiv_2510_14534`).
- [`Constructive.lean`](Papers/arxiv_2510_14534/Constructive.lean): Formalizes the alternative constructive diagonal sets and non-injectivity argument reviewed in the paper:
  - Cantor's anti-diagonal set `cantorDiagSet` ($\mathcal{D}_0 = \{a \in A \mid a \notin f(a)\}$), `cantorDiagSet_notMem_range`, `not_surjective_of_cantorDiagSet`.
  - Quine's $n$-cycle anti-diagonal set `quineDiagSet` ($\mathcal{D}_n$ via `quineRel` and `HasQuineCycle`, plus `hasQuineCycle_iff_tuple`, `quineDiagSet_eq_of_pos` for $n > 0$, and `quineDiagSet_zero_eq_cantorDiagSet`), `quineDiagSet_notMem_range`, `not_surjective_of_quineDiagSet`.
  - Raja's infinite-chain anti-diagonal set `rajaDiagSet` ($\mathcal{D}_\infty$ via `HasRajaChain`), `rajaDiagSet_notMem_range`, `not_surjective_of_rajaDiagSet`.
  - Boolos / Karimi–Salehi §3 constructive theorem `boolos_karimi_salehi_counterexample` (and Boolos's distinct-subsets form `boolos_counterexample`): for every `h : Set α → α`, constructs `B ⊂ C` with `h B = h C` and `h B ∈ C \ B` via an inductive Zermelo/Bourbaki–Witt tower, yielding `not_injective_of_boolos_karimi_salehi`, together with the Choice right-inverse bridge `not_surjective_of_not_injective_powerset` (`Function.surjInv`).
- [`PartitionProof.lean`](Papers/arxiv_2510_14534/PartitionProof.lean): Formalizes Salehi's main non-constructive proof of Cantor's theorem and post-proof remarks:
  - **Finite case**: inductive proofs of `card_powerset_finset_eq_two_pow` ($|\mathscr{P}(A)| = 2^n$) and `lt_two_pow_by_induction` ($n < 2^n$), yielding `card_set_eq_two_pow`, `finite_not_surjective` (via pigeonhole), `finite_exists_notMem_range`, and `finite_subset_exists_notMem_range`.
  - **Partition-diagonalization step**: `pieceMap` ($f_i(x) = f(x) \cap A_i$, proved via `image_pieceMap_eq_inter`), `partition_exists_notMem_range`, `partition_powerset_exists_notMem_range` (on `Set.powerset (A i)`), and `isPartition_exists_notMem_range`.
  - **Infinite case**: `infinite_exists_pair_partition` and `infinite_exists_isPartition_gt_one`, partitioning any infinite type into nonempty pairwise disjoint finite parts of cardinality `2 > 1` via `α × Bool ≃ α`, yielding `cantor_not_surjective`, `cantor_theorem`, `cantor_theorem_set`, and `cantor_theorem_powerset`.
  - **Singleton vs. multi-element remark**: `singletonPartition`, `singleton_map_unique_missed`, `singleton_unique_missed`, `singleton_partition_recovers_cantor`, and `iUnion_singleton_sdiff_eq_cantorDiagSet` showing that singleton parts uniquely recover Cantor's $\mathcal{D}_0 = \bigcup_{a \in A} [\{a\} \setminus f(a)]$, contrasted with `two_le_two_pow_sub` and `exists_two_missed_of_one_lt_card` showing at least two subsets are missed on every finite part of size `> 1`.
- `## Formalization Notes`: Formalization notes (none).
