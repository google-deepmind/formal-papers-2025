# Approximating 1-in-3 SAT by Linearly Ordered Hypergraph 3-Colouring is NP-Hard

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Andrei Krokhin and Danny Vagnozzi, *"Approximating 1-in-3 SAT by linearly ordered hypergraph 3-colouring is NP-hard"* (`arXiv:2508.14606`, v1).

All definitions, lemmas, propositions, theorems, corollaries, and examples from the compiled paper are formalized unconditionally with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including an unconditional proof of the chain-of-minors NP-hardness criterion (Theorem 2.5) via Gap Label Cover (`CslibFrontier`) and Lovász's Kneser theorem (`PaperLib`).

## Source & Attribution

- **Title**: *Approximating 1-in-3 SAT by linearly ordered hypergraph 3-colouring is NP-hard*
- **Author(s)**: Andrei Krokhin, Danny Vagnozzi
- **Copyright**: Copyright © 2025 Andrei Krokhin, Danny Vagnozzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.14606 (`arXiv:2508.14606v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2508_14606.lean`](Papers/arxiv_2508_14606/) — Root public umbrella exporting all modules.
- [`PCSP.lean`](Papers/arxiv_2508_14606/PCSP.lean) — Finite relational structures, PCSP templates and promise problems (`Cslib.Complexity.PromiseProblem`), polymorphisms, minions, minor chains, `K_k`, `NAE_k`, `LO_k`, `Z`, `Pol(LO_2)` (Example 2.5), and `ApproximateOneInThreeSATConjecture` (Conjecture 2.2).
- [`Recoloring.lean`](Papers/arxiv_2508_14606/Recoloring.lean) — Subset representation `PolLO23`, Kneser lemma (Lemma 3.1 via `PaperLib.Combinatorics.Hypergraph.KneserColoring.ZpTucker`), static boolean sets (Lemma 3.2), `2`-set recolouring (Lemma 3.4 + counterexample for `X = ∅`), upwards closure (Lemma 3.6), complementarity (Lemma 3.7), pure saturations (Corollary 3.8), Lemma 3.9, Lemma 3.10, and `|T_f| ≥ 7`.
- [`SmallArity.lean`](Papers/arxiv_2508_14606/SmallArity.lean) — Arity `≤ 6` classification (Lemma 3.16), coordinate merging `mergeMap`, `CoveredByFourTwoSets`, and the 8-ary counterexample to the literal statement of Proposition 3.17(1) with `X = ∅`.
- [`MinCounterexample1.lean`](Papers/arxiv_2508_14606/MinCounterexample1.lean) — Saturated WLOG (Lemma 3.18), Lemma 3.19, monotonicity (Lemma 3.20), Lemma 3.21, Corollary 3.22, `2`-set types (Lemma 3.23), splitting (Lemma 3.24), and Proposition 3.17(1) (`no_disjoint_nonempty_static_oneSets`, `no_disjoint_static_oneSets_of_saturated`).
- [`MinCounterexample2.lean`](Papers/arxiv_2508_14606/MinCounterexample2.lean) — `2`-element `1`-sets (Lemma 3.25), upwards monotonicity (Lemma 3.26), Lemma 3.27, Lemma 3.28, and Proposition 3.17(2) (`exists_singleton_static_oneSet`).
- [`Structure.lean`](Papers/arxiv_2508_14606/Structure.lean) — `4`-element covering structure (Lemma 3.29), inductive step (Lemma 3.30), and Theorem 3.11 (`structure_pol_lo2_lo3`).
- [`ComponentRep.lean`](Papers/arxiv_2508_14606/ComponentRep.lean) — Polynomial-time connected-component contraction (`componentRep`) and layered tuple encodings for the Baby PCP reduction.
- [`BabyPCP.lean`](Papers/arxiv_2508_14606/BabyPCP.lean) — Unconditional proof of Theorem 2.5 (`pcsp_npHard_of_minorChain`) reducing Gap Label Cover (`Cslib.Complexity.exists_GapLabelCover_npHard`).
- [`Main.lean`](Papers/arxiv_2508_14606/Main.lean) — Lemmas 3.12, 3.13, and 3.14, Theorem 1.1 (`pcsp_lo2_lo3_npHard`), Example 3.1 (`example_nine_ary_non_singleton_I`), and Corollary 3.15 (`pcsp_lo3_lo4_npHard`).

## Main Results Mapped to Source

| Source item | Lean declaration (`Papers.arxiv_2508_14606.*`) |
| :--- | :--- |
| Theorem 1.1 (Section 1.2 & Section 3.4) | `pcsp_lo2_lo3_npHard` |
| Examples 2.1–2.4 (Section 2.1) | `cliqueTemplate`, `naeStruct`, `loTemplate`, `intOneInThreeStruct`, `hasHom_lo2_intOneInThree`, `not_hasHom_intOneInThree_lo` |
| Conjecture 2.2 (Section 2.1) | `ApproximateOneInThreeSATConjecture` |
| Example 2.5 (Section 2.2) | `pol_lo2_eq_projection` |
| Theorem 2.5 (Section 2.2) | `pcsp_npHard_of_minorChain` |
| Lemma 3.1 (Section 3.2) | `exists_small_nonzero_set` |
| Lemma 3.2 (Section 3.3) | `isStatic_iff_exists_booleanPartition` |
| Lemma 3.4 (Section 3.3) | `not_disjoint_twoSets`, `inter_nonempty_of_twoSets`, `empty_ne_two`, `isRecolorableTo_two_iff` (see Formalization Notes) |
| Lemma 3.6 (Section 3.3) | `isRecolorableTo_two_of_subset` |
| Lemma 3.7 (Section 3.3) | `isRecolorableTo_two_of_compl` |
| Corollary 3.8 (Section 3.3) | `exists_saturation`, `exists_pureSaturation` |
| Lemma 3.9 (Section 3.3) | `isStatic_iff_inter_minTwoSetUnion_nonempty` |
| Lemma 3.10 (Section 3.3) | `pureSaturation_ne_of_large_or_subset`, `unique_pureSaturation_ne_iff` |
| Theorem 3.11 (Section 3.3 & Section 3.5) | `structure_pol_lo2_lo3` |
| Lemma 3.12 (Section 3.4) | `no_disjoint_nonempty_disagree_of_nonUnique_pureSaturation` |
| Lemma 3.13 (Section 3.4) | `inter_nonempty_of_unique_pureSaturation` |
| Lemma 3.14 (Section 3.4) | `map_dictating_eq_of_unique_pureSaturation` |
| Example 3.1 (Section 3.4) | `exmp9g`, `exmp9f`, `example_nine_ary_non_singleton_I` |
| Corollary 3.15 (Section 3.4) | `pcsp_lo3_lo4_npHard`, `reduceLO23ToLO34` |
| Lemma 3.16 (Section 3.5) | `small_arity_recoloredProjection` |
| Proposition 3.17(1) (Section 3.5) | `no_disjoint_nonempty_static_oneSets`, `no_disjoint_static_oneSets_of_saturated` (see Formalization Notes) |
| Proposition 3.17(2) (Section 3.5) | `exists_singleton_static_oneSet` |
| Lemma 3.18 (Section 3.5) | `exists_saturated_disjoint_static_oneSets` (see Formalization Notes) |
| Lemma 3.19 (Section 3.5) | `exists_fourTwoSet_mem_pair_of_minCounterexample` |
| Lemma 3.20 (Section 3.5) | `ge_one_of_insert_oneSet` |
| Lemma 3.21 (Section 3.5) | `not_disjoint_oneSets_of_inter_fourTwoSet` |
| Corollary 3.22 (Section 3.5) | `singleton_of_minCounterexample` |
| Lemma 3.23 (Section 3.5) | `IsType01`, `IsType00`, `twoSet_type_dichotomy` |
| Lemma 3.24 (Section 3.5) | `pair_eq_one_of_singleton_and_fourTwoSet` |
| Lemma 3.25 (Section 3.5) | `pair_eq_one_of_not_in_fourTwoSet` |
| Lemma 3.26 (Section 3.5) | `monotone_of_static_subset` |
| Lemma 3.27 (Section 3.5) | `exists_triple_avoiding_oneSets` |
| Lemma 3.28 (Section 3.5) | `no_minCounterexample_part2` |
| Lemma 3.29 (Section 3.5) | `structure_of_saturated_covered`, `structure_of_coveredByFourTwoSets` |
| Lemma 3.30 (Section 3.5) | `structure_of_saturated` |

## Formalization Notes

During formalization of `arXiv:2508.14606`, two minor edge-case omissions concerning the empty set `∅` were identified in intermediate lemmas; both are harmless to all downstream proofs and are repaired with explicit hypotheses while recording compiling counterexamples to the literal statements under standard Lean axioms.

1. **Lemma 3.4 (Section 3.3)**: The characterization *"a boolean set `X` is `2`-recolourable if and only if `X` intersects every `2`-set"* omits the condition `X ≠ ∅`. When `f` has no `2`-sets at all (for example, the unary projection `PolLO23.proj 0`), `X = ∅` vacuously intersects every `2`-set of `f`, yet `∅` can never be a `2`-set of any polymorphism because `(∅, ∅, [n])` is a valid 3-partition whose image under `LO_3` cannot contain two `2`s.
   - **Counterexample witness**: `Papers.arxiv_2508_14606.lem_2set_literal_counterexample` (`Recoloring.lean`).
   - **Sharp repair**: `Papers.arxiv_2508_14606.isRecolorableTo_two_iff` adds the hypothesis `X.Nonempty`, which is satisfied at every downstream call site.

2. **Proposition 3.17(1) and Lemma 3.18 (Section 3.5)**: The literal statement of Proposition 3.17(1) says that any polymorphism `f` of `(LO_2, LO_3)` whose coordinates are covered by `4`-element `2`-sets and which has no small `2`-sets cannot have two disjoint static `1`-sets `X, Y`. Without assuming either `X, Y` are non-empty or `f` is saturated, an 8-ary polymorphism `f` covered by two disjoint-complement `4`-element `2`-sets (taking `f(∅) = 1` and `f({0}) = 1` with boolean partition `(∅, {0}, {1..7})` and `f({1..7}) = 0`) violates the literal statement with `X = ∅` and `Y = {0}`. Every use of Proposition 3.17(1) in the paper applies it either to saturated polymorphisms (where `∅` is never static by Lemma 3.9) or to non-empty sets `X, Y`. Likewise, **Lemma 3.18** inherits this `X = ∅` edge case from Proposition 3.17(1), since no saturation of `f` can keep `∅` static by Lemma 3.9.
   - **Counterexample witness**: `Papers.arxiv_2508_14606.prop_minimal_counterexamples_part1_literal_counterexample` (`SmallArity.lean`).
   - **Sharp repairs**: `Papers.arxiv_2508_14606.no_disjoint_static_oneSets_of_saturated` (for saturated `f`, no non-emptiness needed), `Papers.arxiv_2508_14606.no_disjoint_nonempty_static_oneSets` (for general `f` with `X.Nonempty` and `Y.Nonempty`), and `Papers.arxiv_2508_14606.exists_saturated_disjoint_static_oneSets` for Lemma 3.18 (requiring `X.Nonempty` and `Y.Nonempty`, along with `7 ≤ n` from context; all in `MinCounterexample1.lean`).
