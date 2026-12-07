# Computation of Interpolants for Description Logic Concepts in Hard Cases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jean Christoph Jung, Jędrzej Kołodziejski, and Frank Wolter, *"Computation of Interpolants for Description Logic Concepts in Hard Cases"* (`arXiv:2507.15689`), establishing all lemmas, theorems, and examples unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Computation of Interpolants for Description Logic Concepts in Hard Cases*
- **Author(s)**: Jean Christoph Jung, Jędrzej Kołodziejski, Frank Wolter
- **Copyright**: Copyright (c) 2025 the author(s)
- **Source**: https://arxiv.org/abs/2507.15689 (`arXiv:2507.15689v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies the computation and succinctness of `ALC(Σ)` interpolants for description logic concepts under `ALCH` ontologies (with role hierarchies) and `ALCQ` ontologies (with qualified number restrictions), where Craig interpolation does not follow from uniform interpolation:

1. **Criterion via joint bisimilar consistency (Lemma 1)**: Existence of an `ALC(Σ)` interpolant between `C` and `D` under an `ALCH` or `ALCQ` ontology `O` is equivalent to the failure of joint `Σ`-bisimilar consistency of `C` and `¬D` under `O`.
2. **Non-elementary uniform interpolant lower bounds (Theorems 3 & 7)**: For both `ALCH` ontologies and `ALCQ` concepts, there exist fixed instances whose `(Σ, n)`-uniform `ALC` interpolants require size at least `Tower(n - 2)`.
3. **Double-exponential DAG construction for `ALCH` (Theorem 4, Lemmas 5 & 6)**: Using mosaics and polyadic separators, whenever an `ALC(Σ)` interpolant exists for an `ALCH` query, it can be represented as a well-formed, signature-respecting `ConceptDAG` of double-exponential size and computed in double-exponential deterministic multi-tape Turing machine time and space.
4. **3-exponential concept size and 4-exponential time/space for `ALCQ` (Theorem 8, Lemmas 9 & 10)**: Using mosaics, bounded-size mosaic partitions, and general `ALC(Σ)` separators built via modal nabla concepts `∇_r(B)`, whenever an `ALC(Σ)` interpolant exists for an `ALCQ` query, it can be computed as an explicit concept of 3-exponential syntactic size in 4-exponential deterministic multi-tape Turing machine time and space.

Complexity bounds are stated over the deterministic multi-tape Turing machine model `Turing.MultiTapeTM.ComputableInTimeAndSpace` from `CslibFrontier`.

## Statement Mapping

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2507_15689.*`) | Module | Status |
|---|---|---|---|
| Lemma 1 (`lem:criterion`, L255–265) | `lemma_criterion`, `lemma_criterion_alch`, `lemma_criterion_alcq` | `ALCHMosaics.lean`, `ALCQSep.lean` | Faithful |
| Example 2 (L298–310) | `example2_literal_jointly_consistent`, `example2_literal_not_interpolant`, `example2_repaired_interpolant`, `example2_repaired_not_jointly_consistent`, `example2_repaired_no_single_exists_interpolant` | `LowerBounds.lean` | Source note repaired (see below) |
| Theorem 3 (`thm:uniform`, L324–327) | `thm_uniform` | `LowerBounds.lean` | Faithful |
| Theorem 4 (`thm:construction ALCH`, L344–348) | `thm_construction_alch`, `thm_construction_alch_exists_dag` | `ALCHComplexity.lean` | Faithful |
| Lemma 5 (`lem:alc-joint-consistency`, L375–379) | `lemma_alc_joint_consistency` | `ALCHMosaics.lean` | Faithful |
| Lemma 6 (`lem:partial vs complete`, L402–409) | `lemma_partial_vs_complete`, `partial_vs_complete_partialTypes` | `ALCHMosaics.lean` | Faithful |
| Theorem 7 (`thm:uniform2`, L497–499) | `thm_uniform2` | `LowerBounds.lean` | Faithful |
| Theorem 8 (`thm:constructionALCQ`, L505–511) | `thm_construction_alcq`, `thm_construction_alcq_alc`, `thm_construction_alcq_exists` | `ALCQComplexity.lean` | Faithful |
| Lemma 9 (`lem:alcq-joint-consistency`, L537–542) | `lemma_alcq_joint_consistency`, `lemma_alcq_joint_consistency_small_partition` | `ALCQModel.lean` | Faithful |
| Lemma 10 (`lem:sepalcq`, L567–574) | `lemma_sepalcq_literal_counterexample`, `lemma_sepalcq` | `ALCQSep.lean` | Source note repaired (see below) |

## Modules

- `Papers/arxiv_2507_15689.lean`: Public root umbrella exporting all package modules.
- `Papers/arxiv_2507_15689/Defs.lean`: Syntax, semantics, `Σ`-bisimulations, interpolants, uniform interpolants, syntactic `wordSize`, and `tower`.
- `Papers/arxiv_2507_15689/DAG.lean`: Concept DAGs (`ConceptDAG`), well-formedness, signature preservation, and unfolding semantics.
- `Papers/arxiv_2507_15689/LowerBounds.lean`: Example 2 (literal counterexample and repair), Theorem 3 (`thm:uniform`), and Theorem 7 (`thm:uniform2`).
- `Papers/arxiv_2507_15689/ALCHMosaics.lean`: Role-hierarchy closure, ALCH mosaics, Lemma 5, Lemma 6, inductive polyadic separators, and Lemma 1 for ALCH.
- `Papers/arxiv_2507_15689/Encoding.lean`: Prefix-token concept encodings, DAG encodings, `cappedTwoPow`, and 2-EXP / 4-EXP multi-tape TM padding theorems.
- `Papers/arxiv_2507_15689/DAGBuilders.lean`: Linear-size DAG builders and polynomial-time Turing machine certificates.
- `Papers/arxiv_2507_15689/ALCHQuery.lean`: ALCH signature restriction (`alch_interpolant_iff_restrictSig`) and canonical `ALCHQuery`.
- `Papers/arxiv_2507_15689/ALCHTypes.lean`: Executable ALCH type elimination and soundness/completeness.
- `Papers/arxiv_2507_15689/ALCHMosStep.lean`: Executable ALCH mosaic elimination steps and DAG size bounds.
- `Papers/arxiv_2507_15689/ALCHAlgorithm.lean`: End-to-end correctness and 2-EXP DAG size bound for `alchInterpolantDAG`.
- `Papers/arxiv_2507_15689/ALCHPolyTime.lean`: Polynomial-time multi-tape TM certificates for ALCH subroutines.
- `Papers/arxiv_2507_15689/ALCHComplexity.lean`: Theorem 4 (`thm_construction_alch`, `thm_construction_alch_exists_dag`).
- `Papers/arxiv_2507_15689/ALCQModel.lean`: ALCQ witnessing functions, mosaic partitions, tree-unravelling model construction, and Lemma 9.
- `Papers/arxiv_2507_15689/ALCQSep.lean`: General `ALC(Σ)` separators, modal nabla concepts, Lemma 10 (counterexample and repair), and Lemma 1 for ALCQ and unified.
- `Papers/arxiv_2507_15689/ALCQQuery.lean`: ALCQ signature restriction (`alcq_interpolant_iff_restrictSig`), canonical `ALCQQuery`, and cardinality-product bounds.
- `Papers/arxiv_2507_15689/ALCQReach.lean`: Capped-sum reachability closure for counting restrictions.
- `Papers/arxiv_2507_15689/ALCQTypes.lean`: Executable ALCQ type elimination and concept satisfiability oracle (`alcqSatExec`).
- `Papers/arxiv_2507_15689/ALCQTypesPoly.lean`: Polynomial-time multi-tape TM certificates for ALCQ type elimination and satisfiability.
- `Papers/arxiv_2507_15689/ALCQMosStep.lean`: Prefix-token concept builders, executable ALCQ general-separator mosaic elimination, and 3-EXP/4-EXP arithmetic.
- `Papers/arxiv_2507_15689/ALCQMosSpec.lean`: Semantic bridge between executable `nablaC` and `nablaRole`, plus atomic and existential step specifications.
- `Papers/arxiv_2507_15689/ALCQAlgorithm.lean`: End-to-end correctness, token parity, and unconditional 3-EXP `wordSize` bound for `alcqInterpolant`.
- `Papers/arxiv_2507_15689/ALCQComplexity.lean`: Polynomial-time TM certificates for ALCQ mosaic elimination and Theorem 8 (`thm_construction_alcq`, `thm_construction_alcq_alc`, `thm_construction_alcq_exists`).
- `Papers/arxiv_2507_15689/Witnesses.lean`: Unconditional non-degenerate intended-domain joint non-vacuity witnesses for the main structures and theorems.

## Formalization Notes

During formalization, two localized slips in the source preprint (`arXiv:2507.15689`) were identified, witnessed by public counterexamples under standard Lean axioms, and repaired so that all downstream results hold unconditionally:

1. **Example 2 role-inclusion orientation (`main.tex:298--310`, `arXiv:2507.15689`)**: The source defines the ontology as `O = {r ⊑ s_i, s_i ⊑ s'_i | 1 ≤ i ≤ k}` with `C = ∃r.B ⊓ ∀r.(B → ⊔_{i ≤ k} A_i)` and `D = ⊓_{i ≤ k} ∀s_i.¬A_i` over `Σ = {s'_i, A_i | 1 ≤ i ≤ k}`, and claims that `C, D` are not jointly `Σ`-bisimilarly consistent under `O` and that `E = ⊔_{i ≤ k} ∃s'_i.A_i` is an `ALC(Σ)` interpolant for `O ⊨ C ⊑ ¬D`. Under this orientation, `s'_i` does not imply `s_i`, so a model with an `s'_i`-successor not satisfying `s_i` makes `C` and `D` jointly `Σ`-bisimilarly consistent (`Papers.arxiv_2507_15689.example2_literal_jointly_consistent`), and `E` fails to be an interpolant for `O ⊨ C ⊑ ¬D` (`Papers.arxiv_2507_15689.example2_literal_not_interpolant`). Reversing the second family to `O' = {r ⊑ s'_i, s'_i ⊑ s_i | 1 ≤ i ≤ k}` restores all intended properties: `E` is an `ALC(Σ)` interpolant for `O' ⊨ C ⊑ ¬D` (`Papers.arxiv_2507_15689.example2_repaired_interpolant`), `C` and `D` are not jointly `Σ`-bisimilarly consistent (`Papers.arxiv_2507_15689.example2_repaired_not_jointly_consistent`), and no single-role existential formula `∃s'_i.F` is an interpolant for `k ≥ 2` (`Papers.arxiv_2507_15689.example2_repaired_no_single_exists_interpolant`).

2. **Lemma 10 empty-subset omission in `δ_r(t)` (`main.tex:567--574`, `arXiv:2507.15689`)**: The source defines `δ_r(t)` as the disjunction of `∇_r(B)` over *nonempty* subsets `B ⊆ V⁺` for which `t ⊓ ∇_r(B)` is satisfiable under `O`. When a realizable type `t ∈ T` forces an element to have zero `r`-successors (for example, `O = ∅`, `Σ = {r}`, `C₀ = ∃r.⊤`, `D₀ = ¬∃r.⊤`, and `T = {t₀, t₁}` with `¬∃r.⊤ ∈ t₀` and `∃r.⊤ ∈ t₁`), every realization of `t₀` satisfies `∇_r(∅) = ∀r.⊥` rather than `∇_r(B)` for any nonempty `B`, so `δ_r(t₀)` reduces to `⊥`, `O ⊭ t₀ ⊑ δ_r(t₀)`, and the literal construction fails to separate `T` (`Papers.arxiv_2507_15689.lemma_sepalcq_literal_counterexample`). Allowing all subsets `B ⊆ V⁺` (including `B = ∅`, with `∇_r(∅) = ⊤ ⊓ ∀r.⊥`) repairs the construction cleanly: `Papers.arxiv_2507_15689.lemma_sepalcq` proves that the repaired `sep` is an `ALC(Σ)` separator for `T`, and both the model-theoretic criterion (Lemma 1) and the 3-EXP/4-EXP construction (Theorem 8) hold unconditionally.
