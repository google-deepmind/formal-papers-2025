# Formalization of *Which Graph Motif Parameters Count？* (`lipics-mfcs-2025-23`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2025.23`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Which Graph Motif Parameters Count？*
- **Author(s)**: Markus Bläser, Radu Curticapean, Julian Dörfler, and Christian Ikenmeyer
- **Copyright**: Copyright © Markus Bläser, Radu Curticapean, Julian Dörfler, and Christian Ikenmeyer (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2025-23`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.23; LIPIcs MFCS 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the main graph-theoretic and counting-complexity results of *Which Graph Motif Parameters Count？* in Lean 4 under standard Lean axioms. The central dichotomy (`theorem_13` and `theorem_16`) proves that a nonnegative integer-valued pure graph motif parameter $\varphi$ (supported only on pattern graphs without isolated vertices) lies in the type-2 oracle counting class $\#\mathrm{P}^{\bullet}$ (or $\mathrm{Pr}\text{-}\#\mathrm{P}^{\bullet}$) if and only if every coefficient in its unique induced-subgraph expansion is a nonnegative integer.

The formalization builds directly on `CslibFrontier` polynomial-time oracle Turing machine and `#P^•` definitions (`IsOraclePPTOn`, `WordQueryComp`, `acceptCount`), Mathlib's `SimpleGraph`, `OrderIso`, and Hales–Jewett theorem (`Combinatorics.Line.exists_mono_in_high_dimension`), together with a self-contained proof of the finite hypergraph Ramsey theorem, the Nešetřil–Rödl induced Ramsey theorem for ordered graphs, and the induced-subgraph poset Ramsey theorem.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers.lipics_mfcs_2025_23`](Papers/lipics_mfcs_2025_23/) | Root module re-exporting all submodules |
| [`OrderedGraph.lean`](Papers/lipics_mfcs_2025_23/OrderedGraph.lean) | Pure graphs (`IsPureGraph`), ordered strong embeddings (`↪og`), ordered graph isomorphisms (`≃og`), `#Aut(H) = 1`, `orderedIndCount`, isolated-padding invariance |
| [`Ramsey.lean`](Papers/lipics_mfcs_2025_23/Ramsey.lean) | Hypergraph Ramsey theorem, partite lemma/tower, Nešetřil–Rödl ordered induced Ramsey theorem (`lemma_20`), and poset Ramsey theorem (`proposition_21`) |
| [`Defs.lean`](Papers/lipics_mfcs_2025_23/Defs.lean) | `GraphMotifParam`, `OrderedGraphMotifParam`, Fact 9 (`fact_9_unordered`, `fact_9_ordered`), Lemma 11, Example 1, Equation (2), and Witness Theorem (`theorem_23`) |
| [`Complexity.lean`](Papers/lipics_mfcs_2025_23/Complexity.lean) | Graph oracles, `Type2NTM`, `#P^•` (`InType2SharpP`), `Pr-#P^•` (`InType2PromiseSharpP`), and Lemma 12 (`lemma_12_ordered`, `lemma_12_unordered`) |
| [`SetInstantiator.lean`](Papers/lipics_mfcs_2025_23/SetInstantiator.lean) | Computation paths (`CompPath`, Def. 17), set-instantiators (`SetInstantiator`, Def. 18), and randomized-existence proof (`lemma_19`) |
| [`Main.lean`](Papers/lipics_mfcs_2025_23/Main.lean) | Lemma 22 (`lemma_22`), Lemma 24 (`lemma_24`), Theorem 16 (`theorem_16`), Theorem 13 (`theorem_13_promise`, `theorem_13`), and concrete witnesses |

## Formalized Statements

| Source Item | Lean Declaration (`Papers.lipics_mfcs_2025_23.*`) |
| :--- | :--- |
| Example 1 | `example_1` |
| Definitions 6, 7, 8 | `Type2NTM`, `InType2SharpP`, `InType2PromiseSharpP`, `evalUnorderedNat`, `evalOrderedNat` |
| Fact 9 | `fact_9_unordered`, `fact_9_ordered` |
| Definition 10 | `GraphMotifParam`, `OrderedGraphMotifParam` |
| Lemma 11 | `lemma_11_unordered`, `lemma_11_ordered` |
| Lemma 12 | `lemma_12_ordered`, `lemma_12_unordered` |
| Theorem 13 | `theorem_13`, `theorem_13_promise` |
| Theorem 16 & Eq. (2) | `theorem_16`, `unorderedIndCount_eq_sum_ordered`, `GraphMotifParam.toOrdered` |
| Definitions 17 & 18 | `CompPath`, `SetInstantiator` |
| Lemma 19 | `lemma_19` |
| Lemma 20 | `lemma_20`, `lemma_20_of_embed`, `lemma_20_literal_counterexample` |
| Proposition 21 | `proposition_21` |
| Lemma 22 | `lemma_22` |
| Theorem 23 | `theorem_23` |
| Lemma 24 | `lemma_24` |
| Non-vacuity witnesses | `witness_pure_pos_in_sharpP`, `witness_pure_neg_not_in_sharpP` |

## Formalization Notes

1. **Missing `F ⊑ G` hypothesis in Lemma 20 (`lemma_20`, `lemma_20_of_embed`, `lemma_20_literal_counterexample`)**: Lemma 20 states that for any ordered graphs `F, G ∈ OG` and `t ∈ ℕ`, there exists `H ∈ OG` such that every `(t + 1)`-coloring `Φ` of the induced `F`-copies in `H` admits an induced copy `G_Φ ⊑ H` isomorphic to `G` satisfying `|Φ((G_Φ choose F))| = 1`. Literally interpreted without assuming `F` embeds into `G`, if `F` has no ordered induced embedding into `G` (for instance `F = K₃`, `G = K₁`, `t = 0`), then `G_Φ` contains zero induced copies of `F` and `|Φ((G_Φ choose F))| = 0 ≠ 1`. We prove both the constant-color property for arbitrary `F, G` (`lemma_20`), the exact cardinality-`1` statement under the hypothesis `Nonempty (F ↪og G)` (`lemma_20_of_embed`, which is the only form needed for `proposition_21`), and the concrete disproof `lemma_20_literal_counterexample` under standard Lean axioms.
2. **Nonnegativity hypotheses in Theorems 13 & 16**: The paper restricts motif parameters in `#P^•` / `Pr-#P^•` to `ℕ`-valued functions `φ : G → ℕ`. Since `evalUnorderedNat` and `evalOrderedNat` map rationals to `ℕ` via `Int.toNat (φ.eval ...).num` (which sends negative integers to `0`), the explicit condition `IsNonnegIntValued` is included on the left-hand side of `theorem_13`, `theorem_13_promise`, and `theorem_16`.
3. **Omitted informal or deferred source items**:
   - *Example 2*: The source renders its four pattern graphs as inline diagrams omitted by text extraction and explicitly defers its nonnegativity proof to the full version (`arXiv:2507.12244`). Non-vacuity of both positive and negative pure parameters is witnessed by `witness_pure_pos_in_sharpP` (`#Ind(K₂ → ·)`) and `witness_pure_neg_not_in_sharpP` (`#Ind(K₂ → ·) - #Ind(K₃ → ·)`).
   - *Theorems 14 & 15*: Explicitly labeled `(informal, see full version for a precise statement)` in Sections 3.2.1–3.2.2 of the conference paper, with formal definitions of mixed relational structures and categorical motif parameters appearing only in the full version.
