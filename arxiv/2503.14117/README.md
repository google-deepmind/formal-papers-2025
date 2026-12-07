# Boolean Circuit Complexity and Two-Dimensional Cover Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Bruno P. Cavalar and Igor C. Oliveira,
*"Boolean Circuit Complexity and Two-Dimensional Cover Problems"* (`arXiv:2503.14117`,
DOI `10.1145/3718746`).

## Source & Attribution

- **Title**: *Boolean Circuit Complexity and Two-Dimensional Cover Problems*
- **Author(s)**: Bruno P. Cavalar, Igor C. Oliveira
- **Copyright**: Copyright © 2025 Bruno P. Cavalar, Igor C. Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.14117 (`arXiv:2503.14117v1`); DOI: https://doi.org/10.1145/3718746; Published (cs.CC, DOI 10.1145/3718746)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

Root re-export: `Papers/arxiv_2503_14117.lean` (`namespace Papers.arxiv_2503_14117`).

| Module | Paper Sections | Key Contents |
| :--- | :--- | :--- |
| `DiscreteComplexity.lean` | §2.1, §2.3 | Discrete spaces, `discComp` (`D`), `interComp` (`D_∩`), `unionComp` (`D_∪`), simultaneous complexities, Facts 4–8, De Morgan duality, Proposition 10 + empty-set edge-case analysis |
| `DiscreteExamples.lean` | §2.2.1–§2.2.4 | Boolean circuits (`boolSize`, `boolSizeAnd`, `boolSizeOr`), bipartite star and clique generators, higher-dimensional graphs, combinatorial rectangles, exact bridge to `Cslib.Circuits.ecomplexityFrom` |
| `ZwickAndCounting.lean` | §2.3 | Lemma 9 (Zwick's Four-Russians intersection-to-total compression) and Lemma 11 (counting bound for complex sets) |
| `Transference.lean` | §2.4 | Lemma 12 (injective transference), Lemma 13 (graph-to-circuit transference), Remarks 14–15 |
| `CyclicComplexity.lean` | §2.5 | Cyclic discrete spaces (`cyclicDiscComp`, `cyclicInterComp`), Lemma 16 (convergence in `≤ t` steps), `PropSpec` propagation engine |
| `PropagationEngine.lean` | §2.5 | Bidirectional cyclic/`PropSpec` equivalence, Corollary 17 + empty-set edge-case analysis, fusion problem `Π_R` |
| `FusionMethod.lean` | §3.1–§3.2 | Definitions 18–21 (`IsSemiFilter`, `IsAbove`, `Preserves`, `IsCover`, `coverComp`), cover graph `Φ_{A,B}`, exact bridge to `Cslib.Circuits.Fusion.pairCoverComplexity`, Claim 23, Theorem 22 (`ρ ≤ D_∩`), rectangle cover-graph example |
| `FusionCharacterization.lean` | §3.3–§3.4 | Claims 26–27, Theorem 24 (`D_∩ ≤ ρ²`), Corollary 28 (`D_∪ ≤ D ≤ 12 (t + |B|)³`), Remark 29 (Stone representation), Claims 31–34, Theorem 30 / Theorem 3 (`ρ = D_∩^∘`), exact bridge to `Cslib.Circuits.CyclicCircuit.ecomplexityFrom` |
| `TriangleCyclicBound.lean` | §3.4 | Corollary 35 (`Ω(n³ / (log n)³)` and `Ω(n³ / (log n)⁴)` AND-gate lower bound for monotone cyclic circuits computing `3-clique`, proved via Kleene fixed-point approximation in the lattice of graphs without `r`-stars or `r`-matchings) |
| `GraphCoverAndNondet.lean` | §1, §4.1–§4.3 | Lemma 1, Theorem 2, Proposition 36, Theorem 37, Proposition 38, Lemma 39, Proposition 40, Claim 41, Lemmas 42–43, Definitions 44 & 46, Theorem 45 (with explicit `c = 3` via `Cslib.Circuits.Fusion.conondeterministicAndComplexity_bounds`), Proposition 47, Lemma 48, Corollary 49, and concrete non-degenerate witnesses (including the `5 × 5` chessboard graph of Figure 1) |

## Formalization Notes

During formalization of `arXiv:2503.14117`, two boundary cases at `A = ∅` were identified where
the literal unfiltered statements require `A.Nonempty` (the paper focuses primarily on
non-trivial targets `∅ ≠ A ≠ Ω`). In both cases we include both a machine-checked counterexample
at `A = ∅` and the sharp repaired characterization covering all sets:

1. **Proposition 10 (`prop:finite`, `main.tex:561`, `arXiv:2503.14117`)**:
   The statement asserts that `D(A | B)` is finite if and only if there are no `a ∈ A` and
   `b ∈ Aᶜ` with `vec(a) ⪯ vec(b)`. When `A = ∅`, the vector condition holds vacuously for every
   `B`, yet `D(∅ | B) = ∞` whenever `⋂_{G ∈ B} G ≠ ∅` (for instance `Ω = Fin 1`, `B = {Finset.univ}`,
   which satisfies the standing hypothesis `⋃_{G ∈ B} G = Ω`).
   - Counterexample: `Papers.arxiv_2503_14117.prop_finite_empty_counterexample` (`DiscreteComplexity.lean`).
   - Repaired exact characterizations: `Papers.arxiv_2503_14117.discComp_ne_top_iff_of_nonempty`
     (for all `A.Nonempty`, matching the paper's proof) and
     `Papers.arxiv_2503_14117.discComp_empty_ne_top_iff` (for `A = ∅`: finite iff `B.Nonempty`
     and `∀ x, ∃ G ∈ B, x ∉ G`).

2. **Corollary 17 (`c:circ_versus_disc`, `main.tex:713`, `arXiv:2503.14117`)**:
   The statement asserts `D_∩^∘(A | B) ≤ D_∩(A | B) ≤ D_∩^∘(A | B)²` for every `A ⊆ Ω` and `B`.
   Because cyclic evaluation initializes every internal wire to `∅`, the 1-wire self-loop
   `I₁ := I₁ ∪ I₁` generates `A = ∅` using `0` intersections (`D_∩^∘(∅ | B) = 0`), whereas
   acyclic generation of `∅` from `B = {{0}, {1}}` over `Ω = Fin 2` (which satisfies `⋃ B = Ω`)
   requires `D_∩(∅ | B) = 1 > 0²`.
   - Counterexample: `Papers.arxiv_2503_14117.corollary_cyclic_vs_disc_empty_counterexample`
     (`PropagationEngine.lean`).
   - Repaired exact statement: `Papers.arxiv_2503_14117.cyclicInterComp_bounds_of_nonempty`
     (holds unconditionally for all `A.Nonempty`, including `A = Finset.univ`).

## Main Results Correspondence

| Paper Item | Lean Declaration (`Papers.arxiv_2503_14117.*`) | Module |
| :--- | :--- | :--- |
| Lemma 1 (`lem:transf_intro`) | `transference_intro_lemma` | `GraphCoverAndNondet.lean` |
| Theorem 2 (`thm:intro_random_graph`) | `random_graph_coverComp_high_prob`, `random_graph_coverComp_aas`, `exists_hard_bipartite_cover` | `GraphCoverAndNondet.lean` |
| Theorem 3 (`thm:intro_fusion_cyclic`) | `coverComp_eq_cyclicInterComp` | `FusionCharacterization.lean` |
| Facts 4–8 | `discComp_of_mem`, `interComp_add_unionComp_le_discComp`, `discComp_chain_rule`, `discComp_restrict_le`, `interComp_insert_empty` | `DiscreteComplexity.lean` |
| §2.2.1–§2.2.4 examples | `boolSizeAnd_eq_boolSizeOr_not`, `interComp_bipartiteStarGens_le_min`, `interComp_cliqueGens_eq_bipartiteStarGens`, `card_highDimStarGens`, `discComp_combRectGens_le`, `interComp_combRectGens_eq_zero`, `interComp_eq_cslib_ecomplexityFrom` | `DiscreteExamples.lean` |
| Lemma 9 (`l:zwick`) | `zwick_discComp_le`, `zwick_discComp_le_real` | `ZwickAndCounting.lean` |
| Proposition 10 (`prop:finite`) | `discComp_ne_top_iff_of_nonempty`, `discComp_empty_ne_top_iff`, `prop_finite_empty_counterexample` | `DiscreteComplexity.lean` |
| Lemma 11 (`l:complex_sets`) | `card_lowCompSets_le`, `exists_high_discComp` | `ZwickAndCounting.lean` |
| Lemma 12 (`l:injective`) | `injective_transference_discComp`, `injective_transference_interComp`, `injective_transference_unionComp` | `Transference.lean` |
| Lemma 13 (`l:graph_to_circuit`) | `graph_to_circuit_interComp` | `Transference.lean` |
| Remarks 14–15 | `doubledGraphFn_boolSize_ge`, `doubledGraphFn_boolSize_ge_general`, `graph_from_circuit_discComp`, `exists_zero_interComp_high_circuit` | `Transference.lean` |
| Lemma 16 (`l:convergence`) | `evalAt_eq_of_ge`, `evalAt_eq_evalAt_t` | `CyclicComplexity.lean` |
| Corollary 17 (`c:circ_versus_disc`) | `interComp_le_cyclicInterComp_sq`, `cyclicInterComp_bounds_of_nonempty`, `corollary_cyclic_vs_disc_empty_counterexample` | `PropagationEngine.lean` |
| Fusion problem `Π_R` (§2.5) | `fusionClosure_fixed`, `fusionProblem_cyclicInterComp_le` | `PropagationEngine.lean` |
| Definitions 18–21 & cover graph `Φ_{A,B}` | `IsSemiFilter`, `IsAbove`, `Preserves`, `IsCover`, `coverComp`, `isCover_iff_dominating_coverGraph`, `coverComp_eq_cslib_pairCoverComplexity` | `FusionMethod.lean` |
| Theorem 22 & Claim 23 | `majorize_of_preserves`, `coverComp_le_interComp`, `coverComp_combRectGens_eq_zero` | `FusionMethod.lean` |
| Theorem 24 & Claims 26–27 | `mem_iff_not_exists_semiFilter_above`, `empty_mem_minClosedFamily_iff`, `exists_propSpec_of_isCover`, `interComp_le_coverComp_sq`, `fusion_completeness` | `FusionCharacterization.lean` |
| Corollary 28 & Remark 29 | `unionComp_le_discComp_le_cubic`, `boolAlgAtomEquiv`, `boolAlgAtomEquiv_sup`, `boolAlgAtomEquiv_inf` | `FusionCharacterization.lean` |
| Theorem 30 & Claims 31–34 | `coverComp_le_cyclicInterComp`, `coverComp_eq_cyclicInterComp`, `cyclicInterComp_eq_cslib_cyclic_ecomplexityFrom` | `FusionCharacterization.lean` |
| Corollary 35 (`3-clique` cyclic bound) | `pairCover_separates_three_two_bound`, `pairCoverComplexity_separates_three_two_real`, `cyclic_monotone_clique3_lower_bound`, `cyclic_monotone_clique3_omega` | `TriangleCyclicBound.lean` |
| Proposition 36 (`p:intersection_random_graph`) | `random_graph_interComp_high_prob`, `random_graph_interComp_aas` | `GraphCoverAndNondet.lean` |
| Theorem 37 (`t:cover_complex_random_graph`) | `random_graph_coverComp_high_prob`, `random_graph_coverComp_aas`, `exists_hard_bipartite_cover` | `GraphCoverAndNondet.lean` |
| Proposition 38 & Lemma 39 | `coverComp_bipartite_le_boolSizeAnd`, `coverComp_bipartite_le_bool_coverComp` | `GraphCoverAndNondet.lean` |
| Proposition 40, Claim 41, Lemmas 42–43 | `neqGraph_canonical_covered_iff`, `neqGraph_canonical_covered_sdiff`, `neqGraph_canonical_covered_compl`, `neqGraph_cover_complexity` | `GraphCoverAndNondet.lean` |
| Definitions 44 & 46, Theorem 45 | `IsSemiUltraFilter`, `ultraCoverComp`, `conondetSizeAnd_eq_cslib`, `karchmer_conondet_characterization` | `GraphCoverAndNondet.lean` |
| Proposition 47, Lemma 48, Corollary 49 | `canonicalCoverComp_le_ultraCoverComp_neqGraph`, `ultraCoverComp_bipartite_le_bool_ultraCoverComp`, `neq_tight_relations` | `GraphCoverAndNondet.lean` |
