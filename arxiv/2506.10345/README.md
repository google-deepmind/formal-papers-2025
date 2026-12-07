# Technical Report with Proofs for A Full Picture in Conformance Checking: Efficiently Summarizing All Optimal Alignments

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the technical report by Philipp Bär,
Moe T. Wynn, and Sander J. J. Leemans (`arXiv:2506.10345v1`, 2025). All definitions, lemmas,
propositions, and proofs in the compiled source are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Technical Report with Proofs for A Full Picture in Conformance Checking: Efficiently Summarizing All Optimal Alignments*
- **Author(s)**: Philipp Bär, Moe T. Wynn, Sander J. J. Leemans
- **Copyright**: Copyright © 2025 Philipp Bär, Moe T. Wynn, Sander J. J. Leemans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10345 (`arXiv:2506.10345v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The formalization covers all definitions, rewriting systems, cost functions, search transitions,
and results in Section 4 (*Summarizing Alignments with Skip Alignments*) of `arXiv:2506.10345v1`
under standard Lean axioms:

1. **Core Definitions (`Papers/arxiv_2506_10345/Defs.lean`)**:
   - Hierarchical block trees of sound block-structured workflow nets (`SBWFNet`) with visible
     activity transitions (`act`), silent transitions (`tau`), sequence blocks (`seq`),
     exclusive-choice blocks (`xor`), parallel blocks (`and`), and loop blocks (`loop`).
   - Block addressing (`BlockAddr`), lowest common ancestor (`lcaAddr`), parallel branch
     independence (`AreParallel`), execution language (`ExecLang`), mix language (`MixLang`),
     skip language $\mathcal{S}(N)$ (`SkipLang`), standard/mix/skip alignments (`IsAlignment`,
     `IsMixAlignment`, `IsSkipAlignment`), and parallel skip permutations (`SkipParallelPerm`).

2. **Section 4.1 — Skip Alignments (`Papers/arxiv_2506_10345/SkipAlignments.lean`)**:
   - Non-skip progress, loop-length bounds under `NoLoopSkipCycle`, complete execution length
     bounds (`length_le_skipLangMaxLen`), prefix length bounds
     (`prefix_length_le_skipLangPrefixMaxLen`), and parallel swap invariance
     (`skipLang_swap_of_areParallel`).
   - **Lemma 7**: `finite_skipAlignments` proves that any trace $\sigma$
     and SBWF-net $N$ admit finitely many skip alignments.

3. **Section 4.2 — Transforming Alignments to Skip Alignments
   (`Papers/arxiv_2506_10345/Transform.lean`,
   `Papers/arxiv_2506_10345/TransformConfluence.lean`)**:
   - Replacement of model moves by leaf skip moves (`toMixAlignment`,
     `isMixAlignment_toMixAlignment`), lifting rules (L1–L4) and loop cycling rules (C1–C2)
     (`ModelTransformStepAt`, `ModelTransformStep`, `TransformStep`), and strong normalization
     via `alignSkipWeight` (`isTerminating_transformStep`).
   - **Lemma 9**: `isSkipAlignment_of_transformNormalForm`,
     `isSkipAlignment_of_hasNormalForm_transformStep`, and `exists_skipAlignment_of_transform`
     prove that exhaustive application of the transformation rules to `toMixAlignment γ`
     terminates in a valid skip alignment $\delta$ for $\sigma$ on $N$.
   - Confluence up to parallel skip permutations (`skipParallelPerm_of_hasNormalForm_modelTransformStep`):
     any two `ModelTransformStep`-normal forms of the same mix execution are related by
     `SkipParallelPerm`.

4. **Section 4.4 — A Canonical Normal Form for Skip Alignments
   (`Papers/arxiv_2506_10345/Reduction.lean`,
   `Papers/arxiv_2506_10345/CanonicalNormalForm.lean`)**:
   - Strict total pre-order on block addresses (`BlockLt`), transitivity of parallel branch
     independence across `BlockLt` (`areParallel_trans_of_blockLt`), reduction rules R1, R2, R3
     (`ReductionStep`), and weighting function $(|\delta| + 1) \cdot |t_1(\delta)| + |t_2(\delta)|$
     (`t1Count`, `t2Count`, `reductionWeight`).
   - **Proposition 1**: `ReductionStep.reductionWeight_lt` and
     `isTerminating_reductionStep` prove termination of R1–R3.
   - **Proposition 2**: `isLocallyConfluent_reductionStep` proves local
     confluence of R1–R3, and Newman's Lemma (`PaperLib.Logic.ProofTheory.Rewriting`) yields
     global confluence and unique normal forms (`isConfluent_reductionStep`,
     `reductionNormalForm_unique`).
   - **Lemma 13**: defines `CorrespondingSkipAlignments N γ` directly as the
     `TransformStep N`-normal forms of `toMixAlignment γ`, proves non-circularly from
     `TransformConfluence.lean` that any two elements of `CorrespondingSkipAlignments N γ`
     coincide (`coincidingSkipAlignments_of_mem_correspondingSkipAlignments`), and proves in
     `eq_of_coincidingSkipAlignments_of_isNormalForm`,
     `hasNormalForm_canonicalSkipAlignment_of_mem_corresponding`, and
     `existsUnique_normalForm_coincidesWithAlignment` that every alignment $\gamma$ coincides with
     a unique normal-form skip alignment.

5. **Section 4.5 — Computing All Optimal Skip Alignments in Normal Form
   (`Papers/arxiv_2506_10345/Search.lean`,
   `Papers/arxiv_2506_10345/AStarSearch.lean`)**:
   - Shortest execution cost $\kappa(N')$ (`SBWFNet.shortestCost`, `SBWFNet.blockCost`) proved
     equal to the exact minimum visible-transition count over `ExecLang N`
     (`shortestCost_le_execVisibleCount`, `exists_execLang_execVisibleCount_eq_shortestCost`).
   - Move and alignment costs $\bar{\kappa}$ (`moveCost`, `skipAlignCost`, `alignCost`),
     non-increase under `TransformStep` (`TransformStep.skipAlignCost_le`), invariance under
     `ReductionStep` (`ReductionStep.skipAlignCost_eq`), and equivalence of optimality over all
     skip alignments and normal-form skip alignments (`isOptimalNormalFormSkipAlignment_iff`).
   - Trace-independent Algorithm 1 search space (`SearchState`), normal-form extendability test
     $\mathrm{r}$ (`CanExtendToNormalForm`), transitions T1, T2, T3 (`Alg1Transition`, where
     rule `(T3)` omits any normal-form premise and preserves `CanExtendToNormalForm` via
     `canExtendToNormalForm_append_log`), and search-space characterization
     (`mem_extendedAStarSearch_iff`, `extendedAStarSearch_eq_optimalNormalFormSkipAlignments`).
   - **Lemma 16**: proves finiteness of Algorithm 1's reachable search space
     (`finite_alg1ReachableSet`), instantiates `Quiver.astarRun` from
     `PaperLib.Optimization.HeuristicSearch.AStar` on the finite search quiver
     (`Alg1Vertex`, `alg1EdgeCost`, `alg1AStarAlignments`), and proves correctness and completeness
     for any finite consistent heuristic `h`
     (`alg1AStarAlignments_eq_optimalNormalFormSkipAlignments`,
     `alg1AStarAlignments_zeroHeuristic_eq_optimalNormalFormSkipAlignments`).

6. **Concrete Non-Degenerate Witnesses (`Papers/arxiv_2506_10345/Witnesses.lean`)**:
   - Exercises all six SBWF-net block constructors (`and`, `xor`, `seq`, `loop`, `act`, `tau`),
     exact `shortestCost`, explicit `L2`/`L4` transformations, `R1`/`R2`/`R3` reductions,
     `CoincidesWithAlignment`, and membership in `extendedAStarSearch` and `alg1AStarAlignments`.

## Section-to-Module Mapping

| Source Section (`sections/proofs.tex`) | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| §4 Core Definitions | `Papers/arxiv_2506_10345/Defs.lean` | `SBWFNet`, `ExecLang`, `MixLang`, `SkipLang`, `IsAlignment`, `IsSkipAlignment`, `SkipParallelPerm` |
| §4.1 Skip Alignments | `Papers/arxiv_2506_10345/SkipAlignments.lean` | `length_le_skipLangMaxLen`, `prefix_length_le_skipLangPrefixMaxLen`, `skipLang_swap_of_areParallel`, `finite_skipAlignments` |
| §4.2 Transforming Alignments | `Papers/arxiv_2506_10345/Transform.lean`, `Papers/arxiv_2506_10345/TransformConfluence.lean` | `TransformStep`, `isTerminating_transformStep`, `exists_skipAlignment_of_transform`, `skipParallelPerm_of_hasNormalForm_modelTransformStep` |
| §4.4 Reduction & Canonical Normal Form | `Papers/arxiv_2506_10345/Reduction.lean`, `Papers/arxiv_2506_10345/CanonicalNormalForm.lean` | `ReductionStep`, `isTerminating_reductionStep`, `isLocallyConfluent_reductionStep`, `isConfluent_reductionStep`, `CorrespondingSkipAlignments`, `existsUnique_normalForm_coincidesWithAlignment` |
| §4.5 Cost Fidelity, Algorithm 1 & Finite-Quiver A* | `Papers/arxiv_2506_10345/Search.lean`, `Papers/arxiv_2506_10345/AStarSearch.lean` | `SBWFNet.shortestCost`, `TransformStep.skipAlignCost_le`, `Alg1Transition`, `canExtendToNormalForm_append_log`, `extendedAStarSearch_eq_optimalNormalFormSkipAlignments`, `alg1AStarAlignments_eq_optimalNormalFormSkipAlignments` |
| Concrete Witnesses | `Papers/arxiv_2506_10345/Witnesses.lean` | `benchmarkNet`, `shortestCost_benchmarkNet`, `benchmarkCanonicalAlign_coincides_and_canonical`, `benchmarkCanonicalAlign_mem_alg1AStarAlignments` |
| Umbrella Export | `Papers/arxiv_2506_10345.lean` | Re-exports all 9 modules for `arXiv:2506.10345v1` |
