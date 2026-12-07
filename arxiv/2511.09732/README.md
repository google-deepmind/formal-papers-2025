# Formalization of `arXiv:2511.09732v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Perrin E. Ruth and Maria K. Cameron, *Theory and algorithms for clusters of cycles in graphs for material networks* (`arXiv:2511.09732v1`).

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing Perrin E. Ruth and Maria K. Cameron, *Theory and algorithms for clusters of cycles in graphs for material networks*, `arXiv:2511.09732v1` (`Exchangeable_Cycles_ArXiv.tex`), together with formal Lean counterexamples and amended statements.

### 1. Missing Distinctness Hypothesis `u ≠ v` in `Lem:cyc_embed`

- **Compiled location (`arXiv:2511.09732v1`)**: Appendix B, `\label{Lem:cyc_embed}` (`L3870–3877`, Eq. `\label{eq:phi_def}`).
- **Statement in source**: Let `C` be a cycle graph and let `u, v` be nodes in `C` such that `d(u, v) < |C|/2`. Then `φ(x) = (d(x, u), d(x, v))` embeds `C` into `ℝ²` (`u, v` resolve `C`).
- **Counterexample**: When `u = v`, `d(u, v) = 0 < |C|/2` holds trivially, yet `φ(x) = (d(x, u), d(x, u))` maps any two neighbors of `u` at distance `1` on opposite sides of the cycle to `(1, 1)`. The proof in the paper uses `d(u, v) > 0` implicitly (and applies the lemma at `L4050` with distinct vertices `u ≠ v`).
  - Formal witness: `erratum_cyc_embed_cycleGraph3` in [Examples.lean](Papers/arxiv_2511_09732/Examples.lean), on `SimpleGraph.cycleGraph 3` with `u = v = 0`, establishing `2 * (cycleGraph 3).dist 0 0 < 3`, `(1 : Fin 3) ≠ 2`, `distanceEmbedding (cycleGraph 3) 0 0 1 = distanceEmbedding (cycleGraph 3) 0 0 2`, and `¬ Function.Injective (distanceEmbedding (cycleGraph 3) 0 0)`.
- **Formalized statement**: Add `huv : u ≠ v` (`0 < d(u, v)`). Formalized in `cycleGraph_distanceEmbedding_inj` and `simpleCycle_distanceEmbedding_injOn` in [CycleEmbedding.lean](Papers/arxiv_2511_09732/CycleEmbedding.lean).

### 2. Omitted `C₂` Term in Equal-Length Expansion Filter in `Lem:dir_intchg_3`

- **Compiled location (`arXiv:2511.09732v1`)**: Appendix A.2, `\label{Lem:dir_intchg_3}` (`L3430–3443`, Eq. `\label{eq:dir_exchg_split}`).
- **Statement in source**: Given `C₁, C₂ ∈ 𝒞_R` with `|C₁| = |C₂|`, `C₁` and `C₂` are `pi`-interchangeable iff there exist `X, Y ⊆ 𝒞_R` and an MCB `ℳ` such that `C₁ = C₂ ⊕ (⊕_{C ∈ X} C) ⊕ (⊕_{C' ∈ Y} C')`, with `C₂ ∈ ℳ`, `X ⊆ ℳ`, `C₁, C₂ ∉ X`, `|C| = |C₁|` for `C ∈ X`, `|C'| < |C₁|` for `C' ∈ Y`, and the conclusion claims that the set of cycles of length `|C₁|` in `expand ℳ C₁` equals `X`.
- **Counterexample**: Since `C₂ ∈ ℳ` and `|C₂| = |C₁|`, `C₂` itself appears in the unique `ℳ`-expansion of `C₁ = C₂ ⊕ (⊕_{C ∈ X} C) ⊕ (⊕_{C' ∈ Y} C')` when `C₂ ∉ X` and elements of `Y` expand into cycles of length `< |C₁|`, so `C₂` belongs to `{C ∈ expand ℳ C₁ : |C| = |C₁|}` even though `C₂ ∉ X`.
  - Formal witnesses in [Examples.lean](Papers/arxiv_2511_09732/Examples.lean):
    - `erratum_dir_intchg_3_cycleGraph3` (`C₁ = C₂ = k3CycleVec` on `SimpleGraph.cycleGraph 3`, `X = ∅`, `Y = ∅`, `ℳ = {k3CycleVec}`), showing `{k3CycleVec} ≠ ∅`.
    - `erratum_dir_intchg_3_K4` (`C₁ = k4Tri123 ≠ k4Tri012 = C₂` on `completeGraph (Fin 4)`, `X = {k4Tri013, k4Tri023}`, `Y = ∅`, `ℳ = k4MCB`), showing `filter = insert C₂ X ≠ X`.
- **Formalized statement**: Replace the concluding equality `filter = X` with `filter = insert C₂ X`. Formalized in `polyhedronInterchangeable_iff_split` in [PolyhedronInterchangeability.lean](Papers/arxiv_2511_09732/PolyhedronInterchangeability.lean).

### 3. Unfiltered Polyhedron Denominators in `L2854` and `eq:rand_trans_prob` (`L2929`)

- **Compiled location (`arXiv:2511.09732v1`)**: Section 5.1, display equation at `L2854` and Eq. `\label{eq:rand_trans_prob}` (`L2927–2931`).
- **Statement in source**: Step 3 of the basic algorithm (`L2812`) and Algorithm 4 line 4 (`L2868`) select `C ∈ 𝒫` subject to `|C| = |C'|` (`polyhedronEqFaces M C'`), where `𝒫 = {C'} ∪ expand ℳ C'`. However, the transition-probability displays write `1 / |𝒫|` in `L2854` and `(1 / |𝒮(C)|) / ∑_{C' ∈ 𝒫} (1 / |𝒮(C')|)` in `eq:rand_trans_prob`, omitting the equal-length restriction `|C| = |C'|` in the second-stage normalizing denominator.
- **Counterexample**: Whenever `expand ℳ C'` contains strictly shorter cycles (`|D| < |C'|`), those shorter faces lie in `𝒫` without being valid equal-length swap candidates in `polyhedronEqFaces M C'`, so the literal formulas in `L2854` and `eq:rand_trans_prob` fail to sum to `1` over the outgoing transitions from `(ℳ, C')` and differ from the Markov chain transition probabilities.
  - Formal witness: `erratum_rand_trans_prob_triPrism` in [SamplingWitness.lean](Papers/arxiv_2511_09732/SamplingWitness.lean) on the 6-vertex triangular prism `triPrismGraph` (`K₃ □ K₂`, `ν = 4`), swapping `triS01` for `triS02` between `triM₀` and `triM₁`. Here `|𝒫| = 5` (including the two 3-cycles `triT1, triT2`) while `|polyhedronEqFaces triM₀ triS02| = 3` and every `sli` class is a singleton, so both `basicMCBChain` and `efficientMCBChain` give transition probability `1 / 3`, whereas the literal `𝒫`-denominators evaluate to `1 / 5 ≠ 1 / 3` and sum to `3 / 5 ≠ 1` over valid swaps.
- **Formalized statement**: Restrict the second-stage denominator to equal-length faces `{D ∈ 𝒫 : |D| = |C'|}` (`polyhedronEqFaces M C'`). Formalized in `basicMCBChain_apply_swap` and `efficientMCBChain_apply_swap` in [RandomSampling.lean](Papers/arxiv_2511_09732/RandomSampling.lean).

## Source & Attribution

- **Title**: *Theory and algorithms for clusters of cycles in graphs for material networks*
- **Author(s)**: Perrin E. Ruth, Maria K. Cameron
- **Copyright**: Copyright © 2025 Perrin E. Ruth, Maria K. Cameron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.09732 (`arXiv:2511.09732v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, lemmas, propositions, theorems, corollaries, and algorithms in `Exchangeable_Cycles_ArXiv.tex` (`arXiv:2511.09732v1`, 4,162 compiled lines) are formalized in `namespace Papers.arxiv_2511_09732` over canonical shared carriers (`SimpleGraph.SimpleCycle`, `SimpleGraph.cycleSpace`, `SimpleGraph.cyclomaticNumber`, `SimpleGraph.modTwoBoundary`, `IsSpanningForest`, `SimpleGraph.cycleGraph`, `ℤ ×ₗ ℤ`, `IsStochasticMatrix`, `IsReversibleMeasure`, `IsProbDist`, `IsStationaryMeasure`, `IsIrreducible`, `IsAperiodic`, `IsPrimitive`, and `tendsto_maxTvDist`).

All results in this package are proved under the **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

Sections 6–8 (`sec:results`, `sec:discussion`, `sec:conclusion`, e.g. molecular dynamics simulation data for `C₁₀H₁₆`, random geometric graph ring-length distributions, and qualitative discussion) report empirical simulation experiments rather than mathematical theorems; Algorithm `alg:merge_MCB` is formalized via its per-step and multi-step `IsMCB` invariant (`isMCB_mergeMCBStep`, `isMCB_mergeMCBRun`), matching the paper's explicit note at `L3100` that global termination with all pairs sharing at most one path remains open. Three minor statement discrepancies in `arXiv:2511.09732v1` are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Role |
|---|---|
| [Papers/arxiv_2511_09732.lean](Papers/arxiv_2511_09732/) | Root export umbrella importing all leaf modules |
| [CycleSpaceBasis.lean](Papers/arxiv_2511_09732/CycleSpaceBasis.lean) | Cycle space, FCBs, MCBs, relevant cycles, expansion operator, basis exchange, Gleiss & URF interchangeability |
| [CycleEmbedding.lean](Papers/arxiv_2511_09732/CycleEmbedding.lean) | Shortest-path distance preservation (`Cor:dist_pres`) and pairwise distance embedding (`Lem:cyc_embed`) |
| [MutualRelevance.lean](Papers/arxiv_2511_09732/MutualRelevance.lean) | Unguarded relevance criterion, `smallCycs_to_mcb`, mutual relevance, Gleiss equivalence |
| [PolyhedronInterchangeability.lean](Papers/arxiv_2511_09732/PolyhedronInterchangeability.lean) | `pi` relation (`def:dir_intchg`), equivalence, expansion components, MCB irreducibility, `piClass`, `polyhedronSpace` |
| [ShortLoopInterchangeability.lean](Papers/arxiv_2511_09732/ShortLoopInterchangeability.lean) | `sli` relation (`def:triv_intchg`), equivalence, expansion test, exchanges, `card_inter_sliClass_le_one` |
| [CycleIntersection.lean](Papers/arxiv_2511_09732/CycleIntersection.lean) | Cyclic walk stitching, `IntersectsOverSinglePath`, `CycleIntersectionDecomp` |
| [CycleWalkSlicing.lean](Papers/arxiv_2511_09732/CycleWalkSlicing.lean) | Walk slicing, cycle-index distances, phase-shift identities, exchange-cycle splitting |
| [CycleOverlapStitching.lean](Papers/arxiv_2511_09732/CycleOverlapStitching.lean) | Cyclic gap partitioning and segment-chain stitching |
| [CyclePairOverlap.lean](Papers/arxiv_2511_09732/CyclePairOverlap.lean) | Pairwise MCB intersection structure (`Thm:MCB_Intersect`) |
| [CyclePairSwap.lean](Papers/arxiv_2511_09732/CyclePairSwap.lean) | Pairwise MCB simplification (`Thm:MCB_Pair_Swap`) and postprocessing step invariant (`alg:merge_MCB`) |
| [VismaraFamilies.lean](Papers/arxiv_2511_09732/VismaraFamilies.lean) | Original Vismara V-families (`def:vis_fam`) and modified V'-families (`def:mod_vis_fams`) |
| [VismaraAlgorithm.lean](Papers/arxiv_2511_09732/VismaraAlgorithm.lean) | V'-family DAG algorithm (`alg:vis_fam`), `O(ν²)` family bound, DAG backtracking (`fig:rand_fam_backtrack`), `R₀` matrix |
| [MCBAlgorithms.lean](Papers/arxiv_2511_09732/MCBAlgorithms.lean) | MCB algorithm (`alg:MCB`), change of basis (`alg:COB`), `pi`/`sli` sorting and matrix `R` (`sub:DICE_TICE_Comp`) |
| [RandomSampling.lean](Papers/arxiv_2511_09732/RandomSampling.lean) | Basic and `sli`-transversal MCB Markov chains (`alg:rand_MCB`), detailed balance, primitivity, TV convergence |
| [Examples.lean](Papers/arxiv_2511_09732/Examples.lean) | `K₃`, `K₄`, `thetaGraph7` witnesses and counterexamples for `Lem:cyc_embed` and `Lem:dir_intchg_3` |
| [SamplingWitness.lean](Papers/arxiv_2511_09732/SamplingWitness.lean) | Triangular prism witness `triPrismGraph` and counterexample for sampling transition denominators |

## Statement Correspondence (`arXiv:2511.09732v1`)

| Source Label / Location | Paper Statement | Lean Declaration(s) |
|---|---|---|
| `\label{def:FCB}` (`L690–693`) | Fundamental cycle basis of a spanning forest | `IsFCB`, `fcbOfForest`, `fcbOfForest_isCycleBasis` (`CycleSpaceBasis.lean`) |
| `L736–742` | Minimum cycle basis (MCB) | `cycleSetCost`, `IsMCB`, `exists_isMCB`, `IsMCB.exists_simpleCycle` (`CycleSpaceBasis.lean`) |
| `\label{def:rel}`, `\label{def:rel_2}` (`L839–849`) | Relevant cycles `𝒞_R` | `RelevantCycles`, `IsIrreduciblyRelevant` (`CycleSpaceBasis.lean`) |
| `\label{def:vis_fam}` (`L905–920`) | Vismara cycle families | `OddVFamily`, `EvenVFamily`, `mem_relevantCycles_exists_vFamily` (`VismaraFamilies.lean`) |
| `\label{lem:shortest_paths}` (`L995–998`) | Subpaths of length `≤ |C|/2` are shortest paths | `shortest_path_of_le_half_length` (`CycleSpaceBasis.lean`) |
| `\label{eq:C1_C2_sm_c}` (`L1037–1043`) | Equal-length relevance invariance modulo shorter cycles | `mem_relevantCycles_iff_of_add_shorter` (`CycleSpaceBasis.lean`) |
| `\label{def:ex_op}` (`L1085–1091`) | Expansion operator `ℰ_ℬ` | `expand`, `sum_expand`, `expand_add` (`CycleSpaceBasis.lean`) |
| `\label{Lem:Bas_Ex}` (`L1115–1118`) | Basis exchange lemma | `basisExchange` (`CycleSpaceBasis.lean`) |
| `\label{Lem:Relevant_MCB_Test}` (`L1139–1149`) | MCB relevance criterion | `relevant_mcb_test` (`CycleSpaceBasis.lean`), `mem_relevantCycles_iff_exists_expand_eq_length` (`MutualRelevance.lean`) |
| `\label{cor:rel_def_eq}` (`L1192–1195`) | Equivalence of `def:rel` and `def:rel_2` | `mem_relevantCycles_iff_isIrreduciblyRelevant` (`CycleSpaceBasis.lean`) |
| `\label{def:intchg}` (`L1305–1313`) | Gleiss interchangeability | `GleissInterchangeable` (`CycleSpaceBasis.lean`) |
| `\label{def:URF_Relation}` (`L1410–1418`) | Kolodzik URF-pair relation | `URFPairRelated` (`CycleSpaceBasis.lean`) |
| `\label{def:dir_intchg}` (`L1504–1507`) | Polyhedron-interchangeability (`pi`) | `PolyhedronInterchangeable` (`PolyhedronInterchangeability.lean`) |
| `\label{Thm:DirInt_Eq_Rel}` (`L1553–1556`) | `pi` is an equivalence relation on `𝒞_R` | `polyhedronInterchangeable_equivalence` (`PolyhedronInterchangeability.lean`) |
| `\label{Lem:dir_intchg_2}` (`L1579–1592`) | Expansion characterization of `pi` | `polyhedronInterchangeable_iff_expand` (`PolyhedronInterchangeability.lean`) |
| `\label{Thm:DirInt_Comp}` (`L1676–1680`) | `pi` classes as expansion connected components | `PiExpandRel`, `polyhedronInterchangeable_iff_eqvGen_expand` (`PolyhedronInterchangeability.lean`) |
| `\label{Lem:DICE_Irreducible}` (`L1710–1713`) | Single-cycle exchange between distinct MCBs | `exists_mcb_exchange_mem_sdiff` (`PolyhedronInterchangeability.lean`) |
| `L1717–1722` | Constant intersection size `|ℳ ∩ 𝒫ℐ|` across MCBs | `piClass_card_inter_eq` (`PolyhedronInterchangeability.lean`) |
| `\label{sub:Poly}` (`L1727–1812`) | Polyhedra and polyhedron null-space | `polyhedronOfCycle`, `sum_polyhedronOfCycle_eq_zero`, `polyhedronSpace` (`PolyhedronInterchangeability.lean`) |
| `\label{def:triv_intchg}` (`L1897–1908`) | Short loop-interchangeability (`sli`) | `ShortLoopInterchangeable`, `URFPairRelated.shortLoopInterchangeable` (`ShortLoopInterchangeability.lean`) |
| `\label{Lem:TrInt_Eq_Rel}` (`L1948–1951`) | `sli` is an equivalence relation on `𝒞_R` | `shortLoopInterchangeable_equivalence` (`ShortLoopInterchangeability.lean`) |
| `\label{Lem:TrEx_Alg}` (`L1957–1960`) | Expansion test modulo shorter cycles for `sli` | `shortLoopInterchangeable_iff_expand_symmDiff`, `shortLoopInterchangeable_iff_expand_filter_eq` (`ShortLoopInterchangeability.lean`) |
| `\label{Cor:TrInt_Exchanges}` (`L1972–1976`) | Basis exchange along `sli` | `ShortLoopInterchangeable.mcb_exchange` (`ShortLoopInterchangeability.lean`) |
| `\label{Cor:tr_intchg_rank}` (`L1981–1984`) | Every MCB intersects an `sli` class in `≤ 1` cycle | `card_inter_sliClass_le_one` (`ShortLoopInterchangeability.lean`) |
| `\label{def:mod_vis_fams}` (`L2022–2030`) | Modified V'-families with largest chord `e_j` | `OddVpFamily`, `EvenVpFamily`, `mem_relevantCycles_exists_vpFamily` (`VismaraFamilies.lean`) |
| `\label{alg:vis_fam}` (`L2084–2153`) | Shortest-path DAG algorithm, `ν ≤ #V' ≤ ν²`, `R₀` | `vpDagAdj`, `vpValid`, `cyclomaticNumber_le_card_validNonemptyVpFamilies`, `card_validNonemptyVpFamilies_le_sq`, `r0Matrix` (`VismaraAlgorithm.lean`) |
| `\label{alg:MCB}`, `L2541–2543` | Dynamic witness-vector MCB computation and correctness | `fcbInner`, `mcbAlgBasis`, `isMCB_mcbAlgBasis`, `mcbFromR0`, `isMCB_mcbFromR0` (`MCBAlgorithms.lean`) |
| `\label{alg:COB}` (`L2629–2649`) | Backward witness modification and change-of-basis `W`, `R₁` | `modifiedWitness`, `cobMatrix`, `r1Matrix`, `r1MatrixFromR0_apply_eq_one_iff` (`MCBAlgorithms.lean`) |
| `\label{sub:DICE_TICE_Comp}` (`L2706–2780`) | Diagonal blocks `R₂`, reverse-lex sorting `R₃`, merged `R` | `mcbExpansionMatrix`, `diagBlockEntry`, `r3RowLe`, `rFinalMatrix`, `finrank_ker_vecMulLinear_rFinalMatrix` (`MCBAlgorithms.lean`) |
| Proposition (`L2819–2826`), `L2854` | Ergodicity and symmetry of basic MCB chain (repaired denominator) | `basicMCBChain`, `isPrimitive_basicMCBChain`, `basicMCBChain_symm`, `tendsto_maxTvDist_basicMCBChain` (`RandomSampling.lean`) |
| `\label{alg:rand_MCB}`, `eq:rand_stat_dist`, `eq:rand_det_bal`, `eq:rand_trans_prob`, `fig:rand_fam_backtrack` | Efficient `sli`-transversal MCMC, two-stage resampling, DAG backtracking | `sliProductDist`, `efficientMCBChain`, `isReversibleMeasure_efficientMCBChain`, `tendsto_twoStage_tvDistVec_uniform` (`RandomSampling.lean`), `sum_dagBacktrackProb_validShortestWalks` (`VismaraAlgorithm.lean`) |
| `\label{Thm:MCB_Intersect}` (`L3020–3040`) | Pairwise intersection format of cycles in an MCB | `CycleIntersectionDecomp`, `mcb_intersect_format` (`CycleIntersection.lean`, `CyclePairOverlap.lean`) |
| `\label{Thm:MCB_Pair_Swap}` (`L3070–3077`) | Pairwise swap yielding single-path intersection | `mcb_pair_swap`, `mcb_pair_swap_of_nonempty` (`CyclePairSwap.lean`) |
| `\label{alg:merge_MCB}` (`L3087–3098`) | MCB postprocessing step preserving `IsMCB` | `mergeMCBStep`, `mergeMCBRun`, `isMCB_mergeMCBStep`, `isMCB_mergeMCBRun` (`CyclePairSwap.lean`) |
| `\label{Lem:SmallCycs2MCB}` (`L3340–3347`) | Bounded-length cycle replacement in an MCB | `smallCycs_to_mcb` (`MutualRelevance.lean`) |
| `\label{def:mut_rel}` (`L3366–3369`), `\label{Lem:mut_rel_2}` (`L3380–3388`) | Mutual relevance and equal-length dependence criterion | `IsMutuallyRelevant`, `not_isMutuallyRelevant_iff` (`MutualRelevance.lean`) |
| `\label{Lem:dir_intchg_3}` (`L3430–3443`) | Split characterization of `pi` (amended equality `insert C₂ X`) | `polyhedronInterchangeable_iff_split` (`PolyhedronInterchangeability.lean`) |
| `\label{Cor:dist_pres}` (`L3789–3792`) | Relevant cycle distance preservation | `dist_cycleSubgraph_eq_dist` (`CycleEmbedding.lean`) |
| `\label{Lem:cyc_embed}` (`L3870–3877`) | Pairwise distance embedding of a cycle (guarded with `u ≠ v`) | `distanceEmbedding`, `cycleGraph_distanceEmbedding_inj`, `simpleCycle_distanceEmbedding_injOn` (`CycleEmbedding.lean`) |
