# Weighted Treedepth is NP-complete on Graphs of Bounded Degree

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jona Dirks, Nicole Schirrmacher, Sebastian Siebertz, and
Alexandre Vigny, *Weighted Treedepth is NP-complete on Graphs of Bounded Degree*
(`arXiv:2510.18584`), proving every compiled definition, observation, claim, lemma, and theorem
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Weighted Treedepth is NP-complete on Graphs of Bounded Degree*
- **Author(s)**: Jona Dirks, Nicole Schirrmacher, Sebastian Siebertz, Alexandre Vigny
- **Copyright**: Copyright © 2025 Jona Dirks, Nicole Schirrmacher, Sebastian Siebertz, Alexandre Vigny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18584 (`arXiv:2510.18584`); arXiv:2510.18584
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results (`arXiv:2510.18584`)

All declarations live in `namespace Papers.arxiv_2510_18584` and are exported via
`Papers/arxiv_2510_18584.lean`.

| Paper item | Lean 4 declaration (`Papers.arxiv_2510_18584.*`) | Module |
|---|---|---|
| Weighted treedepth `wtd(G, w)` (Section 2) | `ForestOrder`, `IsTreedepthDecomposition`, `pathWeight`, `weightedDepth`, `weightedTreedepth`, `treedepth` | `Defs.lean` |
| Observation 1 (Section 2) | `obs_conn_decomposition` | `Defs.lean` |
| Observation 2 (Section 2) | `obs_induced_subgraph` | `Defs.lean` |
| NP membership (Sections 1 and 4) | `WeightedTreedepth.mem_NP`, `WeightedTreedepthMaxDeg.mem_NP`, `WeightedTreedepthMaxDegPolyBounded.mem_NP` | `Complexity.lean`, `BoundedDegreeHardness.lean` |
| Chordal / general NP-completeness (Section 3.1) | `UnweightedTreedepthChordal_npHard`, `WeightedTreedepthChordal_npHard`, `WeightedTreedepthChordalPolyBounded_npHard`, `WeightedTreedepth_npComplete` | `ChordalGadget.lean`, `ChordalHardness.lean` |
| Blow-up equivalence (Section 3.1) | `blowup`, `treedepth_blowup_eq_weightedTreedepth` | `Blowup.lean` |
| **Theorem 1** (Section 3.1) | `UnweightedTreedepth_mem_FPT`, `WeightedTreedepth_mem_FPT`, `WeightedTreedepthPolyBounded_mem_FPT`, `theorem_fpt` | `VertexRanking.lean`, `DFSForest.lean`, `FPTProfile.lean`, `FPTCode.lean`, `FPTUnweighted.lean`, `FPT.lean` |
| **Theorem 2** (Section 3.2) | `weightedTreedepth_pathGraph_eq_pathDP`, `pathOptDecomp_isOptimal`, `WeightedPathTreedepth_mem_P`, `theorem_td_path_wordram`, `theorem_td_path` | `Paths.lean`, `PathsWordRAM.lean` |
| Claim 1 (Section 3.3) | `claim_star_above_ordered` | `SubdividedStars.lean` |
| Claim 2 (Section 3.3) | `claim_star_above_prefix` | `SubdividedStars.lean` |
| **Theorem 3** (Section 3.3) | `weightedTreedepth_oneSubdividedStar_le_iff`, `WeightedSubdividedStarTreedepth_mem_P`, `theorem_td_subdivided_star` | `SubdividedStars.lean` |
| Vertex Cover on max-degree-3 graphs (Section 4) | `VertexCoverMaxDeg3_npHard`, `VertexCoverMaxDeg3_npComplete` | `CubicVertexCover.lean` |
| Section 4 reduction graph `(G', w, k')` & degree `≤ 10` | `DegGadgetVertex`, `degGadgetGraph`, `degGadgetWeight`, `degGadgetGraph_maxDegree_le_ten` | `DegGadget.lean` |
| **Lemma 1** (Section 4) | `lemma_small_vc_small_td_le`, `lemma_small_vc_small_td` | `BoundedDegreeForward.lean` |
| **Lemma 3** (Section 4) | `weightedTreedepth_binTreeGraph`, `weightedTreedepth_danglingTree_ge_of_mem`, `weightedTreedepth_danglingTree_ge_add_three_of_adj`, `weightedTreedepth_danglingTree_eq_of_indep`, `danglingTree_leaf_pathWeight_ge_of_indep`, `lemma_tree_dec_of_trees_indep`, `lemma_tree_dec_of_trees_adj` | `TreeGadget.lean`, `DegGadget.lean`, `BoundedDegreeForward.lean` |
| Claim 3 (Section 4) | `claim_roots_incomparable` | `BoundedDegreeReduction.lean` |
| Claim 4 & **Lemma 2** (Section 4) | `lemma_small_td_small_vs_le`, `lemma_small_td_small_vs`, `degGadget_wtd_le_iff` | `BoundedDegreeReduction.lean` |
| **Theorem 4** (Section 4) | `vc3ToWtd10`, `vc3ToWtd10_maxDegree_le_ten`, `vc3ToWtd10_weights_polyBounded`, `vc3ToWtd10_mem_iff`, `computableInPolyTime_vc3ToWtd10`, `WeightedTreedepthMaxDeg10_npComplete`, `WeightedTreedepthMaxDegPolyBounded10_npComplete`, `theorem_td_degree` | `BoundedDegreeEncoding.lean`, `BoundedDegreeIso.lean`, `BoundedDegreeHardness.lean` |
| Non-degenerate Section 4 witness | `section3_concrete_nonvacuity_witness` | `BoundedDegreeHardness.lean` |

## Upstream Infrastructure Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.degree`, `SimpleGraph.maxDegree`,
  `SimpleGraph.IsChordal`, `Finset`, `Fintype`, `Equiv`, `Polynomial`.
- **Cslib / CslibFrontier**:
  - Multi-tape Turing machine complexity classes `P`, `NP`, `NPHard`, `NPComplete`, `FPT`,
    `PolyTimeReducible`, `ComputableInPolyTime`, and standard encodings `encNat`, `encUnary`,
    `encList`, `encPair`, `encGraph`, `encCNF`, `encWeightedGraphInstance`, `encVertexCoverInstance`
    (`Cslib.Complexity.*`, `CslibFrontier.Computability.Machines.Turing.MultiTape.*`).
  - Upstream NP-completeness pillars `Clique_npHard` and `ThreeSATThree_npHard`
    (`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.NPComplete.*`).
  - WordRAM machine model (`CslibFrontier.Computability.Machines.WordRAM.*`) for the explicit
    `O(n^3)` path algorithm in `PathsWordRAM.lean`.

## Module Architecture

- `Papers/arxiv_2510_18584.lean`: Umbrella module re-exporting all 22 submodules.
- `Defs.lean`, `Complexity.lean`: Core weighted treedepth definitions, Observations 1–2, decision
  problems, and NP verifiers.
- `Blowup.lean`, `ChordalGadget.lean`, `ChordalHardness.lean`: Vertex blow-up equivalence and
  NP-completeness of Weighted Treedepth (including on chordal graphs).
- `VertexRanking.lean`, `DFSForest.lean`, `FPTProfile.lean`, `FPTCode.lean`, `FPTUnweighted.lean`,
  `FPT.lean`: Complete self-contained FPT algorithm for unweighted and weighted treedepth
  (Theorem 1).
- `Paths.lean`, `PathsWordRAM.lean`: Cubic dynamic programming algorithm on weighted paths in both
  Turing-machine `P` and explicit `O(n^3)` WordRAM form (Theorem 2).
- `SubdividedStars.lean`: Structural characterization (Claims 1–2) and polynomial-time algorithm
  for weighted 1-subdivided stars (Theorem 3).
- `CubicVertexCover.lean`: Self-contained reduction from `3SAT-3` to `VertexCoverMaxDeg 3`.
- `TreeGadget.lean`, `DegGadget.lean`, `BoundedDegreeForward.lean`, `BoundedDegreeReduction.lean`,
  `BoundedDegreeEncoding.lean`, `BoundedDegreeIso.lean`, `BoundedDegreeHardness.lean`: Binary-tree
  gadget analysis (Lemma 3), degree-10 reduction graph, forward and backward correctness (Lemmas 1–2,
  Claims 3–4), executable polynomial-time reduction, and NP-completeness on graphs of maximum degree
  at most 10 with linear/polynomial weights (Theorem 4).

## Formalization Notes

1. **Lemma 3 ("Furthermore" clause, Section 4, `arXiv:2510.18584`)**:
   In Section 4, Lemma 3 states that when a subset $D$ of dangling vertices of weights in
   $\{1, 2\}$ is attached to leaves of a binary tree $T_j$, the weighted treedepth is
   $\alpha + \max_{u \in D} w(u)$ when $D$ has no internal edges and at least $\alpha + 3$ when $D$
   contains an edge of endpoint weight sum $\ge 3$; the second sentence then adds:
   *"Furthermore, every path from the root to a leaf in an optimal treedepth decomposition has weight
   at least $\alpha$."*

   - **Counterexample under all standing hypotheses of Section 4**: When $D$ contains an edge
     between two dangling vertices, an optimal treedepth decomposition can have weighted depth
     $\alpha + 3$ while containing a shorter root-to-leaf branch of weight strictly less than
     $\alpha$. In `Papers.arxiv_2510_18584.lemma_tree_dec_of_trees_furthermore_counterexample`
     (`BoundedDegreeForward.lean`), we verify this unconditionally on the concrete Section 4 instance $G = K_4$
     ($3$-regular, $n = 2^2 = 4$, $k = 2$ satisfying $1 < k < n - 1$, $\beta = 17$, $\alpha = 60$)
     with $D = \{v^{(0)}_1, v^{(0)}_{g_1}\}$ attached to the leftmost leaf of $T_1$: the induced
     subgraph $H = G'[T_1 \cup D]$ has $\mathrm{wtd}(H, w) = \alpha + 3 = 63$, and the optimal
     treedepth decomposition rooted at the left child of the root of $T_1$ has weighted depth $63$
     while the root-to-leaf path ending at the second leaf of $T_1$ has weight $43 < 60 = \alpha$.
   - **Sharp repair**: When there are no edges between dangling vertices in $D$, the statement holds
     without exception (in fact, for every treedepth decomposition of weighted depth strictly less
     than $\alpha + 3$), as formalized in
     `Papers.arxiv_2510_18584.danglingTree_leaf_pathWeight_ge_of_indep` (`DegGadget.lean`).
   - **Impact on downstream results**: Neither Claim 3, Claim 4, Lemma 2
     (`lemma_small_td_small_vs`), nor Theorem 4 (`theorem_td_degree`) relies on the unqualified
     clause — they use only the weighted treedepth lower bounds of Lemma 3
     (`weightedTreedepth_danglingTree_ge_of_mem`,
     `weightedTreedepth_danglingTree_ge_add_three_of_adj`) together with the exact independent case
     (`weightedTreedepth_danglingTree_eq_of_indep`). All downstream theorems hold verbatim.
