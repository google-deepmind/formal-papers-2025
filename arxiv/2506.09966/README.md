# Tight Paths and Tight Pairs in Weighted Directed Graphs (`arXiv:2506.09966`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of José Luis Balcázar, *Tight Paths and Tight Pairs in Weighted
Directed Graphs* (`arXiv:2506.09966`). All declarations live under
`namespace Papers.arxiv_2506_09966` and are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Tight Paths and Tight Pairs in Weighted Directed Graphs*
- **Author(s)**: José Luis Balcázar
- **Copyright**: Copyright © 2025 José Luis Balcázar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.09966 (`arXiv:2506.09966v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_2506_09966.lean`](Papers/arxiv_2506_09966/): public umbrella importing all
  submodules.
- [`Papers/arxiv_2506_09966/Defs.lean`](Papers/arxiv_2506_09966/Defs.lean): Section 1 — weighted directed graphs
  (`WeightedDigraph` extending Mathlib's `Digraph`), directed walks/paths via `TauCeti.ArrowWalk`,
  additive path costs via `Quiver.Path.addWeightOfEPs`, subpaths and proper subpaths, tight paths
  (Definition 1), vertex cover by tight paths (Proposition 4), proper-subpath characterization
  (Proposition 5), and minimum incoming predecessor cost `minPredCost` in `WithTop ℝ`.
- [`Papers/arxiv_2506_09966/Correspondence.lean`](Papers/arxiv_2506_09966/Correspondence.lean): Section 2 — general poset
  correspondence tightening operators (`tighten`, `tightenRight`, `tightenLeft`), idempotence
  (Proposition 8), lateral tightening inclusions (Proposition 11), convex relations (Definition 12)
  and intersection/composition characterizations (Proposition 13, Theorem 14), acyclic
  vertex-weighted directed graphs (`VertexWeightedDigraph`), telescoping path cost (Lemma 6),
  correspondence characterization of tight pairs (Theorem 10), and Algorithm 1 (`slattAlg`) with
  order-independent correctness.
- [`Papers/arxiv_2506_09966/TightPathsAlg.lean`](Papers/arxiv_2506_09966/TightPathsAlg.lean): Section 3 — Algorithm 2
  (`tightPathsAlg`, `tightPathsAllAlg`) using an explicit parent-pointer bookkeeping tree and
  stack with well-founded edge-budget termination, Lemma 16 (`tightPathsStep_push_spec`,
  `tightPathsRun_tree_prefix`), Lemma 17 (`tightPathsAlg_tree_complete`), and Theorem 18
  (`tightPathsAlg_correct`, `tightPathsAllAlg_correct`).
- [`Papers/arxiv_2506_09966/TightPairsAlg.lean`](Papers/arxiv_2506_09966/TightPairsAlg.lean): Section 4 — Algorithms 3
  (`tightPairsNaiveAlg`) and 4 (`tightPairsAlg`) with well-founded acyclic-rank termination and
  Theorem 20 (`tightPairsNaiveAlg_correct`, `tightPairsAlg_correct`, `tightPairsAllAlg_correct`).
- [`Papers/arxiv_2506_09966/ExamplesAndApps.lean`](Papers/arxiv_2506_09966/ExamplesAndApps.lean): worked Examples 2 and 3,
  Section 3.2 exponential `2^t` tight-path count lower bound, Subsection 2.2 non-convex relation
  sharpness counterexample, Subsection 5.1 basic-antecedent log-scaling equivalence, plus
  non-vacuity witnesses.
- [`Papers/arxiv_2506_09966/NegativeCosts.lean`](Papers/arxiv_2506_09966/NegativeCosts.lean): Subsection 5.3
  negative-cost counterexample to Proposition 5 and proof of the Subsection 5.3 nonpositive-cycle
  termination conjecture.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (`d:tightpath`, L76–90) | `WeightedDigraph.IsTightPath`, `WeightedDigraph.isTightPath_iff_extensions` |
| Example 2 (`ex:simple`, L92–98) | `exampleSimpleGraph`, `exampleSimple_tightPaths` |
| Example 3 (`ex:withcycles`, L107–120) | `exampleCyclicGraph`, `exampleCyclic_tightPaths_four`, `exampleCyclic_tightPaths_five` |
| Proposition 4 (`p:vcover`, L129–140) | `WeightedDigraph.exists_tightPath_mem` |
| Proposition 5 (`p:extendpath`, L147–166) | `WeightedDigraph.isTightPath_iff_forall_properSubpath` |
| Lemma 6 (`l:acyclicpathsum`, L207–229) | `VertexWeightedDigraph.pathCost_eq_sub` |
| Proposition 8 (`p:idempotent`, L301–312) | `tighten_idempotent` |
| Definition 9 (`d:RGg`, L318–325) | `VertexWeightedDigraph.reachOrder`, `VertexWeightedDigraph.cutoffRel` |
| Theorem 10 (`t:tistight`, L331–351) | `VertexWeightedDigraph.tightPairs_eq_tighten_cutoffRel` |
| Proposition 11 (`p:lateralt`, L391–417) | `tightenRight_union_tightenLeft_subset`, `tighten_subset_tightenRight_inter_tightenLeft`, `tightenLeft_eq_and_tightenRight_eq_of_tighten_eq` |
| Definition 12 (`d:convex`, L422–429) | `IsConvexRel` |
| Proposition 13 (`p:lateraltstrong`, L433–469) | `IsConvexRel.tighten_eq_inter`, `IsConvexRel.tighten_eq_self_iff` |
| Non-convex sharpness example (L471–482) | `nonConvexRel_not_convex`, `nonConvexRel_tighten`, `nonConvexRel_tightenRight`, `nonConvexRel_tightenLeft`, `nonConvexRel_tighten_ne_inter` |
| Theorem 14 (L520–624) | `IsConvexRel.tighten_eq_tightenRight_tightenLeft`, `VertexWeightedDigraph.tightPairs_eq_tightenRight_tightenLeft` |
| Algorithm 1 (`a:slatt`, L646–670) | `VertexWeightedDigraph.slattAlg`, `VertexWeightedDigraph.slattAlg_correct` |
| Algorithm 2 (`a:tightpaths`, L784–814) | `tightPathsAlg`, `tightPathsAllAlg` |
| Lemma 16 (`l:pathsTinG`, L870–900) | `tightPathsStep_push_spec`, `tightPathsRun_tree_prefix` |
| Lemma 17 (`l:pathsGinT`, L902–927) | `tightPathsAlg_tree_complete` |
| Theorem 18 (L929–958) | `tightPathsAlg_correct`, `tightPathsAllAlg_correct` |
| Section 3.2 exponential lower bound (L975–987) | `exampleCyclic_tightPaths_from_zero_four_mul`, `exampleCyclic_tightPaths_card_four_mul` |
| Algorithm 3 (`a:tightpairsnaive`, L1049–1085) | `tightPairsNaiveAlg`, `tightPairsNaiveAlg_correct`, `tightPairsNaiveAllAlg_correct` |
| Algorithm 4 (`a:tightpairs`, L1106–1142) | `tightPairsAlg`, `tightPairsAllAlg` |
| Theorem 20 (L1177–1199) | `tightPairsAlg_correct`, `tightPairsAllAlg_correct` |
| Subsection 5.1 log-scaling (L1235–1262) | `IsConfidenceTightPair`, `isConfidenceTightPair_iff_isTightPair_negLog` |
| Subsection 5.3 negative-cost warning & conjecture (L1392–1407) | `negCost_counterexample_extendpath`, `RealWeightedDigraph.exists_nonpos_cycle_iff_unbounded_prefixBounded_walks` |

## Conventions & Scope

- **Generality**: The poset correspondence-tightening results (Propositions 8, 11, 13, and Theorem
  14, part 1), Proposition 5, Lemma 6, Theorem 10, and Theorem 14, part 2 hold without requiring
  vertex finiteness or positivity of vertex weights `w`, and are stated in that natural generality;
  finite-graph hypotheses are retained wherever needed (Proposition 4, Algorithms 1–4, and the
  Subsection 5.3 nonpositive-cycle characterization).
- **Algorithm 2 pseudocode variable convention**: On line 803 of `main.tex`, the pseudocode prints
  `push (v, d + d(v, u))` with `v` and `u` swapped relative to line 802, lines 838–843, Lemma 16
  (`main.tex` L870–894), and Algorithm 3 (`main.tex` L1071). `tightPathsStep` follows the text and
  Lemma 16 by pushing the newly created tree node representing the successor `u` together with
  cost `d + d(v, u)`.
- **External figures & empirical plots**: Examples 7, 15, and 19 (`ex:acyclic13`,
  `ex:acyclic13revisited`, `ex:acyclic13again`) depend on an external dataset graph figure not
  included in the LaTeX source bundle, and Subsection 5.2 reports empirical runtime benchmarks;
  these empirical plots and external-figure examples are outside the formal mathematical scope.
