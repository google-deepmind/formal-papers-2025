# Cut Tracing with E-Graphs for Boolean FHE Circuit Synthesis (`arXiv:2506.12883`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the circuit model, cut-based optimization framework, e-graph cut-tracing
architecture, HE-cost extraction algorithm, and concrete circuit and cycle-banning results from
*Cut Tracing with E-Graphs for Boolean FHE Circuit Synthesis* (`arXiv:2506.12883v1`).

## Source & Attribution

- **Title**: *Cut Tracing with E-Graphs for Boolean FHE Circuit Synthesis*
- **Author(s)**: Julien de Castelnau, Mingfei Yu, Giovanni De Micheli
- **Copyright**: Copyright © 2025 Julien de Castelnau, Mingfei Yu, Giovanni De Micheli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12883v1 (`arXiv:2506.12883v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_2506_12883.lean`](Papers/arxiv_2506_12883/): Top-level umbrella re-exporting all six submodules.
- [`Papers/arxiv_2506_12883/Defs.lean`](Papers/arxiv_2506_12883/Defs.lean): XAG carrier (`XAG`), mod-2 FHE (`ZMod 2`) semantic equivalence, fanin digraph, primary inputs/outputs, multiplicative depth (`wireMD`, `circuitMD`), multiplicative complexity (`circuitMC`), HE cost (`heCost`), path characterizations, parallel composition laws, and the ANF algebraic degree bound (`hasANFDegreeLE_wireMD`, `card_le_two_pow_circuitMD_of_cubeSum_ne_zero`).
- [`Papers/arxiv_2506_12883/Cuts.lean`](Papers/arxiv_2506_12883/Cuts.lean): Cuts and $k$-feasible cuts (`IsCut`, `IsKFeasibleCut`), cut locality (`trace_eq_cutEval_of_isCut`), fanin-closed dead-gate pruning (`pruneCircuit`), constructive cut replacement (`replaceCut`, `eval_replaceCut`), and Algorithm 1 (`cutBasedOptStep`, `cutBasedOptPass`, soundness, monotone descent, and convergence `exists_converged_iterate`).
- [`Papers/arxiv_2506_12883/EGraph.lean`](Papers/arxiv_2506_12883/EGraph.lean): E-graphs with congruence closure (`EGraph`, `EGraph.Equiv`), semantic soundness (`EGraph.Sound`), acyclic DAG extraction (`IsExtraction`, `IsExtractedFrom`, `computes_of_isExtractedFrom`), information monotonicity (`EGraph.Subset`), cut tracing (`EGraph.traceCut`, `sound_traceCut`, `isExtraction_traceCut_cand`), multi-step flows (`TraceState`, `TraceFlow`, `traceFlow_inv_and_subset`, `cutTracing_dominance`), and cycle-banning extraction (`IsCyclicENode`, `IsAcyclicNodeExtraction`).
- [`Papers/arxiv_2506_12883/Extraction.lean`](Papers/arxiv_2506_12883/Extraction.lean): Algorithm 2 (`heExtractionState`, `heExtraction`), existence of MD-optimal (`exists_isMDOptimal`) and depth-bounded MC-optimal (`exists_isDepthBoundedMCOptimal`) extractors, exact window optimality (`heCost_heExtraction_le_window`), exactness of the tracked cost upper bound (`heExtractionState_cost_exact`), global horizon optimality (`heCost_heExtraction_le_global`), and end-to-end cut-tracing dominance (`cutTracing_heExtraction_dominance`).
- [`Papers/arxiv_2506_12883/Examples.lean`](Papers/arxiv_2506_12883/Examples.lean): Concrete circuits and non-vacuity witnesses for Figure 1 (`figCkt`), Figure 2 full adders (`unoptFullAdder`, `optFullAdder`, `fullAdder_multiplicativeComplexity_eq_one`, `unoptFullAdder_isKFeasibleCut`, `cutBasedOptStep_fullAdder_witness`), and Section 4.3 cycle-banning degradation (`cycleBanning_strictly_worsens_cost`).
- [`Papers/arxiv_2506_12883/Tradeoff.lean`](Papers/arxiv_2506_12883/Tradeoff.lean): 9-input, 5-output MD/MC tradeoff construction and two-step cut-tracing flow (`tradeoffInit`, `tradeoffStep1`, `tradeoffStep2`, `tradeoffHybrid`) proving strict HE-cost separation over all baseline stages (`cutTracing_strictly_beats_baselines`).

## Correspondence with Source

All source line numbers refer to the compiled body of `main.tex` (lines 1–562) from `arXiv:2506.12883v1`.

| Source Reference (`main.tex`) | Content | Lean Declaration (`Papers.arxiv_2506_12883.*`) |
| :--- | :--- | :--- |
| Section 1 (`L188–202`) | Mod-2 FHE (`+`, `×`) $\leftrightarrow$ Boolean XAG (`⊕`, `∧`) | `XAG`, `zmod2Interpretation`, `eval_zmod2_eq_bool`, `eval_bool_eq_zmod2` |
| Figure 1 (`fig:ckt`, `L207–223`) | Circuit `(x₁ × x₂) × (x₁ + x₂)` with `MC = 2`, `MD = 2` | `figCkt`, `figCkt_eval`, `figCkt_eval_false`, `figCkt_mc`, `figCkt_md`, `figCkt_heCost` |
| Section 2.1 (`L244–253`) | Fanin digraph `G = (V, E)`, `PI`, `PO`, `d(v)`, `MD(v)`, `MD`, `MC` | `faninDigraph`, `IsPrimaryInput`, `IsPrimaryOutput`, `wireAndWeight`, `wireMD`, `circuitMD`, `circuitMC`, `wireMD_eq_max_fanin`, `circuitMD_eq_sup_outputs`, `exists_dipath_pathAndCount_eq_wireMD`, `circuitMC_eq_card_wires`, `circuitMD_le_circuitMC` |
| Section 1 & 2.1 (`L196–253`) | Algebraic degree bound `deg(f) ≤ 2^MD` | `anfEval`, `HasANFDegreeLE`, `cubeSum`, `hasANFDegreeLE_wireMD`, `card_le_two_pow_circuitMD_of_cubeSum_ne_zero` |
| Section 2.2 (`L255–259`) | Cuts, $k$-feasible cuts, local equivalence, cut replacement | `IsCut`, `IsKFeasibleCut`, `trace_eq_cutEval_of_isCut`, `pruneCircuit`, `replaceCut`, `eval_replaceCut`, `eval_replaceCut_of_isCut` |
| Figure 2 & Section 3.1 (`fig:unopt_fa`, `fig:opt_fa`, `L261–344`, `L381–383`) | Full adder XAGs (`MC = 2` vs. optimal `MC = 1`), 4-feasible cut, and single-step cut-rewriting witness | `fullAdderSpec`, `unoptFullAdder`, `optFullAdder`, `unoptFullAdder_computes`, `optFullAdder_computes`, `fullAdder_multiplicativeComplexity_eq_one`, `unoptFullAdder_isKFeasibleCut`, `cutBasedOptStep_fullAdder_witness` |
| Section 2.3 & Algorithm 1 (`alg:cut_opt`, `L346–369`) | Cut-based peephole optimization, soundness, monotone descent, and convergence | `CutCandidate`, `selectBestCut`, `cutBasedOptStep`, `cutBasedOptPass`, `eval_cutBasedOptStep`, `eval_cutBasedOptPass`, `metric_cutBasedOptStep_le`, `exists_converged_iterate` |
| Section 3.2 & Figure 3 (`fig:cut_tracing_viz`, `L389–403`) | E-graph cut tracing, semantic soundness, information monotonicity, and flow dominance | `EGraph`, `EGraph.Equiv`, `EGraph.Sound`, `IsExtraction`, `IsExtractedFrom`, `computes_of_isExtractedFrom`, `EGraph.Subset`, `EGraph.traceCut`, `sound_traceCut`, `isExtraction_traceCut_cand`, `TraceState`, `TraceFlow`, `traceFlow_inv_and_subset`, `cutTracing_dominance` |
| Section 4.1, Figure 4 & Algorithm 2 (`fig:flow`, `alg:he_extraction`, `L409–489`) | HE cost `MD² × MC`, MD-greedy + depth-bounded ILP sweep, window/global optimality, end-to-end dominance, and strict separation over baselines | `heCost`, `IsMDOptimal`, `IsDepthBoundedMCOptimal`, `exists_isMDOptimal`, `exists_isDepthBoundedMCOptimal`, `heExtractionState`, `heExtraction`, `heExtraction_isExtractedFrom`, `heExtraction_computes`, `heCost_heExtraction_le_window`, `heExtractionState_cost_exact`, `heCost_heExtraction_le_global`, `cutTracing_heExtraction_dominance`, `cutTracing_strictly_beats_baselines` |
| Section 4.3 (`L551`) | Regression under `egg`'s default cycle-banning ILP formulation | `EGraph.ClassAdj`, `IsCyclicENode`, `IsAcyclicNodeExtraction`, `cyclicExampleEGraph`, `cycleBanning_strictly_worsens_cost` |

## Upstream Carriers Reused

- **`Cslib.Computability.Circuit.{Basic,Composition,Simulation,Depth}`**: `Circuit`, `Program`, `Line`, `Wire`, `Interpretation`, `Homomorphism`, `Circuit.eval`, `Circuit.Computes`, `Circuit.append`, `Circuit.mapInputs`, `Circuit.comapOutputs`, `Program.wireDepths`, `Circuit.depth`.
- **`CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.{Basis,Complexity}`**: `Zhegalkin.signature`, `Zhegalkin.interpretation`, `Zhegalkin.andCost`, `Zhegalkin.multiplicativeComplexity`.
- **`CslibFrontier.Computability.Circuit.Boolean.MajorityNonlinear`** & **`CslibFrontier.Foundations.Data.BitString.Threshold`**: `Cslib.majority` and `Zhegalkin.sub_sum_digits_le_multiplicativeComplexity_majority` (used for `fullAdder_multiplicativeComplexity_eq_one`).
- **`CslibFrontier.Computability.Circuit.Pebbling`** & **`CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity`**: `Program.dag`, `Digraph`, and `Digraph.IsDipath` (used for `faninDigraph`, `IsCut`, and `pathAndCount`).

## Formalization Notes

- **Complemented (dashed) edges**: As noted in the Figure 2 caption (`main.tex:343`), NOT gates are free in FHE because negation is implemented via XOR with constant `1` (`¬x = x ⊕ 1`). Representing XAGs on the upstream Zhegalkin signature `{1, ⊕, ∧}` (`Cslib.Circuits.Boolean.Zhegalkin.signature`) models dashed edges natively with `Zhegalkin.andCost .one = 0` and zero multiplicative depth overhead.
- **Empirical evaluation scope**: Sections 4.2–4.3 (`Table 1`, `tab:evalresults`, `main.tex:491–527`) report empirical wall-clock FHE runtimes and benchmark statistics measured with `mockturtle`, `egg`, and `HELib`; these are hardware/implementation measurements rather than mathematical theorems. The structural claims underlying those observations — information monotonicity (`traceFlow_inv_and_subset`), HE-cost extraction optimality (`heCost_heExtraction_le_window`, `heCost_heExtraction_le_global`, `cutTracing_heExtraction_dominance`), strict separation over destructive MD/MC baseline flows (`cutTracing_strictly_beats_baselines`), and degradation caused by banning cyclic e-nodes (`cycleBanning_strictly_worsens_cost`) — are formalized and proved unconditionally.
