# Optimal Approximations for the Requirement Cut Problem on Sparse Graph Classes

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nadym Mallek and Kirill Simonov, *"Optimal Approximations for the Requirement Cut Problem on Sparse Graph Classes"* (`arXiv:2505.21433v4`).

All proved theorems and disproofs live under `namespace Papers.arxiv_2505_21433` and are verified unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

**Scope summary:** All sound definitions and results of Sections 2, 3, 4.1, and 5—including the tree-count bounds, the Nagarajan–Ravi Steiner-tree lower bound, the sharp repair of Lemma `lem:ILP` and exactness of `IP-Steiner`, the Section 4.2 expected-cost / Chernoff tree-cutting / Steiner Multicut (`r_i = 2`) rounding guarantees, and Section 5's `2m + 2` expected-distortion bound for Emek–Peleg's `Construct_Tree` algorithm on depth-`m` series-parallel graphs—are formalized and proved in full. Two compiled statements in Section 4 (`lem:ILP` literally as stated, and `lem:anygroupsat`) admit concrete counterexamples under the paper's standing hypotheses and are formally refuted; Theorem `thm:main`, which depends directly on `lem:anygroupsat`, is therefore omitted (see **Formalization Notes** below).

## Source & Attribution

- **Title**: *Optimal Approximations for the Requirement Cut Problem on Sparse Graph Classes*
- **Author(s)**: Nadym Mallek, Kirill Simonov
- **Copyright**: Copyright © 2025 Nadym Mallek, Kirill Simonov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21433 (`arXiv:2505.21433v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Spanning-tree domain in `Relaxed LP` (`main.tex:387,397-403,409-411`, `arXiv:2505.21433v4`)**:
   - The displayed `Relaxed LP` at `main.tex:399` literally constrains all spanning trees of `G_{S_i}` (`IsLiteralRelaxedLPFeasible`). Under that literal phrasing, however, Claim 1 (`main.tex:409-411`, Nagarajan–Ravi 2010) fails: on `K₃` (`Fin 3`) with `S₀ = {0, 2}`, `r₀ = 2`, and `d*(0, 2) = 0`, `d*(0, 1) = d*(1, 2) = 1`, every spanning tree of `G_{S₀}` touches vertex `1` and has length at least `1 = r₀ - 1`, whereas the `S₀`-Steiner tree `{s(0, 2)}` has length `0 < 1` under `min(2 d*, 1)` (`Papers.arxiv_2505_21433.literal_relaxedLP_nagarajan_ravi_counterexample`).
   - Following Nagarajan–Ravi (2010), the repaired LP (`IsRelaxedLPFeasible`) constrains spanning trees of the terminal clique `K_{S_i}`, under which Claim 1 holds unconditionally (`steinerTree_length_ge_req_sub_one`, `subgraph_steinerTree_length_ge_req_sub_one`). Moreover, `pathCounterexampleMetric` is optimal under both LP formulations (`pathCounterexampleMetric_isRelaxedLPOptimal` and `pathCounterexampleMetric_isLiteralRelaxedLPOptimal`), so the refutation of `lem:anygroupsat` holds under either LP (`lem_anygroupsat_disproof` and `lem_anygroupsat_disproof_literal_lp`).

2. **Literal statement of Lemma `lem:ILP` (`main.tex:414-444`, `arXiv:2505.21433v4`)**:
   - The literal statement asserts that for a 0–1 metric `d` whose `S_i`-Steiner trees in `G` have length at least `r_i - 1`, having every spanning tree of `G_{S_i}` cut at least `r_i - 1` times is equivalent to placing `S_i` in at least `r_i` connected components. This literal equivalence fails on the 4-vertex path `P₄` (`0—1—2—3`) with `S = {0, 2, 3}`, `r = 3`, cut `C = {s(0,1), s(1,2)}`, and cut semi-metric `d = cutMetric P₄ C`: every `S`-Steiner tree in `G` contains both edges of `C` (`d`-length `2`), and every spanning tree `T` of `G_S` has `d`-length at least `2 = r - 1` (i.e., contains at least `2` cut edges in `C ∪ (E(G_S) \ E(G))`, because `s(2, 3)` is the only `0`-length edge of `G_S` under `d` while `T` has `3` edges), yet `S` lies in only `2 < 3` connected components of `G \ C`. This counterexample is formally proved in `Papers.arxiv_2505_21433.lem_ILP_literal_counterexample`.
   - The sharp characterization (`Papers.arxiv_2505_21433.lem_ILP_repaired_iff`) replaces spanning trees of `G_{S_i}` with (minimal) `S_i`-Steiner trees in `G_{S_i}`, equivalently spanning trees of the terminal clique `K_{S_i}`. From this repair we prove the exactness of `IP-Steiner` (`Papers.arxiv_2505_21433.isIPSteinerFeasible_iff_isFeasibleCut`) and the `r = 2` equivalence on minimal Steiner trees of `G` itself (`Papers.arxiv_2505_21433.two_le_terminalComponentCount_iff_all_minimal_steiner_cut`). We also note that the commentary at `main.tex:448` stating that adding 0-cost clique edges preserves the count of minimal Steiner trees does not hold in general, because completing `S_i` into a clique creates up to `|S_i|^{|S_i| - 2}` minimal `S_i`-Steiner trees inside `K_{S_i}` even when `G` is a tree.

3. **Non-degeneracy guard `3 ≤ σ` and Chernoff proof in Algorithm `alg:RRRC` (`main.tex:460,488,566-643`, `arXiv:2505.21433v4`)**:
   - Algorithm `alg:RRRC` (`main.tex:460`) sets `α = 1 / (c · log σ)` with `c ≥ 4` (`main.tex:488`); `main.tex:609` requires `0 < α ≤ 0.25`, and `main.tex:643` implicitly assumes `log(·) ≥ 1`. Since `Real.log` is the natural logarithm, `prob_some_minimal_steiner_tree_undercut_le` and `steiner_multicut_rounding_guarantee` make this domain condition explicit as `3 ≤ σ`, which ensures `Real.log σ > 1`, avoids division by zero at `σ = 1`, and guarantees `0 < α ≤ 1/4` whenever `c ≥ 4`. For the `r_i = 2` Steiner Multicut specialization, `prob_treeCutCount_le_zero_of_req_two` and `steiner_multicut_rounding_guarantee_of_two_le` remove the `α ≤ 1/4` restriction and hold for all `2 ≤ σ` and `0 < c`.
   - The minor sign typo in the expanded Chernoff exponent at `main.tex:566-611` (`(E[Y_t] - r' - 2)²` printed in place of `(E[Y_t] - (r' - 2))²`) is avoided by proving the bound directly from `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` with `δ = 1 - (r' - 2) / μ`.

4. **Lemma `lem:anygroupsat` (`main.tex:486-489`, `arXiv:2505.21433v4`) and omission of Theorem `thm:main` (`main.tex:471-474`)**:
   - Lemma `lem:anygroupsat` states that after running Algorithm `alg:RRRC` with `α = 1 / (c · log σ)` (`c ≥ 4`), the probability that a terminal group `S_i` lies in fewer than `r_i` connected components is at most `1 / σ^(c/2 - 1)`. Because the algorithm cuts edges of `G` independently using the LP metric while `σ = σ(G, S)` counts minimal Steiner trees in `G` (rather than in `G_{S_i}`), a long path with a large requirement `r` can have `σ = 3` constant while requiring at least `r - 1` distinct edges to be cut simultaneously.
   - `Papers.arxiv_2505_21433.lem_anygroupsat_disproof` (and `lem_anygroupsat_disproof_literal_lp` for the literal LP) proves unconditionally that for every `c ≥ 4`, every scaling factor `κ ∈ {1, 2}` (covering both unscaled `d = d*` and `d = min(2 d*, 1)`), and every `ε > 0`, there is a connected `RequirementCutInstance` (`pathCounterexampleInstance`) with `τ(G) = 1`, `g = 3`, `σ = 3`, and an exact optimal solution `d*` to `Relaxed LP` (`pathCounterexampleMetric_isRelaxedLPOptimal`, `pathCounterexampleMetric_isLiteralRelaxedLPOptimal`) for which the failure probability exceeds `1 - ε` (and in particular strictly exceeds `1 / σ^(c/2 - 1)`). `Papers.arxiv_2505_21433.lem_anygroupsat_standing_hypotheses_nonvacuous` exhibits an explicit instance (`r = 3`, `L = 1` on `Fin 3`) satisfying all standing hypotheses.
   - Downstream Theorem `thm:main` (`main.tex:471-474`) relies directly on `lem:anygroupsat` and is therefore omitted. All sound parts of Section 4.2 are proved in `RoundingAlgorithm.lean`: expected cut cost (`expected_cutCost_le`, `expected_cutCost_scaledMetric_le`), expected cuts per Steiner tree (`expected_treeCutCount_ge`, Claim `clm:enoughcut`), the Chernoff bound showing that every minimal Steiner tree in `G` is cut at least `r_i - 1` times with high probability (`prob_some_minimal_steiner_tree_undercut_le`), and the full `O(log σ)` rounding guarantee for Steiner Multicut (`r_i = 2` for every group, `steiner_multicut_rounding_guarantee` for `σ ≥ 3` and `steiner_multicut_rounding_guarantee_of_two_le` for `σ ≥ 2`, with witness `steiner_multicut_rounding_nonvacuous`).

5. **Section 5 intermediate inequality (`main.tex:734-737`, `arXiv:2505.21433v4`)**:
   - The direct inductive proof in `emekPelegExpectation_le_two_mul_add_two` establishes `p_k · b_k ≤ 1` and `p_k · c_k ≤ 1` directly, avoiding the reversed intermediate inequality printed at `main.tex:734-737`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2505_21433/Defs.lean` | Cuts, `RequirementCutInstance`, Steiner/minimal Steiner trees, `τ`, `σ`, semi-metrics, repaired & literal `Relaxed LP`, `IP-Steiner` |
| `Papers/arxiv_2505_21433/TreeBounds.lean` | Claim `clm:spann-stein` and Section 3 spanning-tree / minimal-Steiner-tree bounds |
| `Papers/arxiv_2505_21433/LinearProgram.lean` | Nagarajan–Ravi `min(2 d*, 1)` Steiner-tree lower bound (`main.tex:409-411`) & literal-LP counterexample |
| `Papers/arxiv_2505_21433/LemmaILP.lean` | Literal counterexample & sharp repair of `lem:ILP`, exactness of `IP-Steiner`, `r = 2` equivalence |
| `Papers/arxiv_2505_21433/RoundingAlgorithm.lean` | Algorithm `alg:RRRC`, expected cost, Claim `clm:enoughcut`, Chernoff union bound, Steiner Multicut (`r_i = 2`) guarantees |
| `Papers/arxiv_2505_21433/LemmaAnyGroupSatDisproof.lean` | Disproof of `lem:anygroupsat` under both LPs (`lem_anygroupsat_disproof`, `lem_anygroupsat_disproof_literal_lp`) and non-vacuity witnesses |
| `Papers/arxiv_2505_21433/SeriesParallelDefs.lean` | Algebraic Emek–Peleg `2m + 2` bound, tree bridge-XOR algebra, `SPTrace`, `depth`, `SPVertex`, `baseGraph`, `keptGraph` |
| `Papers/arxiv_2505_21433/SeriesParallelTree.lean` | Emek–Peleg's `Construct_Tree` PMF construction, spanning-tree and `(src, dst)`-distance invariants |
| `Papers/arxiv_2505_21433/SeriesParallel.lean` | Section 5 expected-distortion theorem `≤ 2m + 2` for edges and general vertex pairs, plus depth-2 witness |

## Correspondence with Source Paper (`main.tex`)

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2505_21433.*`) | Status |
| :--- | :--- | :--- |
| Definition: Cut (`L240-242`) | `Separates`, `terminalComponentCount` | Faithful |
| Definition `def:RCI`: Requirement Cut Instance (`L244-247`) | `RequirementCutInstance`, `cutCost`, `IsFeasibleCut` | Faithful |
| Definition: Steiner Tree & Length (`L248-252`) | `IsSteinerTree`, `steinerTreeLength` | Faithful |
| Definition `def:minsteiner`: Minimal Steiner Tree & `σ` (`L254-257`) | `IsMinimalSteinerTree`, `minimalSteinerTreeCount`, `sigma` | Faithful |
| Claim `clm:spann-stein`: `σ(G, S) ≤ g · τ(G)` (`L261-267`) | `minimalSteinerTreeCount_le_spanningTreeCount`, `sigma_le_mul_spanningTreeCount` | Faithful |
| Definitions `def:spGraphs`, `def:comptrace`, `def:depth` (`L269-296`) | `SPTrace`, `SPTrace.IsAlternating`, `SPTrace.depth`, `baseGraph`, `concrete_spTrace_depths` | Faithful |
| §3.1.1 Small Feedback Edge Sets (`L336-340`) | `IsFeedbackEdgeSet`, `exists_isFeedbackEdgeSet_card_eq`, `spanningTreeCount_le_choose_of_feedbackEdgeSet` | Faithful |
| §3.1.2 Few Short Cycles (`L342-354`) | `cycleEdgeSets`, `spanningTreeCount_le_pow_of_short_cycles` | Faithful |
| §3.2 Bridge-Separated Subgraphs (`L361-381`) | `boundaryEdges`, `minimalSteinerTreeCount_le_spanningTreeCount_of_bridge_subgraph` | Faithful |
| `IP-Steiner` & `Relaxed LP` (`L387-403`) | `cliqueGraph`, `IsBoundedSemiMetric`, `IsIPSteinerFeasible`, `IsLiteralRelaxedLPFeasible`, `IsLiteralRelaxedLPOptimal`, `IsRelaxedLPFeasible`, `IsRelaxedLPOptimal` | Literal counterexample + sharp `K_{S_i}` repair |
| Claim (Nagarajan–Ravi 2010) (`L409-411`) | `scaledMetric`, `steinerTree_length_ge_req_sub_one`, `subgraph_steinerTree_length_ge_req_sub_one`, `literal_relaxedLP_nagarajan_ravi_counterexample` | Proved under repaired LP (counterexample under literal LP) |
| Lemma `lem:ILP` (`L414-444`) | `lem_ILP_literal_counterexample` (disproof), `lem_ILP_repaired_iff` (sharp repair), `isIPSteinerFeasible_iff_isFeasibleCut`, `two_le_terminalComponentCount_iff_all_minimal_steiner_cut` | Counterexample + sharp repair |
| Algorithm `alg:RRRC` (`L453-469`) | `edgeCutProb`, `bernoulliPMF`, `roundingDist`, `cutOfOutcome` | Faithful |
| Theorem `thm:main` (`L471-474`) | *Omitted (depends on refuted `lem:anygroupsat`)* | Omitted (downstream of refuted lemma) |
| Expected Cost Lemma (`L478-484`) | `expected_cutCost_le`, `expected_cutCost_scaledMetric_le` | Faithful |
| Lemma `lem:anygroupsat` (`L486-489`) | `lem_anygroupsat_disproof`, `lem_anygroupsat_disproof_literal_lp`, `lem_anygroupsat_standing_hypotheses_nonvacuous`; positive core: `prob_some_minimal_steiner_tree_undercut_le` (`3 ≤ σ`), `steiner_multicut_rounding_guarantee` (`3 ≤ σ`), `steiner_multicut_rounding_guarantee_of_two_le` (`2 ≤ σ`) | Refuted (positive `r_i = 2` specialization proved) |
| Claim `clm:enoughcut` (`L514-533`) | `treeCutCount`, `expected_treeCutCount_ge` | Faithful |
| Section 5 Theorem: Bounded-Depth SP Expected Distortion (`L715-760`) | `constructTree`, `constructTree_isTree`, `constructTree_dist_src_dst`, `emekPelegExpectation_le_two_mul_add_two`, `constructTree_expected_edge_dist_le`, `constructTree_expected_dist_le`, `seriesParallel_theorem_nonvacuous` | Faithful (direct proof without intermediate step reversal at `L734-737`) |

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.Subgraph`, `SimpleGraph.deleteEdges`, `SimpleGraph.dist`, `PMF`, `ENNReal`, `Finset`, `Sym2`.
- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`: `SimpleGraph.IsSpanningTree`
  - `CslibFrontier.Probability.Product`: `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.sum_pi_mul_sum`
  - `CslibFrontier.Probability.Chernoff`: `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`
