# Approximating the Average-Case Graph Search Problem with Non-Uniform Costs (`arXiv:2511.06564`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Michał Szyfelbein's paper *Approximating the Average-Case Graph Search Problem with Non-Uniform Costs* (`arXiv:2511.06564`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms.

Every compiled lemma, theorem, and algorithm in `main.tex` is formalized in `namespace Papers.arxiv_2511_06564` and exported via [Papers/arxiv_2511_06564.lean](Papers/arxiv_2511_06564/). Two externally cited black-box results used as inputs by the paper—the $O(\sqrt{\log n})$ approximation algorithm for Min-Ratio Vertex Cut (Feige, Hajiaghayi, and Lee, 2008; Theorem `approxmrvc`, `main.tex:596-603`) and NP-hardness of positive-weight edge-query Tree Search on bounded-degree and bounded-diameter trees (Jacobs et al., 2010; `main.tex:844-846`)—are stated cleanly as explicit oracle/hardness hypotheses on the corresponding corollaries rather than introduced as axioms.

## Source & Attribution

- **Title**: *Approximating the Average-Case Graph Search Problem with Non-Uniform Costs*
- **Author(s)**: Michał Szyfelbein
- **Copyright**: Copyright © 2025 Michał Szyfelbein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06564 (`arXiv:2511.06564v1`); DOI: https://doi.org/10.1007/978-981-95-7127-7_7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Graph weights/costs, connected induced subsets, `componentsAfterDelete`, weighted $\alpha$-separators, and min-ratio vertex cuts (`VertexCutOn`, `optMinRatioVertexCutOn`). |
| `DecisionTree.lean` | Vertex-query decision trees (`DecisionTreeOn`, `DecisionTree`), `querySeq`, `candidateSet`, `cost`, `optCost`, `PartialDecisionTree`, `buildPartialOnSeparator`, `graft`, and graph-isomorphism transport. |
| `Levels.lean` | Contribution Lemma (`contributionLemma`), `levelSeparator`, Levels of $\mathrm{OPT}$, `lb_opt`, `splitting`, and `neighborsPathLemma`. |
| `TreeSeparatorDP.lean` | Exact rooted-tree DP for the Weighted $\alpha$-Separator Problem (`computeTreeDP`, `treeSeparatorDP`), proving Theorem `separator` with explicit $O(n k^2)$ work bound. |
| `SeparatorFPTAS.lean` | Weight-scaling bicriteria FPTAS (Algorithm 3: `separatorFPTAS`), proving Appendix C Lemmas 1–2 and Theorem `bicriteriaFPTAS` with explicit $O(n^3/\delta^2)$ work bound. |
| `TreeSearchApprox.lean` | $(4+\varepsilon)$-approximation algorithm for the Tree Search Problem (Algorithm 1: `treeSearch`), proving Lemma `up_trees`, the Section 3.1 main theorem, $O(n^4/\varepsilon^2)$ work bound, and a concrete $P_4$ witness. |
| `GeneralGraphApprox.lean` | $O(f_n)$-approximation algorithm for the Graph Search Problem (Algorithm 2: `graphSearch`), proving Lemma `lambda_lemma` ($\lambda = 6 + 2\sqrt{5}$), Lemma `up_graphs`, the $(12 + 4\sqrt{5}) f_n$-approximation theorem, the $O(\sqrt{\log n})$ corollary, and a concrete $C_4$ witness. |
| `Subdivision.lean` | Edge-query decision trees (`EdgeDecisionTreeOn`), edge-subdivision graph `subdivide T`, degree preservation, diameter doubling, forward/backward reduction equivalence under positive weights, and the zero-weight counterexample. |
| `Ordering.lean` | Elimination-ordering characterization (`exists_decisionTree_cost_le_iff_ordering`) equating vertex-query decision trees with duplicate-free vertex orderings. |
| `HardnessNP.lean` | `Cslib.Complexity` binary encodings (`encVertexTreeSearch`, `encEdgeTreeSearch`), polynomial-time tree/degree/diameter/cost checkers, and multi-tape Turing-machine `NP` membership proofs. |
| `Hardness.lean` | Executable subdivision reduction (`subdivideInstanceDeg16`, `subdivideInstanceDiam4`), explicit graph isomorphism `rawSubdivideIso`, certified `Cslib.Complexity.PolyTimeReducible` reductions, Appendix B `NPComplete` theorems, and a concrete $K_2$ witness. |

## Paper-to-Lean Result Index

All declarations live in `namespace Papers.arxiv_2511_06564`.

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Lemma `contributionLemma` (`main.tex:303-307`) | `DecisionTreeOn.costOn_eq_sum_candidateSet`, `cost_eq_sum_candidateSet` |
| Levels of $\mathrm{OPT}$ Lemma (`main.tex:357-359`) | `cost_eq_sum_levelSeparator`, `optCost_eq_sum_levelSeparator` |
| Lemma `lb_opt` (`main.tex:368-372`) | `sum_levelSeparator_half_le_two_mul_cost`, `sum_levelSeparator_half_le_two_mul_optCost` |
| Lemma `splitting` (`main.tex:375-381`) | `splitting_bound_nat`, `splitting_bound_real` |
| Lemma `neighborsPathLemma` (`main.tex:389-391`, `1020-1028`) | `neighborsPath_atMostOneChild`, `neighborsPath_totallyOrdered` |
| Theorem `bicriteriaFPTAS` (`main.tex:411-418`) | `bicriteriaFPTAS_theorem`, `separatorFPTASOnWork_le_cubic` |
| Section 3.1 Main Theorem (`main.tex:433-435`) | `treeSearch_approx_theorem`, `treeSearchWork_le_quartic` |
| Algorithm 1 (`main.tex:440-460`) | `treeSearchOn`, `treeSearch` |
| Lemma `up_trees` (`main.tex:570-572`) | `treeSearch_up_trees` |
| Theorem `approxmrvc` (Feige–Hajiaghayi–Lee 2008, `main.tex:596-603`) | Parameterized as an explicit $f_n$-approximate MRVC oracle in `graphSearch_approx_theorem` and `graphSearch_sqrt_log_corollary` |
| Section 4 Main Theorem (`main.tex:607-609`) | `graphSearch_approx_theorem`, `graphSearch_sqrt_log_corollary` |
| Algorithm 2 (`main.tex:615-634`) | `graphSearchOn`, `graphSearch` |
| Lemma `lambda_lemma` (`main.tex:638-641`, `1029-1044`) | `lambda_lemma`, `lambdaConst_unique_pos`, `optMinRatioVertexCutOn_le_lambda` |
| Lemma `up_graphs` (`main.tex:670-672`, `1045-1080`) | `graphSearch_up_graphs` |
| Appendix B NP-Completeness Theorem (`main.tex:836-838`, `840-881`) | `vertexTreeSearch_mem_NP`, `vertexTreeSearchDeg16_mem_NP`, `vertexTreeSearchDiam8_mem_NP`, `polyTimeReducible_edgeToVertex_deg16`, `polyTimeReducible_edgeToVertex_diam8`, `vertexTreeSearchDeg16_npComplete`, `vertexTreeSearchDiam8_npComplete`, `subdivide_yes_iff`, `subdivide_maxDegree_le`, `subdivide_diam_eq` |
| Appendix C Theorem `separator` (`main.tex:889-893`) | `treeSeparatorDP_theorem`, `dpWork_le`, `treeSeparatorDPOnWork_le` |
| Appendix C Algorithm 3 (`main.tex:967-985`) | `separatorFPTASOn`, `separatorFPTAS` |
| Appendix C Lemma 1 (`main.tex:987-989`) | `separatorFPTASOn_cost_le` |
| Appendix C Lemma 2 (`main.tex:1002-1004`) | `separatorFPTASOn_component_weight_le` |

## Upstream Dependencies

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic`, `SimpleGraph.Walk`, `SimpleGraph.diam`, `SimpleGraph.maxDegree`, `SimpleGraph.Iso`, `Finset`, `Real.sqrt`.
- **`CslibFrontier`**: `Cslib.Complexity.NP`, `Cslib.Complexity.IsVerifier`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.Graph`, `Cslib.Complexity.encGraph`, `Cslib.Complexity.Graph.verifyOrdering`, `Cslib.Complexity.Graph.RotationCertificate.componentStep`/`componentVertices`/`componentBool`, and multi-tape Turing-machine `ComputableInPolyTime` combinators (`PolyTime.List`, `PolyTime.Nat`, `PolyTime.Nat.Binary`).

## Formalization Notes

- **Positive original vertex weights in Appendix B (`main.tex:862-876`, `arXiv:2511.06564`)**: In Section 2 (`main.tex:166`), vertex weights are declared as $w : V \to \mathbb{N}$ (nonnegative integers), and Appendix B states the backward direction of the edge-subdivision reduction without explicitly requiring $w(v) > 0$ for original vertices. When zero-weight original vertices are permitted, the backward step at `main.tex:865-867` does not hold in full generality: querying an original vertex $v$ while a zero-weight original vertex $u$ remains in its candidate set adds $w(u) \cdot (K + 1) = 0$ rather than at least $K + 1$. We formalize a compiling counterexample on $T = K_2$ with $w(0) = 1$, $w(1) = 0$, and $K = 0$ in `Papers.arxiv_2511_06564.subdivide_zero_weight_counterexample`, where every edge-query decision tree has cost at least $1 > K$, while querying vertex $0$ first in $\mathrm{subdivide}(K_2)$ achieves cost $1 \le K' = 1$. Under the natural positivity assumption $\forall v,\ 0 < w(v)$ (matching the positive-probability setting of Jacobs et al., 2010), the forward direction (`subdivide_forward`, which holds for all $w : V \to \mathbb{N}$), the backward direction (`subdivide_backward`), the exact equivalence (`subdivide_yes_iff`), and both polynomial-time reductions (`polyTimeReducible_edgeToVertex_deg16`, `polyTimeReducible_edgeToVertex_diam8`) hold unconditionally.
