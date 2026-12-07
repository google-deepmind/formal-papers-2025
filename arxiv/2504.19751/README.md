# Formalization of `arXiv:2504.19751`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Relation Between Treewidth, Tree-Independence Number, and Tree-Chromatic Number of Graphs* by Alex Koutsoutis, Kilian Krause, Chun-Hung Liu, Mirza Redzic, and Torsten Ueckerdt (`arXiv:2504.19751`, 2026-01-18 source).

## Formalization Notes

The notes below record a minor boundary-index discrepancy observed while formalizing the 2026-01-18 `arXiv:2504.19751` source (`main.tex`). None of the main theorems, propositions, or corollaries of the paper are affected.

### 1. Boundary Case $k = 1$ in `\label{lemma:blowup-Burling}` (`main.tex:541-548`)

- **Source statement**: `\label{lemma:blowup-Burling}` (`main.tex:541-548`) states that for every positive integer $k$, there exists a graph $H_k$ satisfying:
  1. $\lvert V(H_k) \rvert = \frac{k+1}{2} \cdot 2^{2^{k-1}-1}$,
  2. $\alpha(H_k) \le \frac{2}{k+1}\lvert V(H_k) \rvert < \frac{4\lvert V(H_k) \rvert}{\log_2\log_2\lvert V(H_k) \rvert}$, and
  3. $\mathrm{tree}\text{-}\chi(H_k) = 2$.
- **Observation at $k = 1$**: Evaluating condition (1) at $k = 1$ gives $\lvert V(H_1) \rvert = \frac{1+1}{2} \cdot 2^{2^0 - 1} = 1$. Every simple graph on $1$ vertex has empty edge set ($G_1 = K_1$ is edgeless) and therefore satisfies $\mathrm{tree}\text{-}\chi(H_1) = 1 \ne 2$, contradicting condition (3); simultaneously, $\log_2 \log_2 \lvert V(H_1) \rvert = \log_2 0$ in condition (2) is undefined. Notice that the proof of `\label{theorem:negative-linear-a}` (`main.tex:588`) explicitly restricts to $k \ge 2$ (where $\lvert V(H_k) \rvert \ge 3$ and $E(G_k) \ne \emptyset$), so all downstream results hold as stated.
- **Formalization & counterexample**:
  - `Papers.arxiv_2504_19751.treeChromaticNum_eq_one_of_card_eq_one`, `Papers.arxiv_2504_19751.not_exists_graph_card_one_treeChromaticNum_two`, and `Papers.arxiv_2504_19751.not_forall_pos_exists_burlingBlowup_properties` (`Papers/arxiv_2504_19751/Counterexamples.lean`) formally verify under standard Lean axioms that no $1$-vertex simple graph has tree-chromatic number $2$, giving a counterexample to the $k = 1$ instance of `\label{lemma:blowup-Burling}`.
  - `Papers.arxiv_2504_19751.exists_burlingBlowup_properties` (`Papers/arxiv_2504_19751/Counterexamples.lean`) proves `\label{lemma:blowup-Burling}` for all $k \ge 2$ (together with $0 < \log_2 \log_2 \lvert V(H_k) \rvert$).

## Source & Attribution

- **Title**: *On the Relation Between Treewidth, Tree-Independence Number, and Tree-Chromatic Number of Graphs*
- **Author(s)**: Alex Koutsoutis, Kilian Krause, Chun-Hung Liu, Mirza Redzic, Torsten Ueckerdt
- **Copyright**: Copyright © 2026 Alex Koutsoutis, Kilian Krause, Chun-Hung Liu, Mirza Redzic, Torsten Ueckerdt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19751 (`arXiv:2504.19751v2`, 2026-01-18 revision); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every compiled definition, graph construction, lemma, proposition, theorem, and corollary in `main.tex` is formalized inside `namespace Papers.arxiv_2504_19751` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems:

- Graph invariants (`SimpleGraph.treewidth`, `SimpleGraph.treeIndepNum`, `SimpleGraph.treeChromaticNum`, and `SimpleGraph.treeTreewidth`) are stated on canonical `SimpleGraph` carriers in `PaperLib/Combinatorics/GraphMinor/Treewidth.lean`, `PaperLib/Combinatorics/GraphMinor/TreeIndependence.lean`, and `PaperLib/Combinatorics/GraphMinor/TreeParameters.lean`.
- Walczak's weight lemma on Burling graphs (`\label{lemma:Burling-frac}`, `main.tex:514-516`) is proved directly by induction under standard Lean axioms (`exists_weight_burlingGraph`).
- One minor boundary discrepancy at $k = 1$ in `\label{lemma:blowup-Burling}` (`main.tex:541-548`) is documented with compiling disproofs and repaired to $k \ge 2$ (the exact range used in `main.tex:588`); see `## Formalization Notes`.

## Module Overview

- `PaperLib/Combinatorics/GraphMinor/TreeParameters.lean`: Canonical definitions and foundational API for tree-chromatic number (`SimpleGraph.treeChromaticNum`) and tree-treewidth (`SimpleGraph.treeTreewidth`), together with `IndepSetFree`/`indepNum`/induced-subgraph bridges for the canonical tree-independence number (`SimpleGraph.treeIndepNum`) imported from `PaperLib/Combinatorics/GraphMinor/TreeIndependence.lean`.
- `Papers/arxiv_2504_19751/UpperBounds.lean`: Formulation of the Dallard–Milanič–Štorgel question (`DallardMilanicStorgelQuestion`), introductory upper bounds and perfect/chordal positive instances, the quadratic upper bound $\mathrm{tw}(G) + 1 \le \mathrm{tree}\text{-}\alpha(G)^2 \cdot \mathrm{tree}\text{-}\chi(G)$, and the linear tree-treewidth bound $\mathrm{tree}\text{-}\mathrm{tw}(G) + 1 \le \mathrm{tree}\text{-}\alpha(G) \cdot \mathrm{tree}\text{-}\chi(G)$ with chordal tightness.
- `Papers/arxiv_2504_19751/OneCompletionDefs.lean`: The 1-completion $C(H)$ (`oneCompletion`) on `V ⊕ Hᶜ.edgeSet`, degree-2 subdivision API, isomorphism invariance, and preservation of tree-chromatic number.
- `Papers/arxiv_2504_19751/OneCompletionBounds.lean`: Exact treewidth $\mathrm{tw}(C(H)) = \lvert V(H) \rvert - 1$, exact tree-independence number $\mathrm{tree}\text{-}\alpha(C(\overline{K_n})) = n - 1$, and two-sided bounds $\alpha(H) - 1 \le \mathrm{tree}\text{-}\alpha(C(H)) \le \alpha(H)$.
- `Papers/arxiv_2504_19751/BurlingGraphs.lean`: Recursive Burling sequence $(G_n, \mathcal{S}_n)$ (`burlingGraph`, `burlingStableSets`), 2-colorability of canonical star forests (`SimpleGraph.IsStarForest`, `isStarForest_colorable_two`), star-forest tree-decompositions, and Walczak's weight lemma.
- `Papers/arxiv_2504_19751/Counterexamples.lean`: Homomorphism monotonicity of tree-chromatic number, Burling blowup bounds on canonical vertex blowups (`SimpleGraph.blowup`), main superlinear negative theorems (`\label{theorem:negative-linear-a}`, Section 3 Corollary), discrete form, and negative resolution `not_dallardMilanicStorgelQuestion`.
- `Papers/arxiv_2504_19751.lean`: Top-level umbrella module re-exporting all modules of the formalization.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2504_19751` |
|:--- |:--- |
| Abstract discrete form (`main.tex:79`) | `exists_graph_treewidth_gt_treeIndepNum_mul_nat` |
| Question 1 (`\label{que:main-question}`, `main.tex:186-188`) | `DallardMilanicStorgelQuestion`, `not_dallardMilanicStorgelQuestion` |
| Intro bounds & positive instances (`main.tex:190-192`) | `treewidth_add_one_le_indepNum_mul_treeChromaticNum`, `treewidth_add_one_le_treeIndepNum_mul_chromaticNum`, `IsPerfect.treewidth_add_one_le_treeIndepNum_mul_treeChromaticNum` |
| Theorem 2 (`\label{theorem:negative-linear-a-intro}`, `main.tex:212-218`) | `exists_graph_treewidth_gt_mul_treex_of_monotone`, `exists_graph_treewidth_gt_mul_treex_of_monotoneOn` |
| Proposition 3 (`\label{prop:alpha2chi}`, `main.tex:224-227`) | `treewidth_add_one_le_treeIndepNum_sq_mul_treeChromaticNum`, `treewidth_le_treeIndepNum_sq_mul_treeChromaticNum_sub_one` |
| Proposition 4 (`\label{prop:treetw-intro}`, `main.tex:246-256`) | `treeTreewidth_add_one_le_treeIndepNum_mul_treeChromaticNum`, `IsChordal.treeTreewidth_add_one_eq_treeIndepNum_mul_treeChromaticNum` |
| Lemma 5 (`\label{lemma:completion-treex}`, `main.tex:320-322`) | `treeChromaticNum_oneCompletion_eq` |
| Lemma 6 (`\label{lemma:completion-tw}`, `main.tex:357-359`) | `treewidth_oneCompletion_eq_and_treeIndepNum_le` |
| Lemma 7 (`\label{lemma:subdivision-of-Kn-tree-alpha-lower-bound}`, `main.tex:399-401`) | `treeIndepNum_oneCompletion_bot_fin` |
| Lemma 8 (`\label{lemma:completion-treea}`, `main.tex:459-461`) | `indepNum_sub_one_le_treeIndepNum_oneCompletion` |
| Lemma 9 (`\label{lemma:Burling-treex}`, `main.tex:487-489`) | `exists_isTreeDecomposition_starForest_burlingGraph` |
| Lemma 10 (`\label{lemma:Burling-frac}`, `main.tex:514-516`) | `exists_weight_burlingGraph`, `exists_weight_burlingGraph_real` |
| Lemma 11 (`\label{lemma:homo-treex}`, `main.tex:522-525`) | `treeChromaticNum_le_of_hom` |
| Lemma 12 (`\label{lemma:blowup-Burling}`, `main.tex:541-548`) | `exists_burlingBlowup_properties` (`2 ≤ k`); see `## Formalization Notes` for `k = 1` |
| Theorem 13 (`\label{theorem:negative-linear-a}`, `main.tex:578-580`) | `exists_graph_treewidth_gt_mul_treex_littleO`, `exists_graph_treewidth_gt_mul_treex_littleO_logb` |
| Section 3 Corollary (`main.tex:608-610`) | `exists_graph_treewidth_gt_mul_treex_of_div_monotone`, `exists_graph_treewidth_gt_mul_treex_of_monotone_div` |
