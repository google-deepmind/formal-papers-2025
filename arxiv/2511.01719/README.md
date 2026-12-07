# Maximal Bipartite Graphs with a Unique Minimum Dominating Set (`arXiv:2511.01719v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Garrison Koch and Darren Narayan, *Maximal bipartite graphs with a unique minimum dominating set* (`arXiv:2511.01719v1`, submitted 2025-11-03).

## Source & Attribution

- **Title**: *Maximal bipartite graphs with a unique minimum dominating set*
- **Author(s)**: Garrison Koch, Darren Narayan
- **Copyright**: Copyright © 2025 Garrison Koch, Darren Narayan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.01719 (`arXiv:2511.01719v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, theorems, and corollaries proved in `arXiv:2511.01719v1` are formalized and proved in Lean 4 inside `namespace Papers.arxiv_2511_01719` on canonical `Mathlib` `SimpleGraph` and `PaperLib.Combinatorics.Domination.Unique` domination carriers:

- **Open main conjecture**: Conjecture 1 (`\label{conj:MAINEDGE}`, `BipartiteUniqueDominationConjecture`) is an open conjecture in the source preprint and is formalized as a `Prop` predicate together with universe-polymorphic transfer theorems (`BipartiteUniqueDominationConjecture.edgeSet_ncard_le`).
- **Proved results**: Every proved statement in the paper—including the $\gamma = 1$ star characterization, Theorem 2, Lemma 3, Theorem 4, Observation 5, Definition 6 and the $\gamma = 1$ / minimum-edge remarks, Corollary 7, the $(n = 10, \gamma = 3)$ extremal graph, Lemma 8 (`\label{lma:MinEdgesForest}`, both lower bound and $n \ge 3$ tightness), Definition 9, Statement 10, the $\gamma = 2$ upper bound theorem, Theorem 12 (`\label{thm:n=3g}` for $n = 3\gamma$), and Theorem 13 (`\label{thm:PerfectGraphAllG}` attaining Fischermann's bound)—is proved under standard Lean axioms.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2511_01719.BipartiteUniqueDominationConjecture` (Conjecture 1 `\label{conj:MAINEDGE}`, an open conjecture of the paper; no proved theorem depends on it).

## Module Map

| Source section / item | Lean module | Main declarations (`Papers.arxiv_2511_01719`) |
| :--- | :--- | :--- |
| Section 1 (`\label{conj:MAINEDGE}`, $\gamma = 1$ remark), Section 2, Section 2.1 (`\label{lma:SmallerPosInts}`, line 482 & 491 remarks), Section 2.2 | `Papers/arxiv_2511_01719/Bound.lean` | `oppositeParityPredCount`, `bipartiteCaseTwoCap`, `bipartiteExcess`, `bipartiteDomBound`, `bipartiteDomBound_two_eq`, `BipartiteUniqueDominationConjecture`, `isBipartite_dominationNumber_eq_one_characterization`, `extPrivateNeighbor_card_ge_two_of_uniqueMinDom`, `card_ge_three_mul_dominationNumber_of_uniqueMinDom`, `perfectDominatingSet_iff_minDom_and_sum_degree`, `perfectlyDominated_of_dominationNumber_eq_one`, `card_sub_dominationNumber_le_edgeSet_ncard` |
| Section 2.1 | `Papers/arxiv_2511_01719/BipartiteConstruction.lean` | `bipartiteExtremalGraph`, `bipartiteExtremalGraph_isUniqueMinDominatingSet`, `bipartiteExtremalGraph_ncard_edgeSet`, `exists_isBipartite_hasUniqueMinDominatingSet_bipartiteDomBound`, `exists_isPerfectlyDominated_isBipartite_hasUniqueMinDominatingSet_bipartiteDomBound`, `bipartiteExtremalTenThreeGraph` |
| Section 2.2 (`\label{sect:g=2}`, $\gamma = 2$ theorem) | `Papers/arxiv_2511_01719/GammaTwo.lean` | `three_le_card_supp_of_no_isolated_of_no_P2`, `nat_ceil_two_mul_card_div_three_le_edgeSet_ncard_of_no_isolated_of_no_P2`, `exists_no_isolated_no_P2_edgeSet_ncard_eq_ceil_two_mul_div_three`, `bipartiteComplement`, `edgeSet_ncard_le_bipartiteDomBound_two`, `edgeSet_ncard_le_closed_form_of_dominationNumber_eq_two` |
| Section 2.3 | `Papers/arxiv_2511_01719/OrderThreeGamma.lean` | `card_extPrivateNeighborFinset_eq_two_of_card_eq_three_mul`, `edgeSet_ncard_le_of_isBipartite_of_hasUniqueMinDominatingSet_of_card_eq_three_mul`, `edgeSet_ncard_le_bipartiteDomBound_of_card_eq_three_mul` |
| Section 2.4 | `Papers/arxiv_2511_01719/FischermannConstruction.lean` | `fischermannPerfectGraph`, `fischermannPerfectGraph_isPerfectDominatingSet`, `fischermannPerfectGraph_isUniqueMinDominatingSet`, `fischermannPerfectGraph_ncard_edgeSet`, `exists_isPerfectlyDominated_hasUniqueMinDominatingSet_fischermannBound` |
| Source discrepancies & non-vacuity checks | `Papers/arxiv_2511_01719/Errata.lean` | `not_bipartiteUniqueDominationConjecturePrinted`, `exists_bipartite_card_eq_three_mul_dominationNumber_gt_bound`, `nonvacuity_figure_ten_three` |
| Umbrella re-export | `Papers/arxiv_2511_01719.lean` | Re-exports all modules above |

Shared foundational definitions and results on exterior private neighborhood finsets (`SimpleGraph.extPrivateNeighborFinset`, built on `SimpleGraph.extPrivateNeighborSet` from `PaperLib/Combinatorics/Irredundance/Basic.lean`), unique minimum dominating sets (`SimpleGraph.IsUniqueMinDominatingSet`, `SimpleGraph.HasUniqueMinDominatingSet`), the Fischermann–Rautenbach–Volkmann private-neighbor and order bounds (`SimpleGraph.two_le_card_extPrivateNeighborFinset_of_isUniqueMinDominatingSet`, `SimpleGraph.three_mul_dominationNumber_le_card_of_hasUniqueMinDominatingSet`), perfect domination (`SimpleGraph.IsPerfectDominatingSet`, `SimpleGraph.IsPerfectlyDominated`), and Fischermann's bound (`SimpleGraph.fischermannBound`) reside in `PaperLib/Combinatorics/Domination/Unique.lean`.

## Formalization Notes

This document records two formalization notes regarding discrepancies in the compiled source `PaperDraft.tex` (`arXiv:2511.01719v1`). Both items are accompanied by compiling counterexamples and repaired statements in `Papers/arxiv_2511_01719/Errata.lean` and `Papers/arxiv_2511_01719/Bound.lean`.

### 1. Sign of $\lfloor \gamma / 2 \rfloor$ in the Formula for $\Phi(n, \gamma)$

- **Source location**: `PaperDraft.tex` (`arXiv:2511.01719v1`), Conjecture 1 (`\label{conj:MAINEDGE}`, line 147), Theorem 4 (`\label{thm:Constructions}`, line 182), and Corollary 7 (`\label{cor:PerfectDomConstruction}`, line 485).
- **Discrepancy**: In the displayed formulas for $m(n, \gamma)$, the third term is $\min\bigl\{n - 3\gamma,\, 2\lceil \gamma / 2 \rceil - \lfloor \gamma / 2 \rfloor + 1\bigr\}(2\lceil \gamma / 2 \rceil + 1)$, and in the proof of Theorem 4 (lines 314, 380, 388, and 465) the threshold separating Case 2 and Case 3 is accordingly $3\gamma + 2\lceil \gamma / 2 \rceil - \lfloor \gamma / 2 \rfloor + 1$, so the number of vertices in $R$ is
  \[
    \Phi(n, \gamma)
    = \max\bigl(0,\, n - (3\gamma + 2\lceil \gamma / 2 \rceil - \lfloor \gamma / 2 \rfloor + 1)\bigr)
    = \max\bigl(0,\, n - 3\gamma - 2\lceil \gamma / 2 \rceil + \lfloor \gamma / 2 \rfloor - 1\bigr).
  \]
  However, lines 147, 182, and 485 print $\Phi_{\mathrm{printed}}(n, \gamma) = \max\bigl(0,\, n - 3\gamma - 2\lceil \gamma / 2 \rceil - \lfloor \gamma / 2 \rfloor + 1\bigr)$ with the opposite sign on $\lfloor \gamma / 2 \rfloor - 1$. The two expressions agree for $\gamma \in \{2, 3\}$ (where $\lfloor \gamma / 2 \rfloor = 1$), but differ by $2(\lfloor \gamma / 2 \rfloor - 1)$ for $\gamma \ge 4$.
- **Counterexample & repair**: At $(n, \gamma) = (16, 4)$, $\Phi_{\mathrm{printed}}(16, 4) = 0$ gives $m_{\mathrm{printed}}(16, 4) = 31$, whereas the bipartite extremal graph `bipartiteExtremalGraph 16 4` (transferred to `Fin 16`) satisfies all hypotheses of Conjecture 1 and has $m(16, 4) = 37 > 31$ edges (`Papers.arxiv_2511_01719.not_bipartiteUniqueDominationConjecturePrinted` in `Papers/arxiv_2511_01719/Errata.lean`). `Papers.arxiv_2511_01719.bipartiteExcess` and `Papers.arxiv_2511_01719.bipartiteDomBound` use the repaired formula matching the proof of Theorem 4, while `bipartiteExcessPrinted` and `bipartiteDomBoundPrinted` preserve the printed expression for comparison.

### 2. Omitted No-Isolated-Vertices Hypothesis in the $n = 3\gamma$ Bound

- **Source location**: `PaperDraft.tex` (`arXiv:2511.01719v1`), Theorem 12 (`\label{thm:n=3g}`, lines 680–682).
- **Discrepancy**: Unlike Conjecture 1, Theorem 2, Theorem 4, Definition 6, Corollary 7, Lemma 8, the $\gamma = 2$ theorem (line 583), and Theorem 13, the statement of Theorem 12 omits the hypothesis that $G$ has no isolated vertices, even though its proof (line 726) invokes Theorem 2, which requires no isolated vertices. Without excluding isolated vertices, the bound $s(G) \le 2\gamma + 2\lceil \gamma / 2 \rceil \lfloor \gamma / 2 \rfloor$ does not hold.
- **Counterexample & repair**: For $(n, \gamma) = (9, 3)$, the disjoint union $G = K_1 \sqcup B_{8,2}$ is a bipartite graph on $9 = 3 \cdot 3$ vertices with domination number $\gamma(G) = 1 + 2 = 3$ and a unique minimum dominating set, yet has $12$ edges, strictly exceeding $m(9, 3) = 2(3) + 2(2)(1) = 10$ (`Papers.arxiv_2511_01719.exists_bipartite_card_eq_three_mul_dominationNumber_gt_bound` in `Papers/arxiv_2511_01719/Errata.lean`). Theorem 12 is formalized with the explicit hypothesis `(hnoiso : ∀ v, ∃ u, G.Adj v u)` in `Papers.arxiv_2511_01719.edgeSet_ncard_le_of_isBipartite_of_hasUniqueMinDominatingSet_of_card_eq_three_mul` (`Papers/arxiv_2511_01719/OrderThreeGamma.lean`).
