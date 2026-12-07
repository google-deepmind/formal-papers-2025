# Packing Dijoins in Weighted Chordal Digraphs (`arXiv:2501.10918v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Min–Max Relation on Dicuts and Dijoins in Weighted Chordal Digraphs* (arXiv preprint title: *Packing Dijoins in Weighted Chordal Digraphs*)
- **Author(s)**: Gérard Cornuéjols, Siyue Liu, R. Ravi
- **Copyright**: Copyright © 2026 Gérard Cornuéjols, Siyue Liu, R. Ravi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10918v2 (`arXiv:2501.10918v2`); DOI: https://doi.org/10.1002/jgt.70076; *Journal of Graph Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes the main min–max theorem and constructive dijoin-packing algorithm of Cornuéjols, Liu, and Ravi (`arXiv:2501.10918v2`): in any finite digraph $D = (V, A)$ whose underlying undirected graph is chordal and whose arcs carry nonnegative integer weights $w : A \to \mathbb{N}$, the minimum weight $\tau$ of a directed cut equals the maximum size of a packing of dijoins (**Theorem 1**).

- **Scope**: Formalizes all numbered theorems, lemmas, algorithms, and conjectures of the paper (`Conjecture 1`, `Theorem 1`, `Lemma 2`, `Lemma 3`, `Theorem 4`, `Theorem 5`, `Algorithm 1`, `Algorithm 2`, `Lemma 6`), together with Woodall's unweighted specialization ($w \equiv 1$) and the Section 4 structural reductions (zero-weight transitive closure invariance and the reduction of $5$-chordal instances to $4$-chordal instances on transitively closed acyclic digraphs). Asymptotic RAM runtime bounds ($O(m^2 + n)$) are mathematical complexity commentary rather than formal theorem statements and are not formalized.
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero custom axioms. Open conjectures (`EdmondsGilesConjecture`, `WoodallConjecture`, `FiveChordalEdmondsGilesConjecture`) are defined as `Prop` predicates rather than axioms.

## Section-to-Module Mapping

| Source Section / Item | Lean Module & Key Declarations |
|:--- |:--- |
| Section 1 — Conjecture 1, Woodall's conjecture | `Papers/arxiv_2501_10918/MainTheorems.lean` (`edmondsGilesConjecture_iff`, `woodallConjecture_iff`), `PaperLib/Combinatorics/Digraph/Dicut.lean` (`EdmondsGilesConjecture`, `WoodallConjecture`) |
| Section 1 — Theorem 1 | `Papers/arxiv_2501_10918/MainTheorems.lean` (`edmondsGilesProperty_of_isAcyclic_of_isChordal`, `edmondsGilesProperty_of_isChordal`, `woodallProperty_of_isChordal`) |
| Section 1 — Lemma 2 (Dirac's simplicial elimination) | `Papers/arxiv_2501_10918/MainTheorems.lean` (`exists_isSimplicial_of_isChordal`, `isChordal_deleteVertex_of_isChordal`) |
| Section 2 — SCC condensation reduction to acyclic digraphs | `PaperLib/Combinatorics/Digraph/Dicut.lean` (`condensation_hasEdmondsGilesProperty_iff`), `PaperLib/Combinatorics/SimpleGraph/KChordal.lean` (`Digraph.isChordal_condensation_of_isChordal`) |
| Section 2.1 — Tournament order on $N(v)$ & Lemma 3 | `Papers/arxiv_2501_10918/SimplicialOrder.lean` (`nbhdOrder`, `splitIndex`, `isDicutOf_deleteVertex_lift`) |
| Section 2.2 — Weight transfer $(u', M, w')$ & Theorem 4 | `Papers/arxiv_2501_10918/WeightTransfer.lean` (`transferredIncWeight`, `matchingMult`, `transferWeight`, `le_minDicutWeight_transferWeight`) |
| Section 2.3 — Mapping dijoins back & Theorem 5 | `Papers/arxiv_2501_10918/MappingBackCase2.lean`, `Papers/arxiv_2501_10918/MappingBack.lean` (`exists_isCompactDijoinPacking_of_transferWeight`, `exists_isDijoinPacking_of_transferWeight`) |
| Section 3 — Algorithm 1, Algorithm 2, & Lemma 6 | `Papers/arxiv_2501_10918/GreedyPacking.lean` (`mappingBack`), `Papers/arxiv_2501_10918/PackingAlgorithm.lean` (`packingDijoins`, `packingDijoins_isCompactDijoinPacking`, `packingDijoins_support_card_le_of_connected`, `packingDijoins_support_card_le`) |
| Section 4 — Transitive closure invariance & $5$-chordal conjecture | `Papers/arxiv_2501_10918/MainTheorems.lean` (`hasEdmondsGilesProperty_transitiveClosure_iff`, `isKChordal_five_iff_four_of_isTransitive_isAcyclic`, `fiveChordalEdmondsGilesConjecture_iff`), `PaperLib/Combinatorics/SimpleGraph/KChordal.lean` (`FiveChordalEdmondsGilesConjecture`) |
| Umbrella export | `Papers/arxiv_2501_10918.lean` |

## Formalization Notes

- **Connectedness hypothesis for the $m - n + 2$ support bound (Lemma 6)**: In Section 3, Lemma 6 states that the support of the dijoin packing constructed by Algorithm 1 has cardinality at most $m - n + 2$ (where $n = |V|$ and $m = |A|$) without explicitly assuming that the underlying undirected graph is connected. On disconnected digraphs this bound can fail—for example, a digraph consisting of two vertex-disjoint arcs has $n = 4$ and $m = 2$, giving $m - n + 2 = 0 < 1 = |\mathcal{J}|$. In `Papers/arxiv_2501_10918/PackingAlgorithm.lean`, we provide two theorems:
  - `packingDijoins_support_card_le_of_connected` adds the hypothesis `D.toSimpleGraphInclusive.Connected` and proves the paper's bound $|\mathcal{J}| + |V| \le |A| + 2$ (equivalently $|\mathcal{J}| \le m - n + 2$).
  - `packingDijoins_support_card_le` requires no connectedness assumption and establishes the unconditional bound $|\mathcal{J}| \le m + 1$.
  The main min–max theorem (`edmondsGilesProperty_of_isChordal`) holds unconditionally for all finite chordal digraphs, whether connected or disconnected.
- **Nonemptiness hypothesis for Dirac's simplicial vertex lemma (Lemma 2)**: In `Papers/arxiv_2501_10918/MainTheorems.lean`, `exists_isSimplicial_of_isChordal` makes explicit the standard implicit convention `[Finite V] [Nonempty V]`, since an empty graph has no vertices and hence no simplicial vertex.
