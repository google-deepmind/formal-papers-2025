# Paired Domination in Graphs with Minimum Degree Four (`arxiv-2505.01815`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Csilla Bujtás and Michael A. Henning, *Paired domination in graphs with minimum degree four*, Discrete Mathematics (2026), `arXiv:2505.01815v1`, DOI: https://doi.org/10.1016/j.disc.2025.114923.

## Source & Attribution

- **Title**: *Paired domination in graphs with minimum degree four*
- **Author(s)**: Csilla Bujtás, Michael A. Henning
- **Copyright**: Copyright © 2026 Csilla Bujtás, Michael A. Henning (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.01815v1 (`arXiv:2505.01815v1`); DOI: https://doi.org/10.1016/j.disc.2025.114923; Discrete Mathematics (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

A subset $S \subseteq V(G)$ of a simple graph $G$ is a **paired dominating set** (PD-set) if $S$ is a dominating set of $G$ and the induced subgraph $G[S]$ admits a perfect matching. Its minimum cardinality is the **paired domination number** $\gamma_{\mathrm{pr}}(G)$. This formalization establishes all definitions, structural reductions, potential-function claims, main bounds, extremal witness constructions, and open conjectures in the source paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Main Upper Bound (Theorem 1)**: For every finite simple graph $G$ of order $n = |V|$ with minimum degree $\delta(G) \ge 4$,
   $$\gamma_{\mathrm{pr}}(G) \le \frac{10}{17} n < 0.5883 n$$
   (`Papers.arxiv_2505_01815.pairedDominationNumber_le_ten_seventeenth_and_lt_of_four_le_minDegree`, `Papers.arxiv_2505_01815.seventeen_mul_pairedDominationNumber_le_ten_mul_card`, `Papers.arxiv_2505_01815.exists_isPairedDominatingSet_card_le_of_four_le_minDegree`).
2. **Extremal $4$-Regular Graph $H_8$ and Constant $c_{\mathrm{pdom}, 4}$ (Figure 1, Corollary 1)**: The $8$-vertex connected $4$-regular non-bipartite graph $H_8$ (`Papers.arxiv_2505_01815.bujtasHenningH8`) has every edge in a triangle, satisfies $\gamma_{\mathrm{pr}}(H_8) = 4 = \frac{1}{2}|V(H_8)|$, belongs to $\mathcal{G}_4$, and together with Theorem 1 yields
   $$\frac{1}{2} \le c_{\mathrm{pdom}, 4} \le \frac{10}{17} = \frac{1}{2} + \frac{3}{34}$$
   (`Papers.arxiv_2505_01815.one_half_le_pairedDominationConst_four_and_le_ten_seventeenth`).
3. **Colored-Graph Potential Method (Definition 1, Fact 1, Claims 1–12)**: Formalization of the colored graph $G_D$, the amber–beige–cyan partition $(A, B, C)$, the vertex-weight potential $\mathrm{w}(G_D) = 45|A| + 33|B_{\ge 4}| + 31|B_3| + 29|B_2| + 27|B_1|$, $D$-desirable augmenting sets ($\xi(S) \ge 76.5|S|$), all twelve structural claims (Claims 1–12), Fact 1 (`Papers.arxiv_2505_01815.exists_isDesirableSet_of_pdGraphWeight_pos`), and iterative greedy augmentation from $D_0 = \emptyset$.

## Module Structure

### Shared Paired-Domination Foundations (`PaperLib`)

- `PaperLib/Combinatorics/Domination/Paired.lean`:
  - `SimpleGraph.IsPairedDominatingSet`, `SimpleGraph.epairedDominationNumber`, `SimpleGraph.pairedDominationNumber`, `SimpleGraph.even_pairedDominationNumber`, `SimpleGraph.pairedDominationNumber_anti`.
  - Disjoint-union and connected-component additivity (`SimpleGraph.pairedDominationNumber_sum`, `SimpleGraph.pairedDominationNumber_eq_sum_connectedComponents`) and sequential edge-deletion reduction (`SimpleGraph.exists_le_minDegree_eq_and_isIndepSet_highDegree`).
  - Benchmark class $\mathcal{G}_k$ (`SimpleGraph.IsInPairedDomClass`, `SimpleGraph.isInPairedDomClass_one_iff`, `SimpleGraph.isInPairedDomClass_iff_of_two_le`) and asymptotic constant $c_{\mathrm{pdom}, k}$ (`SimpleGraph.pairedDominationConst`, Problem 1).
  - Canonical open conjecture predicates (`SimpleGraph.PairedDomMinDegreeFourConjecture`, `SimpleGraph.BipartiteFourRegularPairedDomConjecture`) and benchmark witnesses ($K_{4,4}$ and the Petersen graph $\gamma_{\mathrm{pr}}(P) = 6$).

### Paper Modules (`Papers/arxiv_2505_01815`, `namespace Papers.arxiv_2505_01815`)

- `Papers/arxiv_2505_01815.lean`: Umbrella module re-exporting all submodules below.
- `Papers/arxiv_2505_01815/ExtremalH8.lean`: $8$-vertex $4$-regular graph $H_8$ (Figure 1), $\gamma_{\mathrm{pr}}(H_8) = 4$, and lower bound $\frac{1}{2} \le c_{\mathrm{pdom}, 4}$.
- `Papers/arxiv_2505_01815/ColoredGraph.lean`: Boundary characterizations $\partial_G(S) = N_G[S] \setminus S$, set-degree $\deg_X(x)$, colored graph $G_S$ (Definition 1), $(A, B, C)$ partition, amber graph $G[A]$, $\Delta_A(A)$, $\Delta_A(B)$, boundaries $X, Y$, and beige strata $B_1, B_2, B_3, B_{\ge 4}$.
- `Papers/arxiv_2505_01815/DesirableSet.lean`: Table 3 vertex/graph weights, PD-set equivalence $\mathrm{w}(G_D) = 0$, weight decrease $\xi(S)$, $D$-desirable sets, and Table 4 / Table 5 weight-drop bounds.
- `Papers/arxiv_2505_01815/DegreeClaims.lean`: Claims 1–5 ($\Delta_A(A) \le 4, 3, 2$ and $\Delta_A(B) \le 4, 3$).
- `Papers/arxiv_2505_01815/ColoredComponents.lean`: Path/cycle coordinate extractors on $G[A]$, $P_1$/$P_2$ component dichotomy, active colored graph $G_D[A \cup B]$, Type-1/Type-2 component dichotomy, and alternating even cycle extraction.
- `Papers/arxiv_2505_01815/ComponentClaims.lean`: Claims 6–10 (no $P_k$ for $k \ge 3$, no $C_k$ for $k \ge 3$, $\Delta_A(B) \le 2$, no $P_1$–$P_2$ beige bridge, $B_1 = \emptyset$, and $B = B_2$).
- `Papers/arxiv_2505_01815/TypeClaims.lean`: Claims 11–12 (elimination of Type-1 and Type-2 components) and greedy $D$-desirable-set augmentation.
- `Papers/arxiv_2505_01815/MainTheorem.lean`: Fact 1, Theorem 1, Corollary 1, conditional conjecture bridges, and intended-domain non-vacuity checks on $H_8$ and $K_{4,4}$.

## Conditional Hypotheses

Conjecture 1 ($\gamma_{\mathrm{pr}}(G) \le \frac{4}{7} n$ for $\delta(G) \ge 4$) and Conjecture 2 ($\gamma_{\mathrm{pr}}(G) \le \frac{1}{2} n$ for bipartite $4$-regular graphs) are open problems posed in Section 5 of the source paper. They are formalized as `Prop` definitions (`SimpleGraph.PairedDomMinDegreeFourConjecture` and `SimpleGraph.BipartiteFourRegularPairedDomConjecture` in `PaperLib.Combinatorics.Domination.Paired`) — never asserted as axioms — and passed as explicit `(h : ...)` binders on conditional consequence lemmas (`Papers.arxiv_2505_01815.one_half_le_and_le_four_seventh_of_conjecture`, `Papers.arxiv_2505_01815.pairedDomFourSeventhFor_of_bipartite_conjecture`).
