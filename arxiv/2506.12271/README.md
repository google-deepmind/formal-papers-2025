# Oriented hypergraphs and generalizing the Harary-Sachs theorem to integer matrices (`arXiv:2506.12271v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Oriented hypergraphs and generalizing the Harary-Sachs theorem to integer matrices* (`OHMonic.tex`, `arXiv:2506.12271v1`, revised 2025-08-26).

## Source & Attribution

- **Title**: *Oriented hypergraphs and generalizing the Harary-Sachs theorem to integer matrices*
- **Author(s)**: Blake Dvarishkis, Josephine Reynes, Lucas J. Rusnak
- **Copyright**: Copyright © 2025 Blake Dvarishkis, Josephine Reynes, Lucas J. Rusnak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12271v1 (`arXiv:2506.12271v1`, revised 2025-08-26); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, lemmas, propositions, theorems, and examples compiled from `OHMonic.tex` are formalized and proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- No external `megatheorem` axioms or conjecture hypotheses are used.
- Two statement-level discrepancies identified during formalization (off-diagonal reduced contributor dual signs in Lemma 1.4, Section 3.1, label `l:samesign`, and sign squaring in the literal extended monomial $m_c m_{c^*}$ before Theorem 2.3, Section 3.2, label `t:extpolysum`) are documented with explicit counterexamples on $K_2$ and repaired sharp versions in [Formalization Notes](#formalization-notes) below.

## Formalization Notes

All claims in `OHMonic.tex` (`arXiv:2506.12271v1`, revised 2025-08-26) outside the two statement-level discrepancies below hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Off-diagonal reduced contributor-dual signs (Section 3.1, Lemma 1.4, label `l:samesign`)

- **Compiled statement** (`OHMonic.tex`, lines 489–495, `arXiv:2506.12271v1`): Lemma 1.4 (label `l:samesign`) states that for any oriented hypergraph $G$, its dual $G^*$, and reduced contributors $c$ and $c^*$ that form a contributor-dual pair, $\mathrm{csgn}(c) = \mathrm{csgn}(c^*)$.
- **Discrepancy**: The contributor sign $\mathrm{csgn}(c) = (-1)^{\mathrm{ec}(\check{c}) + \mathrm{nc}(c) + \mathrm{bs}(c)}$ counts even cycles in the *unreduced* extension $\check{c}$. Although dual pairs share identical active step-sign products and active permutation signs, the removed row/column permutations in off-diagonal minor specifications $S$ and $T$ can have opposite parities. The exact identity (`Papers.arxiv_2506_12271.IsContributorDual.csgn_dual_eq` in [ContributorDuality.lean](Papers/arxiv_2506_12271/ContributorDuality.lean)) is
  $$\mathrm{csgn}(c^*) = \mathrm{sgn}(\pi_S)\,\mathrm{sgn}(\pi_T)\,\mathrm{csgn}(c),$$
  where $\pi_S$ and $\pi_T$ are the permutations induced by the removed pairs of $S$ and $T$ (which exist whenever $S$ and $T$ satisfy $\mathrm{col}(S) = \mathrm{row}(S)$ and $\mathrm{col}(T) = \mathrm{row}(T)$, as forced by contributor duality).
- **Verified counterexample**: On the single-edge 2-vertex graph $K_2$ (`Papers.arxiv_2506_12271.k2Graph` on `Fin 2` vertices and `Fin 1` edge), taking the off-diagonal minor specification `S = [(0, 1), (1, 0)]` and diagonal `T = [(0, 0)]` produces empty-active reduced contributors `c` and `cDual` satisfying `IsContributorDual c cDual`, with `c.csgn = -1` and `cDual.csgn = 1` (`Papers.arxiv_2506_12271.counterexample_samesign_offDiag` in [ContributorDuality.lean](Papers/arxiv_2506_12271/ContributorDuality.lean)).
- **Repaired scope**: Whenever both $S$ and $T$ are diagonal minor specifications (in particular for all diagonally reduced contributors $c \in \hat{\mathfrak{D}}_G$), $\pi_S = \mathrm{id}$ and $\pi_T = \mathrm{id}$, giving $\mathrm{csgn}(c^*) = \mathrm{csgn}(c)$ unconditionally (`Papers.arxiv_2506_12271.IsContributorDual.csgn_eq_of_diag` and `Papers.arxiv_2506_12271.DiagReducedContributor.csgn_dual` in [ContributorDuality.lean](Papers/arxiv_2506_12271/ContributorDuality.lean)), which suffices for every result in Sections 3.2 and 3.3.

### 2. Sign squaring in the extended monomial product $m_c m_{c^*}$ (Section 3.2, lines 531–557)

- **Compiled statement** (`OHMonic.tex`, line 531, `arXiv:2506.12271v1`): Defines the extended monomial of a diagonally reduced contributor $c \in \hat{\mathfrak{D}}_G$ as the literal product $m_c m_{c^*}$ (writing $x_{v_2 v_2} x_{e_1 e_1} x_{e_5 e_5}$ for the leftmost pair of Figure 10, omitting its $-1$ sign). In Theorem 2.3 (label `t:extpolysum`, line 551), the sum is written with a single sign factor ($\mathrm{sgn}(c)$ as shorthand for $\mathrm{csgn}(c)$).
- **Discrepancy**: Since $m_c = \mathrm{csgn}(c)\prod_{v \in \overline{V}(c)} x_{vv}$ and $m_{c^*} = \mathrm{csgn}(c^*)\prod_{e \in \overline{E}(c)} x_{ee}$ with $\mathrm{csgn}(c) = \mathrm{csgn}(c^*) \in \{\pm 1\}$ (by `DiagReducedContributor.csgn_dual`), the literal product $m_c m_{c^*}$ squares the sign to $+1$:
  $$m_c m_{c^*} = \prod_{v \in \overline{V}(c)} x_{vv} \prod_{e \in \overline{E}(c)} x_{ee}$$
  (`Papers.arxiv_2506_12271.DiagReducedContributor.literalExtendedMonomial_eq_unsigned` in [ClassicalDuality.lean](Papers/arxiv_2506_12271/ClassicalDuality.lean)). Summing $m_c m_{c^*}$ does not match Theorem 2.3 (label `t:extpolysum`) and does not recover $\chi(\mathbf{L}_G, \mathbf{x}_V)$ upon specializing $x_{ee} \mapsto 1$.
- **Verified counterexample**: On $K_2$ (`Papers.arxiv_2506_12271.k2Graph`), specializing `x_{ee} ↦ 1` in the sum of literal products `literalExtendedCharPoly k2Graph` evaluates at $x_{vv} = 1$ to the positive count `Fintype.card (DiagReducedContributor k2Graph)` rather than `k2Graph.laplacian.charpoly.eval 1 = -1` (`Papers.arxiv_2506_12271.counterexample_literal_extendedPoly` in [ClassicalDuality.lean](Papers/arxiv_2506_12271/ClassicalDuality.lean)).
- **Repaired definition**: Defining the signed extended monomial `Papers.arxiv_2506_12271.DiagReducedContributor.extendedMonomial` as $\mathrm{csgn}(c)\prod_{v \in \overline{V}(c)} x_{vv} \prod_{e \in \overline{E}(c)} x_{ee}$ restores Lemma 2.1 (label `l:samemonomial`), Proposition 2.2 (label `p:equalextpoly`), Theorem 2.3 (label `t:extpolysum`), and Theorem 2.6 (label `t:equal`) (`DiagReducedContributor.rename_extendedMonomial_dual`, `extendedCharPoly_rename_dual`, `extendedCharPoly_eval_edge_one`, `charpoly_laplacian_dual_combinatorial` in [ClassicalDuality.lean](Papers/arxiv_2506_12271/ClassicalDuality.lean)), as well as the signed flow computation on Figure 10 (`g1_flow_diagram_example` in [ExamplesG1.lean](Papers/arxiv_2506_12271/ExamplesG1.lean)).

## Formalization Map

### Shared Library Prerequisite (`PaperLib`)

- `PaperLib.Combinatorics.Hypergraph.Oriented.SignedIncidence` ([SignedIncidence.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/Oriented/SignedIncidence.lean)): paper-independent signed-incidence oriented hypergraphs `SignedIncidenceHypergraph V E I`, incidence duality `dual`, vertex degrees and hyperedge sizes, bidirectedness and incidence-simplicity, the bidirected mate involution `otherInc`, $\overrightarrow{P}_1$-maps (`P1Map`), `DirectedPath`, `DirectedCircle`, walk signs `asgn`, integer incidence/degree/adjacency/Laplacian matrices, algebraic dual isospectrality `charpoly_laplacian_dual`, canonical integer matrix realization `ofIntMatrix`, and the embedding into `IncidenceWeightedHypergraph`.

### Paper Modules (`Papers.arxiv_2506_12271`)

- [Papers/arxiv_2506_12271.lean](Papers/arxiv_2506_12271/): umbrella module re-exporting all nine paper modules below.
- [Contributors.lean](Papers/arxiv_2506_12271/Contributors.lean): `Contributor`, `MinorSpec`, `RestrictedContributor`, `ReducedContributor`, zero-loading `zeroLoading` ($G^0$), `ZeroLoadedReduced`, `nonzeroReducedEquiv`, and tail/head/edge-monic predicates.
- [TotalMinorPoly.lean](Papers/arxiv_2506_12271/TotalMinorPoly.lean): `evenCycleCount`, component decompositions (`ComponentKey`), `csgn`, and the first Total-Minor Polynomial Theorem (`totalMinorPoly_eq_sum_reducedContributors`, `totalMinorPoly_eq_sum_zeroLoaded`).
- [Equivalence.lean](Papers/arxiv_2506_12271/Equivalence.lean): unique all-backstep representatives, reversal duality (`tailQuotEquivHeadQuot`), Boolean lattice isomorphism for weakly bidirected graphs (`tailClassBooleanAlgebra`), $k$-arborescences via `UnpackedForest` and `Quiver.Arborescence`, and the single-edge Stirling counting lemma (`card_contributor_singleEdgeHypergraph_filter_cycleCount`).
- [EdgeMonic.lean](Papers/arxiv_2506_12271/EdgeMonic.lean): equivalence-class invariance of edge-monicness (`forall_isEdgeMonic_tailClass_iff`, `forall_isEdgeMonic_headClass_iff`), sign-reversing swap cancellation on non-edge-monic classes, and the edge-monic Total-Minor Polynomial Theorem (`totalMinorPoly_eq_sum_edgeMonic`, `totalMinorPoly_eq_sum_zeroLoaded_edgeMonic`).
- [ContributorDuality.lean](Papers/arxiv_2506_12271/ContributorDuality.lean): `IsContributorDual`, circle-edge-monic characterization (`IsCircleEdgeMonic`, `hasContributorDual_iff_isCircleEdgeMonic`), diagonally reduced contributors `DiagReducedContributor`, exact sign-transformation identity (`IsContributorDual.csgn_dual_eq`), diagonal sign equality (`DiagReducedContributor.csgn_dual`), and the off-diagonal $K_2$ counterexample (`counterexample_samesign_offDiag`).
- [ClassicalDuality.lean](Papers/arxiv_2506_12271/ClassicalDuality.lean): `diagCharPoly`, signed extended monomials `DiagReducedContributor.extendedMonomial`, `extendedCharPoly`, $K_2$ counterexample for the unsigned product $m_c m_{c^*}$ (`counterexample_literal_extendedPoly`), degree identities, and the combinatorial proof of Laplacian nonzero isospectrality (`charpoly_laplacian_dual_combinatorial`).
- [Examples.lean](Papers/arxiv_2506_12271/Examples.lean): running hypergraphs $G_1$ and $G_2$, incidence/Laplacian matrices, characteristic polynomials (`eq:1`–`eq:4`, 29-term total-minor polynomial of $G_2$), and contributor/dual examples (`fig:Conts`, `fig:contdual`).
- [ExamplesG1.lean](Papers/arxiv_2506_12271/ExamplesG1.lean): all $12$ edge-monic $(v_2, v_2)$-reduced contributors of $G_1$ (`fig:v2v2l`), spanning-tree duals (`fig:duals1`), the `extExtMonomial` flow diagram (`fig:flowofcont`), and the three $G_1$ tail-equivalence classes (`fig:tec2`).
- [ExamplesG2.lean](Papers/arxiv_2506_12271/ExamplesG2.lean): the $12$ tail-equivalence classes and three edge-monic classes of $G_2$ (`fig:tec3`), and the three Section 2.3 minor-coefficient examples (`fig:TMP1`–`fig:TMP3`).
