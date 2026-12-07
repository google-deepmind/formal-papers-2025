# Asymptotic structure. II. Path-width and additive quasi-isometry

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Asymptotic structure. II. Path-width and additive quasi-isometry*
- **Author(s)**: Tung Nguyen, Alex Scott, Paul Seymour
- **Copyright**: Copyright © 2025 Tung Nguyen, Alex Scott, Paul Seymour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.09031 (`arXiv:2509.09031v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes Tung Nguyen, Alex Scott, and Paul Seymour, *Asymptotic structure. II. Path-width and additive quasi-isometry* (`arXiv:2509.09031v3`, `as2.tex`), proving every theorem in the paper under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external theorem axioms.

The central theorem (`2.1` / `weightedline`) shows that for all $L, C, k \in \mathbb{N}$ there exist $C', W \in \mathbb{N}$ such that whenever $\phi : V(G) \to V(H)$ is an $(L, C)$-quasi-isometry into a (finite or infinite) graph $H$ of line-width at most $k$, there is an edge-weighting $w : E(H) \to \mathbb{N}$ of size at most $W$ making the same map $\phi$ a $(1, C')$-quasi-isometry from $G$ to $(H, w)$. From this we deduce the weighted line-width theorem (`1.7`), the weighted path-width theorem (`1.4`), and the unweighted subdivision-contraction path-width theorem (`1.3`), as well as the tree additive quasi-isometry theorem (`1.1`, Chepoi–Dragan–Newman–Rabinovich–Vaxès / Kerr) via the sphere-cluster tree construction.

The two open conjectures (`1.2` and `1.6`) and the cited preprint theorem of Davies, Hatzel, and Hickingbotham (`1.5`, `arXiv:2503.07448`) are formalized as named `Prop` predicates in `PaperLib.Combinatorics.WeightedGraph.QuasiIsometry`; Theorem `weightedlinewidth_requires_hypothesis` derives the necessity of the bounded line-width/path-width hypothesis explicitly from `(hdavies : DaviesHatzelHickingbothamHypothesis)`.

Several minor discrepancies found in `arXiv:2509.09031v3` (in intermediate statements `2.2`, `2.3`, `2.4`, `4.3`, `5.1`, the Section 6 motivating example, and two proof steps in `3.1` and `6.4`) are formally refuted by counterexamples and proved in repaired form; all downstream main theorems (`1.1`, `1.3`, `1.4`, `1.7`, `2.1`) hold unconditionally as stated. See `## Formalization Notes` below. Note also that `6.5` (`tidyneargeo`) and `6.6` (`addgeo`) inherit the standing connectedness hypothesis $H$ connected introduced in Section 5 (`as2.tex:920, 974`); `not_tidyneargeo_disconnected` confirms connectedness cannot be omitted.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `SimpleGraph.DaviesHatzelHickingbothamHypothesis` (`PaperLib.Combinatorics.WeightedGraph.QuasiIsometry`, passed as an explicit hypothesis to `Papers.arxiv_2509_09031.weightedlinewidth_requires_hypothesis`), and open conjectures `SimpleGraph.SubdivisionContractionQuasiIsometryConjecture` (`wildconj_statement_iff`) and `SimpleGraph.TreewidthTwoQuasiIsometryConjecture` (`tw2conj_statement_iff`).

## Reusable Library Modules (`PaperLib`)

Paper-independent carriers and textbook results are developed in:

- `PaperLib.Combinatorics.StructuralDecomposition.Linewidth` & `PaperLib.Combinatorics.StructuralDecomposition.IntPathwidth`: line-decompositions (`SimpleGraph.IsLineDecomposition`), nowhere-null and width-bounded decompositions, line-width (`SimpleGraph.HasLinewidthLe`), integer-indexed path-width (`SimpleGraph.HasIntPathwidthLe`), equivalence with finite `HasPathwidthLe` on finite graphs, and bag-deletion width drop.
- `PaperLib.Combinatorics.WeightedGraph.QuasiIsometry`: natural-number and real graph quasi-isometries (`IsNatGraphQuasiIsometry`, `IsGraphQuasiIsometry`), weighted graph distances (`edistWeight`, `realPathEdist`) and weighted quasi-isometries (`IsWeightedGraphQuasiIsometry`, `IsRealWeightedGraphQuasiIsometry`), edge subdivisions and contractions (`IsSubdivisionContraction`) with the bounded-weight-to-subdivision-contraction bridge, and canonical `Prop` definitions for `SubdivisionContractionQuasiIsometryConjecture`, `TreewidthTwoQuasiIsometryConjecture`, and `DaviesHatzelHickingbothamHypothesis`.
- `PaperLib.Combinatorics.SimpleGraph.TreeQuasiIsometry`: sphere-cluster tree construction (`sphereClusterTree`, `sphereClusterMap`), bottleneck characterization of $(1, C')$-quasi-isometry to trees, and Kerr's theorem (`exists_one_quasiIsometry_tree_of_isTree`, `exists_one_graphQuasiIsometry_tree_of_isTree`).

## Paper Modules (`Papers/arxiv_2509_09031/`)

- [`Papers/arxiv_2509_09031.lean`](Papers/arxiv_2509_09031/): umbrella export module.
- [`Defs.lean`](Papers/arxiv_2509_09031/Defs.lean): integer intervals, cofinal subsets, `IndexedPath`, `IsIndexedGeodesic`, `IsWeightedPathGeodesic`, `HasWeightSizeLe`, `IsHereditaryClass`, `IsAdditiveBounder`, order intervals, southern border vertices, upfinal/downfinal sets, and up-/down-pervasive subsets.
- [`GetWeights.lean`](Papers/arxiv_2509_09031/GetWeights.lean): Theorem `2.3` (`getweights`, `getweights_bound_repaired`) and disproof `not_getweights_literal`.
- [`MapGeo.lean`](Papers/arxiv_2509_09031/MapGeo.lean): Theorem `2.4` (`mapgeo`, `mapgeo_strong`) mapping a geodesic in $G$ to an indexed path in $H$.
- [`LocalWeighting.lean`](Papers/arxiv_2509_09031/LocalWeighting.lean): Theorems `2.2` (`fixgeo0`) and `2.5` (`fixgeo`), plus counterexamples `not_mapgeo_literal` and `not_fixgeo0_literal`.
- [`GlobalExtension.lean`](Papers/arxiv_2509_09031/GlobalExtension.lean): Theorem `3.1` (`usegeo`, `usegeo_general`) extending a local geodesic weighting to all of $H$.
- [`FiniteAndCounterexamples.lean`](Papers/arxiv_2509_09031/FiniteAndCounterexamples.lean): Theorems `4.2` (`shortjump`) and `4.3` (`finiteend`, `not_finiteend_literal`), plus the Section 6 motivating example (`exampleGraphLiteral`, `not_exampleGraphLiteral_qi`, `exampleGraphRepaired`, `exampleGraphRepaired_qi`, `not_exampleGraphRepaired_qi_one_one`, `not_exampleGraphRepaired_qi_one_two`, `exampleGraphRepaired_no_spanning_geodesic`).
- [`PervasiveSubsets.lean`](Papers/arxiv_2509_09031/PervasiveSubsets.lean): Theorems `6.1` (`connected`), `6.2` (`getupfinal`, `getdownfinal`), `6.3` (`subset`), and `6.4` (`getneargeo`), plus `not_bipartite_ramsey_literal`.
- [`SpanningGeodesic.lean`](Papers/arxiv_2509_09031/SpanningGeodesic.lean): Theorems `6.5` (`tidyneargeo`) and `6.6` / `5.2` (`addgeo`, `addgeo0`), plus `not_tidyneargeo_disconnected`.
- [`ReductionAndFinite.lean`](Papers/arxiv_2509_09031/ReductionAndFinite.lean): Theorems `4.1` (`halfinduct`), `5.1` (`reducetosur`, `not_reducetosur_literal`), `5.3` (`compose`), connected-component reduction (`component_reduce`), base case (`weightedline_zero`), and the finite-graph theorem (`weightedline_finite`).
- [`MainResults.lean`](Papers/arxiv_2509_09031/MainResults.lean): Theorems `2.1` (`weightedline`), `1.7` (`weightedlinewidth`), `1.4` (`weightedpathwidth`, `weightedpathwidth_fin`), `1.3` (`pathwidth`, `pathwidth_linewidth`, `pathwidth_fin`), `1.1` (`kerr`, `kerr_real`), necessity from `1.5` (`weightedlinewidth_requires_hypothesis`), conjecture exports (`wildconj_statement_iff`, `tw2conj_statement_iff`), and joint non-vacuity witnesses (`joint_nonvacuity_exampleGraphRepaired_hasse`, `weightedline_on_exampleGraphRepaired`, `kerr_and_weightedpathwidth_on_pathGraph_three`, `joint_nonvacuity_hasse_int_line_decomposition`, `joint_nonvacuity_hasse_int_geodesic_weighting`, `exists_isAdditiveBounder_hasLinewidthLe`).

## Theorem Correspondence

| Paper label (`as2.tex`) | Lean declaration (`Papers.arxiv_2509_09031.*`) | Notes |
| --- | --- | --- |
| `1.1` (`\label{kerr}`, L105) | `kerr`, `kerr_real` | Proved via `SimpleGraph.exists_one_quasiIsometry_tree_of_isTree` |
| `1.2` (`\label{wildconj}`, L125) | `wildconj_statement_iff` | Open conjecture (`SimpleGraph.SubdivisionContractionQuasiIsometryConjecture`) |
| `1.3` (`\label{pathwidth}`, L150) | `pathwidth`, `pathwidth_linewidth`, `pathwidth_fin` | Proved via `weightedline` + subdivision-contraction bridge |
| `1.4` (`\label{weightedpathwidth}`, L165) | `weightedpathwidth`, `weightedpathwidth_fin` | Proved via `weightedlinewidth` |
| `1.5` (`\label{daviesthm}`, L173) | `weightedlinewidth_requires_hypothesis` | Unrefereed preprint (`arXiv:2503.07448`) passed as `DaviesHatzelHickingbothamHypothesis` |
| `1.6` (`\label{tw2conj}`, L190) | `tw2conj_statement_iff` | Open conjecture (`SimpleGraph.TreewidthTwoQuasiIsometryConjecture`) |
| `1.7` (`\label{weightedlinewidth}`, L209) | `weightedlinewidth` | Immediate from `weightedline` |
| `2.1` (`\label{weightedline}`, L250) | `weightedline` | Main inductive theorem (finite case also proved directly in `weightedline_finite`) |
| `2.2` (`\label{fixgeo0}`, L295) | `fixgeo0`, `not_fixgeo0_literal` | Repaired with non-degenerate image-component/subsingleton guard; see Formalization Notes |
| `2.3` (`\label{getweights}`, L313) | `getweights`, `getweights_bound_repaired`, `not_getweights_literal` | Literal statement refuted on `Fin 273`; two repairs proved; see Formalization Notes |
| `2.4` (`\label{mapgeo}`, L369) | `mapgeo`, `mapgeo_strong`, `not_mapgeo_literal` | Repaired with non-degenerate image-component/subsingleton guard; see Formalization Notes |
| `2.5` (`\label{fixgeo}`, L467) | `fixgeo` | Unconditional for `2 ≤ C` (drops cofinality) |
| `3.1` (`\label{usegeo}`, L529) | `usegeo`, `usegeo_general` | Statement proved verbatim; proof constants corrected (see Formalization Notes) |
| `4.1` (`\label{halfinduct}`, L813) | `halfinduct` | Combines `2.5` and `3.1` for the inductive step |
| `4.2` (`\label{shortjump}`, L876) | `shortjump`, `shortjump_general`, `shortjump_walk` | Path-to-bag proximity under a line-decomposition |
| `4.3` (`\label{finiteend}`, L896) | `finiteend`, `not_finiteend_literal` | Repaired with `Function.Surjective φ`; see Formalization Notes |
| `5.1` (`\label{reducetosur}`, L924) | `reducetosur`, `not_reducetosur_literal` | Repaired to `((2 * C + 1) * L, C)` and explicit `HasWeightSizeLe`; see Formalization Notes |
| `5.2` (`\label{addgeo0}`, L973) | `addgeo0` | Spanning geodesic in an isometric extension $G'$ |
| `5.3` (`\label{compose}`, L988) | `compose` | Composition of graph quasi-isometries |
| `6.1` (`\label{connected}`, L1063) | `connected` | Connectedness of induced subgraphs on final intervals |
| `6.2` (`\label{getupfinal}`, L1114) | `getupfinal`, `getdownfinal` | Countable upfinal/downfinal subsets and pervasive vertex sets |
| `6.3` (`\label{subset}`, L1182) | `IsUpPervasive.of_infinite_subset`, `IsDownPervasive.of_infinite_subset` | Pervasiveness passes to infinite subsets |
| `6.4` (`\label{getneargeo}`, L1198) | `getneargeo`, `not_bipartite_ramsey_literal` | Proved via König/pigeonhole; proof's bipartite Ramsey claim refuted (see Formalization Notes) |
| `6.5` (`\label{tidyneargeo}`, L1288) | `tidyneargeo`, `not_tidyneargeo_disconnected` | Uses standing `H.Connected` hypothesis (`as2.tex:920, 974`) |
| `6.6` (`\label{addgeo}`, L1394) | `addgeo` | Uses standing `H.Connected` hypothesis (`as2.tex:920, 974`); proves `5.2` |

## Formalization Notes

The following minor discrepancies were identified in the compiled LaTeX source `as2.tex` of `arXiv:2509.09031v3`. Each discrepancy is repairable; all main results (`1.1`, `1.3`, `1.4`, `1.7`, `2.1`) hold unconditionally as stated under standard Lean axioms.

1. **Theorem `2.3` (`\label{getweights}`, `as2.tex:313-326`)**:
   - *Issue*: The literal hypotheses state that for consecutive $i < j$ in $J$, $j - i \le L$, and for all $i < j$ in $J$, $\operatorname{dist}_Q(r_i, r_j) \le L(j - i)$. Together these only bound the gap length $\operatorname{dist}_Q(r_i, r_j)$ between consecutive elements of $J$ by $L^2$, not $L$, whereas the proof at `as2.tex:330` uses gap length at most $L$ to obtain edge weights of size at most $L(2L + 1)$.
   - *Formal refutation*: `Papers.arxiv_2509_09031.not_getweights_literal` (`GetWeights.lean`) disproves the literal statement at $L = 4$ on `Fin 273` (`pathGraph 273` with chord $\{8, 264\}$), $J = \{4m : 0 \le m \le 17\}$, and $r_{4m} = 16m$, where every weighting making $Q$ a $w$-geodesic with exact distances on $J$ must exceed $4(2 \cdot 4 + 1) = 36$.
   - *Repairs*: `Papers.arxiv_2509_09031.getweights` adds the consecutive gap-length hypothesis $(k(j) - k(i)) \le L$ actually used at `as2.tex:330` and proves the claimed bound $L(2L + 1)$ (matching the Section 2 call site); `Papers.arxiv_2509_09031.getweights_bound_repaired` retains only the literal hypotheses of `as2.tex:313-326` and proves the sharp adjusted weight bound $L(2L^2 + 1)$.

2. **Theorems `2.2` (`\label{fixgeo0}`, `as2.tex:295-309`) and `2.4` (`\label{mapgeo}`, `as2.tex:369-384`)**:
   - *Issue*: Both statements require a subset $J \subseteq I$ that is *cofinal* with $I$ (sharing any minimum and maximum of $I$) together with *distinct* vertices $r_j \in V(H)$ ($j \in J$) along a path $Q$ of $H$. When $|I| \ge 2$ and $\phi(P)$ lies in a 1-vertex component of $H$, cofinality forces $|J| \ge 2$, which cannot embed injectively into a 1-vertex component.
   - *Formal refutation*: `Papers.arxiv_2509_09031.not_mapgeo_literal` and `Papers.arxiv_2509_09031.not_fixgeo0_literal` (`LocalWeighting.lean`) refute the literal statements using the connected graphs $G = P_2$ (`pathGraph 2`), $H = K_1$ (`completeGraph (Fin 1)`), $I = \{0, 1\}$, and $C = 4$.
   - *Repairs*: `Papers.arxiv_2509_09031.mapgeo` (`MapGeo.lean`) and `Papers.arxiv_2509_09031.fixgeo0` (`LocalWeighting.lean`) add the guard that either $I$ is a subsingleton or every $\phi(p_i)$ has a neighbor in $H$. Theorem `2.5` (`Papers.arxiv_2509_09031.fixgeo`, `as2.tex:467-481`) does not require cofinality and is proved unconditionally for all $C \ge 2$.

3. **Theorem `3.1` (`\label{usegeo}`, proof constants at `as2.tex:549-550, 757-760`)**:
   - *Issue*: The statement of Theorem `3.1` is completely sound and is proved verbatim in `Papers.arxiv_2509_09031.usegeo` (`GlobalExtension.lean`). Inside the proof, two explicit constants are understated: at `as2.tex:549`, setting $c' = \max(\kappa(c), 1)$ does not suffice at `as2.tex:634` (where the formalization uses $\kappa(4c(2(r + 2)c + 1))$); and at `as2.tex:550`, $c_2 = \max(2c + c', 4(r + 3)c^2)$ is too small for the base case of claim `(8)` at `as2.tex:757-760` (contributing $2(r + 2)c^2 + 2(r + 2)cc' + c'$ rather than $2c + c'$).
   - *Repair*: `GlobalExtension.lean` adjusts the internal proof constants `c'` and `c₂` while proving the exact statement of `3.1`.

4. **Theorem `4.3` (`\label{finiteend}`, `as2.tex:896-902`)**:
   - *Issue*: The statement omits surjectivity of $\phi : V(G) \to V(H)$, even though the proof (`as2.tex:906-908`) picks preimages in $\phi^{-1}(B_t)$ for every bag $B_t$. Without surjectivity, a nonempty bag $B_t$ can have empty preimage $\phi^{-1}(B_t) = \emptyset$, making $\operatorname{dist}_G(P, \phi^{-1}(B_t)) = \infty$.
   - *Formal refutation*: `Papers.arxiv_2509_09031.not_finiteend_literal` (`FiniteAndCounterexamples.lean`) refutes the literal statement on $G = K_1$ (`completeGraph (Fin 1)`), $H = P_2$ (`pathGraph 2`), $\phi \equiv 0$, $B_0 = \{0, 1\}$, $B_1 = \{1\}$, and $C = 2$.
   - *Repair*: `Papers.arxiv_2509_09031.finiteend` adds `Function.Surjective φ`, which is supplied at its call site via Theorem `5.1` (`reducetosur`).

5. **Theorem `5.1` (`\label{reducetosur}`, `as2.tex:924-930`)**:
   - *Issue*: The statement swaps the multiplicative parameters $L$ and $\lfloor L / (2C + 1) \rfloor$: contracting $\eta(z)$ shrinks distances in $H$ by at most $2C + 1$, so an $(L, C)$-quasi-isometry $G \to H$ induces a surjective $((2C + 1)L, C)$-quasi-isometry $G \to H_1$ (not a $(\lfloor L / (2C + 1) \rfloor, C)$-quasi-isometry). The statement also omits the weight-size bound $W$ from the conclusion despite introducing $W$ in the hypothesis.
   - *Formal refutation*: `Papers.arxiv_2509_09031.not_reducetosur_literal` (`ReductionAndFinite.lean`) disproves the literal statement at $L = 4, C = 2, k = 1, C' = 2, W = 0$ via $\phi = [0, 0, 2, 1, 1, 1] : P_6 \to P_3$.
   - *Repair*: `Papers.arxiv_2509_09031.reducetosur` (`ReductionAndFinite.lean`) replaces $\lfloor L/(2C+1) \rfloor$ by $(2C + 1)L$ and retains the weight bound `HasWeightSizeLe H w W` in both hypothesis and conclusion.

6. **Section 6 Motivating Example (`as2.tex:1034-1047`)**:
   - *Issue*: The literal adjacency condition at `as2.tex:1039` makes $v_i$ adjacent to $q_j^i$ for $1 \le j \le |i|$, which leaves $v_0$ isolated (no integer $j$ satisfies $1 \le j \le 0$), so $\phi$ is not an $(L, C)$-quasi-isometry to the two-way infinite path for any $L, C \in \mathbb{N}$. Even after correcting the adjacency range to $j \ge \max(|i|, 1)$, the map $\phi$ is a $(1, 3)$-quasi-isometry rather than a $(1, 1)$-quasi-isometry as stated at `as2.tex:1046`.
   - *Formal refutations*: `Papers.arxiv_2509_09031.exampleGraphLiteral_isolated_zero` and `Papers.arxiv_2509_09031.not_exampleGraphLiteral_qi` (`FiniteAndCounterexamples.lean`) refute the literal construction; `not_exampleGraphRepaired_qi_one_one` and `not_exampleGraphRepaired_qi_one_two` refute the $(1, 1)$ and $(1, 2)$ bounds on the repaired graph.
   - *Repair*: `Papers.arxiv_2509_09031.exampleGraphRepaired` sets $v_i$ adjacent to $q_j^i$ iff $j \ge \max(|i|, 1)$, and `exampleGraphRepaired_qi` plus `exampleGraphRepaired_no_spanning_geodesic` prove that `examplePhi` is a surjective $(1, 3)$-quasi-isometry to `hasse ℤ` with no spanning geodesic.

7. **Theorem `6.4` (`\label{getneargeo}`, proof step at `as2.tex:1275-1277`)**:
   - *Issue*: The statement of Theorem `6.4` is completely sound and is proved verbatim in `Papers.arxiv_2509_09031.getneargeo` (`PervasiveSubsets.lean`). However, the inductive proof step at `as2.tex:1275-1277` invokes "an infinite form of Ramsey's theorem for bipartite graphs" to extract infinite subsets $Y_{k+1} \subseteq Y_k$ and $Z_{k+1} \subseteq Z_k$ on which a finite-valued function $\omega : Y_k \times Z_k \to W$ is constant, which is false for 2-colorings of $\mathbb{N} \times \mathbb{N}$.
   - *Formal refutation*: `Papers.arxiv_2509_09031.not_bipartite_ramsey_literal` (`PervasiveSubsets.lean`) refutes the infinite bipartite Ramsey claim using the 2-coloring $c(m, n) = 0$ iff $m \le n$.
   - *Repair*: `PervasiveSubsets.lean` (`getneargeo_core` and `getneargeo`) replaces the bipartite Ramsey step with a direct diagonalization / König-lemma extraction over finite subsets of the countable pervasive target set.
