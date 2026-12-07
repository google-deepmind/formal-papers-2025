# Formalization of *On a refinement of the Ahlswede--Katona Theorem* (`arXiv:2510.19681`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jianfeng Hou, Xizhi Liu, and Yixiao Zhang, *On a refinement of the Ahlswede--Katona Theorem* (`arXiv:2510.19681`), placed strictly inside `namespace Papers.arxiv_2510_19681`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Jianfeng Hou, Xizhi Liu, and Yixiao Zhang, *On a refinement of the Ahlswede--Katona Theorem* (`arXiv:2510.19681`, compiled source `Star_main_revision.tex`), together with Lean 4 counterexamples and amended statements.

### 1. Missing Upper Edge-Density Bounds in `\label{FACT:lower-bound}` (Section 1.1, lines 241--248)

#### Compiled Statement in `arXiv:2510.19681`

In Section 1.1 (`Star_main_revision.tex`, lines 241--248), Fact 1.3 assumes $\rho, \alpha, \beta \in [0, 1]$ with $\alpha + \beta \le 1$ and $\rho \ge 2\beta - \beta^2$, and states:
$$I(S_2, \rho, \alpha, \beta) \ge \max\left\{ 2\rho - 1 + (1 - \rho)^{3/2},\; \alpha^2\beta + \beta^2\alpha + \rho\sqrt{\rho - 2\alpha\beta},\; \alpha^3 + (\rho - \alpha^2)\sqrt{\rho + \alpha^2} \right\}.$$

#### Discrepancies

Two distinct upper edge-density constraints are omitted from the stated hypotheses of `\label{FACT:lower-bound}`:

1. **Eventual emptiness for $\rho > 1 - \alpha^2$**: Any $n$-vertex graph $G$ with an independent set $I$ of size $\ell = \lfloor \alpha n \rfloor$ avoids all $\binom{\ell}{2}$ pairs inside $I$, so $|E(G)| + \binom{\ell}{2} \le \binom{n}{2}$. Consequently, whenever $\alpha \in [0, 1]$ and $\rho > 1 - \alpha^2$, the constrained family $\mathcal{G}\bigl(n, \lfloor \rho \binom{n}{2} \rfloor, \lfloor \alpha n \rfloor, \lfloor \beta n \rfloor\bigr)$ is empty for all sufficiently large $n$ (verified in `constrainedGraphFamily_eq_empty_of_gt_one_sub_sq` in [`LowerBounds.lean`](Papers/arxiv_2510_19681/LowerBounds.lean)). Likewise, the feasibility condition $m + \binom{\ell}{2} \le \binom{n}{2}$ for $S(n, m)$ and $G_2(n, m, \ell, k)$ requires $\rho \le 1 - \alpha^2$ asymptotically. With empty families yielding `0` under the supremum convention for `maxCherryDensity`, the stated inequality fails in the region $\rho > 1 - \alpha^2$ (for instance at $(\rho, \alpha, \beta) = (9/10, 1/2, 0)$).
2. **Failure of the $G_1$ branch in $(1 - \alpha)^2 + 2\alpha\beta < \rho \le 1 - \alpha^2$**: In the construction of $G_1(n, m, \ell, k)$ (`Star_main_revision.tex`, lines 221--227), $m = k\ell + \binom{a}{2} + b$ edges are placed by taking a clique on $[a]$, a complete bipartite graph between $[k]$ and $[n - \ell + 1, n]$, and $b$ edges from $a + 1$. Disjointness of $[a]$ and $[n - \ell + 1, n]$ (needed to preserve the independent set $[n - \ell + 1, n]$) requires $a \le n - \ell$, i.e. $m - k\ell \le \binom{n - \ell}{2}$, which asymptotically imposes $\rho \le (1 - \alpha)^2 + 2\alpha\beta$. In the interior regime $(1 - \alpha)^2 + 2\alpha\beta < \rho \le 1 - \alpha^2$, the constrained family $\mathcal{G}(n, m, \ell, k)$ is nonempty (witnessed by $S(n, m)$), yet the $G_1$ lower bound can exceed $I(S_2, \rho, \alpha, \beta)$.

#### Verified Interior Counterexample and Repairs

All witnesses and proofs below live in [`LowerBounds.lean`](Papers/arxiv_2510_19681/LowerBounds.lean):

- **Counterexample parameters**: $(\rho, \alpha, \beta) = (74/100, 1/2, 1/100)$, which satisfy $\rho, \alpha, \beta \in [0, 1]$, $\alpha + \beta = 51/100 \le 1$, and $2\beta - \beta^2 = 199/10000 \le 74/100 = \rho$, as well as $(1 - \alpha)^2 + 2\alpha\beta = 26/100 < 74/100 < 75/100 = 1 - \alpha^2$.
- **Nonemptiness of the constrained family**: `nonempty_constrainedGraphFamily_counterexample` proves that $\mathcal{G}\bigl(n, \lfloor \frac{74}{100}\binom{n}{2} \rfloor, \lfloor \frac{n}{2} \rfloor, \lfloor \frac{n}{100} \rfloor\bigr)$ is nonempty (via `quasiStar`) for every $n \ge 10$.
- **Upper bound vs. $G_1$ branch**: Every graph on $n$ vertices with an independent set of size $\ell$ satisfies $Z_1(G) \le \ell (n - \ell)^2 + (n - \ell)(n - 1)^2$, giving $I(S_2, 74/100, 1/2, 1/100) \le 1 - 2\alpha^2 + \alpha^3 = 5/8$ (`asymptoticCherryDensity_counterexample_le`), whereas the $G_1$ branch satisfies
  $$\alpha^2\beta + \beta^2\alpha + \rho\sqrt{\rho - 2\alpha\beta} = \frac{1}{400} + \frac{1}{20000} + \frac{74}{100}\sqrt{\frac{73}{100}} > \frac{5}{8},$$
  formally refuting the unguarded three-branch statement in `not_unguarded_fact_lower_bound`.
- **Sharp formal repairs**:
  - Adding $\rho \le 1 - \alpha^2$ yields the two-branch lower bound `max_two_le_asymptoticCherryDensity` (covering $S(n, m)$ in `two_mul_sub_one_add_rpow_le_asymptoticCherryDensity` and $G_2(n, m, \ell, k)$ in `alpha_cube_add_sqrt_le_asymptoticCherryDensity`), which suffices for both Theorems 1.4 and 1.5 since $(7/10) \le 1 - (23/100)^2$ and $(7/10) \le 1 - (2/5)^2$.
  - Adding $\rho \le (1 - \alpha)^2 + 2\alpha\beta$ yields the $G_1(n, m, \ell, k)$ lower bound `g1_bound_le_asymptoticCherryDensity` and the full three-branch lower bound `max_three_le_asymptoticCherryDensity`.

## Source & Attribution

- **Title**: *On a refinement of the Ahlswede--Katona Theorem*
- **Author(s)**: Jianfeng Hou, Xizhi Liu, Yixiao Zhang
- **Copyright**: Copyright © 2026 Jianfeng Hou, Xizhi Liu, Yixiao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.19681 (`arXiv:2510.19681v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

Every compiled definition, construction, intermediate lemma, fact, claim, and theorem in `Star_main_revision.tex` is formalized in Lean 4 and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Canonical shared carriers**: Finite simple graphs (`SimpleGraph`), first Zagreb index (`SimpleGraph.firstZagrebIndex` from `PaperLib.Combinatorics.TopologicalIndex.Degree`), graph copy counts (`SimpleGraph.copyCount` from `PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran`), bipartite predicates (`SimpleGraph.IsBipartiteWith`), degree sorting (`Tuple.sortDesc`), and `Filter.limsup`.
- **Self-contained formalization of Appendix calculations**: In the source preprint, the five inequalities in the Appendix (`\label{LEM:alpha-inequality-star-two-upper-bounds}`, and `\label{Lem:calculation_5}`) were checked using Mathematica. In [`Appendix.lean`](Papers/arxiv_2510_19681/Appendix.lean), all five bounds (along with the explicit $O(\delta)$ perturbation forms required for finite-$n$ approximation errors) are proved purely formally in Lean 4 using elementary algebraic factorizations, secant/tangent square-root bounds, and polynomial nonnegativity certificates.
- **Statement discrepancy in Fact 1.3**: The unguarded three-branch lower bound in Section 1.1 omits the upper edge-density conditions $\rho \le 1 - \alpha^2$ (for family nonemptiness and constructions $S, G_2$) and $\rho \le (1 - \alpha)^2 + 2\alpha\beta$ (for construction $G_1$). Both failures, a concrete interior counterexample at $(\rho, \alpha, \beta) = (74/100, 1/2, 1/100)$, and the sharp repaired lower bounds are verified in [`LowerBounds.lean`](Papers/arxiv_2510_19681/LowerBounds.lean) and documented in `## Formalization Notes`. Both main theorems (`Thm:Max-S2-alpha-alpha` and `Thm:Max-S2-alpha-beta`) satisfy $\rho \le 1 - \alpha^2$ and are proved unconditionally as stated.

## Module Map

Root umbrella: [`Papers/arxiv_2510_19681.lean`](Papers/arxiv_2510_19681/) (`Papers.arxiv_2510_19681`).

| Module | Mathematical Role | Source Sections |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2510_19681/Defs.lean) | $S_2$ (`cherryGraph`), Zagreb--cherry equivalence, single-edge swap `edgeSwapGraph`, edge/cherry densities, `minDegreeOn`, `constrainedGraphFamily`, `maxCherryCount`, `maxCherryDensity`, `asymptoticCherryDensity` | §§1.1, 2 |
| [`Constructions.lean`](Papers/arxiv_2510_19681/Constructions.lean) | General extremal graphs: quasi-clique $C(n, m)$, quasi-star $S(n, m)$, $G_1(n, m, \ell, k)$, $G_2(n, m, \ell, k)$, complement Zagreb identities | §1.1 |
| [`BipartiteConstructions.lean`](Papers/arxiv_2510_19681/BipartiteConstructions.lean) | Bipartite extremal graphs $B(r, s, m)$, $B_1(r, s, m, \ell, k)$, $B_2(r, s, m, \ell, k)$, `maxDegreeLeft`/`Right`, and exact $Z_1$ formulas | §§1.2, 2 |
| [`Appendix.lean`](Papers/arxiv_2510_19681/Appendix.lean) | Elementary formal proofs of all Appendix optimization inequalities and perturbation bounds | Appendix A |
| [`AhlswedeKatona.lean`](Papers/arxiv_2510_19681/AhlswedeKatona.lean) | Classical Ahlswede--Katona theorem (`THM:AK78S2`) and quantitative/asymptotic cherry density upper bound | §1.1 |
| [`LowerBounds.lean`](Papers/arxiv_2510_19681/LowerBounds.lean) | Finite memberships, Zagreb lower bounds, sharp asymptotic lower bounds, feasibility bounds, and `FACT:lower-bound` counterexample | §1.1 |
| [`ShiftedExtremal.lean`](Papers/arxiv_2510_19681/ShiftedExtremal.lean) | Extremal Zagreb family $\Phi(n, m, \ell, k)$, `IsOrderedConstrained`, shifting, clique-prefix threshold $\omega(G)$ | §§4, 5 |
| [`SplitDecomposition.lean`](Papers/arxiv_2510_19681/SplitDecomposition.lean) | Cross-bipartite graphs, exact edge/Zagreb decompositions, split-graph replacement assembly | §§4, 5 |
| [`ShiftedSplitReduction.lean`](Papers/arxiv_2510_19681/ShiftedSplitReduction.lean) | `IsCleanShiftedSplit` predicate and reduction showing $G[I \cup V_2]$ can be taken empty | §§4, 5 |
| [`Bipartite.lean`](Papers/arxiv_2510_19681/Bipartite.lean) | Bipartite Ahlswede--Katona theorem (`Thm:AK78-bipartite`), Ferrers property, star-grafting induction | §§1.2, 3 |
| [`BipartiteConstrained.lean`](Papers/arxiv_2510_19681/BipartiteConstrained.lean) | Left- and right-constrained bipartite cherry bounds (Theorems 1.7 and 1.8) | §§1.2, 2, 3 |
| [`SplitCaseOne.lean`](Papers/arxiv_2510_19681/SplitCaseOne.lean) | Case 1 ($\omega_1 < n / 2$) Zagreb bound and $O(n^3) \to I(S_2)$ asymptotic bridge | §§4, 5 (Case 1) |
| [`GeneralAlphaBetaDecomposition.lean`](Papers/arxiv_2510_19681/GeneralAlphaBetaDecomposition.lean) | Right-constrained Ferrers sorting, 4-block rectangle decomposition, Subcase 2.1.2 normalization | §5 (Case 2) |
| [`GeneralAlphaAlpha.lean`](Papers/arxiv_2510_19681/GeneralAlphaAlpha.lean) | Clique-prefix bound, Case 2 ($\omega_1 \ge n / 2$) Zagreb bound, and Theorem 1.4 ($\beta = \alpha$) | §§1.1, 4 |
| [`GeneralAlphaBeta.lean`](Papers/arxiv_2510_19681/GeneralAlphaBeta.lean) | Clique-prefix bounds, Case 2 Zagreb bound, and Theorem 1.5 ($\beta = 1/5$) | §§1.1, 5 |

## Source-to-Lean Correspondence

- **Theorem 1.1 (Ahlswede--Katona)**: [`firstZagrebIndex_le_max_quasiStar_quasiClique`](Papers/arxiv_2510_19681/AhlswedeKatona.lean), [`copyCount_cherryGraph_le_max_of_fintype`](Papers/arxiv_2510_19681/AhlswedeKatona.lean), [`copyCount_cherryGraph_le_max_quasiStar_quasiClique`](Papers/arxiv_2510_19681/AhlswedeKatona.lean), [`eventually_cherryDensity_le_max_add`](Papers/arxiv_2510_19681/AhlswedeKatona.lean).
- **Problem 1.2 & $I(S_2, \rho, \alpha, \beta)$**: [`constrainedGraphFamily`](Papers/arxiv_2510_19681/Defs.lean), [`maxCherryCount`](Papers/arxiv_2510_19681/Defs.lean), [`maxCherryDensity`](Papers/arxiv_2510_19681/Defs.lean), [`asymptoticCherryDensity`](Papers/arxiv_2510_19681/Defs.lean).
- **Fact 1.3**: Sharp repaired two-branch and three-branch lower bounds [`max_two_le_asymptoticCherryDensity`](Papers/arxiv_2510_19681/LowerBounds.lean) and [`max_three_le_asymptoticCherryDensity`](Papers/arxiv_2510_19681/LowerBounds.lean), together with upper-density emptiness [`constrainedGraphFamily_eq_empty_of_gt_one_sub_sq`](Papers/arxiv_2510_19681/LowerBounds.lean) and interior counterexample [`not_unguarded_fact_lower_bound`](Papers/arxiv_2510_19681/LowerBounds.lean).
- **Theorem 1.4**: [`asymptoticCherryDensity_eq_of_alpha_eq_beta`](Papers/arxiv_2510_19681/GeneralAlphaAlpha.lean), supported by [`omegaThreshold_alpha_alpha_lb`](Papers/arxiv_2510_19681/GeneralAlphaAlpha.lean) and [`firstZagrebIndex_le_alpha_alpha_case2`](Papers/arxiv_2510_19681/GeneralAlphaAlpha.lean).
- **Theorem 1.5**: [`asymptoticCherryDensity_eq_of_one_fifth`](Papers/arxiv_2510_19681/GeneralAlphaBeta.lean), supported by [`omegaThreshold_alpha_beta_lb`](Papers/arxiv_2510_19681/GeneralAlphaBeta.lean), [`omegaThreshold_clean_alpha_beta_lb`](Papers/arxiv_2510_19681/GeneralAlphaBeta.lean), and [`firstZagrebIndex_le_alpha_beta_case2`](Papers/arxiv_2510_19681/GeneralAlphaBeta.lean).
- **Theorem 1.6 (Bipartite Ahlswede--Katona)**: [`firstZagrebIndex_le_bipartiteQuasiStar`](Papers/arxiv_2510_19681/Bipartite.lean) and [`copyCount_cherryGraph_le_bipartiteQuasiStar`](Papers/arxiv_2510_19681/Bipartite.lean).
- **Theorem 1.7 (`\label{Thm:biparite-ell-k-Z_{1}(G)}`)**: [`firstZagrebIndex_le_bipartiteConstrained_left`](Papers/arxiv_2510_19681/BipartiteConstrained.lean), [`copyCount_cherryGraph_le_bipartiteConstrained_left`](Papers/arxiv_2510_19681/BipartiteConstrained.lean), and [`copyCount_cherryGraph_le_bipartite_left`](Papers/arxiv_2510_19681/BipartiteConstrained.lean).
- **Theorem 1.8 (`\label{Thm:biparite-k-ell-Z_{1}(G)}`)**: [`firstZagrebIndex_le_bipartiteConstrained_right`](Papers/arxiv_2510_19681/BipartiteConstrained.lean), [`copyCount_cherryGraph_le_bipartiteConstrained_right`](Papers/arxiv_2510_19681/BipartiteConstrained.lean), and [`copyCount_cherryGraph_le_bipartite_right`](Papers/arxiv_2510_19681/BipartiteConstrained.lean).
- **Section 2 Identities (`\label{equ:Zagreb-index-S2}`, `\label{FACT:Z_{1}(G)-del-uv-add-xy}`)**: [`firstZagrebIndex_eq_two_mul_copyCount_add_two_mul_edges`](Papers/arxiv_2510_19681/Defs.lean), [`firstZagrebIndex_edgeSwapGraph_of_disjoint`](Papers/arxiv_2510_19681/Defs.lean), [`firstZagrebIndex_edgeSwapGraph_of_not_disjoint`](Papers/arxiv_2510_19681/Defs.lean), [`firstZagrebIndex_bipartiteExtremalB1`](Papers/arxiv_2510_19681/BipartiteConstructions.lean), [`firstZagrebIndex_bipartiteExtremalB2`](Papers/arxiv_2510_19681/BipartiteConstructions.lean).
- **Section 3 Claims**: [`ferrers_adj_iff`](Papers/arxiv_2510_19681/Bipartite.lean), [`exists_mem_extremalBipartiteFamily_maxDegreeLeft_le_maxDegreeRight`](Papers/arxiv_2510_19681/Bipartite.lean), and [`exists_max_right_extremal_sorted`](Papers/arxiv_2510_19681/Bipartite.lean).
- **Sections 4--5 Claims**: [`exists_orderedConstrained_iso`](Papers/arxiv_2510_19681/ShiftedExtremal.lean), [`orderedExtremal_adj_cross`](Papers/arxiv_2510_19681/ShiftedExtremal.lean), [`orderedExtremal_adj_internal`](Papers/arxiv_2510_19681/ShiftedExtremal.lean), [`exists_cleanShiftedSplit`](Papers/arxiv_2510_19681/ShiftedSplitReduction.lean), [`exists_cleanShiftedSplit_of_split`](Papers/arxiv_2510_19681/ShiftedSplitReduction.lean).
- **Appendix Lemmas**: [`two_mul_sub_one_add_rpow_lt_alpha_cube_add_sqrt`](Papers/arxiv_2510_19681/Appendix.lean), [`appendixF1_le`](Papers/arxiv_2510_19681/Appendix.lean), [`appendixF2_le`](Papers/arxiv_2510_19681/Appendix.lean), [`appendixF3_le`](Papers/arxiv_2510_19681/Appendix.lean), and [`appendixF4_lt`](Papers/arxiv_2510_19681/Appendix.lean).

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
```
