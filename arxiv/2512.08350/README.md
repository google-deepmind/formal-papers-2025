# Formalization of "A tight example for approximation ratio 5 for covering small cuts by the primal-dual method"

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Zeev Nutov, *"A tight example for approximation ratio 5 for covering small cuts by the primal-dual method"* (`arXiv:2512.08350`).

## Source & Attribution

- **Title**: *A tight example for approximation ratio 5 for covering small cuts by the primal-dual method*
- **Author(s)**: Zeev Nutov
- **Copyright**: Copyright © 2025 Zeev Nutov (`\Copyright{Zeev Nutov}`)
- **Source**: https://arxiv.org/abs/2512.08350 (`arXiv:2512.08350v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

In the **Small Cuts Cover** problem, given a graph (multigraph) $G = (V, E)$, a link set $L$ on $V$ with costs $\{c_e : e \in L\}$, and an integer $k \ge 1$, one seeks a minimum-cost link set $J \subseteq L$ covering the family $\mathcal{F} = \{\emptyset \neq S \subset V : d_G(S) < k\}$ of small cuts of $G$.

This formalization verifies all definitions, lemmas, Theorem 1, and accompanying quantitative remarks from `arXiv:2512.08350` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- For every $q \ge 1$, $p \ge 2$, and $k \ge 2pq + 1$, the constructed $(4p + 3)$-node instance has optimal cover cost $\mathsf{opt} = p + 2$ (attained by $L_{\mathsf{blue}}$ and certified by LP weak duality with dual vector $y_S = 1$ on the $p + 2$ cores $\mathcal{C} = \{\{r\}, \{t_1\}, \ldots, \{t_p\}, C\}$), while the WGMV primal-dual algorithm outputs $L_{\mathsf{red}}$ of cost $5p = \frac{5p}{p + 2} \cdot \mathsf{opt}$.
- Under the $\varepsilon$-perturbation adding $\varepsilon > 0$ to blue link costs, no blue link becomes tight in Phase 1 and every WGMV execution deterministically outputs $L_{\mathsf{red}}$, showing that the approximation ratio approaches $5$ arbitrarily closely independent of tie-breaking.
- Choosing $q = 1$ and $p = \lfloor (k - 1) / 2 \rfloor$ yields the exact gaps $5 \cdot \frac{k - 1}{k + 3} = 5(1 - \frac{4}{k + 3})$ for odd $k \ge 5$ and $5 \cdot \frac{k - 2}{k + 2} = 5(1 - \frac{4}{k + 2})$ for even $k \ge 6$.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2512_08350` | Root export module re-exporting all submodules |
| `Papers.arxiv_2512_08350.SmallCutsCover` | **Small Cuts Cover** (`smallCuts`, `cores`, `CoversFamily`, `IsMinimalCover`, `optCost`), pairwise disjointness of small-cut cores via posimodularity, LP weak duality (`weak_duality`), and the general WGMV primal-dual algorithm (`WGMVPhase1`, `reverseDelete`, `WGMVRun`) |
| `Papers.arxiv_2512_08350.BaseGadget` | 7-node base gadget (`GadgetVertex`, `GadgetEdge`, `gadgetEnds`, `GadgetLink`) and Lemmas 1–2 (`lemma_cores`, `lemma_feasible`) |
| `Papers.arxiv_2512_08350.GluedInstance` | General $(4p + 3)$-node glued construction (`GluedVertex`, `GluedEdge`, `gluedEnds`, `GluedLink`) and Lemmas 3–4 (`lemma_cores_glued`, `lemma_feasible_glued`) |
| `Papers.arxiv_2512_08350.MainTheorem` | Dual analysis (`gluedDual`, `optCost_glued`), WGMV execution (`glued_wgmvRun_red`), Theorem 1 (`main_theorem`), tie-break-free perturbation (`perturbed_wgmvRun_unique`, `ratio_arbitrarily_close_to_five`), odd/even max-$p$ gaps (`max_p_gap_odd`, `max_p_gap_even`), and concrete witnesses (`witness_fig2a_p2_q1_k5`, `witness_fig2b_p4_q1_k9`) |

## Source Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2512_08350.*`) |
| :--- | :--- |
| Problem definition & WGMV algorithm (`main.tex:87–159`) | `smallCuts`, `cores`, `CoversFamily`, `IsMinimalCover`, `optCost`, `IsDualFeasible`, `IsTight`, `WGMVPhase1`, `reverseDelete`, `WGMVRun` |
| Theorem 1 (`\label{t:main}`, `main.tex:118–124`) | `main_theorem`, `glued_approximation_ratio` |
| Lemma 1 (`\label{l:cores}`, `main.tex:218–220`) | `lemma_cores` (`gadget_cores_eq`, `gadget_smallCutsNoR_sdiff_eq`) |
| Lemma 2 (`\label{l:feasible}`, `main.tex:262–267`) | `lemma_feasible` (`gadget_red_isMinimalCover`, `gadget_blue_isMinimalCover`) |
| Lemma 3 (`\label{l:cores'}`, `main.tex:386–393`) | `lemma_cores_glued` (`glued_cores_eq`, `glued_smallCutsNoR_sdiff_eq`) |
| Lemma 4 (`\label{l:feasible'}`, `main.tex:454–456`) | `lemma_feasible_glued` (`glued_red_isMinimalCover`, `glued_blue_isMinimalCover`) |
| Tie-break-free $\varepsilon$-perturbation (`main.tex:501–502`) | `perturbed_wgmvRun_unique`, `perturbed_wgmvRun_exists`, `ratio_arbitrarily_close_to_five` |
| Maximum-$p$ gaps (`main.tex:509–513`) | `max_p_gap_odd`, `max_p_gap_even` |

## Upstream Library Reuse

Multigraphs, edge cuts, proper cuts, and cut-function posimodularity are built directly on upstream `CslibFrontier` carriers:

- `Cslib.Multigraph.edgeCut`, `Cslib.Multigraph.weightMatrix`, `Cslib.Multigraph.cutWeight_weightMatrix` (`CslibFrontier.Foundations.Combinatorics.WeightedCut.Multigraph`)
- `Cslib.WeightedCut.IsNonTrivialCut`, `Cslib.WeightedCut.isNonTrivialCut_compl` (`CslibFrontier.Foundations.Combinatorics.WeightedCut`)
- `Cslib.WeightedCut.cutWeight_sdiff_add_cutWeight_sdiff_le` (`CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween`)

## Implementation Notes

- The edge multiplicities of the 7-node base gadget (`ta: k - q`, `tx: q - 1`, `ax: 1`, `ar: q - 1`, `xy: k - q`, `yz: k - q`, `zb: k - q - 1`, `br: k - q`) are uniquely determined by the explicit degree equations, cut equations, and edge counts given in Section 2 (`main.tex:197–258, 323–324, 425`).
- Lemmas 3 and 4 (`lemma_cores_glued`, `lemma_feasible_glued`) and the constructive ratio `glued_approximation_ratio` are proved for all `1 ≤ p` (strictly generalizing `2 ≤ p` and recovering the `p = 1` ratio `5/3` from `main.tex:299`), while `main_theorem` states the exact hypotheses `1 ≤ q`, `2 ≤ p`, `2 * p * q + 1 ≤ k` of Theorem 1.
