# Graphings with Few Circulations (`arXiv:2512.17071v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gábor Kun** and **László Márton Tóth**, *"Graphings with few circulations"* (`arXiv:2512.17071v1`).

## Overview

This formalization establishes all four main existence theorems of the paper—constructing regular treeings whose $L^2$ circulation space has exact prescribed finite dimension $k$, as well as rigid regular treeings admitting a unique measurable balanced orientation (and no Schreier decoration / free-group generation), a unique Schreier decoration generating an essentially free pmp $\mathbb{F}_d$-action, and an essentially free pmp $(\mathbb{Z}/2\mathbb{Z})^{*d}$-action whose Schreier graphing admits no measurable perfect matchings beyond the $d$ generator matchings—together with all supporting preliminary, combinatorial surgery, extension, inverse-limit, and $L^2$-elimination lemmas.

All paper-specific declarations live inside `namespace Papers.arxiv_2512_17071` and build on reusable graphing foundations in `PaperLib/Combinatorics/Graphing/` (`Circulation`, `CycleObstruction`, `BalancedOrientation`, `Schreier`, `EdgeColoring`, `FreeProductAction`).

## Main Results & Paper-to-Lean Map

| Paper item (`Graphings_with_few_circulations.tex`) | Lean declaration (`Papers.arxiv_2512_17071`) | Module |
| --- | --- | --- |
| Theorem `thm:finitely_many_circ` (L109–111) | `thm_finitely_many_circ` | `MainTheorem.lean` |
| Theorem `thm:balanced_orientation` (L118–120) | `thm_balanced_orientation` | `MainTheorem.lean` |
| Theorem `thm:Schreier_graphing` (L125–127) | `thm_Schreier_graphing` | `Applications.lean` |
| Theorem `thm:perfect_matching` (L131–133) | `thm_perfect_matching` | `Applications.lean` |
| Lemma `lem:potential_vs_circulation` (L159–163) | `lem_potential_vs_circulation` | `MainTheorem.lean` |
| Lemma `basic` (L200–203, counterexample + repair) | `lemma_basic_counterexample`, `invLimGraphing_of_summable_nonLocalIso`, `invLimGraphing_isRegular`, `invLimGraph_exists_clopen_bipartition_of_isBipartite` | `BasicCounterexample.lean`, `InverseLimitGraphing.lean` |
| Lemma `lemma:deficiency` (L306–308) | `deficiency_eq_zero_of_oneTight`, `deficiency_eq_zero_of_geTwoTight` | `Deficiency.lean` |
| Claim `lemma:surgery` & Claim `lemma:surgery2` (L360–438) | `exists_flowSurgeryPiece`, `exists_balancedSurgeryPiece`, `exists_schreierSurgeryPiece`, `exists_colorSurgeryPiece` | `SurgeryFlow.lean`, `SurgeryComb.lean`, `SurgeryColorComb.lean` |
| Lemma `lemma:extension` (L336–350) | `exists_extension_step_flow`, `lemma_extension_almost_orthogonal`, `exists_extension_step_balanced`, `exists_extension_step_schreier`, `exists_extension_step_color` | `ExtensionLemma.lean`, `ExtensionLemmaApps.lean` |
| Lemma `lemma:alpha_norms` (L480–486) | `lemma_alpha_norms` | `MainTheorem.lean` |
| Lemma `lemma:almost_orthogonal` (L594–596) | `lemma_almost_orthogonal` | `MainTheorem.lean` |
| Section 3.4 net approximation lemma (L605–607) | `lemma_net_approx` | `MainTheorem.lean` |
| Lemma `lemma:nabla_h_norm` (L633–635) | `lemma_nabla_h_norm` | `MainTheorem.lean` |

## Module Structure

- **Finite circulations & inverse limits**: `FiniteCirculations.lean`, `InverseLimit.lean`, `BasicCounterexample.lean`, `InverseLimitGraphing.lean`, `EdgeCondExp.lean`.
- **Boxes, rational nets & deficiency**: `Deficiency.lean`, `RationalNet.lean`.
- **Gadgets & boundary surgeries**: `Gadgets.lean`, `BalancedGadgets.lean`, `EdgeColorGadgets.lean`, `SchreierGadgets.lean`, `WalkParity.lean`, `FlowSplittingTree.lean`, `OddCycleBlowup.lean`, `GadSubdivision.lean`, `BoundarySurgery.lean`, `SurgeryStubs.lean`, `SurgeryFlow.lean`, `SurgeryColorComb.lean`, `SurgeryComb.lean`.
- **Assembly, cross-swaps & preimage equalization**: `ExtensionAssemble.lean`, `ExtensionPieces.lean`, `GraphEdgeSwap.lean`, `ExtensionSwap.lean`, `ExtensionSwapConn.lean`, `SwapLifts.lean`, `PreimageEqualize.lean`, `ExtensionCore.lean`, `ExtensionLemma.lean`, `ExtensionLemmaApps.lean`.
- **$L^2$ elimination, base graphs & main theorems**: `EliminationNorms.lean`, `Elimination.lean`, `TowerStabilization.lean`, `BaseGraphs.lean`, `MainTheorem.lean`, `Applications.lean`.
- **Shared graphing library (`PaperLib/Combinatorics/Graphing/`)**: `Circulation.lean`, `CycleObstruction.lean`, `BalancedOrientation.lean`, `Schreier.lean`, `EdgeColoring.lean`, `FreeProductAction.lean`.

## Formalization Notes

- **Lemma `basic` (`Graphings_with_few_circulations.tex:200-203`, `arXiv:2512.17071v1`)**: The stated hypothesis that $\{G_n, f_n\}_{n=1}^\infty$ is a $d$-proper sequence does not by itself imply that the inverse limit graph $\mathcal{G}$ is a $d$-regular graphing. Even when every $G_n$ is connected and $d$-regular and every $f_n$ has uniform vertex- and edge-preimage cardinalities, a positive-measure set of vertices can fail to have locally bijective neighborhoods infinitely often, causing degree drops in the inverse limit. In `BasicCounterexample.lean`, `Papers.arxiv_2512_17071.lemma_basic_counterexample` constructs an explicit $2$-proper sequence of connected cycles `zigZagCycle n` (of order $3^{n+1}$) with graph homomorphisms `zigZagProj n` whose inverse limit has vertex degree $1$ almost everywhere (rather than $2$), and whose edge measure fails to match the vertex-induced graphing edge measure. The sharp repair `Papers.arxiv_2512_17071.invLimGraphing_of_summable_nonLocalIso` in `InverseLimitGraphing.lean` adds the Borel–Cantelli summability hypothesis that $\sum_n \lambda_{n+1}(\{u \in V(G_{n+1}) : f_n \text{ is not locally bijective at } u\}) < \infty$ (which is satisfied by every inverse tower constructed in Sections 3–4 via the summable boundary-vertex proportions $\theta_n$), under which the inverse limit is rigorously proved to be a $d$-regular graphing with induced edge measure $\eta$ (`invLimGraphing_isRegular`, `invLimGraphing_edgeMeasure_eq`) and a clopen bipartition whenever $G_1$ is bipartite (`invLimGraph_exists_clopen_bipartition_of_isBipartite`).
- **Lemma `lemma:alpha_norms` (`Graphings_with_few_circulations.tex:480-486`, `arXiv:2512.17071v1`)**: The standalone formalization `lemma_alpha_norms` makes explicit the uniform fiber-cardinality hypothesis `hunif` (satisfied by $V_0(G_{n+1}) = V(G_n) \times \text{Box}$ in the paper); `thm_finitely_many_circ` uses `abs_finiteEdgeNormSq_succ_sub_le` directly without needing `hunif`.

## Source & Attribution

- **Title:** *Graphings with few circulations*
- **Authors:** Gábor Kun, László Márton Tóth
- **Source:** https://arxiv.org/abs/2512.17071 (`arXiv:2512.17071v1`)
- **Copyright:** Original paper copyright (c) 2025 the author(s).
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode). Pursuant to Section 5 of the CC BY 4.0 license, the licensed material is provided "as-is" without warranties of any kind.
- **Modifications:** This directory contains an AI-generated Lean 4 formalization adapting and translating the mathematical definitions, statements, and proofs of the original paper into machine-checked Lean 4 code.
- **Non-endorsement:** No endorsement of this adaptation by the original authors is implied.
