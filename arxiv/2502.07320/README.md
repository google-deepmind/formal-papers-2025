# Formalization of *Vertex connectivity of chordal graphs* (`arXiv:2502.07320`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Vertex connectivity of chordal graphs*
- **Author(s)**: Tài Huy Hà, Takayuki Hibi
- **Copyright**: Copyright © 2025–2026 Tài Huy Hà, Takayuki Hibi (2025 arXiv preprint; 2026 *Discrete Mathematics* publication; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07320 (`arXiv:2502.07320v1`, 2025); published in *Discrete Mathematics* (2026), DOI: https://doi.org/10.1016/j.disc.2025.114777
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory contains a complete Lean 4 formalization of Tài Huy Hà and Takayuki Hibi, *"Vertex connectivity of chordal graphs"* (`arXiv:2502.07320v1`), proved entirely from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

In particular, all cited background theorems used in the paper's proofs are also proved under standard Lean axioms:

- **Fröberg's theorem** (`[HHgtm260, Thm 9.2.3]`): `froberg_polyReg_le_one` (`Froberg.lean`).
- **Terai–Hibi linear-strand criterion** (`[TH, Lem 2.1]`): `terai_hibi_polyBetti_linearStrand_eq_zero_iff` (`TeraiHibi.lean`).
- **Costa–Haeusler–Laber–Nogueira vertex-cover lower bound** (`[CHLN, Thm 2.2]`): `ceil_two_mul_sqrt_sub_two_le_tauMax` (`MinVertexCover.lean`, with the standard no-isolated-vertices hypothesis).
- **Hà–Van Tuyl co-chordality of gapfree chordal graphs** (`[HV, Cor 6.9]`): `IsGapfree.isChordal_compl` (`Defs.lean`).
- **Hà–Hibi projective-dimension, square-order uniqueness, and realization results** (`[MAXMIN, Cor 4.2, Thm 5.4, Thm 5.5]`): `tauMax_le_polyPd` (`Syzygy.lean`), `iso_corona_top_bot_of_tauMax_eq_two_mul_sub_two` and `gammaGraph_*` (`MinVertexCover.lean`), and `gammaGraph_polyPd_eq` (`Connectivity.lean`).
- **Fiedler's inequality** (`[F73, 4.1]`): `algebraicConnectivity_le_vertexConnectivity_of_ne_top` (`Connectivity.lean`).

See [Formalization Notes](#formalization-notes) for the `n = 1` boundary guard on Theorem 1.1 and the universal-vertex deletion identity (with compiling Lean counterexamples) and a minor proof-step notation note in Theorem 2.2.

---

## Module Architecture

All paper declarations live inside `namespace Papers.arxiv_2502_07320`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.vertexConnectivity`, `SimpleGraph.IsChordal`, `SimpleGraph.algebraicConnectivity`, `SimpleGraph.edgeIdeal`, `SimpleGraph.IsMinimalVertexCover`, `SimpleGraph.corona`, `SimpleGraph.threeSunGraph`, `SimpleGraph.pathGraph`, `TauCeti.polyBetti`, `TauCeti.polyPd`, `TauCeti.polyReg`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_07320.lean` | Root umbrella module re-exporting all submodules |
| `Papers/arxiv_2502_07320/Defs.lean` | `HasNoUniversalVertex`, `IsChordalStar`, `tauMax`, `IsGapfree`, `IsGapfree.isChordal_compl`, `extEvenGraph` (`G_{2m}`), `extOddGraph` (`H_{2m+1}`), `figOneLeft`, `gammaGraph` (`Γ_j`) |
| `Papers/arxiv_2502_07320/Examples.lean` | Universal-vertex reduction (`[Nontrivial V]`), `Fin 1` counterexamples, non-chordality and connectivity of `G_{2m}` and `H_{2m+1}`, `cycleGraph n` (`n ≥ 4`) calculations, and Figure 1 six-vertex examples (`figOneLeft`, `SimpleGraph.threeSunGraph`) |
| `Papers/arxiv_2502_07320/LinearStrand.lean` | Graded edge-ring quotient `edgeRingQuotientObj`, lower-strand vanishing (`β_{i,j} = 0` for `i ≥ 1, j ≤ i`), and `polyBetti_eq_zero_iff_koszulExact` |
| `Papers/arxiv_2502_07320/TeraiHibi.lean` | `terai_hibi_polyBetti_linearStrand_eq_zero_iff`, `isVertexConnected_iff_polyBetti_linearStrand_eq_zero`, and `polyBetti_linearStrand_at_vertexConnectivity` |
| `Papers/arxiv_2502_07320/Froberg.lean` | `polyReg_coordVarIdeal_le_zero` and Fröberg's theorem `froberg_polyReg_le_one` |
| `Papers/arxiv_2502_07320/Syzygy.lean` | `cliqueComplexStanleyReisnerRingEquivEdgeRingCompl`, `polyPd_edgeRingCompl_eq_of_isChordal`, `card_sub_vertexConnectivity_eq_polyPd_add_one` (Eq. (3)), and `tauMax_le_polyPd` |
| `Papers/arxiv_2502_07320/MinVertexCover.lean` | `[CHLN, Thm 2.2]` (`ceil_two_mul_sqrt_sub_two_le_tauMax`), `[MAXMIN, Thm 5.4]` (`tauMax_corona_top_bot`, `iso_corona_top_bot_of_tauMax_eq_two_mul_sub_two`), and `[MAXMIN, Thm 5.5]` (`gammaGraph_isChordal`, `gammaGraph_isGapfree`, `gammaGraph_compl_isChordalStar`, `gammaGraph_compl_vertexConnectivity`) |
| `Papers/arxiv_2502_07320/Connectivity.lean` | Comparison bounds for `G_{2m}`/`H_{2m+1}` (`m ≥ 2`), `gammaGraph_polyPd_eq`, Theorem 1.1 (`chordalStar_vertexConnectivity_add_tauMax_compl_le`, `chordalStar_vertexConnectivity_le`, `exists_chordalStar_vertexConnectivity_eq`), Fiedler's inequality, and Corollary 1.3 (`chordalStar_algebraicConnectivity_bounds`) |
| `Papers/arxiv_2502_07320/Classification.lean` | Non-uniqueness at `n = 6` (`not_unique_iso_chordalStar_six`), `n = 4` path-graph uniqueness (`iso_pathGraph_four_of_isChordalStar_vertexConnectivity_eq_one`), and Theorem 2.2 (`exists_unique_iso_chordalStar_of_isSquare`, `exists_unique_iso_chordalStar_int_of_isSquare`) |

---

## Main Paper Results

| Source Item | Lean Declaration(s) |
| :--- | :--- |
| Universal-vertex reduction (`main.tex:258`) | `vertexConnectivity_eq_induce_compl_singleton_add_one` (`[Nontrivial V]`), `universalVertex_fin_one_counterexample` |
| Non-chordal comparison graphs `G_n`, `H_n` (`main.tex:271`) | `extEvenGraph_hasNoUniversalVertex`, `extEvenGraph_not_isChordal`, `extEvenGraph_vertexConnectivity_gt_bound`, `extOddGraph_hasNoUniversalVertex`, `extOddGraph_not_isChordal`, `extOddGraph_vertexConnectivity_gt_bound` |
| Theorem 1.1, Eq. (2) (`main.tex:286`) | `chordalStar_vertexConnectivity_add_tauMax_compl_le` |
| Theorem 1.1, upper bound (restating Eq. (1) from the Introduction; `main.tex:268, 289`) | `chordalStar_vertexConnectivity_le`, `chordalStar_vertexConnectivity_int_bounds` |
| Theorem 1.1, spectrum realization (`main.tex:290`) | `exists_chordalStar_vertexConnectivity_eq`, `exists_chordalStar_vertexConnectivity_int_eq` (`2 ≤ n`) |
| Eq. (3) (`main.tex:297`) | `card_sub_vertexConnectivity_eq_polyPd_add_one` |
| Example 1.2, cycle `C_n` (`main.tex:306-308`) | `cycleGraph_vertexConnectivity`, `tauMax_compl_cycleGraph`, `cycleGraph_vertexConnectivity_add_tauMax_compl` |
| Corollary 1.3 (`main.tex:322-326`) | `algebraicConnectivity_le_vertexConnectivity_of_ne_top`, `chordalStar_algebraicConnectivity_bounds`, `chordalStar_algebraicConnectivity_int_bounds` |
| Example 2.1 & Figure 1 (`main.tex:335-378`) | `six_chordalStar_bound_eq_two`, `figOneLeft_isChordalStar`, `threeSunGraph_isChordalStar`, `figOneLeft_vertexConnectivity`, `threeSunGraph_vertexConnectivity`, `isEmpty_figOneLeft_iso_threeSunGraph`, `not_unique_iso_chordalStar_six` |
| Theorem 2.2 (`main.tex:382-385`) | `iso_pathGraph_four_of_isChordalStar_vertexConnectivity_eq_one`, `compl_corona_two_one_iso_pathGraph_four`, `iso_compl_corona_of_isChordalStar_vertexConnectivity_eq`, `compl_corona_isChordalStar_and_connectivity`, `chordalStar_extremal_unique_of_isSquare`, `exists_unique_iso_chordalStar_of_isSquare`, `exists_unique_iso_chordalStar_int_of_isSquare` |

## Formalization Notes

Source checked: `main.tex` (`arXiv:2502.07320v1`, 2025; published as Tài Huy Hà and Takayuki Hibi, *"Vertex connectivity of chordal graphs"*, *Discrete Mathematics*, 2026, DOI `10.1016/j.disc.2025.114777`).

### 1. One-vertex boundary (`n = 1`) in Theorem 1.1 and universal-vertex deletion

- **Locations**: `main.tex:256`, `main.tex:258`, and `main.tex:281-291` (Theorem 1.1).
- **Discrepancy**: The Introduction (`main.tex:256`) states that the vertex count $n$ is a fixed positive integer ($n \ge 1$). When $n = 1$, the interval $0 \le \kappa \le (n - 1) - \lceil 2\sqrt{n} - 2 \rceil = 0$ permits $\kappa = 0$, so the existence assertion of Theorem 1.1 (`main.tex:290`) formally applies at $n = 1, \kappa = 0$. However, on a $1$-vertex graph, the unique vertex $v$ satisfies $\forall w \ne v,\ \{v, w\} \in E(G)$ vacuously, so $v$ is universal and no chordal$^*$ graph exists on $1$ vertex. Similarly, the universal-vertex deletion formula $\kappa(G) = \kappa(G|_{V(G)\setminus\{x\}}) + 1$ (`main.tex:258`) fails when $|V(G)| = 1$: for $G = K_1$, $\kappa(K_1) = 0$ while $\kappa(K_1|_{V(K_1)\setminus\{x\}}) = \kappa(\emptyset) = 0$, giving $0 \ne 0 + 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2502_07320.not_exists_isChordalStar_fin_one` (and `not_exists_isChordalStar_of_subsingleton`) in `Papers/arxiv_2502_07320/Examples.lean` proves `¬ ∃ G : SimpleGraph (Fin 1), IsChordalStar G`.
  - `Papers.arxiv_2502_07320.universalVertex_fin_one_counterexample` in `Papers/arxiv_2502_07320/Examples.lean` proves `(⊤ : SimpleGraph (Fin 1)).IsUniversal 0` while `(⊤ : SimpleGraph (Fin 1)).vertexConnectivity ≠ ((⊤ : SimpleGraph (Fin 1)).induce ({0}ᶜ : Set (Fin 1))).vertexConnectivity + 1`.
- **Sharp formalized hypotheses**: `exists_chordalStar_vertexConnectivity_eq` and `exists_chordalStar_vertexConnectivity_int_eq` (`Papers/arxiv_2502_07320/Connectivity.lean`) carry `2 ≤ n`, and `vertexConnectivity_eq_induce_compl_singleton_add_one` (`Papers/arxiv_2502_07320/Examples.lean`) carries `[Nontrivial V]`.

### 2. Minor typographical slip in the proof of Theorem 2.2

- **Location**: `main.tex:388` (proof of Theorem 2.2).
- **Note**: The proof writes $\mathrm{projdim}(S / I(G^c)) = \tau_{\max}(G) = \lceil 2\sqrt{n} - 2 \rceil$ before invoking `[MAXMIN, Theorem 5.4]` on a graph $H$ with $\tau_{\max}(H) = \lceil 2\sqrt{n} - 2 \rceil$. Here $\tau_{\max}(G)$ is a typographical slip for $\tau_{\max}(G^c)$, since Eq. (3) combined with `[MAXMIN, Corollary 4.2]` and `[CHLN, Theorem 2.2]` yields $\tau_{\max}(G^c) = \lceil 2\sqrt{n} - 2 \rceil$ and `[MAXMIN, Theorem 5.4]` is applied to $H = G^c$. The Lean proof of `iso_compl_corona_of_isChordalStar_vertexConnectivity_eq` (`Papers/arxiv_2502_07320/Classification.lean`) uses $\tau_{\max}(G^c) = 2m - 2$ directly.
