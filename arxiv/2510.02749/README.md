# On $d$-distance $p$-packing domination number in strong products

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *On $d$-distance $p$-packing domination number in strong products* (`arXiv:2510.02749`, submitted 2025-10-03).

## Formalization Notes

Source checked: `submit.tex` (`arXiv:2510.02749`, submitted 2025-10-03).

1. **Typographical cycle index in the displayed inequality of Remark 6.2** (`\label{rmk:large-difference-gen}`, `submit.tex`, lines 855–864):
   - **Note**: In the text of Remark 6.2, $G_k$ is defined by gluing $k$ cycles $C_{4d+3}^j$ (line 857) and the constructed set $S'$ lies in $G_k \boxtimes C_{4d+3}$ (line 860). In the concluding displayed equation on lines 861–862, however, the cycle factor is written as $C_{4k+3}$ instead of $C_{4d+3}$:
     $$\gamma_d^d(G_k \boxtimes C_{4k+3}) \le |S'| = 3 + 5k = 3 \cdot 2k - (k - 3) = \gamma_d^d(G_k)\gamma_d^d(C_{4k+3}) - (k - 3).$$
     When $k \neq d$, $3 \cdot 2k - (k - 3) = \gamma_d^d(G_k)\gamma_d^d(C_{4k+3}) - (k - 3)$ does not generally hold; for example, at $d = 2$ and $k = 5$ ($4d + 3 = 11$, $4k + 3 = 23$), $\gamma_2^2(G_5) = 10$ and $\gamma_2^2(C_{23}) = 5$, giving $\gamma_2^2(G_5)\gamma_2^2(C_{23}) - (5 - 3) = 48 \neq 28 = 3 \cdot 2 \cdot 5 - (5 - 3)$.
   - **Lean counterexample**: `Papers.arxiv_2510_02749.remark_6_2_display_typo_counterexample` in [ArbitraryDifference.lean](Papers/arxiv_2510_02749/ArbitraryDifference.lean).
   - **Amended formalization**: `Papers.arxiv_2510_02749.remark_6_2` in [ArbitraryDifference.lean](Papers/arxiv_2510_02749/ArbitraryDifference.lean) uses $C_{4d+3}$ consistently with lines 857 and 860, proving $\gamma_d^d(G_k)\gamma_d^d(C_{4d+3}) - \gamma_d^d(G_k \boxtimes C_{4d+3}) \ge k - 3$ for all $d \ge 2$ and $k \ge 2$.

## Source & Attribution

- **Title**: *On $d$-distance $p$-packing domination number in strong products*
- **Author(s)**: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, Gang Zhang
- **Copyright**: Copyright © 2025 Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, Gang Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02749 (`arXiv:2510.02749v1`, submitted 2025-10-03); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, propositions, lemmas, theorems, corollaries, and counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Shared graph-theoretic definitions (`SimpleGraph.IsDistDominatingSet`, `SimpleGraph.IsPacking`, `SimpleGraph.IsDistPackingDomSet`, `SimpleGraph.packingDomNum`, `SimpleGraph.IsDistPerfectCode`, `SimpleGraph.IsCloseVertex`, and the canonical conjecture predicate `SimpleGraph.StrongProdPackingDomInfiniteConjecture`) together with foundational bounds and exact path/cycle evaluations reside in [PaperLib/Combinatorics/SimpleGraph/PackingDomination.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/PackingDomination.lean).
- **Open conjecture and open problems**: Conjecture 3.1 is represented by `SimpleGraph.StrongProdPackingDomInfiniteConjecture : Prop` and passed explicitly as a hypothesis to the conditional $n$-fold product equivalence `remark_3_2_piStrongProd`. Problems 6.3 and 6.4 in Section 6 are open research questions rather than theorems and are not asserted or proved.
- **Typographical note**: Remark 6.2 contains a minor typographical slip ($C_{4k+3}$ instead of $C_{4d+3}$) in its final displayed inequality; see `## Formalization Notes`.

## Section-to-Module Map

| Paper section | Source items | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| §2 Preliminaries and a general bound | Prop. 2.1, Obs. 2.2, Prop. 2.3, Thm. 2.4, Thm. 2.5 | [Preliminaries.lean](Papers/arxiv_2510_02749/Preliminaries.lean) | `proposition_2_1`, `observation_2_2_i`–`iii`, `proposition_2_3`, `theorem_2_4`, `theorem_2_5` |
| §3 Conjecture and $(d,p)$-close vertices | Conj. 3.1, Rem. 3.2, Thm. 3.3, Cor. 3.4, Cor. 3.5 | [ConjectureAndClose.lean](Papers/arxiv_2510_02749/ConjectureAndClose.lean) | `remark_3_2_*`, `theorem_3_3`, `isCloseVertex_of_ediam_le`, `isCloseVertex_of_isClique_neighborSet`, `corollary_3_4`, `IsPendantPath`, `corollary_3_5` |
| §3 Strong toruses ($\gamma_d^p = \infty$) | Thm. 3.6 | [TorusInfinity.lean](Papers/arxiv_2510_02749/TorusInfinity.lean) | `theorem_3_6`, `theorem_3_6_right` |
| §4 Strong grids and prisms | Thm. 4.1 | [GridsPrisms.lean](Papers/arxiv_2510_02749/GridsPrisms.lean) | `theorem_4_1_grid`, `theorem_4_1_prism`, `theorem_4_1` |
| §5 Strong toruses (lower bound & equality) | Thm. 5.4(i)–(iii) | [TorusLowerBound.lean](Papers/arxiv_2510_02749/TorusLowerBound.lean) | `theorem_5_4_i`, `theorem_5_4_ii`, `theorem_5_4_iii`, `theorem_5_4_iii_two_mul`, `theorem_5_4_iii_two_mul_sub_one` |
| §5 Strong toruses (gap $\ge 2$) | Thm. 5.1, Rem. 5.2, $C_N \boxtimes C_{11}$ family | [TorusMinusTwo.lean](Papers/arxiv_2510_02749/TorusMinusTwo.lean) | `theorem_5_1`, `remark_5_2_t_eq_one`, `remark_5_2_exact_c11`, `remark_5_2_infinite_family` |
| §5 Strong toruses (gap $\ge 1$) | Thm. 5.3 | [TorusMinusOne.lean](Papers/arxiv_2510_02749/TorusMinusOne.lean) | `theorem_5_3` |
| §6 Concluding results | Thm. 6.1, Rem. 6.2, $\gamma_d$ counterexamples | [ArbitraryDifference.lean](Papers/arxiv_2510_02749/ArbitraryDifference.lean) | `gluedCycles`, `gluedCycles_packingDomNum`, `theorem_6_1`, `remark_6_2`, `distDomNum_torus_minus_two`, `distDomNum_torus_minus_one`, `remark_6_2_display_typo_counterexample` |
| Umbrella export | All formalized sections | [../arxiv-2510.02749.lean](Papers/arxiv_2510_02749/) | Re-exports all modules in `Papers.arxiv_2510_02749` |
