# On Cuts of Small Chromatic Number in Sparse Graphs (`arXiv:2510.01791v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Guillaume Aubian, Marthe Bonamy, Romain Bourneuf, Oscar Fontaine, and Lucas
Picasarri-Arrieta, *"On cuts of small chromatic number in sparse graphs"*, `arXiv:2510.01791v1`
(`arXiv:2510.01791v1`, DOI: https://doi.org/10.1016/j.disc.2026.115052).

None. No mathematical statement discrepancies were found in the compiled source.

## Source & Attribution

- **Title**: *On cuts of small chromatic number in sparse graphs*
- **Author(s)**: Guillaume Aubian, Marthe Bonamy, Romain Bourneuf, Oscar Fontaine, Lucas Picasarri-Arrieta
- **Copyright**: Copyright © 2026 Guillaume Aubian, Marthe Bonamy, Romain Bourneuf, Oscar Fontaine, Lucas Picasarri-Arrieta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01791 (`arXiv:2510.01791v1`, version `arXiv:2510.01791v1`); DOI: https://doi.org/10.1016/j.disc.2026.115052; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, claims, theorems, corollaries, and quantitative remarks of
`arXiv:2510.01791v1` (`arXiv:2510.01791v1`) are formalized in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2510_01791`:

- **Unconditional results**: Every theorem, claim, extremal construction, and quantitative remark in
  the paper — including Chen–Yu's stable-cut theorem (`thm_k_eq_two`), the
  Axenovich–Sereni–Snyder–Weber bounded-degree bi-hole upper bound (`thm_assw_bihole`), the main
  asymptotic bound
  $\ell_k \le (1 + \varepsilon)\frac{k}{2}$ (`thm_main`) with explicit
  $\Delta = \Theta(\frac{1}{\varepsilon}\ln\frac{1}{\varepsilon})$ and
  $k_0 = \Theta(\frac{1}{\varepsilon^2}\ln\frac{1}{\varepsilon})$ dependence
  (`remark_quantitative_ell_bound`), the sharp asymptotic equivalence $\ell_k \sim \frac{k}{2}$
  (`thm_main2`), the $(1 + o(1))k$-average-degree $k$-clique-separator theorem
  (`thm_clique_separator`), and the disproof of the $(k - 2)$-degenerate cut strengthening
  (`eventually_exists_counterexample_degenerate_cut`) — is proved unconditionally under standard
  Lean axioms.
- **Motivating conjectures**:
  - Conjecture 1.2 (the $3n - 6$ bipartite-cut conjecture of Bogdanov et al.) remains open in the
    literature and is formalized as the canonical open-conjecture predicate
    `SimpleGraph.BipartiteCutConjecture`; its conditional consequence $\ell_3 = 3$ is proved in
    `ell_three_eq_of_bipartiteCutConjecture`, alongside the unconditional $3n - 6$ extremal
    sharpness construction `exists_no_bipartite_cut_eq_three_mul_sub_six`.
  - Conjecture 1.3 (the general $kn - \frac{k(k+1)}{2}$ small-chromatic-cut conjecture) is
    formalized as `BoldCutConjecture`, shown conditionally to imply $\ell_k = k$
    (`ell_eq_of_boldCutConjecture`), and unconditionally disproved (`not_boldCutConjecture` and
    `eventually_exists_counterexample_boldCutConjecture`).

## Module Structure & Source Correspondence

| Module | Main Lean Declarations | Source Location (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_01791/IntroBounds.lean` | `IsAdmissibleThreshold`, `ell`, `half_le_ell`, `figGraph`, `figGraph_separator_contains_clique`, `ell_le_self`, `ell_one_eq`, `thm_k_eq_two`, `ell_two_eq`, `exists_no_bipartite_cut_eq_three_mul_sub_six`, `ell_three_eq_of_bipartiteCutConjecture`, `BoldCutConjecture`, `ell_eq_of_boldCutConjecture`, `smallest_counterexample_clique_or_bound` | §1 Introduction (`lines 120–205`, Figure 1 `\label{fig:ell_leq_k}`, Footnote 2 `line 242`) |
| `Papers/arxiv_2510_01791/ChainConstruction.lean` | `thm_assw_bihole`, `chainLayer`, `chainGraph`, `isClique_chainLayer`, `chainGraph_separator_exists_antiComplete_step`, `chainGraph_separator_contains_clique`, `claim_chainGraph_separator_chromaticNumber_ge`, `card_edgeFinset_chainGraph_le`, `averageDegree_chainGraph_le`, `claim_chainGraph_averageDegree_lt`, `exists_quantitative_assw_parameters`, `exists_assw_parameters`, `exists_large_graph_clique_separator_of_ge` | §2 Proofs (`lines 245–306`, Claims 1–2, quantitative parameter bounds) |
| `Papers/arxiv_2510_01791/MainTheorems.lean` | `isSeparator_chainLayer_one`, `exists_large_graph_with_separator_and_clique_separator`, `exists_nat_ell_le_one_add_mul_half`, `thm_main`, `remark_quantitative_ell_bound`, `tendsto_ell_div_half`, `thm_main2`, `ell_sub_half_isLittleO`, `cliqueSeparatorThreshold`, `thm_clique_separator`, `thm_clique_separator_eventually`, `eventually_ell_lt_self`, `eventually_exists_counterexample_boldCutConjecture`, `not_boldCutConjecture`, `isSubgraphDegenerate_zero_iff_isIndepSet_univ`, `isSubgraphDegenerate_one_iff_forest`, `hasSmallChromaticCut_of_separator_isSubgraphDegenerate`, `eventually_exists_counterexample_degenerate_cut`, `intended_domain_nonvacuity` | §1–§3 (`lines 207–244`, `258–311`, Remark `lines 304–306`, §3 Conclusion) |
| `Papers/arxiv_2510_01791.lean` | Umbrella module re-exporting `IntroBounds`, `ChainConstruction`, and `MainTheorems` | Entire paper (`arXiv:2510.01791v1`) |
