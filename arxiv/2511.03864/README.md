# Induced matching treewidth and tree-independence number, revisited (`arXiv:2511.03864v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Induced matching treewidth and tree-independence number, revisited** by
Noga Alon, Martin Milanič, and Paweł Rzążewski (`arXiv:2511.03864v1`, compiled source
`main.tex`).

## Source & Attribution

- **Title**: *Induced matching treewidth and tree-independence number, revisited*
- **Author(s)**: Noga Alon, Martin Milanič, Paweł Rzążewski
- **Copyright**: Copyright © 2025 Noga Alon, Martin Milanič, Paweł Rzążewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03864 (`arXiv:2511.03864v1`); arXiv cs.DM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None of the paper's proved
  theorems depend on any open conjecture. The Section 5 open questions (`\label{question2}`, its
  induced-biclique-number reformulation, and `\label{question3}`) are stated as canonical `Prop`
  definitions in `PaperLib.Combinatorics.GraphMinor.TreeIndependence`
  (`SimpleGraph.InducedMatchingTreewidthPolyBicliqueConjecture`,
  `SimpleGraph.InducedMatchingTreewidthBicliqueNumPolyConjecture`, and
  `SimpleGraph.InducedMatchingTreewidthPolyChiBoundedConjecture`) and appear only as explicit
  hypotheses in the Section 5 conditional-consequence lemmas and equivalence recalls.

## Scope and Verification

All definitions, claims, lemmas, corollaries, and theorems in `arXiv:2511.03864v1` are formalized
and verified in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axioms:

- **Section 1 & Section 4**:
  Proves that for every fixed integer $t \ge 1$, every finite induced-$K_{t,t}$-free graph $G$ with
  induced matching treewidth $\mathrm{tree\text{-}\mu}(G) \le \mu$ ($\mu \ge 1$) satisfies
  $\mathrm{tree\text{-}\alpha}(G) < \mathsf{K}(\mu, t) = \mathcal{O}_t(\mu^{3t^2+1})$
  (`treeIndepNum_lt_treeAlphaBound`, `treeIndepNum_le_poly_of_bicliqueFree`,
  `maxTreeIndepNumBicliqueFree_isBigO`), along with the qualitative corollary of Abrishami et al.
  (`exists_treeIndepNum_bound_of_bicliqueFree`) and complete proofs of Claims 4.1–4.5.
- **Section 2**: Formalizes tree-independence number
  (`SimpleGraph.treeIndepNum`), induced matching treewidth (`SimpleGraph.inducedMatchingTreewidth`),
  induced biclique number (`SimpleGraph.inducedBicliqueNum`), the inequality
  $\mathrm{tree\text{-}\mu}(G) \le \mathrm{tree\text{-}\alpha}(G)$, chordal characterization
  ($\mathrm{tree\text{-}\alpha}(G) \le 1 \iff G$ is chordal), complete-bipartite separation
  ($\mathrm{tree\text{-}\mu}(K_{t,t}) = 1$ vs. $\mathrm{tree\text{-}\alpha}(K_{t,t}) = t$),
  induced-biclique lower bound (`inducedBicliqueNum_le_treeIndepNum`), and existence of a
  half-balanced separator bag in every finite tree decomposition
  (`SimpleGraph.IsTreeDecomposition.exists_bag_isHalfBalancedSeparator`) in
  `PaperLib.Combinatorics.GraphMinor.TreeIndependence` with 1-to-1 recalls in
  `PrelimsAndCorollaries.lean`.
- **Section 3**: Proves the symmetric Kővári–Sós–Turán theorem
  (`\label{thm:kst}`, `kovari_sos_turan`), its threshold corollary (`\label{cor:kst}`,
  `card_edgeFinset_le_rpow_of_ge_kstThreshold`, `exists_kst_threshold`), Turán's average-degree
  independent-set bound (`\label{lem:extractis}`, `turan_indepNum_bound`,
  `exists_indepSet_of_edgeFinset_le`), polynomial induced-matching extraction in bipartite graphs
  (`\label{lem:extract-induced-matching}`, `extract_induced_matching_of_bipartite`,
  `exists_extract_induced_matching`), and polynomial simultaneous independent-set extraction in
  $K_{t,t}$-free graphs (`\label{lem:extract-independent-set}`, `extract_independent_set`,
  `exists_extract_independent_set`).
- **Section 5**: Proves $\mathrm{tree\text{-}\mu}(G) < t$ for $tK_2$-free
  graphs, the probabilistic existence of $K_{t,t}$-free and $tK_2$-free bipartite graphs with
  $\mathrm{tree\text{-}\alpha}(G) = 2^{\Omega(t)}$ (`\label{lem:nopoly}`,
  `exists_bipartite_bicliqueFree_matchingFree_treeIndepNum_ge`,
  `exists_bicliqueFree_matchingFree_exp_treeIndepNum`), impossibility of two-variable polynomial
  bounds in $(\mu, t)$ (`not_exists_two_var_poly_treeIndepNum_bound`,
  `not_exists_bivariate_poly_treeIndepNum_bound`), sharpness remarks for $\mathsf{M}(s, t)$
  (`not_exists_two_var_poly_matching_extraction_bound`,
  `not_exists_bivariate_poly_matching_extraction_bound`) and $\mathsf{N}(s, s, 2)$
  (`exists_bicliqueFree_pair_indepSets_no_common_indepSet`,
  `rpow_div_six_lt_extract_indep_diag`, `not_exists_poly_extract_indep_diag_bound`), and the
  Section 5 open questions (`\label{question2}`, its induced-biclique-number reformulation and
  equivalence `question2_iff_bicliqueNum_question`, and `\label{question3}`).

## Module Overview

- [`Papers/arxiv_2511_03864.lean`](Papers/arxiv_2511_03864/): Top-level module re-exporting all
  paper modules under `namespace Papers.arxiv_2511_03864`.
- [`AuxiliaryLemmas.lean`](Papers/arxiv_2511_03864/AuxiliaryLemmas.lean): Section 3 Kővári–Sós–Turán, Turán, and
  polynomial Ramsey-type extraction lemmas.
- [`TreeDecompClaims.lean`](Papers/arxiv_2511_03864/TreeDecompClaims.lean): Section 4 light/heavy vertex partition,
  refined tree decomposition $\mathcal{T}'$, and Claims 4.1–4.5.
- [`MainTheorem.lean`](Papers/arxiv_2511_03864/MainTheorem.lean): Sections 1 and 4 polynomial upper bound
  $\mathrm{tree\text{-}\alpha}(G) = \mathcal{O}_t(\mu^{3t^2+1})$,
  qualitative corollary, and `cycleGraph 5` witness.
- [`LowerBoundAndQuestions.lean`](Papers/arxiv_2511_03864/LowerBoundAndQuestions.lean): Section 5 probabilistic
  $2^{\Omega(t)}$ lower bound, sharpness results, and open-problem
  connections.
- [`PrelimsAndCorollaries.lean`](Papers/arxiv_2511_03864/PrelimsAndCorollaries.lean): 1-to-1 Section 1, 2, and 5 recalls
  of canonical width-parameter properties (`inducedBicliqueNum_le_treeIndepNum`,
  `question2_iff_bicliqueNum_question`) and genuine bivariate `MvPolynomial (Fin 2) ℝ` and
  diagonal $\mathsf{N}(s, s, 2)$ lower-bound corollaries.
- `## Formalization Notes`: Formalization notes record.
