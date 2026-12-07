# On Computational Aspects of Ordered Matching Problems (`arXiv:2511.23093`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Michal Čertík, Andreas Emil Feldmann, Jaroslav Nešetřil,
and Paweł Rzążewski, *On Computational Aspects of Ordered Matching Problems* (`arXiv:2511.23093v1`).

## Source & Attribution

- **Title**: *On Computational Aspects of Ordered Matching Problems*
- **Author(s)**: Michal Čertík, Andreas Emil Feldmann, Jaroslav Nešetřil, Paweł Rzążewski
- **Copyright**: Copyright © 2025 Michal Čertík, Andreas Emil Feldmann, Jaroslav Nešetřil, Paweł Rzążewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.23093 (`arXiv:2511.23093v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2511_23093.*`) |
|---|---|---|
| Permutation Pattern Matching `NP`-completeness | Cited `[BoseBussLubiw1993]`, §3–4 | `permutationPatternMatching_npComplete` |
| Theorem 1 (`thm:matsub`, subgraph & induced) | `main.tex:216-218` | `separatedMatchingSubgraph_npComplete`, `separatedMatchingInducedSubgraph_npComplete` |
| Corollary 1 (`SUB_<^M`, `SUB_<`) | `main.tex:254-256` | `matchingSubgraph_npComplete`, `matchingInducedSubgraph_npComplete`, `orderedGraphSubgraph_npComplete`, `orderedGraphInducedSubgraph_npComplete` |
| Theorem 2 (`thm:MatchingsHomNPC`, `Hom_<^M`) | `main.tex:280-283` | `matchingHom_npComplete` |
| Corollary 2 (`Hom_<`) | `main.tex:324-326` | `orderedGraphHom_npComplete` |
| Theorem 3 (`thm:matchfpt`) | `main.tex:338-341` | `orderedGraphToMatchingHom_mem_FPT`, `orderedGraphToMatchingHom_decidableInExpTime_one` |
| Corollary 3 (`cor:colhomommFPT`) | `main.tex:415-418` | `coloredOrderedGraphToMatchingHom_mem_FPT`, `coloredOrderedGraphToMatchingHom_decidableInExpTime_one` |
| Theorem 4 (`thm:H0FPT`) | `main.tex:430-432` | `factorHom_mem_FPT`, `factorHom_decidableInExpTime_one`, `thm_H0FPT_requires_factor_source`, `thm_H0FPT_no_universal_factor_core` |
| Corollary 4 (finding & deciding matching cores) | `main.tex:537-539` | `corollary_4_find_matching_core_in_P`, `matching_core_problem_in_P`, `graphs_with_matching_core_problem_in_P` |
| Corollary 5 (finding & deciding colored matching cores) | `main.tex:555-558` | `corollary_5_find_colored_matching_core_in_P`, `colored_matching_core_problem_in_P`, `graphs_with_colored_matching_core_problem_in_P` |

## Module Structure

- `Papers/arxiv_2511_23093/Defs.lean`: ordered graph homomorphisms, subgraph/induced embeddings,
  isomorphisms, matchings, separated graphs, cores, `H₀`-factors, multi-tape encodings, and problem
  sets.
- `Papers/arxiv_2511_23093/PermutationPatternDefs.lean`, `PermutationPatternForward.lean`,
  `PermutationPattern.lean`: self-contained proof of `NP`-completeness of
  `PermutationPatternMatching` from `Cslib.Complexity.ThreeSAT`.
- `Papers/arxiv_2511_23093/SubgraphNPC.lean`: NP verifiers for ordered subgraph/homomorphism
  problems and Section 3 (Theorem 1 and Corollary 1).
- `Papers/arxiv_2511_23093/HomNPC.lean`: Section 4 (Theorem 2 and Corollary 2).
- `Papers/arxiv_2511_23093/IntervalEqv.lean`, `MatchingCore.lean`, `ColoredIntervalEqv.lean`,
  `ColoredMatchingCore.lean`: flat bitstring interval equivalence relations, quotients, isolation
  removal, finest matching closure, single-pass collapsible-block core algorithms, and Section 6
  Corollaries 4 and 5.
- `Papers/arxiv_2511_23093/MatchingFPT.lean`: Section 5 Theorem 3 and Corollary 3 via
  `Cslib.Complexity.DecidableInExpTime.of_exhaustiveSearch`.
- `Papers/arxiv_2511_23093/FactorCore.lean`, `FactorFPT.lean`: reachability, `H₀`-factor
  recognition, collapsible copy-block core reduction, Section 5 Theorem 4, compiling source note
  counterexamples (`thm_H0FPT_requires_factor_source`, `thm_H0FPT_no_universal_factor_core`), and
  non-degenerate witnesses.

## Formalization Notes

- **Theorem 4 (`thm:H0FPT`, `main.tex:430-432`, `arXiv:2511.23093v1`)**: The theorem statement at
  `main.tex:430-432` reads *"Let $H_0$ be a fixed connected ordered core and $G$ be an ordered
  graph. Then deciding whether there exists ordered graph $H$, such that $H$ is a disjoint unions
  of the graphs $H_0$, and $G$ admits an ordered homomorphism to $H$ is fixed-parameter tractable
  with respect to $|V(H)|$."* Consistent with the surrounding text, proof, Algorithm 2, and
  Section 6 remark (`main.tex:428, 438, 453, 481, 488-498, 570`), the formalization (`FactorHom`,
  `factorHom_mem_FPT`) takes $H$ as an input ordered $H_0$-factor (so the parameter $|V(H)|$ is
  defined on the input) and assumes that $G$ is also an ordered $H_0$-factor. Without the
  $H_0$-factor hypothesis on $G$, the unique-minimal-$H_0$-factor reduction in
  `main.tex:436, 481-492` does not hold: in
  `Papers.arxiv_2511_23093.thm_H0FPT_requires_factor_source`, for the connected ordered core
  $H_0 = K_3$ (`orderedK3`) and the 3-edge ordered matching $G = 3K_2$ (`counterexSource3K2`),
  $G$ admits no ordered homomorphism to $K_3$, yet maps to two homomorphically incomparable minimal
  $K_3$-factors `counterexTargetHA` and `counterexTargetHB` on 6 vertices; furthermore,
  `Papers.arxiv_2511_23093.thm_H0FPT_no_universal_factor_core` proves that no $K_3$-factor $G'$
  at all satisfies $3K_2 \to H \iff G' \to H$ across all $K_3$-factors $H$. As noted in
  `main.tex:570-572`, classifying intermediate ordered graph classes between general `Hom_<` and
  `FactorHom` (including unrestricted $G$ with an input $H_0$-factor $H$) is left unaddressed by
  the paper.
