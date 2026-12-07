# Formalization of `arXiv:2508.21509`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia** by Partha Rana and Sriparna Bandopadhyay (`arXiv:2508.21509v1`, 2025-08-29).

All theorems, lemmas, corollaries, cited prerequisites, and sharpness/non-vacuity examples from the compiled LaTeX source (`Inertia_Combinatorially_Symmetric_Sign_Pattern.tex`) are formalized with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no extra axioms are introduced, including for all four cited external results (Lemma 2.2, Theorem 2.2 [Theorem 4.5 of Hall–Li–Wang 2001], Theorem 2.4, and Theorem 2.7). All declarations live inside `namespace Papers.arxiv_2508_21509`.

## Source & Attribution

- **Title**: *Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia*
- **Author(s)**: Partha Rana, Sriparna Bandopadhyay
- **Copyright**: Copyright © 2025 Partha Rana, Sriparna Bandopadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21509 (`arXiv:2508.21509v1`, submitted 2025-08-29, updated 2025-09-01); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2508_21509/Defs.lean` | Qualitative classes (`SignType`), matrix predicates, complex eigenvalues (`Matrix.charpoly`), inertia, refined inertia, eigenvalue frequency, consistency, repeated-eigenvalue predicates |
| `Papers/arxiv_2508_21509/GraphDefs.lean` | Underlying signed undirected graphs (`SimpleGraph`), edge signs, trees, `IsNegEdgePattern`, composite cycles `(S, σ)`, cycle/unicyclic/path-adjacent predicates, maximal signed paths, forbidden tridiagonal subpatterns `P₄, P₆, P₆', P₈'` |
| `Papers/arxiv_2508_21509/Perturbation.lean` | Lemma 2.1, Corollary 2.1, Lemma 2.2, Lemma 2.3, Theorem 2.4, Theorem 2.5, Lemma 3.1, characteristic polynomial cycle expansion via `Matrix.principalMinorSum`, continuity of roots (`TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic`), and weighted block-cycle perturbation lemmas |
| `Papers/arxiv_2508_21509/ForbiddenWitnesses.lean` | 3-term tridiagonal characteristic polynomial recurrence, even-polynomial root/inertia bridge, exact rational simple-eigenvalue witness pairs for `P₄, (P₄)_-, P₆, (P₆)_-, P₆', (P₆')_-, P₈', (P₈')_-`, and tridiagonal submatrix contiguity |
| `Papers/arxiv_2508_21509/TreePatterns.lean` | Corollary 2.2, Theorem 2.1, Theorem 2.2 (Theorem 4.5 of Hall–Li–Wang [2001]), Lemma 2.4, Theorem 2.6, Corollary 2.3 |
| `Papers/arxiv_2508_21509/GraphCombinatorics.lean` | Acyclic/tree 2-cycle structure, tridiagonal and cyclic odd-maximal-path matchings, and Lemma 3.2 |
| `Papers/arxiv_2508_21509/CycleSpanning.lean` | Lemma 3.3 (spanning composite cycles containing a given cycle under odd path-adjacent cycle distances) |
| `Papers/arxiv_2508_21509/TridiagonalPatterns.lean` | Theorem 2.3, Theorem 2.7, Theorem 2.8, Theorem 2.9, Theorem 2.10 |
| `Papers/arxiv_2508_21509/CycleGraphs.lean` | Theorem 3.1, Theorem 3.2, Theorem 3.3, Theorem 3.4 |
| `Papers/arxiv_2508_21509/SharpnessExamples.lean` | Concrete sharpness and counterexample witnesses from Sections 2–3 (Examples 2.1–2.9, including `K_{1,3}`, `K_{1,4}`, loop, and nonsingular tridiagonal witnesses) |
| `Papers/arxiv_2508_21509/CycleExamples.lean` | Concrete Section 3 examples and joint intended-domain non-vacuity witnesses (odd/even cycle, unicyclic, multi-cycle, and tridiagonal instantiations) |
| `Papers/arxiv_2508_21509.lean` | Top-level re-export module |

## Source-to-Lean Correspondence

| Paper item (`.tex` line) | Lean declaration (`Papers.arxiv_2508_21509.*`) | Module |
| :--- | :--- | :--- |
| Lemma 2.1 (L306) | `even_poly_rootMultiplicity_neg` | `Perturbation` |
| Corollary 2.1 (L314) | `odd_poly_rootMultiplicity_neg` | `Perturbation` |
| Corollary 2.2 (L323) | `IsTreePattern.count_neg_complexEigs` | `TreePatterns` |
| Lemma 2.2 (L328; [1] Lemma 1.5) | `isConsistent_of_not_allowsRepeatedRealEig` | `Perturbation` |
| Theorem 2.1 (L335) | `requiresUniqueInertia_of_tree_not_allowsRepeatedZeroReEig` | `TreePatterns` |
| Theorem 2.2 (L405; [2001] Theorem 4.5) | `symmetricTree_requiresUniqueInertia_iff`, `symmetricTree_spectral_and_rank` | `TreePatterns` |
| Lemma 2.3 (L411) | `not_requiresUniqueInertia_of_opp_sign_maxCompositeCycle` | `Perturbation` |
| Theorem 2.3 (L480) | `not_requiresUniqueInertia_of_tridiag_allowsRepeatedZeroEig` | `TridiagonalPatterns` |
| Definition 2.1 (`P_-`, L514) | `IsNegEdgePattern`, `negUpperPattern` | `GraphDefs` |
| Lemma 2.4 (L597) | `IsNegEdgePattern.complexEigs_eq_map_I`, `IsNegEdgePattern.count_I_mul_complexEigs` | `TreePatterns` |
| Theorem 2.4 (L616; [2018] Theorem 2.4) | `requiresUniqueInertia_iff_const_eigZeroReCount`, `requiresUniqueRefinedInertia_iff_const_eigZeroCount_and_eigPureImagNonzeroCount` | `Perturbation` |
| Theorem 2.5 (L621) | `not_requiresUniqueInertia_of_add_gt` | `Perturbation` |
| Theorem 2.6 (L630) | `requiresUniqueInertia_iff_isConsistent_negEdge` | `TreePatterns` |
| Corollary 2.3 (L645) | `requiresUniqueInertia_negEdge_iff_isConsistent` | `TreePatterns` |
| Theorem 2.7 (L660; [1] Theorem 2.8) | `tridiagOddMaxPathCount_le_one_of_isConsistent` | `TridiagonalPatterns` |
| Theorem 2.8 (L670) | `tridiagOddMaxPathCount_le_one_of_requiresUniqueInertia`, `not_requiresUniqueInertia_of_tridiag_two_oddMaxPaths` | `TridiagonalPatterns` |
| Theorem 2.9 (L863) | `not_requiresUniqueInertia_of_submatrix_P4_or_neg`, `not_requiresUniqueInertia_of_submatrix_P4_or_P4Neg` | `TridiagonalPatterns` |
| Theorem 2.10 (L1035) | `not_requiresUniqueInertia_of_submatrix_P6Prime_or_neg`, `not_requiresUniqueInertia_of_submatrix_P6Prime_or_P6PrimeNeg` | `TridiagonalPatterns` |
| Theorem 3.1 (L1062) | `oddCycleGraph_not_requiresUniqueInertia_of_allowsSingularity`, `oddCycleGraph_requiresUniqueInertia_of_isSignNonsingular`, `oddCycleGraph_requiresUniqueInertia_iff_isSignNonsingular` | `CycleGraphs` |
| Lemma 3.1 (L1160) | `not_requiresUniqueInertia_of_twoCycleComposites` | `Perturbation` |
| Theorem 3.2 (L1178) | `cycleGraph_not_requiresUniqueInertia` (and parts `of_oddNegEdges`, `of_allNegEdges`, `of_even_oddMaxPath`) | `CycleGraphs` |
| Lemma 3.2 (L1503) | `maxCompositeCycleLen_unicyclic_eq_add` | `GraphCombinatorics` |
| Theorem 3.3 (L1655) | `unicyclic_not_requiresUniqueInertia` (and parts `of_oddNegEdges`, `of_allNegEdges`, `of_even_oddMaxPath`) | `CycleGraphs` |
| Definition of path-adjacent cycles (L1806) | `ArePathAdjacent`, `distBetweenCycles` | `GraphDefs` |
| Lemma 3.3 (L1810) | `exists_spanning_compositeCycle_containing_cycle`, `exists_spanning_perm_containing_cycle`, `maxCompositeCycleLen_eq_card_of_odd_pathAdjacent` | `CycleSpanning` |
| Theorem 3.4 (L1928) | `multiCycle_not_requiresUniqueInertia` (and parts `of_oddNegEdges`, `of_allNegEdges`, `of_oddMaxPath`) | `CycleGraphs` |

## Formalization Notes

- Every theorem, lemma, and corollary in the compiled paper holds verbatim as stated, with zero statement repairs needed.
- In Example 2.9 (Figure 6), the printed expression for $E_4$ in $\operatorname{Ch}_B(x)$ lists $-eb$ in place of $-ed$ (the edges $\{2,3\}$ and $\{3,6\}$ share vertex $3$, whereas $\{3,6\}$ and $\{4,5\}$ are vertex-disjoint, giving $E_4 = -ac + ad - bd - ea - ed$). The Case 2 contradiction ($a < b$ from $E_2 < 0$ versus $a > b$ from $E_4 \ge 0$, since $(a-b)d \ge ac + ea + ed > 0$) and the conclusion $S_{\mathcal{P}} = (2, 4)$ both hold verbatim with the corrected $E_4$, as formalized in `SharpnessExamples.lean`.
- In Examples 2.10 (L881) and 2.11 (L888), applying Lemma 2.4 directly to the two specific witness matrices constructed for `P₄` and `P₆` maps both matrices to the same inertia (`(2, 2, 0)` and `(3, 3, 0)`, respectively) in `Q((P₄)_-)` and `Q((P₆)_-)`. The claimed existence of distinct-eigenvalue witness pairs with distinct inertias in `Q((P₄)_-)` and `Q((P₆)_-)` is nevertheless true and is proved directly in `ForbiddenWitnesses.lean` via explicit rational realizations (`exists_distinct_witness_P4Neg`, `exists_distinct_witness_P6Neg`), along with analogous realizations for `(P₆')_-` and `(P₈')_-`.
- In the 4-cycle example in Section 3 (following Theorem 3.2; L1450–1491), the displayed matrix has edge signs `(-, +, -, +)` around the 4-cycle `1-2-3-4`, which is a one-step cyclic shift of the edge signs `(+, -, +, -)` drawn in the accompanying figure; both satisfy Theorem 3.2(iii).
