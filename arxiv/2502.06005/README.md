# Greedy Capsets (`arXiv:2502.06005v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Greedy capsets*
- **Author(s)**: Oliver Dawson, Oleg Shuvaev, José Felipe Voloch
- **Copyright**: Copyright © 2025 Oliver Dawson, Oleg Shuvaev, José Felipe Voloch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06005 (`arXiv:2502.06005v1`, submitted 9 February 2025); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, remarks, and examples of Dawson, Shuvaev, and Voloch's *Greedy capsets* (`arXiv:2502.06005v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or unproven assumptions.

A **capset** in an affine space over $\mathbb{F}_3$ is a subset containing no affine line. Starting from the full space and repeatedly removing a point that maximizes the positive number of lines through it contained in the remaining set until a capset is reached produces a **greedy capset**. The main theorem proves that a subset $C \subset \mathbb{F}_3^n$ is a greedy capset if and only if (for $n \ge 1$) there exists a hyperplane $H_0$ disjoint from $C$ such that the intersections $C \cap H_1$ and $C \cap H_2$ with the two parallel hyperplanes $H_1, H_2$ are recursively greedy capsets; in particular, every greedy capset in $\mathbb{F}_3^n$ has cardinality $2^n$.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2502_06005.lean`](Papers/arxiv_2502_06005/) | Top-level entry module re-exporting all formalization submodules. |
| [`Papers/arxiv_2502_06005/Defs.lean`](Papers/arxiv_2502_06005/Defs.lean) | Capsets (`IsCapset`), bridge to `Finset.IsCapSet` (`isCapset_coe_iff_finsetIsCapSet`), subset line pencils (`linesThroughIn`, `lineCountIn`), greedy steps and constructions (`IsGreedyStep`, `IsGreedyCapsetFrom`, `IsGreedyCapset`), recursive hyperplane structure (`HasGreedyStructure`), and complete capsets (`IsCompleteCapset`, `IsCompleteFinsetCapset`). |
| [`Papers/arxiv_2502_06005/HyperplaneDecomp.lean`](Papers/arxiv_2502_06005/HyperplaneDecomp.lean) | Complement line-counting identities (`lineCountIn_compl_add_image_card`, `le_lineCountIn_compl`), line-closed strict line-count advantage (`exists_gt_lineCountIn_of_subset_hyperplane`), and parallel hyperplane interleaving (`isGreedyCapsetFrom_union_iff`). |
| [`Papers/arxiv_2502_06005/GreedyStructure.lean`](Papers/arxiv_2502_06005/GreedyStructure.lean) | Hyperplane removal induction, main characterization (`main_theorem`, `main_theorem_fin`, `isGreedyCapset_iff_hasGreedyStructure`, `isGreedyCapset_iff_exists_hyperplane`, `isGreedyCapset_fin_succ_iff`), $2^n$ cardinality (`IsGreedyCapset.natCard_eq`, `IsGreedyCapset.finset_card_eq`), and non-uniqueness (`exists_ne_isGreedyCapset_fin_one`). |
| [`Papers/arxiv_2502_06005/Examples.lean`](Papers/arxiv_2502_06005/Examples.lean) | Line-closed affine span theorem (`line_closed_eq_univ_of_affineSpan_eq_top`), $(3^n - 1)/2$ line-count lemma (`card_linesThrough_point`, `card_linesThrough_fin`), greedy continuation and termination (`exists_isGreedyStep_of_not_isCapset`, `exists_greedyCapset`), $\{0,1\}^n$ greedy completeness (`isGreedyCapset_zeroOneCapset`, `isCompleteCapset_zeroOneCapset`, `zeroOneCapsetFinset_isCapSet`, `isCompleteFinsetCapset_zeroOneCapsetFinset`), and the punctured elliptic quadric $z = x^2 + y^2$ in $\mathbb{F}_3^3$ (`isCapset_ellipticQuadric`, `natCard_ellipticQuadric`, `isGreedyCapset_puncturedQuadric`, `natCard_puncturedQuadric`, `not_isCompleteCapset_puncturedQuadric`, `ellipticQuadricFinset_isCapSet`, `puncturedQuadricFinset_isCapSet`, `not_isCompleteFinsetCapset_puncturedQuadricFinset`). |

## Source-to-Lean Correspondence

| Source Item | Lean Declaration(s) |
|:--- |:--- |
| Section 2, Lemma | `Papers.arxiv_2502_06005.line_closed_eq_univ_of_affineSpan_eq_top`, `line_closed_eq_univ_of_affineSpan_eq_top_fin` |
| Section 2, Line-Count Lemma | `Papers.arxiv_2502_06005.card_linesThrough_point`, `card_linesThrough_fin` |
| Section 2, Definition | `Papers.arxiv_2502_06005.IsCapset`, `isCapset_vec_iff_add_ne_zero`, `isCapset_coe_iff_finsetIsCapSet` |
| Section 3, Definition | `Papers.arxiv_2502_06005.IsGreedyStep`, `IsGreedyCapsetFrom`, `IsGreedyCapset` |
| Section 3, Continuation, Termination & Non-Uniqueness | `Papers.arxiv_2502_06005.exists_isGreedyStep_of_not_isCapset`, `exists_greedyCapsetFrom`, `exists_greedyCapset`, `exists_ne_isGreedyCapset_fin_one` |
| Section 3, Theorem | `Papers.arxiv_2502_06005.main_theorem`, `main_theorem_fin`, `isGreedyCapset_iff_exists_hyperplane`, `isGreedyCapset_iff_hasGreedyStructure`, `IsGreedyCapset.natCard_eq`, `isGreedyCapset_fin_succ_iff`, `IsGreedyCapset.finset_card_eq` |
| Section 3, Example | `Papers.arxiv_2502_06005.zeroOneCapset`, `isGreedyCapset_zeroOneCapset`, `natCard_zeroOneCapset`, `zeroOneCapsetFinset`, `zeroOneCapsetFinset_isCapSet` |
| Section 3, Definition & completeness of $\{0,1\}^n$ | `Papers.arxiv_2502_06005.IsCompleteCapset`, `IsCompleteFinsetCapset`, `isCompleteCapset_zeroOneCapset`, `isCompleteFinsetCapset_zeroOneCapsetFinset` |
| Section 3, Example | `Papers.arxiv_2502_06005.ellipticQuadric`, `isCapset_ellipticQuadric`, `natCard_ellipticQuadric`, `puncturedQuadric`, `isGreedyCapset_puncturedQuadric`, `natCard_puncturedQuadric`, `not_isCompleteCapset_puncturedQuadric`, `ellipticQuadricFinset_isCapSet`, `puncturedQuadricFinset_isCapSet`, `not_isCompleteFinsetCapset_puncturedQuadricFinset` |
