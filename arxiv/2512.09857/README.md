# On ortho and disjointly compact operators acting to Fréchet spaces (`arXiv:2512.09857`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Svetlana Gorokhova's preprint *"On ortho and disjointly compact operators acting to Fréchet spaces"* (`arXiv:2512.09857v1`, submitted 2025-12-10, updated 2025-12-11; source file `d-and-ortho-compact-arXiv-11-12-2025.tex`), proved completely in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

All paper-specific definitions, predicates, theorems, benchmarks, and counterexamples reside in `namespace Papers.arxiv_2512_09857` and are re-exported by [`Papers/arxiv_2512_09857.lean`](Papers/arxiv_2512_09857/).

## Formalization Notes

None.

All formalizable statements in Svetlana Gorokhova, *"On ortho and disjointly compact operators acting to Fréchet spaces"* (`arXiv:2512.09857v1`, submitted 2025-12-10, updated 2025-12-11, `d-and-ortho-compact-arXiv-11-12-2025.tex`), hold as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular, the metrizable locally convex generalization noted at the end of Section 3 holds verbatim for Hausdorff metrizable locally convex codomains without completeness (`orthonormal_compact_set_metrizable_tfae` and `orthonormal_compact_op_metrizable_tfae`).

## Source & Attribution

- **Title**: *On ortho and disjointly compact operators acting to Frechet spaces*
- **Author(s)**: Svetlana Gorokhova
- **Copyright**: Copyright © 2025 Svetlana Gorokhova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09857 (`arXiv:2512.09857v1`, submitted 2025-12-10, updated 2025-12-11, `d-and-ortho-compact-arXiv-11-12-2025.tex`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Highlights

- **Axiom profile**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; unconditional throughout.
- **Full compiled-TeX coverage**: Every formalizable definition, proposition, lemma, corollary, theorem, and counterexample in Sections 2–4 of `arXiv:2512.09857` is formalized using canonical Mathlib, `TauCeti`, and `PaperLib` carriers (`InnerProductSpace ℝ H`, `WeakSpace ℝ H`, `WithSeminorms`, `IsFrechetSpace ℝ F`, `lp`, and solid normed Riesz / Banach lattices).
- **Metrizable locally convex generalization without completeness**: In Section 3, both the set-of-operators criterion (Theorem 3.1) and the single-operator criterion (Theorem 3.2) hold literally with relative compactness `IsCompact (closure ...)` (and `IsCompactOperator T`) for any Hausdorff metrizable locally convex codomain `Y`, proved via uniform completion `UniformSpace.Completion Y`, alongside explicit `TotallyBounded` and `seminormDist` formulations.

## Section-to-Module Mapping

| Source Reference | Topic / Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 2, Proposition 2.1 (and Section 3 remark) | Orthonormal compactness of `T : H →ₗ[ℝ] X` (Hilbert to Banach), deduced from Theorem 3.2 | `OrthonormalCompactOperators.lean`: `isCompactOperator_banach_tfae` |
| Section 2, Halmos counterexamples | Halmos diagonal (`ℓ² → ℓ²`) and single-basis block-projection counterexamples | `OrthonormalCompactOperators.lean`: `halmos_not_compact_of_orthonormal_seq_bounded`, `exists_bounded_basis_compact_not_isCompactOperator` |
| Section 2, Proposition 2.2 | Boundedness of `T : H →ₗ[ℝ] X` iff bounded along orthonormal sequences | `Preliminaries.lean`: `isBounded_image_closedBall_iff_orthonormal`, `continuous_iff_isBounded_orthonormal` |
| Section 2, Theorem 2.1 | Topological boundedness of `𝒯 : Set (H →ₗ[ℝ] Y)` and equi-`p`-continuity | `Preliminaries.lean`: `IsTopologicallyBoundedSet`, `seminormDist`, `IsEquiSeminormDistContinuous`, `isTopologicallyBoundedSet_tfae`, `isTopologicallyBoundedSet_metrizable_tfae` |
| Section 2, Corollary 2.1 | Topological boundedness of `T : H →ₗ[ℝ] Y` along orthonormal bases / sequences | `Preliminaries.lean`: `IsTopologicallyBoundedOp`, `isTopologicallyBoundedOp_hilbert_tfae` |
| Section 2, Lemma 2.1 | Subsequence with vanishing off-diagonal inner products from weakly null sequence | `Preliminaries.lean`: `exists_subseq_inner_tendsto_zero_of_weaklyNull` |
| Section 3, Theorem 3.1 (and Section 3 remark) | Relative compactness of `𝒯(B_H)` for `𝒯 : Set (H →ₗ[ℝ] F)` (Fréchet and Hausdorff metrizable LCS) | `OrthonormalCompact.lean`: `orthonormal_compact_set_frechet_tfae`, `orthonormal_compact_set_withSeminorms_tfae`, `orthonormal_compact_set_metrizable_tfae`, `orthonormal_compact_set_withSeminorms_metrizable_tfae`, `orthonormal_compact_set_totallyBounded_metrizable_tfae` |
| Section 3, Theorem 3.2 (and Section 3 remark) | Compactness of `T : H →ₗ[ℝ] F` via `p`-nullity along orthonormal and bounded orthogonal sequences (Fréchet and Hausdorff metrizable LCS) | `OrthonormalCompactOperators.lean`: `orthonormal_compact_op_frechet_tfae`, `orthonormal_compact_op_withSeminorms_tfae`, `orthonormal_compact_op_metrizable_tfae`, `orthonormal_compact_op_withSeminorms_metrizable_tfae`, `orthonormal_compact_op_totallyBounded_metrizable_tfae` |
| Section 3 benchmarks & boundary witnesses | Coordinate inclusion `ℓ²(ℕ, ℝ) → (ℕ → ℝ)` and `TotallyBounded` vs `IsCompact (closure ...)` in incomplete normed space | `OrthonormalCompactOperators.lean`: `frechet_seq_space_inclusion_compact`, `not_isCompact_closure_of_totallyBounded_incomplete_metrizable` |
| Section 4, Definition 4.1 | Disjoint sets/sequences, `d`-compact and `d`-weakly compact operators | `DisjointCompact.lean`: `IsDisjointSet`, `IsDisjointBoundedSeq`, `IsDisjointlyCompact`, `IsDisjointlyWeaklyCompact` |
| Section 4, Proposition 4.1 | Characterization of `d`-compact operators `T : E →ₗ[ℝ] X` on normed Riesz spaces / Banach lattices | `DisjointCompact.lean`: `isDisjointlyCompact_banach_tfae` |
| Section 4, Theorem 4.1 | Collective `d`-compactness for `𝒯 : Set (E →ₗ[ℝ] F)` and `𝒯 : Set (E →L[ℝ] F)` into Fréchet spaces | `DisjointCompact.lean`: `disjoint_compact_set_frechet_tfae`, `disjoint_compact_set_clm_frechet_tfae`, `disjoint_compact_set_withSeminorms_tfae` |
| Section 4 benchmarks | Non-vacuity and sharpness on `ℓ²(ℕ, ℝ)` (`lpTwoRankOneCLM` rank-one projection vs identity) | `DisjointCompact.lean`: `lpTwoRankOneCLM`, `disjoint_compact_lpTwo_benchmark`, `not_isDisjointlyCompact_id_lpTwo` |
