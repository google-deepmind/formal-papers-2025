# Identifiability of VAR(1) Model in a Stationary Setting (`arXiv:2504.03466v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Bixuan Liu**, *"Identifiability of VAR(1) model in a stationary setting"*, `arXiv:2504.03466v4` (updated 2026-06-25), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This directory formalizes the definitions, algorithms, lemmas, propositions, theorems, concrete benchmark examples, and ecological network applications of `arXiv:2504.03466v4` inside `namespace Papers.arxiv_2504_03466`, using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for directed graphs and strongly connected components (`Digraph`, `Digraph.SCC`), rooted spanning trees (`Digraph.IsRootedTree`), matrices and Kronecker products (`Matrix`, `⊗ₖ`), Schur complements, complexified spectral radius (`spectralRadius ℂ`), matroids (`Matroid`, `Matrix.colMatroid`), and affine Zariski topological Krull dimension (`MvPolynomial.zariskiClosure`, `AlgebraicGeometry.affineZariskiTopology`, `topologicalKrullDim`):

1. **Stationary `VAR(1)` parametrization & Jacobian structure (Sections 1–3, Appendices)**:
   - Parameter space `interactionSpace G` (`ρ(Λ) < 1` and graph support `SupportedOn G`), stationary covariance map `sigmaOf` solving the discrete Lyapunov equation `Σ = Λᵀ Σ Λ + ω I`, model `var1Model G` (Definition 1, Remark 1), and polynomial/rational coordinate representation (`sigmaNumPoly`, `sigmaDenomPoly`, `sigmaOf_eq_eval_div`).
   - Lebesgue nullity of the locus where `I - Λ ⊗ Λ` is non-invertible (`measure_nonInvertible_interactionSpace_eq_zero`, Proposition 9).
   - Extended and symmetric-coordinate Jacobian matrices (`extJacobian`, `jacobianMatrix`), commutation matrix `commP`, row-projection `psiProj` (Definition 9), fixed-point and closed-form formulas (`extJacobian_complete_eq` for Lemma 1, `psiProj_extJacobian_complete`, `extJacobian_eq`, `extJacobian_eq_psiProj_extBMatrix_mul_inv` for Theorem 1), and rank reduction `rank(J_G) = rank(ψ_G(B))` (`rank_jacobianMatrix_eq_rank_psiB`, Lemma 4).
2. **Maximal classes, algorithms & covariance support (Section 4, Appendices)**:
   - Source SCCs, source nodes, maximal classes (`maximalClasses`, `SameMaximalClass`, Definition 10), path/ancestor characterization (`sameMaximalClass_iff_path`), source-SCC uniqueness (`existsUnique_sourceSCC_of_mem_maximalClasses`, Proposition 2), vertex coverage (`exists_mem_maximalClasses_of_vertex`), and rooted spanning trees (`exists_rootedSpanningTree_induce_maximalClass`, Proposition 8).
   - Maximal-class and graph-reconstruction algorithms (`computeMaximalClasses`, `reconstructGraphs`, `mem_reconstructGraphs_iff`, `maximalClasses_eq_sigmaSupport_sdiff` for Proposition 3) and generic support characterizations of `Σ`, `Σ Λ`, and columns of `J_G` (`measure_compl_genericInteractionSet_eq_zero` for Lemma 2, `sigmaOf_eq_zero_iff_not_sameMaximalClass` for Theorem 2, `sigmaOf_mul_eq_zero_iff_not_sameMaximalClass` for Lemma 3, `jacobianMatrix_col_eq_zero_iff_not_sameMaximalClass` for Proposition 4).
3. **Algebraic dimension, Jacobian matroids & generic identifiability (Sections 2.2–2.3, Section 5, Appendices)**:
   - Zariski algebraic model dimension `covAlgDim`, symbolic Jacobian matroid `jacobianMatroid` (Definitions 5–8), generic rank equality `covAlgDim (var1Model G) = modelDim G` (`covAlgDim_var1Model_eq_modelDim`), and Jacobian rank bounds (`card_le_rank_jacobianMatrix_and_le_min`, `card_le_modelDim_and_le_min`, Proposition 5).
   - Global and generic identifiability (`GloballyIdentifiable`, `GenIdentifiableMin`, `GenIdentifiableMax`, Definitions 2–4), unequal-dimension identifiability (`covAlgDim_inter_lt_max_of_ne`, Section 2.2), Jacobian-matroid dimension drop and equal-dimension identifiability (`covAlgDim_inter_var1Model_lt_min_of_jacobianMatroid_sdiff` and `genIdentifiable_of_eq_dim_of_jacobianMatroid_sdiff` for Proposition 1), and main maximal-class identifiability theorems (`genIdentifiable_of_eq_dim_of_maximalClasses_ne` for Theorem 3, `genIdentifiable_of_incomparable_sameMaximalClass` for Theorem 4).
   - Exact generic Jacobian rank and algebraic dimension `min(n_r, n_c')` for graphs without multi-edges (`ae_rank_jacobianMatrix_eq_min`, `modelDim_eq_min_of_noMultiEdges`, `covAlgDim_var1Model_eq_min_of_noMultiEdges`, Theorem 5) via Schur-complement reductions `bGMatrix` (`n_r ≤ n_c'`, Lemmas 5–8) and `bGPrimeMatrix` (`n_r > n_c'`, Lemmas 9–10), plus edge-count identifiability (`genIdentifiableMax_of_noMultiEdges_edgeCount_inj`).
4. **Worked examples & ecological network applications (Sections 2–6, Appendices)**:
   - Global non-identifiability and complete precision matrix `Σ⁻¹` (`not_globallyIdentifiable_exampleGlobalNonIden`, `precision_complete_exampleGlobalNonIden`, `approx_exampleGlobalLambda2_and_sigma`, Example 1), worked examples (`indepFinsets_exampleLinearMatroidMatrix` for Example 2, `kronecker_one_mul_commP` for Example 3, `extJacobian_exampleExtJacFinThree` for Example 4, `eq_exampleVeeFinThree_iff_maximalClasses`, `genIdentifiable_exampleMCIden`, `modelDim_exampleDimFinFive`, `bGMatrix_examplePathFinThree`, `genIdentifiableMax_exampleFamilyFinFour`, `topologicalKrullDim_affineRealOne`), directed bipartite identifiability with prior classification (`genIdentifiableMax_of_isDirectedBipartite`, Proposition 6) vs. failure without prior classification (`not_genIdentifiableMax_unclassifiedBipartiteFinTwo`, `unclassified_ambiguity_exampleTrophicFinTen`), unique resource per maximal class (`existsUnique_resource_of_mem_maximalClasses_isDirectedBipartite`), and network covariance resilience (`sigmaOf_eq_zero_of_pairwise_disjoint_maximalClasses` for Proposition 7, `maximalClasses_exampleEcoNetA`, `maximalClasses_exampleEcoNetB`, `exists_sigmaOf_exampleEcoNetB_ne_zero`; see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section | Lean Module(s) |
|:--- |:--- |
| Section 1 & Section 2.1 (Definition 1, Remark 1, Appendix on rational parametrization) | `Papers/arxiv_2504_03466/Model.lean`, `Papers/arxiv_2504_03466/Applications.lean` |
| Section 2.2–2.3 (Definitions 2–8, Proposition 1, Examples 1–2, Appendix on Zariski topology) | `Papers/arxiv_2504_03466/Identifiability.lean`, `Papers/arxiv_2504_03466/Applications.lean`, `Papers/arxiv_2504_03466/Examples.lean`, `PaperLib/AlgebraicGeometry/Variety/RationalImageDim.lean` |
| Section 3 (Lemma 1, Definition 9, Theorem 1, Examples 3–4, Proposition 9 in Appendix) | `Papers/arxiv_2504_03466/Model.lean`, `Papers/arxiv_2504_03466/Examples.lean` |
| Section 4.1 (Definitions 10–11, Proposition 2, Example 5, Proposition 8 & algorithms in Appendix) | `Papers/arxiv_2504_03466/MaximalClasses.lean`, `Papers/arxiv_2504_03466/Applications.lean` |
| Section 4.2 (Lemma 2, Theorem 2, Proposition 3, Lemma 3, worked example & Appendices) | `Papers/arxiv_2504_03466/CovarianceSupport.lean`, `Papers/arxiv_2504_03466/Examples.lean` |
| Section 5.1 (Proposition 4, Lemma 4, Proposition 5, Theorems 3–4, worked example) | `Papers/arxiv_2504_03466/Model.lean`, `Papers/arxiv_2504_03466/CovarianceSupport.lean`, `Papers/arxiv_2504_03466/Identifiability.lean`, `Papers/arxiv_2504_03466/Applications.lean` |
| Section 5.2–5.3 (Theorem 5, Lemmas 5–8, worked examples, Lemmas 9–10 in Appendix) | `Papers/arxiv_2504_03466/MaximalClasses.lean`, `Papers/arxiv_2504_03466/SchurSupport.lean`, `Papers/arxiv_2504_03466/ModelDimension.lean`, `Papers/arxiv_2504_03466/Identifiability.lean`, `Papers/arxiv_2504_03466/Applications.lean`, `Papers/arxiv_2504_03466/Examples.lean` |
| Section 6 (Propositions 6–7, ecological network illustrations) | `Papers/arxiv_2504_03466/MaximalClasses.lean`, `Papers/arxiv_2504_03466/Applications.lean`, `Papers/arxiv_2504_03466/Examples.lean` |

## Formalization Notes

Notes on mathematical discrepancies encountered while formalizing Bixuan Liu, *"Identifiability of VAR(1) model in a stationary setting"*, `arXiv:2504.03466v4` (`main.tex`, updated 2026-06-25).

### 1. Section 6.3 Proposition 7: Disjoint Maximal Classes When Three or More Maximal Classes Exist

- **Source location**: Section 6.3, Proposition 7 (`main.tex`, `arXiv:2504.03466v4`).
- **Source statement**: *"If two maximal classes are disjoint, the nodes from one maximal class are completely unrelated to the ones from the other."*
- **Discussion**:
  - For directed reachability, disjointness of two maximal classes `M₁, M₂ ∈ maximalClasses G` unconditionally precludes directed paths in either direction between `u ∈ M₁` and `v ∈ M₂` (`Papers.arxiv_2504_03466.no_directed_path_of_disjoint_maximalClasses`).
  - For stationary `VAR(1)` covariance (`Σ_{uv} = 0`), by Theorem 2, `Σ_{uv} = 0` holds generically if and only if `u` and `v` share **no** maximal class in `G`. When `G` has only two maximal classes (as in Network `A` of Section 6.3), `M₁ ∩ M₂ = ∅` indeed implies `Σ_{uv} = 0` for all `u ∈ M₁` and `v ∈ M₂`. However, when `G` has three or more maximal classes, two disjoint maximal classes `M₁` and `M₂` can both intersect a third maximal class `M₃`, inducing nonzero stationary covariance between nodes of `M₁` and `M₂` via their common ancestor in `M₃`.
- **Lean counterexample**: `Papers.arxiv_2504_03466.exists_fin_five_disjoint_maximalClasses_sigmaOf_ne_zero` (in `Papers/arxiv_2504_03466/Examples.lean`, building on `Papers.arxiv_2504_03466.exists_fin_five_disjoint_maximalClasses_sameMaximalClass` in `Papers/arxiv_2504_03466/MaximalClasses.lean`). On the 5-node digraph `exampleResilienceFinFive` (`0 → 1`, `2 → 1`, `2 → 3`, `4 → 3` plus all self-loops, satisfying both `HasSelfLoops` and `NoMultiEdges`), `M₁ = {0, 1}` and `M₂ = {3, 4}` are disjoint maximal classes, yet `M₃ = {1, 2, 3}` is a third maximal class overlapping both and yielding `sigmaOf Λ 1 1 3 ≠ 0` for `Λ ∈ interactionSpace exampleResilienceFinFive`.
- **Formalized statement**: `Papers.arxiv_2504_03466.sigmaOf_eq_zero_of_pairwise_disjoint_maximalClasses` (in `Papers/arxiv_2504_03466/Applications.lean`, building on `Papers.arxiv_2504_03466.not_sameMaximalClass_of_pairwise_disjoint`), which requires `M₁ ∈ maximalClasses G` to be disjoint from **every** other maximal class `M' ∈ maximalClasses G` (automatically satisfied in the two-class setting of Network `A`, verified in `Papers.arxiv_2504_03466.sigmaOf_exampleEcoNetA_block_zero`).

### 2. Proof Witness `Λ₀ = 2 I_n` vs. Stationary Spectral-Radius Constraint `ρ(Λ) < 1`

- **Source location**: Proof of Proposition 9 (Appendix), Proof of Lemma 8 (Section 5.2), and Proof of Lemma 10 (Appendix) in `arXiv:2504.03466v4`.
- **Source proof step**: Evaluates polynomial/rational determinants at `Λ₀ = 2 I_n` (or edge weights equal to `2` on self-loops and triplet arcs) while stating `Λ₀ ∈ M_G`.
- **Discussion**: Section 2.1 defines `M_G = {Λ ∈ M_n(ℝ) | ρ(Λ) < 1 and λ_{ij} = 0 if (i, j) ∉ E_G}`. For `n ≥ 1`, `ρ(2 I_n) = 2 ≥ 1`, so `2 I_n ∉ M_G`. Because real-analytic polynomial zero sets on connected open domains vanish identically whenever they have positive Lebesgue measure, the conclusions of Proposition 9, Lemma 8, and Lemma 10 are unaffected, and replacing `2` by a contractive weight such as `1/2` (or small `ε ∈ (0, 1/4)`) keeps the witness inside `M_G`.
- **Counterexample and formalization**: `Papers.arxiv_2504_03466.two_smul_one_notMem_interactionSpace` and `Papers.arxiv_2504_03466.half_smul_one_mem_interactionSpace` (in `Papers/arxiv_2504_03466/Examples.lean`), alongside unconditional proofs of Proposition 9 (`measure_nonInvertible_interactionSpace_eq_zero`), Lemma 8 (`measure_setOf_bGMatrix_det_eq_zero`), and Lemma 10 (`measure_setOf_bGPrimeMatrix_det_eq_zero`).

## Source & Attribution

- **Title**: *Identifiability of VAR(1) model in a stationary setting*
- **Author(s)**: Bixuan Liu
- **Copyright**: Copyright © 2026 Bixuan Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03466v4 (`arXiv:2504.03466v4`); arXiv math.ST (2025, updated 2026-06-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
