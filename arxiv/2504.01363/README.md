# Embedding Higman-Thompson Groups of Unfolding Trees into the Leavitt Path Algebras

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Author**: Roman Gorazd
* **Title**: *Embedding Higman-Thompson groups of unfolding trees into the Leavitt path algebras*
* **Source**: [`arXiv:2504.01363v3`](https://arxiv.org/abs/2504.01363) (`math.RA`, 2025-09-14)
* **Source License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
* **Lean Namespace**: `Papers.arxiv_2504_01363`

> **Notice on Refuted Intermediate Claim:** The basis-equality conclusion $B = C$ in Lemma 10 (`ch4-lem8`, `main.tex:532`, `arXiv:2504.01363v3`) does not hold under all standing hypotheses (`Papers.arxiv_2504_01363.erratum_lem8_basis_eq_false` and `Papers.arxiv_2504_01363.erratum_lem8_nonzero_unitary_basis_eq_false`; see `## Formalization Notes` below). All downstream results (Lemma 12 `ch4-lem10`, Theorem 1 `ch4-thm2`, Corollary 1, Lemma 13 `ch4-lem11`, and Theorem 2) remain mathematically true and are proved unconditionally via common basis refinement, length expansion, and $\mathbb{Z}$-grading degree-$0$ projection (with Lemma 11 `ch4-lem9` also proved independently).

## Source & Attribution

- **Title**: *Embedding Higman-Thompson groups of unfolding trees into the Leavitt path algebras*
- **Author(s)**: Roman Gorazd
- **Copyright**: Copyright © 2025 Roman Gorazd (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.01363 (`arXiv:2504.01363v3`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and graph reduction moves in `arXiv:2504.01363v3` (`main.tex`, lines 1–755), including the TikZ diagram in Figure 1:

1. **Unfolding trees and Higman-Thompson groups (Section 2)**:
   * Rooted paths `RootedPath V r`, prefix order `IsPrefix` (`≼ₚ`), unfolding tree `UnfoldingTree V r` (`Quiver.Arborescence`), cofinite subspaces `IsCofiniteSubspace`, finite maximal bases `MaximalBasis V r`, structural induction on finite maximal bases (`MaximalBasis.induction`), and common refinements (`MaximalBasis.exists_common_refinement`).
   * Almost automorphisms `AlmostAutRep V r` modulo agreement on a cofinite subspace, local prefix-replacement representatives `HigmanThompsonRep V r`, and the Higman-Thompson group `HigmanThompsonGroup V r` (`HT(T(G, r))`).
2. **Rooted Leavitt path algebras (Section 3 & early Section 4)**:
   * Linear independence of vertex, real-path, and ghost-path generators (`linearIndependent_pathBasisVal`, Lemma 1 `ch4-lem1.5`) via the canonical `ℤ`-grading.
   * The rooted Leavitt path algebra `RootedLeavittPathAlgebra R V r` (`L_R(G, r) = r L_R(G) r`) over any commutative ring `R`, partition of unity over finite maximal bases (`sum_rootedProj_eq_one`, Lemma 2 `ch4-lem1`), linear independence of basis-path pairs (`linearIndependent_rootedPathPair_left`, `linearIndependent_rootedPathPair_right`, Lemma 3 `ch4-lem2`), refinement spans (`mem_span_rootedPathPair_left_of_refines`, `mem_span_rootedPathPair_right_of_refines`, Lemma 4 `ch4-lem2.1`), and sharp diagonal coefficient extraction (`sum_prefix_coeff_eq_zero`, `sum_prefix_coeff_eq_zero_of_independent`, `sum_prefix_coeff_eq`, Lemma 5 `ch4-lem2.5`).
3. **Unitary embedding, orthogonal matrices, and semidirect product decomposition (Section 4)**:
   * Unitary elements `repToUnitary` (Lemma 6 `ch4-lem3`) associated to Higman-Thompson representatives, orthogonal integer basis matrix characterization (`IsOrthogonalBasisMatrix`, `basisMatrixElement_mem_unitary`, `exists_orthogonal_basisMatrix_of_mem_unitary`, Lemma 7 `ch4-lem5`), and canonical Higman-Thompson + sign decomposition (`exists_rep_signs_of_mem_unitary`).
   * Injective group homomorphism `embedHT : HigmanThompsonGroup V r →* unitary (RootedLeavittPathAlgebra R V r)` (`embedHT_injective`, Lemma 8 `ch4-lem6`, over any `[Nontrivial R]` commutative ring), normal subgroup of diagonal unitaries `diagonalUnitarySubgroup`, quotient isomorphism `quotientDiagonalUnitaryMulEquiv : unitary (RootedLeavittPathAlgebra ℤ V r) ⧸ diagonalUnitarySubgroup V r ≃* HigmanThompsonGroup V r` (Lemma 9 `ch4-lem7`), split exact sequence, and semidirect product decomposition `semidirectProductMulEquiv`.
4. **Algebraic definability of `DU(L_ℤ(G, r))`, isomorphism invariance, and graph moves (Section 4)**:
   * Symmetric elements `symmetricElements`, coefficient symmetry (`matrixLike_symmetric_coeff_symm`, Lemma 10 `ch4-lem8`; `symmetric_coeff_symm_of_basis_subset`, Lemma 11 `ch4-lem9`), algebraic characterization `mem_definableDiagonalUnitary_iff` (Lemma 12 `ch4-lem10`), and `*`-algebra isomorphism invariance `htMulEquivOfStarAlgEquiv` (Theorem 1, `ch4-thm2`).
   * Out-splitting move `G(w ↪ v)` (Abrams–Ánh–Louly–Pardo 2008, Definition 2.1 and Theorem 2.3) proved directly from the universal property of row-finite Leavitt path algebras (`outSplitStarAlgEquiv`, `outSplitHTMulEquiv`, Corollary 1).
   * Vanishing vertex move `G_v` (`vanishVertexStarAlgEquiv`, Lemma 13 `ch4-lem11`, and `vanishVertexHTMulEquiv`, Theorem 2).

## Formalization Notes

1. **Lemma 5 (`ch4-lem2.5`, `main.tex:308–329`, `arXiv:2504.01363v3`) — sharp diagonal formulation**:
   * The compiled statement asks for the full unrestricted double sum $\sum_{m \in M,\, m \preceq p} \sum_{n \in N,\, n \preceq p} k_{m,n} = 0$ (and the analogous identity $\sum_{m,n \preceq p} l_{m,n} = \sum_{m,n \preceq p} j_{m,n}$) for finite $M, N \subseteq \mathcal{W}(G, R)$ and $p$ prefix-maximal in $M \cup N$.
   * Conjugating by $p$ produces $0 = \sum_{m,n \preceq p,\, p = mr = ns} k_{m,n} r^* s$; off-diagonal pairs ($m \neq n$) contribute non-empty suffixes $r^* s$ of nonzero $\mathbb{Z}$-grading, whereas only diagonal terms $m = n$ yield the degree-0 vertex $T(p)$.
   * On the 2-loop rose $R_2$ over $\mathbb{Z}$ with $M = \{\varepsilon, e_1, e_2\}$, $N = \{e_1, e_1^2, e_1 e_2\}$, $x = \varepsilon e_1^* - e_1 (e_1^2)^* - e_2 (e_1 e_2)^* = 0$, and $p = e_1 e_2$, the unrestricted double sum equals $k_{\varepsilon, e_1} = 1 \neq 0$ (`Papers.arxiv_2504_01363.erratum_lem2_5_off_diagonal_nonzero`).
   * Restricting to the diagonal $m = n \in M \cap N$ gives the sharp unconditional identities `Papers.arxiv_2504_01363.sum_prefix_coeff_eq_zero` and `Papers.arxiv_2504_01363.sum_prefix_coeff_eq`, and recovers the full double sum whenever $M = N$ is prefix-independent (`Papers.arxiv_2504_01363.sum_prefix_coeff_eq_zero_of_independent`), which is the exact form used in Lemma 7 (`ch4-lem5`).

2. **Lemma 10 (`ch4-lem8`, `main.tex:532–545`, `arXiv:2504.01363v3`) — basis-equality conclusion**:
   * The compiled statement asserts that every matrix-like symmetric element $x = \sum_{b \in B,\, c \in C} k_{b,c} b c^* \in S(L_{\mathcal{R}}(G, R))$ with $T(b) \neq T(c) \implies k_{b,c} = 0$ satisfies both $B = C$ and $k_{b,c} = k_{c,b}$.
   * A symmetric matrix-like element need not determine its spanning bases $B$ and $C$, even when $x$ is unitary over $\mathbb{Z}$, every row and column of $(k_{b,c})$ is nonzero, the graph is strongly connected, and every vertex has out-degree $\ge 2$. On the 2-loop rose $R_2$ over $\mathbb{Z}$ with $B = \{e_1, e_2 e_1, e_2^2\}$, $C = \{e_2, e_1^2, e_1 e_2\}$, and the permutation matrix pairing $(e_1, e_2)$, $(e_2 e_1, e_1^2)$, $(e_2^2, e_1 e_2)$, we have $B \cap C = \emptyset$ and $x = e_1 e_2^* + e_2 e_1^* \in U(L_{\mathbb{Z}}(R_2, \mathrm{base})) \cap S(L_{\mathbb{Z}}(R_2, \mathrm{base}))$ (`Papers.arxiv_2504_01363.erratum_lem8_unitary_counterexample`, `Papers.arxiv_2504_01363.erratum_lem8_basis_eq_false`, `Papers.arxiv_2504_01363.erratum_lem8_nonzero_unitary_basis_eq_false`).
   * Coefficient symmetry $k_{b,c} = k_{c,b}$ holds when $B = C$ (`Papers.arxiv_2504_01363.matrixLike_symmetric_coeff_symm`), Lemma 11 (`ch4-lem9`) is proved in `Papers.arxiv_2504_01363.symmetric_coeff_symm_of_basis_subset`, and all downstream results (Lemma 12 `ch4-lem10`, Theorem 1 `ch4-thm2`, Corollary 1, Lemma 13 `ch4-lem11`, and Theorem 2) are proved unconditionally via common basis refinement, length expansion, and $\mathbb{Z}$-grading degree-$0$ projection.

3. **Standing hypotheses in Section 4 (`main.tex:330–749`)**:
   * Results in Section 4 (Lemma 6 `ch4-lem3` through Theorem 2) are formalized on sinkless row-finite rooted graphs (`[∀ v : V, Finite (Σ w : V, v ⟶ w)]` and `[∀ v : V, Nonempty (Σ w : V, v ⟶ w)]`), with explicit $v \neq w$ in Corollary 1 (`Papers.arxiv_2504_01363.cor1_same_vertex_non_isomorphic`) and non-sinkness of $v$ in Lemma 13 (`ch4-lem11`) and Theorem 2 (`Papers.arxiv_2504_01363.erratum_vanish_sink_non_isomorphic`, `Papers.arxiv_2504_01363.erratum_vanish_sink_not_starAlgEquiv`).
   * Lemma 8 (`ch4-lem6`, `Papers.arxiv_2504_01363.embedHT_injective`) additionally requires `[Nontrivial R]` because over the zero ring (`Subsingleton R`) the rooted Leavitt path algebra $L_R(G, r)$ is trivial and `embedHT R` collapses all elements of $\mathcal{HT}(\mathcal{T}(G, r))$ to $1$.

## Module Structure

| Module | Source Section | Main Declarations |
| --- | --- | --- |
| [`UnfoldingTree.lean`](Papers/arxiv_2504_01363/UnfoldingTree.lean) | Section 2 | `RootedPath`, `IsPrefix`, `UnfoldingTree`, `IsCofiniteSubspace`, `MaximalBasis`, `MaximalBasis.induction`, `MaximalBasis.exists_common_refinement` |
| [`HigmanThompson.lean`](Papers/arxiv_2504_01363/HigmanThompson.lean) | Section 2 | `AlmostAutRep`, `AlmostAutGroup`, `HigmanThompsonRep`, `HigmanThompsonGroup` |
| [`LeavittPathAlgebra.lean`](Papers/arxiv_2504_01363/LeavittPathAlgebra.lean) | Sections 3–4 | `linearIndependent_pathBasisVal` (Lemma 1, `ch4-lem1.5`), `RootedLeavittPathAlgebra`, `sum_rootedProj_eq_one` (Lemma 2, `ch4-lem1`), `linearIndependent_rootedPathPair_left` (Lemma 3, `ch4-lem2`), `mem_span_rootedPathPair_left_of_refines` (Lemma 4, `ch4-lem2.1`), `sum_prefix_coeff_eq_zero` (Lemma 5, `ch4-lem2.5`) |
| [`UnitaryEmbedding.lean`](Papers/arxiv_2504_01363/UnitaryEmbedding.lean) | Section 4 | `repToUnitary` (Lemma 6, `ch4-lem3`), `IsOrthogonalBasisMatrix`, `basisMatrixElement_mem_unitary`, `exists_orthogonal_basisMatrix_of_mem_unitary` (Lemma 7, `ch4-lem5`) |
| [`DiagonalUnitaries.lean`](Papers/arxiv_2504_01363/DiagonalUnitaries.lean) | Section 4 | `embedHT`, `embedHT_injective` (Lemma 8, `ch4-lem6`), `diagonalUnitarySubgroup`, `quotientDiagonalUnitaryMulEquiv` (Lemma 9, `ch4-lem7`), `semidirectProductMulEquiv` |
| [`IsomorphismInvariance.lean`](Papers/arxiv_2504_01363/IsomorphismInvariance.lean) | Section 4 | `symmetricElements`, `matrixLike_symmetric_coeff_symm` (Lemma 10, `ch4-lem8`), `symmetric_coeff_symm_of_basis_subset` (Lemma 11, `ch4-lem9`), `mem_definableDiagonalUnitary_iff` (Lemma 12, `ch4-lem10`), `htMulEquivOfStarAlgEquiv` (Theorem 1, `ch4-thm2`) |
| [`OutSplitting.lean`](Papers/arxiv_2504_01363/OutSplitting.lean) | Section 4 | `OutSplitArrow`, `outSplitQuiver`, `outSplitStarAlgEquiv`, `outSplitHTMulEquiv` (Corollary 1) |
| [`VanishingVertex.lean`](Papers/arxiv_2504_01363/VanishingVertex.lean) | Section 4 | `VanishedVertex`, `VanishedArrow`, `vanishVertexQuiver`, `vanishVertexStarAlgEquiv` (Lemma 13, `ch4-lem11`), `vanishVertexHTMulEquiv` (Theorem 2) |
| [`Examples.lean`](Papers/arxiv_2504_01363/Examples.lean) | Sections 3–4 | 2-loop rose `R_2` and Figure 1 intended-domain witnesses |
| [`Errata.lean`](Papers/arxiv_2504_01363/Errata.lean) | Sections 3–4 | Lemma 5 (`ch4-lem2.5`) counterexample, Lemma 10 (`ch4-lem8`) standard-Lean-axioms disproofs, and hypothesis sharpness proofs |
