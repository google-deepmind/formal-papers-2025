# The Impossibility of Extending the Naimark Complement

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Emily J. King and Dustin G. Mixon**, *"The impossibility of extending the Naimark complement"* (`arXiv:2504.09534`).

## Source & Attribution

- **Title**: *The impossibility of extending the Naimark complement*
- **Author(s)**: Emily J. King, Dustin G. Mixon
- **Copyright**: Copyright © 2025 Emily J. King, Dustin G. Mixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.09534 (`arXiv:2504.09534v2`, `NaimarkRev1.tex`, 2025-12-24); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and section claims of the paper (over both $\mathbb{R}$ and $\mathbb{C}$) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero unproven conjecture hypotheses. In Section 2, the background quotient identification $\mathrm{St}(d, n) / \mathrm{O}(d) \leftrightarrow \mathrm{Gr}(d, n)$ is formalized as topological homeomorphisms via `TauCeti.finiteGrassmannian`, while the fixed-rank positive-semidefinite strata `psdRankStratum ℝ n d` and `psdRankStratum ℂ n d` carry explicit smooth ($C^\infty$) boundaryless manifold structures modelled on Euclidean space.

## Mathematical Overview

For Parseval frames of $n$ vectors in $\mathbb{R}^d$ ($n > d \ge 1$), passing to Gram matrices $P = F^\top F$ identifies the $\mathrm{O}(d)$-orbit space $\mathrm{St}(d, n) / \mathrm{O}(d)$ with the Grassmannian locus of rank-$d$ orthogonal projections. On the union $\mathrm{P}(n) = \bigsqcup_{d=1}^{n-1} \mathrm{Gr}(d, n)$ of proper nontrivial orthogonal projections, the Naimark complement $N(P) = I - P$ is continuous, involutive, and **Gale** (sending the column vector matroid of $P$ to its Gale dual).

Extending $N$ to the larger locus $\mathrm{S}(n)$ of $n \times n$ rank-deficient nonzero positive-semidefinite matrices (Gram matrices of arbitrary finite frames of $n > d \ge 1$ vectors) naturally replaces global continuity by **stratum-wise continuity** on each fixed-rank smooth manifold stratum $\mathrm{S}_d(n)$. The main result (Theorem 2) establishes that for $n \ge 2$:

1. **Impossibility and $n = 2$ exception**: An extension $E \colon \mathrm{S}(n) \to \mathrm{S}(n)$ of $N$ that is simultaneously (a) stratum-wise continuous, (b) involutive, and (c) Gale exists **if and only if $n = 2$**. When $n > 2$, any such extension restricts to a homeomorphism between the rank-$1$ stratum (dimension $n$ over $\mathbb{R}$, $2n - 1$ over $\mathbb{C}$) and the rank-$(n - 1)$ stratum (dimension $n(n - 1) - \binom{n - 1}{2} > n$ over $\mathbb{R}$, $2n(n - 1) - (n - 1)^2 > 2n - 1$ over $\mathbb{C}$), contradicting topological invariance of domain.
2. **Pairwise extensions**: For every $n \ge 2$, any two of the three properties can be satisfied simultaneously:
   - *(a) and (b)* (and *(c)* when $n = 2$): Casazza et al.'s largest-eigenvalue map $E(A) = \lambda_{\max}(A) I - A$, continuous by Weyl's inequality.
   - *(a) and (c)*: the orthogonal kernel projection $E(A) = P_{\ker A}$, stratum-wise continuous by the Davis–Kahan Frobenius $\sin\Theta$ theorem and Gale by Proposition 1.
   - *(b) and (c)*: a dual-fiber bijection constructed via the Schröder–Bernstein theorem from the continuum cardinality $|\mathrm{S}_M \setminus \mathrm{P}(n)| = |\mathbb{R}|$ of each representable matroid fiber.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Introduction (frames, Parseval condition, orthogonal matrix completion, Eq. (1)) | `Papers/arxiv_2504_09534/Background.lean` | `norm_transpose_mulVec_sq_eq_sum_inner_sq`, `isParseval_frameCol_iff_mul_transpose_eq_one`, `isFrame_frameCol_iff_rank_eq`, `stackRows`, `IsRowNaimarkComplement`, `exists_isRowNaimarkComplement` |
| Section 2: Background (Stiefel orbits, Grassmannian & projector loci, `naimarkMap`, matroids, Proposition 1) | `Papers/arxiv_2504_09534/Background.lean` | `stiefelMatrix`, `setOf_isRowNaimarkComplement_eq_orbit`, `stiefelOrbitHomeomorphGrassmannian`, `orthProjRankSet`, `orthProjSet`, `naimarkMap`, `colMatroid`, `kerProj`, `colMatroid_kerProj_eq_dual`, `galeDual_eq_colMatroid_kerProj`, `colMatroid_naimarkMap` |
| Section 3: Fixed-rank PSD strata manifolds & invariance of domain | `Papers/arxiv_2504_09534/StrataManifold.lean` | `psdSet`, `psdRankDeficientSet`, `psdRankStratum`, `mem_psdRankDeficientSet_iff_exists_frame`, `instChartedSpacePsdRankStratumReal`, `instIsManifoldPsdRankStratumReal`, `instIsManifoldPsdRankStratumComplex`, `isEmpty_homeomorph_psdRankStratum_real_one_sub_one`, `isEmpty_homeomorph_psdRankStratum_complex_one_sub_one` |
| Section 3: Connected components of $\mathrm{P}(n)$, Eq. (2), and Cases I–III | `Papers/arxiv_2504_09534/Extensions.lean` | `ncard_connectedComponents_orthProjSet`, `IsNaimarkExtension`, `IsStratumContinuous`, `IsGale`, `stratumHomeomorphOfExtension`, `casazzaExtension`, `lt_rank_casazzaExtension_of_two_pos_eigenvalues`, `kerProjExtension`, `frobenius_kerProj_sub_le`, `schroederBernsteinExtension` |
| Section 3 & Section 4: Theorem 2 (real & complex), tight/Casazza bridges, and benchmarks | `Papers/arxiv_2504_09534/MainTheorem.lean` | `not_exists_naimarkExtension_of_two_lt`, `exists_naimarkExtension_iff`, `naimarkExtension_main`, `exists_naimarkExtension_complex_iff`, `naimarkExtension_complex_main`, `casazzaExtension_gram_eq_gram_of_isNaimarkComplement`, `benchmarkFrame1x2`, `benchmarkFrame2x3`, `benchmarkComplexFrame2x3` |
| Section 4: Discussion (tight frames, $\mathbb{R}^1$ tightness, positively scalable frames, $d \times 2d$ strata) | `Papers/arxiv_2504_09534/Discussion.lean` | `exists_isTight_and_isNaimarkComplement`, `isTight_of_isFrame_fin_one`, `exists_isTight_two_vectors_real_one`, `IsPositivelyScalable`, `gram_unscale_of_isRowNaimarkComplement`, `colMatroid_unscale_eq_dual`, `nonTightScalableFrame`, `psdRankStratumTwoMulHomeomorph` |
