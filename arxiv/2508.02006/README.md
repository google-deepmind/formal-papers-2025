# Exact Algorithms for Quadratic Optimization over Roots of Unity (`arXiv:2508.02006v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and optimization reductions of `arXiv:2508.02006v1`.

## Formalization Notes

**Paper:** Ahmad Al-Sulami, Hamza Fawzi, and Shengding Sun, *"Exact algorithms for quadratic optimization over roots of unity"*, `arXiv:2508.02006v1` (2025), https://arxiv.org/abs/2508.02006.

### 1. Figure `\ref{fig:zonotope}` ($m = 8$ vertex `(o4)` label)

* **Location (`arXiv:2508.02006v1`):** `draft.tex`, Section 4.2, Figure `\ref{fig:zonotope}` (`\label{fig:zonotope}`, line 527).
* **Paper statement:** In the $m = 8$ octagon diagram of Figure `\ref{fig:zonotope}`, vertex `(o4)` (located at $-1 = \exp(i\pi) \in B_8$) is labeled $T(-1, -1, 1, -1)$.
* **Clarification and repair:** Under the definition of $S$ and $T$ in Lemma `\ref{lem:zonotope_map}`, the vector $\varepsilon = (-1, -1, 1, -1) \in \{-1, 1\}^4$ has adjacent total variation
  $$\lvert -1 - (-1)\rvert + \lvert -1 - 1\rvert + \lvert 1 - (-1)\rvert = 0 + 2 + 2 = 4 > 2,$$
  so $\varepsilon \notin S$. Moreover, $T(-1, -1, 1, -1) = -1 + 2 T(e_3) \neq -1$, and in fact $\lvert T(-1, -1, 1, -1)\rvert^2 = 1 - 4\sin(\pi/8)(\sin(3\pi/8) - \sin(\pi/8)) < 1$, so $T(-1, -1, 1, -1) \notin B_8$. Following the cyclic step-vector convention of Lemma `\ref{lem:zonotope_map}`, the intended feasible preimage of $-1$ is $w_4 = (-1, -1, -1, -1) \in S$, which satisfies $T(-1, -1, -1, -1) = -1$.
* **Lean witness and repair:** Proved in [`fig_zonotope_eight_discrepancy`](Papers/arxiv_2508_02006/ZonotopeReformulation.lean) inside `Papers/arxiv_2508_02006/ZonotopeReformulation.lean`, which establishes both
  `![-1, -1, 1, -1] ∉ tvBoundedHypercubeSet 4`, `zonotopeMapReal 8 ![-1, -1, 1, -1] ≠ -1`, and `zonotopeMapReal 8 ![-1, -1, 1, -1] ∉ rootsOfUnitySet 8`, together with `![-1, -1, -1, -1] ∈ tvBoundedHypercubeSet 4` and `zonotopeMapReal 8 ![-1, -1, -1, -1] = -1`.

## Source & Attribution

- **Title:** Exact algorithms for quadratic optimization over roots of unity
- **Authors:** Ahmad Al-Sulami, Hamza Fawzi, and Shengding Sun (Department of Applied Mathematics and Theoretical Physics, University of Cambridge, United Kingdom)
- **Copyright:** Copyright © 2025 Ahmad Al-Sulami, Hamza Fawzi, and Shengding Sun (retained under the source license below)
- **Source:** https://arxiv.org/abs/2508.02006 (`arXiv:2508.02006v1`, submitted 4 August 2025)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original preprint is licensed under `CC BY 4.0` and provided "as-is" without warranties of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of `CC BY 4.0` at https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2508_02006.lean` and `Papers/arxiv_2508_02006/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2508.02006v1` by translating and proving its mathematical statements in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All formalized statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `megatheorem` assumptions, and zero open-conjecture hypotheses.

Every mathematical result in Sections 1–5.1 of `arXiv:2508.02006v1` is formalized, together with the external prerequisites cited in Sections 2–3:

- **Prerequisites proved in `PaperLib`:**
  - Running intersection property, clique-union graphs, maximal-clique classification, and chordality (`PaperLib/Combinatorics/SimpleGraph/Chordal/RunningIntersection.lean`, covering Lemma 1).
  - Complex Agler–Helton–McCullough–Rodman chordal positive semidefinite clique decomposition (`PaperLib/Optimization/SumOfSquares/ChordalPSD.lean`).
  - Fawzi–Saunderson–Parrilo sparse Fourier sum-of-squares theorem on finite abelian groups (`PaperLib/Optimization/SumOfSquares/FourierSOS.lean`, covering Theorem 3).
- **Moment–sum-of-squares hierarchy convergence (Sections 1 & 3):**
  - Monomial signatures, level-$k$ monomial sets $\mathcal{M}_m^n(k)$ (including the $m = 2$ degree characterization and $m = 3$ conjugate-monomial split), the two-variable Cayley graph $\mathrm{Cay}(\hat{G}, S)$, the exponent-multiplicity Lipschitz bound (Lemma 2), the covering family $V_0, \dots, V_{m-1}$ and its clique-union graph $\Gamma$, Cayley-graph coverage (Proposition 1), chordality of $\Gamma$ (Proposition 2), and clique translation shifts into $\mathcal{M}_m^n(\lfloor n/2 \rfloor + 1)$.
  - Exactness at level $\lfloor n/2 \rfloor + 1$ for all nonnegative functions on $B_m^n$ supported on monomials in at most two variables (Theorem 4), and for nonnegative Hermitian quadratic forms $f(z) = z^* Q z$ in both complex-square and real-square forms together with equality of the level-$k$ SOS optimal value and $\max_{z \in B_m^n} z^* Q z$ for all $k \ge \lfloor n/2 \rfloor + 1$ (Theorem 1).
- **Exact binary quadratic reformulations & MIMO reduction (Sections 4 & 5.1):**
  - The $mn$-variable $\{0,1\}$ quadratic reformulation with simplex constraints and objective matrix $\mathrm{Re}(Q \otimes W)$ for general $m > 0$.
  - The unconstrained $2n$-variable $\{\pm 1\}$ pure QUBO reformulation for $m = 4$ via $w = (1 + i) z$.
  - For even $m > 0$, the total-variation-bounded hypercube bijection $B_m = T(S)$ (Lemma 3), the zonotope identity $T([-1,1]^{m/2}) = \mathrm{conv}(B_m)$, and the $n(m/2)$-variable $\{\pm 1\}$ quadratic reformulation with $n$ total-variation inequalities and matrix $\tilde{Q} = (I_n \otimes A)^\top Q_R (I_n \otimes A)$ (Theorem 5, formalizing the informal preview in Theorem 2).
  - The exact reduction of $m$-PSK maximum-likelihood MIMO detection $\min_{x \in B_m^n} \|Hx - r\|_2^2$ to an $(n + 1)$-variable generalized QUBO instance (Section 5.1).

Sections 5.1–5.2 also report empirical Gurobi solver runtimes on randomly sampled MIMO detection and vector Potts model benchmarks; those numerical timing experiments are outside formal theorem scope.

## Section-to-Module Mapping

| Paper section (`arXiv:2508.02006v1`) | Module | Key declarations |
|:--- |:--- |:--- |
| §1 Problem `(2)`–`(3)`, quadratic form `(4)` | `Papers/arxiv_2508_02006/Basic.lean` | `Papers.arxiv_2508_02006.primitiveRoot`, `rootsOfUnitySet`, `rootsOfUnityVecSet`, `zmodEquivRootsOfUnity`, `zmodVecEquivRootsOfUnityVec`, `hermitianQuadForm`, `hermitianQuadFormReal`, `genQuboOptVal`, `isGreatest_genQuboOptVal` |
| §2.1 Lemma 1 (`lem:running_intersection`) | `PaperLib/Combinatorics/SimpleGraph/Chordal/RunningIntersection.lean` | `SimpleGraph.cliqueUnionGraph`, `SimpleGraph.HasRunningIntersection`, `SimpleGraph.exists_eq_of_maximal_isClique_cliqueUnionGraph_of_hasRunningIntersection`, `SimpleGraph.isChordal_cliqueUnionGraph_of_hasRunningIntersection` |
| §2.1 & §3 Theorem 3 (`thm:fsos`) | `PaperLib/Optimization/SumOfSquares/ChordalPSD.lean`, `FourierSOS.lean` | `Matrix.PosSemidef.exists_chordal_clique_decomp`, `Matrix.PosSemidef.exists_chordal_vecMulVec_decomp`, `Optimization.SumOfSquares.IsFourierSupportedOn`, `Optimization.SumOfSquares.IsFourierSOS`, `Optimization.SumOfSquares.isFourierSOS_of_chordalCover` |
| §1 Definition 1 (`def:signature-intro`), §3 Lemma 2 (`lem:Cay-adjacent`), Proposition 1 (`prop:cover`), shifts | `Papers/arxiv_2508_02006/MonomialGraph.lean` | `Papers.arxiv_2508_02006.expCount`, `monomialSignature`, `monomialsWithSignature`, `levelMonomials`, `mem_levelMonomials_two_iff`, `twoVarSupport`, `twoVarCayley`, `abs_expCount_sub_le_two_of_twoVarCayley_adj`, `coverSet`, `chordalCoverGraph`, `twoVarCayley_le_chordalCoverGraph`, `coverSet_running_intersection`, `coverShift_image_coverSet_subset` |
| §1 Theorem 1 (`thm:main-intro`), §3 Problem `(5)`, Proposition 2 (`prop:chordal`), Theorem 4 (`thm:main`) | `Papers/arxiv_2508_02006/MomentSOS.lean` | `Papers.arxiv_2508_02006.isChordal_chordalCoverGraph`, `monomialEval`, `monomialAddCharEquiv`, `mem_levelMonomials_three_iff`, `IsMonomialSupportedOn`, `IsMonomialSOS`, `IsLevelKSOS`, `isLevelKSOS_of_nonneg_of_twoVarSupported`, `exists_mul_star_sos_of_nonneg_of_twoVarSupported`, `isLevelKSOS_hermitianQuadFormReal_of_nonneg`, `exists_real_levelKSOS_hermitianQuadFormReal_of_nonneg`, `sosHierarchyVal`, `sosHierarchyVal_eq_genQuboOptVal`, `sosHierarchyVal_half_add_one_eq_genQuboOptVal` |
| §4.1 Reformulation `(7)`, §4.2 Case $m = 4$, §5.1 MIMO MLE `(12)`–`(13)` | `Papers/arxiv_2508_02006/BasicReformulation.lean` | `Papers.arxiv_2508_02006.rootDiffMatrix`, `basicReformMatrixFlat`, `basicReformFeasibleSetFlat`, `genQuboOptVal_eq_basicReformFlat`, `isGreatest_hermitianQuadForm_basicReformFlat`, `realBlockMatrixFlat`, `genQuboOptVal_four_eq_quboFlat`, `isGreatest_hermitianQuadForm_quboFlat_four`, `mimoQuadMatrixFin`, `mimoOptVal`, `genQuboOptVal_mimoQuadMatrixFin_eq_neg_mimoOptVal` |
| §2.2 & §4.2 Lemma 3 (`lem:zonotope_map`), Theorem 5 (`thm:zonotope-reformulation`), Figure 2 (`fig:zonotope`) | `Papers/arxiv_2508_02006/ZonotopeReformulation.lean` | `Papers.arxiv_2508_02006.zonotopeGen`, `zonotopeMap`, `zonotopeMapReal`, `tvBoundedHypercubeSet`, `stepSignVec`, `mem_tvBoundedHypercubeSet_iff`, `zonotopeMapReal_bijOn_rootsOfUnitySet`, `rootsOfUnitySet_eq_image_zonotopeMap`, `zonotopeMapReal_image_unitCube_eq_convexHull`, `convexHull_rootsOfUnitySet_eq_translate_zonotope`, `realInterleavedMatrix`, `zonotopeProjMatrix`, `zonotopeReformMatrixFlat`, `zonotopeFeasibleSetFlat`, `genQuboOptVal_eq_zonotopeReformFlat`, `isGreatest_zonotopeReformFlat`, `isGreatest_hermitianQuadForm_zonotopeReformFlat`, `fig_zonotope_eight_discrepancy` |
| Umbrella export | `Papers/arxiv_2508_02006.lean` | Re-exports all paper modules above |
