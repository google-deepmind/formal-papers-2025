# Formalization of `arXiv:2510.23529v1` — *On generalized inverses of matrices associated with certain graph classes*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Statement discrepancies identified during the Lean 4 formalization of Cláudia Mendes Araújo,
Faustino A. Maciala, and Pedro Patrício, *On generalized inverses of matrices associated with
certain graph classes* (`generalized_inverses.tex`,
`arXiv:2510.23529v1`) are recorded below with exact source locations, compiling counterexamples,
and amended theorems.

---

### 1. Omitted singularity hypothesis `¬ IsUnit A` in Lemma 2.1 (Section 2, Lemma , lines 249–252)

1. **Source location**: `generalized_inverses.tex` (`arXiv:2510.23529v1`), Section 2, Lemma  (lines 249–252):
   > *"Let $A$ be a square matrix. Then $i(A) = k$ if and only if $k$ is a positive integer such that $(A^k)^\#$ exists while $(A^i)^\#$ do not, for all $0 < i < k$."*
2. **Explanation**: Although the preceding paragraph on line 239 restricts the core–nilpotent decomposition to singular matrices (*"if $A$ is singular"*), the standalone statement of Lemma  omits the hypothesis that $A$ is singular (`¬ IsUnit A`). Over $\mathbb{Q}$, let $A = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ be the $2 \times 2$ adjacency matrix of $K_2$ (which satisfies $A^2 = I_2$, hence is invertible) and take $k = 1$. Then $k = 1 > 0$ is a positive integer, $(A^1)^\# = A^{-1} = A$ exists, and there are vacuously no integers $i$ with $0 < i < 1$, so the right-hand side holds; however, $i(A) = 0 \neq 1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2510_23529/Preliminaries.lean` and `PaperLib/LinearAlgebra/Matrix/Drazin.lean`):
   - `Papers.arxiv_2510_23529.erratum_lemagi_unit_counterexample`
   - `Matrix.isGroupInvertible_one_pow_one_and_drazinIndex_fin_one_ne_one`
4. **Sharp amended theorems** (`Papers/arxiv_2510_23529/Preliminaries.lean` and `PaperLib/LinearAlgebra/Matrix/Drazin.lean`):
   - `Papers.arxiv_2510_23529.drazinIndex_eq_iff_isGroupInvertible_pow_of_not_isUnit`
   - `Matrix.drazinIndex_eq_iff_isGroupInvertible_pow`

---

### 2. Outer-product notation $y_i y_i^* \in \mathbb{F} \setminus \{0\}$ in place of Gram scalar $y_i^* y_i \in \mathbb{F} \setminus \{0\}$ in Theorem 4.3 (Section 4.2, , lines 749–752)

1. **Source location**: `generalized_inverses.tex` (`arXiv:2510.23529v1`), Section 4.2, Theorem (lines 749–752) and proof (line 766):
   > *"Then $M^\dagger$ exists if and only if $x_i^* x_i, y_i y_i^* \in \mathbb{F} \setminus \{0\}$, for all $i$."*
2. **Explanation**: In equation (`\ref{matgls}`) (lines 601–602), $B = \mathrm{diag}(x_1^\top, \dots, x_n^\top)$ has $1 \times r_i$ row blocks $x_i^\top$, whereas $C = \mathrm{diag}(y_1, \dots, y_n)$ has $r_i \times 1$ column blocks $y_i$. Over a commutative $*$-field $\mathbb{F}$, the $i$-th diagonal entry of $B B^*$ is the scalar $x_i^\top \overline{x_i} = x_i^* x_i \in \mathbb{F}$, while the $i$-th diagonal entry of $C^* C$ is the Gram scalar $y_i^* y_i \in \mathbb{F}$ rather than $y_i y_i^*$. Because $y_i$ is an $r_i \times 1$ column vector, $y_i y_i^*$ is an $r_i \times r_i$ outer-product matrix of rank at most $1$ rather than a scalar in $\mathbb{F}$. Interpreting $y_i y_i^* \in \mathbb{F} \setminus \{0\}$ as either invertibility or nonvanishing of $y_i y_i^*$ fails in both directions when $r_i \ge 2$:
   - Over $\mathbb{R}$ with $n = 1$, $r_1 = 2$, $A = 0$, $x_1 = (1, 1)^\top$, and $y_1 = (1, 1)^\top$, we have $x_1^* x_1 = 2 \neq 0$ and $y_1^* y_1 = 2 \neq 0$, so $M^\dagger$ exists; yet $y_1 y_1^* = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ has $\det(y_1 y_1^*) = 0$ and is non-invertible.
   - Over $\mathbb{F}_5 = \mathbb{Z}/5\mathbb{Z}$ (under any ring involution) with $n = 1$, $r_1 = 2$, $A = 0$, $x_1 = (1, 1)^\top$, and $y_1 = (1, 2)^\top$, the outer product $y_1 y_1^* = \begin{pmatrix} 1 & 2 \\ 2 & 4 \end{pmatrix} \neq 0$ is nonzero, yet $y_1^* y_1 = 1 + 4 = 0$ in $\mathbb{F}_5$ and $M^\dagger$ does not exist.
   Replacing $y_i y_i^*$ by the Gram scalar $y_i^* y_i$ (`star (y i) ⬝ᵥ y i ≠ 0`) makes the characterization exact over every $*$-field.
3. **Compiling Lean counterexample** (`Papers/arxiv_2510_23529/LinkedStarsMoorePenrose.lean`):
   - `Papers.arxiv_2510_23529.erratum_thmLinkedMP_outerProduct_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv_2510_23529/LinkedStarsMoorePenrose.lean`):
   - `Papers.arxiv_2510_23529.exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff`
   - `Papers.arxiv_2510_23529.exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff_star_dotProduct`
   - `Papers.arxiv_2510_23529.isMoorePenroseInverse_linkedStarsBlockMatrix`
   - `Papers.arxiv_2510_23529.isMoorePenroseInverse_linkedStarsBlockMatrix_iff`

## Source & Attribution

- **Title**: *On generalized inverses of matrices associated with certain graph classes*
- **Author(s)**: Cláudia Mendes Araújo, Faustino A. Maciala, and Pedro Patrício
- **Copyright**: Copyright © 2025 Cláudia Mendes Araújo, Faustino A. Maciala, and Pedro Patrício (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23529 (`arXiv:2510.23529v1`, `generalized_inverses.tex`); DOI: https://doi.org/10.1007/s00009-026-03059-6 (*Mediterranean Journal of Mathematics*, Springer)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from `arXiv:2510.23529v1`. Mathematical statements and proofs were translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Umbrella module**: `Papers/arxiv_2510_23529.lean` (`Papers.arxiv_2510_23529`)
- **Namespace**: `Papers.arxiv_2510_23529`
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.
- **Reusable `PaperLib` modules authored**:
  - `PaperLib.RingTheory.GeneralizedInverse.Cline`
  - `PaperLib.LinearAlgebra.Matrix.MoorePenrose`
  - `PaperLib.LinearAlgebra.Matrix.Drazin`

## Mathematical Overview

1. **Preliminaries, Matrix–Digraph Realizations & Discrepancy 1 (`Preliminaries.lean`)**:
   - Models strictly nonzero vectors (`IsStrictlyNonzero`), permutation similarity (`IsPermSimilar`), matrix-associated digraphs (`EvolutionAlgebra.matrixDigraph`), double-star matrices (`doubleStarMatrix`) matching `(SimpleGraph.doubleStar m n).toDigraph`, and $D$-linked stars digraphs and block matrices (`linkedStarsDigraph`, `linkedStarsBlockMatrix`).
   - Proves graph and digraph isomorphism and permutation-similarity invariance for Drazin, group, and Moore–Penrose inverses, establishes full-rank factorizations `doubleStarFactorL` / `doubleStarFactorR` and `linkedStarsFactorL` / `linkedStarsFactorR`, and formalizes the repaired non-unit index–power characterization (Lemma ) alongside its compiling $K_2$ adjacency-matrix counterexample (`erratum_lemagi_unit_counterexample`).
2. **Double Star Digraph Drazin & Group Inverses (`DoubleStarDrazin.lean`)**:
   - Establishes the group-invertibility characterization `IsGroupInvertible M ↔ x ⬝ᵥ y ≠ 0 ∧ z ⬝ᵥ w ≠ 0` and Cline's explicit formula, plus Theorems  (`drazinIndex = 2`, $\psi_M(\lambda) = \lambda^2(\lambda^2 - ab)$),  (`drazinIndex = 3`, $\psi_M(\lambda) = \lambda^3(\lambda^2 - \zeta)$),  (`drazinIndex = 5`, $\psi_M(\lambda) = \lambda^5$, $M^D = 0$), the `Equiv.sumComm` symmetry reduction, and concrete `ℚ` witnesses across all four regimes.
3. **Double Star Digraph Moore–Penrose Inverses (`DoubleStarMoorePenrose.lean`)**:
   - Formalizes Lemma  (general-ring and commutative-ring block Schur inversion) and Theorem  over arbitrary `*`-fields (`∃ H, IsMoorePenroseInverse M H ↔ s ≠ 0 ∧ u ≠ 0 ∧ t ≠ 0 ∧ v ≠ 0`, explicit formula `doubleStarMoorePenroseInv`, and digraph-isomorphism realization), with a non-real `ℂ` positive witness and a `ZMod 5` non-ordered-field sharpness witness.
4. **$D$-Linked Stars Drazin & Group Inverses (`LinkedStarsDrazin.lean`)**:
   - Proves Theorem  (`List.TFAE` equivalence between group invertibility of $M$, invertibility of $BC$, and $x_i^\top y_i \ne 0$ for all $i$, plus explicit inverse `linkedStarsGroupInv`).
   - Proves Theorem  (`[Nonempty ι] → drazinIndex M = drazinIndex A + 2`) uniformly for `drazinIndex A = 0`, nilpotent `A`, and `1 ≤ drazinIndex A`, alongside the empty-index boundary check `drazinIndex_linkedStarsBlockMatrix_fin_zero` and `ℚ` witnesses for indices `0, 1, 2`.
5. **$D$-Linked Stars Moore–Penrose Inverses (`LinkedStarsMoorePenrose.lean`)**:
   - Proves the amended Theorem in  over arbitrary `*`-fields (`∃ H, IsMoorePenroseInverse M H ↔ (∀ i, x i ⬝ᵥ star (x i) ≠ 0) ∧ (∀ i, star (y i) ⬝ᵥ y i ≠ 0)` and left-Hermitian variant `exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff_star_dotProduct`, with explicit block formula `linkedStarsMoorePenroseInv`), the two-sided Discrepancy 2 disproof `erratum_thmLinkedMP_outerProduct_counterexample` (over `ℝ` and `ZMod 5`), and positive `ℂ` / negative `ZMod 5` benchmark witnesses.

## Source-to-Lean Correspondence

| Paper Item (`generalized_inverses.tex`, `arXiv:2510.23529v1`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2510_23529`) |
|:--- |:--- |:--- |
| Sec. 2, Lemma  (lines 249–252) | `Preliminaries.lean` | `drazinIndex_eq_iff_isGroupInvertible_pow_of_not_isUnit`, `erratum_lemagi_unit_counterexample` |
| Sec. 2, Cline, MacDuffee , unitary/perm invariance (lines 253–322) | `Preliminaries.lean` (+ `PaperLib`) | `IsPermSimilar`, `adjMatrix_submatrix_of_iso`, `digraph_adjMatrix_submatrix_of_iso` |
| Sec. 3 intro, `\eqref{matdsg}`, `\eqref{fullrank}` (lines 324–337, 339–355) | `Preliminaries.lean` | `DoubleStarIdx`, `doubleStarMatrix`, `doubleStarFactorL`, `doubleStarFactorR`, `matrixDigraphDoubleStarIso`, `exists_doubleStarMatrix_of_iso_doubleStarDigraph` |
| Sec. 3.1, group inverse characterization (lines 338–357) | `DoubleStarDrazin.lean` | `isUnit_doubleStarFactorR_mul_doubleStarFactorL_iff`, `inv_doubleStarFactorR_mul_doubleStarFactorL`, `isGroupInvertible_doubleStarMatrix_iff`, `drazinInverse_doubleStarMatrix_of_dotProduct_ne_zero` |
| Sec. 3.1, Thm.  (lines 367–405) | `DoubleStarDrazin.lean` | `doubleStarThm21Inv`, `doubleStarMatrix_drazin_of_dotProduct_eq_zero` |
| Sec. 3.1, Thm.  (lines 409–464) | `DoubleStarDrazin.lean` | `doubleStarThm22Inv`, `doubleStarMatrix_drazin_of_dotProduct_ne_zero_of_add_ne_zero` |
| Sec. 3.1, Thm.  & Rem. (lines 466–488) | `DoubleStarDrazin.lean` | `doubleStarMatrix_drazin_of_dotProduct_eq_neg_mul`, `doubleStarMatrix_drazin_of_dotProduct_zero_right_ne_zero`, `doubleStarMatrix_drazin_of_dotProduct_zero_right_eq_neg_mul` |
| Sec. 3.2, Lem.  (lines 498–500) | `DoubleStarMoorePenrose.lean` | `fromBlocks_one_isUnit_iff_and_inv`, `fromBlocks_one_isUnit_iff_and_inv_comm` |
| Sec. 3.2, Thm.  (lines 503–581) | `DoubleStarMoorePenrose.lean` | `doubleStarMoorePenroseInv`, `exists_isMoorePenroseInverse_doubleStarMatrix_iff`, `isMoorePenroseInverse_doubleStarMatrix`, `isMoorePenroseInverse_doubleStarMatrix_iff`, `exists_isMoorePenroseInverse_of_iso_doubleStarDigraph` |
| Sec. 4 intro, `\eqref{matgls}`, `\eqref{fullrankgls}` (lines 582–607, 615) | `Preliminaries.lean` | `linkedStarsDigraph`, `linkedDiagRow`, `linkedDiagCol`, `linkedStarsBlockMatrix`, `linkedStarsFactorL`, `linkedStarsFactorR`, `matrixDigraph_linkedStarsBlockMatrix_eq`, `exists_linkedStarsBlockMatrix_of_iso_linkedStarsDigraph`, `doubleStarDigraphLinkedStarsIso` |
| Sec. 4.1, Thm.  (lines 619–636) | `LinkedStarsDrazin.lean` | `linkedStarsGroupInv`, `linkedStarsBlockMatrix_groupInvertible_tfae`, `isDrazinInverseOf_linkedStarsGroupInv`, `drazinInverse_linkedStarsBlockMatrix_of_forall_dotProduct_ne_zero` |
| Sec. 4.1, Thm.  (lines 645–737) | `LinkedStarsDrazin.lean` | `drazinIndex_linkedStarsBlockMatrix_eq_add_two`, `drazinIndex_linkedStarsBlockMatrix_fin_zero` |
| Sec. 4.2, Thm. in  (lines 749–770) | `LinkedStarsMoorePenrose.lean` | `linkedStarsMoorePenroseInv`, `exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff`, `exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff_star_dotProduct`, `isMoorePenroseInverse_linkedStarsBlockMatrix`, `isMoorePenroseInverse_linkedStarsBlockMatrix_iff`, `erratum_thmLinkedMP_outerProduct_counterexample` |
