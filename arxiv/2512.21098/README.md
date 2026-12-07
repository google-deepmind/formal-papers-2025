# Linear Varieties and Matroids with Applications to the Cullis's Determinant

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Alexander Guterman and Andrey Yurkov
- **Source**: *Linear varieties and matroids with applications to the Cullis' determinant*, `arXiv:2512.21098v2` (`LinearSpacesCullisToPubV2.tex`)
- **Umbrella module**: `Papers.arxiv_2512_21098` (`Papers/arxiv_2512_21098.lean`)

## Formalization Notes

The notes below record three minor statement discrepancies and typographical index clarifications encountered while formalizing **Alexander Guterman and Andrey Yurkov**, *Linear varieties and matroids with applications to the Cullis' determinant* (`arXiv:2512.21098v2`, `LinearSpacesCullisToPubV2.tex`). All Lean declarations below live in `namespace Papers.arxiv_2512_21098`. In each case the paper's proof establishes a clean, sharp statement; below we record the exact compiled location, the mathematical discrepancy, a compiling counterexample on canonical carriers satisfying the paper's standing assumptions, and the amended theorem proved in Lean.

---

### 1. Sufficiency Direction in Theorems 1.2 and 7.12

- **Source location (`arXiv:2512.21098v2`, `LinearSpacesCullisToPubV2.tex`)**:
  - Section 1, Theorem 1.2:
    > *Let $n \ge k + 2$ and $V \subseteq \mathcal{M}_{n\,k}(\mathbb{F})$ be a vector space, $A \in \mathcal{M}_{n\,k}(\mathbb{F})$ and $\mathcal{K} = \{A\} + V$. Then $\det_{n\,k}(X) = 0$ for all $X \in \mathcal{K}$ and $\mathrm{codim}(\mathcal{K}) = k$ if and only if $k$ is odd and alternating row sum of every $X \in \mathcal{K}$ is equal to zero.*
  - Section 7, Theorem 7.12:
    > *Let $n \ge k + 2$ and $\mathcal{K} \subseteq \mathcal{M}_{n\,k}(\mathbb{F})$ be a linear variety. Then $\det_{n\,k}(X) = 0$ for all $X \in \mathcal{K}$ and $\mathrm{codim}(\mathcal{K}) = k$ if and only if $k$ is odd and alternating row sum of every $X \in \mathcal{K}$ is equal to zero.*

- **Note**:
  The necessity proof in Section 7 shows that if $\det_{n\,k}(X) = 0$ for all $X \in \mathcal{K}$ and $\mathrm{codim}(\mathcal{K}) = k$, then $k$ is odd and $\mathcal{K}$ is contained in the alternating-row-sum kernel $\mathcal{W}_{n,k} := \{X \in \mathcal{M}_{n\,k}(\mathbb{F}) \mid \sum_{i=1}^n (-1)^i X[i|) = 0\}$; since $\mathrm{codim}(\mathcal{W}_{n,k}) = k = \mathrm{codim}(\mathcal{K})$, one obtains equality $\mathcal{K} = \mathcal{W}_{n,k}$. Similarly, the sufficiency proof explicitly begins: *"Assume that $k$ is odd and $\mathcal{K} \subseteq \mathcal{M}_{n\,k}(\mathbb{F})$ is a vector space consisting of **all** the matrices such that alternating sum of their rows is zero. It is clear that $\mathrm{codim}(\mathcal{K}) = k$."*
  However, the displayed theorem statements write only that the alternating row sum of *every* $X \in \mathcal{K}$ is zero ($\mathcal{K} \subseteq \mathcal{W}_{n,k}$), without requiring $\mathcal{K} = \mathcal{W}_{n,k}$. Any proper nonempty subvariety $\mathcal{K} \subsetneq \mathcal{W}_{n,k}$ with $k$ odd satisfies the literal right-hand side while having $\mathrm{codim}(\mathcal{K}) > k$.

- **Counterexamples & Universal Disproofs (`Papers/arxiv_2512_21098/Errata.lean`)**:
  - `Papers.arxiv_2512_21098.thm_mainthm1_sufficiency_counterexample`: for $(n, k) = (3, 1)$ over $\mathbb{Q}$ with $V = \{0\}$, $A = 0$, and $\mathcal{K} = \{0\}$, one has $n = 3 \ge 1 + 2$, $k = 1$ odd, and $\mathrm{altRowSum}(X) = 0$ for every $X \in \mathcal{K}$, yet $\mathrm{codim}(\mathcal{K}) = 3 \neq 1$.
  - `Papers.arxiv_2512_21098.thm_mainthm1_positive_dim_counterexample`: for $(n, k) = (5, 3)$ over $\mathbb{Q}$ with $V = \mathrm{span}_{\mathbb{Q}}\{E_{1,1} + E_{2,1}\}$ ($\dim V = 1$) and $A = 0$, one has $n = 5 \ge 3 + 2$, $k = 3$ odd, and $\mathrm{altRowSum}(X) = 0$ for every $X \in \mathcal{K}$, yet $\mathrm{codim}(\mathcal{K}) = 14 \neq 3$.
  - `Papers.arxiv_2512_21098.thm_MaxDimKEvenAltSumZero_literal_disproof` and `Papers.arxiv_2512_21098.thm_mainthm1_literal_disproof`: explicit universal negations ($\neg\forall\dots$) refuting the literal backward implication of Theorems 7.12 and 1.2.

- **Amended statements (`Papers/arxiv_2512_21098/MainResults.lean`, `Papers/arxiv_2512_21098/Errata.lean`)**:
  - `Papers.arxiv_2512_21098.forall_cullisDet_eq_zero_and_affineCodim_eq_iff` (Theorem 7.12): for $k + 2 \le n$ and nonempty $\mathcal{K}$, $(\forall X \in \mathcal{K},\, \det_{n\,k}(X) = 0) \wedge \mathrm{codim}(\mathcal{K}) = k$ holds if and only if $k$ is odd and $\mathcal{K} = \mathcal{W}_{n,k}$ (`altRowSumZeroSubmodule n k F`).
  - `Papers.arxiv_2512_21098.forall_cullisDet_eq_zero_and_affineCodim_eq_iff_altRowSum`: companion equivalence showing $(\forall X \in \mathcal{K},\, \det_{n\,k}(X) = 0) \wedge \mathrm{codim}(\mathcal{K}) = k \iff \mathrm{Odd}(k) \wedge (\forall X \in \mathcal{K},\, \mathrm{altRowSum}(X) = 0) \wedge \mathrm{codim}(\mathcal{K}) = k$.
  - `Papers.arxiv_2512_21098.mk'_forall_cullisDet_eq_zero_and_affineCodim_eq_iff` (Theorem 1.2): for $\mathcal{K} = \{A\} + V$ with $k + 2 \le n$, $(\forall X \in \mathcal{K},\, \det_{n\,k}(X) = 0) \wedge \mathrm{codim}(\mathcal{K}) = k$ holds if and only if $k$ is odd, $V = \mathcal{W}_{n,k}$, and $\mathrm{altRowSum}(A) = 0$.

---

### 2. Missing Rank-Equality Condition in Corollary 3.22

- **Source location (`arXiv:2512.21098v2`, `LinearSpacesCullisToPubV2.tex`)**:
  - Section 3, Corollary 3.22:
    > *Let $A \in \mathcal{M}_{m\,n}(\mathbb{F})$, $\mathbf{b} \in \mathbb{F}^n$ [sic: $\mathbb{F}^m$] and $\mathcal{K} = \mathcal{S}(A, \mathbf{b}) \subsetneq \mathbb{F}^n$ be a linear variety. If $R \subseteq [m]$ is a nonempty set such that $A[R|)$ has full rank, then $\mathcal{K} = \mathcal{S}(A[R|), \mathbf{b}[R|))$.*

- **Note**:
  Saying that the $|R| \times n$ submatrix $A[R|)$ has full rank means $\mathrm{rk}(A[R|)) = |R|$ (linearly independent rows in $R$), which does not ensure that those rows span the entire row space of $A$ unless $|R| = \mathrm{rk}(A)$ (equivalently $\mathrm{rk}(A[R|)) = \mathrm{rk}(A)$, as in Lemma 3.20). Whenever $1 \le |R| < \mathrm{rk}(A)$ and $A[R|)$ has linearly independent rows, $\mathcal{S}(A[R|), \mathbf{b}[R|))$ has strictly smaller codimension than $\mathcal{S}(A, \mathbf{b})$ and therefore strictly contains $\mathcal{K}$. (Corollary 3.22 is not invoked in later sections, which use Lemma 3.20 instead.)

- **Counterexample & Universal Disproof (`Papers/arxiv_2512_21098/LinearVariety.lean`, `Papers/arxiv_2512_21098/Errata.lean`)**:
  - `Papers.arxiv_2512_21098.cor_arbitraryFullRank_counterexample`: for $m = n = 2$ over $\mathbb{Q}$, $A = I_2$, $\mathbf{b} = 0$, and $R = \{0\}$, the solution variety $\mathcal{K} = \mathcal{S}(A, \mathbf{b}) = \{0\} \subsetneq \mathbb{Q}^2$ is nonempty and proper, $R$ is nonempty, and $A[R|)$ has full row rank $1 = |R|$, yet $\mathcal{S}(A[R|), \mathbf{b}[R|)) = \{0\} \times \mathbb{Q} \neq \mathcal{K}$.
  - `Papers.arxiv_2512_21098.cor_arbitraryFullRank_literal_disproof`: explicit universal negation ($\neg\forall\dots$) refuting the literal statement of Corollary 3.22.

- **Amended statements (`Papers/arxiv_2512_21098/LinearVariety.lean`)**:
  - `Papers.arxiv_2512_21098.solAffineSubspace_submatrix_of_rank_eq` and `Papers.arxiv_2512_21098.solAffineSubspace_submatrix_finset_of_rank_eq`: if $\mathcal{S}(A, \mathbf{b})$ is nonempty and $\mathrm{rk}(A[R|)) = \mathrm{rk}(A)$, then $\mathcal{S}(A, \mathbf{b}) = \mathcal{S}(A[R|), \mathbf{b}[R|))$.

---

### 3. Symmetric-Difference Degeneracy at $e_{\mathrm{new}} = e_{\mathrm{old}}$ in Lemma 5.22

- **Source location (`arXiv:2512.21098v2`, `LinearSpacesCullisToPubV2.tex`)**:
  - Section 5, Lemma 5.22:
    > *Let $\mathcal{K} \subseteq \mathbb{F}^E$ be a linear variety, $B^* \subseteq E$ be a cobasis of $\mathbf{M}(\mathcal{K})$, $(A, \mathbf{b})$ be an equational representation of $\mathcal{K}$ such that $A$ is reduced with respect to $B^*$, $1 \le i \le \mathrm{codim}(\mathcal{K})$, $e_{\mathrm{old}} \in B^*$ be a unique element such that $A_{i\,e_{\mathrm{old}}} \neq 0$. If $A_{i\,e_{\mathrm{new}}} \neq 0$ for some $e_{\mathrm{new}} \in E$, then $B^* \triangle \{e_{\mathrm{old}}, e_{\mathrm{new}}\}$ is a cobasis of $\mathbf{M}(\mathcal{K})$.*

- **Note**:
  When $e_{\mathrm{new}} \neq e_{\mathrm{old}}$ (so $e_{\mathrm{new}} \notin B^*$ because $e_{\mathrm{old}}$ is the unique nonzero position of row $i$ in $B^*$), the symmetric difference $B^* \triangle \{e_{\mathrm{old}}, e_{\mathrm{new}}\}$ equals $(B^* \setminus \{e_{\mathrm{old}}\}) \cup \{e_{\mathrm{new}}\}$ and is indeed a cobasis. However, the statement does not exclude $e_{\mathrm{new}} = e_{\mathrm{old}}$ (where $A_{i\,e_{\mathrm{old}}} \neq 0$ holds by hypothesis); in that case $\{e_{\mathrm{old}}, e_{\mathrm{new}}\} = \{e_{\mathrm{old}}\}$, so $B^* \triangle \{e_{\mathrm{old}}\} = B^* \setminus \{e_{\mathrm{old}}\}$ has cardinality $|B^*| - 1$ and is not a cobasis.

- **Counterexample & Universal Disproof (`Papers/arxiv_2512_21098/LinearVarietyMatroid.lean`, `Papers/arxiv_2512_21098/Errata.lean`)**:
  - `Papers.arxiv_2512_21098.alsReducedBNonzeroExchange_symmDiff_counterexample`: for $E = \mathrm{Fin}\,2$ over $\mathbb{Q}$, $A = \begin{pmatrix} 1 & 1 \end{pmatrix}$, $\mathbf{b} = 0$, $B^* = \{0\}$, and $e_{\mathrm{old}} = e_{\mathrm{new}} = 0$, $(A, \mathbf{b})$ is reduced with respect to the cobasis $B^*$ and $A_{0,0} = 1 \neq 0$, yet $B^* \triangle \{0, 0\} = \varnothing$ is not a cobasis of $\mathbf{M}(\mathcal{K})$.
  - `Papers.arxiv_2512_21098.alsReducedBNonzeroExchange_literal_disproof`: explicit universal negation ($\neg\forall\dots$) refuting the literal statement of Lemma 5.22.

- **Amended statements (`Papers/arxiv_2512_21098/LinearVarietyMatroid.lean`)**:
  - `Papers.arxiv_2512_21098.IsReducedForCobasis.isCobase_insert_sdiff`: unconditionally for all $e_{\mathrm{new}}$ with $A_{i\,e_{\mathrm{new}}} \neq 0$, $(B^* \setminus \{e_{\mathrm{old}}\}) \cup \{e_{\mathrm{new}}\}$ (`insert e_new (B \ {e_old})`) is a cobasis of $\mathbf{M}(\mathcal{K})$.
  - `Papers.arxiv_2512_21098.IsReducedForCobasis.isCobase_symmDiff_of_ne`: under $e_{\mathrm{new}} \neq e_{\mathrm{old}}$, the symmetric difference $B^* \triangle \{e_{\mathrm{old}}, e_{\mathrm{new}}\}$ is a cobasis of $\mathbf{M}(\mathcal{K})$.

---

### 4. Minor Typographical Index Notes and Remark Sharpness Witnesses

- **Theorem 1.1 (Section 1)**: the source text writes $A \in \mathcal{M}_{n\,k}(\mathbb{F})$ where the intended ambient space for Dieudonné's theorem on square matrices is $A \in \mathcal{M}_n(\mathbb{F})$ (since $\mathcal{K} = \{A\} + V$ with $V \subseteq \mathcal{M}_n(\mathbb{F})$). Formalized on $A \in \mathcal{M}_n(\mathbb{F})$ in `Papers.arxiv_2512_21098.mk'_dieudonne_singular`.
- **Theorem 1.3 (Section 1)**: formalized with the paper's standing domain convention $k \le n$ for Cullis's determinant in `Papers.arxiv_2512_21098.mk'_affineCodim_ge_of_forall_cullisDet_eq_zero`.
- **Right-hand side dimension in Section 3 (Lemmas 3.12 and 3.14, Corollary 3.13) and Section 5 (Lemma 5.17)**: the source text writes $\mathbf{b} \in \mathbb{F}^n$ for an $m \times n$ linear system $A\mathbf{x} = \mathbf{b}$; formalized with `b : m → F`.
- **Remark on $n = k$ and $n = k + 1$ (Section 7)**: explicit sharpness witnesses showing that the Section 7 common row-relation lemma does not hold when $n = k$ or $n = k + 1$ ($k > 1$) are formalized in `Papers.arxiv_2512_21098.remark_n_eq_k_sharpness` (at $(n, k) = (2, 2)$) and `Papers.arxiv_2512_21098.remark_n_eq_k_add_one_sharpness` (at $(n, k) = (3, 2)$).

## Source & Attribution

- **Title**: *Linear varieties and matroids with applications to the Cullis' determinant*
- **Author(s)**: Alexander Guterman, Andrey Yurkov
- **Copyright**: Copyright © 2026 Alexander Guterman, Andrey Yurkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.21098 (`arXiv:2512.21098v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory formalizes the mathematical content of Sections 1–7 of `arXiv:2512.21098v2` (`LinearSpacesCullisToPubV2.tex`; Section 8 states open problems only) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper declarations inside `namespace Papers.arxiv_2512_21098` and no custom axioms or unproved assumptions. All definitions and theorems are stated on canonical `Matrix`, `Submodule`, `AffineSubspace`, and `Matroid` carriers over an arbitrary field `F` without characteristic or cardinality restrictions (apart from the classical exceptional case `(|F|, n) = (2, 2)` in Dieudonné's theorem, Theorem 1.1).

Two general linear-algebraic pillars developed for this formalization reside in `PaperLib`:
- `PaperLib.LinearAlgebra.Determinant.Cullis` — theory of Cullis's rectangular determinant (`Matrix.cullisDet`), column alternating multilinear properties, polynomial expansion along rank-additions, row-selection projections, Laplace expansion along columns, and cyclic/semi-cyclic row shifts.
- `PaperLib.LinearAlgebra.Matrix.AffineSingular` — Dieudonné's theorem (1948, *Théorème 1*) on nonempty affine subspaces of singular `n × n` matrices over an arbitrary field `F`, establishing both the unconditional dimension bound `finrank F K.direction ≤ n^2 - n` and the classification at maximal dimension when `(|F|, n) ≠ (2, 2)`, together with the sharpness witness at `(ZMod 2, 2)`.

Three minor statement discrepancies (plus minor typographical matrix/vector-dimension slips) in `arXiv:2512.21098v2` are recorded with compiling counterexamples, universal-statement disproofs, and sharp amended formulations in `## Formalization Notes`.

## Section-to-Module Mapping

All paper declarations below live inside `namespace Papers.arxiv_2512_21098` (e.g. `Papers.arxiv_2512_21098.mk'_dieudonne_singular`). Section numbers follow `arXiv:2512.21098v2` (`LinearSpacesCullisToPubV2.tex`).

| Paper section | Module(s) | Main Lean declarations |
|:--- |:--- |:--- |
| **Section 1**: Introduction & headline theorems | `Papers/arxiv_2512_21098/MainResults.lean`, `PaperLib/LinearAlgebra/Matrix/AffineSingular.lean` | `mk'_dieudonne_singular` (Theorem 1.1), `mk'_forall_cullisDet_eq_zero_and_affineCodim_eq_iff` (Theorem 1.2, repaired), `mk'_affineCodim_ge_of_forall_cullisDet_eq_zero` (Theorem 1.3), `lt_affineCodim_of_even_of_forall_cullisDet_eq_zero` |
| **Sections 2–3**: Notation, linear varieties & equational representations | `Papers/arxiv_2512_21098/LinearVariety.lean` | `affineCodim`, `eq_of_le_of_affineCodim_eq` (Lemma 3.9), `solAffineSubspace`, `solAffineSubspace_nonempty_iff_rank_eq` (Lemma 3.14), `exists_fullRank_eq_solAffineSubspace` (Lemma 3.18), `exists_rowSubset_fullRank_solAffineSubspace` (Lemma 3.20), `exists_isUnit_det_mul_eq_of_solAffineSubspace_eq` (Lemma 3.21), `solAffineSubspace_submatrix_of_rank_eq` (Corollary 3.22, repaired), `solAffineSubspace_map_mulVecLin` (Lemma 3.24), `linearCoordProj`, `affineCoordProj` |
| **Section 4**: Preliminaries from matroid theory | `Papers/arxiv_2512_21098/MatroidCobase.lean` | `matroidOfRank` (Lemma 4.7), `exists_isBase_isCobase_disjoint` (Lemma 4.11), `contract_indep_sdiff_iff_of_subset` (Corollary 4.14), `coindep_sdiff_union_of_restrict_cobase`, `dual_rank_restrict_le_sub` (Lemma 4.15), `coindep_sdiff_union_of_contract_restrict_cobase`, `dual_rank_contract_restrict_le_sub` (Corollary 4.16) |
| **Section 5**: Matroids of vector spaces & linear varieties | `Papers/arxiv_2512_21098/LinearVarietyMatroid.lean` | `dual_realizedMatroid_rank_eq_affineCodim` (Corollary 5.4), `surjective_coordProj_subtype_iff_realizedMatroid_indep` (Lemma 5.5), `realizedMatroid_indep_iff_forall_exists_eqOn` (Corollary 5.6), `realizedMatroidMapCoordProjIso` (Lemma 5.7), `coordSlice` (Lemma 5.15), `realizedMatroidMapCoordProjSliceIso` (Lemma 5.16), `colMatroid_eq_dual_realizedMatroid` (Lemma 5.17, Corollary 5.18), `IsReducedForCobasis`, `exists_isReducedForCobasis_solAffineSubspace` (Lemma 5.21), `IsReducedForCobasis.isCobase_insert_sdiff` & `IsReducedForCobasis.isCobase_symmDiff_of_ne` (Lemma 5.22, repaired) |
| **Section 6**: Preliminaries on Cullis's determinant & semi-cyclic shifts | `PaperLib/LinearAlgebra/Determinant/Cullis.lean`, `Papers/arxiv_2512_21098/PrelimCullis.lean` | `Matrix.cullisDet`, `Matrix.cullisDet_eq_sum_rowSelectProj` (Lemma 6.9), `cullisDetColAlternating` (Theorem 6.10), `cullisDet_add_smul_eq_eval` (Corollaries 6.11–6.12), `Matrix.cullisDet_snocOnes` (Lemma 6.13), `Matrix.cullisDet_eq_laplace_col` (Lemma 6.14), `Matrix.cullisDet_cyclicShiftRows` (Lemma 6.15), `Matrix.cullisDet_semiCyclicShiftRows` (Lemma 6.16), `cullisSCS`, `exists_cullisSCS` (Lemma 6.17), `altRowSumZeroSubmodule` |
| **Section 7, part 1**: Striking out & general codimension bound | `Papers/arxiv_2512_21098/StrikingOut.lean` | `cullisIns` (Lemma 7.2), `strikeVariety`, `strikingOutLifting` (Lemma 7.3), `exists_strikeVariety_codim_le_sub` (Corollary 7.4), `exists_strikeVariety_codim_le_sub_one` (Corollary 7.5), `affineCodim_ge_of_forall_cullisDet_eq_zero` (codimension lower bound), `cobase_row_ncard_le_one_of_affineCodim_eq` (row-intersection lemma) |
| **Section 7, part 2**: Cobases & common row relation | `Papers/arxiv_2512_21098/NullVector.lean`, `Papers/arxiv_2512_21098/Errata.lean` | `cobase_inter_col_nonempty_of_affineCodim_eq` (**P1**), `exists_ne_zero_vecMul_eq_zero_of_affineCodim_eq` (**P2**), `cobase_inter_col_nonempty_and_exists_vecMul_eq_zero` (common row-relation lemma), `remark_n_eq_k_sharpness`, `remark_n_eq_k_add_one_sharpness` |
| **Section 7, part 3**: Row-hyperplane criterion & classification | `Papers/arxiv_2512_21098/MainResults.lean`, `Papers/arxiv_2512_21098/Errata.lean` | `forall_cullisDet_eq_zero_iff_one_add_sum_eq_zero` (row-hyperplane criterion), `eq_altRowSumZeroSubmodule_of_affineCodim_eq`, `forall_cullisDet_eq_zero_and_affineCodim_eq_iff` & `forall_cullisDet_eq_zero_and_affineCodim_eq_iff_altRowSum` (Theorem 7.12, repaired), `nonvacuity_five_three_rat`, `nonvacuity_five_three_zmodTwo`, `impossibility_even_four_two` |
| **Statement-discrepancy counterexamples & disproofs** | `Papers/arxiv_2512_21098/Errata.lean`, `LinearVariety.lean`, `LinearVarietyMatroid.lean` | `thm_mainthm1_sufficiency_counterexample`, `thm_mainthm1_positive_dim_counterexample`, `thm_MaxDimKEvenAltSumZero_literal_disproof`, `thm_mainthm1_literal_disproof`, `cor_arbitraryFullRank_counterexample`, `cor_arbitraryFullRank_literal_disproof`, `alsReducedBNonzeroExchange_symmDiff_counterexample`, `alsReducedBNonzeroExchange_literal_disproof` |
