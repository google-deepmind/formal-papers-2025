# Linear relations between face numbers of levels in arrangements (`arxiv-2504.07752`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Linear relations between face numbers of levels in arrangements*
- **Author(s)**: Elizaveta Streltsova, Uli Wagner
- **Copyright**: `\Copyright{Elizaveta Streltsova and Uli Wagner}`
- **Source**: https://arxiv.org/abs/2504.07752 (`arXiv:2504.07752v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Lean 4 (`v4.36.0`, `module` system) formalization of *Linear relations between face numbers of levels in arrangements* by Elizaveta Streltsova and Uli Wagner (`arXiv:2504.07752v1`). All declarations live strictly inside `namespace Papers.arxiv_2504_07752` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with no `sorry`s and no custom axioms.

## Formalization Notes

Two minor mathematical discrepancies and one minor notation slip in the compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`) were identified during formalization, verified via explicit counterexamples in [`Errata.lean`](Papers/arxiv_2504_07752/Errata.lean), and sharply repaired so that all downstream results in the paper hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Boundary case $n = r$, $F = 0$ in `lem:Farkas` (`socg25-DS_arxiv.tex:435-438`, `arXiv:2504.07752v1`, Section 2)**:
   - **Issue**: Lemma `lem:Farkas` states that for every $F \in \{-1, 0, +1\}^n$, $F \notin \mathcal{F}^*(V)$ if and only if $F \le G$ for some $G \in \mathcal{F}(V)$, and symmetrically $F \notin \mathcal{F}(V)$ if and only if $F \le G$ for some $G \in \mathcal{F}^*(V)$. While the first equivalence holds without restriction, the second equivalence fails when $n = r$ and $F = 0$. Because $\mathcal{F}(V)$ consists of sign patterns of $\langle u, v_i \rangle$ for **nonzero** $u \in \mathbb{R}^r$, and no nonzero $u \in \mathbb{R}^r$ is orthogonal to $r$ linearly independent vectors, $0 \notin \mathcal{F}(V)$. On the other hand, when $n = r$, the $r$ columns of $V$ form a basis of $\mathbb{R}^r$, so $V$ admits no nontrivial linear dependencies ($\mathcal{F}^*(V) = \emptyset$), and hence there is no $G \in \mathcal{F}^*(V)$ with $0 \le G$.
   - **Formalized Counterexample & Sharp Repairs (`Papers/arxiv_2504_07752/Errata.lean`)**:
     - `Papers.arxiv_2504_07752.lem_Farkas_counterexample`: exhibits $n = r = 1$, $V = \begin{pmatrix} 1 \end{pmatrix}$ (satisfying $1 \le r \le n$, general position, and pointedness), and $F = 0$, proving $F \notin \mathcal{F}(V)$ while $\neg \exists G \in \mathcal{F}^*(V), F \le G$.
     - `Papers.arxiv_2504_07752.lem_Farkas_second_equiv_sharp_of_lt`: proves the unrestricted second equivalence $F \notin \mathcal{F}(V) \iff \exists G \in \mathcal{F}^*(V), F \le G$ whenever $r < n$ (including $F = 0$).
     - `Papers.arxiv_2504_07752.lem_Farkas_second_equiv_sharp_of_ne_zero`: proves the second equivalence for all $r \le n$ (including $r = n$) whenever $F \neq 0$. Every downstream application of `lem:Farkas` in `arXiv:2504.07752v1` (in `lem:char-extremal` / `isExtremalSet_iff_no_dependency`, `cor:neighborly-alternative`, and `thm:f-fstar` in [`OpenConeEuler.lean`](Papers/arxiv_2504_07752/OpenConeEuler.lean)) satisfies one of these two conditions.

2. **Missing power factor $(x - 1)^{j - (t - k)}$ in the inversion identity of `lem:g-f` (`socg25-DS_arxiv.tex:633-654`, `arXiv:2504.07752v1`, Section 3.1)**:
   - **Issue**: Starting from the bivariate polynomial identity
     $$f(x, y) = \sum_{s=0}^{d} \sum_{t=0}^{n} f_{s,t} x^s y^t = \sum_{j=0}^{r} \sum_{k=0}^{n-r} g_{j,k} (x + y)^j (1 + x)^{r - j} y^k,$$
     expanding $(x + y)^j = \sum_{a=0}^j \binom{j}{a} y^a x^{j - a}$ shows that the coefficient of $y^t$ in $(x + y)^j (1 + x)^{r - j} y^k$ (for $k \le t$) is $\binom{j}{t - k} x^{j - (t - k)} (1 + x)^{r - j}$, not $\binom{j}{t - k} (1 + x)^{r - j}$ as written in `socg25-DS_arxiv.tex:645-651`. Upon substituting $x \mapsto x - 1$, $x^{j - (t - k)}$ becomes $(x - 1)^{j - (t - k)}$ (which equals $(x - 1)^j$ when $k = t$). Consequently, the displayed polynomial equation in `lem:g-f` (`socg25-DS_arxiv.tex:640-642`) omits $(x - 1)^j$ in $\sum_j g_{j,t} x^{r-j}$ on the left-hand side and $(x - 1)^{j - (t - k)}$ in the $k < t$ sum on the right-hand side.
   - **Formalized Counterexample & Sharp Repairs (`Papers/arxiv_2504_07752/Errata.lean`)**:
     - `Papers.arxiv_2504_07752.lem_g_f_counterexample`: exhibits the genuine single-mutation pair `counterexW` $\to$ `counterexV` ($n = 3, r = 2$, $W = [(1, 0), (0, 1), (-1, -1)]$, $V = [(1, 0), (0, 1), (-1, 1)]$), where $f = f(V) - f(W)$ and $g = g(W \to V)$ satisfy all support hypotheses and `eq:f-g-to-be-inverted`, yet at $t = 0$ the unamended formula evaluates to $X^2 - 1 = 2X - 1$, which fails at $X = 1$.
     - `Papers.arxiv_2504_07752.lem_g_f_repair`, `Papers.arxiv_2504_07752.lem_g_f_repair_of_sum_eq_zero`, `Papers.arxiv_2504_07752.eq_zero_of_sum_sub_one_pow_mul_X_pow_eq_zero`, and `Papers.arxiv_2504_07752.gCoeffs_eq_of_eq_fCoeffs`: prove the corrected polynomial recurrence with $(X - 1)^{j - (t - k)} X^{r - j}$, the `range r` recurrence whenever $\sum_{j=0}^r g_{j, t} = 0$ (which holds for every $g$-matrix by the row skew-symmetry $g_{r-j, k} = -g_{j, k}$), linear independence of $\{(X - 1)^j X^{r - j}\}_{0 \le j \le r}$, and unique inductive recovery of $g_{j, t}$ from $(f_{s, \ell})_{\ell \le t}$.
     - `Papers.arxiv_2504_07752.gCoeffs_eq_of_eq_mvPoly`: proves unconditional uniqueness of $(g_{j, k})_{0 \le j \le r, 0 \le k \le n-r}$ from `eq:f-g-to-be-inverted` directly over $\mathbb{R}$ without requiring $\sum_j g_{j, k} = 0$.
     - All downstream uses of `lem:g-f` (uniqueness of the $g$-matrix, `cor:g-pair-dual`, `prop:f-neighborly-coneighborly`, `thm:f*-g*`, and injectivity of $T_{n,r}$ and $S_{n,r}$) use the verified inductive recovery and polynomial uniqueness theorems and hold unconditionally.

3. **Minor notation note in Appendix A (`socg25-DS_arxiv.tex:832`, `arXiv:2504.07752v1`)**:
   - Under the standing hypotheses of Lemma `gjk-nbly` ($V$ is $k$-coneighborly and $W$ is $j$-neighborly), line 832 briefly swaps the symbols $V/v_i$ and $W/w_i$ in prose when stating that contractions are $(j-1)$-neighborly and $k$-coneighborly. In [`NeighborlyGMatrix.lean`](Papers/arxiv_2504_07752/NeighborlyGMatrix.lean), the proof uses the exact properties (`V/v_i` is $k$-coneighborly and `W/w_i` is $(j-1)$-neighborly).

## Module Structure & Paper Correspondence

| Module | Paper Section / Results | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv-2504.07752.Basic` | Sec. 1.1–1.2, `def:f-poly`, `obs:f-antipodal-symm`, `def:fstar-poly` | `configMatrix`, `IsPointed`, `dissectionPatterns`, `dependencyPatterns`, `fCount`, `fMat`, `fPoly`, `pPoly`, `fStarCount`, `fStarMat`, `fStarPoly`, `pStarPoly`, `fCount_antipodal`, `fPoly_eval_antipodal` |
| `Papers.arxiv-2504.07752.GaleNeighborly` | Sec. 2, `def:Gale`, `lem:Farkas` (1st equiv), `lem:char-extremal`, `cor:neighborly-alternative`, `ex:cyclic-cocyclic` | `IsGaleDualConfig`, `exists_isGaleDualConfig`, `IsExtremalSet`, `IsJNeighborly`, `IsNeighborly`, `IsKConeighborly`, `IsConeighborly`, `isNeighborly_cyclicConfig`, `isConeighborly_cocyclicConfig` |
| `Papers.arxiv-2504.07752.EulerDehnSommerville` | Sec. 1.1 (`eq:total-number-faces`, `eq:f-tutte`), Sec. 3.2 deletions & contractions | `deleteConfig`, `contractConfig`, `isGaleDualConfig_contract_delete`, `isGaleDualConfig_delete_contract`, `fPoly_eval_int_one`, `totalFaces_eq_sum_choose` |
| `Papers.arxiv-2504.07752.OpenConeEuler` | Sec. 2 proof of `thm:f-fstar` (`eq:fstar-f`, `eq:f-fstar`) | `fStarPoly_eval_eq_fPoly`, `fPoly_eval_eq_fStarPoly`, `fStarPoly_eq_fPoly_sum`, `fPoly_eq_fStarPoly_sum` |
| `Papers.arxiv-2504.07752.ContinuousMotion` | Sec. 3 generic continuous motion & combinatorial-type invariance | `minorDet`, `SameMinorSign`, `fPoly_eq_of_path_inGeneralPosition` |
| `Papers.arxiv-2504.07752.SingleMutations` | Sec. 3.1 single mutations & simplicial mutation cells | `IsSingleMutation`, `IsMutationCell`, `exists_isMutationCell` |
| `Papers.arxiv-2504.07752.MutationTypes` | Sec. 3.1 mutation types `(j, k)` & `lem:mutation` (`eq:f-g-mutation`) | `IsMutationOfType`, `IsMutationOfType.j_ne_zero_of_isPointed`, `fPoly_sub_of_isMutationOfType` |
| `Papers.arxiv-2504.07752.ContractionMutations` | Sec. 3.2 single-step contraction behavior under mutations | `fPoly_contractConfig_sub_of_isMutationOfType` |
| `Papers.arxiv-2504.07752.DehnSommerville` | App. B (`app_proof-DS`), `thm:DS-levels` (`eq:DS-f-poly`, `eq:DS-f-numbers`) | `fPoly_dehnSommerville`, `fCount_dehnSommerville`, `fPoly_dehnSommerville_polytope` |
| `Papers.arxiv-2504.07752.MutationChains` | Sec. 3 & 4 connectivity by mutations (global & halfspace/pointed) | `MutationChain`, `exists_halfspace_mutationChain`, `exists_mutationChain` |
| `Papers.arxiv-2504.07752.Errata` | Source discrepancy counterexamples & sharp repairs (`lem:Farkas`, `lem:g-f`) | `lem_Farkas_counterexample`, `lem_Farkas_second_equiv_sharp_of_lt`, `lem_g_f_counterexample`, `lem_g_f_repair`, `gCoeffs_eq_of_eq_mvPoly` |
| `Papers.arxiv-2504.07752.GMatrix` | Sec. 1.1–1.2 & Sec. 3.1 (`def:g-pair`, `thm:f-g`, `thm:f*-g*`, `cor:g-pair-dual`, `prop:f-neighborly-coneighborly`) | `gMatSingle`, `gMatChain`, `gMat`, `gMatReal`, `gPoly`, `fPoly_sub_eq_gPoly`, `fCount_sub_eq_gMat`, `fStarPoly_sub_eq_gPoly`, `gMat_galeDual`, `prop_f_neighborly_coneighborly` |
| `Papers.arxiv-2504.07752.PointMutationCells` | Sec. 4 `lem:basis1`/`lem:basis` & canonical point-set mutation pivots | `lem_basis`, `lem_basis_of_ne_zero`, `canonical_point_mutation` |
| `Papers.arxiv-2504.07752.PointMutations` | Sec. 4 `obs:point-mutation` | `regionOfLabeledPoints`, `hyperplaneFun`, `obs_point_mutation`, `obs_point_mutation_path` |
| `Papers.arxiv-2504.07752.AllMutationTypes` | Sec. 4 `lem:all-mutations` | `exists_pointed_mutationChain_allTypes`, `lem_all_mutations`, `lem_all_mutations_seq` |
| `Papers.arxiv-2504.07752.ContractionGMatrix` | Sec. 3.2 `lem:g-contraction` contraction and deletion sum identities | `gMat_contractConfig_eq_of_neg`, `gMat_contractConfig_eq_of_pos`, `sum_gMat_contractConfig`, `sum_gMat_deleteConfig`, `isExtremalSet_mono_card` |
| `Papers.arxiv-2504.07752.NeighborlyGMatrix` | Sec. 3.2 (`gjk-nbly`) & App. A (`sec:proof-gjk-nbly`) (`eq:g0k-nbly`, `eq:gleqjk-nbly`, `eq:gjk-nbly`) | `gMat_zero_of_forall_fCount_eq_zero_isPointed`, `sum_gMat_of_forall_fCount_isExtremalSet`, `gMat_of_isConeighborly_isNeighborly`, `gMat_pos_of_isConeighborly_isNeighborly`, `gMatReal_pos_cocyclicConfig_cyclicConfig` |
| `Papers.arxiv-2504.07752.GSpaceSpaces` | Sec. 1 & 4 skew-symmetric $g$-spaces $\mathfrak{G}_{n,r}, \mathfrak{G}^0_{n,r}$ and linear transforms $T_{n,r}, S_{n,r}$ | `GMatSpace`, `GMatPointedSpace`, `gMatSpaceEquiv`, `gMatPointedSpaceEquiv`, `finrank_GMatSpace`, `finrank_GMatPointedSpace`, `gToFDiffMap`, `gToFDiffMap_injOn_GMatSpace`, `gToFStarDiffMap` |
| `Papers.arxiv-2504.07752.GSpacePointed` | Sec. 4 pointed $g_{0,k} = 0$, $\mathfrak{G}^0_{n,r}$ spanning, and $\mathfrak{F}^0_{n,r}, (\mathfrak{F}^*_{n,r})^0$ descriptions | `gToFStarDiffMap_injective`, `GMatrixSpan`, `GMatrixPointedSpan`, `FMatrixAffineSpan`, `FMatrixPointedAffineSpan`, `FStarMatrixAffineSpan`, `FStarMatrixPointedAffineSpan`, `gMat_zero_row_eq_zero_of_isPointed`, `GMatrixPointedSpan_eq_GMatPointedSpace` |
| `Papers.arxiv-2504.07752.GSpaceMain` | Sec. 1 & 4 main theorems `thm:f-g`, `thm:f*-g*`, `thm:f-space-g-space`, `thm:f-space-g-space-pointed`, `thm:fstar-space-gstar-space-pointed` | `GMatrixSpan_eq_GMatSpace`, `thm_f_g`, `thm_f_space_g_space`, `thm_f_space_g_space_pointed`, `thm_fstar_gstar`, `thm_fstar_space_gstar_space_pointed`, `witness_main_theorems_nonvacuous` |
| `Papers.arxiv-2504.07752` | Root barrel export of the package | Imports all 20 package modules |
