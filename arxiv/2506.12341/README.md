# Cohomology of linear cycle sets when the adjoint group is finite abelian

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Cohomology of linear cycle sets when the adjoint group is finite abelian*
- **Author(s)**: Jorge A. Guccione, Juan J. Guccione, Christian Valqui
- **Copyright**: Copyright © 2026 Jorge A. Guccione, Juan J. Guccione, Christian Valqui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12341 (`arXiv:2506.12341v2`); DOI: https://doi.org/10.1016/j.jalgebra.2026.05.001; Journal of Algebra (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the complete mathematical content of `arXiv:2506.12341`
(`Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`), covering:

- Section 1: linear cycle sets, Rump's equivalence with left braces, extensions of linear cycle
  sets by trivial ideals, crossed products, the normalized cochain complex
  $(\widehat{C}_N^{**}(H,I),\partial_{\mathrm{h}},\partial_{\mathrm{v}},D)$, and the isomorphism
  $\mathrm{H}^2_{\blackdiamond,\Yleft}(H,I) \simeq \mathrm{Ext}_{\blackdiamond,\Yleft}(H;I)$.
- Section 2: additivity and cyclic computation of Harrison cohomology $\mathrm{Harr}^1, \mathrm{Harr}^2$,
  standard symmetric $2$-cocycles, cocycle factorization over free additive and multiplicative
  magmas/semigroups, the explicit finite-presentation formula
  $\mathrm{H}^2_{\blackdiamond,\Yleft}(H,I) \simeq (\ker T_1 \cap \ker T_2 \cap \ker T_3)/\mathrm{Im}(S)$,
  and the recursive evaluation formula for the cocycle component $f$.
- Section 3: classification of admissible actions $(\blackdiamond,\Yleft)$ for a trivial linear
  cycle set $H = \bigoplus_{i=1}^n \mathbb{Z}_{d_i}$ via commuting endomorphisms $(A_i, B_i)$,
  closed-form formula for $f$, and the worked examples for $I = \mathbb{Z}_p$,
  $I = \mathbb{Z}_{p^2}$ ($n = 2$), and cyclic $H = \mathbb{Z}_d$ (including the identification
  with group cohomology $H^2(\mathbb{Z}_d, I)$ in Case (a)).
- Section 4: prime-power arithmetic lemmas and the complete classification of extensions of
  trivial $H = \mathbb{Z}_{p^\eta}$ by $I = \mathbb{Z}_{p^r}$ with $I$ in the socle across all
  four regimes ($r \le \eta$; $r > \eta$ for odd $p$ or $(\eta, r) = (1, 2)$; $p = 2, r \le \eta + 1$;
  and $p = 2, r > \eta + 1$).

Minor source discrepancies under the paper's standing assumptions are documented with verified Lean
counterexamples and sharp repairs under `## Formalization Notes` below.

## Module Map

### Paper Modules (`Papers/arxiv_2506_12341/`)

All declarations are scoped inside `namespace Papers.arxiv_2506_12341` and re-exported by
[`Papers/arxiv_2506_12341.lean`](Papers/arxiv_2506_12341/).

| Module | Paper Coverage |
| :--- | :--- |
| `CochainComplex.lean` | Section 1.4 normalized cochain diagram (`[1.23]`), `CohomologyH2`, `CohomologyH2Socle`, `cohomologyH2EquivExtWithActions`, line 509 counterexample; Section 2.1 standard symmetric $2$-cocycles (`stdSymmCocycleOn`, `exists_cohomologous_stdSymmCocycleOn`, Corollary 2.8). |
| `CocycleProperties.lean` | Section 2.2.1 cocycle identities (Proposition 2.9, Corollary 2.10, Lemma 2.11, Proposition 2.12, Corollary 2.13, Theorem 2.14, Proposition 2.15); Section 2.3 evaluation formula (Proposition 2.37) and line 1237 sign counterexample. |
| `FreeAddMagmaCocycle.lean` | Section 2.2.2 free additive magma and semigroup construction of $f_1$ (Definition 2.16, Proposition 2.18, Corollary 2.19, Proposition 2.20, Corollary 2.21). |
| `CocycleConstruction.lean` | Section 2.2.2 free multiplicative magma and semigroup extension `fMagma` / `fSemigroup` (Definition 2.25, Proposition 2.27, Proposition 2.28, Corollary 2.29). |
| `CocycleFactorization.lean` | Section 2.2.2 factorization criterion (Proposition 2.31) and main cocycle construction Theorem 2.33. |
| `CohomologyComputation.lean` | Section 2.2.3 coboundary characterization (Theorem 2.34), finite-presentation isomorphism Corollary 2.35 (`cohomT1`, `cohomT2`, `cohomT3`, `cohomS`, `cohomologyDataEquiv`), and $\Yleft = 0$ simplification. |
| `TrivialActionChar.lean` | Section 3.1 endomorphism characterization Proposition 3.1 (`IsTrivialActionEndos`, `trivialActionEquivIsExtensionAction`). |
| `TrivialCohomology.lean` | Section 3.1 Remark 3.2 and companion remarks (with line 1380 counterexample); Section 3.2 Theorem 3.4 (`trivial_cocycle_formula`); Section 3.3 socle specialization. |
| `PrimePowerArith.lean` | Section 4 arithmetic Lemmas 4.2 and 4.4 and companion remarks, divisibility equation `[4.14]`, and norm-sum identities. |
| `PrimePowerSubquotients.lean` | Endomorphism ring `AddMonoid.End (ZMod m) ≃+* ZMod m`, prime-power kernels/ranges/subquotients, cyclic shear equivalences (`cyclicCohomCaseAAddEquiv`, `cyclicCohomCaseBAddEquiv`), and Section 3.3 $I = \mathbb{Z}_{p^2}$ example shear operators (`ex36T1`, `ex36T2`, `ex36T3`, `ex36S`, `ex36Shear`, `ex36_shear_formulas`). |
| `CyclicTrivialBridge.lean` | Section 3.3 cyclic bridge connecting `CohomologyH2Socle` to the cyclic shear quotients (`cyclicTrivialCohomologyEquiv`, `cyclicCaseACohomEquiv`, `cyclicCaseBCohomEquiv`) and Section 4 parameter predicate `IsCyclicCocycleParam`. |
| `CyclicGroupCohomologyExample.lean` | Section 3.3 cyclic example Cases (a) and (b), identification with Mathlib's `groupCohomology` (`cyclicCaseACohomologyH2EquivGroupCohomology`), binomial norm expansion, and $c = 0$ specialization. |
| `TrivialExamples.lean` | Section 3.3 worked examples for $I = \mathbb{Z}_p$ (`exampleZpCohomologyH2Equiv`, `exampleZp_cocycle_formula`) and $I = \mathbb{Z}_{p^2}$ (`exampleZp2NonzeroCohomologyH2Equiv`, `exampleZp2ZeroCohomologyH2Equiv`). |
| `PrimePowerExtensions.lean` | Section 4.1 Proposition 4.6 ($r \le \eta$) and Section 4.2 Proposition 4.7 ($r > \eta$ for odd $p$, or $p = 2, (\eta, r) = (1, 2)$). |
| `TwoPowerExtensions.lean` | Section 4.3 Proposition 4.8 ($p = 2, r \le \eta + 1$), Section 4.4 Proposition 4.9 ($p = 2, r > \eta + 1$), and final Remark simplification with line 1936 counterexample. |

### Shared Library Modules (`PaperLib/`)

Reusable paper-independent definitions and textbook prerequisites formalized alongside this paper:

- `PaperLib/Algebra/LeftBrace/Extension.lean`: `LeftBrace.IsExtensionAction`,
  `LeftBrace.Extension`, `LeftBrace.ExtWithActions`, `LeftBrace.IsCrossedProdCocycle`,
  `LeftBrace.CrossedProd`, and the socle criterion for $\Yleft = 0$.
- `PaperLib/GroupTheory/GroupCohomology/Harrison.lean`: Harrison cohomology `AddGroup.Harr1` and
  `AddGroup.Harr2`, finite-product additivity, cyclic computation
  $\mathrm{Harr}^2(\mathbb{Z}/d\mathbb{Z}, I) \simeq I/dI$, and standard symmetric $2$-cocycles.

## Formalization Notes

Source file: `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex` (`arXiv:2506.12341`).
Each note below records a mathematical discrepancy found in the compiled TeX source under the
paper's standing assumptions, together with the verified counterexample under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and the repaired statement formalized in this repository.

1. **Index swap in $(\partial_{\mathrm{h}}^{11} + D_{01}^{11})(t)$ and downstream coboundary
   formulas** (`Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex:509`,
   `1116`, `1161–1165`, `1186`, `1380`):
   In the extension equivalence condition `[1.21]` (line 464), the
   right-action term is $h \blackdiamond \varphi(h) \Yleft h \cdot l$. Line 509 prints
   $l \blackdiamond t(h) \Yleft h \cdot l$ instead of $h \blackdiamond t(h) \Yleft h \cdot l$,
   causing the image of $(\partial_{\mathrm{v}}^{02}, \partial_{\mathrm{h}}^{11} + D_{01}^{11})$
   to fall outside the kernel of the total differential on degree-$2$ cochains whenever
   $h \blackdiamond -$ and $l \blackdiamond -$ differ on $\mathrm{Im}(\Yleft)$. The same swap
   propagates to Theorem 2.34 (`[2.24]`, line 1116; proof
   lines 1161–1165), the definition of $S$ in Corollary 2.35 (line 1186: $e_i \blackdiamond t_k$
   instead of $a_j \blackdiamond t_k$), and Section 3.1 Remark 3.2
   (line 1380: $B_i \circ A_i t_j$ instead of $B_i \circ A_j t_j$).
   - **Counterexamples**:
     - `Papers.arxiv_2506_12341.exists_counterexample_dhD11PaperRaw_not_cocycle`
       (`Papers/arxiv_2506_12341/CochainComplex.lean`) on
       $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}_2 \times \mathbb{Z}_2)$ and
       $I = \mathbb{Z}_2 \times \mathbb{Z}_2$.
     - `Papers.arxiv_2506_12341.exists_counterexample_cohomSTrivialPaperRaw_not_mem_ker`
       (`Papers/arxiv_2506_12341/TrivialCohomology.lean`) on
       $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}_6 \times \mathbb{Z}_6)$ and
       $I = \mathbb{Z}_3 \times \mathbb{Z}_3$.
   - **Repair**: Use $h \blackdiamond t(h) \Yleft h \cdot l$ in `dhD11` (`CochainComplex.lean`),
     $a_j \blackdiamond t_k \Yleft a_j \cdot e_i$ in `cohomS` and Theorem 2.34
     (`CohomologyComputation.lean`), and $B_i \circ A_j t_j$ in `cohomS_trivial_apply`
     (`TrivialCohomology.lean`). When $\Yleft = 0$, the term vanishes and both versions coincide.

2. **Sign in Proposition 2.37**
   (`Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex:1237`):
   The third sum in the statement is printed with a leading `+` sign, whereas the inductive step
   in the proof (line 1247, from Remark 2.26) has a `-` sign.
   - **Counterexample**: `Papers.arxiv_2506_12341.exists_counterexample_calculoDeF1PaperRaw_ne`
     (`Papers/arxiv_2506_12341/CocycleProperties.lean`) on
     $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}_3)$ and $I = \mathbb{Z}_9 \times \mathbb{Z}_9$ with
     $\ell = 3$ and $h_j = m = 1$ (actual value $(0, 0)$ vs. printed $(6, 0)$).
   - **Repair**: Replace `+` with `-` in line 1237; formalized as
     `Papers.arxiv_2506_12341.horizontalCocycleCond_segProd`.

3. **Missing factor $h$ in the final Remark of Section 4.4**
   (`Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex:1936`):
   For $a = -1 - 2^{r-\eta} k$ with $k \ne 0$ and $r + u \ge 2\eta$, line 1936 prints
   $h \blackdiamond y = (-1)^h (1 + 2^{r-\eta} k) y$, omitting the factor $h$ multiplying
   $2^{r-\eta} k$ in $(-1 - 2^{r-\eta} k)^h \equiv (-1)^h (1 + 2^{r-\eta} k h) \pmod{2^r}$.
   - **Counterexample**: `Papers.arxiv_2506_12341.exists_counterexample_remark44ActionPaperRaw`
     (`Papers/arxiv_2506_12341/TwoPowerExtensions.lean`) at $\eta = 2, r = 4, k = 2, h = 2, y = 1$
     (actual value $7^2 \cdot 1 = 1 \in \mathbb{Z}_{16}$ vs. printed $9 \in \mathbb{Z}_{16}$).
   - **Repair**: Replace $(1 + 2^{r-\eta} k)$ with $(1 + 2^{r-\eta} k h)$; formalized as
     `Papers.arxiv_2506_12341.two_pow_gt_succ_neg_ge_simplified`.

4. **Pointed normalization in the converse crossed-product characterization**
   (`Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex:430–454`):
   Assuming only that $I \times_{\beta, f}^{\blackdiamond, \Yleft} H$ is a linear cycle set (with
   $\beta, f$ normalized) does not force the pointed normalizations $h \blackdiamond 0 = 0$ and
   $0 \Yleft h = 0$: shifting $h \blackdiamond z = z + c$ and $y \Yleft h = -c$ for a nonzero
   constant $c \in I$ leaves the operations of $I \times_{0, 0}^{\blackdiamond, \Yleft} H$
   unchanged while violating `LeftBrace.IsExtensionAction`.
   - **Counterexample**: `LeftBrace.CrossedProd.exists_nontrivial_leftBrace_not_isExtensionAction`
     (`PaperLib/Algebra/LeftBrace/Extension.lean`).
   - **Repair**: Require the pointed normalizations $h \blackdiamond 0 = 0$ and $0 \Yleft h = 0$ in
     `LeftBrace.CrossedProd.isExtensionAction_and_isCrossedProdCocycle`.
