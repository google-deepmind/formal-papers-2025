# Root monoids and active algebraic groups (`arXiv:2510.16638`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Root monoids and active algebraic groups*
- **Author(s)**: Ekaterina Nistiuk (Presnova), Yulia Zaitseva
- **Copyright**: Copyright © 2025 Ekaterina Nistiuk (Presnova), Yulia Zaitseva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16638 (`arXiv:2510.16638v1`); arXiv math.AG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes Ekaterina Nistiuk (Presnova) and Yulia Zaitseva, *Root monoids and active algebraic groups* (`arXiv:2510.16638v1`, source file `activemon22en_clean.tex`). Every definition, construction, lemma, proposition, theorem, remark, and worked example across Sections 1–9 is formalized in `namespace Papers.arxiv_2510_16638` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical algebraic-group (`TauCeti.Algebra.AlgebraicGroup`, `CommHopfAlgCat`), toric geometry (`TauCeti.Toric`, `PaperLib.AlgebraicGeometry.Toric.OrbitClosure`, `PaperLib.AlgebraicGeometry.Toric.NormalSeparated`), locally nilpotent derivation (`PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent`), convex cone duality (`TauCeti.Geometry.Convex.Cone`), and `Mathlib` algebraic-geometry (`AlgebraicGeometry.Scheme`, `IsOpenImmersion`) carriers.

- **Source Discrepancies**: Four minor repairable discrepancies in the preprint (unlabeled Eq. (5) in Section 3.1, three local statements in Section 8, an omitted orbit-closure hypothesis in Lemma 9.3, and the non-active center remark in Remark 9.4) are recorded in [Formalization Notes](#formalization-notes), each accompanied by a formal counterexample on canonical toric carriers and a formally proved sharp repair covering all downstream results.

## Module Map

| Module | Paper Section(s) | Key Contents |
|---|---|---|
| [`Papers/arxiv_2510_16638.lean`](Papers/arxiv_2510_16638/) | All | Top-level umbrella importing all 16 submodules |
| [`Defs.lean`](Papers/arxiv_2510_16638/Defs.lean) | Section 2 | `ToricRing`, `ToricPoint`, `charMonomial`, Zariski topology (`zariskiZeroLocus`, `zariskiClosure`), `LatticeTorus`, `oneParamSubgroup`, `faceSubtorus`, `distinguishedPoint`, `torusOrbit`, `torusOrbitClosure`, `faceOpenSubset` |
| [`DemazureRoots.lean`](Papers/arxiv_2510_16638/DemazureRoots.lean) | Section 2.2, Section 4.1 | `IsDemazureRoot`, `demazureDerivation`, `isLocallyNilpotent_demazureDerivation`, `demazureExpAlgHom`, `demazureActPoint`, `IsCompatibleRootFamily`, `rootComulLinear`, `rootCounit` |
| [`AffineMonoid.lean`](Papers/arxiv_2510_16638/AffineMonoid.lean) | Section 5.1 | Krull dimension of polynomial and torus Hopf algebras, `actionCoactAlgHom`, `actionImageSubalgebra`, `IsActiveSemidirectGroup`, `remark_5_2_dim_le_of_isActiveSemidirectGroup`, `isActiveSemidirectGroup_iff_linearIndependent` |
| [`UnipotentLieExpCore.lean`](Papers/arxiv_2510_16638/UnipotentLieExpCore.lean) | Section 3.1, Section 5 | Characteristic-zero unipotent exponential isomorphism `unipotentExpAlgEquiv` and abelian Hopf isomorphism `unipotentExpBialgEquivOfIsLieAbelian` |
| [`UnipotentLieExp.lean`](Papers/arxiv_2510_16638/UnipotentLieExp.lean) | Section 3.1, Section 5 | `unipotent_torus_diagonalization_split`, `unipotent_torus_diagonalization_torus`, `unipotent_torus_diagonalization_bialg_of_isLieAbelian` |
| [`SemidirectProduct.lean`](Papers/arxiv_2510_16638/SemidirectProduct.lean) | Section 3 | `lemma_3_1_diagonalization`, `lemma_3_1_diagonalization_split`, `SemidirectGroup`, `semidirectGroup_beta_mul`, `eq5_printed_formula_false`, `thetaAction`, `semidirectComulAlgHom`, `prop_3_2_comult`, `prop_3_2_comult_laurent` |
| [`RootMonoid.lean`](Papers/arxiv_2510_16638/RootMonoid.lean) | Section 4, Theorem 1.1 | `rootComulAlgHom`, `rootComulAlgHom_coassoc`, `RootMonoidPoint`, `RootFaceGroup`, `isInvertible_rootMul_iff_mem_faceOpenSubset`, `theorem_4_2_root_monoid`, `rootMul_comm_iff`, `lemma_4_6_exists_compatible_root_family`, `prop_4_5_exists_root_monoid` |
| [`ToricConeRecovery.lean`](Papers/arxiv_2510_16638/ToricConeRecovery.lean) | Section 5 | `algebraWeightSemigroup`, `fg_algebraWeightSemigroup`, `saturated_algebraWeightSemigroup`, `toric_cone_of_graded_loc_subalgebra`, `isCompatibleRootFamily_of_comul_closed`, `toricRing_invariant_under_rootDerivations`, `rootComulAlgHom_eq_semidirectComulAlgHom` |
| [`ToricMonoidOpenBridge.lean`](Papers/arxiv_2510_16638/ToricMonoidOpenBridge.lean) | Section 5 | `injective_of_isOpenImmersion_specMap`, `exists_isLocalization_away_of_isOpenImmersion_toricRing`, `gaSemidirectAction`, `semidirectCoordHopfEquivToricRing`, `gaSemidirectCoordEquivStdToricRing`, `subalgebra_graded_and_comul_of_bialgHom`, `semidirectAction_iso_gaSemidirectAction` |
| [`ActiveTorusAction.lean`](Papers/arxiv_2510_16638/ActiveTorusAction.lean) | Section 5 | `stdThetaHom`, `stdThetaHom_surjective`, `stdSemidirectToricEquiv`, `torusActAlgHom`, `graded_of_torusAct_invariant` |
| [`ActiveMonoid.lean`](Papers/arxiv_2510_16638/ActiveMonoid.lean) | Section 5, Theorem 1.2 | `IsActiveSemidirect`, `isActiveSemidirect_iff_linearIndependent`, `remark_5_2_dim_le`, `rootMonoidUnitAction`, `rootMonoid_unitGroup_active_iff`, `lemma_5_4_isLieAbelian`, `prop_5_3_active_monoid_is_toric`, `theorem_5_5_active_monoid_classification`, `remark_5_6_exists_active_monoid`, `active_monoid_nonvacuous_witness` |
| [`Idempotents.lean`](Papers/arxiv_2510_16638/Idempotents.lean) | Section 7 | `IsRootIdempotent`, `rootIdempotents`, `orbitIdempotents`, `isZariskiClosed_rootIdempotents`, `lemma_7_2_sup_isFaceOf`, `lemma_7_2_cone_tau_gamma_isFaceOf`, `lemma_7_3_exists_mem_perp_pair_one`, `theorem_7_1_orbit_idempotents` |
| [`DemazureOrbits.lean`](Papers/arxiv_2510_16638/DemazureOrbits.lean) | Section 8.1 | `exists_face_mem_torusOrbit`, `akz2012_prop_2_1`, `zariskiClosure_oneParamOrbit_eq_demazureOrbit`, `IsDemazureConnected`, `akz2012_lemma_2_2` |
| [`IdempotentClosure.lean`](Papers/arxiv_2510_16638/IdempotentClosure.lean) | Section 8.2 | `HasUniquePerpRoot`, `unipotentSubgroupGamma`, `conjSubtorus`, `lemma_8_2_idempotents_invariant_faceSubtorus`, `lemma_8_3_idempotents_inter_orbitClosure_invariant`, `lemma_8_4_fixed_under_oneParam_iff`, `lemma_8_5_closure_subset_unipotentOrbit`, `lemma_8_6_unipotentOrbit_subset_union`, `lemma_8_7_orbitIdempotents_single_faceSubtorus_orbit`, `lemma_8_8_face_orbitIdempotents_subset_closure`, `theorem_8_1_idempotent_closure`, `theorem_8_1_part2_active_conj_orbit`, and Section 8 counterexamples |
| [`Center.lean`](Papers/arxiv_2510_16638/Center.lean) | Section 9 | `rootCenter`, `lemma_9_1_face_inv_charMonomial`, `lemma_9_1_existsUnique_face_inv`, `centerDiffTerm`, `mem_rootCenter_iff_general`, `lemma_9_3_centerDiffTerm_eq_zero_of_mem_orbitClosure`, `theorem_9_2_active_center`, `remark_9_4_commutative_center` |
| [`Examples.lean`](Papers/arxiv_2510_16638/Examples.lean) | Section 6, Example 9.5 | Affine space $\mathbb{A}^n$ (`affineRootMul_apply`, `affineRootMonoid_active_iff`), $\mathbb{A}^4$ examples (`example_6_1_nonactive_A4`, `example_6_1_active_A4`), cylinder over quadratic cone (`quadCylRootMul_apply`, `quadCyl_active_iff`), `example_9_5_quadCyl_center`, and Section 9 counterexamples |

## Paper-to-Lean Result Index

- **Theorem 1.1** (Introduction): `Papers.arxiv_2510_16638.theorem_4_2_root_monoid`, `Papers.arxiv_2510_16638.rootComulAlgHom` (`RootMonoid.lean`)
- **Theorem 1.2** (Introduction): `Papers.arxiv_2510_16638.theorem_5_5_active_monoid_classification`, `Papers.arxiv_2510_16638.rootMonoid_unitGroup_active_iff` (`ActiveMonoid.lean`)
- **Lemma 3.1**: `Papers.arxiv_2510_16638.lemma_3_1_diagonalization`, `Papers.arxiv_2510_16638.lemma_3_1_diagonalization_split` (`SemidirectProduct.lean`)
- **Proposition 3.2**: `Papers.arxiv_2510_16638.prop_3_2_comult`, `Papers.arxiv_2510_16638.prop_3_2_comult_laurent` (`SemidirectProduct.lean`)
- **Theorem 4.2**: `Papers.arxiv_2510_16638.theorem_4_2_root_monoid`, `Papers.arxiv_2510_16638.rootComulAlgHom_coassoc`, `Papers.arxiv_2510_16638.rootUnitGroup_mulEquiv` (`RootMonoid.lean`)
- **Remark 4.4**: `Papers.arxiv_2510_16638.rootMul_comm_iff`, `Papers.arxiv_2510_16638.rootComulAlgHom_cocommutative_iff` (`RootMonoid.lean`)
- **Proposition 4.5**: `Papers.arxiv_2510_16638.prop_4_5_exists_root_monoid` (`RootMonoid.lean`)
- **Lemma 4.6**: `Papers.arxiv_2510_16638.lemma_4_6_exists_compatible_root_family` (`RootMonoid.lean`)
- **Definition 5.1 & Remark 5.2**: `Papers.arxiv_2510_16638.IsActiveSemidirect`, `Papers.arxiv_2510_16638.isActiveSemidirect_iff_linearIndependent`, `Papers.arxiv_2510_16638.remark_5_2_dim_le` (`ActiveMonoid.lean`)
- **Proposition 5.3**: `Papers.arxiv_2510_16638.prop_5_3_active_monoid_is_toric` (`ActiveMonoid.lean`)
- **Lemma 5.4**: `Papers.arxiv_2510_16638.lemma_5_4_isLieAbelian` (`ActiveMonoid.lean`)
- **Theorem 5.5**: `Papers.arxiv_2510_16638.theorem_5_5_active_monoid_classification`, `Papers.arxiv_2510_16638.rootMonoid_unitGroup_active_iff` (`ActiveMonoid.lean`)
- **Remark 5.6**: `Papers.arxiv_2510_16638.remark_5_6_exists_active_monoid` (`ActiveMonoid.lean`)
- **Section 6.1 & 6.2 Examples**: `Papers.arxiv_2510_16638.affineRootMul_apply`, `Papers.arxiv_2510_16638.example_6_1_nonactive_A4`, `Papers.arxiv_2510_16638.example_6_1_active_A4`, `Papers.arxiv_2510_16638.quadCylRootMul_apply`, `Papers.arxiv_2510_16638.quadCyl_active_iff` (`Examples.lean`)
- **Theorem 7.1**: `Papers.arxiv_2510_16638.theorem_7_1_orbit_idempotents` (`Idempotents.lean`)
- **Lemmas 7.2 & 7.3**: `Papers.arxiv_2510_16638.lemma_7_2_sup_isFaceOf`, `Papers.arxiv_2510_16638.lemma_7_2_cone_tau_gamma_isFaceOf`, `Papers.arxiv_2510_16638.lemma_7_3_exists_mem_perp_pair_one` (`Idempotents.lean`)
- **Section 8.1 (`[AKZ2012]` Prop. 2.1 & Lemma 2.2)**: `Papers.arxiv_2510_16638.akz2012_prop_2_1`, `Papers.arxiv_2510_16638.akz2012_lemma_2_2` (`DemazureOrbits.lean`)
- **Theorem 8.1 & Lemmas 8.2–8.8**: `Papers.arxiv_2510_16638.theorem_8_1_idempotent_closure`, `Papers.arxiv_2510_16638.theorem_8_1_part2_active_conj_orbit`, and `lemma_8_2_*` through `lemma_8_8_*` (`IdempotentClosure.lean`)
- **Lemma 9.1**: `Papers.arxiv_2510_16638.lemma_9_1_face_inv_charMonomial`, `Papers.arxiv_2510_16638.lemma_9_1_existsUnique_face_inv` (`Center.lean`)
- **Theorem 9.2**: `Papers.arxiv_2510_16638.theorem_9_2_active_center` (`Center.lean`)
- **Lemma 9.3**: `Papers.arxiv_2510_16638.lemma_9_3_centerDiffTerm_eq_zero_of_mem_orbitClosure` (`Center.lean`)
- **Remark 9.4**: `Papers.arxiv_2510_16638.mem_rootCenter_iff_general`, `Papers.arxiv_2510_16638.remark_9_4_commutative_center` (`Center.lean`)
- **Example 9.5**: `Papers.arxiv_2510_16638.example_9_5_quadCyl_center`, `Papers.arxiv_2510_16638.example_9_5_implied_fifth_eq` (`Examples.lean`)

## Formalization Notes

This section records verified minor discrepancies identified in the source preprint *Root monoids and active algebraic groups* by Ekaterina Nistiuk (Presnova) and Yulia Zaitseva (`arXiv:2510.16638v1`, compiled TeX file `activemon22en_clean.tex`). Every discrepancy below is locally repairable; for each item we provide both a formal counterexample to the literal printed text (under standard Lean axioms) and a formally proved sharp repair covering all downstream results in the paper.

---

### 1. Multiplication formula in $\overline{\beta}$-coordinates (Section 3.1, Eq. (5), immediately after Eq. (4))

- **Source location**: `activemon22en_clean.tex:219` (`arXiv:2510.16638v1`)
- **Printed statement**:
  $$(t \cdot \overline{\beta}) \cdot (t' \cdot \overline{\beta'}) = tt' \cdot (\overline{\beta} + \overline{\chi}^{-1}(t)\overline{\beta'}).$$
- **Discrepancy**: Comparing with Eq. (4) (`activemon22en_clean.tex:216`), $(\overline{\alpha} \cdot t) \cdot (\overline{\alpha'} \cdot t') = (\overline{\alpha} + \overline{\chi}(t)\overline{\alpha'}) \cdot tt'$, and using $t \cdot \overline{\beta} = (\overline{\chi}(t)\overline{\beta}) \cdot t$, conjugation moves $t'$ past $\overline{\beta}$ rather than $t$ past $\overline{\beta'}$. Thus the roles of $(t, \overline{\beta})$ and $(t', \overline{\beta'})$ are swapped in the printed formula.
- **Formal counterexample**: `Papers.arxiv_2510_16638.eq5_printed_formula_false` (`SemidirectProduct.lean`), over any field $K$ of characteristic zero (including all algebraically closed fields of characteristic zero) with $M = \mathbb{Z}$, $\chi(0) = 1$, $t = 1$, $t' = 2$, $\beta = 1$, $\beta' = 0$.
- **Sharp repair**:
  $$(t \cdot \overline{\beta}) \cdot (t' \cdot \overline{\beta'}) = tt' \cdot (\overline{\chi}^{-1}(t')\overline{\beta} + \overline{\beta'}),$$
  proved in `Papers.arxiv_2510_16638.semidirectGroup_beta_mul` and `Papers.arxiv_2510_16638.betaCoord_mul` (`SemidirectProduct.lean`). Downstream Proposition 3.2 is unaffected and holds as stated.

---

### 2. Section 8: choice of Demazure root for $H_\gamma$, invariance in Lemma 8.3, and $T$ vs. $R_\tau$ in Theorem 8.1(2)

#### 2a. Root selection for $H_\gamma$
- **Source location**: `activemon22en_clean.tex:564` (`arXiv:2510.16638v1`)
- **Printed statement**: For each $r = 1, \dots, s$ with $p_r \notin \gamma$, choose from $\{e_1^{(r)}, e_2^{(r)}\}$ "the Demazure root *not lying* in $\gamma^\perp$" to define $H_r$ and $H_\gamma = \langle H_1, \dots, H_s \rangle$.
- **Discrepancy**: By Eq. (21) (`activemon22en_clean.tex:594`, `[AKZ2012, Lemma 2.2]`), a root $e$ connects $O_\gamma$ to $O_{\mathrm{cone}(\gamma, \rho)}$ if and only if $e \in \gamma^\perp$; a root not in $\gamma^\perp$ acts trivially on $O_\gamma$ and fixes $x_{\mathrm{cone}(\tau,\gamma)}$, so the subgroup generated by roots not in $\gamma^\perp$ cannot move $x_{\mathrm{cone}(\tau,\gamma)}$ to $E_\gamma$.
- **Formal counterexample**: `Papers.arxiv_2510_16638.section_8_not_perp_root_counterexample` (`IdempotentClosure.lean`), on $\mathbb{A}^2$ with $\tau = \mathrm{cone}(p_1)$, $\gamma = \mathrm{cone}(p_2)$, $e_1 = (-1, 0) \in \gamma^\perp$, $e_2 = (-1, 1) \notin \gamma^\perp$: $H_{e_2}$ fixes $x_\sigma = (0,0)$ while $E_\gamma \neq \varnothing$ contains $(1, 0) \neq (0, 0)$.
- **Sharp repair**: Choose the unique root $e \in \{e_1^{(r)}, e_2^{(r)}\}$ *lying in* $\gamma^\perp$ (`Papers.arxiv_2510_16638.gammaPerpRoot`, `unipotentSubgroupGamma`, `theorem_8_1_idempotent_closure` in `IdempotentClosure.lean`).

#### 2b. Scope of $H_i$-invariance in Lemma 8.3
- **Source location**: `activemon22en_clean.tex:613` (`arXiv:2510.16638v1`)
- **Printed statement**: "The set of idempotents in $X_\sigma$ is invariant under all $H_i$ with $p_i \in \tau$. In particular, the set of idempotents is invariant under $H_\gamma$."
- **Discrepancy**: The proof uses $\overline{R_i x} = H_i x$, which holds for points $x \in \overline{O_\gamma}$ (or whenever $H_i$ acts nontrivially on the orbit of $x$ via $R_i$), but fails on the full set of idempotents $E(X_\sigma)$ when $e_i \in \beta^\perp$ on a different face $\beta$ with $E_\beta = \varnothing$.
- **Formal counterexample**: `Papers.arxiv_2510_16638.lemma_8_3_full_idempotents_counterexample` (`IdempotentClosure.lean`), on $\mathbb{A}^2$ with $\tau = \mathrm{cone}(p_1)$, $e_1 = (-1, 0)$, $e_2 = (-1, 1)$: $x_\tau = (0, 1) \in E_\tau \subseteq E(\mathbb{A}^2)$, yet $H_{e_1}(1) \cdot x_\tau = (1, 1) \in O_0$ is not an idempotent (since $E_0 = \varnothing$).
- **Sharp repair**: Restrict to $E(X_\sigma) \cap \overline{O_\gamma}$, which is invariant under each $H_i$ ($i \in \{1, \dots, s\}$) and hence under $H_\gamma$: `Papers.arxiv_2510_16638.lemma_8_3_idempotents_inter_orbitClosure_invariant` (`IdempotentClosure.lean`). This is precisely the invariance needed in Lemmas 8.5–8.8 and Theorem 8.1.

#### 2c. $T$ vs. $R_\tau$ in Theorem 8.1(2) and Section 8.1
- **Source location**: `activemon22en_clean.tex:570` and `activemon22en_clean.tex:600` (`arXiv:2510.16638v1`)
- **Printed statement**: Section 8.1 (`activemon22en_clean.tex:600`) states $T = R_\tau = \langle R_1, \dots, R_k \rangle$, and Theorem 8.1(2) (`activemon22en_clean.tex:570`) states that $E_\gamma$ is the $T$-orbit of $x_\gamma$ (where $T$ acts by conjugation in the root monoid, i.e., via the weights $e_2^{(\rho)} - e_1^{(\rho)}$).
- **Discrepancy**: The subtorus $R_\tau = \langle R_1, \dots, R_k \rangle \subseteq \mathbb{T}$ generated by the primitive ray one-parameter subgroups of $\tau$ coincides with the conjugation image $T_{\mathrm{conj}}$ of $T \subseteq G$ when the root monoid is active (i.e., when the differences $e_2^{(\rho)} - e_1^{(\rho)}$ are linearly independent over $\mathbb{Z}$), over an algebraically closed field. For a non-active root monoid, $T_{\mathrm{conj}}$ can be a strictly smaller subtorus of $R_\tau$, so $E_\gamma = R_\tau \cdot x_\gamma$ strictly contains $T_{\mathrm{conj}} \cdot x_\gamma$.
- **Formal counterexample**: `Papers.arxiv_2510_16638.theorem_8_1_part2_nonactive_counterexample` (`IdempotentClosure.lean`), on the paper's non-active $\mathbb{A}^4$ example (Section 6.1) with $\gamma = \mathrm{cone}(p_4)$: $(1, 2, 1, 0) \in E_\gamma \setminus T_{\mathrm{conj}} \cdot x_\gamma$.
- **Sharp repair**: For every root monoid, $E_\gamma = R_\tau \cdot x_\gamma$ (`Papers.arxiv_2510_16638.lemma_8_7_orbitIdempotents_single_faceSubtorus_orbit` and `Papers.arxiv_2510_16638.theorem_8_1_idempotent_closure` in `IdempotentClosure.lean`); whenever $G$ is active over an algebraically closed field, $T_{\mathrm{conj}} = R_\tau$ and $E_\gamma = T_{\mathrm{conj}} \cdot x_\gamma$ (`Papers.arxiv_2510_16638.theorem_8_1_part2_active_conj_orbit`).

---

### 3. Omitted hypothesis $x \in \overline{O_\tau}$ in Lemma 9.3 (Section 9)

- **Source location**: `activemon22en_clean.tex:789` (`arXiv:2510.16638v1`)
- **Printed statement**: Suppose $\chi^{u + e_1^{(r)}}(x) = \chi^{u + e_2^{(r)}}(x)$ for every $r = 1, \dots, k$ and every $u \in S_\sigma$ with $\langle p_j, u \rangle = \delta_{jr}$. Then $\chi^u \cdot \prod_{r=1}^k (\chi^{e_1^{(r)}} - \chi^{e_2^{(r)}})^{\langle p_r, u \rangle - t_r}(x) = 0$ for all $u \in S_\sigma$ and $\overline{0} \le \overline{t} < \langle \overline{p}, u \rangle$.
- **Discrepancy**: In the induction step of the proof (`activemon22en_clean.tex:799–812`), when $\langle p_1, u \rangle - t_1 = 1$ and $t_r = \langle p_r, u \rangle$ for $r \neq 1$, the shifted vectors $u' = u + e_1^{(1)}$ and $u'' = u + e_2^{(1)}$ satisfy $\overline{t} = \langle \overline{p}, u' \rangle = \langle \overline{p}, u'' \rangle$, which falls outside the strict inequality $\overline{t} < \langle \overline{p}, u' \rangle$ of the induction hypothesis; the resulting terms $\chi^{u'}(x)$ and $\chi^{u''}(x)$ need not vanish unless $x \in \overline{O_\tau}$ (which is already assumed in the enclosing proof of Theorem 9.2).
- **Formal counterexample**: `Papers.arxiv_2510_16638.lemma_9_3_counterexample_without_orbitClosure` (`Examples.lean`), on the cylinder over a quadratic cone (Example 6.2) over $\mathbb{Q}$ with active parameters $(a_1, b_1, a_2, b_2, c_1, d_1, c_2, d_2) = (0, 1, 1, 1, 0, 1, 0, 2)$ and $x = (0, 1, 2, 0, 1) \notin \overline{O_\tau}$: all degree-1 equations $\chi^{u + e_1^{(r)}}(x) = \chi^{u + e_2^{(r)}}(x)$ hold, yet for $u = q_5$ and $\overline{t} = (0, 1)$ the conclusion evaluates to $-1 \neq 0$.
- **Sharp repair**: Add the hypothesis $x \in \overline{O_\tau}$, under which Lemma 9.3 holds unconditionally (`Papers.arxiv_2510_16638.lemma_9_3_centerDiffTerm_eq_zero_of_mem_orbitClosure` in `Center.lean`), yielding Theorem 9.2 (`Papers.arxiv_2510_16638.theorem_9_2_active_center`) without modification.

---

### 4. Non-active center description in Remark 9.4 (Section 9)

- **Source location**: `activemon22en_clean.tex:816–822` (`arXiv:2510.16638v1`)
- **Printed statement**: If $G_{\overline{\chi}}$ is not an active semidirect product, then the set $\overline{O_\tau} = \{x \in X \mid \chi^u(x) = 0 \text{ when } \langle \overline{p}, u \rangle \neq 0\}$ in Theorem 9.2 must be replaced by $\{x \in X \mid \chi^u(x) = 0 \text{ when } \langle \overline{p}, u \rangle(\overline{e}_2 - \overline{e}_1) \neq 0\}$. In particular, if $G$ is commutative, then $Z(X) = X$.
- **Discrepancy**: In the non-active case, distinct exponent vectors $\overline{t}, \overline{t}' \le \langle \overline{p}, u \rangle$ can still produce distinct conjugation monomials, and replacing $\overline{O_\tau}$ while keeping only the degree-1 equations $\chi^{u + e_1^{(r)}}(x) = \chi^{u + e_2^{(r)}}(x)$ is not sufficient in general (higher-degree `centerDiffTerm` obstructions can fail to vanish even when all degree-1 equations and the enlarged vanishing condition hold). (The concluding commutative specialization $e_1 = e_2 \implies Z(X) = X$ is valid.)
- **Formal counterexample**: `Papers.arxiv_2510_16638.remark_9_4_counterexample_nonactive` (`Examples.lean`), on the cylinder over a quadratic cone (Example 6.2) over $\mathbb{Q}$ with non-active parameters $(0, 1, 1, 1, 0, 1, 0, 1)$ (so $e_1^{(2)} = e_2^{(2)}$) and $x = (0, 1, 2, 0, 0)$: $x$ satisfies both the enlarged vanishing condition and all degree-1 equations, yet $x \cdot y \neq y \cdot x$ for $y = (1, 1, 1, 1, 1)$, so $x \notin Z(X)$.
- **Sharp repair**: The exact characterization of $Z(X)$ for arbitrary (possibly non-active) root monoids over a characteristic-zero field is given by the vanishing of `centerDiffTerm hcomp x u t` for all $u \in S_\sigma$ and $\overline{t} \le \langle \overline{p}, u \rangle$ in `Papers.arxiv_2510_16638.mem_rootCenter_iff_general` (`Center.lean`), and the commutative specialization $e_1 = e_2 \implies Z(X) = X$ is proved in `Papers.arxiv_2510_16638.remark_9_4_commutative_center` (`Center.lean`).
