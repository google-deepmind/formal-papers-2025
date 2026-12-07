# Orbits on a Product of Two Flags and a Line and the Bruhat Order, I

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mark Colarusso and Sam Evens, *Orbits on a product of two flags and a
line and the Bruhat order, I* (`arXiv:2502.10912v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Orbits on a product of two flags and a line and the Bruhat order, I*
- **Author(s)**: Mark Colarusso, Sam Evens
- **Copyright**: Copyright © 2025 Mark Colarusso, Sam Evens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10912 (`arXiv:2502.10912v2`); DOI: https://doi.org/10.1016/j.jpaa.2025.108100; Journal of Pure and Applied Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Boundary case $i = n$ ($k = 0$) in Equation (4.1) (`Sinew.tex:1094-1118`, `arXiv:2502.10912v2`)**:
   Definition 4.1 defines a partition into lists $\Sigma \in PIL(n)$ using nonempty blocks ($\ell(\sigma) \ge 1$), while Equation (4.1) defines $PIL(n, k) := \{(\sigma, \Sigma) \in Li(n, k) \times PIL(n) : \sigma \in \Sigma\}$ for $k \in \{0, \dots, n-1\}$. At $k = 0$ ($i = n$), the literal membership condition $\sigma \in \Sigma$ has no solutions because no block of $\Sigma \in PIL(n)$ has length $0$, giving $|PIL(n, 0)|_{\text{literal}} = 0 \neq |PIL(n)|$.
   - *Verified Lean counterexample*: `Papers.arxiv_2502_10912.card_literalPILWithList_zero_ne_card_listPartition` (with concrete witnesses `card_literalPILWithList_zero_ne_card_listPartition_one` and `card_literalPILWithList_zero_ne_card_listPartition_three` in [`Papers/arxiv_2502_10912/Models.lean`](Papers/arxiv_2502_10912/Models.lean)) proves on `Combinatorics.ListPartition` that `Fintype.card (listPartitionWithListOfLength (Finset.univ : Finset (Fin n)) 0) = 0 ≠ Fintype.card (ListPartition (Finset.univ : Finset (Fin n)))` for every $n \ge 0$.
   - *Sharp repair and downstream coverage*: `Papers.arxiv_2502_10912.ResidualListPartition` (pairing a distinguished $k$-tuple $\sigma \in Li(n, k)$ with a list partition of $\{1, \dots, n\} \setminus \mathrm{supp}(\sigma)$) agrees canonically with `listPartitionWithListOfLength` for all $k \ge 1$ (`card_literalPILWithList_eq_residual`) and reduces to $PIL(n)$ at $k = 0$ (`ResidualListPartition.equivZero`), making Proposition 4.4 (`stabOrbitEquivResidualListPartition`, `stabOrbitCount_eq_residualPILCount`), the counting formula of Section 4 (`residualPILCount_eq_choose_mul_factorial`), and Proposition 4.6 (`coeff_egfforSi_geom`) hold uniformly for all $1 \le i \le n$.

2. **Torus-normalization hypothesis on frame representatives in Proposition 5.2(2) (`Sinew.tex:1394-1411`, `arXiv:2502.10912v2`)**:
   Proposition 5.2 writes $Q = M \cdot \mathrm{Ad}(v)\mathfrak{b}_{\mathfrak{r}}$ for an arbitrary $v \in R$ (line 1395) and states in part (2) (lines 1402–1406) that for noncompact imaginary $\alpha$, $m(s_\alpha) * Q = M \cdot \mathrm{Ad}(v u_\alpha)\mathfrak{b}_{\mathfrak{r}}$, citing the Cayley transform $u_\alpha$ of Equation (41) of `[CEexp]`, where $v$ is first normalized by right multiplication in $B \cap P_\alpha$ so that the Levi fiber subgroup $H(\alpha, v \cdot \mathcal{E})$ lies in $T_2$. Without this torus-normalization condition on $v$, the fixed-frame Cayley formula does not hold for arbitrary $v$ representing $Q$.
   - *Verified Lean counterexample*: `Papers.arxiv_2502_10912.prop_stableandnc_noncompactImaginary_arbitrary_v_counterexample` in [`Papers/arxiv_2502_10912/MonoidProps.lean`](Papers/arxiv_2502_10912/MonoidProps.lean) proves over $\mathbb{C}$ ($n = 2$, $M = \mathrm{TauCeti.diagonalTorus}\;\mathbb{C}\;2$, $k = 0$, $v = \bigl(\begin{smallmatrix} 1 & -1 \\ 0 & 1 \end{smallmatrix}\bigr) \in B_2(\mathbb{C})$) that $v \cdot \mathcal{E} = \mathcal{E}$ has noncompact imaginary root $k = 0$, yet $(v u_0) \cdot \mathcal{E} = s_0 \cdot \mathcal{E}$ lies in the closed singleton $T_2$-orbit rather than the unique open $T_2$-orbit $T_2 \cdot (u_0 \cdot \mathcal{E})$.
   - *Sharp repair and downstream coverage*: `Papers.arxiv_2502_10912.prop_stableandnc_noncompactImaginary`, `parabolicSaturation_noncompactImaginary`, `stabilizer_swapGL_eq_of_torusNormalized`, and `orbitEquiv_swapGL_of_torusNormalized` prove the fixed-$v$ statements under the explicit torus-normalization hypothesis `fiberGroup M k v ⊔ Subgroup.center (GL (Fin 2) K) = gl2DiagTorus K`, while `exists_torusNormalized_rep` and `prop_stableandnc_noncompactImaginary_of_hasRootType` obtain such a normalized representative directly from `HasRootType M k F .noncompactImaginary`.

## Scope & Mathematical Overview

Let $G = \mathrm{GL}_n(K)$ over a field $K$, let $\mathrm{Fl}_n(K^n)$ (`Module.CompleteFlag K n (Fin n → K)`)
be the variety of complete flags in $K^n$, let $\mathbb{P}(K^n)$ (`Projectivization K (Fin n → K)`)
be projective space, let $B$ (`TauCeti.upperTriangularGroup (Fin n) K`) be the upper-triangular
Borel subgroup stabilizing the standard flag $\mathcal{E}$ (`stdCompleteFlag K n`), and let
$S_i = \mathrm{Stab}_B([e_i])$ (`borelLineStab K i`).

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and
worked examples of `arXiv:2502.10912v2` (`Sinew.tex`) under standard
Lean axioms. `Module.CompleteFlag` is equipped with the coinduced affine Zariski topology
`completeFlagZariskiTopology` rather than an algebraic-scheme structure; accordingly,
algebraic-variety dimension assertions in Section 5 (`Sinew.tex:1375,1406,1651`) are formalized via
Zariski open-dense inclusions and $M$-stabilizer / homogeneous-set equivalence
(`stabilizer_swapGL_eq_of_torusNormalized`, `orbitEquiv_swapGL_of_torusNormalized`) rather than
scheme Krull dimension, and the Section 5.1 background (Section 5.1, Definition 5.1, Proposition 5.2)
is instantiated at $R = \mathrm{GL}_n(K)$ over infinite fields $K$ (with split tori
`gl2DiagTorus K` in `HasGL2RootType`) as used throughout Sections 5.2–5.3.

1. **Orbit decompositions and shifted Borel intersection (Sections 1, 2 & 3)**:
   - Identification of $S_i = B \cap B^i$ (`inter_shiftedBorel_eq_borelLineStab`), where $B^i$
     (`shiftedBorel K i`) stabilizes the shifted standard flag $\mathcal{E}^i = \sigma_i \cdot \mathcal{E}$
     (`shiftedStdFlag K i`, Equations (1.2) and (3.1)), together with Zariski
     irreducibility of $S_i$ over infinite fields (`isIrreducible_borelLineStab`).
   - Canonical bijections between $G_\Delta$-orbits on $\mathrm{Fl}_n \times \mathrm{Fl}_n \times \mathbb{P}^{n-1}$,
     $B$-orbits on $\mathrm{Fl}_n \times \mathbb{P}^{n-1}$, and the disjoint union
     $\bigsqcup_i S_i \backslash \mathrm{Fl}_n$ (`glDiagTripleOrbitEquivBorelFlagProj`,
     `borelFlagProjOrbitEquivSigma`, `borelFlagLineOrbEquivStabOrbit`,
     `sigmaStabOrbitEquivGLDiagTripleOrbit`, Equations (1.1), (2.1), (2.2), and (2.3)), as well as
     the top-left Borel correspondence $B_{n-1} \backslash \mathrm{Fl}_n \simeq S_{n-1} \backslash \mathrm{Fl}_n$
     (`topLeftBorelOrbitEquivLastStabOrbit`, Remark 2.2).
   - Magyar's theorem (`magyarEquivBorelFlagProjOrb`, Theorem 3.8) and the $i$-decorated
     permutation parametrization (`magyarStabOrbQuot`, Equation (3.4)) in Section 3.

2. **Flags in $i$-standard form and $i$-Shareshian pairs (Section 3)**:
   - Existence and uniqueness of a complete flag in $i$-standard form (`IsIStandardForm`,
     `existsUnique_isIStandardForm_in_stabOrbit`, Theorem 3.5) in every $S_i$-orbit over an
     arbitrary field $K$, recovering standard form for $B_{n-1}$-orbits at $i = n - 1$ (Remark 3.6).
   - Geometric characterization of $S_i$-orbits via intersecting $B$- and $B^i$-orbits
     (`stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit`, `stabOrbitEquivGeometricShareshianPair`,
     Theorem 3.1, Corollary 3.2).
   - Bijectivity and combinatorial characterization of the $i$-Shareshian map
     $\mathrm{Sh}_i : S_i \backslash \mathrm{Fl}_n \xrightarrow{\sim} \mathcal{S}p_i$
     (`shareshianMapEquiv`, `isShareshianPair_iff`, Corollary 3.18, Proposition 3.20) and
     standardized $i$-Shareshian pairs (`standardizedShareshianMapEquiv`, Section 3).

3. **Partitions into lists, partial permutations, recursions, and EGFs (Section 4)**:
   - Bijection between $S_i$-orbits and residual partitions into lists (`stabOrbitEquivResidualListPartition`,
     `stabOrbitCount_eq_residualPILCount`, Proposition 4.4), together with the boundary analysis
     of Equation (4.1) at $i = n$ (see `## Formalization Notes` above), and the
     bijection with strictly partial permutations $\mathcal{I}_n$
     (`decoratedPermEquivStrictPartialPerm`, `borelFlagProjOrbEquivStrictPartialPerm`, Proposition 4.13).
   - Exponential generating functions in $\mathbb{C}\llbracket X \rrbracket$ for
     $\{|S_{n-i} \backslash \mathcal{B}_n|\}_{n \ge i}$ (`coeff_egfforSi_geom`, Proposition 4.6)
     and $\{|G_\Delta \backslash (\mathcal{B}_n \times \mathcal{B}_n \times \mathbb{P}^{n-1})|\}_{n \ge 1}$
     (`coeff_bigegf_geom`, Theorem 4.7), the recursion $|S_i \backslash \mathcal{B}_{n+1}| = (n+1)|S_i \backslash \mathcal{B}_n|$
     (`stabOrbitCount_succ_eq_mul`, Proposition 4.8, Corollary 4.9), and the numerical
     tables of the Section 4 examples (OEIS A070779).

4. **Richardson--Springer monoid actions, root types, and worked examples (Section 5)**:
   - Over any infinite field $K$ (including $K = \mathbb{C}$), Zariski-open orbit construction of
     the right parabolic monoid action (`rightMonoidOp`, `stabRightMonoidOp`), root-type
     classification via the Levi fiber group $H(\alpha, F) \le \mathrm{GL}_2(K)$ (`RootType`,
     `HasRootType`, Definition 5.1), and Proposition 5.2
     (`prop_stableandnc_complexStable`, `prop_stableandnc_noncompactImaginary`,
     `prop_stableandnc_noncompactImaginary_of_hasRootType`, `prop_complexUnstable_rightMonoidOp`,
     `prop_compactImaginary_rightMonoidOp`; see `## Formalization Notes` above for the torus-normalization
     condition on frame representatives).
   - Extended geometric monoid action of $\mathfrak{S}_i \amalg \Pi_{\mathfrak{g}}$ on
     $S_i \backslash \mathrm{Fl}_n$ (`stabLeftMonoidOp`, `stabExtendedMonoidOp`, Section 5.2,
     and the $i = n$ identification `topLeftMinimalParabolicEquiv`,
     `leftParabolicLineStab_last_eq_topLeftMinimalParabolic_sup_center`),
     restricted diagonal Weyl monoid action (`diagExtendedMonoidOp`, Section 5.3),
     $\mathrm{Sh}_i$-intertwining and $\mathcal{S}p_i$-invariance (`shareshianMap_extendedMonoidOp`,
     `isShareshianPair_diagExtendedMonoidOp`, Theorem 5.7, Theorem 1.2),
     and both right, left, and unified extended root-type trichotomies
     (`stab_right_hasRootType_complexStable_iff`,
     `stab_right_hasRootType_noncompactImaginary_iff`,
     `stab_right_hasRootType_real_or_complexUnstable_iff`, `stab_left_rootType_trichotomy`,
     `HasExtendedRootType`, `stab_extended_rootType_trichotomy`).
   - Remark 5.8 (Section 5.3): Zariski-openness of
     $B \cdot [e_i]$ inside $P_{i-1} \cdot [e_i] = \mathcal{O}_{i-1} \cup \mathcal{O}_i$
     (`minimalParabolic_orbit_stdLine_pred_eq_union`,
     `isOpen_borelLineOrb_in_minimalParabolic_orbit_succ`), inclusion
     $\mathrm{Stab}_{P_{i-1}}([e_i]) \le B^i$ (`leftParabolicLineStab_pred_le_shiftedBorel`),
     geometric exotic left action by $\alpha_{i-1}$ (`stabExoticLeftMonoidOp`), $\mathrm{Sh}_i$-intertwining
     (`shareshianMap_stabExoticLeftMonoidOp`, `standardizedShareshianMap_stabExoticLeftMonoidOp`),
     root-type classification (`exoticAlphaPred_not_complexStable`,
     `exoticAlphaPred_hasLeftRootType_noncompactImaginary_iff`,
     `exoticAlphaPred_hasLeftRootType_real_or_complexUnstable_iff`), and combinatorial invariance of
     $i$-Shareshian and standardized $i$-Shareshian pairs under the exotic left actions by
     $\alpha_{i-1}$ and $\alpha_1^i$ (`isShareshianPair_exoticAlphaPredAction`,
     `isStandardizedShareshianPair_exoticAlphaPred`, `isStandardizedShareshianPair_exoticAlphaI`;
     geometric construction of the $\alpha_1^i$ action is deferred to the sequel paper as noted in
     Remark 5.8).
   - Complete formalization of Example 5.9 (Figure 1: all $9$ orbits of $S_2$
     on $\mathrm{Fl}_3(\mathbb{C}^3)$, all $12$ monoid edges including geometric `stabExoticLeftMonoidOp`
     and `HasLeftRootType`, and the $2$ Bruhat-only green edges).

Note on indexing: Lean formalizes $n$-dimensional spaces on $0$-based `Fin n = {0, ..., n - 1}`,
so $1$-based indices $1, \dots, n$ in the paper correspond to $0, \dots, n - 1$ in Lean (and simple
reflections $s_1, \dots, s_{n-1}$ correspond to `k : Fin (n - 1)`).

## Section-to-Module Mapping

| Paper Section | Key Paper Results | Lean Module |
|---|---|---|
| Section 1 & Section 2 | Section 2, Notation 2.1, Equations (2.1)–(2.3), Remark 2.2 | [`Papers/arxiv_2502_10912/Prelim.lean`](Papers/arxiv_2502_10912/Prelim.lean) |
| Section 3 (Magyar parametrization) & Section 4 (Proposition 4.13) | Definition 3.7, Theorem 3.8, Notation 3.9, Equation (3.4), Proposition 4.13 | [`Papers/arxiv_2502_10912/Magyar.lean`](Papers/arxiv_2502_10912/Magyar.lean) |
| Section 3 ($i$-standard form) | Definition 3.3, Remark 3.4, Theorem 3.5, Remark 3.6, Remarks 3.10–3.11 | [`Papers/arxiv_2502_10912/StandardForm.lean`](Papers/arxiv_2502_10912/StandardForm.lean) |
| Section 3 ($i$-Shareshian pairs) | Proposition 3.13, Theorem 3.1, Corollary 3.2, Corollary 3.18, Proposition 3.20, standardized pairs | [`Papers/arxiv_2502_10912/Shareshian.lean`](Papers/arxiv_2502_10912/Shareshian.lean) |
| Section 4 (combinatorial carriers & EGF helpers) | Section 4, Equation (4.1), Proposition 4.13 | [`Papers/arxiv_2502_10912/PartialPerm.lean`](Papers/arxiv_2502_10912/PartialPerm.lean) |
| Section 4 (combinatorial models, tables & complex EGFs) | Section 4, Equation (4.1), worked examples & tables | [`Papers/arxiv_2502_10912/Models.lean`](Papers/arxiv_2502_10912/Models.lean) |
| Section 4 (geometric counts, EGFs & recursions) | Proposition 4.4, Proposition 4.6, Theorem 4.7, Proposition 4.8, Corollary 4.9 | [`Papers/arxiv_2502_10912/GeneratingFunctions.lean`](Papers/arxiv_2502_10912/GeneratingFunctions.lean) |
| Section 5.1 (rank-one fibers & root types) | Section 5.1, Definition 5.1 | [`Papers/arxiv_2502_10912/MonoidBackground.lean`](Papers/arxiv_2502_10912/MonoidBackground.lean) |
| Section 5.1 (fiber-count characterization) | Proposition 5.2 | [`Papers/arxiv_2502_10912/MonoidProps.lean`](Papers/arxiv_2502_10912/MonoidProps.lean) |
| Section 5.2 (extended monoid action & $i = n$) | Section 5.2 extended monoid definitions & $i = n$ identification | [`Papers/arxiv_2502_10912/MonoidAction.lean`](Papers/arxiv_2502_10912/MonoidAction.lean) |
| Section 5.3 (Weyl monoid actions & intertwining) | Section 5.3 Weyl monoid actions, Theorem 5.7, Theorem 1.2 | [`Papers/arxiv_2502_10912/MonoidIntertwine.lean`](Papers/arxiv_2502_10912/MonoidIntertwine.lean) |
| Section 5.3 (root-type trichotomy) | Theorem 5.7(1)–(3) | [`Papers/arxiv_2502_10912/MonoidRootTypes.lean`](Papers/arxiv_2502_10912/MonoidRootTypes.lean) |
| Section 5.3 (exotic left monoid actions) | Remark 5.8 | [`Papers/arxiv_2502_10912/ExoticMonoid.lean`](Papers/arxiv_2502_10912/ExoticMonoid.lean) |
| Section 5.3 (Example 5.9 / Figure 1 & witnesses) | Example 5.9 | [`Papers/arxiv_2502_10912/Examples.lean`](Papers/arxiv_2502_10912/Examples.lean) |
| Top-level re-export | All sections | [`Papers/arxiv_2502_10912.lean`](Papers/arxiv_2502_10912/Umbrella.lean) |

### Shared Foundations Used (`PaperLib/`)

- `PaperLib.AlgebraicGeometry.FlagVarieties.{CompleteFlag,ParabolicBruhat,Zariski,BruhatZariski}`:
  complete flags, Bruhat cells, minimal parabolic subgroups, and Zariski topology / irreducible open-orbit uniqueness.
- `PaperLib.GroupTheory.Perm.BruhatCover`: Type-$A$ Coxeter length and Bruhat covering criteria.
- `PaperLib.Combinatorics.Enumerative.ListPartition`: ordered lists, partitions into lists, and unsigned Lah-number enumeration.
