# Odd Nilpotent Elements and $\mathfrak{osp}(1|2)$-Subalgebras in $\mathfrak{gl}(m|n)$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Junseo Ko, *"Odd nilpotent element and
$\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$"*, `arXiv:2510.21477v2` (`math.RT`),
verified with zero `sorry` declarations and zero custom axioms under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Odd nilpotent element and $\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*
- **Author(s)**: Junseo Ko
- **Copyright**: Copyright © 2025 Junseo Ko (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2510.21477 (`arXiv:2510.21477v2`); arXiv `math.RT` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview

In classical Lie theory over a field $K$ of characteristic zero, the Jacobson–Morozov theorem and
Kostant's conjugacy theorem establish a bijection between orbits of $\mathfrak{sl}_2$-triples and
nonzero nilpotent orbits in a finite-dimensional semisimple Lie algebra. For the general linear Lie
superalgebra $\mathfrak{g} = \mathfrak{gl}(m|n) = \mathfrak{g}_{\bar{0}} \oplus
\mathfrak{g}_{\bar{1}}$ with even group $G_{\bar{0}} = \mathrm{GL}_m(K) \times \mathrm{GL}_n(K)$,
the natural super-analogue replaces $\mathfrak{sl}_2$ by the five-dimensional orthosymplectic Lie
superalgebra $\mathfrak{osp}(1|2)$. Unlike the classical setting, not every odd nilpotent element
$e \in \mathfrak{gl}(m|n)_{\bar{1}}$ embeds into an $\mathfrak{osp}(1|2)$-subalgebra.

Ko's paper gives an explicit matrix-level proof and combinatorial characterization of when an odd
nilpotent element $e \in \mathfrak{gl}(m|n)_{\bar{1}}$ embeds into an
$\mathfrak{osp}(1|2)$-subalgebra:

1. **Classical and super preliminaries (Sections 2.1–2.2)**: Construction of the classical matrix
   Lie superalgebras $\mathfrak{gl}(m|n)$, $\mathfrak{sl}(m|n)$, and $\mathfrak{osp}(m|n)$;
   Jacobson–Morozov existence, single-exponential Kostant conjugacy along
   $u^e = \mathfrak{g}^e \cap [\mathfrak{g}, e]$, and the inner-automorphism orbit bijection
   $\Omega$ on semisimple Lie algebras; Jordan canonical form in $\mathfrak{sl}_n$ and Proposition
   1's explicit $\mathfrak{sl}_2$-triple $(H, E, F)$.
2. **Jenkins–Nakano odd nilpotent orbit representatives (Section 3.1)**: Complete classification of
   $(\mathrm{GL}_m(K) \times \mathrm{GL}_n(K))$-orbits of odd nilpotent matrices in
   $\mathfrak{gl}(m|n)$ via block-partitioned representatives $e = \mathrm{jnMatrix}(d)$ indexed by
   canonical parameter tuples `JenkinsNakanoData m n` (proved from first principles via graded
   Jordan degree types).
3. **Explicit even $\mathfrak{sl}_2$-triples for $E = e^2$ (Section 3, Lemmas 2–3, Proposition 2)**:
   For any Jenkins–Nakano representative $e$, $E = e^2 = \mathrm{diag}(E_1, E_2) \in
   \mathfrak{sl}_m \times \mathfrak{sl}_n$ is completed to an explicit even triple $(H, E, F)$ by
   modifying the diagonal and subdiagonal Jordan blocks along the columns of $C_{r_1}$ and rows of
   $R_{r_2}$.
4. **Characterization of $\mathfrak{osp}(1|2)$-subalgebras (Section 4, Lemmas 4–8, Theorem 1)**:
   Defining $f := [F, e]$, Lemma 4 reduces $\langle H, E, F, e, f \rangle \simeq
   \mathfrak{osp}(1|2)$ to $[H, e] = e$ and $[F, f] = 0$; Lemmas 6 and 7 show these hold for
   Proposition 2's triple if and only if $s = 0$ and $\{J_1, \dots, J_t\} = \{J_{i_1}, \dots,
   J_{i_{r_1}}\} \sqcup \{J_{j_1}, \dots, J_{j_{r_2}}\}$ (`d.IsOddBlockType`); Lemma 8 identifies
   `d.IsOddBlockType` with lying in the $(\mathrm{GL}_m \times \mathrm{GL}_n)$-orbit of a super
   Jordan matrix whose blocks all have odd size; and representation theory of finite-dimensional
   $\mathfrak{osp}(1|2)$-modules (`OspRepOddBlocks`) yields the converse for any
   $\mathfrak{osp}(1|2)$-subalgebra of $\mathfrak{gl}(m|n)$, establishing Theorem 1.

Subtle boundary cases in the preprint (concerning the center of $\mathfrak{gl}(m|n)_{\bar{0}}$, the
exclusion of $e = 0$ from $\Omega$ and Proposition 1, the dependence of Lemma 5 on Proposition 2's
specific $\mathfrak{sl}_2$-triple, and the dimension threshold $1 \le m, 1 \le n, m + n \ge 3$ at
$e = 0$ in Theorem 1) are documented with machine-checked counterexamples and sharp theorems in
[Formalization Notes](#formalization-notes) below.

---

## Formalization Notes

During the formalization of `arXiv:2510.21477v2`, four precision and boundary-condition
clarifications were identified and proved with both machine-checked counterexamples to the literal
unguarded reading and the corresponding sharp theorems:

1. **Reductivity vs. semisimplicity of the even group $G_{\bar{0}}$ (`main.tex` lines 64–66, 348–351, 868–870)**:
   The Introduction/Theorem 1 and Section 3.1 state that $\mathrm{Lie}(G_{\bar{0}}) =
   \mathfrak{gl}(m|n)_{\bar{0}}$ for a semisimple, simply connected group $G_{\bar{0}}$. However,
   $\mathfrak{gl}(m|n)_{\bar{0}} \cong \mathfrak{gl}_m \oplus \mathfrak{gl}_n$ has a nontrivial
   center whenever $m \ge 1$ or $n \ge 1$ (witnessed by $\mathrm{diag}(I_m, 0)$ and
   $\mathrm{diag}(0, I_n)$ in `Papers.arxiv_2510_21477.glEven_center_ne_bot_of_one_le_left`,
   `Papers.arxiv_2510_21477.glEven_center_ne_bot_of_one_le_right`,
   `Papers.arxiv_2510_21477.glEven_center_ne_bot`, and
   `Papers.arxiv_2510_21477.glEven_center_ne_bot_complex`), so it is reductive rather than
   semisimple. Moreover, replacing $G_{\bar{0}}$ by the semisimple derived subgroup $\mathrm{SL}_m
   \times \mathrm{SL}_n$ breaks the Jenkins–Nakano orbit classification: in $\mathfrak{gl}(1|1)$,
   $\mathrm{SL}_1 \times \mathrm{SL}_1 = \{1\}$ acts trivially, so $\begin{pmatrix} 0 & 2 \\ 0 & 0
   \end{pmatrix}$ is not $(\mathrm{SL}_1 \times \mathrm{SL}_1)$-conjugate to any Jenkins–Nakano
   representative (`Papers.arxiv_2510_21477.sl_one_one_not_orbit_representative`). Throughout
   Sections 3.1 and 4, the formalization uses the intended connected reductive group $G_{\bar{0}} =
   \mathrm{GL}_m \times \mathrm{GL}_n$ (`Papers.arxiv_2510_21477.existsUnique_canonical_jenkinsNakano_orbit`).
2. **Exclusion of the zero nilpotent orbit in $\Omega$ and Proposition 1 (`main.tex` lines 194–196, 230–268)**:
   Only nonzero nilpotent elements $e \neq 0$ extend to nontrivial $\mathfrak{sl}_2$-triples
   (`Papers.arxiv_2510_21477.zero_isNilpotent_ad_and_no_sl2Triple`,
   `Papers.arxiv_2510_21477.exists_isSl2Triple_semisimple_iff`), so $\Omega$ is formalized onto
   nonzero nilpotent orbits (`Papers.arxiv_2510_21477.intSl2TripleOrbitEquivNilpotentOrbit` for
   `Int L`-orbits in `[IsKilling K L]`, and
   `Papers.arxiv_2510_21477.sl2TripleOrbitEquivNilpotentOrbit` for `LieEquiv K`-orbits, i.e.,
   $\mathrm{Aut}_K(\mathfrak{sl}_n)$-orbits, on $\mathfrak{sl}_n$). Likewise, Proposition 1's bracket
   relations hold unconditionally (`Papers.arxiv_2510_21477.jordanSl2_bracket_ef`,
   `Papers.arxiv_2510_21477.jordanSl2_bracket_he`,
   `Papers.arxiv_2510_21477.jordanSl2_bracket_hf`), with the boundary convention $b_0^i = 0$ in
   `Papers.arxiv_2510_21477.subdiagSl2FBlock_recurrence`, while forming an `IsSl2Triple`
   (`H ≠ 0`) holds if and only if some block has size $d_i \ge 2$
   (`Papers.arxiv_2510_21477.isSl2Triple_jordanSl2`,
   `Papers.arxiv_2510_21477.isSl2Triple_jordanSl2_iff`).
3. **Choice of even $\mathfrak{sl}_2$-triple and nonzero hypothesis in Lemma 5 (`main.tex` lines 907–915)**:
   Lemma 5 refers to Proposition 2's explicit triple `(jnH, jnE, jnF)` rather than an arbitrary
   $\mathfrak{sl}_2$-triple for $E$, and requires $e \neq 0$ (equivalently $E \neq 0$). In
   $\mathfrak{gl}(3|3)$ (`Papers.arxiv_2510_21477.lemma5_arbitrary_sl2Triple_counterexample`),
   an alternate $\mathfrak{sl}_2$-triple `(H', E, F')` for the same $E$ violates `[H', e] = e` and
   fails to generate an $\mathfrak{osp}(1|2)$-subalgebra even though `d.IsOddBlockType` holds; at
   $e = 0$ (`Papers.arxiv_2510_21477.lemma5_zero_counterexample`), `d.IsOddBlockType` holds
   vacuously while the generated subalgebra is $\{0\}$. For `(jnH, jnE, jnF)` with `jnE K d ≠ 0`
   or `jnMatrix K d ≠ 0`, Lemma 5 holds sharply (`Papers.arxiv_2510_21477.lemma5_iff_of_jnE_ne_zero`,
   `Papers.arxiv_2510_21477.lemma5_iff_of_jnMatrix_ne_zero`).
4. **The zero element $e = 0$ in degenerate superdimensions in Theorem 1 (`main.tex` lines 64–66, 868–870)**:
   At $e = 0$, the zero matrix is a super Jordan matrix of all-$1 \times 1$ blocks (odd size $1$),
   whereas $0$ lies in an $\mathfrak{osp}(1|2)$-subalgebra of $\mathfrak{gl}(m|n)$ if and only if
   $\mathfrak{gl}(m|n)$ contains an $\mathfrak{osp}(1|2)$-subalgebra, i.e., $1 \le m \land 1 \le n
   \land m + n \ge 3$ (`Papers.arxiv_2510_21477.containedInOspOneTwoSubalgebra_zero_iff`,
   `Papers.arxiv_2510_21477.theorem1_gl11_zero_counterexample`). The forward implication holds
   unconditionally (`Papers.arxiv_2510_21477.theorem1_mp`), the full equivalence holds for all
   $e \neq 0$ in arbitrary dimensions (`Papers.arxiv_2510_21477.theorem1_nonzero_iff`), and the
   full equivalence including $e = 0$ holds whenever $1 \le m, 1 \le n, m + n \ge 3$
   (`Papers.arxiv_2510_21477.theorem1_iff_of_nondegenerate_dim`,
   `Papers.arxiv_2510_21477.theorem1_odd_iff_of_nondegenerate_dim`).

---

## Module Architecture

### Reusable Library Infrastructure

- `PaperLib.Algebra.LieSuperalgebra.Morphism`: Bundled homomorphisms
  (`ℒ →ₗₛ[R] ℒ'`) and isomorphisms (`ℒ ≃ₗₛ[R] ℒ'`) of Lie superalgebras, graded Lie
  subsuperalgebras (`LieSuperalgebra.Subalgebra`) and generated subalgebras (`lieSpan`), graded
  representations (`LieSuperalgebra.Module`) and irreducibility, even-part Lie algebras, and the
  classical matrix Lie superalgebras `blockMatrixGrading`, `glMatrixEquivEnd`, `conjByEvenGL`,
  `matrixSupertrace`, `slMatrixSubalgebra`, `evenLieEquivProd`, and `ospSubalgebra`.

### Paper Formalization (`Papers/arxiv_2510_21477/`)

| Module | Contents |
|---|---|
| `Papers.arxiv_2510_21477` | Root umbrella module re-exporting all 17 leaf modules |
| `ClassicalSuperalgebras.lean` | Section 2.1: $\mathfrak{gl}(m|n)$, $\mathfrak{sl}(m|n)$, and $\mathfrak{osp}(2l+1|2r)$ / $\mathfrak{osp}(2l|2r)$ block-matrix characterizations (`eqn;eqn1`, `eqn;eqn2`), plus nontriviality of the center of $\mathfrak{gl}(m|n)_{\bar{0}}$ |
| `JacobsonMorozovSl.lean` | Section 2.2 (part 1): $\langle h, e, f \rangle \simeq \mathfrak{sl}_2$ remark, general `[IsKilling K L]` Jacobson–Morozov, single-exponential Kostant conjugacy on $u^e = \mathfrak{g}^e \cap [\mathfrak{g}, e]$, `Int L`-orbit bijection $\Omega$, and `LieEquiv K`-orbit bijection / $\mathfrak{sl}_n(K)$ specializations |
| `JordanSl2.lean` | Section 2.2 (part 2): Jordan canonical form `jordanCanonicalMatrix` (`eqn;eqn3`), partition bijections `nilpotentSlGLOrbitEquivPartition` and `nilpotentSlSLOrbitEquivPartition`, Proposition 1 (`isSl2Triple_jordanSl2`, `isSl2Triple_jordanSl2_iff`), and the $\mathfrak{sl}_3$ principal example |
| `JenkinsNakanoDefs.lean` | Section 3.1 (definitions): `JenkinsNakanoData`, `jnMatrix` (`eqn;eqn4`), `jnE1`, `jnE2`, `jnE` (`eqn;eqn5`), nilpotency, and `IsOddBlockType` |
| `JenkinsNakanoJordan.lean` | Section 3.1 (Jordan degree type): explicit homogeneous Jordan chain basis of `jnMatrix K d` and closed-form formula `jnMatrix_jordanDegreeType` |
| `OddOrbits.lean` | Section 3.1 (classification): $(\mathrm{GL}_m \times \mathrm{GL}_n)$-orbit equivalence via `jordanDegreeType`, Jenkins–Nakano existence and canonical cross-section uniqueness (`existsUnique_canonical_jenkinsNakano_orbit`), `jnJordanDegreeType_all_odd_iff`, and $\mathrm{SL}_1 \times \mathrm{SL}_1$ counterexample |
| `EvenSl2Lemma2.lean` | Section 3.2 (part 1): explicit matrices $H_1, F_1 \in \mathfrak{sl}_m(K)$ (`eqn;eqn6`) and proof of Lemma 2 (`lemma2_isSl2Triple`, `lemma2_bracket_ef`, `lemma2_bracket_he`, `lemma2_bracket_hf`) |
| `EvenSl2Triple.lean` | Section 3.2 (part 2): explicit matrices $H_2, F_2 \in \mathfrak{sl}_n(K)$, proof of Lemma 3 (`lemma3_isSl2Triple`), and Proposition 2 (`prop2_isSl2Triple`, `eqn;eqn8`) |
| `OspOneTwo.lean` | Canonical $5$-dimensional matrix/endomorphism model `ospOneTwoSubalgebra K` of $\mathfrak{osp}(1|2)_K$, linear independence, span, and all 12 defining superbrackets |
| `OspPresentation.lean` | Universal 5-generator presentation theorem `ospOneTwoEquivOfRelations` constructing a graded Lie superalgebra isomorphism with `ospOneTwoSubalgebra K` |
| `Lemma4.lean` | Section 4.1 (Lemma 4): Jacobi derivations and necessary-and-sufficient criterion `lemma4_iff_equiv_ospOneTwo` ($\langle e, f, H, E, F \rangle \simeq \mathfrak{osp}(1|2) \iff [H, e] = e \land [F, f] = 0$) |
| `OspRepOddBlocks.lean` | Representation theory of $\mathfrak{osp}(1|2)$: $\mathrm{SL}_2(K)$-transitivity on nonzero odd elements and proof that every odd element of an $\mathfrak{osp}(1|2)$-subalgebra of $\mathfrak{gl}(m|n)$ is nilpotent with exclusively odd-sized Jordan blocks (`mem_ospOneTwo_subalgebra_odd_jordanDegreeType`) |
| `OspChainsAndLemma6.lean` | Section 4.1 & 4.2 chains: odd partner `jnOddF`, Lemma 6 (`lemma6_iff`), and alternating-parity column/row chains `colChainIdx`, `rowChainIdx` |
| `OspConstruction.lean` | Section 4.1 (Lemmas 5 and 7): `lemma4_iff_of_isSl2Triple`, `jnOddF_mul_self_of_isOddBlockType`, Lemma 7 (`lemma7`), Lemma 5 (`lemma5_iff_of_jnMatrix_ne_zero`, `lemma5_iff_of_jnE_ne_zero`), and the two Lemma 5 counterexamples |
| `SuperJordanForm.lean` | Section 4 (definitions & Example 4.1): `superJordanBlock`, `IsAlternatingParityBasisPerm`, `IsSuperJordanMatrix`, `InEvenGLOrbitOfAllOddSuperJordanMatrix`, coordinate-free homogeneous-basis characterization `inEvenGLOrbitOfAllOddSuperJordanMatrix_iff_exists_homogeneousBasis`, and Example 4.1 (`example41_isSuperJordanMatrix`) |
| `Lemma8.lean` | Section 4.2 (Lemma 8): `isSuperJordanMatrix_jnMatrix_of_isOddBlockType`, `lemma8_jnMatrix_iff`, and `lemma8_iff` |
| `MainTheorem.lean` | Section 4 (Theorem 1 & orbit bijections): `ContainedInOspOneTwoSubalgebra`, `theorem1_mp`, `theorem1_nonzero_iff`, `theorem1_iff_of_nondegenerate_dim`, `theorem1_odd_iff_of_nondegenerate_dim`, `ospNonzeroOddNilpotentOrbitEquiv`, `ospOddNilpotentOrbitEquiv`, `example41_witness`, and $e = 0$ dimension characterization |

---

## Source-to-Lean Correspondence Table

| Source Item (`main.tex`) | Lines | Lean 4 Declaration(s) (`Papers.arxiv_2510_21477.*` unless noted) |
|---|---|---|
| Def: Vector superspace & Hom grading | 105–108 | `DirectSum.Decomposition`, `TauCeti.LinearMap.homogeneousSubmodule` |
| Def: Lie superalgebra | 110–118 | `LieSuperalgebra` (`PaperLib.Algebra.LieSuperalgebra.Basic`) |
| Ex: $\mathfrak{gl}(m|n)$ & block parity (`eqn;eqn1`) | 120–145 | `Superalgebra.blockMatrixGrading`, `LieSuperalgebra.glMatrixEquivEnd`, `LieSuperalgebra.evenLieEquivProd` |
| Ex: Supertrace & $\mathfrak{sl}(m|n)$ | 149–155 | `LieSuperalgebra.matrixSupertrace`, `LieSuperalgebra.slMatrixSubalgebra`, `mem_slMatrixSubalgebra_fromBlocks_iff` |
| Ex: $\mathfrak{osp}(m|n)$ block characterization (`eqn;eqn2`) | 159–176 | `LieSuperalgebra.ospSubalgebra`, `ospOddBilin`, `ospEvenBilin`, `mem_ospSubalgebra_odd_iff`, `mem_ospSubalgebra_even_iff` |
| Def: $\mathfrak{sl}_2$-triple | 183–187 | `IsSl2Triple` (`Mathlib.Algebra.Lie.Sl2`) |
| Remark: $\langle h, e, f \rangle \simeq \mathfrak{sl}_2$ | 188–190 | `sl2TripleSubalgebraEquivSlFinTwo` |
| Orbit bijection $\Omega$ | 194–196 | `intSl2TripleOrbitEquivNilpotentOrbit` (`Int L`-orbits), `sl2TripleOrbitEquivNilpotentOrbit` (`LieEquiv K`-orbits on $\mathfrak{sl}_n$, plus `zero_isNilpotent_ad_and_no_sl2Triple`) |
| Thm: Jacobson–Morozov | 199–201 | `exists_isSl2Triple_semisimple`, `exists_isSl2Triple_semisimple_iff`, `exists_isSl2Triple_sl`, `exists_isSl2Triple_sl_iff` |
| Thm: Kostant ($z \in u^e$) | 203–205 | `kostantSubspace`, `mem_kostantSubspace_iff`, `kostant_exists_single_expAd`, `kostant_semisimple_single_expAd`, `kostant_conjugacy_sl` |
| Thm: Jordan canonical form in $\mathfrak{sl}_n$ (`eqn;eqn3`) | 209–228 | `jordanCanonicalMatrix`, `isNilpotent_sl_iff_exists_jordanCanonicalMatrix`, `jordanCanonicalMatrix_partition_unique`, `nilpotentSlGLOrbitEquivPartition`, `nilpotentSlSLOrbitEquivPartition` |
| Prop 1: Explicit $\mathfrak{sl}_2$-triple in $\mathfrak{sl}_n$ | 230–308 | `diagSl2HBlock`, `subdiagSl2FBlock`, `subdiagSl2FBlock_recurrence`, `jordanSl2H`, `jordanSl2F`, `isSl2Triple_jordanSl2`, `isSl2Triple_jordanSl2_iff` |
| Ex: Principal $\mathfrak{sl}_2$-triple in $\mathfrak{sl}_3$ | 310–336 | `sl3ExampleE`, `sl3ExampleH`, `sl3ExampleF`, `sl3Example_isSl2Triple_complex`, `sl3Example_isSl2Triple_rat` |
| Thm: Jenkins–Nakano odd orbit representatives (`eqn;eqn4`) | 350–393 | `JenkinsNakanoData`, `jnMatrix`, `exists_jenkinsNakano_orbit`, `existsUnique_canonical_jenkinsNakano_orbit` (plus `sl_one_one_not_orbit_representative`) |
| Square $E = e^2 = \mathrm{diag}(E_1, E_2)$ (`eqn;eqn5`) | 401–448 | `jnE1`, `jnE2`, `jnE`, `jnMatrix_mul_self` |
| Lemma 2: Triple $(H_1, E_1, F_1)$ in $\mathfrak{sl}_m$ (`eqn;eqn6`) | 450–650 | `jnH1D`, `jnH1I`, `jnH1`, `jnF1Block`, `jnF1Block_recurrence`, `jnF1`, `lemma2_bracket_he`, `lemma2_bracket_hf`, `lemma2_bracket_ef`, `lemma2_isSl2Triple` |
| Lemma 3: Triple $(H_2, E_2, F_2)$ in $\mathfrak{sl}_n$ | 654–721 | `jnH2D`, `jnH2I`, `jnH2`, `jnF2Block`, `jnF2Block_recurrence`, `jnF2`, `lemma3_bracket_he`, `lemma3_bracket_hf`, `lemma3_bracket_ef`, `lemma3_isSl2Triple` |
| Prop 2: Even triple $(H, E, F)$ in $\mathfrak{gl}(m|n)_{\bar{0}}$ (`eqn;eqn8`) | 724–796 | `jnHD`, `jnHI`, `jnH`, `jnF`, `jnH_eq_jnHD_add_jnHI`, `prop2_superbracket_he`, `prop2_superbracket_hf`, `prop2_superbracket_ef`, `prop2_isSl2Triple` |
| Def: Super Jordan block & super Jordan matrix | 808–822 | `superJordanBlock`, `IsAlternatingParityBasisPerm`, `IsSuperJordanMatrix`, `InEvenGLOrbitOfAllOddSuperJordanMatrix`, `inEvenGLOrbitOfAllOddSuperJordanMatrix_iff_exists_homogeneousBasis` |
| Ex 4.1: Super Jordan matrix in $\mathfrak{gl}(4|2)$ | 824–863 | `example41Matrix`, `example41BasisPerm`, `example41_reindex_eq_blockDiagonal`, `example41_isSuperJordanMatrix`, `example41_witness` |
| Thm 1: Main Theorem (`thm;theorem1`) | 64–66, 868–870 | `ContainedInOspOneTwoSubalgebra`, `theorem1_mp`, `theorem1_nonzero_iff`, `theorem1_nonzero_iff_complex`, `theorem1_iff_of_nondegenerate_dim`, `theorem1_iff_of_nondegenerate_dim_complex`, `theorem1_odd_iff_of_nondegenerate_dim`, `ospNonzeroOddNilpotentOrbitEquiv`, `ospOddNilpotentOrbitEquiv` (plus `theorem1_gl11_zero_counterexample`, `containedInOspOneTwoSubalgebra_zero_iff`) |
| Lemma 4: $\mathfrak{osp}(1|2)$ reduction criterion | 887–903 | `lemma4_iff_equiv_ospOneTwo`, `lemma4_iff_of_isSl2Triple` |
| Lemma 5: Combinatorial $\mathfrak{osp}(1|2)$ criterion | 907–915 | `lemma5_iff_of_jnE_ne_zero`, `lemma5_iff_of_jnMatrix_ne_zero` (plus `lemma5_arbitrary_sl2Triple_counterexample`, `lemma5_zero_counterexample`) |
| Lemma 6: $[H, e] = e \iff$ odd-block partition | 918–925 | `lemma6_commutator_iff`, `lemma6_iff` |
| Lemma 7: $[H, e] = e \implies [F, f] = 0$ | 927–1460 | `jnOddF`, `jnOddF_mul_self_of_isOddBlockType`, `lemma7_commutator`, `lemma7` |
| Lemma 8: Odd-sized super Jordan orbit characterization | 1467–1574 | `isSuperJordanMatrix_jnMatrix_of_isOddBlockType`, `lemma8_jnMatrix_iff`, `lemma8_iff` |
