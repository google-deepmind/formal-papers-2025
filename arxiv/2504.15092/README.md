# Extending Structures for Pre-Poisson Algebras and Pre-Poisson Bialgebras (`arXiv:2504.15092v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Qianwen Zhu, Guilai Liu, and Qinxiu Sun,
*"Extending structures for pre-Poisson algebras and pre-Poisson bialgebras"* (`arXiv:2504.15092v1`,
*Communications in Algebra*), verified under standard Lean axioms (`[propext, Classical.choice,
Quot.sound]`).

## Source & Attribution

- **Title**: *Extending structures for pre-Poisson algebras and pre-Poisson bialgebras*
- **Author(s)**: Qianwen Zhu, Guilai Liu, Qinxiu Sun
- **Copyright**: Copyright © 2025 Qianwen Zhu, Guilai Liu, Qinxiu Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.15092 (`arXiv:2504.15092v1`); DOI: https://doi.org/10.1080/00927872.2025.2557367; Communications in Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, corollaries, concrete examples, and numbered
compatibility equations in `zls.tex` (`arXiv:2504.15092v1`) are
formalized and proved in `namespace Papers.arxiv_2504_15092` under standard Lean axioms:

- **Section 2 (Unified products & classification of extending structures)**: Zinbiel, pre-Lie,
  Poisson, and pre-Poisson algebras; Connes cocycles and symplectic Lie algebras; representations
  and dual representations; unified products `A ♮ V` for Zinbiel, pre-Lie, and pre-Poisson algebras;
  realization of arbitrary subalgebra extensions as unified products; morphism parameterization via
  pairs `(ζ, η)`; and the classification bijections `H^2_p(V, A) ≃ Extd(E, A)` and
  `H^2(V, A) ≃ Extd'(E, A)` over arbitrary fields `k` and vector spaces of arbitrary dimension.
- **Section 3 (Special cases of unified products)**:
  - *Section 3.1 (Crossed products & non-abelian extensions)*: crossed systems and crossed products
    `A ♯ V`, classification of ideal extensions `GH^2(V, A) ≃ ExtdIdeal'(E, A)`, non-abelian
    extensions and `H^2_{nab}(V, A)`, disjoint union decomposition
    `GH^2(V, A) ≃ Σ P_V, H^2_{nab}(V, A)`, and the explicit matrix/operator classification of
    `GH^2(k_0, k_0^n)` (Example 3.7).
  - *Section 3.2 (Factorization problem)*: pre-Poisson matched pairs, bicrossed products
    `A_1 ⋈ A_2`, and equivalence between algebra factorizations `E = A + V` (`A ∩ V = {0}`) and
    bicrossed products.
  - *Section 3.3 (Flag extending structures)*: Zinbiel, pre-Lie, and pre-Poisson flag datums
    parameterizing 1-dimensional extending structures, characteristic-free and `(2 : k) ≠ 0`
    formulations, and explicit classification of `Extd(E, A) ≃ H^2_p(V, A) ≃ F(A) / ≡`.
- **Section 4 (Pre-Poisson bialgebras & Yang-Baxter equations)**:
  - *Section 4.1 (Zinbiel & pre-Lie bialgebras)*: Zinbiel and pre-Lie coalgebras and bialgebras,
    quadratic Zinbiel and pre-Lie algebras, finite-dimensional Manin-triple equivalences on
    `A × A*`, the `D`-equation (`D, D₁, D₂`) and `S`-equation, and coboundary Zinbiel/pre-Lie
    bialgebras (proved characteristic-freely over arbitrary vector spaces via diagonal-span
    induction on symmetric tensors).
  - *Section 4.2 (Quadratic pre-Poisson algebras & pre-Poisson bialgebras)*: correspondence between
    quadratic pre-Poisson algebras and Poisson algebras with compatible Connes/symplectic forms,
    pre-Poisson coalgebras and bialgebras, Poisson matched pairs, sub-adjacent Poisson matched pairs
    of pre-Poisson matched pairs, and the four-way finite-dimensional Manin-triple equivalence
    `(1) ↔ (2) ↔ (3) ↔ (4)`.
  - *Section 4.3 (Coboundary pre-Poisson bialgebras)*: coordinate-free characterization of Eqs.
    (143), (144), (145), (146), (147), and (148) for coboundary maps `Δ, δ` on arbitrary
    `r ∈ A ⊗[k] A`, the pre-Poisson Yang-Baxter equation (PPYBE), and the coboundary theorem for
    symmetric solutions of the PPYBE.

Minor typographical slips and omitted side conditions in `arXiv:2504.15092v1` are repaired in the
main theorems and documented alongside explicit finite-dimensional counterexamples in
[Formalization Notes](#formalization-notes).

## Module Architecture

The root umbrella `Papers/arxiv-2504.15092.lean` re-exports ten submodules in linear dependency
order:

| Module | Source Coverage (`zls.tex`) | Principal Contents |
| :--- | :--- | :--- |
| `PrePoissonBasics.lean` | §2.1 (lines 180–423) | Zinbiel, pre-Lie, Poisson, and pre-Poisson algebras; Connes cocycles; symplectic Lie structures; representations & duals; 2D family |
| `UnifiedProducts.lean` | §2.2, §3.2 (lines 425–681, 1050–1130) | Zinbiel, pre-Lie, and pre-Poisson unified products `A ♮ V`; matched pairs `A₁ ⋈ A₂`; counterexamples to literal Eq. (17) and Eqs. (50)–(61) |
| `ExtendingClassification.lean` | §2.2 (lines 541–572, 682–796) | Extensions `Extd(E, A)`, `Extd'(E, A)`; realization Theorem 2.21; morphism Lemma 2.22; bijections `H^2_p ≃ Extd` and `H^2 ≃ Extd'` (Theorem 2.24) |
| `CrossedProducts.lean` | §3.1 (lines 807–1046) | Crossed products `A ♯ V`; Proposition 3.1; Theorem 3.2 (`GH^2 ≃ ExtdIdeal'`); non-abelian extensions (Theorems 3.4, 3.6); Example 3.7 |
| `FlagDatums.lean` | §3.2–3.3 (lines 1131–1210) | Factorization problem & Corollary 3.9; Zinbiel flag datums (Proposition 3.11) and pre-Lie flag datums (Proposition 3.13) |
| `PrePoissonFlags.lean` | §3.3 (lines 1211–1322) | Pre-Poisson flag datums (Proposition 3.15); classification of `Extd(E, A) ≃ H^2_p(V, A)` (Theorem 3.16); `char(k) = 2` and `ε = 0` counterexamples |
| `ZinbielBialgebras.lean` | §4.1 (lines 1335–1423) | Tensor duality; symmetric-tensor diagonal induction; Zinbiel coalgebras/bialgebras; Theorem 4.2; `D`/`D₁`/`D₂` equations; Theorem 4.3 (Eq. (137)) |
| `PreLieBialgebras.lean` | §4.1 (lines 1425–1487) | Pre-Lie coalgebras/bialgebras; quadratic pre-Lie algebras; Lie matched pairs; Theorem 4.5; `S`-equation & Theorem 4.6 (Eq. (142)) |
| `PrePoissonBialgebras.lean` | §4.2 (lines 1489–1695) | Quadratic pre-Poisson algebras (Proposition 4.8); pre-Poisson coalgebras/bialgebras; Poisson matched pairs (Proposition 4.11); Lemma 4.12; Theorem 4.13 |
| `CoboundaryBialgebras.lean` | §4.3 (lines 1697–1824) | Coboundary pre-Poisson bialgebras; Proposition 4.15 (Eqs. (CA1)–(CA4)); PPYBE & Corollary 4.16; 2D witness & counterexamples |

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2504_15092`.

| Source Item (`zls.tex`) | Lines | Lean Declaration(s) |
| :--- | :--- | :--- |
| Zinbiel algebra & `x ★ y` (Zinbiel & dendriform identities) | 180–198 | `zinbielMul`, `zinbiel_mul_assoc_law`, `zinbiel_totalMul_eq_add_flip`, `zinbielAlgebraOfMul` |
| Connes cocycle & Proposition 2.1 | 200–215 | `IsConnesCocycle`, `existsUnique_zinbielOfConnesCocycle` |
| Definition 2.2 (Zinbiel representation) | 217–229 | `IsZinbielRep` |
| Proposition 2.3 | 232–242 | `IsZinbielRep.dual`, `IsZinbielRep.assocTotal`, `IsZinbielRep.assocLeft` |
| Example 2.4 (Zinbiel regular & dual reps) | 244–251 | `zinbielRegularRep`, `zinbielDualRegularRep` |
| Pre-Lie algebra & sub-adjacent Lie bracket | 254–264 | `commBracket`, `commBracket_jacobi_of_isLeftSymmetric` |
| Symplectic Lie algebra & Proposition 2.5 | 265–271 | `IsSymplecticLie`, `existsUnique_preLieOfSymplecticLie` |
| Definition 2.6 (Pre-Lie representation) | 274–281 | `IsPreLieRep` |
| Proposition 2.7 | 284–292 | `IsPreLieRep.dual`, `IsPreLieRep.lieSub`, `IsPreLieRep.lieLeft` |
| Example 2.8 (Pre-Lie regular & dual reps) | 294–301 | `preLieRegularRep`, `preLieDualRegularRep` |
| Definition 2.9 (Pre-Poisson algebra, Eqs. (1)–(2)) | 305–319 | `PrePoissonAlgebra`, `PrePoissonAlgebra.bracket_star`, `PrePoissonAlgebra.subAdjacentPoisson` |
| Example 2.10 (2D pre-Poisson family on `k × k`) | 321–330 | `twoDimPrePoissonAlgebra`, `twoDimPrePoissonAlgebra_nontrivial` |
| Definition 2.11 (Poisson & pre-Poisson representations, Eqs. (4)–(10)) | 332–370 | `IsPoissonAlgOps`, `IsPoissonRep`, `IsPrePoissonRep` |
| Proposition 2.12 (Dual & sub-adjacent Poisson reps) | 372–411 | `IsPrePoissonRep.dual`, `IsPrePoissonRep.poissonTotal`, `IsPrePoissonRep.poissonLeft` |
| Example 2.13 (Pre-Poisson regular & dual reps) | 413–423 | `prePoissonRegularRep`, `prePoissonDualRegularAndPoissonReps` |
| Definition 2.14 (Eq. (13), Zinbiel extending datum & `A ♮ V`) | 425–440 | `ZinbielExtendingDatum`, `zinbielUnifiedMul` |
| Theorem 2.15 (Eqs. (14)–(25)) | 442–460 | `IsZinbielExtendingStruct`, `isZinbielExtendingStruct_iff`, `IsZinbielExtendingStruct.zinbielAlgebra` |
| Zinbiel matched pair | 462–485 | `IsZinbielMatchedPair`, `isZinbielMatchedPair_iff_extendingStruct` |
| Definition 2.16 (Eq. (26), Pre-Lie extending datum & `A ♮ V`) | 487–503 | `PreLieExtendingDatum`, `preLieUnifiedMul` |
| Theorem 2.17 (Eqs. (27)–(35)) | 505–526 | `IsPreLieExtendingStruct`, `isPreLieExtendingStruct_iff`, `isPreLieExtendingStruct_iff_leftSymm` |
| Pre-Lie matched pair | 528–539 | `IsPreLieMatchedPair`, `isPreLieMatchedPair_iff_extendingStruct` |
| Definition 2.18 (diagram (36), `Extd`, `Extd'`) | 541–572 | `StabilizesSubalgebra`, `CostabilizesComplement`, `IsEquivPrePoissonExt`, `IsCohomPrePoissonExt`, `Extd`, `Extd'` |
| Definition 2.19 (Pre-Poisson extending datum & `A ♮ V`) | 574–593 | `PrePoissonExtendingDatum` |
| Proposition 2.20 (Eqs. (37)–(62)) | 595–681 | `IsPrePoissonExtendingStruct`, `isPrePoissonExtendingStruct_iff`, `IsPrePoissonExtendingStruct.prePoissonAlgebra` |
| Theorem 2.21 (Realization as unified product) | 682–714 | `extendingDatumOfCompl`, `isPrePoissonExtendingStruct_extendingDatumOfCompl`, `realizationIsoOfCompl`, `exists_extendingStruct_iso` |
| Lemma 2.22 (Eqs. (65)–(74)) | 725–759 | `IsExtendingMorphismPair`, `unifiedMorphismOfPair`, `extendingMorphismEquiv`, `bijective_unifiedMorphismOfPair_iff`, `costabilizes_unifiedMorphismOfPair_iff` |
| Definition 2.23 (`Ω ≡ Ω'` & `Ω ≈ Ω'`) | 761–772 | `PrePoissonExtendingStructure`, `IsEquivExtendingStruct`, `IsCohomExtendingStruct` |
| Theorem 2.24 (`H^2_p ≃ Extd` & `H^2 ≃ Extd'`) | 776–796 | `H2p`, `H2`, `h2pEquivExtd`, `h2EquivExtd'` |
| Crossed systems & crossed product `A ♯ V` (Eqs. (75)–(76)) | 807–831 | `PrePoissonCrossedDatum`, `IsPrePoissonCrossedSystem`, `IsPrePoissonCrossedSystem.crossedProduct`, `crossedProduct_ideal_left` |
| Proposition 3.1 (Ideal extensions as `A ♯ V`) | 833–855 | `crossedDatumOfCompl`, `isPrePoissonCrossedSystem_crossedDatumOfCompl`, `exists_crossedProduct_iso_of_ideal` |
| Theorem 3.2 (`GH^2(V, A) ≃ ExtdIdeal'(E, A)`) | 864–870 | `GCS`, `GH2`, `ExtdIdeal'`, `gh2EquivExtdIdeal'` |
| Definition 3.3 (Non-abelian extensions & diagram (77)) | 874–901 | `NonAbelianExtension`, `IsCohomNonAbelianExt`, `crossedNonAbelianExt` |
| Theorem 3.4 (Realization via section) | 903–947 | `sectionKerProj`, `nonAbelianExt_cohom_crossed` |
| Definition 3.5 (Local crossed systems & `Z^2_{nab}`) | 952–964 | `LocalCrossedDatum`, `IsLocalCrossedSystem`, `Z2nab`, `IsCohomLocalCrossed` |
| Theorem 3.6 (`H^2_{nab}` & `GH^2 ≃ Σ H^2_{nab}`) | 975–986 | `H2nab`, `h2nabEquivNonAbelianExtQuot`, `gh2EquivSigmaH2nab` |
| Example 3.7 (`GH^2(k_0, k_0^n)` & `C(n) / ≈`) | 991–1046 | `AbelianSixTuple`, `z2nabZeroEquivAbelianSixTuple`, `IsCohomAbelianSixTuple`, `h2nabZeroEquivAbelianSixTupleQuot` |
| Theorem 3.8 (Matched pairs & `A₁ ⋈ A₂`, Eqs. (86)–(97)) | 1062–1130 | `IsPrePoissonMatchedPair`, `isPrePoissonMatchedPair_iff_extendingStruct`, `IsPrePoissonMatchedPair.bicrossedProduct` |
| Corollary 3.9 (Factorization problem ↔ `A ⋈ V`) | 1131–1138 | `FactorizesThrough`, `factorizesThrough_iff_exists_matchedPair_iso` |
| Definition 3.10 & Proposition 3.11 (Zinbiel flags) | 1143–1177 | `ZinbielFlagDatum`, `ZinbielFlagDatum.omega_eq_zero`, `ZinbielFlagDatum.isExtendingStruct`, `zinbielExtendingStructEquivFlagDatum` |
| Definition 3.12 & Proposition 3.13 (Pre-Lie flags) | 1180–1210 | `PreLieFlagDatum`, `PreLieFlagDatum.isExtendingStruct`, `preLieExtendingStructEquivFlagDatum` |
| Definition 3.14 & Proposition 3.15 (Pre-Poisson flags, Eqs. (98)–(131)) | 1211–1285 | `CharFreePrePoissonFlagDatum`, `PrePoissonFlagDatum`, `charFreeFlagDatumEquivOfTwoNeZero`, `prePoissonExtendingStructEquivCharFreeFlagDatum`, `prePoissonExtendingStructEquivFlagDatum` |
| Theorem 3.16 (`Extd(E, A) ≃ H^2_p(V, A) ≃ F(A) / ≡`) | 1286–1322 | `IsEquivCharFreeFlagDatum`, `IsEquivPrePoissonFlagDatum`, `h2pEquivCharFreeFlagDatumQuot`, `extdEquivCharFreeFlagDatumQuot`, `extdEquivFlagDatumQuot` |
| Definition 4.1 (Zinbiel coalgebra & bialgebra, Eqs. (133)–(135)) | 1339–1360 | `IsZinbielCoalgebra`, `isZinbielCoalgebra_iff_dual`, `IsZinbielBialgebra` |
| Quadratic Zinbiel algebra (Eq. (136)) & Theorem 4.2 | 1362–1385 | `IsQuadraticZinbiel`, `IsCommAssocMatchedPair`, `zinbielBialgebra_equiv_quadratic_matched` |
| `D`-equations & Theorem 4.3 (Eq. (137), Coboundary Zinbiel) | 1387–1422 | `zinbielDTensor`, `zinbielD1Tensor`, `zinbielD2Tensor`, `zinbiel_dEq_equiv_of_symm`, `zinbielCoboundary`, `isZinbielBialgebra_of_symm_dEq` |
| Definition 4.4 (Pre-Lie coalgebra & bialgebra, Eqs. (138)–(140)) | 1427–1444 | `IsPreLieCoalgebra`, `isPreLieCoalgebra_iff_dual`, `IsPreLieBialgebra` |
| Quadratic pre-Lie (Eq. (141)) & Theorem 4.5 | 1446–1467 | `IsQuadraticPreLie`, `IsLieMatchedPair`, `preLieBialgebra_equiv_quadratic_matched` |
| `S`-equation & Theorem 4.6 (Eq. (142), Coboundary pre-Lie) | 1469–1486 | `preLieSTensor`, `preLieCoboundary`, `preLieCoboundary_coassoc_eq_s_of_symm`, `isPreLieBialgebra_of_symm_sEq` |
| Definition 4.7 & Proposition 4.8 (Quadratic pre-Poisson) | 1490–1505 | `IsQuadraticPrePoisson`, `IsQuadraticPrePoisson.connes_symplectic`, `prePoissonOfConnesSymplectic`, `existsUnique_quadraticPrePoissonOfPoisson` |
| Definition 4.9 (Pre-Poisson coalgebra, Eqs. (143)–(144)) | 1509–1518 | `IsPrePoissonCoalgebra`, `isPrePoissonCoalgebra_iff_dual` |
| Definition 4.10 (Pre-Poisson bialgebra, Eqs. (145)–(148)) | 1519–1549 | `IsPrePoissonBialgebra` |
| Proposition 4.11 (Poisson matched pairs, Eqs. (149)–(154)) | 1551–1593 | `IsPoissonMatchedPair`, `isPoissonMatchedPair_iff_poissonDouble` |
| Lemma 4.12 | 1595–1615 | `IsPrePoissonMatchedPair.toPoissonMatchedPair` |
| Theorem 4.13 (items (a)–(d), Manin-triple equivalence) | 1618–1695 | `prePoissonBialgebra_equiv_quadratic_matched` |
| Definition 4.14 (Coboundary pre-Poisson bialgebra) | 1702–1704 | `IsCoboundaryPrePoissonBialgebra` |
| Proposition 4.15 (Eqs. (CA1)–(CA4)) | 1706–1809 | `ca1Tensor`, `ca2Tensor`, `ca4Tensor`, `ca3Tensor`, `coboundary_pc1_iff_ca1`, `coboundary_pc2_iff_ca2`, `coboundary_ppba_eq14_and_eq11`, `coboundary_ppba_eq13_iff_ca4`, `coboundary_ppba_eq12_iff_ca3`, `coboundary_prePoisson_conditions` |
| PPYBE & Corollary 4.16 | 1811–1823 | `IsPPYBESolution`, `isPrePoissonBialgebra_of_symm_ppybe`, `isCoboundaryPrePoissonBialgebra_of_symm_ppybe` |

## Concrete Non-Degenerate Witnesses

In addition to Example 2.10 (`twoDimPrePoissonAlgebra_nontrivial`) and Example 3.7
(`AbelianSixTuple`), `CoboundaryBialgebras.lean` proves `nontrivial_coboundaryPrePoissonBialgebra`:
on `twoDimPrePoissonAlgebra (1 : ℚ) 1 0` (`ℚ × ℚ` with `e₀ = (1, 0), e₁ = (0, 1)`), the nonzero
symmetric tensor `r = e₀ ⊗ₜ e₁ + e₁ ⊗ₜ e₀` satisfies the PPYBE (`D(r) = 0` and `S(r) = 0`), induces
nonzero coboundary comultiplications `Δ(e₀) = e₁ ⊗ₜ e₁ ≠ 0` and `δ(e₁) = e₁ ⊗ₜ e₁ ≠ 0` alongside
nonzero algebra operations `e₀ * e₀ = e₁ ≠ 0` and `e₀ ∘ e₀ = e₀ ≠ 0`, and yields an explicit
4-dimensional quadratic pre-Poisson Manin-triple double on `(ℚ × ℚ) × Dual ℚ (ℚ × ℚ)`.

## Formalization Notes

During the Lean 4 formalization of Qianwen Zhu, Guilai Liu, and Qinxiu Sun, *"Extending structures
for pre-Poisson algebras and pre-Poisson bialgebras"* (`arXiv:2504.15092v1`,
`zls.tex`), several typographical slips and implicit side conditions
were identified in printed formulas. In every case, the intended mathematical statement is clear
from the authors' surrounding proofs and structural equivalences, and holds under standard Lean
axioms once repaired. Below we record each formalization note with exact line references in
`zls.tex`, the repaired Lean declaration, and the accompanying counterexample theorem showing why
the literal printed formula requires adjustment.

---

### 1. Operator Typo in Zinbiel Unified Product Condition Eq. (17) (`zls.tex:450`)

- **Source location**: Theorem 2.15, Eq. (17) (`zls.tex`, line 450).
- **Printed formula**:
  `x *_2 (r_1(a) y) + r_1(r_2(y) a) x = r_1(a)(y *_2 x) + r_1(a)(x *_2 y)` (with `r_2(y) a` in
  place of `l_2(y) a`).
- **Repaired statement**: Expanding `(0, x) * ((0, y) * (a, 0)) = ((0, y) * (0, x)) * (a, 0) +
  ((0, x) * (0, y)) * (a, 0)` in `A ♮ V` under Eq. (13) yields
  `x *_2 (r_1(a) y) + r_1(l_2(y) a) x = r_1(a)(y *_2 x) + r_1(a)(x *_2 y)`.
- **Lean declarations**: `Papers.arxiv_2504_15092.isZinbielExtendingStruct_iff` (repaired
  equivalence) and `Papers.arxiv_2504_15092.counterexample_literal_zinbiel_za4` (counterexample
  over `ℚ`).

---

### 2. Index Slips in Pre-Poisson Unified Product Equations (50), (51), (52), and (61) (`zls.tex:616–632`)

- **Source location**: Proposition 2.20, Eqs. (50) (`zls.tex:616`), (51) (`zls.tex:618`), (52)
  (`zls.tex:621`), and (61) (`zls.tex:632`); also swapped argument letters `r_2(a)x` / `ρ_2(x)b` in
  the proof of Theorem 2.21 (`zls.tex:702`).
- **Printed vs. repaired formulas**:
  - Eq. (50): `(g(x, y) - g(y, x)) *_1 a + l_2(x ∘_2 y - y ∘_2 x) b = ...` (`b` unbound; should be
    `a`).
  - Eq. (51): `... = ρ_2(x) f(x, y) + g(x, y *_2 z) - l_2(y) g(x, z) - f(y, x ∘_2 z)` (`f(x, y)`
    should be `f(y, z)`).
  - Eq. (52): `... = x ∘_2 (y *_2 z) - y *_2 (x ∘_2 z) + μ_1(f(x, y)) x - r_1(g(x, z)) y`
    (`f(x, y)` should be `f(y, z)`).
  - Eq. (61): `μ_2(z)(f(x, y) + f(y, z)) + g(x *_2 y + y *_2 x, z) = ...` (`f(y, z)` should be
    `f(y, x)`).
- **Lean declarations**: `Papers.arxiv_2504_15092.isPrePoissonExtendingStruct_iff` (repaired
  equivalence) and `Papers.arxiv_2504_15092.counterexample_literal_prePoisson_a53_a54_a55_a64`.

---

### 3. Ideal vs. Subalgebra Extension Notation in Theorem 3.2 (`zls.tex:868`)

- **Source location**: Theorem 3.2 (`zls.tex`, lines 864–870; compare lines 857–862).
- **Observation**: Lines 857–862 introduce the classifying set of extensions containing `A` as a
  pre-Poisson *ideal* using the same symbol `Extd'(E, A)` earlier defined in Section 2.2 (`zls.tex`,
  line 570) for all cohomologous extensions containing `A` merely as a *subalgebra*. Since every
  crossed product `A ♯ V` contains `A × {0}` as a two-sided ideal (`zls.tex`, line 828), `GH^2(V,
  A)` classifies cohomologous *ideal* extensions (`ExtdIdeal'`), which form a strict subset of
  subalgebra extensions (`Extd'`).
- **Lean declarations**: `Papers.arxiv_2504_15092.gh2EquivExtdIdeal'` and
  `Papers.arxiv_2504_15092.counterexample_extdIdeal'_ssubset_extd'`.

---

### 4. Omitted Zinbiel Relation and Operator-Order Conventions in Example 3.7 (`zls.tex:989–1045`)

- **Source location**: Example 3.7 (`zls.tex`, lines 989, 1007–1008, 1027–1029, 1035–1038).
- **Observation**:
  1. When specializing Proposition 2.20 to abelian `k_0^n` and `k_0` (`l_1 = r_1 = ρ_1 = μ_1 = 0`),
     Eq. (21) (`r_2(y)(l_2(z) a + r_2(z) a) = 0`, i.e., `λ ∘ γ + λ^2 = 0` for `γ = l_2(1)` and
     `λ = r_2(1)`) was omitted from the printed operator/matrix lists on lines 1007–1008 and
     1027–1029 (where only Eq. (22) `DC = CD + D^2` / `λγ = γλ + λ^2` was retained; together
     Eqs. (21) and (22) also imply `γ ∘ λ = 0`).
  2. The printed `BC` / `βγ` displays on lines 1008 and 1028 have composition-order/sign slips
     relative to Eqs. (48), (49), and (59) (which in `AbelianSixTuple` are `lmb * α = γ * β +
     lmb * β`, `lmb * α - lmb * β = α * lmb`, and `β * lmb + β * γ = γ * β`). In addition,
     `γ ∘ α = 0` and `β(υ_0) = γ(θ_0)` arise from `2(γ ∘ α) = 0` (Eq. (60)) and
     `2 β(υ_0) = 2 γ(θ_0)` (Eq. (61)) when `(2 : k) ≠ 0`, and prose lines 989 and 1034–1037
     swap arguments `(a, x)` in `l_2, r_2, ρ_2, μ_2`.
- **Lean declarations**: `Papers.arxiv_2504_15092.AbelianSixTuple`,
  `Papers.arxiv_2504_15092.AbelianSixTuple.char_ne_two_relations`,
  `Papers.arxiv_2504_15092.z2nabZeroEquivAbelianSixTuple`,
  `Papers.arxiv_2504_15092.h2nabZeroEquivAbelianSixTupleQuot`, and
  `Papers.arxiv_2504_15092.counterexample_literal_example37` (explicit `n = 3` counterexample over
  `ℚ` satisfying all printed equations while failing Zinbiel associativity).

---

### 5. Typo `ω(τ(a))` and Characteristic-`2` Division in Pre-Poisson Flag Datums (`zls.tex:1235–1241`)

- **Source location**: Definition 3.14 (Eqs. (115), (120), (121), `zls.tex`, lines 1235, 1240, 1241)
  and Proposition 3.15 (`zls.tex`, lines 1244–1285).
- **Observation**:
  1. Eq. (115) (`zls.tex`, line 1235) prints `k_2 ω(a) + p(P(a) + Q(a)) = k_1 p(a) + ω(τ(a))`,
     which is ill-typed because `τ : A → k` and `ω : A → k`; by Eq. (58), the intended term is
     `ω(T(a))` (which is `0` over any field since `ω = 0` by Proposition 3.11).
  2. Eqs. (120)–(121) (`zls.tex`, lines 1240–1241) divide by `2` to write `a_1 ∘_1 a + k_1 S(a) =
     P(S(a)) + a_1 q(a)` and `T(a_1) + k_1 a_2 = P(a_2) + k_2 a_1` from `2(a_1 ∘_1 a + k_1 S(a) -
     P(S(a)) - a_1 q(a)) = 0` and `2(T(a_1) + k_1 a_2 - P(a_2) - k_2 a_1) = 0`, requiring
     `(2 : k) ≠ 0`. We provide both the characteristic-free formulation
     `CharFreePrePoissonFlagDatum` and the `(2 : k) ≠ 0` formulation `PrePoissonFlagDatum`.
- **Lean declarations**: `Papers.arxiv_2504_15092.CharFreePrePoissonFlagDatum`,
  `Papers.arxiv_2504_15092.PrePoissonFlagDatum`,
  `Papers.arxiv_2504_15092.prePoissonExtendingStructEquivCharFreeFlagDatum`,
  `Papers.arxiv_2504_15092.prePoissonExtendingStructEquivFlagDatum`, and
  `Papers.arxiv_2504_15092.counterexample_flag_char_two` (counterexample over `ZMod 2`).

---

### 6. Nonzero Scaling Requirement `ε ≠ 0` in Theorem 3.16 (`zls.tex:1294`)

- **Source location**: Theorem 3.16 (`zls.tex`, lines 1294–1306).
- **Observation**: Theorem 3.16 parameterizes equivalence `F ≡ F'` of pre-Poisson flag datums (for
  `H^2_p(V, A)`) by pairs `(δ, ε) ∈ A × k`, where `δ = ζ(x)` and `ε x = η(x)` for a linear
  automorphism `η : V → V` of the 1-dimensional complement `V = k x` (Lemma 2.22). Because `η`
  must be bijective, the scalar `ε` must satisfy `ε ≠ 0` (at `ε = 0`, the relation fails symmetry
  and reflexivity/invertibility whenever `k_1, k_2, P, Q, S, T` are nontrivial).
- **Lean declarations**: `Papers.arxiv_2504_15092.IsEquivCharFreeFlagDatum`,
  `Papers.arxiv_2504_15092.IsEquivPrePoissonFlagDatum`,
  `Papers.arxiv_2504_15092.h2pEquivCharFreeFlagDatumQuot`,
  `Papers.arxiv_2504_15092.extdEquivCharFreeFlagDatumQuot`,
  `Papers.arxiv_2504_15092.extdEquivFlagDatumQuot`, and
  `Papers.arxiv_2504_15092.counterexample_flag_equiv_zero_eps`.

---

### 7. Omitted Summand in First Line of Zinbiel Bialgebra Eq. (134) (`zls.tex:1350`)

- **Source location**: Definition 4.1(2), Eq. (134) (`zls.tex`, lines 1350–1353); also minor
  copy-paste notation slips in Theorem 4.5(1) (`zls.tex:1457–1458`, writing `*` for `∘` on
  `A ⊕ A*`) and Theorem 4.6 (`zls.tex:1485`, writing "Zinbiel bialgebra" and `\Delta` for "pre-Lie
  bialgebra" and `\delta`).
- **Observation**: Eq. (134) is printed as a three-member equality
  `Δ(y * z) + τ Δ(y * z) = (I ⊗ L_*(y)) Δ(z) + τ(L_*(y) ⊗ I) Δ(z) = (I ⊗ R_*(z)) Δ(y) +
  (L_*(y) ⊗ I) Δ(z) + τ(I ⊗ L_*(y)) Δ(z)`. Because the left-hand side `Δ(y * z) + τ Δ(y * z)` is
  `τ`-invariant, applying `τ` to the third expression (which is the standard Zinbiel bialgebra
  compatibility identity confirmed by Theorem 4.2 and Theorem 4.3) yields
  `τ(I ⊗ R_*(z)) Δ(y) + τ(L_*(y) ⊗ I) Δ(z) + (I ⊗ L_*(y)) Δ(z)`; thus the middle expression on line
  1350 omitted `+ τ(I ⊗ R_*(z)) Δ(y)`.
- **Lean declarations**: `Papers.arxiv_2504_15092.IsZinbielBialgebra`,
  `Papers.arxiv_2504_15092.zinbielBialgebra_equiv_quadratic_matched`,
  `Papers.arxiv_2504_15092.isZinbielBialgebra_of_symm_dEq`, and
  `Papers.arxiv_2504_15092.counterexample_literal_zba_eq11` (explicit 3-dimensional coboundary
  Zinbiel bialgebra over `ℚ` refuting the truncated middle expression).

---

### 8. Overall Sign Slip on the Right-Hand Side of Eq. (145) (`zls.tex:1527`)

- **Source location**: Definition 4.10, Eq. (145) (`zls.tex`, line 1527; compare line 1684 of the
  proof of Theorem 4.13 and Proposition 4.15(3) on line 1728).
- **Observation**: In the proof of Theorem 4.13 (`zls.tex`, lines 1679–1686), evaluating the Poisson
  matched-pair axiom Eq. (151) against `b ∈ A*` uses `⟨L_{∘_2}^*(a) x, b⟩ = -⟨a ∘_2 b, x⟩ =
  -⟨δ(x), a ⊗ b⟩`. On line 1684, `-⟨δ(x ★_1 y), a ⊗ b⟩` was equated to the right-hand side without
  carrying the leading minus sign on `δ(x ★_1 y)`, flipping all four signs on the right-hand side of
  Eq. (145). The consistent equation satisfied by both Poisson matched-pair duality (Theorem 4.13)
  and coboundary maps `Δ, δ` (Proposition 4.15(3)) is
  `δ(x ★ y) = (I ⊗ L_★(x)) δ(y) + (I ⊗ L_★(y)) δ(x) - (L_∘(x) ⊗ I) Δ(y) - (L_∘(y) ⊗ I) Δ(x)`.
- **Lean declarations**: `Papers.arxiv_2504_15092.IsPrePoissonBialgebra`,
  `Papers.arxiv_2504_15092.prePoissonBialgebra_equiv_quadratic_matched`,
  `Papers.arxiv_2504_15092.coboundary_ppba_eq14_and_eq11`, and
  `Papers.arxiv_2504_15092.counterexample_literal_ppba_eq14` (2-dimensional coboundary pre-Poisson
  bialgebra over `ℚ` with `δ(e₀ ★ e₀) = 2(e₁ ⊗ₜ e₁) ≠ 0`, refuting the flipped sign).

---

### 9. Sign and Index Slips in Proposition 4.15 (`zls.tex:1707–1726`)

- **Source location**: Proposition 4.15, Eqs. (CA1) and (CA2) (`zls.tex`, lines 1707, 1718, 1722,
  1726, and 1771–1776).
- **Observation**:
  1. Line 1707 writes "Let `(A, *, ∘, δ, Δ)` be a pre-Poisson bialgebra" for "Let `(A, *, ∘)` be a
     pre-Poisson algebra" (`Δ, δ` are defined in the next sentence by Eqs. (137) and (142)).
  2. In Eq. (CA1) (`zls.tex`, line 1718, derived in `P(2)` on lines 1770–1776),
     `(R_∘(a_j) ⊗ L_*(x) ⊗ I)((r - τ(r)) ⊗ b_j) = ∑_i ((a_i ∘ a_j) ⊗ (x * b_i) ⊗ b_j -
     (b_i ∘ a_j) ⊗ (x * a_i) ⊗ b_j)` was factored with a minus sign instead of a plus sign against
     line 1770 (`-(b_i ∘ a_j) ⊗ (x * a_i) ⊗ b_j + (a_i ∘ a_j) ⊗ (x * b_i) ⊗ b_j`); thus inside
     `-(I ⊗ L_∘(x * a_j) ⊗ I ± R_∘(a_j) ⊗ L_*(x) ⊗ I)((r - τ(r)) ⊗ b_j)`, the second operator has a
     minus sign (`+ (R_∘(a_j) ⊗ L_*(x) ⊗ I)((r - τ(r)) ⊗ b_j)` overall).
  3. In Eq. (CA2) (`zls.tex`, lines 1722 and 1726), `(L_*(x) ⊗ I ⊗ I + I ⊗ L_*(x) ⊗ I) S(r)`
     should be `(L_*(x) ⊗ I ⊗ I - I ⊗ L_*(x) ⊗ I) S(r)`, and `R_∘(a_i)` on line 1726 is a dummy-index
     typo for `R_∘(a_j)`.
- **Lean declarations**: `Papers.arxiv_2504_15092.ca1Tensor`,
  `Papers.arxiv_2504_15092.ca2Tensor`, `Papers.arxiv_2504_15092.coboundary_pc1_iff_ca1`,
  `Papers.arxiv_2504_15092.coboundary_pc2_iff_ca2`, and
  `Papers.arxiv_2504_15092.counterexample_literal_ca1_and_ca2` (explicit 2-dimensional
  counterexamples over `ℚ` refuting both literal signs).
