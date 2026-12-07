# Inverse Limits of CM Points on Certain Shimura Varieties

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ho Yun Jung, Ja Kyung Koo, and Dong Hwa Shin,
*Inverse limits of CM points on certain Shimura varieties* (`arXiv:2505.09163`).

## Source & Attribution

- **Title**: *Inverse limits of CM points on certain Shimura varieties*
- **Author(s)**: Ho Yun Jung, Ja Kyung Koo, Dong Hwa Shin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2505.09163 (`arXiv:2505.09163v1`); DOI: https://doi.org/10.1016/j.exmath.2026.125754; Expositiones Mathematicae (Rank #234)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every definition, lemma, proposition, theorem, corollary, and remark in the compiled source
(`CM-points_0514_.tex`, Sections 1–5) is formalized in Lean 4
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional
axioms or unproved hypotheses. All declarations live in `namespace Papers.arxiv_2505_09163`.

For a negative discriminant $D \equiv 0, 1 \pmod 4$, imaginary quadratic field $K = \mathbb{Q}(\sqrt{D})$
with quadratic order $\mathcal{O}$ of discriminant $D$, and a transcendental complex number $t$:

1. **Definite form class groups & Söhngen ray class fields (Section 2)**:
   Constructs Söhngen's ray class group $I(\mathcal{O}, N) / P_1(\mathcal{O}, N)$ and ray class
   field $K_{\mathcal{O}, N} \subseteq \mathbb{C}$ with Artin reciprocity, proves
   $\mathcal{Q}(D, N)/\sim_{\Gamma_1(N)} \simeq^* \mathrm{Gal}(K_{\mathcal{O}, N}/K)$
   (Proposition 2.1(i)), proves the bijection
   $\mathcal{Q}(D, N)/\sim_{\Gamma(N)} \simeq \mathrm{Gal}(K_{\mathcal{O}, N}(t^{1/N})/K(t))$
   making Figure 1 commute (Proposition 2.1(ii)), establishes the semidirect product decomposition
   $\mathrm{Gal}(K_{\mathcal{O}, N}/\mathbb{Q}) \simeq^* \mathrm{Gal}(K_{\mathcal{O}, N}/K) \rtimes \langle \mathfrak{c} \rangle$,
   derives the signed form class group isomorphisms for $\mathcal{Q}(D, N)^\pm/\sim_{\Gamma_1(N)}$
   and $\mathcal{Q}(D, N)^\pm/\sim_{\Gamma(N)}$ (Corollary 2.2), and proves level-transition
   surjectivity (Remark 2.3).
2. **CM points on Shimura curves (Section 3)**:
   Defines CM points, their discriminants $D_\tau$, primitivity modulo $N$, the finite-level CM
   subsets $\mathcal{CM}(D, Y_1(N)^\pm)$ and $\mathcal{CM}(D, Y(N)^\pm)$, proves the bijection
   $\rho : \mathcal{Q}(D, N)^\pm/\sim_\Gamma \simeq \mathcal{CM}(D, \Gamma\backslash\mathbb{H}^\pm)$
   with covering and forgetful naturality (Lemma 3.3), and constructs the projective limits
   $\mathcal{CM}(D, \widetilde{\mathbb{H}}_1^\pm)$ and $\mathcal{CM}(D, \widetilde{\mathbb{H}}^\pm)$
   (Definition 3.4).
3. **Inverse limits of CM points as Galois groups (Section 4)**:
   Proves order/level monotonicity and exhaustion $\bigcup_{N \ge 1} K_{\mathcal{O}, N} = K^{\mathrm{ab}}$
   (Lemma 4.1), establishes the group isomorphisms
   $\mathcal{CM}(D, \widetilde{\mathbb{H}}_1^\pm) \simeq^* \mathrm{Gal}(K^{\mathrm{ab}}/\mathbb{Q})$
   and $\mathcal{CM}(D, \widetilde{\mathbb{H}}^\pm) \simeq^* \mathrm{Gal}(K^{\mathrm{ab}}(t^{1/\infty})/\mathbb{Q}(t))$
   together with the forgetful quotient identification (Theorem A / Theorem 4.2), and proves the
   global disjoint-union decompositions of $\mathcal{CM}_1^\pm$ and $\mathcal{CM}^\pm$ over
   imaginary quadratic subfields $K \subset \mathbb{C}$ and conductors $\ell \in \mathbb{N}^+$
   (Corollary 4.3).
4. **Explicit $p$-adic Galois group realization (Section 5)**:
   Proves the $p$-adic congruence limit uniqueness criterion (Lemma 5.1), identifies the
   $\mathrm{SL}_2(\mathbb{Z})$ isotropy group of CM points with $D_\tau \ne -3, -4$ as $\{\pm I_2\}$
   (Lemma 5.2), and constructs the explicit bijection
   $\mathrm{Gal}(K_{\mathcal{O}, p^\infty}(t^{1/p^\infty})/\mathbb{Q}(t)) \simeq R \times \{\gamma \in \mathrm{SL}_2(\mathbb{Z}_p) \mid \gamma \equiv I_2 \pmod p\}$
   for odd primes $p$ and $D \ne -3, -4$ (Theorem 5.3).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2505_09163.lean` | Umbrella export module |
| `Papers/arxiv_2505_09163/HalfPlaneShimura.lean` | Divisibility poset `DivPoset`, `ProjLim`, `LowerHalfPlane`, `UpperLowerHalfPlane`, `ShimuraCurveY1PM`, `ShimuraCurveYPM`, `TildeH1PM`, `TildeHPM` |
| `Papers/arxiv_2505_09163/Defs.lean` | `IsNegDiscr`, `definiteForms`, `signedDefiniteForms`, `formRightAct`, `formRoot`, `IsCMPoint`, `cmDiscr`, `cmHalfPlane`, `cmShimuraY1PM`, `cmShimuraYPM`, `cmTildeH1PM`, `cmTildeHPM`, `cm1PM`, `cmPM`, `imagQuadField`, `zetaN`, `radRoot` |
| `Papers/arxiv_2505_09163/OrderRayClassField.lean` | `quadOrder`, `orderIdealsPrimeTo`, `orderPrincipalOneSubgroup`, `OrderRayClassGroup`, `orderRayClassField`, `orderRayArtinEquiv` (Eq. `(IPG)`), ramification bound and uniqueness |
| `Papers/arxiv_2505_09163/OrderRayGalois.lean` | Lemma 4.1 (`orderRayClassField_mono_level`, `orderRayClassField_anti_order`, `iSup_orderRayClassField_eq_maximalAbelian`), `zetaN_mem_orderRayClassField`, `isGalois_orderRayClassField_over_rat`, `galOrderRayOverRatEquivSemidirect` (Eq. `(semidirect)`) |
| `Papers/arxiv_2505_09163/CMPointsShimura.lean` | `signedFormPoint`, `quotCMDiscr`, Lemma 5.1 (`padic_limit_eq_of_congr_or_neg_congr`), Lemma 5.2 (`cm_stabilizer_eq_pair`) |
| `Papers/arxiv_2505_09163/FormPointBijection.lean` | Lemma 3.3 (`signedFormQuotEquivCMQuot`, `signedFormY1EquivCMY1`, `signedFormYEquivCMY`), covering/forgetful naturality, Remark 2.3 quotient surjections, CM discriminant partitions |
| `Papers/arxiv_2505_09163/FormIdealBridge.lean` | Proposition 2.1(i) (`formClassToOrderRayEquiv`, `formClassMulEquivOrderRay`, `formClassMulEquivGalOverQuad`) and level compatibility |
| `Papers/arxiv_2505_09163/RadicalTranscendental.lean` | Transcendental radical extensions `radFieldOverRat`, `radFieldOverQuad`, `radInftyFieldOverRat`, Kummer Galois coordinates, directed Galois inverse limit `galISupEquivProjLim`, existence of countable algebraically independent families in `ℂ` |
| `Papers/arxiv_2505_09163/FormClassGroups.lean` | Proposition 2.1(ii) (`formClassGammaEquivGalRadOverQuad`), Figure 1 (`diagram_prop21_commutes`), Corollary 2.2 (`signedFormClassY1MulEquivGalOverRat`, `signedFormClassYMulEquivGalRadOverRat`), Remark 2.3 level-transition surjections |
| `Papers/arxiv_2505_09163/InverseLimitGalois.lean` | Theorem A / Theorem 4.2 (`cmTildeH1MulEquivGalMaxAbelianRat`, `cmTildeHMulEquivGalRadInftyRat`, `cmTildeHQuotientEquivCMTildeH1`), Corollary 4.3 (`cm1PM_decomp`, `cmPM_decomp`, `cmPM_decomp_algebraicIndependent`), non-vacuity witnesses at `D = -7` |
| `Papers/arxiv_2505_09163/PadicGaloisGroup.lean` | Theorem 5.3 (`orderRayPadicRadField`, `sl2PadicPrincipal`, `padicCMEquiv`, `galOrderRayPadicRadEquiv`, `exists_cmShimuraYPM_repSet`), non-vacuity witness at `p = 3`, `D = -7` |

## Statement Index

| Paper Item | Lean Declaration(s) |
| :--- | :--- |
| Eq. `(IPG)` | `orderRayArtinEquiv` |
| Proposition 2.1(i) | `formClassToOrderRayEquiv`, `formClassMulEquivOrderRay`, `formClassMulEquivGalOverQuad` |
| Proposition 2.1(ii) & Figure 1 | `formClassGammaEquivGalRadOverQuad`, `diagram_prop21_commutes` |
| Eq. `(semidirect)` | `galOrderRayOverRatEquivSemidirect` |
| Corollary 2.2(i)–(ii) | `signedFormClassY1MulEquivGalOverRat`, `signedFormClassYMulEquivGalRadOverRat` |
| Remark 2.3 | `signedFormClassQuotMap_gamma1_surjective`, `signedFormClassQuotMap_gamma_surjective`, `signedFormClassGamma1LevelMap_surjective`, `signedFormClassGammaLevelMap_surjective` |
| Definitions 3.1, 3.2, 3.4 | `IsCMPoint`, `cmDiscr`, `IsPrimitiveMod`, `cmHalfPlane`, `cmShimuraY1PM`, `cmShimuraYPM`, `cmTildeH1PM`, `cmTildeHPM` |
| Lemma 3.3 | `signedFormQuotEquivCMQuot`, `signedFormY1EquivCMY1`, `signedFormYEquivCMY` |
| Lemma 4.1(i)–(iii) | `orderRayClassField_mono_level`, `orderRayClassField_anti_order`, `iSup_orderRayClassField_eq_maximalAbelian` |
| Theorem A / Theorem 4.2(i)–(ii) | `cmTildeH1MulEquivGalMaxAbelianRat`, `cmTildeHMulEquivGalRadInftyRat`, `cmTildeHQuotientEquivCMTildeH1` |
| Corollary 4.3 | `cm1PMEquivSigmaGal`, `cm1PM_decomp`, `cmPMEquivSigmaGal`, `cmPM_decomp`, `cmPM_decomp_algebraicIndependent` |
| Lemma 5.1 | `padic_limit_eq_of_congr_or_neg_congr` |
| Lemma 5.2 | `cm_stabilizer_eq_pair` |
| Theorem 5.3 | `padicCMEquiv`, `galOrderRayPadicRadEquiv`, `exists_cmShimuraYPM_repSet` |

## Formalization Notes

Source: Ho Yun Jung, Ja Kyung Koo, Dong Hwa Shin, *Inverse limits of CM points on certain Shimura
varieties* (`arXiv:2505.09163`, `CM-points_0514_.tex`).
