# Formalization of *Categorical construction of Schemes* (`arXiv:2511.03433v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Categorical construction of Schemes*
- **Author(s)**: Arvid Siqveland
- **Copyright**: Copyright © 2025 Arvid Siqveland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03433 (`arXiv:2511.03433v1`); arXiv math.AG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Arvid Siqveland's preprint *Categorical construction of Schemes* (`arXiv:2511.03433v1`, submitted 2025-11-05; compiled LaTeX source in `S250.tex` with macro definitions in `defn.tex`). All definitions, theorems, counterexamples, and repairs are stated inside `namespace Papers.arxiv_2511_03433` on canonical `Mathlib` carriers (`TopCat.Presheaf`, `TopCat.Sheaf`, `ConcreteCategory`, `CategoryTheory.presheafToSheaf`, `TopCat.Presheaf.stalk`, `TopCat.Sheaf.pushforward`, `PrimeSpectrum`, `Localization.AtPrime`, `Localization.Away`, `AlgebraicGeometry.Spec`, `SheafedSpace`, `LocallyRingedSpace`, and `AlgebraicGeometry.Scheme`) and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Five statements in the compiled preprint require mathematical repair or sharpening to hold in full generality; each discrepancy is paired with a compiling counterexample and a verified positive repair in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [PresheafSheafification.lean](Papers/arxiv_2511_03433/PresheafSheafification.lean) | Corepresentable concrete categories, Definition 1, Lemma 1, Definition 2, Definition 3, Lemma 2, and strict-subopen inverse-limit counterexamples/repair |
| [GlobalFractionPresheaf.lean](Papers/arxiv_2511_03433/GlobalFractionPresheaf.lean) | Zariski topology, $\tilde{O}_X$, global fraction presheaf $O_X$, single-fraction form, $O_X(D(f)) \simeq A_f$, $(O_X)_{\mathfrak{p}} \simeq A_{\mathfrak{p}}$, and Lemma 3 counterexample, exact characterization, and sufficient condition |
| [RegularFunctionsSheaf.lean](Papers/arxiv_2511_03433/RegularFunctionsSheaf.lean) | Definition 4 ($\mathcal{O}_X$), $\mathcal{O}_X \cong \mathcal{O}_{\mathrm{Spec}\,A}^{\mathrm{std}}$, Proposition 1, Corollary 1, and sheafification isomorphism $\mathcal{O}_X \cong O_X$ |
| [AffineMorphism.lean](Papers/arxiv_2511_03433/AffineMorphism.lean) | Pushforward sheaf, `categoricalSpecObj A ≅ Spec A`, continuity and closed preimages of `Spec(φ)`, Lemma 4 sheaf comorphism, and counterexamples |
| [SchemeCategory.lean](Papers/arxiv_2511_03433/SchemeCategory.lean) | Definition 5 (`CategoricalScheme`), Definition 6 (`IsAffineLocalRingedHom` and bare-map counterexample), categorical equivalence with `AlgebraicGeometry.Scheme`, and punctured affine plane $\mathbb{A}^2_{\mathbb{Q}} \setminus \{0\}$ |

## Source-to-Lean Correspondence

| Compiled Source Item (`S250.tex`) | Lean Declaration(s) | Status / Notes |
| :--- | :--- | :--- |
| Abstract (`L29–30`): categorical schemes equivalent to Hartshorne's schemes | `categoricalSchemeEquivalence` (`SchemeCategory.lean`) | Proved equivalence `CategoricalScheme.{u} ≌ AlgebraicGeometry.Scheme.{u}` using repaired Definition 6 |
| Sec. 2 concrete categories & corepresenting objects (`L49`) | `grpCatCorepresentableBy`, `grpCatFreeGroupCorepresentableBy`, `addCommGrpCatCorepresentableBy`, `ringCatCorepresentableBy`, `ringCatPolynomialCorepresentableBy`, `commRingCatCorepresentableBy`, `commRingCatMvPolynomialCorepresentableBy` (`PresheafSheafification.lean`) | Corepresentability of `forget` on `GrpCat`, `AddCommGrpCat`, `RingCat`, `CommRingCat` |
| Sec. 2 Def. 1 (`L54–59`): sheaf condition via maps from `P` | `IsCorepresentedSeparated`, `IsCorepresentedGluing`, `IsCorepresentedSheaf`, `IsAbelianCorepresentedSheaf`, `isCorepresentedSheaf_iff_isSheaf`, `isAbelianCorepresentedSheaf_iff_isSheaf` (`PresheafSheafification.lean`) | Equivalent to `TopCat.Presheaf.IsSheaf` |
| Sec. 2 Lemma 1 (`L61–70`): associated sheaf & universal property | `associatedSheaf`, `toAssociatedSheaf`, `associatedSheafLift`, `associatedSheaf_universal`; `strictSubopenLimit_not_iso_constantSheaf`, `not_isSheaf_strictSubopenLimitPresheaf_constantSheaf`, `strictSubopenLimit_isIso_of_iSup_eq` (`PresheafSheafification.lean`) | Statement proved via `CategoryTheory.presheafToSheaf`; proof formula $\varprojlim_{V \subsetneq U} F(V)$ corrected in [Formalization Notes](#formalization-notes) |
| Sec. 2 Def. 2 (`L73–74`): sheaf associated to `F` | `associatedSheaf` (`PresheafSheafification.lean`) | Faithful on canonical sheafification |
| Sec. 2 Def. 3 (`L76–77`): stalk $F_x = \varinjlim_{x \in U} F(U)$ | `TopCat.Presheaf.stalk`, `stalk_universal` (`PresheafSheafification.lean`) | Faithful colimit characterization |
| Sec. 2 Lemma 2 (`L79–83`): $\mathcal{F}_x \simeq F_x$ | `associatedSheafStalkIso`, `toAssociatedSheaf_stalk_isIso` (`PresheafSheafification.lean`) | Canonical isomorphism on stalks |
| Sec. 3 Zariski setup, $\tilde{O}_X$, $O_X$ (`L87–93`) | `ambientProductSheaf`, `diagLocalizationMap`, `globalFractionSubring`, `mem_globalFractionSubring_iff`, `globalFractionPresheaf` (`GlobalFractionPresheaf.lean`) | Faithful construction on `PrimeSpectrum.Top A` |
| Sec. 3 Lemma 3 (`L94–98`): $O_X$ is a sheaf ($\mathcal{O}_X = O_X$) | `not_isSheaf_globalFractionPresheaf_eventuallyConstZMod2`, `isSheaf_globalFractionPresheaf_iff_isIso`, `isSheaf_globalFractionPresheaf_iff_exists_const`, `isSheaf_globalFractionPresheaf_of_isPrincipalIdealRing`, `exists_non_isPrincipalIdealRing_isSheaf_globalFractionPresheaf` (`GlobalFractionPresheaf.lean`); `isIso_toRegularFunctions_iff_isSheaf`, `regularFunctionsSheafIsoGlobalFractionOfIsSheaf`, `regularFunctionsSheafIsoGlobalFractionOfIsPrincipalIdealRing` (`RegularFunctionsSheaf.lean`) | Counterexample on `EventuallyConstZMod2`; exact `↔` characterizations, `[IsPrincipalIdealRing A]` sufficient condition, and non-PIR witness ([Formalization Notes](#formalization-notes)) |
| Sec. 3 Def. 4 (`L104–105`) & remark (`L100`): sheaf $\mathcal{O}_X$ of regular functions & map to $\tilde{O}_X$ | `regularFunctionsSheaf`, `regularFunctionsToAmbient`, `regularFunctionsSheafIsoStructureSheaf` (`RegularFunctionsSheaf.lean`) | Defined as sheafification of $O_X$; canonically isomorphic to `AlgebraicGeometry.Spec.structureSheaf A` |
| Sec. 3 Prop. 1 (`L107–120`): (1) $\mathcal{O}_{X,\mathfrak{p}} \simeq A_{\mathfrak{p}}$, (2) $\mathcal{O}_X(D(f)) \simeq A_f$ | `regularFunctionsStalkIso`, `regularFunctionsBasicOpenIso`, `regularFunctionsTopIso`, `proposition_one_regularFunctions` (`RegularFunctionsSheaf.lean`); `globalFractionBasicOpenIso`, `globalFractionStalkIso` (`GlobalFractionPresheaf.lean`) | Formalizes both the annihilator/radical proof on $O_X(D(f))$ and the sheafified identifications |
| Sec. 3 Cor. 1 (`L124–128`): $\mathcal{O}_X(U) \simeq \varprojlim_{D(f) \subseteq U} A_f$ | `BasicOpenSub`, `basicOpenAwayDiagram`, `regularFunctionsSectionsIsoLimitAway` (`RegularFunctionsSheaf.lean`) | Proved via unique gluing on the basic-open cover of `U` |
| Sec. 3 Def. 5 (`L130–131`): schemes $(X, \mathcal{O}_X)$ | `CategoricalScheme`, `categoricalSpec`, `exists_affine_openCover`, `ofAffineOpenCover`, `isLocalRing_stalk`, `toScheme`, `puncturedAffinePlane`, `puncturedAffinePlane_not_iso_categoricalSpec` (`SchemeCategory.lean`) | Verified non-vacuous with a concrete non-affine witness $\mathbb{A}^2_{\mathbb{Q}} \setminus \{0\}$ |
| Sec. 3 pushforward remark (`L133`) | `pushforwardSheaf`, `isSheaf_pushforward` (`AffineMorphism.lean`) | Note: source denotes direct image $U \mapsto \mathcal{F}(f^{-1}(U))$ by $f^*$; standard notation is $f_*$ |
| Sec. 3 Lemma 4 (`L135–140`): continuity & sheaf comorphism for $\phi : A \to B$ | `specComapTop`, `specComap_continuous`, `specComap_preimage_zeroLocus`, `regularFunctionsComap`, `categoricalSpecMap`, `categoricalSpecFunctorIsoSpec`, `specComap_preimage_zeroLocus_ne_comap`, `not_exists_reversed_sheaf_hom_real_to_complex` (`AffineMorphism.lean`) | Repaired preimage $V(\phi(\mathfrak{a})B)$ and contravariant comorphism $\mathcal{O}_{\mathrm{Spec}\,A} \to f_* \mathcal{O}_{\mathrm{Spec}\,B}$ ([Formalization Notes](#formalization-notes)) |
| Sec. 3 Def. 6 (`L142–143`): morphisms of schemes | `IsAffineLocalRingedHom`, `isAffineLocalRingedHom_iff_isLocalHom_stalkMap`, `CategoricalScheme.Hom`, `instCategoryCategoricalScheme`, `bareSchemeHom_specComplex_subsingleton`, `exists_two_distinct_scheme_hom_specComplex_same_base`, `not_equiv_bareSchemeHom_schemeHom` (`SchemeCategory.lean`) | Literal bare-map definition disproved on $\mathrm{Spec}\,\mathbb{C}$; repaired via `SheafedSpace` restriction charts ([Formalization Notes](#formalization-notes)) |

## Notation Convention

In `S250.tex` (line 133 and Lemma 4, lines 135–140), the direct-image (pushforward) sheaf $U \mapsto \mathcal{F}_X(f^{-1}(U))$ along a continuous map $f : X \to Y$ is written $f^* \mathcal{F}_X$ rather than the standard $f_* \mathcal{F}_X$. The formalization treats this as a harmless notational choice and models the direct-image sheaf cleanly via `pushforwardSheaf` (`TopCat.Sheaf.pushforward`).

## Formalization Notes

This document records the compiled mathematical discrepancies encountered in Arvid Siqveland, *Categorical construction of Schemes* (`arXiv:2511.03433v1`, submitted 2025-11-05; compiled source `S250.tex`), together with Lean 4 counterexamples satisfying all standing assumptions of the paper and the repaired definitions and theorems used in the formalization. All counterexamples and positive repairs are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Strict-Subopen Inverse Limit in the Proof of Lemma 1 (`S250.tex:64-70`)

- **Source location**: Section 2, proof of Lemma 1, lines 64–70 (`S250.tex`).
- **Source statement**: The proof proposes constructing the associated sheaf $\mathcal{F}$ of a presheaf $F$ on $X$ by $\mathcal{F}(U) = \varprojlim_{V \subsetneq U} F(V)$, taking the projective limit over open subsets $V$ strictly contained in $U$.
- **Counterexamples (`PresheafSheafification.lean`)**:
  - `strictSubopenLimit_not_iso_constantSheaf`, `strictSubopenLimitPresheaf_not_iso_constantSheaf`, and `not_isSheaf_strictSubopenLimitPresheaf_constantSheaf`.
  - Take the discrete two-point topological space $X = \mathrm{ULift}\,\mathrm{Bool}$, the open singleton $U = \{\mathrm{true}\}$, and the constant sheaf $F = \underline{\mathbb{Z}}$ of abelian groups on $X$ (so $F$ is already a sheaf). The only open subset $V \subsetneq U$ is $V = \emptyset$, making $\varprojlim_{V \subsetneq U} F(V) \cong F(\emptyset) = 0$ terminal (`Subsingleton`), whereas $F(U) \cong \mathbb{Z}$ is `Nontrivial`. Thus the canonical map $F(U) \to \varprojlim_{V \subsetneq U} F(V)$ is not an isomorphism, the strict-subopen limit presheaf is not isomorphic to $F$, and it fails sheaf separation on the open cover $\{\mathrm{true}\}, \{\mathrm{false}\}$ of $X$.
- **Repair**:
  - `associatedSheaf` defines sheafification via `CategoryTheory.presheafToSheaf`, satisfying the universal property `associatedSheaf_universal` of Lemma 1 and the stalk isomorphism `associatedSheafStalkIso` of Lemma 2 unconditionally.
  - `strictSubopenLimit_isIso_of_iSup_eq` gives a sufficient condition under which the strict-subopen limit formula recovers $F(U)$: whenever $F$ is a sheaf and $U = \bigcup_{V \subsetneq U} V$ is covered by its strictly contained open subsets.

---

### 2. Sheaf Condition for the Global Fraction Presheaf $O_X$ (`S250.tex:94-98`)

- **Source location**: Section 3, Lemma 3, lines 94–98 (`S250.tex`).
- **Source statement**: For an arbitrary commutative ring $A$, the presheaf $O_X(U) \subseteq \prod_{\mathfrak{p} \in U} A_{\mathfrak{p}}$ generated by $\rho(A)$ and inverses $\rho(a)^{-1}$ of diagonally invertible elements is claimed to be a sheaf (so $\mathcal{O}_X = O_X$) on the grounds that every element of $O_X(U)$ has the form $(\rho(a)\cdot\rho(f)^{-1})_{\mathfrak{p} \in U}$.
- **Counterexample (`GlobalFractionPresheaf.lean`)**:
  - `not_isSheaf_globalFractionPresheaf_eventuallyConstZMod2`.
  - While the single-fraction characterization on any fixed open $U$ holds unconditionally (`mem_globalFractionSubring_iff`), on the commutative ring $A = \mathrm{EventuallyConstZMod2}$ of eventually constant sequences $\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$, the disjoint basic opens $V_n = D(e_n)$ (where $e_n$ is the $n$-th basis idempotent) carry a compatible family of alternating constant sections ($0$ for even $n$ and $1$ for odd $n$). Any glued global fraction $s = \rho(a)\rho(f)^{-1}$ on $U = \bigcup_n V_n$ would force $f = 1$ (since $f$ avoids every point prime $\mathfrak{p}_n = \ker(\mathrm{ev}_n)$) and $a_n = c_n$ for all $n$, contradicting eventual constancy of $a \in A$.
- **Characterization & Repair**:
  - Exactly, $O_X$ is a sheaf if and only if the canonical comparison morphism `globalFractionToStructurePresheaf A` is an isomorphism (`isSheaf_globalFractionPresheaf_iff_isIso`), equivalently the sheafification map `toRegularFunctions A : O_X → 𝒪_X` is an isomorphism (`isIso_toRegularFunctions_iff_isSheaf`, giving `regularFunctionsSheafIsoGlobalFractionOfIsSheaf`), and equivalently every regular section on every open $U \subseteq \mathrm{Spec}\,A$ is represented by a single global fraction `StructureSheaf.const a f U hu` with $U \subseteq D(f)$ (`isSheaf_globalFractionPresheaf_iff_exists_const`).
  - In particular, this holds whenever every Zariski open set of $\mathrm{Spec}\,A$ equals a single basic open $D(g)$ (`isSheaf_globalFractionPresheaf_of_forall_basicOpen`), which includes every principal ideal ring (`isSheaf_globalFractionPresheaf_of_isPrincipalIdealRing`, giving $\mathcal{O}_X \cong O_X$ via `regularFunctionsSheafIsoGlobalFractionOfIsPrincipalIdealRing`) as well as non-PIR 0-dimensional local rings such as `TrivSqZeroExt ℚ (Fin 2 → ℚ)` (`exists_non_isPrincipalIdealRing_isSheaf_globalFractionPresheaf`).
  - For an arbitrary commutative ring $A$, defining $\mathcal{O}_X$ (`regularFunctionsSheaf A`) as the sheafification `associatedSheaf (globalFractionPresheaf A)` yields a sheaf canonically isomorphic to `AlgebraicGeometry.Spec.structureSheaf A` (`regularFunctionsSheafIsoStructureSheaf`), since `globalFractionToStructurePresheaf` is an isomorphism on all basic opens and stalks.

---

### 3. Preimage of Zariski Closed Sets under $\mathrm{Spec}(\phi)$ (`S250.tex:138`)

- **Source location**: Section 3, proof of Lemma 4, line 138 (`S250.tex`).
- **Source statement**: For a ring homomorphism $\phi : A \to B$ and induced map $f : \mathrm{Spec}\,B \to \mathrm{Spec}\,A$, $\mathfrak{p} \mapsto \phi^{-1}(\mathfrak{p})$, the proof writes $f^{-1}(V(\mathfrak{a})) = V(\phi^{-1}(\mathfrak{a}))$ for an ideal $\mathfrak{a} \subseteq A$. (Note also that $\phi^{-1}(\mathfrak{a})$ is an ideal of $A$, whereas a Zariski closed subset of $\mathrm{Spec}\,B$ is cut out by an ideal of $B$.)
- **Counterexample (`AffineMorphism.lean`)**:
  - `specComap_preimage_zeroLocus_ne_comap`.
  - Take $\phi : \mathbb{Q}[X] \to \mathbb{Q}[X]$ defined by $X \mapsto X^2$ and $\mathfrak{a} = \ker(\mathrm{ev}_1)$. The prime ideal $\mathfrak{q} = \ker(\mathrm{ev}_{-1})$ satisfies $\phi^{-1}(\mathfrak{q}) = \mathfrak{a}$, so $\mathfrak{q} \in f^{-1}(V(\mathfrak{a}))$. However, $X - 1 \in \phi^{-1}(\mathfrak{a})$ (since $\phi(X - 1) = X^2 - 1 \in \ker(\mathrm{ev}_1)$) while $\mathrm{ev}_{-1}(X - 1) = -2 \neq 0$, so $\mathfrak{q} \notin V(\phi^{-1}(\mathfrak{a}))$.
- **Repair**:
  - `specComap_preimage_zeroLocus` proves $f^{-1}(V(\mathfrak{a})) = V(\phi(\mathfrak{a})B)$ (`PrimeSpectrum.zeroLocus ((Ideal.map φ 𝔞 : Ideal B) : Set B)`), establishing continuity (`specComap_continuous`).

---

### 4. Direction of the Induced Sheaf Morphism in Lemma 4 (`S250.tex:135-140`)

- **Source location**: Section 3, Lemma 4 and its proof, lines 135–140 (`S250.tex`).
- **Source statement**: A ring homomorphism $\phi : A \to B$ is claimed to induce a sheaf morphism $\phi^* : f_* \mathcal{O}_{\mathrm{Spec}\,B} \to \mathcal{O}_{\mathrm{Spec}\,A}$ on $\mathrm{Spec}\,A$ (written $f^* \mathcal{O}_{\mathrm{Spec}\,B} \to \mathcal{O}_{\mathrm{Spec}\,A}$ in the source notation), defined pointwise by sending the component at $\phi^{-1}(\mathfrak{p})$ to the component at $\mathfrak{p}$.
- **Counterexample (`AffineMorphism.lean`)**:
  - `not_exists_reversed_sheaf_hom_real_to_complex`.
  - Let $\phi : \mathbb{R} \hookrightarrow \mathbb{C}$ be the canonical inclusion and $f = \mathrm{Spec}(\phi) : \mathrm{Spec}\,\mathbb{C} \to \mathrm{Spec}\,\mathbb{R}$. Any sheaf morphism $f_* \mathcal{O}_{\mathrm{Spec}\,\mathbb{C}} \to \mathcal{O}_{\mathrm{Spec}\,\mathbb{R}}$ would induce on global sections a ring homomorphism $\mathbb{C} \to \mathbb{R}$ (using `regularFunctionsTopIso`), sending $i$ to a real number whose square equals $-1$, which is impossible in $\mathbb{R}$.
- **Repair**:
  - $\phi : A \to B$ induces the contravariant sheaf comorphism $\phi^\sharp : \mathcal{O}_{\mathrm{Spec}\,A} \to f_* \mathcal{O}_{\mathrm{Spec}\,B}$ (`regularFunctionsComap φ`), obtained via `associatedSheafLift` from the presheaf morphism `globalFractionComap φ`. Together with `specComapTop φ`, this forms `categoricalSpecMap φ`, which matches `AlgebraicGeometry.Spec.sheafedSpaceMap` (`categoricalSpecMap_naturality`) and induces local ring homomorphisms on all stalks (`isLocalHom_categoricalSpecMap_stalkMap`).

---

### 5. Missing Sheaf Comorphism in Definition 6 (`S250.tex:142-143`)

- **Source location**: Section 3, Definition 6, lines 142–143 (`S250.tex`), in conjunction with the Abstract (`S250.tex:29-30`).
- **Source statement**: Literally read, Definition 6 defines a morphism of schemes $(X, \mathcal{O}_X) \to (Y, \mathcal{O}_Y)$ solely as a continuous map $f : X \to Y$ whose restrictions to affine open subschemes $U \cong \mathrm{Spec}\,B \subseteq X$ mapped into $V \cong \mathrm{Spec}\,A \subseteq Y$ coincide with maps induced by ring homomorphisms $\phi : A \to B$, omitting the accompanying sheaf comorphism $f^\sharp : \mathcal{O}_Y \to f_* \mathcal{O}_X$.
- **Counterexample (`SchemeCategory.lean`)**:
  - `bareSchemeHom_specComplex_subsingleton`, `exists_two_distinct_scheme_hom_specComplex_same_base`, and `not_equiv_bareSchemeHom_schemeHom`.
  - Because `PrimeSpectrum ℂ` is a singleton, the bare continuous-map condition (`BareSchemeHom`) admits at most one endomorphism of $\mathrm{Spec}\,\mathbb{C}$. By contrast, `AlgebraicGeometry.Spec (CommRingCat.of ℂ)` has at least two distinct endomorphisms—the identity and $\mathrm{Spec}(\overline{\cdot})$ induced by complex conjugation—with identical underlying continuous maps. Hence no equivalence can hold between `BareSchemeHom` and `AlgebraicGeometry.Scheme` on $\mathrm{Spec}\,\mathbb{C}$.
- **Repair**:
  - Repaired Definition 6 (`CategoricalScheme.Hom` with condition `IsAffineLocalRingedHom`) requires a `SheafedSpace CommRingCat` morphism $f : X \to Y$ (carrying both $f_{\mathrm{base}}$ and $f^\sharp$) whose restrictions to every pair of affine charts $U \cong \mathrm{Spec}\,B$ and $V \cong \mathrm{Spec}\,A$ with $U \subseteq f^{-1}(V)$ match `categoricalSpecMap φ` for some $\phi : A \to B$.
  - `isAffineLocalRingedHom_iff_isLocalHom_stalkMap` proves that `IsAffineLocalRingedHom` is equivalent to stalkwise local ring homomorphisms, yielding the equivalence of categories `categoricalSchemeEquivalence : CategoricalScheme.{u} ≌ AlgebraicGeometry.Scheme.{u}` (`Abstract`, `S250.tex:29-30`).
