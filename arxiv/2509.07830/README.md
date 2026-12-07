# `arXiv:2509.07830v1`: An Extension of $F$-Spaces and Its Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. R. Aliabad and A. Taherifar,
*An extension of $F$-spaces and its applications*, `arXiv:2509.07830v1` (arXiv metadata
updated 2026-02-12, `v2`; staged source: `AN_EXTENSION_OF_F-SP.new.tex`).

## Source & Attribution

- **Title**: *An extension of $F$-spaces and its applications*
- **Author(s)**: A. R. Aliabad, A. Taherifar
- **Copyright**: Copyright © 2025 A. R. Aliabad, A. Taherifar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07830 (`arXiv:2509.07830v1`); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, and examples from
Sections 2–4 of `arXiv:2509.07830v1` are formalized inside `namespace Papers.arxiv_2509_07830`
and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry` placeholders and zero external axioms.

## Formalization Notes

All references below are to `AN_EXTENSION_OF_F-SP.new.tex`
(`arXiv:2509.07830v1`):

1. **Lemma 2.3(2) (Section 2.2, lines 279–286)**:
   - *Preprint statement*: For every reduced commutative ring $R$ and every subset
     $S \subseteq R$, $h_m(S) = \mathrm{int}_{\mathrm{Min}(R)} h_m(S)$.
   - *Counterexample and sharp repair*: Every finite intersection of basic closed sets $h_m(a)$ in
     $\mathrm{Min}(R)$ is open, so the identity holds for every finite subset $S \subseteq R$
     (`Papers.arxiv_2509_07830.hullMin_eq_interior_hullMin_of_finite`), which suffices for all
     downstream applications in the paper (Lemma 4.7 and Theorem 4.8). For infinite subsets
     $S \subseteq R$, $h_m(S)$ need not be open: `Papers.arxiv_2509_07830.exists_reduced_ring_subset_hullMin_ne_interior`
     constructs the reduced Boolean ring $R = \mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$ and the ideal
     $S \subseteq R$ of finitely supported sequences, showing $h_m(S) \ne \emptyset$ while
     $\mathrm{int}_{\mathrm{Min}(R)} h_m(S) = \emptyset$.

2. **Proposition 3.4 (Section 3, lines 315–317)**:
   - *Preprint statement*: A topological space $X$ is a $WCF$-space if and only if every pair
     of supports $\overline{\mathrm{Coz}(f)}$ and $\overline{\mathrm{Coz}(g)}$ with disjoint
     interiors are $Z^\circ(X)$-separated.
   - *Counterexample and sharp repair*: Two supports with disjoint interiors can share boundary
     points, preventing separation by disjoint $Z^\circ$-sets. In `WCFSpaces.lean`,
     `Papers.arxiv_2509_07830.exists_wcfs_supports_disjoint_interior_not_separated` proves that
     $\mathbb{R}$ is a $WCF$-space while the continuous tent functions supported on $[0, 1]$ and
     $[1, 2]$ have disjoint support interiors $(0, 1)$ and $(1, 2)$ yet intersect at $1$ and fail
     to be $Z^\circ(\mathbb{R})$-separated. Replacing supports by the *interiors* of supports
     $\mathrm{int}(\overline{\mathrm{Coz}(f)})$ and $\mathrm{int}(\overline{\mathrm{Coz}(g)})$
     gives the sharp characterization
     `Papers.arxiv_2509_07830.isWCFSpace_iff_interior_closure_cozero_separated`.

3. **Proposition 4.9 (Section 4, lines 732–741)**:
   - *Preprint statement*: For any commutative ring $R$, (1) $R$ is a $UPW$-ring, (2)
     $\mathrm{Ann}(a) + \mathrm{Ann}(b) = \mathrm{Ann}(ab)$ for all $a, b \in R$, and (3) $R$ is
     reduced and any two disjoint basic open subsets of $\mathrm{Spec}(R)$ have disjoint closures
     are equivalent.
   - *Counterexample and sharp repair*: In $R = \mathbb{Z}/4\mathbb{Z}$, $R$ is a $UPW$-ring that
     is not reduced ($2^2 = 0$) and satisfies
     $\mathrm{Ann}(2) + \mathrm{Ann}(2) = \{0, 2\} \ne \mathbb{Z}/4\mathbb{Z} = \mathrm{Ann}(2 \cdot 2)$
     (`Papers.arxiv_2509_07830.exists_isUPWRing_not_isReduced` in `Rings.lean`). In general,
     `(2) ↔ (3) ↔ (IsReduced R ∧ IsUPWRing R)` holds without reducedness
     (`isReduced_and_isUPWRing_tfae`, `annihilator_add_eq_annihilator_mul_iff_disjoint_basicOpen_disjoint_closure`),
     and under `[IsReduced R]` both `isUPWRing_iff_annihilator_mul` and
     `isUPWRing_iff_disjoint_basicOpen_disjoint_closure` hold, preserving all downstream
     consequences (Corollary 4.10 and Proposition 4.11(2)).

4. **Proposition 4.11(1) (Section 4, lines 759–769)**:
   - *Preprint statement*: Every $WSA$-ring with the strong annihilator condition ($s.a.c.$) is a
     $PW$-ring.
   - *Counterexample and sharp repair*: As indicated by the reducedness assumption in the
     preceding paragraph (line 758), reducedness is essential: in the trivial square-zero
     extension $R = \mathbb{Z} \ltimes \mathbb{Z}/2\mathbb{Z}$, $R$ is a commutative $WSA$-ring
     satisfying $s.a.c.$ that is not a $PW$-ring
     (`Papers.arxiv_2509_07830.exists_isWSARing_sac_not_isPWRing` in `Rings.lean`), whereas under
     `[IsReduced R]` every $WSA$-ring with $s.a.c.$ is a $PW$-ring
     (`Papers.arxiv_2509_07830.IsWSARing.isPWRing`).

5. **Standing hypotheses and natural generalities**:
   - *Example 3.12 (`DenseExtension Y`, lines 418–427)*: Under the paper's standing Tychonoff
     assumption, $Y$ is $T_1$. Isolating `[T1Space Y]` yields `t35Space_denseExtension` and
     `not_isWCFSpace_denseExtension`, while `exists_nonT1_denseExtension_isWCFSpace` (on an
     indiscrete two-point space) shows why `[T1Space Y]` cannot be dropped.
   - *Section 2.2 McCoy ring prose (line 243)*: The informal prose reads "is the zero ideal" for
     "is nonzero" (Property (A) of Huckaba); `IsMcCoyRing` implements the standard nonzero
     annihilator definition.
   - *Strengthened results*: Lemma 4.2(1) (`isWRing_iff_isWSARing_of_isFRing`) holds for every
     reduced commutative $f$-ring without needing the McCoy property; Proposition 4.11(3)
     (`IsINRing.isUWRing`, `IsINRing.isUPWRing`, `isUWRing_of_isBaer`, `isUPWRing_of_isBaer`)
     holds without requiring reducedness; and Proposition 4.14
     (`isCoNormalLattice_bzZZeroIdeal_iff_isPWRing`) holds for every reduced commutative $f$-ring
     without requiring bounded inversion.

## Module Map

- [`Defs.lean`](Papers/arxiv_2509_07830/Defs.lean): Topological separation classes (`IsZZeroSet`, `IsWEDSpace`, `IsWCFSpace`, `IsCozeroComplemented`, `IsQuasiFSpace`, `IsFPrimeSpace`), example carriers (`CardinalLindelof`, `DenseExtension`), and ring/lattice definitions (`annihilator`, `elemAnnihilator`, `IsSemiprimitive`, `IsMcCoyRing` aliasing `Ring.HasPropertyA`, `IsNRealRing`, `IsWRing`, `IsUWRing`, `IsPWRing`, `IsUPWRing`, `IsWSARing`, `IsINRing`, `HasBoundedInversion`, `boundedPart`, `IsCoNormalLattice`, `BZIdeal`, `BZZZeroIdeal`).
- [`TopBackground.lean`](Papers/arxiv_2509_07830/TopBackground.lean): Section 2.1 complete separation extension lemma, Lemma 2.1 (`isFSpace_iff_disjoint_cozero_completelySeparated`), and Lemma 2.2 (`isQuasiFSpace_iff_disjoint_zZeroSet_disjoint_closure`).
- [`AlgBackground.lean`](Papers/arxiv_2509_07830/AlgBackground.lean): Section 2.2 minimal-prime spectrum (Lemma 2.3(1), finite repair and counterexample for Lemma 2.3(2), Lemma 2.4), Lemma 4.5 product ideal projections/injections, and $f$-ring / bounded-subring / $BZ(R)$ / $BZ^\circ(R)$ lattice structures.
- [`WCFSpaces.lean`](Papers/arxiv_2509_07830/WCFSpaces.lean): Section 3 theory of $WCF$-spaces: Remark 3.3, Proposition 3.4 (counterexample and sharp repair), Example 3.5, Proposition 3.6, Theorem 3.13, Corollary 3.14, Proposition 3.15, and Proposition 3.16.
- [`Examples.lean`](Papers/arxiv_2509_07830/Examples.lean): Section 3 separating examples and characterizations: Examples 3.7–3.9 (`StoneCechRemainderNat`, `OnePointLindelof`, `OnePoint`).
- [`SingleNonIsolated.lean`](Papers/arxiv_2509_07830/SingleNonIsolated.lean): Section 3 spaces with a single non-isolated point: Example 3.10 (`CardinalLindelof`), Proposition 3.11, and Example 3.12 (`DenseExtension`).
- [`Rings.lean`](Papers/arxiv_2509_07830/Rings.lean): Section 4 ring characterizations: Lemma 4.2, Remark 4.3, Proposition 4.4, Proposition 4.6, Lemma 4.7, Theorem 4.8, Proposition 4.9 (counterexample and sharp reduced equivalences), Corollary 4.10, and Proposition 4.11 (counterexample and sharp reduced repair).
- [`FRLattices.lean`](Papers/arxiv_2509_07830/FRLattices.lean): Bounded subring transfer (Proposition 4.12), $C(X,\mathbb{R})$/$C^*(X,\mathbb{R})$ $PW$-ring characterization (Theorem 4.13), co-normality of $BZ^\circ(R)$ and $BZ(R)$ (Propositions 4.14–4.15 and Corollary 4.16), and separating ring examples (Example 4.17).
