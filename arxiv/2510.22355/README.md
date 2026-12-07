# Lower Separation Axioms for $X$-Top Lattices (`arXiv:2510.22355v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*,
`arXiv:2510.22355v1` (2025-10-25).

## Source & Attribution

- **Title**: *Lower Separation Axioms for X-top Lattices*
- **Author(s)**: J. Abuhlail, A. Alfaraj
- **Copyright**: Copyright © 2025 J. Abuhlail, A. Alfaraj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.22355 (`arXiv:2510.22355v1`); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, corollary, construction, diagram, and counterexample
in Sections 1–3 of `arXiv:2510.22355v1` is formalized and proved unconditionally under standard Lean
axioms, with no external `megatheorem` axioms and no unproved conjecture hypotheses. Four
localized statement adjustments relative to the preprint (one-point irreducible spaces vs.
anti-$T_2$, infinite-rank valuation rings without a smallest nonzero prime, zero divisors at $i = 0$
in $B(n, i)$, and composite prime powers $n - i$ in $\mathrm{Spec}(B(n, i)) \setminus \{0\}$) are
documented with concrete counterexamples and sharp repaired characterizations under
`## Formalization Notes` below.

## Formalization Notes

1. **Anti-$T_2$ vs. Irreducible One-Point Spaces (Section 1, Remark 1.8, `AA1Paper25October2025.tex:622-628`, `arXiv:2510.22355v1`)**:
   Remark 1.8 defines a topological space $X$ to be *anti-$T_2$* (*anti-Hausdorff*) when
   $|X| \ge 2$ and no two distinct points of $X$ can be separated by disjoint open sets, and states
   that $X$ is anti-$T_2$ if and only if $X$ is irreducible (hyperconnected). A one-point space
   $X = \{\star\}$ (`PUnit`) is irreducible (`IrreducibleSpace PUnit`), whereas $|X| = 1 < 2$ fails
   the cardinality clause in `AntiT2Space`
   (`Papers.arxiv_2510_22355.irreducibleSpace_and_not_antiT2Space_punit` in
   `Papers/arxiv-2510.22355/T1Separation.lean`). The sharp unconditional equivalence
   `TopologicalSpace.antiT2Space_iff_nontrivial_and_irreducibleSpace` in
   `PaperLib/Topology/Separation/QuarterSeparation.lean` proves
   `AntiT2Space X ↔ Nontrivial X ∧ IrreducibleSpace X` (and
   `TopologicalSpace.antiT2Space_iff_irreducibleSpace` under `[Nontrivial X]`).

2. **Infinite-Rank Valuation Rings and the $ES$-Property (Section 3, Example 3.13, `AA1Paper25October2025.tex:1922-1931`, `arXiv:2510.22355v1`)**:
   Example 3.13 states for an arbitrary valuation ring $D$ that $\mathrm{Min}(D) = \{0\}$ and
   $\bigcap_{P \in \mathrm{Spec}(D) \setminus \{0\}} P \nsubseteqq 0$, concluding that every
   valuation ring $D$ is an $ES$-ring and hence that $\mathrm{Spec}(D)$ is $T_{\frac{1}{2}}$ if
   and only if $K.\dim(D) \le 1$. When a valuation ring $D$ has a strictly descending chain of
   nonzero prime ideals intersecting to $\{0\}$, it lacks a smallest nonzero prime ideal and has
   $\bigcap_{P \in \mathrm{Spec}(D) \setminus \{0\}} P = \{0\}$ with
   $\{0\} \in \mathrm{Min}(D) \setminus \mathrm{Max}(D)$. In
   `Papers/arxiv-2510.22355/Examples/ValuationRings.lean`,
   `Papers.arxiv_2510_22355.InfRankNonESValuationRing` (the valuation ring of
   `HahnSeries.valuation (Colex (ℕ →₀ ℤ)) ℚ`) is proved to satisfy `ValuationRing`,
   `minimalPrimes = {⊥}`, `sInf (Ideal.primeSet _ \ {⊥}) = ⊥`, and `¬ IsESSemiring`
   (`Papers.arxiv_2510_22355.infRankNonESValuationRing_counterexample`). The sharp equivalence
   `Papers.arxiv_2510_22355.valuationRing_isESSemiring_iff` proves `IsESSemiring D` if and only if
   `IsField D` or $D$ has a smallest nonzero prime ideal (covering all valuation rings of finite
   Krull dimension `ringKrullDim D ≠ ⊤` via
   `Papers.arxiv_2510_22355.valuationRing_isESSemiring_of_ringKrullDim_ne_top`), giving
   `Papers.arxiv_2510_22355.valuationRing_tHalfSpace_primeSpectrum_iff_of_ringKrullDim_ne_top`;
   `Papers.arxiv_2510_22355.RankTwoValuationRing` (`ringKrullDim = 2`) witnesses `IsESSemiring`
   with `¬ THalfSpace` (`Papers.arxiv_2510_22355.rankTwoValuationRing_valuationRing_dim_two_isES_not_tHalf`).

3. **Zero Divisors and Zero Residue at $i = 0$ in $B(n, i)$ (Section 3, Example 3.26, `AA1Paper25October2025.tex:2331-2350`, `arXiv:2510.22355v1`)**:
   In the definition of $B(n, i)$ on $\{0, 1, \dots, n - 1\}$ ($n \ge 2$, $0 \le i \le n - 1$),
   lines 2336–2341 describe the modular reduction representative $u$ (resp. $v$) with
   $i \le u \le n - 1$ as positive, and line 2348 refers to $B(n, i)$ in general as a semidomain.
   At $i = 0$, $B(n, 0) \cong \mathbb{Z}_n$ has representative $0$ when $n \mid x + y$ or $n \mid xy$,
   and contains nonzero zero-divisors whenever $n$ is composite; specifically,
   `Papers.arxiv_2510_22355.AlarconAnderson.not_noZeroDivisors_four_zero` in
   `Papers/arxiv-2510.22355/Examples/AlarconAndersonDefs.lean` proves
   `¬ NoZeroDivisors (AlarconAnderson 4 0)`. The formalization uses `0 ≤ u` (`AlarconAnderson.reduceB`),
   proves `AlarconAnderson.ringEquivZMod` (`B(n, 0) ≃+* ZMod n` for $n \ge 2$), and proves
   `AlarconAnderson.instNoZeroDivisors` (`NoZeroDivisors (AlarconAnderson n i)`) for all
   $1 \le i < n$.

4. **Prime-Power vs. Prime Dichotomy for $\mathrm{Spec}(B(n, i)) \setminus \{0\}$ (Section 3, Example 3.29, `AA1Paper25October2025.tex:2405-2419`, `arXiv:2510.22355v1`)**:
   For $n \ge 4$, $2 \le i \le n - 2$, and $Y := \mathrm{Spec}(B(n, i)) \setminus \{0\}$, Example 3.29
   identifies $Y$ with $\mathcal{T}_{\omega(n - i)}$ and states that if $n - i$ is prime then
   $\omega(n - i) = 1$ so $Y$ is $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$, whereas if $n - i$
   is not prime then $\omega(n - i) \ge 2$ so $Y$ is $T_{\frac{3}{4}}$ and not $T_1$. For
   $k = n - i \ge 2$, $\omega(k) = 1$ holds if and only if $k$ is a prime power (`IsPrimePow k`).
   At $(n, i) = (6, 2)$, $n - i = 4 = 2^2$ is not prime yet $\omega(4) = 1$, $|Y| = 2$, and $Y$ is
   $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$
   (`Papers.arxiv_2510_22355.AlarconAnderson.counterexample_six_two` in
   `Papers/arxiv-2510.22355/Examples/AlarconAndersonSpectra.lean` and
   `Papers.arxiv_2510_22355.AlarconAnderson.counterexample_six_two_topological` in
   `Papers/arxiv-2510.22355/QuarterApplications.lean`). The exact dichotomy
   `Papers.arxiv_2510_22355.two_le_cardDistinctFactors_iff_not_isPrimePow` yields
   `AlarconAnderson.tHalfSpace_primeSet_sdiff_bot_of_isPrimePow` (with prime specialization
   `AlarconAnderson.tHalfSpace_primeSet_sdiff_bot_of_prime`) and
   `AlarconAnderson.tThreeQuarter_primeSet_sdiff_bot_of_not_isPrimePow`.

## Module Map

### Shared `PaperLib` Foundations

- `PaperLib/Order/CompleteLattice/XTop.lean`: complete-lattice irreducibility (`IsIrredIn`,
  `IsCompletelyIrredIn`, `IsStronglyIrredIn`, `IsCompletelyStronglyIrredIn`), extremal subsets
  (`minElems`, `maxElems`, `absMinElems`, `barelyMaxElems`, `IsAMin`, `IsBMax`, `IsPAMin`,
  `IsPBMax`, `HasMaxProperty`, `HasCompleteMaxProperty`), atomicity/coatomicity, Abuhlail–Lomp
  $X$-top lattices (`Order.IsXTop`, `Order.XTop`), Theorem 1.2, subspace inheritance
  Corollary 1.3, Noetherian $X$-radical correspondence Lemma 2.31(1)–(2), and bridges to
  `PrimeSpectrum R` and `MaximalSpectrum R` over commutative semirings.
- `PaperLib/RingTheory/Artinian/PiRegular.lean`: additive/multiplicative idempotence, subtractive
  ideals ($k$-ideals) and semirings, $\pi$-regular and strongly $\pi$-regular semirings, Azumaya's
  equivalence over commutative rings, and equivalence of $\pi$-regularity, Krull dimension $\le 0$,
  and von Neumann regularity modulo the nilradical over commutative rings.
- `PaperLib/Topology/Separation/QuarterSeparation.lean`: kernel, isolated, regular-open, and
  closed point sets; $T_{1\frac{1}{2}}$ (compact subsets are closed), anti-$T_2$, quasi-Hausdorff,
  inductively zero-dimensional, and Stone spaces; quarter separation axioms $T_{\frac{1}{4}}$,
  $T_{\frac{1}{2}}$, $T_{\frac{3}{4}}$, and Aull–Thron $T_F$ spaces; finite $T_0$ spectrality;
  and zero-dimensional separation equivalences.

### Paper Modules (`namespace Papers.arxiv_2510_22355`, exported via `Papers/arxiv-2510.22355.lean`)

1. `Papers/arxiv-2510.22355/T1Separation.lean`: bounded distributive lattice idempotent semirings,
   anti-$T_2$ one-point sharpness, excluded points (`excludedInf`, `IsExcluded`, `excludedPoints`),
   Lemma 2.2, Proposition 2.7, and the ten-way Stone–spectral–$\pi$-regular characterization
   Proposition 2.13.
2. `Papers/arxiv-2510.22355/DiscreteXTop.lean`: isolated-point characterization Proposition 2.14,
   seven-way discreteness Theorem 2.15, irredundant meets, Corollaries 2.16–2.17, Remark 2.18, and
   spectral Noetherian finiteness Lemma 2.31(3).
3. `Papers/arxiv-2510.22355/SemiringSpectra.lean`: `MinimalSpectrum`, `MaximalSpectrum` and
   `PrimeSpectrum` bridges, extremal semiring classes (`IsFMaxSemiring`, `IsBMaxSemiring`,
   `IsPBMaxSemiring`, `IsAMinSemiring`, `IsFMinSemiring`, `IsPAMinSemiring`), Corollaries 2.21,
   2.25, 2.28, and 2.32, eleven-way discrete spectrum Theorem 2.27, and ten-way Artinian
   characterization Theorem 2.33.
4. `Papers/arxiv-2510.22355/QuarterSeparation.lean`: $T_{\frac{1}{4}}$ and $T_F$ characterizations
   Theorem 3.4 and Corollary 3.5, $\mathbb{Z}$ and $\mathbb{N}$ ($\mathbb{W}$) spectrum and
   subspace Examples 3.6 and 3.7, $ES$-sets and $ES$-semirings (`IsES`, `IsESSemiring`), and
   $T_{\frac{1}{2}}$ characterizations Theorem 3.9 and Corollaries 3.11–3.12.
5. `Papers/arxiv-2510.22355/PosetForests.lean`: poset trees $\mathcal{T}_n$, dual trees
   $\mathcal{V}_n$, order components, finite $(\mathcal{T}, \mathcal{V})$-forests Example 3.16,
   regular-open point characterization Proposition 3.17, and $T_{\frac{3}{4}}$ theorems
   Theorem 3.18 and Theorem 3.19.
6. `Papers/arxiv-2510.22355/QuarterApplications.lean`: two-element $X$-top lattices Example 3.23,
   finite prime trees and dual trees in $\mathrm{Spec}(\mathbb{N})$ Example 3.25, Alarcón–Anderson
   separation Corollary 3.28, and the prime-power dichotomy on
   $\mathrm{Spec}(B(n, i)) \setminus \{0\}$ (Example 3.29) with the $(6, 2)$ counterexample.
7. `Papers/arxiv-2510.22355/Examples/PairwiseZeroAndArtinian.lean`: `PairwiseZeroPolyRing F`
   (Example 2.26), `ArtinianProdRing F` (Example 2.34), and cofactor basic-open isolation on
   `ZMod n` (Example 2.24).
8. `Papers/arxiv-2510.22355/Examples/ThreeChainSemiring.lean`: `ThreeChainSemiring` (Example 2.29).
9. `Papers/arxiv-2510.22355/Examples/ZeroDimNonNoethRing.lean`: `ZeroDimNonNoethRing F`
   (Example 2.35).
10. `Papers/arxiv-2510.22355/Examples/TropicalSemirings.lean`: `MinMaxSemiring` (Example 2.36) and
    `MaxMinSemiring` (Example 2.37).
11. `Papers/arxiv-2510.22355/Examples/ProductAndLocalizationSpectra.lean`: finite-product and
    localization prime-spectrum homeomorphisms (Lemma 3.20) and forest separation transfer lemmas.
12. `Papers/arxiv-2510.22355/Examples/TreeLocalizations.lean`: tree local rings `TreeLocalRing F n`
    ($R_{[n]}$, Section 3).
13. `Papers/arxiv-2510.22355/Examples/DualTreeLocalizations.lean`: dual-tree integer localizations
    `DualTreeIntLoc` ($S^{-1}\mathbb{Z}$, Section 3) and finite product spectra $R_{[2]} \times R_{[3]}$,
    $R_1 \times R_2$, and $R_1 \times R_{[2]}$ (Examples 3.21 and 3.22).
14. `Papers/arxiv-2510.22355/Examples/ValuationRings.lean`: general `ValuationRing` $ES$ theory,
    rank-2 and infinite-rank Hahn-series valuation rings (Example 3.13), discrete valuation rings,
    and `PowerSeries F` (Example 3.14).
15. `Papers/arxiv-2510.22355/Examples/ConcreteLocalRings.lean`: local `(R, 𝔪)` trichotomy for
    $K.\dim(R) \le 1$ with $|\mathrm{Spec}(R)| \in \{1, 2, \ge 3\}$ together with `ZMod (p ^ k)`,
    `(F[x, y]/(x^2, x y))_{(x, y)}`, and `F⟦x, y⟧/(x y)` (Example 3.24).
16. `Papers/arxiv-2510.22355/Examples/AlarconAndersonDefs.lean` &
    `Papers/arxiv-2510.22355/Examples/AlarconAndersonSpectra.lean`: `BooleanSemiring`,
    `AlarconAnderson n i` ($B(n, i)$), saturation, full prime-ideal and Krull-dimension
    classification (Alarcón–Anderson 1994, Theorem 24), and prime-divisor cardinalities.
