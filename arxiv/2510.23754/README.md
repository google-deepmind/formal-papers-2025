# Formalization of `arXiv:2510.23754v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Some Plancherel identities for unbounded subsets of $\mathbb R$ in duality*
- **Author(s)**: Piyali Chakraborty, Dorin Ervin Dutkay
- **Copyright**: Copyright © 2025 Piyali Chakraborty, Dorin Ervin Dutkay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23754 (`arXiv:2510.23754v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Piyali Chakraborty and Dorin Ervin Dutkay, *Some Plancherel identities for unbounded subsets of $\mathbb R$ in duality* (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`). Every numbered theorem, proposition, lemma, equation, and definition in Sections 1 and 2 of `Unbounded_revised_version.tex` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, built on canonical spectral-measure, Sobolev, tiling, and tempered-distribution carriers in `Mathlib`, `TauCeti`, and `PaperLib`.

The paper's main result (**Theorem 1.8**) characterizes open sets $\Omega \subseteq \mathbb R$ (possibly unbounded and of infinite Lebesgue measure) that tile $\mathbb R$ by translation with the digit set $\{0, 1, \dots, p - 1\}$ ($p \in \mathbb N$, $p \ge 2$):

$$\Omega \text{ tiles } \mathbb R \text{ by } \{0, 1, \dots, p - 1\} \iff (\Omega, p\,\mathrm{Leb}_{[-1/(2p), 1/(2p)] + \mathbb Z}) \text{ is a spectral pair on } \mathbb R.$$

## Module Map

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2510_23754.lean` | Root umbrella module exporting all declarations in `namespace Papers.arxiv_2510_23754`. |
| `Papers/arxiv_2510_23754/Defs.lean` | Core paper definitions (`expChar1D`, `translateFun`, `CongruentModPeriod`, `periodizeFun`, `digitSet`, `periodLattice`, `periodSlice`, `approxDomain`, `approxSpectrum`, `dualBandSet`, `dualBandMeasure`, `periodShiftUnion`, `periodCompletionResidue`, `periodCompletion`, `fugledeConjecture`). |
| `Papers/arxiv_2510_23754/Introduction.lean` | Section 1 background theorems and non-degenerate witnesses: Theorem 1.1 (`IsNikodymDomain`, `theorem_1_1`), Definition 1.4 finite-measure coincidence (`definition_1_4_finite_iff`), Theorem 1.5 (`theorem_1_5`, `theorem_1_5_finite`), Theorem 1.6 (`theorem_1_6`, `theorem_1_6_tileWith`), Equation (1.1) (`eq_1_1`), and Theorem 1.7 (`theorem_1_7`). |
| `Papers/arxiv_2510_23754/TilingStructure.lean` | Propositions 2.5 and 2.6 and Lemma 2.7: $p\mathbb Z$-periodicity, slice tiling by $\mathbb Z$, and finite-volume rational approximations $(\Omega_n, \Lambda_n)$ of open tiles $\Omega$. |
| `Papers/arxiv_2510_23754/DirectPlancherel.lean` | Proposition 2.8: Riemann-sum convergence and Bernstein-type Schwartz decay bounds yielding the direct Plancherel isometry into $L^2([-1/(2p), 1/(2p)] + \mathbb Z, p\,\mathrm{Leb})$. |
| `Papers/arxiv_2510_23754/DirectSurjectivity.lean` | Lemma 2.10 and Proposition 2.9: distributional frequency-shifted Fourier series, surjectivity of the restricted Fourier transform, and the direct spectral pair theorem (`hasSpectralPairMeasure_of_tilesSpaceBy_digitSet`, `directFourierEquiv`). |
| `Papers/arxiv_2510_23754/ConverseTiling.lean` | Propositions 2.11 and 2.12, Equation (2.7), and Lemmas 2.13, 2.14, and 2.15: converse reconstruction of the $p\mathbb Z$-periodic completion $\tilde\Omega$ and proof that $\Omega$ tiles $\mathbb R$ by $\{0, 1, \dots, p - 1\}$. |
| `Papers/arxiv_2510_23754/MainTheorem.lean` | Theorem 1.8 (`theorem_1_8`), its unbounded spectral set corollary (`theorem_1_8_spectral`), the canonical unitary Fourier equivalence (`fourierEquivOfTilesSpaceBy`), and the infinite-measure open witness $\Omega = \bigcup_{k \in \mathbb Z} (2k, 2k+1)$ (`unboundedEvenUnion`). |
| `Papers/arxiv_2510_23754/Errata.lean` | Verified counterexamples on $\Omega = (\bigcup_{k \in \mathbb Z} (2k, 2k+1)) \setminus \{1/2\}$ showing that literal pointwise set equalities in Propositions 2.5(i)--(ii) and 2.6(i) and Lemma 2.15 require Lebesgue-null-set equivalence. |

## Paper-to-Lean Correspondence

| Paper Reference (`Unbounded_revised_version.tex`) | Lean Declaration (`Papers.arxiv_2510_23754.*`) |
| :--- | :--- |
| Theorem 1.1 (Fuglede 1974 Theorem I on Nikodym domains) | `IsNikodymDomain`, `isNikodymDomain_of_convex_isBounded`, `theorem_1_1`, `theorem_1_1_lebesgueSpectrum`, `theorem_1_1_witness` |
| Definition 1.2 (finite-measure spectral set & translational tiling) | `MeasureTheory.IsSpectralSet`, `MeasureTheory.HasLebesgueSpectrum`, `MeasureTheory.IsTranslationalTile`, `MeasureTheory.IsTranslationalTileWith` (from `PaperLib`) |
| Conjecture 1.3 (Fuglede's conjecture) | `fugledeConjecture` (wrapping `MeasureTheory.FugledeConjecture`) |
| Definition 1.4 (spectral pair & unbounded spectral set; finite-measure coincidence) | `MeasureTheory.HasSpectralPairMeasure`, `MeasureTheory.IsUnboundedSpectralSet` (from `PaperLib`), `definition_1_4_finite_iff`, `definition_1_4_finite_iff_1D` |
| Theorem 1.5 (Pedersen 1987 Theorem 2.2 on connected open sets) | `theorem_1_5`, `theorem_1_5_finite`, `theorem_1_5_witness_univ`, `theorem_1_5_witness_halfLine` |
| Theorem 1.6 (Fuglede's lattice theorem in $\mathbb R^d$) | `theorem_1_6`, `theorem_1_6_tileWith`, `theorem_1_6_witness`, `unit_lattice_spectrum_of_tilesSpaceBy` |
| Theorem 1.7 & Equation (1.1) (sublattice spectral pair characterization) | `theorem_1_7`, `theorem_1_7_witness`, `eq_1_1`, `matrixTransposeActionMeasure_support_image` |
| Theorem 1.8 (main characterization) | `theorem_1_8`, `theorem_1_8_spectral`, `fourierEquivOfTilesSpaceBy`, `unboundedEvenUnion` |
| Definition 2.1 (tiling by translation & translation operator $T_a$) | `MeasureTheory.TilesBy`, `MeasureTheory.TilesSpaceBy`, `translateFun` |
| Definition 2.2 (congruence mod $\mathbb Z$) | `CongruentModPeriod` |
| Definition 2.3 (finite Radon spectral measure) | `MeasureTheory.HasMeasureSpectrum` |
| Definition 2.4 (Dirac comb $\Sha_\Gamma$ & periodization $\mathrm{Per}$) | `MeasureTheory.diracComb`, `periodizeFun` |
| Proposition 2.5 (periodicity & slice tiling) | `prop_2_5_i`, `prop_2_5_ii`, `prop_2_5_iii_tiles`, `prop_2_5_iii_congruent`, `prop_2_5_iii_spectrum` |
| Proposition 2.6 (finite-volume approximations $\Omega_n, \Lambda_n$) | `approxDomain_monotone`, `approxDomain_iUnion_ae_eq`, `approxDomain_tilesBy`, `approxDomain_hasSetSpectrum`, `prop_2_6_i`, `prop_2_6_ii`, `prop_2_6_iii` |
| Lemma 2.7 & Eq. (2.1) (Parseval characterization of spectral measures) | `lemma_2_7` |
| Proposition 2.8 (direct Plancherel isometry) | `prop_2_8_measurable`, `prop_2_8`, `prop_2_8_compact_smooth` |
| Proposition 2.9 & Eq. (2.4) (surjectivity onto $L^2(\mu)$) | `fourier_indicator_periodSlice_int`, `prop_2_9_measurable`, `prop_2_9`, `hasSpectralPairMeasure_of_measurable_periodic_tile`, `hasSpectralPairMeasure_of_tilesSpaceBy_digitSet`, `directFourierEquiv` |
| Lemma 2.10 & Eq. (2.6) (distributional Fourier series) | `lemma_2_10` |
| Proposition 2.11 ($1/p$-periodicity of $\mathrm{Per}(\hat f \overline{\hat g})$) | `prop_2_11`, `prop_2_11_lp` |
| Proposition 2.12 (almost-disjointness of $\Omega$ and $\Omega + j$) | `prop_2_12` |
| Equation (2.7) (pairwise disjointness of $\{\Omega' + j\}$) | `eq_2_7` |
| Lemma 2.13 (disjointness of $\{\Omega_0 + k\}$ and $\Omega' = \Omega_0 + p\mathbb Z$) | `lemma_2_13_i`, `lemma_2_13_ii` |
| Lemma 2.14 (periodic completion $\tilde\Omega$) | `lemma_2_14_i`, `lemma_2_14_ii`, `lemma_2_14_iii` |
| Lemma 2.15 ($\Omega = \tilde\Omega$ a.e. and converse tiling) | `ae_eq_of_subset_of_hasSpectralPairMeasure`, `ae_eq_periodCompletion_of_hasSpectralPairMeasure`, `tilesSpaceBy_digitSet_of_periodCompletion` |

## Formalization Notes

All main results—including Theorem 1.8 (`theorem_1_8`) and all Section 1 characterizations (Theorems 1.1, 1.5, 1.6, 1.7)—hold as stated in `Unbounded_revised_version.tex` (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`). A few intermediate set equalities in Section 2 require standard Lebesgue-null-set equivalence, which are formalized with explicit counterexamples and sharp repairs:

1. **Pointwise vs. Lebesgue-a.e. set identities in Proposition 2.5(i)--(ii) and Proposition 2.6(i) (`Unbounded_revised_version.tex`, Section 2)**:
   Because translational tiling (`TilesSpaceBy Ω {0, ..., p - 1}`) is defined up to Lebesgue measure zero, removing a single point from a periodic open tile preserves both openness and tiling while breaking literal pointwise shift invariance and pointwise recovery from $\Omega_0 + p\mathbb Z$ or $\bigcup_{n \in \mathbb N} \Omega_n$. For $p = 2$ and the open set
   $$\Omega = \Bigl(\bigcup_{k \in \mathbb Z} (2k, 2k + 1)\Bigr) \setminus \{1/2\}$$
   (`Papers.arxiv_2510_23754.puncturedEvenIntervals`), `Papers/arxiv_2510_23754/Errata.lean` proves `isOpen_puncturedEvenIntervals` and `tilesSpaceBy_puncturedEvenIntervals`, together with the pointwise counterexamples `not_vadd_subset_puncturedEvenIntervals` ($2 + \Omega \not\subseteq \Omega$), `puncturedEvenIntervals_ne_periodSlice_add` ($\Omega \neq \Omega_0 + 2\mathbb Z$), and `puncturedEvenIntervals_ne_iUnion_approxDomain` ($\Omega \neq \bigcup_{n \in \mathbb N} \Omega_n$). The sharp Lebesgue-a.e. statements are proved in `Papers/arxiv_2510_23754/TilingStructure.lean` (`prop_2_5_i`, `prop_2_5_ii`, `prop_2_6_i`).

2. **Pointwise vs. Lebesgue-a.e. set equality in Lemma 2.15 (`Unbounded_revised_version.tex`, Section 2)**:
   Removing a Lebesgue null set from an open spectral set preserves its $L^2$ space and hence its spectral pair measure, whereas $\tilde\Omega = (\Omega_0' \cup R) + p\mathbb Z$ (`periodCompletion Ω p`) is strictly $p\mathbb Z$-periodic. On the same open witness `puncturedEvenIntervals` ($p = 2$), `Papers/arxiv_2510_23754/Errata.lean` proves `hasSpectralPairMeasure_puncturedEvenIntervals` and `puncturedEvenIntervals_ne_periodCompletion` ($\Omega \neq \tilde\Omega$, as $1/2 \in \tilde\Omega \setminus \Omega$). The sharp Lebesgue-a.e. equality and resulting tiling conclusion are proved in `Papers/arxiv_2510_23754/ConverseTiling.lean` (`ae_eq_periodCompletion_of_hasSpectralPairMeasure`, `tilesSpaceBy_digitSet_of_periodCompletion`).
