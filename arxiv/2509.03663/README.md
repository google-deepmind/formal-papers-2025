# The Multiplicative Kowalski-Słodkowski Theorem for Hermitian Algebras (`arXiv:2509.03663v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rudi Brits, Muhammad Hassen, and Cheick Touré**, *"The Multiplicative
Kowalski-Słodkowski Theorem for Hermitian Algebras"* (`arXiv:2509.03663v2`, 2025-09-06).

## Source & Attribution

- **Title**: *The Multiplicative Kowalski-Slodkowski Theorem for Hermitian Algebras*
- **Author(s)**: Rudi Brits, Muhammad Hassen, Cheick Toure
- **Copyright**: Copyright © 2025 Rudi Brits, Muhammad Hassen, Cheick Toure (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.03663 (`arXiv:2509.03663v2`); arXiv math.FA (2025-09-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, preliminary identity, lemma, theorem, and corollary in `arXiv:2509.03663v2`
(`Hermitian_star_Kowalski-Slodkowski.tex`) is formalized and proved
without custom axioms, external megatheorems, or conditional hypothesis predicates.

Throughout the Hermitian `⋆`-algebra modules, algebras `A` are general unital complex Banach
`⋆`-algebras satisfying `StarAlgebra.IsHermitianStarAlgebra A` without assuming `[ContinuousStar A]`
or `[NormOneClass A]`, matching Section 2's treatment of possibly non-semisimple Hermitian algebras
with discontinuous involution via the semisimple quotient `A / rad(A)`. Sequences indexed over
positive integers in Section 3 (`1 / n^2`) are indexed by `n : ℕ+` so that every positive shift is
strictly positive without division-by-zero totalization.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2509_03663` and are exported by
`Papers/arxiv_2509_03663.lean`:

- `Papers/arxiv_2509_03663/Defs.lean`: foundational definitions (`identityComponent`,
  `IsMultiplicativeFunc`, `IsCharacter`, `circleSpectrum`, `IsSelfAdjointModRadical`,
  `IsNormalModRadical`), equivalence between `IsCharacter` and `A →ₐ[ℂ] ℂ` /
  `WeakDual.characterSpace ℂ A`, the converse direction noted in the abstract, and Section 2
  preliminaries (Pták functional subadditivity/submultiplicativity/domination, positive square root
  existence and uniqueness `\eqref{sqrt}`, `A / rad(A)` semisimplicity and spectrum invariance, and
  the Pták–Gelfand radius identity modulo `Ring.jacobson A`).
- `Papers/arxiv_2509_03663/PtakAsymptotics.lean`: Section 3 Lemmas 3.1, 3.2, 3.3, and 3.4(a),(b).
- `Papers/arxiv_2509_03663/Section3Lemmas.lean`: Section 3 perturbation Lemmas 3.5,
  3.6, and 3.7.
- `Papers/arxiv_2509_03663/MainTheorem.lean`: Theorem 1.8 ( and Remark's Lie–Trotter
  formula), Theorem 3.8, Corollary 3.9 ( and abstract
  equivalence), Theorem 1.7, and Theorem 1.6.
- `Papers/arxiv_2509_03663/MaoucheTheorem.lean`: Maouche's theorem deduced from
  `PaperLib.Analysis.BanachAlgebra.Maouche` (`NormedAlgebra.maouche_theorem`) together with
  discontinuity sharpness witnesses on `C([0, 1], ℂ)` (`A = C[0, 1]`) and `ℂ × ℂ`.
- `Papers/arxiv_2509_03663/SurveyTheorems.lean`: Section 1 Theorems 1.1, 1.2
  ( and additive variant), 1.3, 1.4,
  and 1.5 together with the `C([0, 1], ℂ)` and `ℂ × ℂ` sharpness witnesses.
- `Papers/arxiv_2509_03663/Witnesses.lean`: concrete intended-domain non-vacuity witnesses on
  noncommutative `C⋆`-algebras (`CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ` and
  `Matrix (Fin 2) (Fin 2) ℂ × ℂ`), non-semisimple Hermitian Banach `⋆`-algebras
  (`TrivSqZeroExt ℂ ℂ`), and noncommutative, non-semisimple, non-`C⋆` Hermitian Banach
  `⋆`-algebras (`CStarMatrix (Fin 2) (Fin 2) ℂ × TrivSqZeroExt ℂ ℂ`).

General paper-independent prerequisites live in `PaperLib/Analysis/StarAlgebra/`
(`AutomaticInvolution.lean`, `ShiraliFord.lean`, `PositiveSquareRoot.lean`, `LieTrotter.lean`,
`CharacterGenerating.lean`) and `PaperLib/Analysis/BanachAlgebra/`
(`KaplanskyAupetit.lean`, `KowalskiSlodkowski.lean`, `Maouche.lean`).
