# Spectrality of Prime Size Tiles (`arXiv:2509.23752v7`)

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Weiqi Zhou's preprint *"Spectrality of Prime Size Tiles"* (`arXiv:2509.23752v7`, `pspectral.tex`, 2026). All definitions, equations, lemmas, corollaries, and theorems in the `v7` preprint—including Szegedy's periodicity reduction (`lmPeriodicity`), the discrete torus Fourier and cyclic-equivalence lemmas (`lmMinimal`, `lmProj`, `lmEquiv`, `lmDerived`), the simplex construction (`lmSimplex`), the standard basis corollary (`corBasis`), and both main theorems (`thmMain` and `thmMain2`)—are formalized faithfully on canonical `Mathlib` and `PaperLib` carriers and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero megatheorems.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Spectrality of Prime Size Tiles*
- **Author(s)**: Weiqi Zhou
- **Copyright**: Copyright © 2026 Weiqi Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.23752 (`arXiv:2509.23752v7`, `pspectral.tex`); arXiv math.CA (2026-03-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

- **Theorem 1 (`thmMain` in `Papers.arxiv_2509_23752.MainTheorem1`)**: Every finite subset $A \subset \mathbb{Z}^d$ of prime cardinality $|A| = p$ that tiles $\mathbb{Z}^d$ by translations (`IsLatticeTile A`) is spectral (`IsLatticeSpectral A`), i.e., a discrete spectral set with respect to unitary characters of $\mathbb{Z}^d$.
- **Corollary 1 (`corBasis` in `Papers.arxiv_2509_23752.GeneralPosition`)**: For any prime $p$, the standard basis simplex $\{0, e_1, \ldots, e_{p-1}\} \subset \mathbb{Z}^{p-1}$ (`basisLatticeSet p`) is both tiling and spectral in $\mathbb{Z}^{p-1}$.
- **Theorem 2 (`thmMain2` in `Papers.arxiv_2509_23752.GeneralPosition`)**: For any prime $p$ and dimension $d$, any $p$ points $A \subset \mathbb{Z}^d$ in general linear position (`InGeneralLinearPosition A`, equivalently `AffineIndependent ℚ` over $\mathbb{Q}^d$ via `inGeneralLinearPosition_iff_affineIndependent`) are both tiling (`IsLatticeTile A`) and spectral (`IsLatticeSpectral A`) in $\mathbb{Z}^d$; the dimension bound $p - 1 \le d$ follows automatically (`inGeneralLinearPosition_dim_le`).
- **Tightness & Non-Vacuity (`Papers.arxiv_2509_23752.GeneralPosition`)**:
  - `tightness_collinear_not_tile`: For $p = 3$ and $d = 1 < 3 - 1$, the three collinear points $\{0, 3, 4\} \subset \mathbb{Z}$ do not tile $\mathbb{Z}$.
  - `intendedDomain_nonVacuity_witness`: The non-unimodular triangle $A = \{(0, 0), (2, 0), (0, 3)\} \subset \mathbb{Z}^2$ (with $|\det| = 6 \ne 1$) satisfies $|A| = 3$, `InGeneralLinearPosition A`, `IsLatticeTile A`, and `IsLatticeSpectral A`.

## Section-to-Module Mapping

| Source Section (`pspectral.tex`) | Lean Module (`Papers/arxiv_2509_23752/`) | Key Declarations |
| :--- | :--- | :--- |
| §1–§2: Fourier Transform, Uncertainty Principle (Eq. (1)), Spectral & Tiling Pairs (Eqs. (2)–(3)), Poisson Summation (Eq. (4)) | `Preliminaries.lean` | `piComplexAddChar`, `torusHat`, `torusHat_multisetAdd`, `IsTorusSpectralPair`, `isTorusSpectralPair_iff`, `IsTorusTilingPair`, `isTorusTilingPair_iff`, `perpSubgroup`, `poisson_summation_subgroup`, `uncertainty_principle`, `IsLatticeTile`, `IsLatticeSpectral`, `isLatticeSpectral_of_isTorusSpectralPair` |
| §2, Lemma 1 | `FiniteTorusLemmas.lean` | `lmMinimal` |
| §2, Lemma 2 | `Periodicity.lean` | `lmPeriodicity` |
| §2, Lemma 3 | `FiniteTorusLemmas.lean` | `projModDvd`, `remEmbed`, `exists_lift_of_addOrderOf_eq_prime_pow`, `lmProj_of_eq`, `lmProj`, `lmProj_finset` |
| §2, Lemma 4 | `FiniteTorusLemmas.lean` | `cyclicGenRel`, `IsCyclicEquivClass`, `cyclicClassOrder`, `lmEquiv_multiset`, `lmEquiv` |
| §2, Lemma 5 | `FiniteTorusLemmas.lean` | `IsDerivedSet`, `lmDerived` |
| §3, Theorem 1 | `MainTheorem1.lean` | `thmMain` |
| §3, Lemma 6 | `GeneralPosition.lean` | `simplexTorusSet`, `lmSimplex` |
| §3, Corollary 1 | `GeneralPosition.lean` | `basisTorusSet`, `basisLatticeSet`, `basisLatticeSet_card`, `corBasis` |
| §3, Theorem 2 & Tightness | `GeneralPosition.lean` | `InGeneralLinearPosition`, `inGeneralLinearPosition_iff_affineIndependent`, `inGeneralLinearPosition_dim_le`, `thmMain2`, `tightness_collinear_not_tile`, `intendedDomain_nonVacuity_witness` |
| Umbrella Export | `../arxiv-2509.23752.lean` | Re-exports all five modules in `namespace Papers.arxiv_2509_23752` |
