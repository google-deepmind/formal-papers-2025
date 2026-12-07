# Spectrally Additive Maps on the Positive Cones of the Wiener Algebra

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2512.01173` by Shiho Oi and Kaito Sato (*Archiv der Mathematik*,
2026).

## Source & Attribution

- **Title**: *Spectrally additive maps on the positive cones of the Wiener algebra*
- **Author(s)**: Shiho Oi, Kaito Sato
- **Copyright**: Copyright © 2026 Shiho Oi, Kaito Sato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.01173 (`arXiv:2512.01173v2`); DOI: https://doi.org/10.1007/s00013-026-02224-3; *Archiv der Mathematik* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in `Papers/arxiv_2512_01173/` live in `namespace Papers.arxiv_2512_01173` and are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no conditional conjecture hypotheses.

- **Main theorem and proof chain on $A(\mathbb{T})_+$**: Every numbered theorem and lemma of
  `1201.tex` — Theorem 2 and Lemmas 3–10 — is formalized on the Wiener algebra $A(\mathbb{T})$ (`wienerCircleSubalgebra`)
  and its pointed positive cone $A(\mathbb{T})_+$ (`wienerPositiveCone`), built on Mathlib's
  multiplicative unit circle `Circle`, `AddCircle.wienerSubalgebra`, and
  `DiscreteConvolution.AddLpOneAlgebra ℤ` from `PaperLib.Analysis.Fourier.WienerAlgebra`.
- **Positive real-linear isometric extensions and full-algebra comparison**: Problem 1
  (`\label{prob}`, originally posed for general locally compact groups by Lin and Oi) and the
  introductory full-algebra characterization (`\label{as0}`, lines 69–75) are formalized for the
  paper's target group $G = H = \mathbb{T}$ on both `wienerCircleSubalgebra` and
  `DiscreteConvolution.AddLpOneAlgebra ℤ` ($\ell_1(\mathbb{Z})$), including an explicit
  antipodal-rotation automorphism of $A(\mathbb{T})$ whose representing homeomorphism of `Circle`
  is not a group isomorphism. Eymard's general Fourier algebra $A(G)$ for arbitrary non-abelian
  locally compact groups (cited as introductory motivation in lines 51–77) is outside the scope of
  this formalization; the positive-definite unit-modulus subgroup character principle (line 88) is
  proved for arbitrary groups `G`.

## Module Map

| Module | Contents | Source (`1201.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2512_01173/BoundarySet.lean` | `scaledCircle`, `boundarySumSet` ($M_{m,n}$), root-of-unity enumeration, finiteness, `#(M_{m,n}) = \|m - n\| / gcd(m, n)` (`ncard_boundarySumSet`), and diagonal specialization lemmas | Lines 93–113, line 141 |
| `Papers/arxiv_2512_01173/RangeRigidity.lean` | Binomial character range-equality rigidity (`eq_mul_or_eq_mul_of_zpow_sum_range_eq`) and continuous-map uniqueness from positive range perturbations (`eq_of_range_add_smul_zpow_eq`) | Lines 156–201, lines 210–231 |
| `Papers/arxiv_2512_01173/WienerAlgebra.lean` | `circleFourierCoeff`, `wienerCircleSubalgebra`, `circleWienerNorm`, isometric $\star$-algebra equivalences with `AddCircle.wienerSubalgebra` and `AddLpOneAlgebra ℤ`, $\sigma(f) = \mathrm{range}(f)$, coordinate inversion, and Fourier monomials | Lines 45–51 |
| `Papers/arxiv_2512_01173/PositiveCone.lean` | `wienerPositiveCone`, `lpOnePositiveCone`, Bochner's characterization (`mem_wienerPositiveCone_iff_posSemidef`, `mem_wienerPositiveCone_iff_isPositiveDefiniteSub`), group unit-modulus character theory (`posSemidefUnitModulusSubgroup`, `posSemidefUnitModulusChar`), and scaled-circle monomial rigidity (`exists_eq_smul_circleMonomial_of_spectrum_subset_scaledCircle`) | Lines 52–54, lines 88–91, line 235 |
| `Papers/arxiv_2512_01173/SpectrallyAdditive.lean` | Single-element spectrum preservation (`spectrum_apply_eq`), `exponentMap` ($\psi : \mathbb{Z} \to \mathbb{Z}$), positive homogeneity (`apply_scaledPosCircleMonomial`), bijectivity (`bijective_exponentMap`), $\psi(0) = 0$ (`exponentMap_zero`), $\psi = \pm\mathrm{id}$ (`exponentMap_eq_id_or_neg`), perturbation uniqueness (`eq_of_spectrum_add_smul_monomial_eq`), main classification (`eq_id_or_eq_star_of_surjective_spectrum_add`, `surjective_and_spectrum_add_iff`), and positive real-linear isometric extensions (`exists_realLinearEquiv_wienerNorm_isometry_extension`, `exists_lpOne_linearIsometryEquiv_extension`) | Lines 39, 60–67, 78–85, 117–235 |
| `Papers/arxiv_2512_01173/FullAlgebraAdditive.lean` | Full-algebra spectral-additivity characterization (`surjective_spectrum_add_iff_algEquiv`, `lpOne_surjective_spectrum_add_iff_algEquiv`), unique homeomorphism representation (`existsUnique_homeomorph_of_algEquiv`), and non-group-isomorphism witness (`exists_surjective_spectrum_add_homeomorph_not_mulEquiv`) | Lines 69–75 |
| `Papers/arxiv_2512_01173.lean` | Umbrella module re-exporting all modules of the formalization | Whole paper |
