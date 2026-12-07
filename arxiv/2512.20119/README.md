# Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics*
- **Author(s)**: Mustafa Bakr, Smain Amari
- **Copyright**: Copyright © 2025 Mustafa Bakr, Smain Amari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.20119 (`arXiv:2512.20119v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, theorems, propositions, remarks, and cavity
boundary-value results in `arXiv:2512.20119v1` (`main_geomtric__2_.tex`).
Every result is proved completely under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero external hypotheses, reusing canonical shared carriers:

- `Mathlib.Algebra.Lie.Sl2.IsSl2Triple` for the abstract $\mathfrak{so}(3)$/$\mathfrak{sl}_2$ ladder algebra;
- `Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric` (`ordinaryHypergeometric`) for the
  regular-at-north-pole associated Legendre solutions;
- `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics`
  (`SphericalHarmonic.sphericalHarmonic`) and `Legendre` (`Polynomial.legendre`, `Real.assocLegendre`);
- `PaperLib.Analysis.SpecialFunctions.Bessel` (`Real.besselJ`) for continuous-order spherical
  Bessel functions $j_\nu(x) = \sqrt{\pi / (2x)} J_{\nu + 1/2}(x)$.

All declarations live strictly inside `namespace Papers.arxiv_2512_20119`.

**Scope boundary on numerical simulations**: Commercial finite-element solver tables (ANSYS HFSS
resonant frequency comparisons in Tables II–IV) are empirical numerical simulation outputs rather
than mathematical theorems; all analytical formulas entering those sections (azimuthal wedge
quantisation $m_n = n\pi/\Phi$, exact rational wedge indices and regular-mode spectra across all
five geometries of Table I, scalar radial Helmholtz ODE for $j_0(kr)$, TM/TE spherical Bessel
radial boundary conditions and resonant frequency scaling $f = cx/(2\pi a)$, null field at
$(\nu, m) = (0, 0)$, and survival of TE zonal modes for arbitrary wedge angles) are formalized and
proved.

## Module Map

| Module | Paper Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv-2512.20119.lean` | Umbrella | Public root module re-exporting all seven submodules |
| `Papers/arxiv-2512.20119/AngularMomentum.lean` | Section 2 | Differential operators $L_z, L_\pm, L_x, L_y, \mathrm{L}^2$, $\mathfrak{so}(3)$ commutators, Casimir factorizations, `IsSl2Triple` bridge, `SphericalHarmonic.sphericalHarmonic` ladder action |
| `Papers/arxiv-2512.20119/Sectoral.lean` | Section 3 | Separable first-order highest/lowest-weight ODE uniqueness, `theorem_continuous_sectoral_family` (`thm:sectoral`), $2\pi$-periodicity and $S^2$ single-valuedness (`rem:domain`), $m \to 0^+$ limit (`rem:m_zero`) |
| `Papers/arxiv-2512.20119/LadderAlgebra.lean` | Section 4 | Rodrigues formula for $(L_-)^k \psi_\nu$, `abstract_integrality_requirement`, `theorem_integrality_requirement` (`thm:integrality`), Legendre zonal bridge (`eq:zonal_construction`), continuous tesseral diagonal modes $\nu = m + k$ |
| `Papers/arxiv-2512.20119/LegendreHypergeom.lean` | Section 4.1 | `IsAssocLegendreSol`, `IsRegularAtNorthPole`, `IsRegularAtSouthPole`, `assocLegendreHypergeom` via `ordinaryHypergeometric`, north-pole-regular uniqueness (`eq_const_mul_assocLegendreHypergeom_of_isRegularAtNorthPole`) |
| `Papers/arxiv-2512.20119/SingularityDichotomy.lean` | Section 4.1 | Terminating hypergeometric polynomials, south-pole blow-up for non-terminating parameters, `isRegularAtSouthPole_iff_general`, `proposition_singularity_dichotomy` (`prop:singularity`) |
| `Papers/arxiv-2512.20119/ClassificationAndCavities.lean` | Sections 5–7 | `theorem_group_theoretical_classification` (`thm:classification`), forbidden region $\nu < \lvert m \rvert$, Casimir–Legendre equivalence (`eq:legendre`), `radial_helmholtz_sphericalBesselReal_zero`, `null_field_at_zero_zero`, `tm_wedge_azimuthal_quantisation` / `te_wedge_azimuthal_quantisation` (`eq:m_quantisation`), `table_one_wedge_configurations` (`tab:configurations`), `tmRadialBC_iff_dimensionless`, `cavityResonantFreq`, `te_zonal_modes_survive_arbitrary_wedge` |
| `Papers/arxiv-2512.20119/Counterexamples.lean` | Sections 4.1, 5 | Machine-checked counterexamples and explicit refutations `remark_perspectives_sin_nu_pi_criterion_refuted`, `errata_sin_nu_pi_counterexample`, `theorem_classification_no_continuous_tesseral_refuted`, `errata_continuous_tesseral_family_counterexample` |

## Formalization Notes

### Canonical Shared Carriers

All operators and eigenfunctions are built over standard Mathlib and `PaperLib` types:
polar-azimuthal wavefunctions `ℝ → ℝ → ℂ`, real polar profiles `Θ : ℝ → ℝ` satisfying the
Sturm–Liouville associated Legendre predicate `IsAssocLegendreSol ν m Θ` on `Set.Ioo 0 π`, local
boundedness predicates `IsRegularAtNorthPole Θ` and `IsRegularAtSouthPole Θ` at `𝓝[>] 0` and
`𝓝[<] π`, Gauss hypergeometric functions `ordinaryHypergeometric`, integer spherical harmonics
`SphericalHarmonic.sphericalHarmonic`, Legendre polynomials `Polynomial.legendre`, and Bessel
functions `Real.besselJ`.

### South-Pole Connection Factor in Section 4.1 and Remark 4.1

In `main_geomtric__2_.tex` (`subsec:singularity`, lines 180 and 198; Remark 4.1, line 202,
`rem:perspectives`; and Remark 5.1, line 323), the prose states that a north-pole-regular solution
of the associated Legendre equation with $\nu \ne m$ acquires a singular component at $\theta = \pi$
with coefficient proportional to $\sin(\nu\pi)$, vanishing iff $\nu \in \mathbb{Z}$. For non-integer
azimuthal index $m$, the connection coefficient at $\theta = \pi$ is governed by $1 / \Gamma(|m| - \nu)$
(vanishing for $\nu \ge 0$ iff $\nu - |m| \in \mathbb{N}$), whereas $\sin(\nu\pi) = 0$ applies only
when $m \in \mathbb{Z}$ (such as zonal modes $m = 0$). In particular, at the $90^\circ$-wedge
tesseral mode $\nu = 5/3$, $m = 2/3$ from Table II, $\Theta(\theta) = \cos\theta(\sin\theta)^{2/3}$
is smooth on $(0, \pi)$ and vanishes at both poles even though $\sin(5\pi/3) = -\sqrt{3}/2 \ne 0$.
Both the counterexample (`Papers.arxiv_2512_20119.errata_sin_nu_pi_counterexample`,
`Papers.arxiv_2512_20119.remark_perspectives_sin_nu_pi_criterion_refuted`) and the sharp necessary
and sufficient hypergeometric termination equivalence (`Papers.arxiv_2512_20119.proposition_singularity_dichotomy`,
`Papers.arxiv_2512_20119.isRegularAtSouthPole_iff_general`) are proved in full on the shared
project carriers.

### Continuous Diagonal Tesseral Families in Theorem 5.1

In Theorem 5.1 (`main_geomtric__2_.tex:219`, `thm:classification`; echoed in Section 1, line 56),
the text states *"No continuous family of tesseral harmonics exists."* For fixed azimuthal index
$m$, the admissible tesseral degrees $\nu = |m| + k$ ($k \in \mathbb{Z}_{\ge 1}$) are indeed
discrete, and on the full sphere $2\pi$-periodicity restricts $m$ to $\mathbb{Z}$ (`full_sphere_mode_spectrum_iff`).
However, when $m > 0$ varies continuously across conducting-wedge domains, every positive-integer
diagonal $\nu(m) = m + k$ ($k \in \mathbb{Z}_{\ge 1}$) carries a continuous one-parameter family of
nontrivial both-pole-regular tesseral eigenfunctions—depicted by the dashed diagonals in Figure 1
and validated in Table II. We formalize both the explicit counterexample family at $k = 1$,
witnessed by $\Theta_m(\theta) = -2(m+1)\cos\theta(\sin\theta)^m$ (jointly continuous on
$(0, \infty) \times [0, \pi]$), in `Papers.arxiv_2512_20119.theorem_classification_no_continuous_tesseral_refuted`
and `Papers.arxiv_2512_20119.errata_continuous_tesseral_family_counterexample`, and the sharp
four-locus parameter-space partition and fixed-$m$ discreteness in
`Papers.arxiv_2512_20119.theorem_group_theoretical_classification`.
