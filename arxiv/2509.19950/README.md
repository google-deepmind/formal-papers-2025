# Stäckel and Eisenhart Lifts, Haantjes Geometry and Gravitation (`arXiv:2509.19950v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Ondřej Kubů and Piergiulio Tempesta,
*"Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation"*,
[arXiv:2509.19950v4](https://arxiv.org/abs/2509.19950v4),
DOI: [`10.1098/rspa.2025.1103`](https://doi.org/10.1098/rspa.2025.1103) (`CC BY 4.0`).

All declarations in `Papers/arxiv_2509_19950/` live strictly inside
`namespace Papers.arxiv_2509_19950` and are verified with zero `sorry`s under standard Lean
axioms.

## Formalization Notes

- **Section 8, Case 2 (`Haantjes_and_Eisenhart_final_resubmission_arxiv_6_August_2026.tex`,
  `arXiv:2509.19950v4`):** In Case 2 (one cyclic coordinate `φ`), the v4 manuscript retains an
  index swap between `φ` and `z` in the gauge-elimination step: it proposes setting `S₃₄ = S₃₄(z)`
  and removing it via a gauge transformation, whereas shifting `p_z` by a function of `z` does not
  eliminate `S₃₄(z)` from `H₃ = p_z² + V₃(z) p_φ + (V₃(z) S₂₄ + S₃₄(z)) p_u` whenever `S₃₄(z) ≠ 0`
  (`Papers.arxiv_2509_19950.erratum_case2_shift_pz_does_not_eliminate_S34`). The v4 manuscript
  already explicitly notes that `H̃₁ = H₁ + r⁻² H₂²` completes the quadratic form provided
  `τ₂(φ) = 0` (and is quartic for `τ₂(φ) ≠ 0`), which is also verified in
  `Papers.arxiv_2509_19950.erratum_case2_ansatz_expansion` and
  `Papers.arxiv_2509_19950.erratum_case2_not_quadratic_in_momenta`.
  - **Sharp repair and downstream results:** Eliminating the cyclic-coordinate term `S₂₄(φ)` via
    `cylGaugeEquiv` (`Papers.arxiv_2509_19950.cylHamiltonians₂_comp_cylGaugeEquiv`) while setting
    `S₂₄ = 0`, `S₁₄(r, p_r) = σ₁(r) + σ₂(r) p_r`, and `S₃₄(z, p_z) = κ₁(z) + κ₂(z) p_z` yields a
    purely quadratic `H̃₁` (`Papers.arxiv_2509_19950.cylTildeHamiltonians₂_zero_repaired_quad`),
    with full mutual involution
    (`Papers.arxiv_2509_19950.poissonBracket_cylTildeHamiltonians₂_eq_zero`) and non-preservation
    of the original `H₁` flow (`Papers.arxiv_2509_19950.cylTildeHamiltonians₂_not_preserve_H₁`).

## Module Structure

### Reusable `PaperLib` Modules

| Module | Contents |
| --- | --- |
| `PaperLib.Geometry.Manifold.Haantjes.Torsion` | Vector/operator fields on manifolds, Lie bracket, Nijenhuis torsion (`def:N`), Haantjes torsion (`def:H`), shifted-operator commutator and inductive annihilation theorems |
| `PaperLib.Geometry.Manifold.Haantjes.Diagonal` | Frame equivalence, natural/integrable frames (`def:Iframe`), diagonal Haantjes operators (`eq:Ldiagonal`), and a Haantjes-non-Nijenhuis separation witness |
| `PaperLib.Geometry.Manifold.Haantjes.Algebra` | Haantjes algebras (`def:HM`), symplectic-Haantjes (`ωℋ`) manifolds (`def:oHman`), even eigen-rank Proposition `lm:aupari`, Haantjes chains (`eq:MHchain`), codistribution invariance |
| `PaperLib.Geometry.Manifold.Haantjes.Coordinates` | Generalized eigen-distributions, involutivity, block-diagonal Haantjes charts (Proposition `th:HJ`), and Darboux–Haantjes (DH) coordinates |

### Paper Modules (`Papers.arxiv_2509_19950`)

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2509_19950` | Umbrella | Re-exports all paper modules |
| `Papers.arxiv_2509_19950.Defs` | Sec. 3.2 | `PhaseSpace`, `stdOmega`, `paperOmega`, `IsRowSeparated`, `IsConfigRowSeparated`, `IsSeparatedVec`, `stackelHamiltonians`, `pderivQ_stackelHamiltonians`, `pderivP_stackelHamiltonians`, `poissonBracket_stackelHamiltonians_eq_zero`, `hamiltonJacobi_iff_separation` |
| `Papers.arxiv_2509_19950.StackelLift` | Sec. 3.3 | `stackelLiftMatrix` (`eq:LSM`), `det_stackelLiftMatrix`, `inv_stackelLiftMatrix`, `stackelLiftHamiltonians_castSucc`/`_last` (`eq:LSH`), `poissonBracket_stackelLiftHamiltonians_eq_zero`, 3D lift & separation (`eq:GSS3`, `eq:3.12`) |
| `Papers.arxiv_2509_19950.EisenhartLift` | Sec. 3.1 | Magnetic & Lorentzian Eisenhart lifts (`eq:3.1`, `eq:Lor lift`), `bargmannEisenhartMetric` (`eq:3.3`), `poissonBracket_lorLiftedPolynomialIntegral`, `eisenhartLichnerowicz_reduction` |
| `Papers.arxiv_2509_19950.RiemannianEisenhart` | Sec. 3.2, 3.5–3.6 | `quadStackelHamiltonians`, Theorem 1 (`theo:1`), Smorodinsky–Winternitz Cartesian lift (`eq:3.18`–`eq:Lor lift1`), conformal Eisenhart lift & Darboux III oscillator (`rmk:conformal`) |
| `Papers.arxiv_2509_19950.HaantjesLift` | Sec. 4.1 | `openSpaceChart`, `diagBasisOpOn`, `pairProjOpOn`, `diagOpOn`, `haantjesAlgebraOn`, `isSymplecticHaantjes_stdOmegaOn`, `isSymplecticHaantjes_paperOmegaOn`, `isDarbouxHaantjesCoordinates_stdOmegaOn`, `transposeOneForm_diagOpOn_ofFunction` |
| `Papers.arxiv_2509_19950.HaantjesStackel` | Sec. 2, 3.3, 4.1 | 1-to-1 Section 2 recalls (`def:N`, `def:H`, `def:Iframe`, `def:HM`, `def:oHman`, `lm:aupari`, `eq:MHchain`, `th:HJ`), `linearIndependent_fderiv_stackelLiftHamiltonians` (`rmk momentum dep`), `liftEigenvalue`, Theorem 2 `stackelLift_isSymplecticHaantjes_and_generatesHaantjesChain` (`maintheorem`, `eq:HaaK`–`eq:LSoV`), `IsFiberProjectable`, `isFiberProjectable_liftHaantjesOp_of_configOnly`, `exists_nonProjectable_stackelLift_haantjesOp` |
| `Papers.arxiv_2509_19950.HaantjesMomExample` | Sec. 3.6, 4.2 | `momStackelLiftMatrix` (`Stackel 2`), `momK₁`/`momK₂`/`momK₃` (`K1 cart mom`, `K2 cart mom`), `momK_isGeneratedByBasis`, `momStackel_generatesHaantjesChain`, `exists_nonProjectable_momK`, `configOnly_momH_eq_geodesicQuad`, `taubNutConformalFactor_coulomb` |
| `Papers.arxiv_2509_19950.IteratedLifts` | Sec. 5 | `geodesicLift3DHamiltonians` (`Stackel Riem lift`), `riemannianGaugeEquiv` (`gauge riem lift`), `geodesicLift4DHamiltonians`, `IsGradedGeodesicSystem.step`, `geodesicMomLift_homog_and_involution` |
| `Papers.arxiv_2509_19950.PlatonicWaves` | Sec. 6 | `platonicLift4DMatrix`, `platonicHamiltonians`, `platonicMetricOn`, `isKillingField_platonicDu`/`_platonicDt`, `isNullAt_platonicDu_iff`, `platonicBargmannMetricOn`, `areConformallyRelated_platonicMetric_bargmann` |
| `Papers.arxiv_2509_19950.CurvedPlatonicWave` | Sec. 6.1 | `flatWavefrontSlice_pullback_eq_euclidean`, `scalarCurvature_flatWavefront`, `not_isEinstein_flatWavefront`, `kundt_flatWavefront_du`, `flatWavefrontHamiltonianProjection`, `flatWavefrontGeodesicProjection` |
| `Papers.arxiv_2509_19950.NonGeodesicFlows` | Sec. 7.1–7.3 | `nonHomogQuadHamiltonians`, `homogNonHomogQuadHamiltonians`, `transcendentalHamiltonians` (`e^{p₁}, e^{-p₂}`), `linearTermLift4DHamiltonians` |
| `Papers.arxiv_2509_19950.CylindricalMagnetic` | Sec. 8 | `cylDomain`, `cylBase₁`/`₂`/`₃`, `cylLiftMatrix₁`/`₂`/`₃`, `cylGaugeEquiv`, `cylHamiltonians₁`, `cylTildeHamiltonians₁`, `cylTildeHamiltonians₁_not_preserve_H₁` |
| `Papers.arxiv_2509_19950.CylindricalMagneticCases` | Sec. 8 | `cylHamiltonians₂`, `erratum_case2_not_quadratic_in_momenta`, `cylHamiltonians₂_comp_cylGaugeEquiv`, `cylTildeHamiltonians₂_zero_repaired_quad`, `cylHamiltonians₃`, `cylTildeHamiltonians₃`, `cylTildeHamiltonians₃_integralCurve_reduction` |

## Source & Attribution

- **Title:** *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
- **Authors:** Ondřej Kubů and Piergiulio Tempesta
- **Copyright:** © 2026 the author(s)
- **Source:** [https://arxiv.org/abs/2509.19950v4](https://arxiv.org/abs/2509.19950v4) (`arXiv:2509.19950v4`), DOI: [https://doi.org/10.1098/rspa.2025.1103](https://doi.org/10.1098/rspa.2025.1103)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer & modifications:** Provided by the original authors without warranties of any kind (see Section 5 of the CC BY 4.0 legal code). This repository contains an AI-generated Lean 4 adaptation translating and formalizing the mathematical definitions, constructions, and proofs of the source paper; no endorsement by the original authors is implied.
