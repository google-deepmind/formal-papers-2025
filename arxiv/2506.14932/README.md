# Revised Identification of Strain Gradient Elastic Parameters (`arXiv:2506.14932v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Revised identification of strain gradient elastic parameters*
- **Author(s)**: Luca Placidi, Anil Misra, Gabriele La Valle, Casey Rodriguez
- **Copyright**: Copyright © 2025 Luca Placidi, Anil Misra, Gabriele La Valle, Casey Rodriguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.14932 (`arXiv:2506.14932v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes the mathematical content of Sections 2–6 and the Appendix of
`ZAMM_correction_paper_am.tex` (`arXiv:2506.14932v1`) strictly
inside `namespace Papers.arxiv_2506_14932`.

- **Discrepancies and repairs**: Five localized statement discrepancies in the compiled LaTeX
  source are disproved under standard Lean axioms and sharply repaired in `StrainEnergy.lean`,
  `Isotropic3D.lean`, and `Appendix3D.lean`, allowing all downstream 2D and 3D identifications
  and classifications to be proved in full; see [Formalization Notes](#formalization-notes).
- **Formalization note (dummy summation index)**: In `ZAMM_correction_paper_am.tex` lines
  `319, 329, 340, 369` (the $L^3$ contribution to $u_\tau^2$ and $U$), the source writes
  `\hat{c}_c` in the final term contracted with $G_{ab} G_{ij,h}$; `Kinematics.lean` and
  `StrainEnergy.lean` use the bound summation index `h` (`c h`).

## Canonical Carriers and Reused Infrastructure

- Ambient continuum & orientation unit sphere: `EuclideanSpace ℝ ι`, `EuclideanSpace ℝ (Fin d)`,
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`.
- Surface integration: `(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.sphere 0 1)`
  bridged to `(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere` via
  `TauCeti.euclideanHausdorffMeasure_restrict_sphere` (`TauCeti.Geometry.Euclidean.Volume.Sphere`)
  and `MeasureTheory.integral_toSphere_prod_coord_eq_*` (`PaperLib.MeasureTheory.Integral.SphereWickMoments`).
- Continuum strain and elasticity: `Matrix.deformationMatrix`, `Matrix.rightCauchyGreen`,
  `Matrix.greenStVenant` (`PaperLib.Analysis.Matrix.ContinuumStrain`), `ContDiffAt.isSymmSndFDerivAt`
  (`Mathlib.Analysis.Calculus.FDeriv.Symmetric`), and `Elasticity.FourthOrderTensor`,
  `Elasticity.HasMinorSymm`, `Elasticity.HasMajorSymm`, `Elasticity.isotropicElasticity`,
  `Elasticity.IsIsotropicTensor` (`PaperLib.Analysis.Elasticity.WalpoleProjector`).

## Module Map

| Module | Paper Section(s) | Key Formalized Contents |
| :--- | :--- | :--- |
| [Papers/arxiv_2506_14932.lean](Papers/arxiv_2506_14932/) | Umbrella | Public export of all six modules below |
| [Kinematics.lean](Papers/arxiv_2506_14932/Kinematics.lean) | Sections 2–3 | `partialDeriv`, `deformationGradDeriv`, `greenStVenantDeriv`, `placementGradProd`, `christoffelStrainGrad`, `placementGradProd_eq_christoffelStrainGrad`, `objRelDisp`, `normalDisp`, `tangentDisp`, squared-norm expansions, `nonvacuity_witness_fin2` |
| [SphereMoments.lean](Papers/arxiv_2506_14932/SphereMoments.lean) | Sections 4–6 (support) | `kron`, `kronPair6`, `setIntegral_sphere_eq_integral_toSphere`, `hausdorff_sphere_fin_{two,three}`, `sphereWickConst_{two,three}_*`, degree `0`–`6` spherical coordinate moments |
| [StrainEnergy.lean](Papers/arxiv_2506_14932/StrainEnergy.lean) | Section 4 | `strainEnergyDensity`, `strainEnergyDensityOfPlacement`, `stiffnessC`, `stiffnessM`, `stiffnessD`, `strainEnergyDensity_eq_stiffness_expansion`, index symmetries, `stiffness{C,M,D}Synth`, `erratum_stiffnessDSynthPrinted_ne` (Erratum 1), `nonvacuity_strainEnergy_fin2` |
| [Isotropic2D.lean](Papers/arxiv_2506_14932/Isotropic2D.lean) | Section 5 | `iso2DKeta`, `iso2DKtau`, `stiffness{C,M,D}2D`, `stiffnessC2D_eq_isotropicElasticity`, `stiffnessM2D_eq_zero`, `lameLambda2D`, `lameMu2D`, `young2D`, `poisson2D`, inverse formulas, `d2D_1`..`d2D_6`, complete 64-entry `stiffnessD2D_classification`, `nonvacuity_isotropic2D` |
| [Isotropic3D.lean](Papers/arxiv_2506_14932/Isotropic3D.lean) | Section 6 | `iso3DKeta`, `iso3DKtau`, `stiffness{C,M,D}3D`, `stiffnessC3D_eq_isotropicElasticity`, `stiffnessM3D_eq_zero`, `erratum_lameMu3DPrinted_ne` (Erratum 2), `erratum_young3DOfLamePrinted_ne` (Erratum 3), `isotropicSixthOrder`, `c3OfFiveD`..`c7OfFiveD`, `c3_3D`..`c7_3D`, `mindlinA1`..`mindlinA5`, all-729 identity `stiffnessD3D_eq_isotropicSixthOrder`, `nonvacuity_isotropic3D` |
| [Appendix3D.lean](Papers/arxiv_2506_14932/Appendix3D.lean) | Appendix | `d3D_1`..`d3D_7`, `oddIndexParity3D`, 9 nonzero bucket index lists, `stiffnessD3D_appendix_group1`..`group7`, `stiffnessD3D_zero_of_oddIndexParity3D`, `stiffnessD3D_all_729_classification`, `appendix3D_bucket_cards` (`546 + 183 = 729`), `erratum_stiffnessD3D_212222_ne` (Erratum 4), `erratum_stiffnessD3D_three_d5_ne` (Erratum 5), `nonvacuity_appendix3D` |

## Formalization Notes

The five verified statement discrepancies detailed in [Formalization Notes](#formalization-notes) are:

1. **Section 4, eq. (28) (`ZAMM_correction_paper_am.tex:424`)**: Missing factor `2` in
   `-\delta_{h(a}\hat{c}_c\hat{c}_{b)}\hat{c}_j\hat{c}_i` (`erratum_stiffnessDSynthPrinted_ne`,
   repaired by `stiffnessD_eq_synth`).
2. **Section 6 (`ZAMM_correction_paper_am.tex:589`)**: 3D shear modulus denominator `8` instead of
   `15` (`erratum_lameMu3DPrinted_ne`, repaired by `lameMu3D_eq`).
3. **Section 6, eq. (33) (`ZAMM_correction_paper_am.tex:594`)**: 3D Young's modulus Lamé formula prints
   `\mu(3\lambda + \mu)/(\lambda + 2\mu)` instead of `\mu(3\lambda + 2\mu)/(\lambda + \mu)`
   (`erratum_young3DOfLamePrinted_ne`, repaired by `young3DOfLame_eq`).
4. **Appendix, group `d_2` (`ZAMM_correction_paper_am.tex:676`)**: Lists `\mathbb{D}_{212222}` (which
   is `0` by odd index parity) instead of `\mathbb{D}_{212111}` (`erratum_stiffnessD3D_212222_ne`,
   repaired in `appendixGroup2Indices3D` and `stiffnessD3D_appendix_group2`).
5. **Appendix, group `d_5` (`ZAMM_correction_paper_am.tex:709-714`)**: Prints
   `3 d_5 = \mathbb{D}_{112233} = \dots` instead of `(1/3) d_5 = \mathbb{D}_{112233} = \dots`
   (`erratum_stiffnessD3D_three_d5_ne`, repaired in `stiffnessD3D_appendix_group5_third`).

During formalization of Luca Placidi, Anil Misra, Gabriele La Valle, and Casey Rodriguez,
*Revised identification of strain gradient elastic parameters* (`arXiv:2506.14932v1`,
`ZAMM_correction_paper_am.tex`), five localized typographical or
algebraic statement discrepancies were identified in the compiled LaTeX source. Each discrepancy
leaves the main mathematical framework intact and admits a sharp repair under which all downstream
derivations in the paper hold without weakening.

For each item below, the formalization proves (strictly under standard Lean axioms: `propext`,
`Classical.choice`, `Quot.sound`) both a public disproof theorem establishing that the literal
printed formula fails under the paper's assumptions and a sharp repair theorem verifying the
corrected statement, accompanied by a joint non-vacuity witness on genuine domain objects.

---

### 1. Missing Factor of `2` in Synthetic Expression for $\mathbb{D}_{abcijh}$ (Section 4, eq. (28))

- **Source location**: `ZAMM_correction_paper_am.tex:422-425`
  (specifically line `424`, eq. (28), `arXiv:2506.14932v1`).
- **Printed statement**:
  $$\mathbb{D}_{abcijh} = \frac{L^4}{16} \int_{\mathcal{S}^{1,2}} \Bigl\{ (k_\eta - 4 k_\tau)
  \hat{c}_i \hat{c}_j \hat{c}_h \hat{c}_a \hat{c}_b \hat{c}_c + 4 k_\tau \bigl(
  4\delta_{(i(a}\hat{c}_c\hat{c}_{b)}\hat{c}_h\hat{c}_{j)} - \delta_{h(a}\hat{c}_c\hat{c}_{b)}\hat{c}_j\hat{c}_i
  - 2\delta_{(ic}\hat{c}_b\hat{c}_a\hat{c}_h\hat{c}_{j)} + \delta_{hc}\hat{c}_b\hat{c}_a\hat{c}_j\hat{c}_i
  \bigr)\Bigr\}\,dS.$$
- **Discrepancy and sharp repair**: Expanding eq. (25) (`ZAMM_correction_paper_am.tex:410-413`)
  with the paper's single symmetrization convention
  $A_{(iklj)} = \frac{1}{2}(A_{iklj} + A_{jkli})$ shows that the term
  $-\delta_{h(a}\hat{c}_c\hat{c}_{b)}\hat{c}_j\hat{c}_i = -\frac{1}{2}(\delta_{ha}\hat{c}_c\hat{c}_b + \delta_{hb}\hat{c}_c\hat{c}_a)\hat{c}_j\hat{c}_i$
  carries an overall factor of `2` after factoring out $4k_\tau$, i.e.
  $-2\delta_{h(a}\hat{c}_c\hat{c}_{b)}\hat{c}_j\hat{c}_i$, whereas eq. (28) omits the factor `2`.
  Sections 5 and 6 compute isotropic components directly from eq. (25)
  (`ZAMM_correction_paper_am.tex:482,627`), so all downstream isotropic results are unaffected.
- **Formalization**:
  - Literal printed definition: `Papers.arxiv_2506_14932.stiffnessDSynthPrinted`
  - Disproof theorem: `Papers.arxiv_2506_14932.erratum_stiffnessDSynthPrinted_ne`
    (`Papers/arxiv_2506_14932/StrainEnergy.lean`), showing disagreement with
    `stiffnessD` at constant 2D stiffnesses $k_\eta = k_\tau = 1$, $L = 1$, and tuple `(0, 0, 0, 0, 0, 0)`
    (excess term $\frac{1}{4}\int_{S^1} c_0^4\,dS = \frac{3\pi}{16} \neq 0$).
  - Repaired definition & theorem: `Papers.arxiv_2506_14932.stiffnessDSynth` and
    `Papers.arxiv_2506_14932.stiffnessD_eq_synth` (all dimensions `d`).
  - Non-vacuity witness: `Papers.arxiv_2506_14932.nonvacuity_strainEnergy_fin2`.

---

### 2. 3D Isotropic Shear Modulus Denominator `8` vs `15` (Section 6)

- **Source location**: `ZAMM_correction_paper_am.tex:589`
  (`arXiv:2506.14932v1`).
- **Printed statement**:
  $$\mu = \mathbb{C}_{1212} = \frac{L^2}{8}\left(\bar{k}_\eta + 6\bar{k}_\tau\right) = \frac{1}{2}\left(\mathbb{C}_{1111} - \mathbb{C}_{1122}\right).$$
- **Discrepancy and sharp repair**: Both the 3D component formula on line `583` and the identity
  $\frac{1}{2}(\mathbb{C}_{1111} - \mathbb{C}_{1122})$ yield denominator `15`:
  $$\mu = \mathbb{C}_{1212} = \frac{L^2}{15}\left(\bar{k}_\eta + 6\bar{k}_\tau\right).$$
  The denominator `8` on line `589` is a carryover from the 2D expression
  (`ZAMM_correction_paper_am.tex:467`). Subsequent 3D expressions in Section 6 use the true value
  with denominator `15`.
- **Formalization**:
  - Literal printed definition: `Papers.arxiv_2506_14932.lameMu3DPrinted`
  - Disproof theorem: `Papers.arxiv_2506_14932.erratum_lameMu3DPrinted_ne`
    (`Papers/arxiv_2506_14932/Isotropic3D.lean`), comparing `lameMu3DPrinted 1 1 1 = 7 / 8`
    against `stiffnessC3D 1 1 1 0 1 0 1 = 7 / 15`.
  - Repaired definition & theorems: `Papers.arxiv_2506_14932.lameMu3D`,
    `Papers.arxiv_2506_14932.lameMu3D_eq`, and `Papers.arxiv_2506_14932.lameMu3D_eq_half_diff`.
  - Non-vacuity witness: `Papers.arxiv_2506_14932.nonvacuity_isotropic3D`.

---

### 3. 3D Young's Modulus Lamé Formula (Section 6, eq. (33))

- **Source location**: `ZAMM_correction_paper_am.tex:594`
  (eq. (33), `arXiv:2506.14932v1`).
- **Printed statement**:
  $$Y_{3D} = \mu \frac{3\lambda + \mu}{\lambda + 2\mu} = \frac{L^2\bar{k}_\eta(\bar{k}_\eta + 6\bar{k}_\tau)}{6(\bar{k}_\eta + \bar{k}_\tau)}.$$
- **Discrepancy and sharp repair**: The classical 3D isotropic elasticity relation between Young's
  modulus $Y_{3D}$ and the Lamé parameters $(\lambda, \mu)$ is
  $$Y_{3D} = \mu \frac{3\lambda + 2\mu}{\lambda + \mu},$$
  rather than $\mu \frac{3\lambda + \mu}{\lambda + 2\mu}$. Substituting
  $\lambda = \frac{L^2}{15}(\bar{k}_\eta - 4\bar{k}_\tau)$ and
  $\mu = \frac{L^2}{15}(\bar{k}_\eta + 6\bar{k}_\tau)$ into $\mu \frac{3\lambda + 2\mu}{\lambda + \mu}$
  reproduces the printed right-hand side $\frac{L^2\bar{k}_\eta(\bar{k}_\eta + 6\bar{k}_\tau)}{6(\bar{k}_\eta + \bar{k}_\tau)}$
  (and matches the inversion in eq. (34), line `600`), whereas
  the printed Lamé quotient gives a distinct value.
- **Formalization**:
  - Literal printed definition: `Papers.arxiv_2506_14932.young3DOfLamePrinted`
  - Disproof theorem: `Papers.arxiv_2506_14932.erratum_young3DOfLamePrinted_ne`
    (`Papers/arxiv_2506_14932/Isotropic3D.lean`), showing disagreement with `young3D 5 1 1` under
    both `lameMu3D` and `lameMu3DPrinted`, with `0 < lameLambda3D 5 1 1` and `0 < lameMu3D 5 1 1`.
  - Repaired definition & theorem: `Papers.arxiv_2506_14932.young3DOfLame` and
    `Papers.arxiv_2506_14932.young3DOfLame_eq`.
  - Non-vacuity witness: `Papers.arxiv_2506_14932.nonvacuity_isotropic3D`.

---

### 4. Index Tuple $\mathbb{D}_{212222}$ vs $\mathbb{D}_{212111}$ in Appendix Group $d_2$

- **Source location**: `ZAMM_correction_paper_am.tex:676`
  (Appendix, second group $d_2$, `arXiv:2506.14932v1`).
- **Printed statement**: Line `676` lists $\mathbb{D}_{212222}$ among the 24 components equal to
  $d_2 = \frac{L^4}{1680}(3\bar{k}_\eta + 16\bar{k}_\tau)$.
- **Discrepancy and sharp repair**: The index tuple `(2, 1, 2, 2, 2, 2)` contains index `1` once
  and index `2` five times (odd multiplicity), so $\mathbb{D}_{212222} = 0$ identically. Comparing
  the 2D $d_2$ list (`ZAMM_correction_paper_am.tex:500`) and the cyclic partner tuples in lines
  `675–677` (`122111`, `133111`, `233222`, `313111`, `323222`), the intended 24th component in the
  $d_2$ family is $\mathbb{D}_{212111}$ (i.e. `(1, 0, 1, 0, 0, 0)` in `Fin 3`).
- **Formalization**:
  - Disproof theorem: `Papers.arxiv_2506_14932.erratum_stiffnessD3D_212222_ne`
    (`Papers/arxiv_2506_14932/Appendix3D.lean`), proving `stiffnessD3D 5 1 1 1 0 1 1 1 1 = 0`,
    `stiffnessD3D 5 1 1 1 0 1 1 1 1 ≠ d3D_2 5 1 1`, and
    `stiffnessD3D 5 1 1 1 0 1 0 0 0 = d3D_2 5 1 1`.
  - Repaired list & theorems: `Papers.arxiv_2506_14932.appendixGroup2Indices3D`,
    `Papers.arxiv_2506_14932.stiffnessD3D_appendix_group2`, and
    `Papers.arxiv_2506_14932.stiffnessD3D_all_729_classification`.
  - Non-vacuity witness: `Papers.arxiv_2506_14932.nonvacuity_appendix3D`.

---

### 5. Inverted Factor `3` in Appendix Group $d_5$ (`3 d₅` vs `\frac{1}{3} d₅`)

- **Source location**: `ZAMM_correction_paper_am.tex:709-714`
  (Appendix, fifth group $d_5$, `arXiv:2506.14932v1`).
- **Printed statement**: Lines `709–714` equate `3 d_5` to $\mathbb{D}_{112233}$ and 47 sibling
  components containing two `1`s, two `2`s, and two `3`s, with line `718` defining
  $d_5 = \frac{L^4}{560}(\bar{k}_\eta - 32\bar{k}_\tau)$.
- **Discrepancy and sharp repair**: By Section 6 (eq. (45), line `635`),
  $\mathbb{D}_{112233} = \frac{L^4}{1680}(\bar{k}_\eta - 32\bar{k}_\tau)$, whereas
  $\mathbb{D}_{221122} = \frac{L^4}{560}(\bar{k}_\eta - 32\bar{k}_\tau) = d_5$ (eq. (44),
  line `634`). Consequently,
  $$\frac{1}{3} d_5 = \mathbb{D}_{112233} = \dots, \qquad\text{equivalently } d_5 = 3\mathbb{D}_{112233},$$
  rather than $3 d_5 = \mathbb{D}_{112233}$.
- **Formalization**:
  - Disproof theorem: `Papers.arxiv_2506_14932.erratum_stiffnessD3D_three_d5_ne`
    (`Papers/arxiv_2506_14932/Appendix3D.lean`), proving
    `3 * d3D_5 5 1 1 ≠ stiffnessD3D 5 1 1 0 0 1 1 2 2` and
    `(1 / 3 : ℝ) * d3D_5 5 1 1 = stiffnessD3D 5 1 1 0 0 1 1 2 2`.
  - Repaired theorems: `Papers.arxiv_2506_14932.stiffnessD3D_appendix_group5_third` and
    `Papers.arxiv_2506_14932.stiffnessD3D_all_729_classification`.
  - Non-vacuity witness: `Papers.arxiv_2506_14932.nonvacuity_appendix3D`.
