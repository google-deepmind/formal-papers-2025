# Formalization of `arXiv:2512.04479v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Arnav Gupta, *"Irreversibility condition and stability of
equilibria in the inverse-deformation approach to fracture"* (`arXiv:2512.04479v2`), covering
Sections 2–5 together with explicit counterexamples to minor display discrepancies in the preprint
(`## Formalization Notes`) and full stability verifications for concrete broken-equilibrium
witnesses. All results are proved unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external axioms.

## Source & Attribution

- **Title**: *Irreversibility condition and stability of equilibria in the inverse-deformation approach to fracture*
- **Author(s)**: Arnav Gupta
- **Copyright**: Copyright © 2026 Arnav Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.04479 (`arXiv:2512.04479v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Numerical Artifacts Note

- **Canonical carriers**: Inverse deformations $h \in H^2(0, \lambda)$ are carried by `BarH2 lam`
  (`Defs.lean`), built directly on `TauCeti.Wkp` / `TauCeti.W1p`, `PaperLib.Analysis.Sobolev`
  (`OneDimensionalHigher`, `IntervalWirtinger`), and `PaperLib.Analysis.Variational`
  (`SmoothCutoffTrace`, `DirectMethod`), with witness stability proved via
  `TauCeti.Analysis.Fourier.Wirtinger` and equilibrium measures represented via
  `TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact`.
- **Source discrepancy notes**: Two minor display typos (Eq. (2.7) and Eq. (4.2)) in
  `1D_Dissipation.tex` (`arXiv:2512.04479v2`) are refuted literally
  via explicit counterexamples under standard Lean axioms and repaired, alongside faithful
  formalization notes on Eq. (5.1), `HasNondegenerateCracks`, and the finite-element quadratic
  form; see `## Formalization Notes` below.
- **Section 5 computational runs & plots**: Section 5 ("Numerical stability results using Criterion
  2", `1D_Dissipation.tex` lines 807–903) reports numerical continuation runs for branches
  $n = 1, \dots, 6$ at $\varepsilon = 0.1$ with $N = 600/n$ elements and plots in `energy_2.png`,
  `stress_2.png`, `n1to4.png`, and `n5to6.png`. Those empirical solver runs and graphics are
  computational artifacts rather than mathematical proofs; all analytical and finite-element
  content of Section 5 (fixed-domain rescaling, Eq. (5.1) in both direct and normalized forms,
  Kuhn–Tucker complementarity, $2/n$-periodic extensions, the Section 5.2 rescaled second variation,
  element-wise cubic Hermite interpolation, exact Gram quadratic form identity
  `rescaledSecondVariation_hermiteReducedVariation_eq_quadForm`, sinusoidal eigenmodes, exact
  critical loads $\lambda_n(\varepsilon)$ and verified bracket $\lambda_1(0.1) \in (1.5162, 1.5163)$,
  irreversible branch locking, and constant-energy right-end crack extension) is formalized
  directly.

## Module Architecture

`Papers/arxiv_2512_04479.lean` exports all 27 modules in `namespace Papers.arxiv_2512_04479`:

1. **`Defs.lean`** — Brittle potentials (`IsBrittlePotential`, `lennardJonesPotential`,
   `benchmarkPotential`), inverse potentials (`invPotential`, `IsSmoothInversePotential`,
   `invStress`, `invModulus`), Shield equivalence (`shield_change_of_variables`), `BarH2 lam`,
   `admissibleSet` (+ Eq. (2.7) counterexample `admissibleSet_typo_empty_of_one_lt`),
   fracture loci (`brokenSet`, `goodSet`, `crackFaces`, `HasNondegenerateCracks`, `jumpAt`,
   `crackSet`), equilibrium formulations (`firstVariation`, `IsEquilibrium`, `IsMeasureEquilibrium`),
   and variation/stability spaces (`admissibleVariationsOne`, `admissibleVariations`,
   `reducedVariations`, `secondVariation`, `IsLocallyStable`, `IsUnrestrictedLocalMin`).
2. **`ExternalWork.lean`** — Inverse-deformation chain rules (`contDiffOn_inv_Icc` through third
   order), forward regularized energy equivalence (`forwardRegEnergy_eq_invEnergy`), forward linear
   momentum balance (Eq. (2.28)), inverse Cauchy stress (`invCauchyStress`), and boundary external
   work (`externalWorkForward_eq_inverse`, `externalWorkForward_eq_inverse_of_momentum_balance`).
3. **`MeasureEquilibrium.lean`** — Proposition 2.1:
   `isEquilibrium_iff_exists_measureEquilibrium` via Riesz–Markov–Kakutani, plus `homogeneousBar`
   equilibrium verification.
4. **`GlobalRegularity.lean`** — Du Bois–Reymond integration (`duBoisReymondConst`), atomlessness of
   the equilibrium measure $\mu$, global $C^2([0, \lambda])$ regularity
   (`contDiffOn_two_Icc_of_isEquilibrium`), and natural/broken-set curvature vanishing
   ($h''(0) = h''(\lambda) = 0$ and $h'' = 0$ on $\mathcal{B}_h$).
5. **`CrackRegularity.lean`** — Proposition 2.2
   (`contDiffOn_four_goodSet_of_isEquilibrium`, fourth-order ODE Eq. (2.16)), broken-set measure
   density (`measureDensity`, `duBoisReymondConst_lt_invStress_zero`), and Theorem 2.1 (Eq. (2.18):
   `jumpAt_iteratedDeriv_three_ne_zero`, `jumpAt_measureDensity_ne_zero`).
6. **`QuasistaticEnergyRate.lean`** — Inverse Cauchy stress constancy (Eq. (2.31)),
   moving-endpoint subinterval energy rate (`deriv_subintervalInvEnergy`), and reciprocal strain
   time derivative (`hasDerivAt_one_div_strain_along`).
7. **`QuasistaticDissipation.lean`** — Measure-equilibrium energy rate (Eq. (3.8)), external power
   (`invBoundaryWorkRate`, `invBoundaryWorkRate_eq_externalPower_of_strainRate`,
   `externalPower_eq_invBoundaryWorkRate`, `externalPower_eq_externalWorkForward`), and crack
   dissipation identity (`dissipationRate_eq_jump_measureDensity_mul_materialVelocity`).
8. **`Irreversibility.lean`** — Sections 3.2–3.4: vanishing material crack velocity $V = 0$ for end
   and internal cracks, irreversibility $\Gamma(s) \subseteq \Gamma(t)$ (Eq. (3.19)), and
   admissible variations (`admissibleVariations_of_irreversible_family`).
9. **`RescaledVariational.lean`** — Fixed-domain rescaling $u(s) = h(\lambda s) - s$ on $[0, 1]$,
   direct and normalized Eq. (5.1) (`rescaled_measure_eulerLagrange`,
   `rescaled_measure_eulerLagrange_normalized`), Kuhn–Tucker complementarity, and $2/n$-periodic
   odd/even extensions.
10. **`HermiteFiniteElement.lean`** — Rescaled reduced variations $\mathcal{S}^2_u$, Section 5.2
    rescaled second variation, element-wise cubic Hermite interpolation (`hermiteInterp`,
    `invDefVal_hermiteInterp_eq_on_elem`, `invDefStrain_hermiteInterp_eq_on_elem`,
    `invDefCurv_hermiteInterp_eq_on_elem_ae`), and exact Gram quadratic form identity
    `rescaledSecondVariation_hermiteReducedVariation_eq_quadForm`.
11. **`RescaledBifurcation.lean`** — Sinusoidal eigenmodes (`homogeneousSinMode`), analytical critical
    load `homogeneousCriticalLoad`, certified numerical bracket
    `homogeneousCriticalLoad_benchmark_one_mem_Ioo` ($\lambda_1(0.1) \in (1.5162, 1.5163)$),
    irreversible branch locking, and constant-energy crack opening (`rightEndCrackExtension`).
12. **`SecondOrderTaylor.lean`** — Bilinear second variation `secondVariationBilin`, uniform and
    pointwise Fréchet Taylor remainder bounds (`invEnergy_second_order_taylor`), and Eq. (4.2)
    half-prefactor counterexample `not_frechet_taylor_without_half`.
13. **`StabilityGluing.lean`** — Piecewise $H^2$ gluing, single-interval restriction, good-set
    components, and $H^2 \cap H^1_0$ Poincaré bound.
14. **`HardyCutoffs.lean`** — Smooth quintic $C^2$ cutoffs, weak Leibniz rule, and 1D Hardy collar
    $L^2$ bounds.
15. **`HardyApproximation.lean`** — Good-set compact exhaustion, density in $\mathcal{S}^2_h$ of
    variations vanishing near $\mathcal{B}_h$ (`exists_supported_goodSet_approx`), and bilinear
    second-variation boundedness.
16. **`CriterionOneApproximation.lean`** — Density in $\{\eta \in \mathcal{V}^1_h : \eta' = 0 \text{ on } \mathcal{B}_h\}$
    of variations whose strain $\eta'$ vanishes near $\mathcal{B}_h$
    (`exists_supported_strain_goodSet_approx`), supporting Theorem 4.1.
17. **`CriterionOneInstability.lean`** — Proposition 4.1: explicit negative
    second-variation direction in $\mathcal{V}^1_h$
    (`exists_neg_secondVariation_admissibleOne_of_internal_crack`) and Criterion 1 instability of
    equilibria with an internal crack (`not_isUnrestrictedLocalMin_of_internal_crack`,
    `not_isUnrestrictedLocalMin_of_exists_internal_crack`).
18. **`SobolevCompactness.lean`** — Rellich–Kondrachov $H^2(0, \lambda) \hookrightarrow C^1([0, \lambda])$
    compactness (`tendsto_subseq_barH2_compactness`) and sequential weak lower semicontinuity of
    $\delta^2 E^*_\varepsilon$.
19. **`StabilityCore.lean`** — Theorem 4.1 (both necessary and sufficient directions
    over $\mathcal{V}^1_h$: `secondVariation_nonneg_of_isUnrestrictedLocalMin` and
    `isUnrestrictedLocalMin_of_pos_secondVariation`), Theorem 4.2 (Criterion 2),
    and Corollary 4.1.
20. **`TranslationFamily.lean`** — Translational zero mode $\xi_G$ (`unbrokenTranslationMode`),
    second-variation shift identity Eq. (4.19), fourth-order operator $A$ (`fourthOrderStabOp`),
    and single-component translated family $T(\theta)$ (`translationFamily`) with energy/crack-set
    invariance and injectivity.
21. **`BrokenWitnesses.lean`** — Explicit $C^2(\mathbb{R})$ brittle potential (`smoothCrackPotential`,
    `smoothCrackInvPotential`) and closed-form nondegenerate broken equilibrium witnesses
    `rightEndCrackBar` ($\lambda = 5$) and `internalComponentBar` ($\lambda = 6$).
22. **`TranslationEquilibrium.lean`** — Variational identity Eq. (4.22)
    (`firstVariation_translationFamily_sub_eq`), equilibrium preservation
    `isEquilibrium_translationFamily`, Fréchet differentiability $T'(0) = -\xi_G$, and non-isolation
    of broken equilibria (Theorem 4.3).
23. **`MultiTranslation.lean`** — Multi-component translation family `multiTranslationFamily` over
    finitely many interior unbroken intervals $(r_i, s_i)$, with equilibrium preservation, continuity,
    injectivity, and $L^2$-distance derivative formulas.
24. **`TranslationConvergence.lean`** — Uniform variation approximation along convergent $H^2$
    sequences, continuity of the $L^2$ projection objective, and orthogonality convergence limits.
25. **`MultiTranslationCrackLimit.lean`** — Uniform crack-face vanishing Condition (B) along
    multi-component translated equilibrium sequences (`crackFace_limit_zero_multi`).
26. **`TranslationStability.lean`** — Theorem 4.4:
    `isLocallyStable_of_perp_translationMode_pos_secondVariation` and its component-wise version
    `isLocallyStable_of_component_perp_pos_secondVariation`.
27. **`WitnessStability.lean`** — Wirtinger-inequality proofs that both nondegenerate broken
    equilibrium witnesses are locally stable under irreversibility (`isLocallyStable_rightEndCrackBar`
    and `isLocallyStable_internalComponentBar`), together with the unrestricted minimizer witness
    `homogeneousBar_isUnrestrictedLocalMin_unit`.

## Source Correspondence

| Source Item (`1D_Dissipation.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2.1: Constitutive hypotheses, Shield equivalence (Eqs. (2.2)–(2.4)) | `Defs.lean` | `IsBrittlePotential`, `invPotential`, `IsSmoothInversePotential`, `shield_change_of_variables`, `lennardJonesPotential`, `benchmarkPotential` |
| Sec. 2.1–2.2: Inverse kinematics & variational equilibria (Eqs. (2.5)–(2.7), (2.10), (2.11)) | `Defs.lean` | `BarH2`, `admissibleSet`, `admissibleSet_typo_empty_of_one_lt`, `brokenSet`, `goodSet`, `crackFaces`, `HasNondegenerateCracks`, `IsEquilibrium`, `IsMeasureEquilibrium` |
| Sec. 2.2, Proposition 2.1 | `MeasureEquilibrium.lean`, `GlobalRegularity.lean` | `isEquilibrium_iff_exists_measureEquilibrium`, `duBoisReymondConst`, `measure_singleton_eq_zero_of_isMeasureEquilibrium`, `contDiffOn_two_Icc_of_isEquilibrium`, `iteratedDeriv_two_zero_of_isEquilibrium`, `iteratedDeriv_two_lam_of_isEquilibrium` |
| Sec. 2.2, Proposition 2.2 (Eq. (2.16)) | `CrackRegularity.lean` | `measure_eq_zero_of_subset_goodSet`, `contDiffOn_four_goodSet_of_isEquilibrium`, `iteratedDeriv_four_ode_on_goodSet` |
| Sec. 2.2, Theorem 2.1 (Eq. (2.18)) | `CrackRegularity.lean` | `measureDensity`, `duBoisReymondConst_lt_invStress_zero`, `jumpAt_iteratedDeriv_three_eq_neg_jumpAt_measureDensity`, `jumpAt_iteratedDeriv_three_ne_zero`, `jumpAt_measureDensity_ne_zero` |
| Sec. 2.3: Linear momentum balance & boundary work (Eqs. (2.28)–(2.30), (2.32)) | `ExternalWork.lean` | `forwardRegEnergy_eq_invEnergy`, `forwardFirstVariation_ibp_unit`, `invCauchyStress`, `externalWorkForward_eq_inverse`, `externalWorkForward_eq_inverse_of_momentum_balance` |
| Sec. 3.1: Stress constancy & moving-domain rate (Eqs. (2.31), (3.4)–(3.17)) | `QuasistaticEnergyRate.lean`, `QuasistaticDissipation.lean` | `invCauchyStress_const_on_goodSet`, `deriv_subintervalInvEnergy`, `hasDerivAt_one_div_strain_along`, `invBoundaryWorkRate_eq_externalPower_of_strainRate`, `externalPower_eq_invBoundaryWorkRate`, `dissipationRate_eq_jump_measureDensity_mul_materialVelocity` |
| Secs. 3.2–3.4: Vanishing crack velocity & irreversibility (Eqs. (3.19), (4.5)) | `Irreversibility.lean` | `rightEndCrack_materialVelocity_eq_zero`, `leftEndCrack_materialVelocity_eq_zero`, `internalCrack_materialVelocity_eq_zero`, `crackSet_mono_of_zero_materialVelocity`, `crackSet_mono_of_entropic_admissibility`, `admissibleVariations_of_irreversible_family` |
| Sec. 4.1: Fréchet Taylor (Eqs. (4.1)–(4.2)), variation spaces (Eqs. (4.3), (4.5)) | `Defs.lean`, `SecondOrderTaylor.lean` | `admissibleVariationsOne`, `admissibleVariations`, `reducedVariations`, `secondVariationBilin`, `invEnergy_second_order_taylor_uniform`, `invEnergy_second_order_taylor`, `not_frechet_taylor_without_half` |
| Sec. 4.2, Theorem 4.1 (Criterion 1) | `HardyCutoffs.lean`, `CriterionOneApproximation.lean`, `StabilityCore.lean` | `exists_supported_strain_goodSet_approx`, `secondVariation_nonneg_of_isUnrestrictedLocalMin`, `isUnrestrictedLocalMin_of_pos_secondVariation` |
| Sec. 4.2, Proposition 4.1 | `CriterionOneInstability.lean` | `exists_neg_secondVariation_admissibleOne_of_internal_crack`, `not_isUnrestrictedLocalMin_of_internal_crack`, `not_isUnrestrictedLocalMin_of_exists_internal_crack` |
| Sec. 4.3, Theorem 4.2 (Criterion 2) & Corollary 4.1 | `HardyApproximation.lean`, `StabilityGluing.lean`, `SobolevCompactness.lean`, `StabilityCore.lean` | `exists_supported_goodSet_approx`, `tendsto_subseq_barH2_compactness`, `secondVariation_le_liminf_of_tendsto_compact`, `isLocallyStable_of_pos_secondVariation_reduced`, `isLocallyStable_of_pos_secondVariation_admissible`, `isLocallyStable_of_component_pos_secondVariation` |
| Sec. 4.3, Eq. (4.19) (translational zero-mode shift identity) | `TranslationFamily.lean` | `unbrokenTranslationMode`, `fourthOrderStabOp` |
| Sec. 4.3, Theorem 4.3 (Eqs. (4.20)–(4.23)) | `TranslationFamily.lean`, `TranslationEquilibrium.lean` | `translationFamily`, `firstVariation_translationFamily_sub_eq`, `isEquilibrium_translationFamily`, `hasDerivAt_translationFamily_zero`, `not_isolated_equilibrium_of_translationFamily` |
| Sec. 4.3, Theorem 4.4 | `MultiTranslation.lean`, `TranslationConvergence.lean`, `MultiTranslationCrackLimit.lean`, `TranslationStability.lean` | `multiTranslationFamily`, `crackFace_limit_zero_multi`, `isLocallyStable_of_perp_translationMode_pos_secondVariation`, `isLocallyStable_of_component_perp_pos_secondVariation` |
| Sec. 5.1–5.2: Rescaling (Eq. (5.1)), periodic extensions, Section 5.2 Hermite FE rescaled second variation & Gram quadratic form | `RescaledVariational.lean`, `HermiteFiniteElement.lean` | `rescaleToUnit`, `rescaled_measure_eulerLagrange`, `rescaled_measure_eulerLagrange_normalized`, `rescaled_kuhn_tucker_complementarity`, `oddPeriodicExt`, `evenPeriodicExt`, `rescaledSecondVariation_rescaleToUnit`, `hermiteInterp`, `rescaledSecondVariation_hermiteReducedVariation_eq_quadForm` |
| Sec. 5.3: Bifurcation load, locking, crack extension | `RescaledBifurcation.lean` | `homogeneousCriticalLoad`, `rescaledSecondVariation_homogeneousCriticalLoad_eq_zero`, `homogeneousCriticalLoad_benchmark_one_mem_Ioo`, `not_irreversible_transition_of_strictly_smaller_crackSet`, `rightEndCrack_extension_isEquilibrium_and_same_energy` |
| Non-vacuity witnesses for broken & unrestricted stability | `BrokenWitnesses.lean`, `WitnessStability.lean` | `rightEndCrackBar`, `internalComponentBar`, `isLocallyStable_rightEndCrackBar`, `isLocallyStable_internalComponentBar`, `homogeneousBar_isUnrestrictedLocalMin_unit` |

## Formalization Notes

During formalization of `1D_Dissipation.tex` (`arXiv:2512.04479v2`),
two minor typographical discrepancies in display equations were identified, refuted literally under
standard Lean axioms, and repaired, and three structural / convention alignments between the source
prose and the Lean formulation are documented below. None of these items alters any theorem or
proposition in the paper.

### 1. Swapped Endpoint Label in Admissible Set Eq. (2.7) (`1D_Dissipation.tex:252–253`, `arXiv:2512.04479v2`)

- **Printed text**: Equation (2.7) defines the admissible set as
  $\mathcal{K} := \{h \in \mathcal{H} : h(0) = 0,\, h(1) = \lambda,\, h' \ge 0\}$.
- **Mathematical note**: For inverse deformations $h : \Omega^* = [0, \lambda] \to \Omega = [0, 1]$,
  the boundary condition stated earlier in Eq. (2.5) (`1D_Dissipation.tex:229`) and used
  throughout Sections 2–5 is $h(\lambda) = 1$, not $h(1) = \lambda$. Whenever $\lambda > 1$, the
  codomain condition $h([0, \lambda]) \subseteq [0, 1]$ makes $h(1) = \lambda$ impossible, rendering
  the literal set empty.
- **Formalization & refutation**:
  - Emptiness of the literal printed set for $\lambda > 1$:
    `Papers.arxiv_2512_04479.admissibleSet_typo_empty_of_one_lt` (`Defs.lean`).
  - Repaired definition using $h(\lambda) = 1$ from Eq. (2.5):
    `Papers.arxiv_2512_04479.admissibleSet` and `admissibleSet_nonempty` (`Defs.lean`).

### 2. Omitted Factor `1/2` in Second-Order Taylor Expansion Eq. (4.2) (`1D_Dissipation.tex:554–556`, `arXiv:2512.04479v2`)

- **Printed text**: Equation (4.2) in Section 4.1 writes
  $E^*_\varepsilon[\lambda, h + \alpha\eta] - E^*_\varepsilon[\lambda, h] =
  \alpha \delta E^*_\varepsilon[\lambda, h; \eta] +
  \alpha^2 \delta^2 E^*_\varepsilon[\lambda, h; \eta, \eta] + o(\|\alpha\eta\|^2)$.
- **Mathematical note**: Since `secondVariation` (Eq. (4.1), `1D_Dissipation.tex:550–552`) defines
  the unscaled quadratic form
  $\delta^2 E^*_\varepsilon[\lambda, h; \eta, \eta] =
  \int_0^\lambda (\varepsilon^2 (\eta'')^2 + \mathcal{M}^*(h')(\eta')^2)\,dy$, the second-order
  Taylor term carries the prefactor $\frac{1}{2}$:
  $\frac{1}{2}\alpha^2 \delta^2 E^*_\varepsilon[\lambda, h; \eta, \eta]$. Theorem 4.1
  and Theorem 4.2 are unaffected because $\frac{1}{2} > 0$.
- **Formalization & refutation**:
  - Counterexample on `homogeneousBar` with `benchmarkInvPotential` and $\eta(y) = y(1-y)$:
    `Papers.arxiv_2512_04479.not_frechet_taylor_without_half` (`SecondOrderTaylor.lean`).
  - Repaired uniform and pointwise second-order Taylor remainder theorems:
    `invEnergy_second_order_taylor_uniform` and `invEnergy_second_order_taylor`
    (`SecondOrderTaylor.lean`).

### 3. Direct vs. Normalized Lagrange Multiplier Scaling in Eq. (5.1) (`1D_Dissipation.tex:810–812`, `arXiv:2512.04479v2`)

- **Printed text**: Equation (5.1) in Section 5.1 writes
  $\int_0^1 \{\varepsilon^2 u''\phi'' + \lambda^3 S^*((1 + u')/\lambda)\phi'\}\,ds =
  \lambda^4 \int_{\mathcal{B}_u} \{\mu\phi' + \zeta(u' + 1)\}\,ds$.
- **Mathematical note**: Under $y = \lambda s$, $dy = \lambda\,ds$, and
  $\psi'(y) = \phi'(s)/\lambda$, the direct pullback $\mu_{\mathrm{unrescaled}}(s) := \mu(\lambda s)$
  yields $\lambda^3 \int_{\mathcal{B}_u} \mu(\lambda s)\phi'(s)\,ds$ on the right-hand side
  (`rescaled_measure_eulerLagrange`), whereas normalizing the multiplier as
  $\tilde{\mu}(s) := \mu(\lambda s)/\lambda$ yields the printed factor $\lambda^4$
  (`rescaled_measure_eulerLagrange_normalized` in `RescaledVariational.lean`).

### 4. Interior Crack-Face Nondegeneracy (`HasNondegenerateCracks`) and Proposition 4.1

- **Mathematical note**: In Section 3.4 (`1D_Dissipation.tex:545`) and Section 4, nondegeneracy
  requires broken components to have positive length. In Lean, `HasNondegenerateCracks` (`Defs.lean`)
  explicitly packages the interior nondegenerate crack-face regime (`crackFaces_subset_Ioo` and every
  crack face bordering an open broken interval), which yields
  `finite_crackFaces_of_hasNondegenerateCracks` and the variation space equality
  `admissibleVariations_eq_reducedVariations` ($\mathcal{V}_h^2 = \mathcal{S}_h^2$). For
  Proposition 4.1 (`1D_Dissipation.tex:594–630`), the source proof discusses two
  maxima $r, s \in \mathcal{G}_h$ of $h'$ with reference to `[RHA]`; in `CriterionOneInstability.lean`,
  `exists_neg_secondVariation_admissibleOne_of_internal_crack` establishes the same instability
  directly for any equilibrium with an internal crack $[y_1, y_2] \subset (0, \lambda)$ separating
  two unbroken components by constructing an explicit $C^2$ endpoint-shift variation in
  $\mathcal{V}_h^1$ (using $h''(y_1) = h''(y_2) = 0$) without invoking `[RHA]`.

### 5. Exact Finite-Element Gram Quadratic Form Identity (`HermiteFiniteElement.lean`)

- **Mathematical note**: `HermiteFiniteElement.lean` proves exact element-wise cubic Hermite
  interpolation (`invDefVal_hermiteInterp_eq_on_elem`, `invDefStrain_hermiteInterp_eq_on_elem`,
  `invDefCurv_hermiteInterp_eq_on_elem_ae`) and the exact algebraic identity between the rescaled
  second variation of any reduced Hermite variation and the discrete Gram quadratic form
  (`rescaledSecondVariation_hermiteReducedVariation_eq_quadForm`, corresponding to the Section 5.2
  rescaled second variation at `1D_Dissipation.tex:830–832`). The Section 5.2 observation
  (`1D_Dissipation.tex:848–850`) that the finite-element matrix $G(U)$ exhibits $P$ zero eigenvalues
  corresponds to the continuum translational nullspace of Theorem 4.4 when the discrete nodal broken
  set resolves the continuum broken intervals.
