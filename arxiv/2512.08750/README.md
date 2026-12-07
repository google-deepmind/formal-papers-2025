# Vacuum Energy and Topological Mass in Interacting Elko and Scalar Field Theories

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of `arXiv:2512.08750v3` (*Vacuum Energy and Topological Mass in Interacting Elko and Scalar Field Theories*).

## Formalization Notes

All references below are to the compiled TeX manuscript `Elko-Dirichlet-Dirichlet-v9.tex` (`arXiv:2512.08750v3`, *Vacuum Energy and Topological Mass in Interacting Elko and Scalar Field Theories*).

1. **Missing $1/2$ factor on $m_{\mathrm{R}}^2 \Phi^2$ in Eq. `(v0)` (lines 287–291)**:
   - *Printed statement*: $V^{(0)}(\bar{\Psi}, \Psi, \Phi) = m_{\mathrm{E}}^2 \bar{\Psi}\Psi + m_{\mathrm{R}}^2 \Phi^2 + \frac{\lambda_\varphi}{4!}\Phi^4 + g\Phi^2\bar{\Psi}\Psi + \xi$.
   - *Formalization note*: The scalar mass term in the action $S_{\mathrm{R}}$ (line 240), unrenormalized effective potential `(ve01)` (line 675), renormalization condition `(rc14.5.2)`, and renormalized potentials `(vr01)` and `(re0.1)` all carry the factor $\frac{1}{2} m_{\mathrm{R}}^2 \Phi^2$. Without $\frac{1}{2}$, $\left.\frac{d^2 V^{(0)}}{d\Phi^2}\right|_{v} = 2 m_{\mathrm{R}}^2 \neq m_{\mathrm{R}}^2$ whenever $m_{\mathrm{R}} \neq 0$.
   - *Formalized counterexample & repair*: `erratum_v0_scalar_mass_ne` and `iteratedDeriv_two_treeLevelPotentialReal` (`Papers/arxiv-2512.08750/ActionAndGrassmann.lean`).

2. **Denominator `54` instead of `64` in $C_4$ of Eq. `(rcon)` (lines 751–753)**:
   - *Printed statement*: $C_4 = -\frac{g m_{\mathrm{R}}^2}{32\pi^2} - \frac{4 m_{\mathrm{R}}^2 g}{54\pi^2}\bigl[\ln(m_{\mathrm{R}}^2/\beta^2) - \frac{3}{2}\bigr]$.
   - *Formalization note*: Appendix A Eq. `(re1.0)` (lines 1267–1269) correctly has $2^6 \pi^2 = 64 \pi^2$, under which the two terms combine cleanly to $C_4 = -\frac{g m_{\mathrm{R}}^2}{16\pi^2}\bigl[\ln(m_{\mathrm{R}}^2/\beta^2) - 1\bigr]$ and satisfy $\left.\frac{d^2 V_{\mathrm{eff}}}{d\Psi\,d\bar{\Psi}}\right|_v = m_{\mathrm{E}}^2$. Substituting $54\pi^2$ violates this renormalization condition (for instance at $m_{\mathrm{R}} = 1, g = 1, \beta = 1$, leaving a residual $\frac{5}{288\pi^2}$).
   - *Formalized counterexample & repair*: `erratum_rcon_C4_denom54`, `renormC4_eq_appendix`, and `derivPsiBarPsi_minkowskiEffectivePotential_zero_iff` (`Papers/arxiv-2512.08750/Renormalization.lean`).

3. **Spurious $-3/2$ inside $C_5$ in Eqs. `(rcon)` (lines 754–756) and `(re1.1)` (lines 1274–1276)**:
   - *Printed statement*: $C_5 = -\frac{g \lambda_\varphi}{32\pi^2}\bigl[\ln(m_{\mathrm{R}}^2/\beta^2) - \frac{3}{2}\bigr]$.
   - *Formalization note*: In the $\Phi^2 \bar{\Psi}\Psi$ coefficient of the Minkowski scalar loop, expanding $M_g^4 \bigl[\ln(M_g^2/\beta^2) - \frac{3}{2}\bigr]$ to first order in $\bar{\Psi}\Psi$ cancels the $-\frac{3}{2}$ against $\frac{M_g^4}{64\pi^2} \cdot \frac{2g\bar{\Psi}\Psi}{M_g^2}$, leaving $\frac{g(m_{\mathrm{R}}^2 + \frac{\lambda_\varphi}{2}\Phi^2)}{16\pi^2}\bigl[\ln\frac{m_{\mathrm{R}}^2 + \frac{\lambda_\varphi}{2}\Phi^2}{\beta^2} - 1\bigr]$. Differentiating twice in $\Phi$ at $\Phi = 0$ gives $2g + 2 C_5 + \frac{g\lambda_\varphi}{16\pi^2}\ln\frac{m_{\mathrm{R}}^2}{\beta^2}$, so $\left.\frac{d^4 V_{\mathrm{eff}}}{d\Phi^2 d\Psi d\bar{\Psi}}\right|_v = 2g$ requires $C_5 = -\frac{g\lambda_\varphi}{32\pi^2}\ln\frac{m_{\mathrm{R}}^2}{\beta^2}$ without $-\frac{3}{2}$; keeping $-\frac{3}{2}$ shifts the mixed derivative to $2g + \frac{3g\lambda_\varphi}{32\pi^2} \neq 2g$ whenever $g\lambda_\varphi \neq 0$.
   - *Formalized counterexample & repair*: `erratum_rcon_C5_spurious_three_halves` and `iteratedDeriv_two_minkowskiPotentialBilin_iff` (`Papers/arxiv-2512.08750/Renormalization.lean`).

4. **Unexpanded $M_g^2$ inside two $\Phi$-polynomial logarithms of Eq. `(vr01)` (lines 765–770) and Appendix A (lines 1288–1294)**:
   - *Printed statement*: In the $\frac{\lambda_\varphi^2 \Phi^4}{256\pi^2}\bigl[\ln(M_g^2/m_{\mathrm{R}}^2) - \frac{3}{2}\bigr]$ and $\frac{\lambda_\varphi m_{\mathrm{R}}^2 \Phi^2}{64\pi^2}\bigl[\ln(M_g^2/m_{\mathrm{R}}^2) - \frac{1}{2}\bigr]$ terms of $V_{\mathrm{eff}}^{\mathrm{ren}}$, $M_g^2 = m_{\mathrm{R}}^2 + \frac{\lambda_\varphi}{2}\Phi^2 + 2g\bar{\Psi}\Psi$ appears inside the logarithms even though the $\bar{\Psi}\Psi$ piece from the scalar loop has already been collected in the subsequent lines.
   - *Formalization note*: As written, expanding $\ln(M_g^2/m_{\mathrm{R}}^2)$ contributes an additional $\frac{3 g \lambda_\varphi}{64\pi^2}\Phi^2 \bar{\Psi}\Psi$, which matches the printed spurious $-\frac{3}{2}$ in $C_5$ and shifts $\left.\frac{d^4 V_{\mathrm{eff}}^{\mathrm{ren}}}{d\Phi^2 d\Psi d\bar{\Psi}}\right|_v$ to $2g + \frac{3 g\lambda_\varphi}{32\pi^2} \neq 2g$ whenever $g \lambda_\varphi \neq 0$. Replacing $M_g^2$ by $m_{\mathrm{R}}^2 + \frac{\lambda_\varphi}{2}\Phi^2$ in those two logarithms (with the corrected $C_5$) restores exact scale cancellation and all five renormalization conditions. At $v = (0,0,0)$, the vacuum energy, scalar mass condition, and Elko mass condition are unaffected.
   - *Formalized comparison & counterexample*: `printedRenorm_agrees_at_vacuum_and_mass_derivs`, `erratum_vr01_cross_coupling_ne`, and `renormMinkowskiPotential_satisfies_all_conditions` (`Papers/arxiv-2512.08750/Renormalization.lean`).

5. **Inverted prefactor in $\varepsilon_{\mathrm{E}}$ after Eq. `(de0.1)` (lines 840–842)**:
   - *Printed statement*: $\mathcal{E}(m_{\mathrm{R}} L) = \frac{E L^3 \pi^2}{A \varepsilon_{\mathrm{E}}} = 1 - \frac{L^2 m_{\mathrm{R}}^2}{8\varepsilon_{\mathrm{E}}}\sum_{j=1}^\infty j^{-2} K_2(2j m_{\mathrm{R}} L)$ with $\varepsilon_{\mathrm{E}} = \frac{1}{L^2 m_{\mathrm{E}}^2}\sum_{n=1}^\infty n^{-2} K_2(2 n m_{\mathrm{E}} L)$.
   - *Formalization note*: From Eq. `(ce01)`, $(E L^3 \pi^2) / A = L^2 m_{\mathrm{E}}^2 \sum n^{-2} K_2(2 n m_{\mathrm{E}} L) - \frac{L^2 m_{\mathrm{R}}^2}{8}\sum j^{-2} K_2(2 j m_{\mathrm{R}} L)$, so the second equality in `(de0.1)` and the large-$m_{\mathrm{R}} L$ limit $1$ displayed in Fig. 2 (`fig2.pdf`) hold for $\varepsilon_{\mathrm{E}} = L^2 m_{\mathrm{E}}^2 \sum_{n=1}^\infty n^{-2} K_2(2 n m_{\mathrm{E}} L)$; with the reciprocal factor $\frac{1}{L^2 m_{\mathrm{E}}^2}$, $(E L^3 \pi^2)/(A \varepsilon_{\mathrm{E}}) = L^4 m_{\mathrm{E}}^4 - \dots \neq 1 - \dots$ whenever $m_{\mathrm{E}} L \neq 1$.
   - *Formalized counterexample & repair*: `erratum_de01_dimlessElkoCoeff_ne` and `dimlessVacuumEnergy_eq` (`Papers/arxiv-2512.08750/VacuumEnergyAndMass.lean`).

6. **Missing factor `2` in intermediate Bessel arguments of Sec. IV B (lines 1014, 1022–1024)**:
   - *Printed statement*: Intermediate steps write $K_2(j M_g L)$ and $K_2(j M_\Phi L)$ without the factor $2$.
   - *Formalization note*: Eq. `(vr01)` (line 784) and the resulting topological mass Eq. `(me0.1)` (line 1030) carry $2 j M_g L$ and $2 j m_{\mathrm{R}} L$. Because $K_2$ is strictly decreasing on $(0, \infty)$, $K_2(M L) \neq K_2(2 M L)$ for all $M, L > 0$.
   - *Formalized counterexample & repair*: `erratum_secIVB_missing_two_k2_ne` and `derivPsiBarPsi_renormFinitePlatePotential_zero` (`Papers/arxiv-2512.08750/VacuumEnergyAndMass.lean`).

7. **Positivity condition `λ_φ > g` stated for $M^2(m_{\mathrm{R}} L)$ in Sec. IV C (lines 1103–1105)**:
   - *Printed statement*: Explaining the left panel of Fig. 4 (`fig4.pdf`), the prose writes that the curve is strictly positive "since $\lambda_\varphi > g$."
   - *Formalization note*: While Fig. 4 uses $g = 10^{-3}, \lambda_\varphi = 10^{-1}$ (which indeed gives $M^2 > 0$ because $\lambda_\varphi = 100 g > 16 g$), $\lambda_\varphi > g$ alone is insufficient in general: as $m_{\mathrm{E}}, m_{\mathrm{R}} \to 0^+$ with $m_{\mathrm{E}} = m_{\mathrm{R}}$, $L^2 m_{\mathrm{T}}^2 \to \frac{\lambda_\varphi - 16 g}{96}$, so any $g < \lambda_\varphi < 16 g$ produces negative $m_{\mathrm{T}}^2$ at small masses (for instance $g = 10^{-3}, \lambda_\varphi = 2 \cdot 10^{-3}, m_{\mathrm{E}} = 10^{-1}, m_{\mathrm{R}} = 10^{-3}, L = 1$). Conversely, whenever $0 < m_{\mathrm{R}} \le m_{\mathrm{E}}$ and $\lambda_\varphi \ge 16 g \ge 0$, $m_{\mathrm{T}}^2 > 0$.
   - *Formalized counterexample & sharp threshold*: `erratum_scalarTopMassSq_neg_concrete`, `tendsto_small_mass_scalarTopMassSq`, and `scalarTopMassSq_pos_of_le_mass_of_sixteen_mul_le` (`Papers/arxiv-2512.08750/VacuumEnergyAndMass.lean`).

8. **Mode-index multiplicity for `α` in Appendix B (lines 1330, 1372, 1379–1383)**:
   - *Printed statement*: Line 1330 describes $\alpha$ as running over four possibilities (two $S$ and two $A$ spinors), while Eqs. `(1372)` and `(vee1)` compute $-2 \sum_\alpha = -4$.
   - *Formalization note*: In the field expansion `(fe1)` (lines 1320–1328), the $S$ and $A$ spinors are already written explicitly as distinct terms; thus $\alpha$ ranges over the two helicity values ($\sum_{\alpha=1}^2 (-2\omega) = -4\omega$, giving $4 = 8 \cdot \frac{1}{2}$ times the real scalar zero-point energy, matching Eq. `(ce01)`), whereas summing literally over four values of $\alpha$ would give $-8\omega \neq -4\omega$.
   - *Formalized counterexample & derivation*: `erratum_appendixB_four_alpha_ne` and `elkoFockHamiltonian_vac_expectation` (`Papers/arxiv-2512.08750/VacuumEnergyAndMass.lean`).

## Source & Attribution

- **Title**: *Vacuum Energy and Topological Mass in Interacting Elko and Scalar Field Theories*
- **Author(s)**: A. J. D. Farias Junior, A. Smirnov, Herondy F. Santana Mota, E. R. Bezerra de Mello
- **Copyright**: Copyright © 2025 A. J. D. Farias Junior, A. Smirnov, Herondy F. Santana Mota, E. R. Bezerra de Mello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08750 (`arXiv:2512.08750v3`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, constructions, lemmas, propositions, and theorems from the compiled manuscript (`Elko-Dirichlet-Dirichlet-v9.tex`, `arXiv:2512.08750v3`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized pillars.

All declarations for the paper reside inside `namespace Papers.arxiv_2512_08750`. Numerical plot profiles in Figs. 2–5 are verified analytically via sign, monotonicity, small-mass, large-mass, and large-separation theorems rather than raw floating-point grid generation. Note also that the source switches notation in Sec. IV B and Appendix A from $m_{\mathrm{R}}$ to $m_{\mathrm{H}}$ (and between $\zeta_{\mathrm{E}}$ and $\zeta_\eta$), which is unified consistently as `m_R` throughout the Lean modules. See `## Formalization Notes` for typographical and statement discrepancies identified in the source preprint together with compiling counterexamples.

## Module Map

### Paper Modules (`Papers/arxiv-2512.08750/`)

- `Papers/arxiv-2512.08750.lean`: Root export module importing all four paper submodules.
- `Papers/arxiv-2512.08750/ActionAndGrassmann.lean`: Four-dimensional Euclidean spacetime `Spacetime4D` (`EuclideanSpace ℝ (Fin 4)`), Laplacian `euclideanBox`, Euclidean actions $S_{\mathrm{E}}$, $S_{\mathrm{R}}$, $S_{\mathrm{int}}$, background-field shifts $\varphi = \Phi + \rho$, rank-two Grassmann exterior superalgebra `ExteriorAlgebra ℝ (ℝ × ℝ)` with Berezin derivatives (`CliffordAlgebra.contractLeft` and `Superalgebra.exteriorAugmentation`), nilpotent square root/logarithm/Macdonald $K_2$ expansions, finite-mode spectral zeta-determinant identities, the `8 : 1` Elko-to-scalar one-loop ratio, and azimuthal $\mathcal{G}(\phi)$ trace cancellation.
- `Papers/arxiv-2512.08750/Renormalization.lean`: Minkowski ($L \to \infty$) effective potential, iff characterizations of all five renormalization constants $C_1, \dots, C_5$, auxiliary-scale ($\alpha, \beta$) cancellation in $V_{\mathrm{eff}}^{\mathrm{ren}}$, finite-plate convergence as $L \to \infty$, and counterexamples for printed discrepancies in Eqs. `(rcon)`, `(re1.1)`, and `(vr01)`.
- `Papers/arxiv-2512.08750/DirichletZeta.lean`: Dirichlet parallel-plate eigenmodes $\cos(k_\parallel \cdot x_\parallel) \sin(n\pi z / L)$ vanishing at $z = 0$ and $z = L$, $L^2$-orthogonality, exact $-\square + M^2$ eigenvalues, 3D Euclidean Gaussian evaluation, Schwinger–Gamma / Epstein–Hurwitz zeta reduction, meromorphic continuation `dirichletZetaCont` and its $s = 0$ value and derivative, and Grassmann finite-plate one-loop potentials.
- `Papers/arxiv-2512.08750/VacuumEnergyAndMass.lean`: One-loop Casimir vacuum energy per unit area (`ce01`), dimensionless energy (`de0.1`), two-loop corrections (`v2h`, `v2i`) via `renormDirichletZeta(1)`, massless scalar ($m_{\mathrm{R}} \to 0^+$) limits via $\zeta(4) = \pi^4/90$ and $\zeta(2) = \pi^2/6$, Elko (`me0.1`, `dtm0.1`) and real scalar (`dtm0.2`) topological squared masses via dominated termwise differentiation of $V_{\mathrm{eff}}^{\mathrm{ren}}$, sharp positivity threshold $\lambda_\varphi \ge 16 g$ for $m_{\mathrm{R}} \le m_{\mathrm{E}}$, small-mass limit $(\lambda_\varphi - 16 g)/96$, and Appendix B two-mode Jordan–Wigner CAR algebra and four-component Elko spinor orthonormality.

### Supporting Paper-Independent Mathematical Modules (`PaperLib/`)

- `PaperLib/Analysis/SpecialFunctions/ModifiedBessel/ComplexOrder.lean`: Complex-order Macdonald function `Complex.besselKOrder`, entire holomorphy in the order parameter, Basset–Macdonald representation, real power-weighted derivative identities (`hasDerivAt_sq_mul_besselK_two`, `hasDerivAt_mul_besselK_two_sqrt`), and convergence, decay, and holomorphy of modified Bessel Dirichlet-type series.
- `PaperLib/NumberTheory/Analytic/EpsteinHurwitz.lean`: Schwinger–Gamma integral representations, reciprocal Gamma derivative at $0$, one-sided Gaussian theta inversion, 1D inhomogeneous Epstein–Hurwitz zeta function `Complex.epsteinHurwitzZeta` and its analytic continuation `Complex.epsteinHurwitzZetaCont` via `besselKOrder`, and regularity of $\Gamma(s - 2)/\Gamma(s)$ at $s = 0$.

## Key Formalized Results

| Paper Reference | Formalized Declaration(s) |
|:--- |:--- |
| Sec. 2, Eqs. `(ac1)`, background shift | `totalAction_eq`, `scalarActionDensity_shift`, `intActionDensity_shift` |
| Sec. 2, Grassmann & Berezin calculus | `derivPsiBarPsi_bilin`, `grassmannSqrt_sq`, `grassmannLog_mul`, `grassmannBesselK2_eq` |
| Sec. 2, Eqs. `(ve1)`, `(vh1)`, $\mathcal{G}(\phi)$ | `hasDerivAt_cpow_mul_zeta`, `oneLoopRatio_elko_scalar`, `integral_trace_eq_zero_of_add_pi_eq_neg` |
| Sec. 3.1, Eqs. `(l1)`, `(eigenf)`, `(rc16.1)` | `dirichletMode_zero_z`, `dirichletMode_L_z`, `integral_sin_dirichlet_mul`, `euclideanBox_dirichletMode` |
| Sec. 3.2, Eqs. `(zf1)`, `(ze01)`, `(zh01)` | `dirichletSpectralZeta_eq_epsteinHurwitz`, `dirichletSpectralZeta_eq_dirichletZetaCont` |
| Sec. 3.2, Eqs. `(vd)`, `(vh01)`, `(ve01)` | `hasDerivAt_dirichletZetaCont_zero`, `oneLoopElko_dirichletZetaCont`, `oneLoopScalar_dirichletZetaCont`, `finitePlateOneLoopScalarGrassmann_eq` |
| Sec. 3.2 & App. A, Eqs. `(rc14.5)`–`(vr01)` | `minkowskiEffectivePotential_zero_eq_zero_iff`, `iteratedDeriv_two_minkowskiPotentialBody_iff`, `iteratedDeriv_four_minkowskiPotentialBody_iff`, `derivPsiBarPsi_minkowskiEffectivePotential_zero_iff`, `iteratedDeriv_two_minkowskiPotentialBilin_iff`, `minkowskiEffectivePotential_renorm_eq`, `renormMinkowskiPotential_satisfies_all_conditions`, `renormFinitePlatePotential_tendsto_minkowski` |
| Sec. 4, Eqs. `(ce01)`, `(de0.1)` | `casimirEnergyPerArea_eq_L_mul_renormPotential`, `elkoVacuumEnergyPerArea_eq_neg_eight_mul_scalar`, `dimlessVacuumEnergy_eq`, `tendsto_dimlessVacuumEnergy_large_scalar`, `strictAnti_elkoVacuumEnergyPerArea_mass`, `strictAnti_dimlessVacuumEnergy_elkoMass`, `tendsto_casimirEnergyPerArea_masslessScalar` |
| Sec. IV A, Eqs. `(v2h)`, `(renZeta)`, `(v2i)` | `renormDirichletZeta_one`, `twoLoopScalarPotential_eq_series`, `twoLoopMixedPotential_eq_series`, `twoLoopCasimirEnergyPerArea_eq`, `tendsto_twoLoopCasimirEnergyPerArea_masslessScalar` |
| Sec. IV B, Eqs. `(me0.1)`, `(dtm0.1)` | `derivPsiBarPsi_renormFinitePlatePotential_zero`, `tendsto_elkoTopMassSq_masslessScalar`, `strictAnti_dimlessElkoTopMassSq_elkoMass` |
| Sec. IV C, Eq. `(dtm0.2)` | `iteratedDeriv_two_body_renormFinitePlatePotential_zero`, `tendsto_small_mass_scalarTopMassSq`, `scalarTopMassSq_pos_of_le_mass_of_sixteen_mul_le` |
| App. B, Eqs. `(fe1)`–`(vee1F)` | `elkoModeAnnihilator_car`, `elkoFockHamiltonian_vac_expectation`, `elkoChargeConj_elkoSpinor`, `elkoSpinorBilin_eq` |
