# Moment Approximations to Magnetic Rotating Shallow Flows (`arXiv:2511.23153`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations, eigenstructure and hyperbolicity analysis, moment-equation reductions, numerical scheme properties, and exact benchmark profiles from Julian Koellermeier, Michael Redle, and Manuel Torrilhon, *Moment Approximations to Magnetic Rotating Shallow Flows* (`arXiv:2511.23153`, 2025-11-28).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Moment Approximations to Magnetic Rotating Shallow Flows*
- **Author(s)**: Julian Koellermeier, Michael Redle, Manuel Torrilhon
- **Copyright**: Copyright © 2025 Julian Koellermeier, Michael Redle, Manuel Torrilhon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.23153 (`arXiv:2511.23153v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

Every analytical derivation, mathematical identity, hyperbolicity property, numerical discretization property, and exact benchmark initial profile in `MRSWME.tex` (Sections 3–6 and Appendices A–B) is formalized inside `namespace Papers.arxiv_2511_23153` on canonical `Mathlib` and `PaperLib` carriers (`Polynomial.shiftedLegendre`, `Quadrature.shiftedLegendreReal`, `Polynomial.shiftedLegendreOrthonormal`, `NumericalAnalysis.FiniteVolume`, `NumericalAnalysis.TimeIntegration`, `Matrix.charpoly`, `HasDerivAt`, `intervalIntegral`). Section 6 also reports empirical numerical simulation plots and $L^1$ error comparisons from finite-volume runs; those plots carry no formal proof statements, while all analytical initial profiles, sinusoidal Legendre moment projections, and magneto-geostrophic equilibrium conditions from Section 6 are formally proved.

Several typographical and algebraic discrepancies in the compiled source text were detected during formalization; each is documented in [Formalization Notes](#formalization-notes) together with a formal counterexample and a formally verified repair.

## Module Map

- **`Papers/arxiv_2511_23153.lean`**: Top-level module re-exporting all five submodules.
- **`Papers/arxiv_2511_23153/LegendreBasis.lean`**: Shifted Legendre polynomials `phi n` on `[0, 1]` (`phi n 0 = 1`), derivatives `phiDeriv`, antiderivatives `phiAntideriv`, orthogonality (`integral_phi_mul_phi`), finite moment expansions (`momentExpansion`), coupling tensors `coeffA`, `coeffB`, `coeffGamma`, integration-by-parts identities (including the Appendix B Kronecker-delta repair and counterexample), parity vanishing (`coeffA_eq_zero_of_odd_even_even`, `coeffB_eq_zero_of_odd_even_even`), and concrete low-order values.
- **`Papers/arxiv_2511_23153/ReferenceModel.lean`**: Section 3 & Appendix A derivation of the vertically resolved MRSW reference model under the vertical mapping `z = ζ * h + Z`, differential operator transformation rules (`mapped_operator_identity`), mass balance and magnetic divergence-free mapping, magneto-hydrostatic pressure simplification, vertical coupling operators (`hOmegaDef`, `hCDef`, `hOmegaInt`, `hCInt`), Faraday cancellation, evolution of the magnetic gradient `B = (hb)_y`, dimensionless shallow-flow scaling, and counterexamples/repairs for Eq. (4.4) and the Appendix A Froude number formula.
- **`Papers/arxiv_2511_23153/Hyperbolicity.lean`**: Section 4.4, Section 5.2.1, and Section 6.1 eigenstructure and hyperbolicity analysis:
  - Zeroth-order 1-D MRSW 5×5 system: flux Jacobian, Godunov–Powell nonconservative matrix, primitive change of variables, characteristic polynomial (`mrswSystemMat_charpoly`), explicit eigenvalues and eigenvectors (`mrswSystemMat_mulVec_eigenvector`), and linear independence (`mrswEigenvectors_linearIndependent`).
  - First-order 1-D MRSWME 9×9 system: exact factorization of the characteristic polynomial (`mrswme1SystemMat_charpoly`), repaired dimensionless quartic (`repairedScaledQuartic`), counterexample to the printed quartic (`counterexample_printedQuartic_no_real_roots`), global hyperbolicity when `b_m = 0` (`mrswme1SystemMat_charpoly_splits_of_bm_zero`), sharp axis-slice splitting criteria (`firstOrderQuartic_eta_zero_splits_iff`, `firstOrderQuartic_beta_zero_splits_iff`), and existence of non-real eigenvalues when `b_m ≠ 0` (`exists_nonreal_eigenvalue_firstOrder`).
  - 2-D reference vertical flux Jacobian (`refVerticalFluxJacobian_charpoly`, `refVerticalFluxJacobian_eigenvalue_bounds`) and steady-state magneto-geostrophic equilibrium (`mrsw_magnetoGeostrophic_equilibrium`).
- **`Papers/arxiv_2511_23153/MomentEquations.lean`**: Section 4, Section 5.1, and Section 6 arbitrary-order MRSWME derivation: polynomial vertical coupling integrals (`integral_phi_mul_deriv_moment_hOmega`, `integral_phi_mul_deriv_moment_hC`), mean and moment quadratic fluxes (`meanFluxQuad`, `momentFluxQuad`), unified coupling right-hand side (`momentCouplingRhs`), zero-moment and odd-moment parity reductions, zeroth- and first-order specializations, 1-D nonconservative matrix blocks (`qBlockHB`, `qBlockHBeta`, `qBlockHEta`) and contraction (`qBlocks_mul_Uy_eq_momentCouplingRhs`), counterexamples for Eq. (B.4), Eqs. (4.18)–(4.19), Eq. (5.5), and Eq. (6.1), plus exact linear/quadratic/repaired-cubic Example 1 profiles and sinusoidal Example 3 Legendre projections (`ex3_sin_mean_zero`, `ex3_beta1`, `ex3_beta2`, `ex3_beta3`).
- **`Papers/arxiv_2511_23153/NumericalScheme.lean`**: Section 5 path-conservative central-upwind (PCCU) numerical schemes: 1-D and 2-D semi-discretizations (`pccuSemiDiscreteRhs`, `pccu2DSemiDiscreteRhs`), one-sided wave speeds (`speedPlus`, `speedMinus`), consistency (`cuFlux_consistent`, `hllStarFlux_consistent`), constant-component preservation under SSP-RK3 (`pccu_sspRK3_preserves_constant_coord`) and 1-D/2-D CFL stability (`sspRK3_cfl_stability`, `sspRK3_cfl2D_stability`), exact nonconservative cell and linear-path integrals (`noncons_cell_integral_const_h`, `noncons_cell_integral_varying_h`, `noncons_path_integral_const_h`, `noncons_path_integral_varying_h`), magnetic slope limiter (`magLimiterSigma`, `hbRecon_avg`, `hbRecon_slope`), discrete vertical velocity coupling (`discreteHOmegaInterface_zero`, `discreteHOmegaInterface_top`, `discreteHOmegaInterface_step`), repaired discrete magnetic vertical coupling (`repairedHC_D_zero`, `repairedHC_interface_continuous`, `repairedHC_local_div_free`, `repairedHC_trapezoid`), and counterexamples for Eq. (5.18), Eq. (5.20), and Eq. (5.27).

## Formalization Notes

The following typographical and algebraic discrepancies were identified in the compiled LaTeX source (`MRSWME.tex`, `arXiv:2511.23153`, 2025-11-28). Each item is paired with a formal counterexample to the literal printed formula and a formal proof of the repaired formula under standard Lean axioms.

1. **Missing minus sign in the integrated magnetic vertical coupling identity** (`MRSWME.tex:671-672`, Eq. (4.4)):
   - *Printed*: $\int_0^1 (\psi h \mathcal{C}[h,a,b])_\zeta\,d\zeta = \psi|_{\zeta=1}[(ha_m)_x + (hb_m)_y]$.
   - *Discrepancy*: By the fundamental theorem of calculus and the boundary values $h\mathcal{C}|_{\zeta=0} = 0$ and $h\mathcal{C}|_{\zeta=1} = -[(ha_m)_x + (hb_m)_y]$, the right-hand side carries a minus sign:
     $$\int_0^1 (\psi h \mathcal{C}[h,a,b])_\zeta\,d\zeta = -\psi|_{\zeta=1}[(ha_m)_x + (hb_m)_y].$$
   - *Counterexample & repair*: `Papers.arxiv_2511_23153.counterexample_eq_int_coupling_sign` (evaluates to $-1 \neq 1$ for $\psi \equiv 1$, $(ha)_x \equiv 1$, $(hb)_y \equiv 0$); repaired identity proved in `Papers.arxiv_2511_23153.integral_deriv_mul_hCInt` and sign reconciliation with the momentum equation in `Papers.arxiv_2511_23153.momentum_magnetic_coupling_rhs_sign`.

2. **Missing Kronecker delta $\delta_{in}$ in the integration-by-parts identity and magnetic vertical coupling moments** (`MRSWME.tex:2442-2472`, Eq. (B.4), propagated to Eqs. (4.16)–(4.19) at `MRSWME.tex:815,827,836,845` and Eq. (5.5) at `MRSWME.tex:1180-1181`):
   - *Printed*: $\int_0^1 \zeta \phi_i' \phi_n\,d\zeta = \phi_i(1)\phi_n(1) - \frac{1}{2i+1} - \int_0^1 \zeta \phi_i \phi_n'\,d\zeta$ (with a missing prime on $\phi_i$ on the left-hand side at `MRSWME.tex:2442` and omitting $\delta_{in}$ in the orthogonality term), producing $\sum_{\ell=1}^M \psi_\ell (1 + \Gamma_{i\ell})$ in Eq. (B.4), Eqs. (4.16)–(4.19), and Eq. (5.5).
   - *Discrepancy*: Integrating by parts yields $\int_0^1 \zeta \phi_i' \phi_n\,d\zeta = \phi_i(1)\phi_n(1) - \frac{\delta_{in}}{2i+1} - \int_0^1 \zeta \phi_i \phi_n'\,d\zeta$, so the factor $(1 + \Gamma_{i\ell})$ is $(\delta_{i\ell} + \Gamma_{i\ell})$.
   - *Counterexamples & repairs*: `Papers.arxiv_2511_23153.counterexample_appendixB_missing_kronecker` (at $i = 1, n = 2$) and `Papers.arxiv_2511_23153.counterexample_eq_int_mcC_missing_kronecker` (at $M = 2, i = 1, \psi = \delta_2$, differing by $-1/3$); repaired identities proved in `Papers.arxiv_2511_23153.integral_id_mul_phiDeriv_mul_phi` and `Papers.arxiv_2511_23153.integral_phi_mul_deriv_moment_hC`.

3. **Summation index typo $\mathcal{D}_n$ instead of $\mathcal{D}_\ell$ in the magnetic moment equations** (`MRSWME.tex:837, 846`, Eqs. (4.18) and (4.19)):
   - *Printed*: $-\sum_{\ell,n=1}^M B_{i\ell n}(\gamma_n D_\ell - \alpha_n \mathcal{D}_n)$ in Eq. (4.18) and $-\sum_{\ell,n=1}^M B_{i\ell n}(\eta_n D_\ell - \beta_n \mathcal{D}_n)$ in Eq. (4.19).
   - *Discrepancy*: The index on $\mathcal{D}$ must be $\ell$, matching Eqs. (4.16) and (4.17): $-\sum_{\ell,n=1}^M B_{i\ell n}(\gamma_n D_\ell - \alpha_n \mathcal{D}_\ell)$ and $-\sum_{\ell,n=1}^M B_{i\ell n}(\eta_n D_\ell - \beta_n \mathcal{D}_\ell)$.
   - *Counterexample & repair*: `Papers.arxiv_2511_23153.counterexample_eq_h_gamma_index_typo` (at $M = 2, i = 1, \alpha = \delta_1, \mathcal{D} = \delta_2$, where the exact sum is $-1/5$ while the mistyped sum vanishes); repaired unified right-hand side proved in `Papers.arxiv_2511_23153.momentCouplingRhs_eq_neg_integral`.

4. **Rescaling and coefficient typos in the first-order dimensionless quartic** (`MRSWME.tex:998-1011`, Eqs. (4.24) and (4.25)):
   - *Printed*: $\widetilde{\lambda}^4 - 3\left(\frac{3 b_m^2}{b_m^2 + gh} + 1 + 3\widetilde{\beta}_1^2 + \widetilde{\eta}_1^2\right)\widetilde{\lambda}^2 - 72 b_m \widetilde{\beta}_1 \widetilde{\eta}_1 \widetilde{\lambda} + 27 b_m^2 (3 - \widetilde{\beta}_1^2 - 3\widetilde{\eta}_1^2) = 0$ with $\widetilde{\lambda} = \lambda_i + 3 v_m$.
   - *Discrepancy*: Setting $s = \sqrt{b_m^2 + gh}$, $\widetilde{\lambda} = 3(\lambda_i - v_m)/s$, $\widetilde{b}_m = b_m/s$, $\widetilde{\beta}_1 = \beta_1/s$, $\widetilde{\eta}_1 = \eta_1/s$, the exact quartic factor of the 9×9 system characteristic polynomial is
     $$\widetilde{\lambda}^4 - 3\left(3\widetilde{b}_m^2 + 3 + 3\widetilde{\beta}_1^2 + \widetilde{\eta}_1^2\right)\widetilde{\lambda}^2 - 72 \widetilde{b}_m \widetilde{\beta}_1 \widetilde{\eta}_1 \widetilde{\lambda} + 27 \widetilde{b}_m^2 \left(3 - \widetilde{\beta}_1^2 - 3\widetilde{\eta}_1^2\right) = 0$$
     (with $+3$ in place of $+1$ and dimensionless $\widetilde{b}_m$ in place of $b_m$). The printed quartic lacks real roots even at $g = h = 1, b_m = 2, \beta_1 = \eta_1 = 0$, whereas the true 9×9 system has four real roots $v_m \pm 2, v_m \pm \sqrt{5}$.
   - *Counterexample & repair*: `Papers.arxiv_2511_23153.counterexample_printedQuartic_no_real_roots` (strictly positive on $\mathbb{R}$) and `Papers.arxiv_2511_23153.firstOrderQuartic_counterexample_splits`; exact characteristic polynomial and rescaled quartic proved in `Papers.arxiv_2511_23153.mrswme1SystemMat_charpoly` and `Papers.arxiv_2511_23153.firstOrderQuartic_eval_eq_repairedScaledQuartic`.

5. **Swapped indices $B_{i\ell n}$ vs $B_{in\ell}$ (and duplicate block label) in the 1-D nonconservative matrix blocks** (`MRSWME.tex:1184-1199`, Eq. (5.5)):
   - *Printed*: Both $\bm{Q}_i^{(h\beta_n)}$ and the second block (also labeled $\bm{Q}_i^{(h\beta_n)}$ instead of $\bm{Q}_i^{(h\eta_n)}$) use $\sum_{\ell=1}^M B_{i\ell n} \psi_\ell$.
   - *Discrepancy*: Contracting against $\partial_y(h\beta_n)$ and $\partial_y(h\eta_n)$ produces $\sum_{\ell=1}^M B_{in\ell}\psi_\ell$, because the derivative index is the second index of $B_{i\ell n}$ and the coefficient index is the third. Since $B_{1,1,2} = 1/5 \neq -1/5 = B_{1,2,1}$, the two orderings differ for $M \ge 2$.
   - *Counterexample & repair*: `Papers.arxiv_2511_23153.counterexample_eq_Q_Piece_index_swap` (and `Papers.arxiv_2511_23153.coeffB_112_ne_coeffB_121`); repaired blocks and exact contraction proved in `Papers.arxiv_2511_23153.qBlocks_mul_Uy_eq_momentCouplingRhs`.

6. **Flux component typo $hu^2$ instead of $hv^2$ in the 2-D reference $y$-flux** (`MRSWME.tex:1410`, Eq. (5.18)):
   - *Printed*: The third component of $\bm{G}(\bm{U})$ is written $hu^2 + \frac{g}{2}h^2 - hb^2$ (and line 1424 lists $\bm{Q}(\bm{U})$ as a 4-vector $-(a,b,u,v)^\top$ omitting the leading $0$ entry).
   - *Discrepancy*: The $y$-momentum flux is $hv^2 + \frac{g}{2}h^2 - hb^2$, matching the mapped $y$-momentum equation in Section 3.
   - *Counterexample & repair*: `Papers.arxiv_2511_23153.counterexample_eq_flux2D_hv_typo` (at $g = h = 1, u = 0, v = 1, a = b = 0$, giving $1/2 \neq 3/2$); repaired flux defined in `Papers.arxiv_2511_23153.refFluxYRepaired`.

7. **Swapped interface states in the jump term of the vertical central-upwind flux** (`MRSWME.tex:1462`, Eq. (5.20)):
   - *Printed*: $\bm{\mathcal{H}}_{j,k+1/2} = \frac{s_{j,k+1/2}^+ \bm{H}(\bm{U}_{j,k}^{\rm U}) - s_{j,k+1/2}^- \bm{H}(\bm{U}_{j,k+1}^{\rm D})}{s_{j,k+1/2}^+ - s_{j,k+1/2}^-} + \frac{s_{j,k+1/2}^+ s_{j,k+1/2}^-}{s_{j,k+1/2}^+ - s_{j,k+1/2}^-} \left(\bm{U}_{j,k+1}^{\rm U} - \bm{U}_{j,k}^{\rm D}\right)$.
   - *Discrepancy*: The jump across the interface $(j, k+1/2)$ must use the adjacent interface values $\bm{U}_{j,k+1}^{\rm D} - \bm{U}_{j,k}^{\rm U}$, not the far-side cell values $\bm{U}_{j,k+1}^{\rm U} - \bm{U}_{j,k}^{\rm D}$; on a continuous linear profile with nonzero slope $s$, the printed jump fails numerical flux consistency.
   - *Counterexample & repair*: `Papers.arxiv_2511_23153.counterexample_eq_CUfluxz_jump_inconsistent`; consistent central-upwind flux proved in `Papers.arxiv_2511_23153.cuFlux_consistent`.

8. **Missing $\Delta\zeta$ factor and off-by-one upper summation limit in the cell-centered magnetic coupling formula** (`MRSWME.tex:1639-1640`, Eq. (5.27)):
   - *Printed*: $(h\mathcal{C})_{j,k} = -\left(\frac{1}{2}\sigma_{j,k} B_{j,k} + \sum_{\ell=1}^k \sigma_{j,\ell} B_{j,\ell}\right)$.
   - *Discrepancy*: Integrating the piecewise-constant horizontal derivative across layers of thickness $\Delta\zeta$ yields $(h\mathcal{C})_{j,k} = -\Delta\zeta\left(\frac{1}{2}\sigma_{j,k} B_{j,k} + \sum_{\ell=1}^{k-1} \sigma_{j,\ell} B_{j,\ell}\right)$ (0-indexed: $-\Delta\zeta(\frac{1}{2} s_k + \sum_{\ell=0}^{k-1} s_\ell)$). Without $\Delta\zeta$ and with the inclusive upper bound, the interface reconstruction Eq. (5.28) violates both inter-cell continuity and the bottom boundary condition $(h\mathcal{C})_{j,0}^{\rm D} = 0$.
   - *Counterexample & repair*: `Papers.arxiv_2511_23153.counterexample_eq_mcC_cen_discontinuous`; repaired discretization and exact continuity, boundary, trapezoidal, and discrete local divergence-free properties proved in `Papers.arxiv_2511_23153.repairedHC_D_zero`, `Papers.arxiv_2511_23153.repairedHC_interface_continuous`, `Papers.arxiv_2511_23153.repairedHC_local_div_free`, and `Papers.arxiv_2511_23153.repairedHC_trapezoid`.

9. **Coefficient typo in the Example 1 cubic initial velocity profile** (`MRSWME.tex:1685`, Eq. (6.1)):
   - *Printed*: $v(y,0,\zeta) = 3\zeta(1 - \frac{5}{2}\zeta - \frac{5}{6}\zeta^2)$ alongside the statement that this corresponds to $v_m = 1/4, \beta_1 = \beta_2 = 0, \beta_3 = -1/4$.
   - *Discrepancy*: Expanding $\frac{1}{4} - \frac{1}{4}\phi_3(\zeta)$ gives $3\zeta(1 - \frac{5}{2}\zeta + \frac{5}{3}\zeta^2)$, whereas the printed cubic has depth mean $-13/8 \neq 1/4$.
   - *Counterexample & repair*: `Papers.arxiv_2511_23153.counterexample_ex1_cubic_profile`; exact expansion proved in `Papers.arxiv_2511_23153.ex1_cubic_profile_repaired`.

10. **Missing square root in the Froude number definition** (`MRSWME.tex:2277`, Appendix A):
    - *Printed*: $\mathrm{Fr} = u_0 / gH$ alongside the dimensionless momentum equations containing $1/\mathrm{Fr}^2 = gH / u_0^2$.
    - *Discrepancy*: Matching the dimensionless coefficient $1/\mathrm{Fr}^2 = gH/u_0^2$ requires $\mathrm{Fr} = u_0 / \sqrt{gH}$.
    - *Counterexample & repair*: `Papers.arxiv_2511_23153.counterexample_appendixA_froude_formula` (at $u_0 = 1, g = 2, H = 2$, giving $16 \neq 4$); repaired Froude scaling proved in `Papers.arxiv_2511_23153.inv_froudeNumber_sq` and `Papers.arxiv_2511_23153.horizontal_momentum_scaling_coeffs`.
