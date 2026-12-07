# Multiscale Numerical Methods for Isothermal Fluid Models of Confined Plasmas

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, asymptotic limit analyses, staggered and
collocated discretizations, linear-solver residual estimates, and asymptotic-preserving (AP)
schemes in **Chang Yang and Fabrice Deluzet**, *Multiscale numerical methods for isothermal fluid
models of confined plasmas* (`arXiv:2502.19436v1`).

## Formalization Notes

The core asymptotic-preserving methodology and residual-amplification results of Chang Yang and
Fabrice Deluzet (`arXiv:2502.19436v1`, `paper-arxiv.tex`) hold as stated. During formalization we
recorded three typographical exponent/sign discrepancies in intermediate display formulas (each
verified with a Lean counterexample on genuine positive-parameter carriers and paired with the
physically consistent amended statement), documented the paper's isothermal and common
temperature-scale conventions, and noted several minor typographical adjustments in intermediate
displays:

1. **Dimensionless collision parameter in Table 1 (`paper-arxiv.tex:194`, `arXiv:2502.19436v1`)**:
   - *Source formula*: Table 1 lists $\kappa_\alpha = \bar{\nu}_\alpha / \bar{t}$ ("Number of
     collisions during a typical time"), whereas `paper-arxiv.tex:196` lists the analogous
     cyclotron parameter as $\Omega_\alpha = \omega_{c,\alpha} \bar{t}$.
   - *Discrepancy*: Dividing the dimensional collisional drag $-m_\alpha \nu_\alpha n_\alpha
     \mathbf{u}_\alpha$ in Eq. (2.1c) (`paper-arxiv.tex:145`) by the pressure-gradient scale
     $k_B \bar{T}_\alpha \bar{n} / \bar{x}$ yields the dimensionless coefficient
     $M_\alpha^2 (\bar{\nu}_\alpha \bar{t})$ in Eqs. (2.3b) and (2.3d) (`paper-arxiv.tex:210,
     218`). When $\bar{t} \neq 1$ (for instance $\bar{t} = 10^{-3}\,\mathrm{s}$ in the HIT-PSI
     Table 2, `paper-arxiv.tex:1088`) and $\bar{\nu}_\alpha > 0$, substituting
     $\bar{\nu}_\alpha / \bar{t}$ differs from the nondimensionalized drag coefficient by a factor
     of $\bar{t}^2$.
   - *Counterexample and repair (`Papers/arxiv_2502_19436/Model.lean`)*:
     `collisionNumberPrinted_rescaling_ne` (and its HIT-PSI specialization
     `collisionNumberPrinted_hitPsi_ne`) proves the inequality for positive physical scales with
     $\bar{t} \neq 1$, while `momentum_collision_rescaling_coeff` proves exact rescaling with
     `collisionNumber νBar tBar := νBar * tBar`.

2. **Electric-potential coupling sign in the Alternative Implicit Scheme (`paper-arxiv.tex:414`,
   Eq. (3.8b), and Proposition 3.2, `paper-arxiv.tex:420–425`, `arXiv:2502.19436v1`)**:
   - *Source formula*: Eq. (3.8b) writes
     $-\Delta_{\parallel, n_e^k}^h \phi^{k+1} = -[\xi \mathrm{Id} - \Delta_{\parallel, T_e}^h]
     n_e^{k+1} + \xi F_2$ (reflecting $+n_e^k \nabla_\parallel \phi^{k+1}$ in Eq. (3.4a),
     `paper-arxiv.tex:306`, rather than $-n_e^k \nabla_\parallel \phi^{k+1}$ from $E = -\nabla \phi$
     as used in Eq. (3.9c), `paper-arxiv.tex:449`; Eq. (3.25), `paper-arxiv.tex:667`; and
     Eq. (3.26c), `paper-arxiv.tex:676`).
   - *Discrepancy*: At $\lambda = 0$ the printed system is lower-triangular after variable swap and
     well-posed for all $\xi \ge 0$ (`isUnit_altImplicitPrintedBlockOp_zero_lam`), matching the
     proof at $\lambda = 0$ (`paper-arxiv.tex:424`). However, in the pure drift limit
     $\varepsilon_{M,e} = 0$ ($\xi = 0$) with $\lambda > 0$, eliminating $n_e^{k+1} = \lambda^2
     \Delta_\parallel \phi^{k+1} + n_i^{k+1}$ from printed Eq. (3.8b) yields the operator
     $(-\Delta_{\parallel, n_e^k}^h) - \lambda^2 (-\Delta_{\parallel, T_e}^h)(-\Delta_\parallel)$,
     whose difference of positive elliptic operators can have a nontrivial kernel.
   - *Counterexample and repair (`Papers/arxiv_2502_19436/ImplicitScheme.lean`)*:
     `not_isUnit_altImplicitPrinted_staggered_drift` constructs an explicit nonzero kernel element
     on the two-cell staggered grid `Fin 1 × Fin 2` with $\Delta y = 1$, $T_e = 1$, uniform face
     density $n_e^k = 1$, $\xi = 0$, and $\lambda = (\sqrt{5} - 1) / 2 > 0$, where all three
     staggered operators $-\Delta_\parallel^h, -\Delta_{\parallel, n_e^k}^h,
     -\Delta_{\parallel, T_e}^h$ are symmetric positive definite (`IsStrictlyPositive`). With the
     physically consistent sign $-\Delta_{\parallel, n_e^k}^h \phi^{k+1} = [\xi \mathrm{Id} -
     \Delta_{\parallel, T_e}^h] n_e^{k+1} - \xi F_2$ (`altImplicitBlockOp`), the eliminated
     operator is $(-\Delta_{\parallel, n_e^k}^h) + \lambda^2 (\xi \mathrm{Id} +
     (-\Delta_{\parallel, T_e}^h))(-\Delta_\parallel^h)$, and `isUnit_altImplicitBlockOp` (and
     `staggered_isUnit_altImplicitBlockOp`) establishes invertibility and unique solvability for
     all $\lambda \in \mathbb{R}$ and $\xi \ge 0$.

3. **Acoustic-term sign in the two-step post-processing AP formulation (`paper-arxiv.tex:798`,
   Eq. (3.32b), `arXiv:2502.19436v1`)**:
   - *Source formula*: Subsection 3.4 introduces Eqs. (3.32a)–(3.32e) (`paper-arxiv.tex:794–809`)
     as a two-step reformulation of the coupled AP scheme in Eqs. (3.26a)–(3.26d), writing
     $-\nabla_\parallel^h \cdot (n_{e,h}^k \nabla_\parallel^h \phi_h^{k+1}) =
     -\nabla_\parallel^h \cdot (T_e \nabla_\parallel^h n_{e,h}^{k+1}) +
     \frac{\varepsilon_{M,e}}{\Delta t^2}(\widetilde{n}_{e,h}^k - n_{e,h}^{k+1})$ at
     `paper-arxiv.tex:798` alongside $-\Delta_\parallel^h \kappa_{e,h}^{k+1} = (\Delta t)^{-2}
     (\widetilde{n}_{e,h}^k - n_{e,h}^{k+1})$ at `paper-arxiv.tex:806`.
   - *Discrepancy*: Substituting $\Delta_\parallel^h \kappa_{e,h}^{k+1} = -(\Delta t)^{-2}
     (\widetilde{n}_{e,h}^k - n_{e,h}^{k+1})$ from `paper-arxiv.tex:806` (and Eq. (3.26b),
     `paper-arxiv.tex:675`) into $+\varepsilon_{M,e} \Delta_\parallel^h \kappa_{e,h}^{k+1}$ in
     Eq. (3.26c) (`paper-arxiv.tex:676`) gives $-\frac{\varepsilon_{M,e}}{\Delta t^2}
     (\widetilde{n}_{e,h}^k - n_{e,h}^{k+1})$ rather than $+\frac{\varepsilon_{M,e}}{\Delta t^2}
     (\widetilde{n}_{e,h}^k - n_{e,h}^{k+1})$. With the printed $+$ sign, the Step-1 matrix can
     become singular for positive parameters and disagrees with Eq. (3.26c) whenever
     $n_{e,h}^{k+1} \neq \widetilde{n}_{e,h}^k$.
   - *Counterexample and repair (`Papers/arxiv_2502_19436/APScheme.lean`)*:
     `not_equivalent_and_not_isUnit_twoStepAPPrinted` proves on the two-cell staggered grid
     `Fin 1 × Fin 2` ($\Delta y = \Delta t = T_e = n_e^k = \lambda = 1$) at
     $\varepsilon_{M,e} = (5 - \sqrt{5}) / 2 > 0$ that `twoStepAPPrintedMatrix` has zero
     determinant and disagrees with the unique coupled AP solution, while `twoStepAPMatrix` (with
     the repaired minus sign) is proved equivalent to the coupled AP system
     (`twoStepAP_iff_apBlockMatrix`) and invertible across all $\lambda \in \mathbb{R}$ and
     $\varepsilon_{M,e} \ge 0$ (`isUnit_twoStepAPMatrix`).

4. **Isothermal operator and common temperature-scale specializations (`paper-arxiv.tex:134, 1092`)**:
   - *Constant electron temperature $L_{T_e} = T_e L_0$*: Because the model is isothermal with
     spatially constant $T_e \ge 0$ (`paper-arxiv.tex:134`; realized discretely by
     `negTempParallelLaplacianMatrix_eq_smul` in `StaggeredGrid.lean`), the finite-$\lambda$
     well-posedness theorems `isUnit_basicImplicitBlockOp_pos_xi`, `isUnit_altImplicitBlockOp`,
     `isUnit_apBlockMatrix`, and `isUnit_twoStepAPMatrix` take $L_{T_e} = T_e L_0$ (`Te • L0`),
     whereas all quasi-neutral ($\lambda = 0$) well-posedness theorems hold for arbitrary
     $L_{T_e}$.
   - *Common species temperature scale $\bar{T}_\alpha = \bar{T}_e$*: Following Table 2 in
     Appendix A (`paper-arxiv.tex:1092`, $\bar{T} = \bar{T}_\alpha$),
     `dimensionalMomentumEq_iff_dimensionlessMomentumEq` (`Model.lean`) uses the shared
     characteristic temperature scale `TeBar` so that both ion and electron dimensionless momentum
     equations (`paper-arxiv.tex:210, 218`) share $\eta = (e \bar{\phi}) / (k_B \bar{T}_e)$ from
     Table 1 (`paper-arxiv.tex:190`).

5. **Minor typographical adjustments in intermediate display formulas**:
   - *Definition 3.1 (`paper-arxiv.tex:343`)*: prints $-\Delta_\parallel f := -\nabla_\parallel
     \cdot (n_e^k \nabla_\parallel f)$ instead of the unweighted Laplacian $-\nabla_\parallel \cdot
     (\nabla_\parallel f)$ used throughout Eqs. (2.3e), (3.1a), (3.9a), and (3.26a)
     (`negParallelLaplacianMatrix` in `StaggeredGrid.lean`).
   - *Eq. (3.4a) (`paper-arxiv.tex:306`) and Eq. (3.7) (`paper-arxiv.tex:364`)*: print
     $+n_e^k \nabla_\parallel \phi^{k+1}$ / positive off-diagonal blocks; `ImplicitScheme.lean`
     formalizes both the physically consistent `basicImplicitBlockOp` and the printed
     `basicImplicitPrintedBlockOp` (conjugate via `diag(1, -1)`), proving Proposition 3.1 for both.
   - *Eq. (3.12) (`paper-arxiv.tex:494`)*: prints $-\lambda \Delta_\parallel^h$ instead of
     $-\lambda^2 \Delta_\parallel^h$; `DiscretePoissonResidualEq` parameterizes the exponent
     `k_pow : ℕ` so Proposition 3.3 holds for every `k_pow ≠ 0`.
   - *Proof of Proposition 3.4 (`paper-arxiv.tex:602`)*: omits the factor $\Delta y$ before
     $\xi \sum$; `boltzmann_flux_telescoping` restores the exact factor `xi * dy`.
   - *Section 4.3 (`paper-arxiv.tex:929–931`)*: prose describes
     $\nu(y) = \frac{1}{2}(1 + \tanh(5 - 10 y))$ as vanishing near $y = 0$ and close to $1$ near
     $y = 1$, whereas the displayed formula is strictly decreasing from $\approx 1$ at $y = 0$ to
     $\approx 0$ at $y = 1$ (`strictAnti_neutralCollisionProfile` in `Benchmarks.lean`).

## Source & Attribution

- **Title**: *Multiscale numerical methods for isothermal fluid models of confined plasmas*
- **Author(s)**: Chang Yang, Fabrice Deluzet
- **Copyright**: Copyright © 2025 Chang Yang, Fabrice Deluzet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19436 (`arXiv:2502.19436v1`); arXiv physics.plasm-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2502_19436` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or
unproved conjecture hypotheses.

The formalization covers all mathematical definitions, hypotheses, propositions, proofs, remarks,
and analytical formulas in `paper-arxiv.tex` (`arXiv:2502.19436v1`, Sections 2–4 and Appendices
A–B). Empirical floating-point time-stepping plots in Section 4 (computed externally with MUMPS)
are numerical experiments outside deductive scope; all analytical initial/perturbed density
profiles, drift velocity relations, solver-residual amplification rates ($10^{-10} \times 10^6 =
10^{-4}$), neutral-collision profiles, sheath ionization balances, pre-sheath and wall potential
drops, and joint intended-domain instantiation on the `40 × 20` HIT-PSI staggered mesh are proved
in `Benchmarks.lean`. Typographical discrepancies in display formulas of `arXiv:2502.19436v1` are
documented with counterexamples and adjusted formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`paper-arxiv.tex`, `arXiv:2502.19436v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Sec. 2.1–2.2 (`paper-arxiv.tex:131–244`, Eqs. (2.1)–(2.4), Table 1) | `Papers/arxiv_2502_19436/Model.lean` | Dimensional and dimensionless bi-fluid isothermal electrostatic equations (`DimensionalPoissonEq`, `ContinuityEq`, `DimensionalMomentumEq`, `DimensionlessPoissonEq`, `DimensionlessMomentumEq`), exact PDE nondimensionalization equivalences (`dimensionalPoissonEq_iff_dimensionlessPoissonEq`, `continuityEq_rescaled_iff`, `dimensionalMomentumEq_iff_dimensionlessMomentumEq`), perpendicular diamagnetic + $E \times B$ drift balance and strong-field confinement (`electronPerpDrift_eq_of_drift_balance`, `electronPerpDrift_of_dimensionlessMomentumEq`, `tendsto_electronPerpDrift_zero`), parallel Boltzmann equilibrium (`boltzmann_parallel_iff`, `hasDerivAt_boltzmannDensity`), and quasi-neutral Poisson degeneracy (`dimensionlessPoissonEq_zero_iff`). |
| Sec. 3.1 & App. B (`paper-arxiv.tex:249–325, 1120–1178`, Eqs. (3.1)–(3.5)) | `Papers/arxiv_2502_19436/Model.lean` | Magnetic cross-product matrix (`magCrossMatrix`), 3D and 2D electron mobility matrices (`electronMobilityMatrix`, `perpMobilityMatrix`) with exact two-sided inverse identities (`lorentzMatrix_mul_electronMobilityMatrix`, `electron_momentum_step_iff`), parallel/perpendicular projections, and collisional ion/electron mobility matrices and parallel momentum damping (`collisionalMobilityMatrix`, `collisional_momentum_step_iff`, `collisional_parallel_momentum_step`, `collisionalDragFactor_inv_bounds`). |
| Sec. 3.2 (`paper-arxiv.tex:339–350, 452–488, 609–656`, Defs. 3.1, 3.4, 3.5, Hyp. 3.1, Rems. 3.2, 3.3) | `Papers/arxiv_2502_19436/StaggeredGrid.lean` | Staggered cell/edge parallel gradient and divergence (`staggeredInteriorGradY`, `staggeredDivY`, `extendZeroBottomFlux`), zero-bottom-flux telescoping and sharp $\ell^\infty$ residual bounds (`eq_dy_mul_sum_staggeredDivY_of_zero_bottom`, `norm_le_ny_mul_dy_mul_norm_staggeredDivY`, `norm_eq_ny_mul_dy_mul_norm_of_const_residual`), acoustic-free Rusanov viscosity upwinding with discrete mass conservation and energy dissipation (`rusanovViscosityEdgeFlux`, `sum_predictorDensityPar_eq_sum`, `rusanovViscosity_energy_dissipation_nonneg`), symmetric positive-definite staggered elliptic matrices (`posDef_negStaggeredEllipticMatrix`, `isStrictlyPositive_toEuclideanCLM_of_posDef`), and collocated $O(\Delta y^2)$ commutator bound and drift-limit divergence (`abs_collocated_electric_force_commutator_le`, `tendsto_collocated_boltzmann_drift_error_atTop`). |
| Sec. 3.1–3.2 (`paper-arxiv.tex:353–630`, Props. 3.1–3.5, Rem. 3.1, Eqs. (3.7)–(3.14)) | `Papers/arxiv_2502_19436/ImplicitScheme.lean` | Hilbert-space and staggered-grid well-posedness in the quasi-neutral limit vs. singularity in the drift limit for the basic implicit scheme (`basicImplicitScheme_wellPosed_quasineutral_and_singular_drift`, `basicImplicitPrintedScheme_wellPosed_quasineutral_and_singular_drift`, `staggered_basicImplicitScheme_wellPosed_and_singular`), uniform well-posedness of the physically consistent alternative implicit scheme (`isUnit_altImplicitBlockOp`), Hall-mobility non-scalar divergence in magnetized plasmas (`perpDiv_mobility_grad_ne_smul_laplacian`), discrete quasi-neutral charge control (`norm_quasineutral_charge_density_eq_norm_residual`), Boltzmann residual control (`norm_boltzmannEdgeResidual_le_drift`), and $\varepsilon_{M,e}^{-1}$ parallel momentum amplification (`norm_implicitParallelMomentum_rate_eq`, `tendsto_implicitParallelMomentum_rate_atTop`). |
| Sec. 3.3–3.4 (`paper-arxiv.tex:663–815`, Def. 3.6, Props. 3.6–3.9, Eqs. (3.25)–(3.32)) | `Papers/arxiv_2502_19436/APScheme.lean` | $3 \times 3$ block AP system (`apBlockMatrix`), invertibility across quasi-neutral, drift, and combined limits (`isUnit_apBlockMatrix_zero_lam`, `isUnit_apBlockMatrix`, `isUnit_apBlockMatrix_staggered`), quasi-neutral and Boltzmann solver-residual bounds (`norm_ap_quasineutral_charge_density`, `norm_ap_boltzmann_staggered_le`), uniform boundedness and drift-limit convergence of the AP parallel and perpendicular momenta (`tendsto_apMomentumSol_drift_limit`, `exists_uniform_bound_apMomentumSol`, `tendsto_apPerpMomentumNext_drift`), full 5-unknown two-species AP system and explicit-ion decoupling (`twoSpeciesAP_reduces_to_apBlockMatrix`, `twoSpeciesAPApply_ion_decoupled`), and two-step post-processing AP equivalence (`twoStepAP_iff_apBlockMatrix`, `isUnit_twoStepAPMatrix`). |
| Sec. 4 & App. A (`paper-arxiv.tex:817–1119`, Table 2) | `Papers/arxiv_2502_19436/Benchmarks.lean` | HIT-PSI radial density and perturbation profiles (`hitPsiInitialDensity_bounds`, `hitPsiPerturbedDensity_pos`), radial confinement and poloidal drift scalings (`electronPerpDrift_radial_grad`, `perpMobilityMatrix_radial_grad`), joint verification on the `40 × 20` HIT-PSI mesh (`hitPsi_mesh_schemes_nonvacuity`), neutral-collision rate profiles (`neutralCollisionProfile_mem_Ioo`, `strictAnti_neutralCollisionProfile`), and sheath ionization mass balance and potential drops (`integral_sheathIonization_source_eq`, `presheathPotentialDrop_lt_wallPotentialDrop`, `wallPotentialDrop_sheath_massRatio`). |
