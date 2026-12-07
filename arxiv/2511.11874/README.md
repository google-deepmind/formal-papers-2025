# Dynamic Nonlinear Multicontinuum Homogenization (`arXiv:2511.11874`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical mathematical formulations, weak cell problems, macroscopic
PDE derivations, compatibility conditions, and $L^2$ error decompositions of `arXiv:2511.11874`
(`arXiv:2511.11874v1`).

## Formalization Notes

While formalizing `paper6.tex` (`arXiv:2511.11874v1`), three local sign and source-term
discrepancies were noted in displayed equations. Each is documented below alongside a compiling
counterexample satisfying the standing assumptions of the paper and the corresponding repaired
statement in `Papers.arxiv_2511_11874`.

### 1. Buoyancy Sign in the Concentration Boundary-Flux Expansion (`paper6.tex`, Section 2.2.1, lines 455 and 460–461)

- **Source location**: `paper6.tex` (`arXiv:2511.11874v1`),
  Section 2.2.1 (*Concentration equations*), lines 455 and 460–461.
- **Observation**: In the fine-scale Darcy constitutive relation (Section 1, Eq. (2), line 142),
  $v = -\lambda(c, x)(\nabla p - c e_1) = -\lambda(c, x)\nabla p + \lambda(c, x) c e_1$, so for
  unit mobility $\lambda = 1$ the gravitational drift term carries a `$+$` sign ($+c e_1$). Line 455
  and the left-hand side of the boundary integral on line 460 write a `$-$` sign on the buoyancy
  contribution,
  $$v \approx \phi_j^v V_j + \phi_j^{vp} P_j - \phi_j^c C_j e_1,$$
  whereas the expanded boundary integrand on line 461 writes a `$+$` sign on the third term,
  $$\phi_j^v \phi_k^c (V_j \cdot n) C_k + (\phi_j^{vp} \cdot n \, \phi_k^c) P_j C_k + (e_1 \cdot n) \phi_k^c \phi_k^c C_k C_k.$$
  Because pairwise disjointness of the continuum intervals gives $\sum_m \phi_m^c C_m \psi_k =
  \phi_k^c C_k$ and $\sum_j \phi_j^c C_j \phi_k^c C_k = (\phi_k^c)^2 C_k^2$, expanding the line-460
  expression produces $-(e_1 \cdot n)(\phi_k^c)^2 C_k^2$ rather than $+(e_1 \cdot n)(\phi_k^c)^2
  C_k^2$.
- **Counterexample and repaired statement** (`Papers/arxiv_2511_11874/MixedAndTransport.lean`):
  - `Papers.arxiv_2511_11874.concMinusVelExpansion_boundaryIntegrand_eq` proves that the literal
    minus-sign ansatz (`concMinusVelExpansion`) expands with $-\langle e_1, n \rangle
    (\phi_k^c)^2 C_k^2$.
  - `Papers.arxiv_2511_11874.concMinusVelExpansion_boundaryFlux_ne_expanded_witness` instantiates
    the first coarse block $R_0 = [0, 9/10] \times [0, 3]$ (`coarseBlockZero`) with the smooth
    concentration profile $c(x_0, x_1) = \frac{10}{9} x_0 \in [0, 1]$, `dualContinuumIntervals`,
    $V = 0$, $P = 0$, and $k = 0$ (where $\int_{R_0} \psi_0(c) = 27/20 > 0$ and $C_0 = 81/80 > 0$),
    showing that the outward boundary flux of line 460 is $-27/16 < 0$ whereas the outward boundary
    flux of line 461 is $+27/16 > 0$.
  - `Papers.arxiv_2511_11874.darcyVelocity_unit_mob_eq_concDarcyVelExpansion` and
    `Papers.arxiv_2511_11874.concDarcyVelExpansion_boundaryIntegrand_eq_expanded` show that the
    Darcy-consistent expansion with $+\phi_j^c C_j e_1$ (`concDarcyVelExpansion`) agrees pointwise
    identically with the expanded integrand on line 461.

### 2. Two-Block Edge-Patch Source Compatibility Sign (`paper6.tex`, Section 3.1, line 684, and Section 3.2.1, line 990)

- **Source location**: `paper6.tex` (`arXiv:2511.11874v1`),
  Section 3.1 (lines 678–684) and Section 3.2.1 (lines 983–990).
- **Observation**: On a two-block coarse-edge neighborhood $\omega_l = K_l^- \cup K_l^+$ sharing an
  interior vertical coarse edge $E_l$, the local velocity cell problems impose $\mathrm{div}(\phi_i^v)
  = \sigma_i^{v,l}$ (respectively $\mathrm{div}(\phi_i^v) = \theta_i^v \psi_i(c)$) in $\omega_l$,
  no-flow outer boundary conditions $\phi_i^v \cdot n = 0$ on $\partial \omega_l$, and unit-indicator
  normal flux $\phi_i^v \cdot n = \psi_i(c)$ on $E_l$. Lines 684 and 990 write the unsigned
  compatibility relation $\int_K \sigma_i^{v,l} = \int_{E_l} \psi_i(c)$ (respectively
  $\int_K \theta_i^v \psi_i(c) = \int_{E_l} \psi_i(c)$) for all $K \subset \omega_l$. Because the
  fixed normal $n = +e_1$ on $E_l$ points outward from the left block $K_l^-$ and inward to the
  right block $K_l^+$ (while $\phi_i^v \cdot n = 0$ on $\partial \omega_l$ implies
  $\int_{\omega_l} \mathrm{div}(\phi_i^v) = 0$), Green–Gauss integration requires opposite signs on
  the two blocks:
  $$\int_{K_l^-} \sigma_i^{v,l} = +\int_{E_l} \psi_i(c), \qquad \int_{K_l^+} \sigma_i^{v,l} = -\int_{E_l} \psi_i(c).$$
- **Counterexample and repaired statement** (`Papers/arxiv_2511_11874/EdgePatchCells.lean`):
  - `Papers.arxiv_2511_11874.not_exists_unsignedEdgePatchCellSolution_of_pos_edgeFlux` and its
    concrete instantiation `Papers.arxiv_2511_11874.not_exists_unsignedEdgePatchCellSolution_coarsePatchOne`
    on $\omega_1 = K_0 \cup K_1 = [0, 9/5] \times [0, 3]$ with smooth concentration
    $c(x_0, x_1) = \frac{1 + \sin(x_1)}{2} \in [0, 1]$ and `dualContinuumIntervals` prove that no
    piecewise-$C^1$ normal-continuous solution exists under the unsigned condition
    (`IsUnsignedEdgePatchCellSolutionOn`).
  - `Papers.arxiv_2511_11874.isSignedEdgePatchCellSolutionOn_coarsePatchOne_witness` and
    `Papers.arxiv_2511_11874.exists_signedEdgePatchCellSolution_coarsePatchOne` construct an
    explicit piecewise-affine $H(\mathrm{div})$ velocity basis and globally $C^1$ pressure potential
    on $\omega_1 = K_0 \cup K_1$ satisfying all equations and boundary/interface constraints under
    the signed compatibility condition (`IsSignedEdgePatchCellSolutionOn`).

### 3. Macroscopic Mixed Pressure Source-Gradient Term and Free-Index Alignment (`paper6.tex`, Section 2.3, lines 570, 576–586, and 603–605)

- **Source location**: `paper6.tex` (`arXiv:2511.11874v1`),
  Section 2.3 (*Mixed framework*), lines 565–570, 576–586, and 603–605.
- **Observation**: In the weak mixed macroscopic pressure formulation (lines 565–570), testing the
  fine-scale source against the multiscale pressure test expansion $q \approx \phi_i^p Q_i +
  \phi_i^{p,n} \partial_{x_n} Q_i$ produces two RVE source moments:
  $$(B, S_p) = \int_\Omega f_i^p Q_i\,dx + \int_\Omega f_{in}^p \frac{\partial Q_i}{\partial x_n}\,dx, \qquad f_i^p(x_\omega) = \frac{1}{|R_\omega|}\int_{R_\omega} f \phi_i^p\,dx, \quad f_{in}^p(x_\omega) = \frac{1}{|R_\omega|}\int_{R_\omega} f \phi_i^{p,n}\,dx.$$
  When passing from the weak equation $(A(u), S_p) = (B, S_p)$ to the strong macroscopic pressure
  PDE by integrating $\partial_{x_n} Q_i$ by parts for $Q_i \in C_c^\infty(\Omega)$, the second
  source moment contributes $-\sum_n \partial_{x_n} f_{in}^p$ to the right-hand side ($f_i^p -
  \sum_n \partial_{x_n} f_{in}^p$), whereas the displayed strong equations on lines 576–586 and
  603–605 write only $f_j^p$ (omitting $-\sum_n \partial_{x_n} f_{in}^p$, and writing $j$ in place
  of the free continuum index $i$ on the right-hand side while summing over $j$ on the left-hand
  side).
- **Counterexample and repaired statement** (`Papers/arxiv_2511_11874/MixedMacroscopic.lean`):
  - `Papers.arxiv_2511_11874.IsMixedMacroPressureSolOn` and
    `Papers.arxiv_2511_11874.mixed_weak_to_strong_macro_eq` formalize the integration-by-parts
    derivation from the weak mixed pressure equation with the complete right-hand side
    $f_i^p(x) - \sum_n \partial_{x_n} f_{in}^p(x)$.
  - `Papers.arxiv_2511_11874.IsMixedMacroPressureOmittedGradSolOn`,
    `Papers.arxiv_2511_11874.isMixedMacroPressureSolOn_iff_omittedGrad_of_coordPartial_eq_zero`,
    and `Papers.arxiv_2511_11874.isMixedMacroPressureSolOn_and_omittedGrad_iff` formalize the
    omitted-gradient equation (with aligned free index $i$) and prove that the two strong forms
    coincide if and only if $\sum_n \partial_{x_n} f_{in}^p(x) = 0$ on $\Omega$.
  - `Papers.arxiv_2511_11874.mixedMacroPressure_sourceGrad_discrepancy_witness` instantiates a
    2D dual-continuum RVE $R_\omega = [-1, 1]^2$ on $\Omega = (-1, 1)^2$ with the verified mixed
    cell bases `planarHarmonicPressAvgBasis` and `planarHarmonicPressGradBasis0` and smooth linear
    source $f(x_0, x_1) = x_0$, proving $\sum_n \partial_{x_n} f_{0,n}^p(x) = 1 / 4 \neq 0$,
    exhibiting $q \in \mathcal{D}(\Omega, \mathbb{R})$ for which the weak source pairing differs
    strictly from $\int_\Omega f_0^p q\,dx$, and constructing a smooth macroscopic state
    $(V = 0, P, C = 0)$ that satisfies both the weak mixed equation of lines 565–570 and
    `IsMixedMacroPressureSolOn` while refuting `IsMixedMacroPressureOmittedGradSolOn`.

## Source & Attribution

- **Title**: *Dynamic nonlinear multicontinuum homogenization of systems with intrinsically evolving microstructure*
- **Author(s)**: Mohammed Al-Kobaisi, Dmitry Ammosov, Yalchin Efendiev, Wing Tat Leung, Buzheng Shan
- **Copyright**: Copyright © 2025 Mohammed Al-Kobaisi, Dmitry Ammosov, Yalchin Efendiev, Wing Tat Leung, Buzheng Shan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11874 (`arXiv:2511.11874`, version `arXiv:2511.11874v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized analytical content**: multiscale projection Taylor linearization, coupled fine-scale
  nonlinear Darcy–transport equations (primal and mixed formulations), dynamic concentration-defined
  continua and RVE macroscopic variables, weak $H^1_{\mathrm{loc}}$ and $H(\mathrm{div}) \times
  H^1_{\mathrm{loc}}$ oversampled Galerkin and mixed RVE cell problems across discontinuous
  continuum indicators and high-contrast mobilities, constrained Dirichlet-energy optimality and
  multiplier symmetry, RVE effective coefficient tensors and weak-to-strong derivations of the
  global macroscopic pressure and velocity PDEs, renormalized transport and genuine Lagrangian
  characteristic transport balance along `evolvingContinuumSet` without smoothing the continuum
  indicators, benchmark domains/partitions/weak BVPs with two-continuum $1000:1$ high-contrast
  interface witnesses, simplified block and two-block edge-patch cell compatibility, and
  continuous/discrete relative $L^2$ error decompositions.
- **Formalization notes (`## Formalization Notes`)**: three local sign and source-term discrepancies in displayed
  equations of `arXiv:2511.11874v1` (the buoyancy sign between lines 455/460 and line 461, the
  unsigned two-block edge-patch source compatibility sign on lines 684 and 990, and the omitted
  test-gradient RVE source divergence $-\sum_n \partial_{x_n} f_{in}^p$ and free-index typo on lines
  576–586 and 603–605) are documented in `## Formalization Notes` alongside standing-assumption
  counterexamples and repaired theorems.
- **Computational experiments outside analytical theorem scope**: Section 3 finite-element and
  particle-mesh numerical simulations (lowest-order Raviart–Thomas, piecewise-linear Galerkin, SUPG,
  and LeoPart three-stage Runge–Kutta particle advection in FEniCS) together with their empirical
  plotted snapshots and reported numerical error tables are computational experiments; we formalize
  their continuous/semi-discrete governing equations, grid/domain geometry, CFL definitions, local
  cell problems, and exact a posteriori $L^2$ error bounds.

## Section-to-Module Mapping

| Paper Section (`paper6.tex`) | Lean 4 Module | Key Formalized Content |
|:--- |:--- |:--- |
| Section 1 & Section 2.1 (lines 98–185, 255–273) | `Papers/arxiv_2511_11874/Continua.lean` | Multicontinuum expansions, multiscale projection Taylor linearization (`msProjection_linearized_gradient_eq`), fine-scale coupled Darcy–transport (`IsFineScaleCoupledSystemOn`), threshold/dual/triple continuum indicators, RVE macroscopic averages (`macroscopicPressure`, `macroscopicConcentration`, `normalizedMacroscopicConcentration`), `piecewiseConstConcBasis` biorthogonality, and smooth 2D traveling-finger witnesses. |
| Section 2.2 & Section 3.2.2 cell problems (lines 274–377, 1083–1098) | `Papers/arxiv_2511_11874/GalerkinCells.lean` | Continuum and cell centroids (`continuumCentroid`, `cellCentroid`), full/simplified Galerkin expansions, weak $H^1_{\mathrm{loc}}$ oversampled RVE cell predicates (`IsGalerkinAvgCellSolutionOn`, `IsGalerkinGradCellSolutionOn`, `IsGalerkinConcCoupledCellSolutionOn`, `IsGalerkinConcGradCellSolutionOn`), constrained Dirichlet-energy Pythagorean optimality, and multiplier symmetry/zero-sum laws. |
| Section 2.2.1 pressure derivation (lines 378–434) | `Papers/arxiv_2511_11874/Galerkin.lean` | RVE effective tensors (`galerkinBeta`, `galerkinAlphaTensor`, `galerkinGamma`, `galerkinGammaVec`), frozen-macroscopic RVE variational identities, quadratic positivity, buoyancy no-flow cancellation, cross-term skew cancellation, and weak-to-strong macroscopic pressure PDE (`galerkin_weak_to_strong_macro_eq`). |
| Section 2.2 & Section 3.2.2 witnesses | `Papers/arxiv_2511_11874/GalerkinWitness.lean` | Concrete 2D dual-continuum RVE instantiation (`planarDualCell_nonvacuity_witness`) and high-contrast kinked concentration-coupled cell witness (`planarDualCell_concCoupled_highContrast_witness`) with non-differentiable interior interface kink. |
| Section 2.2.1 concentration (lines 435–467) | `Papers/arxiv_2511_11874/MixedAndTransport.lean` | Renormalized transport and level-set cancellation, 2D Green–Gauss divergence theorem (`setIntegral_pointwiseDiv_planarRect_eq_rectBoundaryFlux`), Darcy vs. minus-sign boundary flux analysis, and characteristic invariance (`continuumIndicator_along_characteristic_eq`). |
| Appendix A characteristic balance (lines 1146–1183) | `Papers/arxiv_2511_11874/CharacteristicBalance.lean` | Genuine Lagrangian change-of-variables and Reynolds/Leibniz derivative (`hasDerivAt_setIntegral_evolvingContinuumSet_planarRect`, `hasDerivAt_setIntegral_conc_mul_indicator_planarRect`) for sharp discontinuous `continuumIndicator` over `evolvingContinuumSet` along `IsCharacteristicFlowMap`, plus slanted-interface two-continuum witness. |
| Section 2.3 mixed cell framework (lines 470–564) | `Papers/arxiv_2511_11874/MixedFramework.lean` | Saddle-point flow operator $A(v, p, c)$ and mixed–primal equivalence (`isMixedCoupledSystemOn_iff_isFineScaleCoupledSystemOn`), weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ mixed RVE cell problems, smooth cubic-harmonic witnesses, effective mixed tensors, and velocity resistance positivity. |
| Section 2.3 macroscopic mixed PDEs (lines 565–609) | `Papers/arxiv_2511_11874/MixedMacroscopic.lean` | High-contrast $1000:1$ kinked mixed cell witnesses (`planarHighContrast_pressAvg_witness`, `planarHighContrast_mixedConc_witness`), weak-to-strong macroscopic mixed PDEs (`mixed_weak_to_strong_macro_eq`), and formal source-gradient comparison/counterexample (`IsMixedMacroPressureOmittedGradSolOn`, `mixedMacroPressure_sourceGrad_discrepancy_witness`). |
| Section 3 domains, mobility & BVPs (lines 610–672, 700–705, 944–973, 1045–1115) | `Papers/arxiv_2511_11874/Benchmarks.lean` | Target and extended domains, $10 \times 1$ and $20 \times 1$ block partitions, periodic/reflective concentration extensions, Forward Euler mass conservation, `cflNumber`, `highContrastMobility`, weak benchmark BVPs (`IsGravityDrivenFingeringBVP`, `IsViscousFingeringBVP`, `IsInterfaceFlatteningBVP`), and two-continuum $1000:1$ interface witnesses (`isInterfaceFlatteningBVP_twoContinuum_witness`, `isViscousFingeringBVP_twoContinuum_witness`). |
| Section 3.1 & Section 3.2.1 block cells (lines 685–693, 991–999) | `Papers/arxiv_2511_11874/SimplifiedCells.lean` | Weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ gravity buoyancy (`IsGravityBlockCellSolutionOn`, `isGravityBlockCellSolutionOn_twoContinuum_witness`) and vertical inter-continuum exchange (`IsVerticalExchangeCellSolutionOn`, `verticalExchangeCell_theta_eq_div`, `verticalExchangeCell_piecewiseSmooth_witness`) cell problems. |
| Section 3.1 & Section 3.2.1 edge-patch cells (lines 678–684, 983–990) | `Papers/arxiv_2511_11874/EdgePatchCells.lean` | Unsigned vs. signed two-block edge-patch velocity cell compatibility (`not_exists_unsignedEdgePatchCellSolution_coarsePatchOne`, `exists_signedEdgePatchCellSolution_coarsePatchOne`). |
| Section 3 error metrics (lines 758–781, 815–835, 870–885, 920–935, 1028–1042, 1126–1140) | `Papers/arxiv_2511_11874/ErrorAnalysis.lean` | Continuous and discrete relative $L^2$ error norms (`discreteL2Norm`, `relPercentL2Error`, `absVelL2Error`, `combinedVelRelPercentError`), concentration error metrics, and the triangle-inequality error decomposition (`totalConcError_le_irreducible_add_velocityInduced`). |
