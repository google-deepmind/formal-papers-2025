# Formalization of `arXiv:2505.00834v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of C. K. Cocke, A. Akerson, S. F. Gorske, K. T. Faber, and K. Bhattacharya,
*"On recovering intragranular strain fields from grain-averaged strains obtained by high-energy
X-ray diffraction microscopy"* (`arXiv:2505.00834v1`, `hedm_strain_recovery.tex`).

## Formalization Notes

The following discrepancies were observed while formalizing `arXiv:2505.00834v1`
(`hedm_strain_recovery.tex`). Each item includes a compiling
counterexample witness inside `Papers.arxiv_2505_00834` and the formulation adopted in the Lean
development.

### 1. Missing `1/2` Prefactor in Equation (13)

- **Source location**: Section 4, Equation (13) (`hedm_strain_recovery.tex:254`).
- **Source text**: Line 252 defines
  `\lambda_{\max} = \max_{\text{unit kernel fields}} \int_{\Omega_h} |\frac{1}{2}(\nabla u + \nabla u^\top)|^2 \,\mathrm{d}x`,
  whereas line 254 omits the `\frac{1}{2}` prefactor:
  `\max_{t \in \mathcal{T}_0 \cap \ker \mathcal{L},\, \|t\|_2 = 1} \int_{\Omega_h} |\nabla \mathcal{S} t + (\nabla \mathcal{S} t)^\top|^2 \,\mathrm{d}x`.
- **Note**: For every displacement field `u ∈ H¹(Ω; ℝ^d)`, omitting `\frac{1}{2}` inside
  the squared Frobenius norm multiplies the integral by `4`:
  `doubledStrainNormSq_eq_four_mul_subdomainStrainNormSq`.
- **Counterexample witness**: `erratum_eq254_factor_four_witness`
  (`Papers/arxiv_2505_00834/UncertaintyQuantification.lean`) takes `Ω = B(0, 1) ⊆ ℝ²` and
  `u(x) = x`, giving `0 < subdomainStrainNormSq univ u`, `eq254Val = 4 * subdomainStrainNormSq univ u`,
  and strictly `subdomainStrainNormSq univ u < eq254Val`.
- **Formalization resolution**: `subdomainStrainNormSq` and `continuousMaxUncertainty` follow the
  tensorial symmetric strain energy in line 252 (`\int_{\Omega \cap S} |\frac{1}{2}(\nabla u + \nabla u^\top)|^2`).

### 2. Oblique Projections in Equation (14)

- **Source location**: Section 4, Equation (14) (`hedm_strain_recovery.tex:263–266`).
- **Source text**: Line 263 writes
  `\lambda_{\max} = \max_f \frac{f^\top \tilde P M \tilde P f}{\|f\|^2}` (and bounds the relative
  uncertainty by the largest eigenvalue of `\tilde P M \tilde P`), while line 266 states that
  `"\tilde P is any projection onto \ker C \cap \ker L"`.
- **Note**: The equality with `\max_{f \in \ker C \cap \ker L, \|f\| = 1} f^\top M f` and the
  symmetry/eigenvalue characterization require `\tilde P` to be an **orthogonal** projection
  (`\tilde P^\top = \tilde P`), not an arbitrary oblique projection (`\tilde P^2 = \tilde P`). For
  an oblique projection, `\tilde P M \tilde P` need not be symmetric, its Rayleigh quotient can
  strictly exceed the constrained maximum on unit vectors in `\ker C \cap \ker L`, and the largest
  eigenvalue of the symmetrized quadratic form `\tilde P^\top M \tilde P` can strictly exceed the
  constrained maximum. (Appendix A, line 506 notes that the numerical code forms `\tilde P` from an
  SVD null-space basis, which is orthogonal.)
- **Counterexample witness**: `erratum_oblique_projection_counterexample`
  (`Papers/arxiv_2505_00834/UncertaintyQuantification.lean`) sets `C = L = [[0, 1]]`, `M = I₂`,
  `\tilde P = [[1, 3], [0, 0]]`, and `f₀ = (1, 1)`: `\tilde P` is idempotent with range
  `\ker C \cap \ker L = \mathrm{span}\{(1, 0)\}` and constrained maximum `1`, yet `\tilde P` and
  `\tilde P M \tilde P` are non-symmetric, the Rayleigh quotient of `\tilde P M \tilde P` at `f₀`
  equals `2 > 1`, and `\lambda_{\max}(\tilde P^\top M \tilde P) = 10 > 1`.
- **Formalization resolution**: `discrete_maxEigenvalue_eq_sSup_unitKernel` and
  `discrete_uncertainty_discrepancy_bound` require `\tilde P` to be an orthogonal projection
  (`Ptilde.IsSymm`, `Ptilde * Ptilde = Ptilde`, and `range Ptilde = ker C ⊓ ker L`).

### 3. Missing `1/2` Prefactor in Entry `(3, 5)` of `B_elem` (Equation (18))

- **Source location**: Appendix A, Equation (18) (`hedm_strain_recovery.tex:480`; displayed matrix
  `B_elem` across lines 477–481).
- **Source text**: Entry `(3, 5)` (0-indexed `(2, 4)`) of the 2D bilinear quadrilateral
  strain–displacement matrix `B_elem` is written as `\frac{\partial \phi_3}{x_2}`, whereas all
  other entries in the shear row carry the tensorial `\frac{1}{2}` prefactor (`\frac{1}{2}\frac{\partial \phi_k}{\partial x_j}`).
- **Note**: With `\frac{1}{2}` omitted in entry `(3, 5)`, `B_elem` no longer annihilates
  infinitesimal rigid rotations, producing a nonzero spurious tensorial shear strain even on a
  square reference element.
- **Counterexample witness**: `erratum_elemStrainDispMatrix2D_missing_half_witness`
  (`Papers/arxiv_2505_00834/DiscreteReconstruction.lean`) evaluates the standard Q1 shape-function
  gradients at the center `(1/2, 1/2)` of `[0, 1]^2` on nodal displacements from the rigid
  rotation `u(x, y) = (-y, x)`: the corrected matrix gives exact zero strain `0`, while the matrix
  omitting `1/2` in entry `(2, 4)` yields shear strain `-1/4 ≠ 0`.
- **Formalization resolution**: `elemStrainDispMatrix2D` includes the uniform `1/2` factor across
  the entire shear row (`elemStrainDispMatrix2D_mulVec`).

### 4. Unqualified Hydrostatic Non-Existence Counterexample (Section 2, Line 120)

- **Source location**: Section 2, `hedm_strain_recovery.tex:120` (proof of Theorem 1).
- **Source text**: *"Consider a homogeneous isotropic material (`N_g = 1`) with Young's modulus
  `Y > 0`, Poisson's ratio `\nu > 0`, and observed hydrostatic strain state: `E = \varepsilon I`.
  There is no elasticity solution that satisfies a zero traction condition on the lateral
  surfaces."*
- **Note**: As stated without conditions on the axial load `F` or transverse tractions on
  `\partial_t \Omega`, existence is not universally ruled out. Testing weak equilibrium against axial
  coordinate displacements (`isotropic_axial_compatibility`) yields the compatibility law
  `(z_{\mathrm{top}} - z_{\mathrm{bot}}) F = (d \lambda + Y / (1 + \nu)) \varepsilon` between parallel
  loaded end planes `x_k = z_{\mathrm{top}}, z_{\mathrm{bot}}`. Non-existence holds unconditionally
  whenever `F` violates this law (`not_exists_isotropic_hydrostatic_of_ne`, in particular at `F = 0`
  and `\varepsilon \neq 0` in `not_exists_isotropic_hydrostatic_zero_force`), or for *all* `F` when
  transverse end tractions on `\partial_t \Omega` vanish (`not_exists_isotropic_hydrostatic_of_zero_transverse`,
  `1 < d`). When `F` satisfies the compatibility relation and tangential shear tractions are allowed
  on `\partial_t \Omega`, an equilibrated solution with traction-free lateral sides can exist.
- **Counterexample witness**: `erratum_hydrostatic_compatible_existence_witness`
  (`Papers/arxiv_2505_00834/SquareHydrostaticWitness.lean`) constructs the bounded connected
  Lipschitz square `\Omega = (-1, 1)^2 \subseteq \mathbb{R}^2` (`Y = 1`, `\nu = 1/4`, `E_0 = I`,
  `F = 4/5`, loaded edges `[-1, 1] × {±1}` and traction-free lateral edges `{±1} × (-1, 1)`) and
  an explicit equilibrated traction `t(x) = ((2F / I_{xx}) x_0,\, (F / A) x_1)` in `\mathcal{T}_F`
  whose weak Neumann elasticity solution `u = \mathcal{S}(t)` attains grain-averaged strain
  `E_0 = I`.
- **Formalization resolution**: `ZeroOrInfinite.lean` proves the sharp compatibility identity
  `isotropic_axial_compatibility` and all three qualified non-existence theorems
  (`not_exists_isotropic_hydrostatic_of_ne`, `not_exists_isotropic_hydrostatic_zero_force`, and
  `not_exists_isotropic_hydrostatic_of_zero_transverse`).

### 5. Implicit Orthogonality Hypotheses in Equations (11) and (12)

- **Source location**: Section 3.1, Equations (11) and (12) (`hedm_strain_recovery.tex:166–172`;
  see also Appendix A, lines 505–506).
- **Source text**: Choosing `P` as *"the projection matrix onto `\ker C`"* and `f_F` as the
  uniform traction field satisfying `C f_F = c_F`, the text rewrites Equation (11),
  `\min_{\{f : C f = c_F\}} \|Lf - E\|_2^2 + (\lambda^2 / F^2) \|f\|_2^2`, as Equation (12),
  `\min_f \|L(Pf + f_F) - E\|_2^2 + (\lambda^2 / F^2) \|f\|_2^2`.
- **Note**: Because the regularization penalty in Equation (12) is `\|f\|_2^2` rather than
  `\|P f + f_F\|_2^2`, exact equivalence between minimizers of Equations (11) and (12) via
  `g^\star = P f^\star + f_F` fails in general unless **both** of the following omitted conditions
  hold:
  1. `P` must be the **orthogonal** projector onto `\ker C` (`P^\top = P`, as realized by the QR
     projector `P = I - Q Q^\top` in Appendix A line 506) rather than an arbitrary oblique
     projection (`P^2 = P`); and
  2. `f_F` must be orthogonal to `\ker C` (`f_F \in \operatorname{range} C^\top`), rather than an
     arbitrary solution of `C f_F = c_F`.
- **Counterexample witness**: `erratum_tikhonov_equivalence_counterexample`
  (`Papers/arxiv_2505_00834/DiscreteReconstruction.lean`) verifies both failure modes on explicit
  `2 × 2` systems (`\lambda = F = 1`):
  - *(a) Non-orthogonal `f_F` with orthogonal `P`*: With `C = [[0, 1]]`, `Q = [[0], [1]]`,
    `P = I - Q Q^\top = \mathrm{diag}(1, 0)`, `L = 0`, `E = 0`, `c_F = (1)`, and `f_F = (1, 1)`
    (`C f_F = c_F`, `f_F \notin \operatorname{range} C^\top`), `f^\star = (0, 0)` minimizes
    Equation (12), yet `P f^\star + f_F = (1, 1)` has constrained objective `2 > 1` achieved by
    `(0, 1)`.
  - *(b) Oblique `P` with `f_F = 0 \in \operatorname{range} C^\top`*: With `C = [[0, 1]]`,
    `P = [[1, 3], [0, 0]]` (`P^2 = P`, `\operatorname{range} P = \ker C`, `P^\top \neq P`),
    `L = [[1, 0]]`, `E = (1)`, and `f_F = (0, 0)`, the unique minimizer of Equation (12) is
    `f^\star = (1/11, 3/11)` with `P f^\star = (10/11, 0) \neq f^\star`, and `P f^\star + f_F`
    has constrained objective `101/121 > 1/2` achieved by `(1/2, 0)`.
- **Formalization resolution**: `constrained_iff_unconstrainedProjected_minimizer` and
  `existsUnique_bestApproximateReconstruction` include the explicit hypotheses `P.IsSymm` and
  `fF ∈ LinearMap.range Cᵀ.toEuclideanLin`, while standalone existence and uniqueness of each
  problem hold under minimal assumptions (`existsUnique_unconstrainedProjectedTikhonov` and
  `existsUnique_constrainedTikhonov`). Moreover, `uniformAxialLoad3D_mem_range_transpose` proves
  that any piecewise-constant axial load `uniformAxialLoad3D` for the global 3D equilibrium
  matrix `nodalEquilibriumGlobal3D` unconditionally lies in `\operatorname{range} C^\top`, and
  `uniformAxialLoad3D_eq_and_mem_range_transpose` establishes both `C f_F = c_F` and
  `f_F \in \operatorname{range} C^\top` whenever the top and bottom boundary node sets are nonempty
  with equal `(x_0, x_2)` centroids.

## Source & Attribution

- **Title**: *On recovering intragranular strain fields from grain-averaged strains obtained by high-energy X-ray diffraction microscopy*
- **Author(s)**: C. K. Cocke, A. Akerson, S. F. Gorske, K. T. Faber, K. Bhattacharya
- **Copyright**: Copyright © 2025 C. K. Cocke, A. Akerson, S. F. Gorske, K. T. Faber, K. Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00834 (`arXiv:2505.00834v1`); arXiv cond-mat.mtrl-sci (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2505_00834` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical scope**: Sections 2, 3.1, 4, and Appendix A of `arXiv:2505.00834v1`, covering the continuous linear-elasticity Neumann inverse problem, Korn coercivity and Lax–Milgram well-posedness on rigid-body-free `H¹` fields, injectivity of the Neumann solution operator, infinite dimensionality of kernel fields, Theorem 1 (zero or infinite solutions), isotropic hydrostatic compatibility and non-existence conditions, Remark 2 (unregularized non-uniqueness vs. unique regularized Tikhonov reconstruction), discrete finite-element operators and best-approximate reconstruction, and continuous/discrete worst-case kernel strain uncertainty bounds and monotonicity.
- **Outside mathematical theorem scope**: Sections 3.2–3.4 and Appendices B–C report computational finite-element/LSMR experiments (deal.II/Trilinos) and experimental AlON ff-HEDM diffraction measurements rather than mathematical theorems; similarly, the Saint-Venant exponential decay discussion in Section 4 (Figure 5, line 268) is presented in the source as a numerical observation ("We are unaware of any rigorous results in heterogeneous polycrystals", line 247) and is not claimed as a theorem in the source or here.
- **Notation and convention notes**:
  - Equation (3) (`hedm_strain_recovery.tex:88`) writes `E_g = (1/2) ∫_{Ω_g} (∇u + ∇uᵀ) dV` without normalizing by `vol(Ω_g)`, whereas Appendix A Equation (19) (`hedm_strain_recovery.tex:485`) defines the discrete grain-averaging weights `vol(E_j) / vol(Ω_i)`; `grainAvgOp` follows Equation (3) directly and `grainAveragingMatrix` follows Equation (19).
  - Equation (2) (`hedm_strain_recovery.tex:84`) prescribes opposing-end axial force integrals with `+F` on `∂_t^t Ω` and `-F` on `∂_t^b Ω` (followed verbatim by `admissibleTractionSet`), whereas Appendix A Equation (20) (`hedm_strain_recovery.tex:494–505`) reverses the sign convention (`C_node` rows 2–3 `-I(x)` and `1 - I(x)` with `c_F = (0, F, F, 0, 0, 0, 0)ᵀ`) so that `C f = c_F` prescribes `-F` on `∂_t^t Ω` and `+F` on `∂_t^b Ω` (followed verbatim by `nodalEquilibriumMatrix3D`, `equilibriumRhs3D`, and `nodalEquilibrium_force_and_moment_balance`), and Section 3.4 reports `F = -1700 N` for a compressive experimental load.
  - Five minor statement discrepancies identified in the source preprint (Equations (11)/(12), (13), (14), (18), and the unqualified hydrostatic non-existence statement at line 120) are documented with compiling counterexample witnesses in `## Formalization Notes`.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [`ContinuousFormulation.lean`](Papers/arxiv_2505_00834/ContinuousFormulation.lean) | Section 2, Eqs. (1a)–(1d) (`hedm_strain_recovery.tex:74–80`) | `ElasticityTensorField`, `heteroElasticBilin`, `rigidBodyFreeSubmodule`, `exists_rigidMotion_of_strain_eq_zero`, `disjoint_ker_sobolevSymmStrainL_rigidBodyFreeSubmodule` |
| [`KornProjection.lean`](Papers/arxiv_2505_00834/KornProjection.lean) | Section 2, Eq. (1d) (`hedm_strain_recovery.tex:79`) | `korn_rigidBodyFree_inequality`, `rigidElasticBilin`, `isCoercive_rigidElasticBilin`, `rigidMotionH1Vec`, `exists_rigidMotion_sub_mem_rigidBodyFreeSubmodule` |
| [`SolutionOperator.lean`](Papers/arxiv_2505_00834/SolutionOperator.lean) | Section 2, Eqs. (2)–(7) (`hedm_strain_recovery.tex:83–114`) | `TractionL2`, `equilibratedTractionSubmodule`, `zeroForceTractionSubmodule`, `admissibleTractionSet`, `elasticSolutionOp`, `elasticSolutionOp_weak_full`, `injective_elasticSolutionOp`, `grainAvgOp`, `forwardStrainOp` |
| [`DiscreteReconstruction.lean`](Papers/arxiv_2505_00834/DiscreteReconstruction.lean) | Section 3.1 & Appendix A, Eqs. (10)–(12), (15)–(20) (`hedm_strain_recovery.tex:159–171, 449–506`) | `cubicVoigtMatrix`, `crystalAxisStiffness`, `boundaryExtensionMatrix`, `elemStrainDispMatrix2D`, `erratum_elemStrainDispMatrix2D_missing_half_witness`, `grainAveragingMatrix`, `nodalEquilibriumMatrix3D`, `nodalEquilibriumGlobal3D`, `uniformAxialLoad3D_eq_and_mem_range_transpose`, `discreteForwardOp`, `discrete_zero_or_infinite_solutions`, `qrNullSpaceProjector`, `existsUnique_unconstrainedProjectedTikhonov`, `existsUnique_constrainedTikhonov`, `existsUnique_bestApproximateReconstruction`, `erratum_tikhonov_equivalence_counterexample` |
| [`ZeroOrInfinite.lean`](Papers/arxiv_2505_00834/ZeroOrInfinite.lean) | Section 2, Theorem 1 & Remark 2, Eqs. (8)–(9) (`hedm_strain_recovery.tex:98–133`) | `isAtomless_euclideanSurfaceMeasure_restrict`, `not_finiteDimensional_zeroForce_ker_forwardStrainOp`, `continuous_zero_or_infinite_solutions`, `witness_unitBall_infinite`, `isotropicCrystalField`, `isotropic_axial_compatibility`, `not_exists_isotropic_hydrostatic_of_ne`, `not_exists_isotropic_hydrostatic_zero_force`, `not_exists_isotropic_hydrostatic_of_zero_transverse`, `unregularized_continuous_lsq_zero_or_infinite`, `existsUnique_regularizedContinuousLsq` |
| [`UncertaintyQuantification.lean`](Papers/arxiv_2505_00834/UncertaintyQuantification.lean) | Section 4, Eqs. (13)–(14) (`hedm_strain_recovery.tex:250–266`) | `subdomainStrainNormSq`, `cylindricalSubdomain`, `kernelFieldSubmodule`, `continuousMaxUncertainty`, `continuous_kernel_discrepancy_strain_bound`, `continuousMaxUncertainty_cylindricalSubdomain_mono`, `discreteStrainGramian`, `discrete_maxEigenvalue_eq_sSup_unitKernel`, `discrete_uncertainty_discrepancy_bound`, `erratum_eq254_factor_four_witness`, `erratum_oblique_projection_counterexample` |
| [`SquareHydrostaticWitness.lean`](Papers/arxiv_2505_00834/SquareHydrostaticWitness.lean) | Section 2 (`hedm_strain_recovery.tex:120`) | `unitSquare2`, `isBoundedLipschitzDomain_unitSquare2`, `erratum_hydrostatic_compatible_existence_witness` |

## Verification

```bash
lake build
lake exe axioms --root Papers
```
