# Formalization of `arXiv:2503.04024v1`: An Optimal Petrov–Galerkin Framework for Operator Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical subtleties and typographical slips identified in the compiled source
`manuscript_arxiv_v1.tex` (`arXiv:2503.04024v1`: Philip Charles,
Deep Ray, Yue Yu, Joost Prins, Hugo Melchers, Michael R. A. Abdelmalik, Jeffrey Cochran, Assad A.
Oberai, Thomas J. R. Hughes, and Mats G. Larson, *An optimal Petrov-Galerkin framework for operator
networks*), together with the compiling genuine-carrier counterexamples and sharp amended results
formalized under standard Lean axioms in `Papers/arxiv_2503_04024/Errata.lean` and
`Papers/arxiv_2503_04024/VariationalPG.lean`.

---

### 1. Riesz Symmetrization Operator (Eq. (2.5)) and Invertibility of `R`

* **Source location**: `manuscript_arxiv_v1.tex`, Section 2.1, lines 140–146 (Eq. (2.5)),
  and Section 2.2, lines 200–202 (`arXiv:2503.04024v1`).
* **Source statement**: The text applies the Riesz representation theorem to an inner product
  `(·, ·)_†` on `V` to obtain an operator `R : V → V` satisfying `a(u, w; g) = (u, R(w))_†` for all
  `u, w ∈ V`, and subsequently remarks (lines 200–202) that invertibility of `R` is guaranteed by
  bilinearity of `a(·, ·; g)` when `V = H^1_0(Ω)`.
* **Obstruction**:
  1. When `‖·‖_†` is chosen to be the `L²(Ω)` norm on `V = H^1_0(Ω)` (as in Section 4, line 551),
     `(V, (·, ·)_{L²})` is incomplete, so the Riesz representation theorem does not apply on `V` with
     respect to `(·, ·)_†` and an operator `R : V → V` need not exist.
  2. Even when `(V, (·, ·)_†)` is complete (for instance `V = H^1_0(Ω)` with its own Hilbert norm),
     bilinearity and continuity alone do not imply invertibility of `R`; coercivity (or an inf–sup
     condition) is required.
* **Counterexamples in Lean (`Papers.arxiv_2503_04024`)**:
  * `not_exists_l2_riesz_representer_dirichlet_tent` and `not_exists_l2_riesz_operator_dirichlet`:
    on `Ω = (0, 1)` (`unitIntervalOpen`) with pure diffusion `κ = 1`, `c = 0` and optimal norm
    `L²(0, 1)`, the piecewise-linear tent function `tentFunction1D` (`x ↦ min(x, 1 - x)`) lies in
    `W^{1,2}_0(0, 1)` and satisfies `a(φ, tentFunction1D) = 2 φ(1/2)` for all `φ ∈ C_c^∞(0, 1)`
    (`pureDiffusionDirichlet_ofTestFunction_tentFunction1D`), which is unbounded in `L²(0, 1)`. Thus
    no `v ∈ L²(0, 1)` represents `u ↦ a(u, tentFunction1D)` and no `R : H^1_0(0, 1) → H^1_0(0, 1)`
    satisfies Eq. (2.5).
  * `not_bijective_rieszSymm_zero`: on `V = W^{1,2}_0(0, 1)` equipped with its complete `H^1` norm
    (`hι = ContinuousLinearEquiv.refl ℝ V`), the zero continuous bilinear form induces
    `rieszSymm 0 hι = 0`, which is not bijective because `tentFunction1D ≠ 0`.
* **Adjusted formulations**:
  * When `a` is coercive on a real Hilbert space `V` and `hι : V ≃L[ℝ] H_dag` is a continuous
    linear isomorphism onto a Hilbert space `H_dag` (i.e., `‖·‖_†` is equivalent to the `V`-norm),
    `rieszSymmEquiv ha hι` and `rieszSymm_bijective ha hι` prove that `rieszSymm a hι` and
    `adjointWeighting ha hι.toContinuousLinearMap` are mutually inverse continuous linear
    isomorphisms `V ≃L[ℝ] V`.
  * For arbitrary continuous inner-product embeddings `ι : V →L[ℝ] H_dag` (including
    `TauCeti.W1p0.valueL : W^{1,2}_0(Ω) →L[ℝ] L²(Ω)`), the adjoint formulation
    Eq. (2.11) remains unconditionally uniquely solvable via Lax–Milgram
    (`existsUnique_adjointWeighting`, `existsUnique_l2_adjointWeighting_dirichlet`), and
    Petrov–Galerkin best-approximation optimality holds directly without `R`
    (`pg_optimality_of_adjoint`).

---

### 2. Mixed-Boundary Coercivity of Advection–Diffusion Under `∇ · c = 0`

* **Source location**: `manuscript_arxiv_v1.tex`, Section 2, lines 116–125 (Eq. (2.2)), and
  Section 2.1, lines 134–138 (Eq. (2.4), `arXiv:2503.04024v1`).
* **Source statement**: The problem setup partitions the boundary into `Γ = Γ_D ∪ Γ_η` and asserts
  that coercivity of `a(u, w; κ, c) = (κ ∇u, ∇w) + (c · ∇u, w)` is guaranteed by assuming
  `∇ · c = 0` (line 138).
* **Obstruction**: Integration by parts of `∫_Ω (c · ∇u) u` gives
  `-(1/2) ∫_Ω (∇ · c) u^2 + (1/2) ∫_{Γ_η} (c · n) u^2`. When `Γ_η ≠ ∅`, `∇ · c = 0` alone does not
  prevent an inflow boundary flux (`c · n < 0` on `Γ_η`) from making `a(u, u)` negative.
* **Counterexample in Lean (`Papers.arxiv_2503_04024`)**:
  * `not_isCoercive_advectionDiffusionFormMixed_of_inflow`: on `Ω = (0, 1)` with left Dirichlet
    boundary `Γ_D = {0}`, nonzero right Neumann boundary `Γ_η = {1}`, constant diffusivity
    `κ = 1 > 0`, and smooth divergence-free inflow velocity `inflowVelocity1D` (`c(x) = -4`,
    `∇ · c = 0` everywhere), the nonzero function `coordMixed1D` (`u(x) = x ∈ H^1((0, 1), {0})`)
    satisfies `a(u, u) = -1 < 0`, giving a counterexample to coercivity of `advectionDiffusionFormMixed`.
* **Adjusted formulations**:
  * Under homogeneous Dirichlet boundary conditions on all of `∂Ω` (`V = W^{1,2}_0(Ω)`), `∇ · c = 0`
    implies coercivity unconditionally
    (`isCoercive_advectionDiffusionFormDirichlet_of_contDiff_divFree`).
  * Under mixed boundary conditions `H^1(Ω, Γ_D)` with `σ_∂(Γ_D) > 0` on a preconnected bounded
    Lipschitz domain, coercivity holds whenever the drift diagonal integral `∫_Ω ⟪c, ∇u⟫ u ≥ 0`
    (as holds when `∇ · c = 0` and `c · n ≥ 0` on `Γ_η`,
    `isCoercive_advectionDiffusionFormMixed_of_nonneg_drift`) or when drift is bounded by the
    mixed-Poincaré constant (`isCoercive_advectionDiffusionFormMixed_of_poincare`,
    `isCoercive_advectionDiffusionFormMixed_of_small_drift`).

---

### 3. Missing Square in the Discrete `L^2` Quadrature Norm Formula (Eq. (3.11))

* **Source location**: `manuscript_arxiv_v1.tex`, Section 3.1, line 334 (Eq. (3.11),
  `arXiv:2503.04024v1`).
* **Source display**: Prints `‖u‖_{†, h}^2 = ∑_{l=1}^{N_o} \hat{γ}_l u(\hat{x}_l) ≈ ‖u‖_†^2`,
  omitting the square on `u(\hat{x}_l)`.
* **Counterexample & repair in Lean (`Papers.arxiv_2503_04024`)**:
  * `unsquared_quadrature_sum_neg_on_gaussLegendre`: for every `(M + 1)`-point Gauss–Legendre rule
    `R = Quadrature.gaussLegendreUnitRule M` on `(0, 1)`, the weights are strictly positive and sum
    to `1`, yet for `u ≡ -1` the literal unsquared sum evaluates to `-1 < 0` (so it cannot represent
    a real squared norm), while the squared sum `discreteNormSq R.nodes R.weights u` equals `1 =
    ∫_0^1 u(x)^2 dx`.
  * `discreteNormSq_nonneg_of_isPositive` and `discreteNormSq_gaussLegendre_poly_eq_integral` prove
    non-negativity and exact integration of `p(x)^2` for polynomials of degree `≤ M`.

---

### 4. Typographical Parameter `K` in the 1D Advection–Diffusion Boundary-Layer Basis (Section 4.4)

* **Source location**: `manuscript_arxiv_v1.tex`, Section 4.4, lines 944–945 (`arXiv:2503.04024v1`).
* **Source display**: In the formula for `h(x, n)`, the second exponential is printed as
  `e^{\frac{c}{K}(1 - x)}` (capital `K`) instead of `e^{\frac{c}{κ}(1 - x)}`.
* **Counterexample & repair in Lean (`Papers.arxiv_2503_04024`)**:
  * `advDiffBoundaryLayerRaw1D_zero_ne_zero`: retaining an independent parameter `K ≠ κ` with
    `c, κ, K ≠ 0` gives `advDiffBoundaryLayerRaw1D c κ K m 0 ≠ 0`, violating homogeneous Dirichlet
    boundary conditions at `x = 0`.
  * `advDiffBoundaryLayerRaw1D_same`, `advDiffBoundaryLayer1D_zero_one`, and
    `advDiffBoundaryLayer1D_solves_ode`: setting `K = κ` recovers `advDiffBoundaryLayer1D`, which
    vanishes at both `0` and `1` and solves the exact adjoint ODE `-κ Φ'' - c Φ' = √2 sin((m + 1) π x)`.

---

### 5. Repeated Spatial Variable `x` in the 2D Tensorized Sine Basis (Section 4.5)

* **Source location**: `manuscript_arxiv_v1.tex`, Section 4.5, line 1098 (`arXiv:2503.04024v1`).
* **Source display**: Prints `\Phi_{i, j}(x) = 2 \sin(i \pi x) \sin(j \pi x)` for `1 ≤ i, j ≤ 10`,
  repeating the first coordinate `x` in both sine factors instead of `2 \sin(i \pi x) \sin(j \pi y)`.
* **Counterexample & repair in Lean (`Papers.arxiv_2503_04024`)**:
  * `repeatedXSine2D_zero_one_eq_one_zero` and `not_linearIndependent_repeatedX_sine2D`: the literal
    repeated-`x` expression satisfies `repeatedXSine2D (0, 1) = repeatedXSine2D (1, 0)` and is
    therefore not linearly independent over `ℝ` (hence cannot be a 100-element orthonormal basis).
  * `sineBasis2D`, `sineBasis2D_eq_zero_on_boundary`, and `integral_sineBasis2D_mul`: the intended
    tensorized product `2 \sin((i + 1) \pi x_0) \sin((j + 1) \pi x_1)` vanishes on `∂([0, 1]^2)` and
    is orthonormal in `L^2((0, 1)^2)`.

## Source & Attribution

- **Title**: *An optimal Petrov-Galerkin framework for operator networks*
- **Author(s)**: Philip Charles, Deep Ray, Yue Yu, Joost Prins, Hugo Melchers, Michael R. A. Abdelmalik, Jeffrey Cochran, Assad A. Oberai, Thomas J. R. Hughes, Mats G. Larson
- **Copyright**: Copyright © 2025 Philip Charles, Deep Ray, Yue Yu, Joost Prins, Hugo Melchers, Michael R. A. Abdelmalik, Jeffrey Cochran, Assad A. Oberai, Thomas J. R. Hughes, Mats G. Larson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04024 (`arXiv:2503.04024v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a Lean 4 formalization of Philip Charles, Deep Ray, Yue Yu, Joost Prins,
Hugo Melchers, Michael R. A. Abdelmalik, Jeffrey Cochran, Assad A. Oberai, Thomas J. R. Hughes, and
Mats G. Larson, *An optimal Petrov-Galerkin framework for operator networks*
(`arXiv:2503.04024v1`, compiled source: `manuscript_arxiv_v1.tex`).

All declarations live strictly in `namespace Papers.arxiv_2503_04024` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`TauCeti.W1p`, `TauCeti.W1p0`,
`TauCeti.PDE.scalarMixedDirichletSubmodule`, `TauCeti.PDE.energyFormH1L`, `IsCoercive`,
`Matrix.gramMass`, `Real.homogP1Submodule`, `Real.globalP1Interp`, `NeuralNetwork.ANN`,
`Quadrature.UnitRule`, `ZMod.dft`), and every theorem is verified **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional custom
axioms or unproved conjecture hypotheses.

## Module Structure

* [`Papers/arxiv_2503_04024.lean`](Papers/arxiv_2503_04024/) — Top-level umbrella module exporting
  the entire formalization.
* [`VariationalPG.lean`](Papers/arxiv_2503_04024/VariationalPG.lean) — Section 2 (Problem Formulation):
  * Advection–diffusion bilinear forms on `W^{1,2}(Ω)`, `W^{1,2}_0(Ω)`, and the mixed-Dirichlet
    subspace `H^1(Ω, Γ_D)` (`advectionDiffusionMatrix`, `advectionDiffusionForm`,
    `advectionDiffusionFormDirichlet`, `advectionDiffusionFormMixed`), with coercivity via Poincaré
    drift smallness and via divergence-free integration by parts on `C_c^∞(Ω)`.
  * Lax–Milgram well-posedness (`pdeForcingFunctional`, `IsWeakSolution`, `weakSolution`,
    `existsUnique_weakSolution`).
  * Adjoint weighting construction (`adjointWeighting`, `existsUnique_adjointWeighting`) and Riesz
    symmetrization (`rieszSymm`, `symmetrized_weakForm_iff`, `rieszSymm_adjointWeighting`).
  * Equivalence between best approximation (`IsBestApprox`) and orthogonality
    (`isBestApprox_iff_isOrthogonalCondition`), Lemma 2.1 (`pg_optimality_of_adjoint`,
    `pg_optimality_of_riesz`), symmetrized Petrov–Galerkin equivalence (`symmetrized_pg_iff_pg`),
    and unique Gram-mass solvability (`pgSolution`, `existsUnique_pgSolution`,
    `existsUnique_bestApprox`).
* [`PGVarMiON.lean`](Papers/arxiv_2503_04024/PGVarMiON.lean) — Section 3 (Petrov–Galerkin VarMiON), Section 3.1,
  Section 3.2 (Theoretical analysis of PG-VarMiON), and algebraic comparisons from Section 4.2:
  * Exact and quadrature load vectors (`exactLoadVec`, `quadLoadVec`, matrix mixing equivariance),
    PG-VarMiON branch/evaluation (`sensorMatrix`, `pgVarmionBranch`, `pgVarmionEval`,
    `approxWeightingFun`), and `M *ᵥ β = ℓ_{Ψ̂, h}(f, η)`.
  * Gram–Schmidt orthonormalization preserving trial span (`gramSchmidtTrialBasis`,
    `gramMass_gramSchmidtTrialBasis`).
  * Baseline network models (`lDeepONetEval`, `bnetEval`, `pgVarmionEval_zero_bdry_eq_bnetEval`,
    `neuralOperatorEval`, `fnoLayer`) and discrete/subsampled training losses (`discreteNormSq`,
    `pgVarmionLoss`, `pgVarmionSubsampledLoss`).
  * Lemma 3.1 (`norm_sq_sum_inv_gramMass`), inverse mass-matrix Rayleigh quotient
    bounds (`inv_gramMass_rayleigh_bounds`, `pgVarmion_proj_diff_rayleigh_bounds`), Pythagorean
    decomposition (`pgVarmion_pythagorean_error_sq`, `projError_le_pgVarmionError`), trace
    compatibility (`partialBoundaryTraceL_ae_eq_approxWeightingFun`), and Theorem 3.1
    (`pgVarmion_generalization_error_bound`,
    `pgVarmion_generalization_error_bound_dirichlet`).
  * Remark 3.1 `P_1` finite-element rates (`homogP1_bestApprox_l2_sq_le`,
    `globalP1Interp_h1_seminorm_sq_le`) and Remark 3.2 explicit `O(1/L)` 1D boundary-trace scaling
    (`trace_sq_endpoints_le_inv_length`, `inv_length_le_trace_const_sq`).
* [`BenchmarkPDEs.lean`](Papers/arxiv_2503_04024/BenchmarkPDEs.lean) — Section 4 (Numerical Results):
  * Random Fourier forcing families (`forcingSample1D`, `forcingSample2D`, smoothness, `[-1, 1]`
    bounds), three-ReLU hat activation (`hatAct`), exponential Dirichlet cutoff (`dirichletCutoff`),
    MLP architectures (`ann1DDiff` with `1180` parameters, `ann1DAdvDiff` with `3805` parameters).
  * 1D unit interval `unitIntervalOpen`, endpoints `leftEndpoint1D` and `rightEndpoint1D`, 1D/2D
    orthonormal sine trial bases (`sineBasis1D`, `sineBasis2D`), exact pure-diffusion and
    boundary-layer advection–diffusion adjoint ODEs (`pureDiffusionWeight1D`,
    `advDiffBoundaryLayer1D`), and the 2D rotating-vortex field (`vortexVelocity2D`,
    `div_vortexVelocity2D_eq_zero`, `existsUnique_weakSolution_vortexAdvDiff_unitSquare2D`).
* [`Errata.lean`](Papers/arxiv_2503_04024/Errata.lean) — Amended statements (`rieszSymmEquiv`,
  `isCoercive_advectionDiffusionFormMixed_of_nonneg_drift`,
  `isCoercive_advectionDiffusionFormMixed_of_poincare`,
  `isCoercive_advectionDiffusionFormMixed_of_small_drift`) and compiling genuine-carrier
  counterexamples for the five source subtleties documented in `## Formalization Notes`.
* [`EndToEndWitness.lean`](Papers/arxiv_2503_04024/EndToEndWitness.lean) — Composite midpoint quadrature convergence
  (`midpoint_quadrature_error_le`), Sobolev `W^{1,2}` lifting of arbitrary-depth `hatAct` networks
  (`liftANNChainHat`, `liftANNHat1D`, `liftPGVarmionMLP1D`), and joint end-to-end 2-mode
  homogeneous-Dirichlet (`endToEnd_pgVarmion_dirichlet_twoMode`) and mixed Dirichlet–Neumann
  (`endToEnd_pgVarmion_mixed_twoMode`) instantiations of Theorem 3.1.

## Scope Notes

* **Empirical experiments**: Training runs (Adam/AdamW optimization trajectories, Nutils cubic B-spline
  reference solutions, Gaussian random field test sets, and numerical accuracy tables/plots in
  Section 4) are computational experiments rather than mathematical theorems and are not executed as
  numerical simulations in Lean; all mathematical network architectures, forcing families, basis
  constructions, PDE formulations, and error bounds underlying Section 4 are formalized.
* **Statement refinements & formalization notes**: Five mathematical/typographical subtleties in
  `arXiv:2503.04024v1` (incompleteness of `(H^1_0, L^2)` for Eq. (2.5) and necessity of
  coercivity for invertibility of `R`, mixed-boundary inflow non-coercivity under `∇ · c = 0`,
  missing square in Eq. (3.11), exponent `K` vs. `κ` in the Section 4.4 1D boundary-layer basis,
  and repeated `x` in the Section 4.5 2D sine basis) are proved via explicit counterexamples and
  amended statements in `Errata.lean`; see `## Formalization Notes`.
