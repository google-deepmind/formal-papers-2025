# Formalization of `arXiv:2502.17205v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer
thin film flow with a perfectly soluble anti-surfactant* (`arXiv:2502.17205v2`, DOI
`10.1137/25m1736992`, SIAM Journal on Applied Mathematics).

## Formalization Notes

Formalization notes identified during the Lean 4 formalization of Rahul Barthwal and Christian
Rohde, *A hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant*
(`arXiv:2502.17205v2`, DOI `10.1137/25m1736992`, source file `main.tex`). Every mathematical
counterexample and adjusted formulation below is machine-checked in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Genuine Nonlinearity Directional Derivatives (Section 3.2, `main.tex:995`)

- **Printed formula (`main.tex:995`, `arXiv:2502.17205v2`)**:
  `∇_U λ_2 · r_2 = 3 f b` and `∇_U λ_4 · r_4 = 3 g q`.
- **Note**: Using the paper's `eigenval2`, `eigenval4`, `rightEigenvector2`, and
  `rightEigenvector4`, direct differentiation yields
  `∇_U λ_2 · r_2 = 3 (f b - 3 g q) / (4 q) < 0` on `U` and `∇_U λ_4 · r_4 = 3 g > 0`. The
  qualitative conclusion of genuine nonlinearity in the 2nd and 4th fields still holds everywhere on
  `U = {(f, b, g, q) > 0 : f b < g q}`.
- **Formal verification**: `Papers.arxiv_2502_17205.gradEigenval2_dot_r2`,
  `Papers.arxiv_2502_17205.gradEigenval4_dot_r4`, and
  `Papers.arxiv_2502_17205.erratum_eq_GL_eigenval_grad_dot` (disproving both printed formulas on
  `(1, 1, 2, 2) ∈ U`, and disproving `3 f b` everywhere on `U`).

### 2. Fourth Riemann Invariant Gradient (Proof of Lemma 4.1, `main.tex:1056`)

- **Printed formula (`main.tex:1056`, `arXiv:2502.17205v2`)**: The second component of
  `∇_U w_4(U)` is printed as `f / (b q)^{1/4}`.
- **Note**: Since `w_4(f, b, g, q) = (f b + g q) / (g q)^{1/4}` does not involve `b` in its
  denominator, the true second component is `f / (g q)^{1/4}`.
- **Formal verification**: `Papers.arxiv_2502_17205.hasFDerivAt_riemannInv4` and
  `Papers.arxiv_2502_17205.erratum_lemma_grad_riemannInv4` (witness `(2, 3, 5, 7) ∈ U`).

### 3. General Entropy-Flux Formula (Theorem 4.3, `main.tex:1082–1083`)

- **Printed formula (`main.tex:1082–1083`, `arXiv:2502.17205v2`)**:
  `Q[f, b, g, q] = ψ(f b) + (f b)^{3/2} μ(b / √(f b)) + √(g q) ν(q / √(g q)) (f b + g q) - ln((f b + g q)^{3/2}) - f b / (2 (f b + g q))`.
- **Note**: Two scalar factors in `Q` were mis-transcribed from the Riemann-invariant expression in
  `main.tex:1105` (where `(1/2) u^{3/2} μ(ξ)` and
  `(1/2) √v ν(τ) (η v^{1/4} + u) = √(g q) ν (f b + g q / 2)` are correct):
  1. `(f b)^{3/2} μ(...)` is missing the prefactor `1/2`.
  2. `(f b + g q)` multiplying `√(g q) ν(...)` should be `(f b + g q / 2)`.
- **Formal verification**: `Papers.arxiv_2502_17205.erratum_theo1_printed_flux_not_entropyPair`
  disproves `IsEntropyPair` for the printed formula with `ρ = ψ = 0`, `μ = ν = 1`; the repaired
  pair `(familyEntropy, familyEntropyFlux)` and its square-root ratio form
  `(familyEntropySqrt, familyEntropyFluxSqrt)` are proved to satisfy `IsEntropyPair` in
  `Papers.arxiv_2502_17205.familyEntropy_isEntropyPair`,
  `Papers.arxiv_2502_17205.familyEntropy_isEntropyPair_of_contDiffOn`,
  `Papers.arxiv_2502_17205.familyEntropySqrt_isEntropyPair`, and
  `Papers.arxiv_2502_17205.familyEntropySqrt_isEntropyPair_of_contDiffOn`.

### 4. Convex Entropy Flux (Theorem 4.4, `main.tex:1120`)

- **Printed formula (`main.tex:1120`, `arXiv:2502.17205v2`)**: The last term of `Qbar[f, b, g, q]`
  is printed as `g^{5/2} √q (f b + g q / 2)`.
- **Note**: Setting `ν(τ) = τ^{-1} = g / q` in `√(g q) ν(q / g) (f b + g q / 2)` gives
  `√(g q) (g / q) (f b + g q / 2) = (g^{3/2} / √q) (f b + g q / 2)`, not
  `g^{5/2} √q (f b + g q / 2)`.
- **Formal verification**:
  `Papers.arxiv_2502_17205.erratum_entropyTheorem_printed_flux_not_entropyPair` disproves
  `IsEntropyPair` for `printedConvexEntropyFlux`; the repaired flux `convexEntropyFlux` is proved in
  `Papers.arxiv_2502_17205.convexEntropy_isEntropyPair`.

### 5. Hessian Matrix Off-Diagonal Entry (Proof of Theorem 4.4, `main.tex:1128–1129`)

- **Printed formula (`main.tex:1128–1129`, `arXiv:2502.17205v2`)**: The `(0, 1)` and `(1, 0)`
  entries of `H_{Ebar}` are printed as
  `(4 - 3 √(f b)) / (4 b^2 f^2) + (b f - g q) / (b f + g q)^3`.
- **Note**: Differentiating `Ebar` gives
  `1 / (f^2 b^2) - 3 √f / (4 b √b) + (f b - g q) / (f b + g q)^3 = (4 - 3 f^2 √(f b)) / (4 b^2 f^2) + (b f - g q) / (b f + g q)^3`;
  the factor `f^2` before `3 √(f b)` was omitted (invisible at `f = 1`). All other 14 matrix
  entries in `main.tex:1128–1129` match `convexEntropyHessian` on `U`.
- **Formal verification**: `Papers.arxiv_2502_17205.erratum_hessian_01_10` (witness
  `(2, 3, 5, 7) ∈ U`) and `Papers.arxiv_2502_17205.hessian_other_entries_match`.

### 6. Hessian Quadratic Forms (Proof of Theorem 4.4, `main.tex:1134–1137`)

- **Printed formulas (`main.tex:1134–1137`, `arXiv:2502.17205v2`)**:
  - `r_1^⊤ H_{Ebar} r_1 = 3 f^{3/2}/√b + 2 b f/(b f + g q)^2 + 2/(b f)`
  - `r_2^⊤ H_{Ebar} r_2 = 6(3 g^2 q^2 + 2 b f(g q - f b)) / (b^3 f^3 (3 g q - f b)(b f + g q))`
  - `r_3^⊤ H_{Ebar} r_3 = 2 g q / (b f + g q)^2 + 3 g^{3/2} / √q`
  - `r_4^⊤ H_{Ebar} r_4 = 2 g q (3 g q - f b) / (b f + g q)^3`
- **Note**: Exact evaluation with `r_1 = (-f/b, 1, 0, 0)^⊤`, `r_2`, `r_3 = (0, 0, -g/q, 1)^⊤`,
  `r_4 = (0, 0, g/q, 1)^⊤` gives:
  - `r_1^⊤ H_{Ebar} r_1 = 3 f^{3/2}/b^{5/2} + 2 f/(b(f b + g q)^2) + 2/(b^3 f) > 0`
  - `r_2^⊤ H_{Ebar} r_2 = 3(3 g q - f b)(3 g^2 q^2 + 2 f b(g q - f b)) / (8 b^3 f^3 q^2 (f b + g q)) > 0`
  - `r_3^⊤ H_{Ebar} r_3 = 2 g / (q(f b + g q)^2) + 3 g^{3/2} / q^{5/2} > 0`
  - `r_4^⊤ H_{Ebar} r_4 = 2 g (3 g q - f b) / (q (f b + g q)^3) > 0`
  (every sign and positivity conclusion on `U` remains valid, so `convexEntropyHessian` is positive
  definite and `Ebar` is strictly convex on convex subsets of `U`).
- **Formal verification**: `Papers.arxiv_2502_17205.erratum_quadratic_forms_r1_r4`,
  `Papers.arxiv_2502_17205.r1_hessian_r1_pos`–`r4_hessian_r4_pos`, and
  `Papers.arxiv_2502_17205.convexEntropy_strictConvexOn`.

### 7. Case 1 Root Existence Condition (Section 5.2.1, `main.tex:1328–1330`)

- **Printed claim (`main.tex:1328–1330`, `arXiv:2502.17205v2`)**: Under `f_R b_R ≥ f_L b_L` and
  `f_R b_R < g_L q_L`, the text states `F_1(g_L) > 0` and `F_1(g_min) < 0` so a positive root
  `g_M^*` exists in `[g_L, g_min)` or `[g_min, g_L]`.
- **Note**:
  1. `F_1(g_L) = g_L(f_R b_R - f_L b_L)` equals `0` (not `> 0`) when `f_L b_L = f_R b_R`.
  2. `g_min < g_L` everywhere on `U`, so `[g_L, g_min)` is always empty.
  3. The hypothesis `f_L b_L ≤ f_R b_R < g_L q_L` is insufficient for `F_1(g_min) < 0` or even for
     an admissible `R_2` intermediate state `U_M^* ∈ U` to exist: for `U_L = (1, 1, 2, 2)^⊤` and
     `U_R = (2, 3/2, 5, 5)^⊤` (both in `U`, with `1 = f_L b_L < f_R b_R = 3 < 4 = g_L q_L`), one
     has `F_1(g_min) > 0` and no `g_M` satisfies `U_M^* ∈ U` and `U_M^* ∈ R_2(U_L^*)`.
- **Formalization**: The exact necessary and sufficient condition is `Case1Admissible U_L U_R`,
  i.e., `f_L b_L ≤ f_R b_R` and
  `2 (f_R b_R)^{3/4} < w_4(U_L) = (f_L b_L + g_L q_L) / (g_L q_L)^{1/4}` (yielding the unique
  admissible root `g_M^* ∈ (√(f_R b_R g_L / q_L), g_L]`).
- **Formal verification**: `Papers.arxiv_2502_17205.erratum_case1_root_sufficiency`,
  `Papers.arxiv_2502_17205.erratum_case1_gL_non_strict`, and
  `Papers.arxiv_2502_17205.case1Admissible_iff_exists_root`.

### 8. Section 6.1 Right Benchmark State Outside `U` (`main.tex:1455–1456`)

- **Printed data (`main.tex:1456`, `arXiv:2502.17205v2`)**:
  Section 6.1 prints `U_R = (1.5, 1.56, 1.7, 0.90)^⊤`, which has `f_R b_R = 2.34 > 1.53 = g_R q_R`
  and therefore lies outside `U` (whereas the left state `U_L = (1.24, 0.90, 2.2, 2.50)^⊤` lies in
  `U`, and the Section 6.2 shock-tube data `(1.5, 1.6, 1.6, 2.00)^⊤` and
  `(1.25, 1.15, 2.0, 2.1)^⊤` at `main.tex:1465–1466` both lie in `U`).
- **Formal verification**: `Papers.arxiv_2502_17205.erratum_sec61_rightState_not_inStateSpace`
  and `Papers.arxiv_2502_17205.section61_leftState_mem_inStateSpace`.

### 9. Free-Surface Kinematic Boundary Condition (Section 2.2, `main.tex:619, 737–738`)

- **Printed formula (`main.tex:619, 737–738`, `arXiv:2502.17205v2`)**:
  `∂_t g^* + u_2^* ∂_{x^*} g^* = w_2^*` on `{z^* = f^* + g^*}` (and in non-dimensional form
  `∂_t g + u_2 ∂_x g = w_2` on `{z = f + g}`).
- **Note**: Because the upper free surface is `{z = f(x, t) + g(x, t)}` (`main.tex:541, 615`), the
  kinematic boundary condition there is `∂_t(f + g) + u_2 ∂_x(f + g) = w_2` on `{z = f + g}`.
  Using the printed condition without `f` alongside `∂_x u_2 + ∂_z w_2 = 0`, interface continuity,
  and the interface kinematic boundary condition gives
  `∂_t g + ∂_x Q_2 = -∂_t f - u_2|_{z=f+g} ∂_x f ≠ 0` in general, rather than the upper-layer
  film-thickness evolution equation in Section 2.3.
- **Formal verification**: `Papers.arxiv_2502_17205.kinematic_evolution_upper` (repaired BC) and
  `Papers.arxiv_2502_17205.erratum_eq_2_4d_kinematic_upper` (explicit polynomial counterexample on
  `f(x, t) = 1 + x/2`, `g = 1`).

### 10. Non-Convexity of $\mathcal{U}$ and Affine Background-State Shift (Sections 4.2–4.3, `main.tex:1113–1147`)

- **Strict convexity on convex subsets $S \subseteq \mathcal{U}$ (Theorem 4.4)**: Because the
  hyperbolic constraint $f b < g q$ is non-convex (e.g., the midpoint of $(1, 10, 4, 3)^\top \in
  \mathcal{U}$ and $(10, 1, 3, 4)^\top \in \mathcal{U}$ has $f b = 30.25 > 12.25 = g q$),
  $\mathcal{U}$ itself is proved non-convex (`not_convex_inStateSpace`). Since Mathlib's
  `StrictConvexOn ℝ S` requires `Convex ℝ S`, `convexEntropy_strictConvexOn` states strict
  convexity of $\bar E$ on every convex subset $S \subseteq \mathcal{U}$ (in addition to global
  positive definiteness of $H_{\bar E}$ on all of $\mathcal{U}$ in `convexEntropyHessian_posDef`).
- **Affine background-state shift (Section 4.3)**: Every element of $H^s(\mathbb{R})$ ($s > 3/2$)
  decays to $0$ as $|x| \to \infty$, whereas $\mathcal{U} = \{(f, b, g, q)^\top > 0 : f b < g q\}$
  does not contain $0$. Accordingly,
  [`CauchyWellPosedness.lean`](Papers/arxiv_2502_17205/CauchyWellPosedness.lean) formulates Section 4.3
  (`local_wellposedness_cauchy_Hs`) in the standard affine Sobolev space
  $\mathbf{U}(t, x) = \bar{\mathbf{U}} + \mathrm{Re}(\mathbf{w}(t, x))$ for an arbitrary constant
  background state $\bar{\mathbf{U}} \in \mathcal{U}$ and initial perturbation
  $\mathbf{w}_0 \in H^s(\mathbb{R}, \mathbb{C})^4$ ($s > 3/2$) satisfying
  $\bar{\mathbf{U}} + \mathrm{Re}(\mathbf{w}_0(x)) \in \mathcal{U}$ everywhere (with non-constant
  Schwartz witness `exists_cauchy_Hs_initial_data_witness`).

### 11. Non-PDE Notation and Typographical Notes in `main.tex` (`arXiv:2502.17205v2`)

- `main.tex:554`: `\mathbf{u}_i^* = (u_i, w_i)^\top` omits the star superscripts on `(u_i^*, w_i^*)`.
- `main.tex:587`: mean curvature denominators print `(1 + (∂_{x^*}^2 f^*)^2)^{3/2}` and
  `(1 + (∂_{x^*}^2 (f^* + g^*))^2)^{3/2}` (second derivative instead of first derivative
  `∂_{x^*}`).
- `main.tex:680`: the time rescaling prints `t = (L^*/U^*) t^*` instead of `t = (U^*/L^*) t^*`.
- `main.tex:1366, 1381`: Section 5.2.2 assigns a Case 1(b)-named internal LaTeX figure label to the
  Case 2(b) subfigure (which resolves to the Case 2(b) figure number in compiled output).

## Source & Attribution

- **Title**: *A hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant*
- **Author(s)**: Rahul Barthwal, Christian Rohde
- **Copyright**: Copyright © 2026 Rahul Barthwal, Christian Rohde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17205 (`arXiv:2502.17205v2`); DOI: https://doi.org/10.1137/25m1736992; SIAM Journal on Applied Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Sections 2–5 and Appendix A of `main.tex` (`arXiv:2502.17205v2`) are
  formalized in full, including the lubrication derivation and large-scale hyperbolic limit
  (Section 2 & Appendix A), strict hyperbolicity and characteristic-field structure (Section 3),
  global Riemann-invariant diagonalization, entropy/entropy-flux families, strict convexity of
  $\bar E$, Friedrichs symmetrizers, and $H^s(\mathbb{R})$ ($s > 3/2$) local Cauchy well-posedness
  around any background state $\bar{\mathbf{U}} \in \mathcal{U}$ (Section 4), and elementary wave
  curves, Lax entropy conditions, the Temple-field property, and the four-regime exact self-similar
  Riemann solver (Section 5).
- **Numerical experiments & conclusions**: Section 6 (`main.tex:1420–1501` and its numerical
  comparison figures) compares the exact Riemann solver against Godunov and Lax–Friedrichs
  finite-volume schemes and displays simulation plots (discretized PDE convergence plots are
  outside scope; `RiemannSolver.lean` verifies the Section 6.1 left benchmark state, and
  `Errata.lean` documents that the Section 6.1 right state violates $fb < gq$). Section 7
  (`main.tex:1508–1513`) discusses future extensions (multi-layer systems, gravity/inclined flow,
  higher-order lubrication compatibility, and higher-order finite-volume/DG schemes).
- **Machine-checked source notes & repairs**: Nine printed discrepancies in `main.tex`
  (`arXiv:2502.17205v2`), with machine-checked counterexamples and sharp amended formulations, are
  documented in [Formalization Notes](#formalization-notes),
  [`Errata.lean`](Papers/arxiv_2502_17205/Errata.lean), and
  [`ErrataThinFilm.lean`](Papers/arxiv_2502_17205/ErrataThinFilm.lean), covering the free-surface
  kinematic boundary condition (Section 2.2), the genuine nonlinearity
  directional derivatives (Section 3.2), the proof of Lemma 4.1 ($\nabla_{\mathbf{U}} w_4$),
  Theorem 4.3 (general entropy-flux formula), Theorem 4.4 ($\bar Q$ and $H_{\bar E}$), the scalar
  quadratic forms $\mathbf{r}_k^\top H_{\bar E}\mathbf{r}_k$, the Case 1 root admissibility
  criterion (Section 5.2.1), and the Section 6.1 right test state.

## Module Inventory

Modules under [`Papers/arxiv_2502_17205/`](Papers/arxiv_2502_17205/) (namespace
`Papers.arxiv_2502_17205`).

1. [`ThinFilmNormals.lean`](Papers/arxiv_2502_17205/ThinFilmNormals.lean) — Section 2 (`main.tex:542–553`):
   interface and free-surface unit normal and tangent vectors (`normalVec`, `tangentVec`,
   `interfaceNormalVec`, `interfaceTangentVec`, `freeSurfaceNormalVec`, `freeSurfaceTangentVec`)
   and their orthonormality (`normalVec_norm_sq`, `tangentVec_norm_sq`,
   `normalVec_dot_tangentVec`, `interface_normal_tangent_orthonormal`,
   `freeSurface_normal_tangent_orthonormal`).
2. [`ThinFilmProfiles.lean`](Papers/arxiv_2502_17205/ThinFilmProfiles.lean) — Section 2 (`main.tex:634–781`) and
   Appendix A: constitutive laws for the perfectly soluble anti-surfactant
   (`interfacialConcentration`, `effectiveInterfacialThickness`,
   `interfacialConcentration_eq_of_equilibrium`, `interface_noFlux_of_nondegenerate`,
   `dimInterfacialTension`, `dimSurfaceTension`, `dimlessInterfacialTension`,
   `dimlessSurfaceTension`, `dimInterfacialTension_div_eq_dimless`,
   `dimSurfaceTension_div_eq_dimless`), lubrication pressures and parabolic velocity profiles
   (`lubricationPressure1`, `lubricationPressure2`, `lubricationVel1`, `lubricationVel2`,
   `second_deriv_lubricationVel1`, `second_deriv_lubricationVel2`, `lubricationVel1_leadingOrder`,
   `lubricationVel2_leadingOrder`), third-order capillarity fluxes (`capillarityFlux1`,
   `capillarityFlux2`), and closed-form volumetric fluxes (`volumetricFlux1`, `volumetricFlux2`,
   `volumetricFlux1_eq_sub_capillarityFlux1`, `volumetricFlux2_eq_sub_capillarityFlux2`).
3. [`ThinFilmIntegrals.lean`](Papers/arxiv_2502_17205/ThinFilmIntegrals.lean) — Section 2.3 (film-height evolution
   equations): Fundamental Theorem of Calculus depth-integration verification of the parabolic
   velocity profiles (`integral_lubricationVel1`, `integral_lubricationVel2`).
4. [`ThinFilmKinematics.lean`](Papers/arxiv_2502_17205/ThinFilmKinematics.lean) — Section 2.3 (film-height evolution
   equations): Leibniz integral rule and depth-integrated fourth-order kinematic evolution
   equations (`kinematic_evolution_lower`, `kinematic_evolution_upper`,
   `kinematic_evolution_nonvacuous_witness`).
5. [`ThinFilmLubrication.lean`](Papers/arxiv_2502_17205/ThinFilmLubrication.lean) — Section 2 and Section 3.1,
   publicly re-exporting `ThinFilmProfiles` and `ThinFilmIntegrals` (with `ThinFilmKinematics`
   imported privately):
   bulk solute balance laws (`bulkConcentration1_evolution`, `bulkConcentration1_evolution_full`,
   `bulkConcentration2_evolution`, `bulkConcentration2_evolution_full`,
   `bulkConcentration_evolution_nonvacuous_witness`), single-layer reduction at $f = 0, c_1 = 0$
   (`capillarityFlux1_singleLayer_limit`, `capillarityFlux2_singleLayer_limit`,
   `volumetricFlux1_singleLayer_limit`, `volumetricFlux2_singleLayer_limit`, Remark 2.3), and
   large-scale hyperbolic flux limits (`volumetricFlux1_hyperbolic_limit`,
   `volumetricFlux2_hyperbolic_limit`).
6. [`HyperbolicSystem.lean`](Papers/arxiv_2502_17205/HyperbolicSystem.lean) — Section 3: physical state space `InStateSpace`
   ($\mathcal{U} = \{(f, b, g, q)^\top > 0 : f b < g q\}$, proved open, nonempty, and non-convex),
   conservative flux `fluxVec` and Jacobian `fluxJacobian` (`hasFDerivAt_fluxVec`), single-layer
   reductions `fluxVec_singleLayer` ($f = b = 0$, Remark 3.1(ii)) and `fluxVec_singleLayer_lower`
   ($g = q = 0$), ordered eigenvalues `eigenval_strictMono`
   ($\lambda_1 < \lambda_2 < \lambda_3 < \lambda_4$), right eigenvectors `rightEigenvector1`–`4`
   (`linearIndependent_rightEigenvectors`), and characteristic field classification
   (`gradEigenval1_dot_r1`–`gradEigenval4_dot_r4`).
7. [`RiemannInvariants.lean`](Papers/arxiv_2502_17205/RiemannInvariants.lean) — Section 4.1: all 12 $k$-Riemann invariants
   `riemannInvK`, selected coordinate invariants `riemannInvMap`, Fréchet gradients
   `hasFDerivAt_riemannInv1`–`4`, and biorthogonality / left-eigenvector relations
   `riemannInv_biorthogonal`.
8. [`Diagonalization.lean`](Papers/arxiv_2502_17205/Diagonalization.lean) — Section 4.1 (Lemma 4.1): image domain
   `InRiemannSpace`, global coordinate inverse `invRiemannInvMap`, global bijection
   `invRiemannInvMap_riemannInvMap` and `riemannInvMap_invRiemannInvMap`, smooth Jacobian
   `hasFDerivAt_riemannInvMap` with nonvanishing determinant, and PDE diagonalization
   `lemma_diagonal_form` / `rtransformed_iff`.
9. [`EntropyPairs.lean`](Papers/arxiv_2502_17205/EntropyPairs.lean) — Section 4.2 (Theorem 4.3): `IsEntropyPair`
   compatibility, smooth conservation `smooth_entropy_conservation`, $C^1$ family
   `(familyEntropy, familyEntropyFlux)` (`familyEntropy_isEntropyPair`), square-root
   ratio form `familyEntropySqrt_isEntropyPair` / `familyEntropySqrt_isEntropyPair_of_contDiffOn`
   and `familyEntropy_reparameterization`, and transformed compatibility
   `rtransformed_entropy_relations`.
10. [`ConvexEntropyDefs.lean`](Papers/arxiv_2502_17205/ConvexEntropyDefs.lean) — Section 4.2 (Theorem 4.4, Remark 4.5):
    explicit convex entropy/entropy-flux pair `(convexEntropy, convexEntropyFlux)`, exact gradient
    `gradConvexEntropy`, symmetric Hessian matrix `convexEntropyHessian`
    (`convexEntropyHessian_isSymm`), and Remark 4.5 lower bounds and blow-up
    (`convexEntropy_lower_bound`, `convexEntropy_blowup_small_film`,
    `convexEntropy_tendsto_atTop_f`).
11. [`ConvexEntropyRQuad.lean`](Papers/arxiv_2502_17205/ConvexEntropyRQuad.lean) — Section 4.2 (Theorem 4.4 proof):
    directional Hessian quadratic forms `r1_hessian_r1_pos`–`r4_hessian_r4_pos`.
12. [`ConvexEntropySymm.lean`](Papers/arxiv_2502_17205/ConvexEntropySymm.lean) — Section 4.2 (Theorem 4.4 proof):
    symmetry of $H_{\bar E}\mathbf{DF}$ (`convexEntropyHessian_mul_fluxJacobian_isSymm`).
13. [`ConvexEntropyPair.lean`](Papers/arxiv_2502_17205/ConvexEntropyPair.lean) — Section 4.2 (Theorem 4.4):
    specialization of the $C^1$ entropy family (`convexEntropy_eq_family`), entropy-pair
    compatibility (`convexEntropy_isEntropyPair`), and Fréchet differentiability of $\bar E$
    (`hasFDerivAt_convexEntropy`).
14. [`ConvexEntropyPosDef.lean`](Papers/arxiv_2502_17205/ConvexEntropyPosDef.lean) — Section 4.2 (Theorem 4.4 proof):
    $H_{\bar E}$-orthogonality `ri_hessian_rj_eq_zero` and full positive definiteness
    `convexEntropyHessian_posDef`.
15. [`ConvexEntropyConvexity.lean`](Papers/arxiv_2502_17205/ConvexEntropyConvexity.lean) — Section 4.2 (Theorem 4.4):
    Fréchet derivative of `gradConvexEntropy` (`hasFDerivAt_gradConvexEntropy`) and strict
    convexity `convexEntropy_strictConvexOn` on convex subsets $S \subseteq \mathcal{U}$.
16. [`ConvexEntropySymmetrizer.lean`](Papers/arxiv_2502_17205/ConvexEntropySymmetrizer.lean) — Section 4.3
    (`main.tex:1146–1147`): Friedrichs symmetrizers `symmetrizerA0` and `symmetrizerA1`
    (`symmetrizerA0_isSymm`, `symmetrizerA1_isSymm`, `symmetrizerA0_posDef`,
    `symmetrized_pde_iff`) and $C^\infty$ smoothness (`contDiffOn_symmetrizerA0`,
    `contDiffOn_symmetrizerA1`).
17. [`ConvexEntropy.lean`](Papers/arxiv_2502_17205/ConvexEntropy.lean) — Sections 4.2–4.3 (Theorem 4.4, Remark 4.5),
    publicly re-exporting `ConvexEntropyDefs` through `ConvexEntropySymmetrizer` alongside
    compact coercivity (`exists_symmetrizer_coercive_on_compact`), the Friedrichs energy
    identity (`friedrichs_energy_identity`), and `friedrichs_symmetrizable`.
18. [`CauchyWellPosedness.lean`](Papers/arxiv_2502_17205/CauchyWellPosedness.lean) — Section 4.3: shifted complexified
    symmetrizer system `isSmoothQuasilinearSymmetricHyperbolic_twoLayer` around an arbitrary
    background state $\bar{\mathbf{U}} \in \mathcal{U}$, Kato–Majda $H^s(\mathbb{R})$ ($s > 3/2$)
    local well-posedness, uniqueness, continuation dichotomy, $\mathcal{U}$-invariance, and
    classical conservative PDE satisfaction (`local_wellposedness_cauchy_Hs`), plus non-constant
    Schwartz initial data witness `exists_cauchy_Hs_initial_data_witness`.
19. [`ElementaryWaves.lean`](Papers/arxiv_2502_17205/ElementaryWaves.lean) — Section 5.1: Rankine–Hugoniot jump relations
    (`SatisfiesRankineHugoniot` via `MeasureTheory.SatisfiesRankineHugoniot`), rarefaction wave
    curves `InRarefaction2Curve` and `InRarefaction4Curve`, centered 4-rarefaction fan
    `rarefaction4Fan` solving the quasilinear PDE (`rarefaction4Fan_solves_quasilinear`), and
    contact discontinuity curves `InContact1Curve` and `InContact3Curve`.
20. [`ShockWaves.lean`](Papers/arxiv_2502_17205/ShockWaves.lean) — Section 5.1: 2-shock and 4-shock curves `InShock2Curve`
    and `InShock4Curve`, Rankine–Hugoniot verification, equivalence with Lax entropy conditions
    (`laxEntropy2_iff`, `laxEntropy4_iff`), and proof that the 4th field is a Temple field while
    the 2nd field is not (`fourth_field_temple_property`, `second_field_not_temple`).
21. [`RiemannCase1.lean`](Papers/arxiv_2502_17205/RiemannCase1.lean) — Section 5.2.1: shared intermediate states
    `riemannULStar`, `riemannUMStar`, `riemannURStar`, Case 1 equation `case1Func`, sharp
    admissibility `Case1Admissible` (`case1Admissible_iff_exists_root`), and unique Case 1 root
    `case1GMStar_spec` / `case1_exists_unique_root`.
22. [`RiemannCase2.lean`](Papers/arxiv_2502_17205/RiemannCase2.lean) — Section 5.2.2: depressed cubic `case2Func`
    (`case2Func_eq_zero_iff_inShock2Curve`), strict monotonicity on $[g_L, \infty)$
    (`case2Func_strictMonoOn`), and unique Case 2 root `case2GMStar_spec` /
    `case2_exists_unique_root` with Lax 2-shock entropy inequalities (`case2GMStar_laxEntropy2`).
23. [`RiemannSolver.lean`](Papers/arxiv_2502_17205/RiemannSolver.lean) — Sections 5.2 & 6.1: fourth-wave shock/rarefaction
    classification (`fourthWave_shock_iff`, `fourthWave_rarefaction_iff`), exhaustive four-regime
    partition (`riemann_regime_exhaustive`), strict wave-speed ordering across all four regimes
    (`riemann_speed_order_case1a`–`case2b`), centered 2-rarefaction fan (`rarefaction2Fan`),
    unified self-similar Riemann solver `riemannSolution` (`riemannSolution_mem_inStateSpace`,
    `riemannSolution_wave_consistency`), Section 6.1 left benchmark check
    `section61_leftState_mem_inStateSpace`, and concrete witnesses for all four regimes
    (`nonempty_case1a_witness`–`nonempty_case2b_witness`).
24. [`Errata.lean`](Papers/arxiv_2502_17205/Errata.lean) — Machine-checked counterexamples and comparisons for the eight
    hyperbolic-system, entropy, Case 1, and Section 6.1 source discrepancies in `arXiv:2502.17205v2`
    documented in [Formalization Notes](#formalization-notes) (§§1–8).
25. [`ErrataThinFilm.lean`](Papers/arxiv_2502_17205/ErrataThinFilm.lean) — Machine-checked counterexample for the Section 2
    free-surface kinematic boundary condition discrepancy (`erratum_eq_2_4d_kinematic_upper`)
    documented in [Formalization Notes](#formalization-notes) (§9).
