# The Lax–Friedrichs Method in One-Dimensional Hemodynamics (`arXiv:2501.16115v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the reduced one-dimensional cardiovascular fluid-structure models, Jin–Xin
relaxation and Lax–Friedrichs finite-volume discretizations, characteristic MUSCL reconstructions,
semi-implicit Voigt–Kelvin wall viscoelasticity, non-reflecting and physiological boundary
conditions, vascular network junction couplings, and solver reductions presented in Beckers and
Kolbe (`arXiv:2501.16115v1`).

## Formalization Notes

Formalization notes for Anika Beckers and Niklas Kolbe, *"The Lax–Friedrichs method in
one-dimensional hemodynamics"*, `arXiv:2501.16115v1` (`LF-blood.tex`).

Five typographical discrepancies in displayed equations of `arXiv:2501.16115v1` were identified
when checking algebraic derivations against the surrounding conservation, eigenvector, and
relaxation-consistency relations. In each case, both the printed expression and the intended
amended statement are formalized, and a compiling counterexample on physiological human aorta
parameters satisfying all standing positivity and subcharacteristic-speed assumptions is provided.

---

### 1. MUSCL Characteristic Sign Assignment — Section 3.2, Eq. (18) (`LF-blood.tex` line 247, `arXiv:2501.16115v1`)

* **Compiled source statement**: At cell interface $x_{j-1/2}$, Eq. (18)
  writes the MUSCL flux correction as
  $$\mathcal{H}_{j-1/2}^{\mathrm{MUSCL}} = \frac{\Delta x}{2}\bigl(\mathbf{s}_{j-1}^{n,-} - \mathbf{s}_j^{n,+}\bigr),$$
  where $\mathbf{s}_j^{n,\pm} = \mathrm{minmod}\!\left(\frac{\mathbf{V}_j^n - \mathbf{V}_{j-1}^n \pm \lambda(\mathbf{U}_j^n - \mathbf{U}_{j-1}^n)}{2\Delta x},\, \frac{\mathbf{V}_{j+1}^n - \mathbf{V}_j^n \pm \lambda(\mathbf{U}_{j+1}^n - \mathbf{U}_j^n)}{2\Delta x}\right)$.
* **Mathematical note**: In the Jin–Xin relaxation system (Eq. (12)), the
  characteristic variables $\mathbf{w}^{\pm} = \frac{1}{2}(\mathbf{V} \pm \lambda \mathbf{U})$
  advect at speeds $\pm \lambda$ ($\lambda > 0$). Upwind piecewise-linear reconstruction at
  interface $x_{j-1/2}$ extrapolates the right-going mode $\mathbf{w}^+$ from cell $j - 1$ using
  slope $\mathbf{s}_{j-1}^{n,+}$ and the left-going mode $\mathbf{w}^-$ from cell $j$ using slope
  $\mathbf{s}_j^{n,-}$, giving
  $$\mathcal{H}_{j-1/2}^{\mathrm{MUSCL,upwind}} = \frac{\Delta x}{2}\bigl(\mathbf{s}_{j-1}^{n,+} - \mathbf{s}_j^{n,-}\bigr).$$
  With the swapped signs in the printed formula, the $\pm \lambda \mathbf{U}$ numerical-diffusion
  slopes add rather than cancel on smooth stationary profiles.
* **Lean counterexample and amended statement** (`Papers/arxiv_2501_16115/RelaxationScheme.lean`):
  * Printed vs amended definitions: `Papers.arxiv_2501_16115.Hemodynamics.musclCorrectionPrinted` and
    `Papers.arxiv_2501_16115.Hemodynamics.musclCorrectionUpwind`.
  * Physiological counterexample: `Papers.arxiv_2501_16115.Hemodynamics.exists_physiological_musclCorrectionPrinted_firstOrder_error`
    (with `Papers.arxiv_2501_16115.Hemodynamics.musclCorrectionPrinted_flowFlux_quadratic_fst_eq`) shows that on smooth
    positive quadratic rest profiles $\mathbf{U}_k = (A_0 + c x_k^2, 0)$ with equilibrium fluxes
    $\mathbf{V}_k = \mathbf{F}(\mathbf{U}_k)$ satisfying $A_0 > 0$, $\beta > 0$, $\rho > 0$,
    $\Delta x > 0$, $c > 0$, and the Liu subcharacteristic speed bound across the five-cell stencil,
    `musclCorrectionPrinted` produces a non-vanishing first-order mass-flux discrepancy
    $-2 \lambda c \Delta x \neq 0$.
  * Sharp amended statements: `Papers.arxiv_2501_16115.Hemodynamics.relaxationNumFlux_add_musclCorrectionUpwind`,
    `Papers.arxiv_2501_16115.Hemodynamics.relaxationNumFlux_add_musclCorrectionUpwind_affine`, and
    `Papers.arxiv_2501_16115.Hemodynamics.musclCorrectionUpwind_flowFlux_quadratic_fst_eq_zero`.

---

### 2. Reference-Area Factor in Flow-Form Non-Reflecting Boundary Conditions — Section 4.1, Eq. (25) (`LF-blood.tex` lines 311–312) and Appendix A (`LF-blood.tex` lines 557–558, `arXiv:2501.16115v1`)

* **Compiled source statement**: Eq. (25) writes
  $$Q_1 - Q_L = \left(\alpha \frac{Q_L}{A_L} + \sqrt{\alpha(\alpha - 1)\frac{Q_L^2}{A_L^2} + \frac{\beta}{2 \rho A_0}\sqrt{A_L}}\,\right)(A_1 - A_L)$$
  (and analogously at the right boundary and in the second-order formula of Appendix A, line 557),
  with an extra factor of $A_0$ in the denominator under the square root.
* **Mathematical note**: In Section 2, Eq. (4) (line 131), the
  reference area $A_0$ is already absorbed into the stiffness parameter
  $\beta = \frac{\sqrt{\pi} h_0 E}{(1 - \nu^2) A_0}$ so that $p(A) = P_{\mathrm{ext}} + \beta(\sqrt{A} - \sqrt{A_0})$
  has derivative $p'(A) = \frac{\beta}{2\sqrt{A}}$ and Jacobian wave-speed discriminant
  $\alpha(\alpha - 1)\frac{Q^2}{A^2} + \frac{\beta}{2\rho}\sqrt{A}$ (matching Eq. (13)
  on line 216 and Eq. (26) on line 317). Eliminating $\mathbf{V}$ via
  Eq. (22) ($\lambda \neq 0$) from the left-eigenvector orthogonality condition
  Eq. (24) (and from Appendix A's three-point difference) yields
  $\frac{\beta}{2\rho}\sqrt{A_L}$ (and $\frac{\beta}{2\rho}\sqrt{A_R}$) without the additional
  $A_0$ factor.
* **Lean counterexamples and amended statements** (`Papers/arxiv_2501_16115/BoundaryConditions.lean`):
  * Printed vs repaired predicates: `Papers.arxiv_2501_16115.Hemodynamics.IsLeftNonReflectingFlowPrinted`,
    `Papers.arxiv_2501_16115.Hemodynamics.IsRightNonReflectingFlowPrinted`, and
    `Papers.arxiv_2501_16115.Hemodynamics.IsLeftSecondOrderNonReflectingFlowPrinted` vs
    `Papers.arxiv_2501_16115.Hemodynamics.IsLeftNonReflectingFlow`, `Papers.arxiv_2501_16115.Hemodynamics.IsRightNonReflectingFlow`, and
    `Papers.arxiv_2501_16115.Hemodynamics.IsLeftSecondOrderNonReflectingFlow`.
  * Physiological human aorta counterexamples (`A_0 = 6.6 ≠ 1`):
    `Papers.arxiv_2501_16115.Hemodynamics.leftNonReflectingFlowPrinted_aorta_counterexample`,
    `Papers.arxiv_2501_16115.Hemodynamics.rightNonReflectingFlowPrinted_aorta_counterexample`, and
    `Papers.arxiv_2501_16115.Hemodynamics.leftSecondOrderNonReflectingFlowPrinted_aorta_counterexample`.
  * Sharp repaired equivalences:
    `Papers.arxiv_2501_16115.Hemodynamics.isLeftNonReflectingFluxDiff_iff_isLeftNonReflectingFlow`,
    `Papers.arxiv_2501_16115.Hemodynamics.isRightNonReflectingFluxDiff_iff_isRightNonReflectingFlow`, and
    `Papers.arxiv_2501_16115.Hemodynamics.isLeftSecondOrderNonReflectingFlux_iff_flow`.

---

### 3. Subscript in Right-Boundary Velocity Non-Reflecting Condition — Section 4.1, Eq. (26) (`LF-blood.tex` line 319, `arXiv:2501.16115v1`)

* **Compiled source statement**: At the right boundary (Eq. (26),
  line 319), the velocity-form non-reflecting condition for $\alpha = 1$ is printed as
  $$u_N - u_R = -A_L^{-3/4}\sqrt{\frac{\beta}{2\rho}}\,(A_N - A_R),$$
  referencing the left-boundary cross-sectional area $A_L$ instead of the right-boundary area $A_R$.
* **Mathematical note**: At the right boundary $x = b$, the positive-eigenvalue left eigenvector of
  the velocity-form Jacobian $DF(A_R, u_R)$ is $\mathbf{l}_2^u(\mathbf{U}_R) = (A_R^{-3/4}\sqrt{\beta/(2\rho)},\, 1)^T$.
  Substituting the right-boundary Lax-curve relation $\mathbf{V}_R - \mathbf{V}_N = \lambda(\mathbf{U}_N - \mathbf{U}_R)$
  ($\lambda \neq 0$) into $\mathbf{l}_2^u(\mathbf{U}_R)^T(\mathbf{V}_R - \mathbf{V}_N) = 0$ yields
  $$u_N - u_R = -A_R^{-3/4}\sqrt{\frac{\beta}{2\rho}}\,(A_N - A_R).$$
* **Lean counterexample and amended statement** (`Papers/arxiv_2501_16115/BoundaryConditions.lean`):
  * Printed vs repaired predicates: `Papers.arxiv_2501_16115.Hemodynamics.IsRightNonReflectingVelPrinted` vs
    `Papers.arxiv_2501_16115.Hemodynamics.IsRightNonReflectingVel`.
  * Physiological human aorta counterexample:
    `Papers.arxiv_2501_16115.Hemodynamics.rightNonReflectingVelPrinted_aorta_counterexample`.
  * Sharp repaired equivalence:
    `Papers.arxiv_2501_16115.Hemodynamics.isRightNonReflectingVelFluxDiff_iff_isRightNonReflectingVel`.

---

### 4. Daughter-Vessel Superscript in One-to-Two Bifurcation Coupling — Section 5.2, Eq. (33) (`LF-blood.tex` line 385, `arXiv:2501.16115v1`)

* **Compiled source statement**: In the one-to-two vascular bifurcation coupling conditions
  (Section 5.2, Eqs. (31)–(33), lines 383–385), the total-pressure continuity equation Eq. (33)
  between parent vessel $\mathrm{I}$ and second daughter vessel $\mathrm{III}$ is printed as
  $$\alpha\frac{\rho}{2}\left(\frac{Q_R^{\mathrm{I}}}{A_R^{\mathrm{I}}}\right)^2 + p(A_R^{\mathrm{I}}; A_0^{\mathrm{I}}, \beta^{\mathrm{I}}) = \alpha\frac{\rho}{2}\left(\frac{Q_L^{\mathrm{III}}}{A_L^{\mathrm{III}}}\right)^2 + p(A_L^{\mathrm{III}}; A_0^{\mathrm{II}}, \beta^{\mathrm{II}}),$$
  with superscript $\mathrm{II}$ rather than $\mathrm{III}$ on the wall parameters of vessel
  $\mathrm{III}$.
* **Mathematical note**: Each vessel evaluates its local pressure law using its own reference area
  and wall stiffness $(A_0^{\mathrm{III}}, \beta^{\mathrm{III}})$, as confirmed by the relaxation
  momentum-flux condition Eq. (36) (line 395), which writes
  $P(A_L^{\mathrm{III}}; A_0^{\mathrm{III}}, \beta^{\mathrm{III}})$. At local equilibrium
  $\mathbf{V} = \mathbf{F}(\mathbf{U})$, the relaxation coupling system Eqs. (34)–(36)
  is equivalent to total-pressure continuity with $(A_0^{\mathrm{III}}, \beta^{\mathrm{III}})$,
  whereas the printed superscript $\mathrm{II}$ fails even for an asymmetric bifurcation at rest
  ($Q = 0$, $A_0^{\mathrm{II}} \neq A_0^{\mathrm{III}}$, $\beta^{\mathrm{II}} > 0$).
* **Lean counterexample and amended statement** (`Papers/arxiv_2501_16115/NetworkCoupling.lean`):
  * Printed vs repaired predicates: `Papers.arxiv_2501_16115.Hemodynamics.IsOneToTwoCouplingPrinted` vs
    `Papers.arxiv_2501_16115.Hemodynamics.IsOneToTwoCoupling`.
  * Physiological arterial bifurcation counterexample:
    `Papers.arxiv_2501_16115.Hemodynamics.oneToTwoCouplingPrinted_physiological_counterexample` (and
    `Papers.arxiv_2501_16115.Hemodynamics.not_isOneToTwoCouplingPrinted_of_asymmetric_rest`).
  * Sharp repaired equivalence: `Papers.arxiv_2501_16115.Hemodynamics.isOneToTwoRelaxationFluxCoupling_flowFlux_iff`.

---

### 5. Vessel Superscript in Eliminated Interface Area Formula — Appendix B, Eq. (40) (`LF-blood.tex` line 578, `arXiv:2501.16115v1`)

* **Compiled source statement**: In Appendix B (Eq. (40), line 578), solving
  Eq. (38) for $A_L$ as a function of $A_R$ is printed as
  $$A_L(A_R) = \frac{1}{\lambda}\bigl([\mathbf{F}^{\mathrm{I}}(\mathbf{U}_N^{\mathrm{I}})]_1 - [\mathbf{F}^{\mathrm{II}}(\mathbf{U}_1^{\mathrm{II}})]_1\bigr) + A_N^{\mathrm{I}} + A_1^{\mathrm{I}} - A_R,$$
  with $A_1^{\mathrm{I}}$ in place of $A_1^{\mathrm{II}}$.
* **Mathematical note**: Eq. (38) (line 570) reads
  $[\mathbf{F}^{\mathrm{I}}(\mathbf{U}_N^{\mathrm{I}})]_1 + \lambda(A_N^{\mathrm{I}} - A_R) = [\mathbf{F}^{\mathrm{II}}(\mathbf{U}_1^{\mathrm{II}})]_1 + \lambda(A_L - A_1^{\mathrm{II}})$.
  Dividing by $\lambda \neq 0$ and solving for $A_L$ yields
  $$A_L(A_R) = \frac{1}{\lambda}\bigl([\mathbf{F}^{\mathrm{I}}(\mathbf{U}_N^{\mathrm{I}})]_1 - [\mathbf{F}^{\mathrm{II}}(\mathbf{U}_1^{\mathrm{II}})]_1\bigr) + A_N^{\mathrm{I}} + A_1^{\mathrm{II}} - A_R.$$
* **Lean counterexample and amended statement** (`Papers/arxiv_2501_16115/NetworkCoupling.lean`):
  * Printed vs repaired maps: `Papers.arxiv_2501_16115.Hemodynamics.couplingElimAreaLeftPrinted` vs
    `Papers.arxiv_2501_16115.Hemodynamics.couplingElimAreaLeft`.
  * Physiological discontinuous-area aorta counterexample ($A_0^{\mathrm{I}} = 1.25 A_0$,
    $A_0^{\mathrm{II}} = 0.75 A_0$ at rest):
    `Papers.arxiv_2501_16115.Hemodynamics.couplingElimAreaLeftPrinted_aorta_counterexample` (and
    `Papers.arxiv_2501_16115.Hemodynamics.couplingElimAreaLeftPrinted_discontinuous_rest_ne`).
  * Sharp repaired equivalence: `Papers.arxiv_2501_16115.Hemodynamics.isCouplingVAmod_iff_eq_couplingElimAreaLeft`.

## Source & Attribution

* **Title**: *The Lax–Friedrichs method in one-dimensional hemodynamics*
* **Authors**: Anika Beckers and Niklas Kolbe (Institute of Geometry and Applied Mathematics, RWTH
  Aachen University)
* **Source**: `arXiv:2501.16115v1` — https://arxiv.org/abs/2501.16115 (submitted 2025-01-27;
  journal DOI: https://doi.org/10.1080/10255842.2025.2532027)
* **Copyright**: Copyright © 2025 Anika Beckers and Niklas Kolbe (retained from the original
  preprint under the source license)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is licensed "as-is" and without warranties of any
  kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the
  CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2501_16115/`,
  `Papers/arxiv_2501_16115.lean`, and the accompanying documentation (`README.md`)
  constitute an AI-generated mathematical formalization adapted from the `arXiv:2501.16115v1`
  LaTeX source (`LF-blood.tex`). No endorsement by, or affiliation
  with, the original authors or copyright holders is implied.

## Verification & Scope

* **Axiomatic foundation**: Every declaration exported by `Papers.arxiv_2501_16115` is verified
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s,
  zero megatheorems, and zero open-conjecture hypotheses.
* **Coverage**:
  * **Sections 2–5 and Appendices A–B**: All continuous PDE models, pressure laws, conservation
    characterizations (Proposition 2.1 and Remark 2.2), Jin–Xin relaxation equations, unsplit IMEX
    and asymptotic-limit Lax–Friedrichs discretizations, characteristic MUSCL slope limiters,
    semi-implicit viscoelastic tridiagonal linear systems, first- and second-order non-reflecting
    boundary conditions, prescribed pressure/velocity/beating-heart boundary solvers, one-to-one
    and one-to-two vascular junction couplings, and Appendix B algebraic solver reductions are
    formalized over real analytical and matrix carriers.
  * **Section 6 (Numerical experiments)**: Rather than re-running the authors' external
    floating-point Julia time-marching simulations that populate Tables 1–3 and Figures 3–5, this
    formalization establishes the exact discrete interface coupling error functionals (`e_1^c`,
    `e_2^c`), experimental-order-of-convergence (`EOC`) identities, discrete mass conservation,
    unique solvability of the viscoelastic system and boundary conditions, and joint
    intended-domain verification (`Papers.arxiv_2501_16115.Hemodynamics.aortaBenchmark_joint_intended_domain`) on the
    exact physiological human aorta parameters of Section 6 (`A_0 = 6.6 cm^2`, `h_0 = 0.26 cm`,
    `ν = 0.5`, `E = 2.43 × 10^6 dyne/cm^2`, `ρ = 1.06 g/cm^3`, `Δx = 0.5 cm`, and
    `γ = 120 A_0^{3/2} / √π`).
* **Statement discrepancies**: Five typographical discrepancies in displayed equations of
  `arXiv:2501.16115v1` are documented in `## Formalization Notes` alongside compiling counterexamples on the
  human aorta benchmark and sharp amended theorems.

## Module Mapping

| Paper Section (`arXiv:2501.16115v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2501_16115.lean` | Re-exports all four paper modules with full module overview |
| Section 2 & Section 5.1 total pressure | `Papers/arxiv_2501_16115/Model.lean` | Hagen–Poiseuille mean velocity, momentum-flux factor `(ψ + 2) / (ψ + 1)` and wall friction; algebraic and Voigt–Kelvin pressure laws, inverse, primitive `P(A)`, and parabolic reduction; equivalence of `(A, Q)` flow, `(A, u)` velocity, and conservative PDE forms; Proposition 2.1 (`IsConservativeVelocitySystem ↔ α = 1`); Remark 2.2 velocity-dependent pressure counterexample |
| Section 3 | `Papers/arxiv_2501_16115/RelaxationScheme.lean` | `2 × 2` flux Jacobian Fréchet derivative, characteristic wave speeds `λ_±`, strict hyperbolicity, and Liu subcharacteristic stability; Jin–Xin relaxation system, unsplit IMEX step, closed-form `V^{n+1}` solver, `ε → 0⁺` limit, and Lax–Friedrichs recovery (`CFL = 1`); `minmod` characteristic MUSCL reconstruction and affine/quadratic accuracy analysis; velocity-form relaxation (`α = 1`); tridiagonality, strict row diagonal dominance, and unique solvability of `viscoelasticSystemMatrix` |
| Section 4, Section 6.1 inlet/Neumann data, & Appendix A | `Papers/arxiv_2501_16115/BoundaryConditions.lean` | Relaxation Lax-curve boundary traces, outgoing `w^±` invariance, and bounded `N`-cell discrete mass balance; flow- and velocity-form left eigenvectors and non-reflecting boundary conditions; prescribed-pressure linear (`α = 1`) and quadratic (`α ≠ 1`) solvers; prescribed-velocity quartic reduction and unconditional existence/uniqueness of positive boundary area (`existsUnique_pos_area_isLeftNonReflectingVel`, `existsUnique_pos_area_isRightNonReflectingVel`); reflecting wall and alternating beating-heart systolic/diastolic inlet solvability; Appendix A three-point second-order boundary stencils |
| Section 5, Section 6, & Appendix B | `Papers/arxiv_2501_16115/NetworkCoupling.lean` | One-to-one and one-to-two vascular junction coupling conditions, relaxation-limit consistency (`V = F(U)`), discrete interface mass conservation, and discontinuous-vessel rest/flowing equilibria; Appendix B trace elimination and linear (`A_L = A_R`) / quadratic (`A_L ≠ A_R`) solver root characterizations; coupling error functionals (`e_1^c`, `e_2^c`), `EOC` log-ratio identities, and `aortaBenchmark_joint_intended_domain` |
