# Formalization of `arXiv:2501.17305v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the epidemiological SIRSV model with waning vaccine efficiency and
periodic re-vaccination from `arXiv:2501.17305v1` (`sirbg.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2501_17305`.

## Formalization Notes

All references are to `sirbg.tex` (`arXiv:2501.17305v1`). Each
statement discrepancy below is documented alongside a verified Lean 4 counterexample theorem and
adjusted formulation proved under standard Lean axioms in `Papers/arxiv_2501_17305/`.

### 1. Unique Endemic Equilibrium Criterion (`sirbg.tex:160`)

- **Compiled source statement** (`sirbg.tex:160`): *"Thus $f(1)>0$ always and the only option to
  get exactly one endemic equilibrium is $f(0)<0$ or $R>\frac{1}{1-\omega}\ge 1$."*
- **Note**: While $f(1) > 0$ holds universally for valid parameters ($R > 0$,
  $\lambda > 0$, $\delta \ge 0$, $\omega < 1$), $f(0) < 0$ is not the sole case yielding a unique
  root $z \in (0, 1]$ of the endemic quadratic $f(z)$ (`endemicQuad`):
  1. At the transcritical threshold $f(0) = 0$ ($R = \frac{1}{1-\omega}$) with positive vertex
     $z_m > 0$ (equivalently $\omega > \lambda(1+\delta)$), $f(z) = z(z - 2z_m)$ has the unique
     root $z = 2z_m \in (0, 1)$ in $(0, 1]$.
  2. At a fold bifurcation point with $f(0) > 0$, $0 < z_m < 1$, and $f(z_m) = 0$, $f$ has a
     unique root $z = z_m \in (0, 1)$ (of multiplicity $2$) in $(0, 1]$.
- **Lean verification & repair** (`Papers/arxiv_2501_17305/EndemicQuadratic.lean`):
  - Threshold counterexample: `Papers.arxiv_2501_17305.erratum_unique_root_at_zero_counterexample`
    at $(R, \lambda, \delta, \omega) = (2, 1/8, 1, 1/2)$.
  - Fold double-root counterexample:
    `Papers.arxiv_2501_17305.erratum_unique_root_fold_counterexample` at
    $(R, \lambda, \delta, \omega) = (23/12, 1/46, 1, 3/4)$.
  - Sharp equivalence covering all three cases:
    `Papers.arxiv_2501_17305.existsUnique_root_Ioc_zero_one_iff`.

### 2. Necessary and Sufficient Condition for Two Endemic Equilibria (`sirbg.tex:185`)

- **Compiled source statement** (`sirbg.tex:185`): *"So, if $\omega>\lambda(1-\delta)$, there is
  some region for $R$, where two endemic equilibria could be possible."*
- **Note**: Sign typo `1 - δ` in place of `1 + δ` (the preceding derivation on
  `sirbg.tex:173` correctly states $\omega > \lambda(1+\delta)$). When
  $\lambda(1 - \delta) < \omega \le \lambda(1 + \delta)$, we have $1 - \omega \ge 1 - \lambda(1 + \delta)$,
  so the conditions $\frac{1}{R} > 1 - \omega$ and $\frac{1}{R} < 1 - \lambda(1 + \delta)$ cannot
  both hold for any $R > 0$. Moreover, between the two intercepts of the line and parabola in
  `sirbg.tex:181`, the upper bound of the two-equilibria region is the smaller intercept
  $u_{\mathrm{upper}} \in (1 - \omega, 1 - \lambda(1+\delta))$.
- **Lean verification & repair** (`Papers/arxiv_2501_17305/EndemicQuadratic.lean`):
  - Counterexample: `Papers.arxiv_2501_17305.erratum_omega_gt_lam_one_sub_delta_insufficient` at
    $(\lambda, \delta, \omega) = (1, 1, 1/2)$.
  - Necessary condition and sharp characterization of the interval:
    `Papers.arxiv_2501_17305.scaledVaccRate_mul_one_add_lt_of_two_roots` and
    `Papers.arxiv_2501_17305.exists_two_roots_region_of_lt_omega`.

### 3. Fold Bifurcation Formula in Section 4.1 (`sirbg.tex:458`)

- **Compiled source statement** (`sirbg.tex:457–458`): *"Setting the discriminant of the quadratic
  equation (2) equal to zero yields
  $\beta_{\mathrm{fold}} = \gamma - \nu(1+\delta) \pm 2\sqrt{\gamma\nu(1+\delta)}$."*
- **Note**: The printed formula omits the factor $\frac{\omega}{1 - \omega}$
  inside the radical. The exact discriminant of `endemicQuad` (`sirbg.tex:151`) vanishes at
  $$\beta_{\mathrm{fold}} = \gamma - \nu(1+\delta) \pm 2\sqrt{\gamma\nu(1+\delta)\frac{\omega}{1-\omega}}.$$
  Because Figure 2(c) (`sirbg.tex:403–405, 410, 451`) uses $\omega = 1/2$, where
  $\frac{\omega}{1-\omega} = 1$, the printed formula reproduces the numerical value
  $\beta \approx 0.13303$ in Figure 2(c) (`foldBetaPlus_fig2c_bounds`), but fails for any
  $\omega \neq 1/2$ with $\gamma, \nu, \delta > 0$, $0 \le \omega < 1$.
- **Lean verification & repair** (`Papers/arxiv_2501_17305/EndemicQuadratic.lean`):
  - Counterexample: `Papers.arxiv_2501_17305.erratum_paperFoldBetaPlus_counterexample` at
    $(\gamma, \nu, \delta, \omega) = (1, 1/2, 1, 3/4)$.
  - Exact discriminant identity, vanishing equivalence, and $\omega = 1/2$ specialization:
    `Papers.arxiv_2501_17305.endemicQuad_discriminant_eq`,
    `Papers.arxiv_2501_17305.endemicQuad_discriminant_eq_zero_iff`, and
    `Papers.arxiv_2501_17305.foldBetaPlus_half_eq_paperFoldBetaPlus`.

### 4. Jacobian Entry $J_{kI}$ Index Shift (`sirbg.tex:302`)

- **Compiled source statement** (`sirbg.tex:289–302`, Eq. `(4)`): *"where
  $J_{II} = \frac{\beta}{N}\sum_{k=0}^{P-1} (1-\omega_k) V_k^\ast -\gamma =
  \frac{\beta}{P}\sum_{k=0}^{P-1} (1-\omega_k) -\gamma$ and
  $J_{kI} = -\frac{\beta}{N}(1-\omega_k)V_k^\ast = -\frac{\beta}{P}(1-\omega_k)$."*
- **Note**: In Equations `(3d)`–`(3e)` (`sirbg.tex:224–226`), compartment
  $V_k$ receives individuals from the preceding vaccination age $k - 1 \pmod P$ at rate
  $\bigl(1 - \beta(1 - \omega_{k-1 \bmod P})\frac{I}{N}\bigr) V_{k-1 \bmod P}$. Differentiating
  with respect to $I$ at the DFE $Z^0$ (`sirbg.tex:288`, $V_{k-1}^0 = N/P$) therefore yields
  $$J_{kI} = -\frac{\beta}{P}(1 - \omega_{k-1 \bmod P}),$$
  with cyclic predecessor index $k - 1 \pmod P$ (in particular $P - 1$ when $k = 0$) in place of
  $k$. For constant vaccine efficacy $\omega_k \equiv \omega$ both formulas agree, and the
  characteristic polynomial of the block lower-triangular Jacobian is unchanged for arbitrary
  $\omega_k$; for non-constant $\omega_k$ (such as Table 1's $\omega_k = e^{-k/60}$), the printed
  entry at $k = 0$ evaluates to $0$ whereas the true derivative entry is
  $-(\beta / 90)(1 - e^{-89/60}) \neq 0$.
- **Lean verification & repair** (`Papers/arxiv_2501_17305/Jacobian.lean`, `Defs.lean`, `Stability.lean`):
  - Counterexample on Table 1 parameters:
    `Papers.arxiv_2501_17305.erratum_jacobian_kI_counterexample`.
  - Exact Fréchet derivative formula for arbitrary `k : Fin P`:
    `Papers.arxiv_2501_17305.fderiv_sirsvVectorField_dfePosVacc_kI` and
    `Papers.arxiv_2501_17305.hasFDerivAt_sirsvVectorField_dfePosVacc`.

### 5. Minor Typographical and Notation Notes

- `sirbg.tex:136`: Prints $V_0$ instead of $V_0^*$ for the equilibrium vaccination-age density at
  $x = 0$ (formalized cleanly as `V 0` in `ContinuousPDE.lean`).
- `sirbg.tex:157`: Missing closing parenthesis in `1-\frac{1}{R(1-\omega)`; the simplified
  expression on `sirbg.tex:158` is algebraically exact (`endemicQuad_one_eq`).
- `sirbg.tex:235`: Writes $V_k^0 = 0$ for $k = 0, \dots, P$ in the $\nu = 0$ case, whereas the
  discrete vaccinated compartments are indexed by $k = 0, \dots, P - 1$ (`sirbg.tex:229, 235`;
  `DiscreteODE.lean`).
- `sirbg.tex:301–302`: Prints $V_k^*$ in place of the DFE value $V_k^0 = N/P$ in the intermediate
  expressions for $J_{II}$ and $J_{kI}$ (addressed alongside the $k$ vs $k - 1 \pmod P$ repair in
  Item 4).
- `sirbg.tex:411`: Refers to $\omega_k = 0.5$ in prose as a "perfect vaccine with a fixed
  efficiency" (in contrast to `sirbg.tex:247`, where $\omega = 1$ denotes a perfect vaccine and
  $\omega = 0.5$ represents fixed partial efficacy).

## Source & Attribution

- **Title**: *An SIRS-model considering waning efficiency and periodic re-vaccination*
- **Author(s)**: Joseph Páez Chávez, Aytül Gökçe, Thomas Götz, Burcu Gürbüz
- **Copyright**: Copyright © 2025 Joseph Páez Chávez, Aytül Gökçe, Thomas Götz, Burcu Gürbüz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17305 (`arXiv:2501.17305v1`); arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers every compiled mathematical definition, model equation, analytical
derivation, equilibrium characterization, stability/instability theorem, and NPI control/cost
result in Sections 2, 3, and 4.1–4.3 of `sirbg.tex`
(`arXiv:2501.17305v1`) under standard Lean axioms:

- **Continuous vaccination-age PDE-ODE model (Section 2)**: classical solution and temporal
  equilibrium predicates, total population conservation, constant-$\omega$ equilibrium formulas,
  reduction to `endemicQuad`, and converse constructive existence of positive PDE endemic
  equilibria.
- **Endemic quadratic and fold bifurcation analysis (Sections 2 & 4.1)**: always-positive $f(1)$,
  one- and two-root threshold conditions, exact general fold-bifurcation formula
  `foldBetaPlus`/`foldBetaMinus`, and counterexamples plus adjusted formulations for statement
  discrepancies (`sirbg.tex:160, 185, 302, 458`; detailed in `## Formalization Notes`).
- **Discrete vaccination-age ODE system, equilibria, and $\mathcal{R}_0$ (Section 3)**: state
  space on `EuclideanSpace ℝ (Fin 3 ⊕ Fin P)`, population conservation, inwardness and global
  simplex well-posedness via `ODE.existsUnique_simplex_sol_on_Icc`, zero- and
  positive-vaccination disease-free equilibria (including DFE uniqueness for $\alpha, \nu \neq 0$),
  next-generation matrix $\mathcal{R}_0$, constant-$\omega$ discrete endemic reduction, and exact
  PDE–ODE endemic equilibrium correspondence.
- **Jacobian, characteristic polynomial, and nonlinear DFE stability (Sections 3 & 4.1)**: exact
  Fréchet derivative `sirsvJacobian` at `dfePosVacc` (including the cyclic-predecessor
  $J_{kI}$ repair and counterexample for `sirbg.tex:302`), factorization of the cyclic $P \times P$
  block $\det(C_P - \lambda I) = (-1)^P((1 + \lambda)^P - 1)$ and full $(P + 3) \times (P + 3)$
  characteristic polynomial, mass-eliminated $(P + 2)$-dimensional reduced ODE and Hurwitz
  criterion `J_red.IsHurwitzStable ↔ R_{0,ν>0} < 1`, nonlinear local exponential stability on the
  constant-mass hyperplane when $\mathcal{R}_{0,\nu>0} < 1$, Lyapunov instability when
  $\mathcal{R}_{0,\nu>0} > 1$, and Figure 2 parameter witnesses (including bistability at P1,
  $\beta = 0.16$).
- **NPI contact restrictions and monitor/cost functionals (Sections 2, 4.2–4.3, Table 1)**:
  exponential decay dynamics of `IsLockdownControl`, global simplex well-posedness for the
  nonautonomous NPI-controlled SIRSV ODE, nonnegativity/bounds/monotonicity of `avgInfections`,
  `vaccinationCost`, and `politicalCost`, and joint validity of the Table 1 parameter regime.

Numerical continuation plots generated with COCO/MATLAB (Sections 4.1 & 4.4, Figs. 1–4) and prose
discussion (Section 5) are computational/expository parts of the preprint; the analytical
fold-bifurcation formula (`sirbg.tex:458`), Table 1 / Fig. 2 parameter and bistability witnesses,
and analytical cost-functional monotonicity properties from those sections are formally proved here.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2501_17305.lean` | Root export importing all modules below |
| `Papers/arxiv_2501_17305/Defs.lean` | Canonical state space, PDE/ODE systems, DFEs, $\mathcal{R}_0$, Jacobian, NPI/costs |
| `Papers/arxiv_2501_17305/ContinuousPDE.lean` | PDE population conservation, constant-$\omega$ reduction, converse existence |
| `Papers/arxiv_2501_17305/EndemicQuadratic.lean` | Quadratic root analysis, general fold formula, Formalization notes 1–3 counterexamples & repairs |
| `Papers/arxiv_2501_17305/DiscreteODE.lean` | Simplex invariance & well-posedness, DFE uniqueness, $\mathcal{R}_0$, PDE–ODE correspondence |
| `Papers/arxiv_2501_17305/Jacobian.lean` | `ContDiff`, Fréchet derivative, Note 4 (`J_{kI}`), cyclic & Jacobian charpolys, spectrum |
| `Papers/arxiv_2501_17305/Stability.lean` | Mass-reduced ODE, Hurwitz equivalence, local exponential decay, instability, Fig. 2 witnesses |
| `Papers/arxiv_2501_17305/LockdownControl.lean` | NPI relaxation, nonautonomous simplex ODE, cost monotonicity, Table 1 witness |
| `## Formalization Notes` | Statement discrepancies (`sirbg.tex:160, 185, 302, 458`) and notation notes |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2501_17305
lake exe axioms --module Papers.arxiv_2501_17305
```
