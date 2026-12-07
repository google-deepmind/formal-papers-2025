# Hypersonic Similarity Law for Steady Compressible Euler Flows Past Slender Bodies Within the Framework of Radon Measure Solutions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document nine mathematical discrepancies in the compiled LaTeX source of `arXiv:2508.16909v2` (`Main-v6.tex`, lines 1–1940), each accompanied by a compiling Lean 4 counterexample on genuine intended-domain objects and the corresponding proved amended theorem.

### 1. Similarity parameter inversion in Remark 2.1

- **Source location (`arXiv:2508.16909v2`)**: `Main-v6.tex:278` (Section 2.1, Remark 2.1).
- **Note**: Inverting $\bar{E}_\infty = \frac{2}{(\gamma - 1) K^2}$ (Eq. (2.11) / Eq. (4.14)) yields $K^2 = \frac{2}{(\gamma - 1)\bar{E}_\infty}$, whereas `Main-v6.tex:278` prints $K^2 = \frac{1}{(\gamma - 1)\bar{E}_\infty}$ (missing the numerator factor $2$). The downstream fixed-$\tau$ hypersonic limit equivalences ($M_\infty \to \infty \iff \gamma \to 1^+$ and $M_\infty \to \infty \iff \bar{E}_\infty \to 0^+$) are unaffected.
- **Lean counterexample**: [`counterexample_remark_similarityParam_sq_printed`](Papers/arxiv_2508_16909/Basic.lean#L240) (for admissible $\gamma = 2 > 1$, $K = 1 > 0$, $\bar{E}_\infty = 2 > 0$, $1^2 \neq 1 / ((2 - 1)\bar{E}_\infty)$).
- **Formalized statement**: [`similarityParam_sq_eq_two_div_scaledOncomingEnthalpy`](Papers/arxiv_2508_16909/Basic.lean#L221), together with [`hypersonic_limit_iff_gamma_tendsto_one`](Papers/arxiv_2508_16909/Basic.lean#L255) and [`hypersonic_limit_iff_enthalpy_tendsto_zero`](Papers/arxiv_2508_16909/Basic.lean#L272).

### 2. Missing $\tau$ factor in 3D Cartesian slip condition (Eq. (4.5)) and radial mass weight $w_b^0$ (Eq. (4.47))

- **Source location (`arXiv:2508.16909v2`)**: `Main-v6.tex:952` (Section 4.1, Eq. (4.5)) and `Main-v6.tex:1300` (Section 4.3, Eq. (4.47)).
- **Note**: On the cone boundary $\Gamma = \{(x, y, z) \mid x \ge 0,\; y^2 + z^2 = \tau^2 f(x)^2\}$, the inward normal is proportional to $\bigl(-\tau f'(x),\, y / (\tau f(x)),\, z / (\tau f(x))\bigr)$, so orthogonality of $(u, v, w)$ to $\Gamma$ is $\tau^2 u f(x) f'(x) = y v + z w$ rather than the printed $\tau u f(x) f'(x) = y v + z w$ (Eq. (4.5)). Likewise, multiplying $w_a^0(x) = \frac{\tau \rho_\infty u_\infty f(x)}{2\sqrt{1 + \tau^2 f'(x)^2}}$ by $\tau f'(x)$ gives $w_b^0(x) = \frac{\tau^2 \rho_\infty u_\infty f(x) f'(x)}{2\sqrt{1 + \tau^2 f'(x)^2}}$, whereas Eq. (4.47) omits one factor of $\tau$ in the final fraction.
- **Lean counterexample**: [`counterexample_cone_slip_3d_printed`](Papers/arxiv_2508_16909/ConeErrata.lean#L98) on the straight cone $f(x) = x$ with $\gamma = 2$, $K = 1$, $\tau = 1/2$, $\rho_\infty = 1$, $u_\infty = 1$ at $(1, 1/2, 0)$.
- **Amended statements**: [`IsConeSlip3DRepaired`](Papers/arxiv_2508_16909/ConeSolutions.lean#L87), [`isConeSlip3DRepaired_of_isConeSlipCyl`](Papers/arxiv_2508_16909/ConeSolutions.lean#L138), [`coneWb0_def`](Papers/arxiv_2508_16909/ConeSolutions.lean#L1022), and [`thm_cone_euler_solution`](Papers/arxiv_2508_16909/ConeSolutions.lean#L755).

### 3. Unparenthesized existence inequality in Theorem 4.2 (Eq. (4.36))

- **Source location (`arXiv:2508.16909v2`)**: `Main-v6.tex:1225` (Section 4.3, Theorem 4.2, Eq. (4.36)).
- **Note**: In Eq. (4.36), the existence condition is printed without parentheses around the last two terms, $f(x)(1 + \tau^2 f'(x)^2)^{3/2} + \gamma K^2 f''(x) M(x) + \sqrt{1 + \tau^2 f'(x)^2}\, f(x) f'(x)^2 \ge 0$, omitting the factor $\gamma K^2$ from the final term relative to the wall pressure formula in Eq. (4.37) (`Main-v6.tex:1235`). On concave cones, the unparenthesized inequality can hold everywhere on $[0, \infty)$ while $w_p(x) < 0$.
- **Lean counterexample**: [`counterexample_cone_wp_sign`](Papers/arxiv_2508_16909/ConeErrata.lean#L228) on the smooth concave cone [`errataConcaveProfile`](Papers/arxiv_2508_16909/ConeErrata.lean#L147) ($f(x) = 32(1 - e^{-x})$) with $\gamma = 2$, $K = 1/4$, $\tau = 1/32$, $\rho_\infty = 1$, $u_\infty = 1$, where the printed unparenthesized inequality holds for all $x \ge 0$ while `coneWallPressure` is strictly negative at $x_0 = \log 10$.
- **Amended statements**: [`coneWallPressure_nonneg`](Papers/arxiv_2508_16909/ConeSolutions.lean#L572), [`thm_cone_euler_solutionWith`](Papers/arxiv_2508_16909/ConeSolutions.lean#L658), and [`thm_cone_euler_solution`](Papers/arxiv_2508_16909/ConeSolutions.lean#L755) with $\gamma K^2$ multiplying $\bigl(f''(x) M(x) + \sqrt{1 + \tau^2 f'(x)^2}\, f(x) f'(x)^2\bigr)$.

### 4. Hoop-stress reference measure in the Euler axisymmetric radial momentum equation

- **Source location (`arXiv:2508.16909v2`)**: `Main-v6.tex:1214, 1248` (Section 4.3, Definition 4.1 and Eq. (4.40)).
- **Note**: In the weak axisymmetric Euler radial momentum equation (Eq. (4.32)), the hoop-stress measure $\wp'$ pairs against unweighted $\phi$, whereas the pressure measure $\wp$ pairs against $r\,\partial_r \phi$ via $\mathcal{L}_{as}^2 = r\,\mathrm{d}x\,\mathrm{d}r$. Requiring $\frac{\mathrm{d}\wp'}{\mathrm{d}\mathcal{L}_{as}^2} = p = \frac{\mathrm{d}\wp}{\mathrm{d}\mathcal{L}_{as}^2}$ (`Main-v6.tex:1214`) and $\wp' = p_\infty \mathcal{L}_{as}^2 \mres \Omega_{as}$ (Eq. (4.40)) is inconsistent with the weak radial momentum identity whenever $p_\infty > 0$: no Radon measure `wp_prime` satisfies `IsConeEulerAxisymRadonSolutionPrintedWith`. The consistent measure is $\wp' = p_\infty \mathcal{L}^2 \mres \Omega_{as}$ with $\frac{\mathrm{d}\wp'}{\mathrm{d}\mathcal{L}^2} = p$.
- **Lean counterexample**: [`counterexample_cone_euler_printed_hoop`](Papers/arxiv_2508_16909/ConeErrata.lean#L402) on $f(x) = x$ with $\gamma = 2$, $K = 1$, $\tau = 1$, $\rho_\infty = 1$, $u_\infty = 1$.
- **Amended definitions and theorems**: [`IsConeEulerAxisymRadonSolutionWith`](Papers/arxiv_2508_16909/Defs.lean#L312), [`coneEulerWpPrime`](Papers/arxiv_2508_16909/ConeSolutions.lean#L474), and [`thm_cone_euler_solutionWith`](Papers/arxiv_2508_16909/ConeSolutions.lean#L658).

### 5. Hoop-stress reference measure in the HSD axisymmetric radial momentum equation

- **Source location (`arXiv:2508.16909v2`)**: `Main-v6.tex:1462, 1485` (Section 4.4, definition of axisymmetric HSD Radon measure solution and ansatz).
- **Note**: By the same mechanism as Item 4, in the weak axisymmetric HSD radial momentum equation (Section 4.4), $\bar{\wp}'$ pairs against unweighted $\phi$, so $\frac{\mathrm{d}\bar{\wp}'}{\mathrm{d}\bar{\mathcal{L}}_{as}^2} = \bar{p}$ (`Main-v6.tex:1462`) and $\bar{\wp}' = \bar{p}_\infty \bar{\mathcal{L}}_{as}^2 \mres \Omega'_{as}$ (`Main-v6.tex:1485`) are unsatisfiable by any Radon measure `wp_prime` under `IsConeHSDAxisymRadonSolutionPrintedWith`. The consistent choice is $\bar{\wp}' = \bar{p}_\infty \mathcal{L}^2 \mres \Omega'_{as}$ with $\frac{\mathrm{d}\bar{\wp}'}{\mathrm{d}\mathcal{L}^2} = \bar{p}$.
- **Lean counterexample**: [`counterexample_cone_hsd_printed_hoop`](Papers/arxiv_2508_16909/ConeErrata.lean#L464) on $f(\bar{x}) = \bar{x}$ with $\gamma = 2$, $K = 1$.
- **Amended definitions and theorems**: [`IsConeHSDAxisymRadonSolutionWith`](Papers/arxiv_2508_16909/Defs.lean#L415), [`coneHSDWpPrime`](Papers/arxiv_2508_16909/ConeSolutions.lean#L798), and [`thm_cone_hsd_solutionWith`](Papers/arxiv_2508_16909/ConeSolutions.lean#L929).

### 6. Apex strict positivity at $\bar{x} = 0$ in Theorem 4.3 (Eq. (4.66))

- **Source location (`arXiv:2508.16909v2`)**: `Main-v6.tex:1474` (Section 4.4, Theorem 4.3, Eq. (4.66)).
- **Note**: Theorem 4.3 assumes both $f(0) = 0$ and the strict inequality $2f(\bar{x}) + \gamma K^2(2f(\bar{x}) f'(\bar{x})^2 + f(\bar{x})^2 f''(\bar{x})) > 0$ for all $\bar{x} \ge 0$ (Eq. (4.66)). Evaluating at $\bar{x} = 0$ gives $0 > 0$, making the stated hypothesis uninhabited for every cone profile. Restricting the strict positivity hypothesis to $\bar{x} > 0$ makes the hypothesis non-vacuous while still ensuring strict positivity of $\bar{w}_p(\bar{x})$ for all $\bar{x} \ge 0$.
- **Lean counterexamples**: [`not_strict_pos_cone_hsd_at_zero`](Papers/arxiv_2508_16909/ConeErrata.lean#L73) and [`straight_cone_hsd_repaired_witness`](Papers/arxiv_2508_16909/ConeErrata.lean#L75).
- **Amended statements**: [`coneHSDWallPressure_pos`](Papers/arxiv_2508_16909/ConeSolutions.lean#L915), [`thm_cone_hsd_solutionWith`](Papers/arxiv_2508_16909/ConeSolutions.lean#L929), and [`thm_cone_hsd_solution`](Papers/arxiv_2508_16909/ConeSolutions.lean#L1008).

### 7. Printed $\tau$ vs. exact $\tau^2$ mass-measure scaling in Theorem 4.1 (Eq. (4.19))

- **Source location (`arXiv:2508.16909v2`)**: `Main-v6.tex:1076` (Section 4.1, Theorem 4.1, Eq. (4.19)) and `Main-v6.tex:1629` (Section 4.5, pairing formula).
- **Note**: Under the 3D cross-sectional scaling $y = \tau \bar{y}, z = \tau \bar{z}$ (or $r = \tau \bar{r}$), both the 3D Lebesgue measure $\mathrm{d}x\,\mathrm{d}y\,\mathrm{d}z = \tau^2\,\mathrm{d}\bar{x}\,\mathrm{d}\bar{y}\,\mathrm{d}\bar{z}$ and the meridional circular measure $r\,\mathrm{d}x\,\mathrm{d}r = \tau^2 \bar{r}\,\mathrm{d}\bar{x}\,\mathrm{d}\bar{r}$ rescale by $\tau^2$ rather than $\tau$. Accordingly, the bulk and singular pushforward mass measures scale as $\mathrm{d}\bar{\varrho}^{(\tau)} / \mathrm{d}\bar{\mu} = \tau^2\,\mathrm{d}\bar{\varrho}/\mathrm{d}\bar{\mu} + o(\tau^2)$ (and $O(\tau^4)$ uniformly on compacts) rather than $\tau\,\mathrm{d}\bar{\varrho}/\mathrm{d}\bar{\mu} + o(\tau)$ (Eq. (4.19)), and the pairing formula in Section 4.5 carries prefactor $\tau^2$ with boundary denominator $\tau^2 \rho_\infty$.
- **Lean counterexample**: [`counterexample_cone_rnDeriv_printed_tau`](Papers/arxiv_2508_16909/ConeSimilarity3D.lean#L852) on $f(x) = x$, $\rho_\infty = 1$, giving a counterexample to the pointwise $o(\tau)$ cylindrical and 3D density asymptotics, the $\bar{\mu}_{cyl}$-a.e. sequential `rnDeriv` asymptotic along $\tau_n = 1/(n+2)$, and the $\tau$-weighted integral identity against a smooth compactly supported test function.
- **Amended statements**: [`coneScaledVarrho_eq`](Papers/arxiv_2508_16909/ConeSimilarity.lean#L251), [`integral_coneScaledVarrho`](Papers/arxiv_2508_16909/ConeSimilarity.lean#L316), [`thm_cone_hypersonic_similarity_cyl`](Papers/arxiv_2508_16909/ConeSimilarity.lean#L876), [`coneScaledVarrho3D_eq`](Papers/arxiv_2508_16909/ConeSimilarity3D.lean#L328), and [`thm_cone_hypersonic_similarity`](Papers/arxiv_2508_16909/ConeSimilarity3D.lean#L797).

### 8. Acoustic genuine nonlinearity coefficient in Appendix A (Eq. (A.9))

- **Source location (`arXiv:2508.16909v2`)**: `Main-v6.tex:1730–1734` (Appendix A, Eq. (A.9)).
- **Note**: With the eigenvalues (Eq. (A.5)) and right eigenvectors (Eq. (A.7)), the directional derivatives of the acoustic eigenvalues $\lambda_1 = \bar{v} - \bar{c}$ and $\lambda_4 = \bar{v} + \bar{c}$ satisfy $\nabla_{\bar{U}} \lambda_1(\bar{U}) \cdot \mathbf{r}_1(\bar{U}) = \nabla_{\bar{U}} \lambda_4(\bar{U}) \cdot \mathbf{r}_4(\bar{U}) = \frac{\gamma + 1}{2}$, rather than the printed $(\gamma - 1)\bar{c} + 1$. Since $\gamma > 1$, genuine nonlinearity ($\neq 0$) remains valid.
- **Lean counterexample**: [`counterexample_hsd_genuine_nonlinearity_printed`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L630) at the physically admissible state [`errataSampleHSDState`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L615) $= (1, 0, 0, 9)^\top$ with $\gamma = 3$ ($\bar{p} = 3 > 0$, $\bar{c} = 3$), giving directional derivative $2 \neq 7$.
- **Amended statements**: [`directional_deriv_eigenvalue_one_eq`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L587), [`directional_deriv_eigenvalue_one_ne_zero`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L601), [`directional_deriv_eigenvalue_four_eq`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L592), and [`directional_deriv_eigenvalue_four_ne_zero`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L609).

### 9. Admissibility sign condition for real HSD eigenvalues in Appendix A (Eq. (A.5))

- **Source location (`arXiv:2508.16909v2`)**: `Main-v6.tex:1680, 1715` (Appendix A, Eq. (A.5)).
- **Note**: While `Main-v6.tex:1680` writes $\bar{\rho} > 0$, `Main-v6.tex:1715` asserts that for $\gamma > 1$, $\bar{\rho} \neq 0$, and $\bar{p} \neq 0$, the 2D HSD system admits four real eigenvalues $\lambda_1 = \bar{v} - \bar{c}$, $\lambda_2 = \lambda_3 = \bar{v}$, and $\lambda_4 = \bar{v} + \bar{c}$. Whenever $\bar{p} / \bar{\rho} < 0$, $\bar{c}^2 = \gamma \bar{p} / \bar{\rho} < 0$ has no real square root, so $\det(\mu \nabla_{\bar{U}} W - \nabla_{\bar{U}} H) = 0$ over $\mathbb{R}$ admits only $\mu = \bar{v}$. Requiring $\bar{p} > 0$ (together with $\bar{\rho} > 0$) ensures $\bar{c}^2 > 0$ and four real eigenvalues.
- **Lean counterexample**: [`counterexample_hsd_eigenvalues_printed`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L653) at $\gamma = 2$ and [`errataNegPressureHSDState`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L648) $= (1, 0, 0, -1)^\top$ ($\bar{\rho} = 1 > 0$, $\bar{p} = -1/4 \neq 0$, $\bar{c}^2 = -1/2$), where $\det(\mu \nabla_{\bar{U}} W - \nabla_{\bar{U}} H) = 0 \iff \mu = 0$ over $\mathbb{R}$.
- **Amended statements**: [`IsAdmissibleHSDState`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L129), [`det_hsdCharMatrix_factored`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L390), [`det_hsdCharMatrix_eq_zero_iff_eigenvalue`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L399), and [`hsdEigenvalue_strict_order`](Papers/arxiv_2508_16909/HyperbolicStructure.lean#L409).

## Source & Attribution

- **Title**: *Hypersonic similarity law for steady compressible Euler flows past slender bodies within the framework of Radon measure solutions*
- **Author(s)**: Shifan Kang, Bingsong Long, Hairong Yuan
- **Copyright**: Copyright © 2025 Shifan Kang, Bingsong Long, Hairong Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16909 (`arXiv:2508.16909v2`, dated 2025-08-28; `Main-v6.tex`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, constructions, propositions, theorems, and appendices (Sections 2–4 and Appendices A–B) of `arXiv:2508.16909v2` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms.

Nine printed statements in `arXiv:2508.16909v2` require mathematical corrections for soundness or satisfiability; each is paired in `## Formalization Notes` with a compiling Lean counterexample on genuine intended-domain profiles or thermodynamic states and a proved amended theorem. Key highlights include:

- **2D Slender Curved Wedges (Theorem 2.1, Theorem 2.2, Theorem 2.3)**: Explicit regular-singular Radon measure solutions for both the full Euler problem (`thm_wedge_euler_solution`) and the hypersonic small-disturbance (HSD) problem (`thm_wedge_hsd_solution`, including weak polytropic entropy inequalities), pushforward scaling `wedgeScaledVarrho_eq`, `μ`-a.e. convergence and Radon–Nikodym $\tau$-asymptotics (`thm_wedge_hypersonic_similarity`) with quantitative $O(\tau^3)$ compact error bounds, and curved-wedge non-vacuity on $b(x) = x + x^2$ (`nonvacuous_curved_wedge_similarity`).
- **3D Axisymmetric Slender Cones (Theorem 4.1, Theorem 4.2, Theorem 4.3)**: Meridional circular Lebesgue and 3D cone surface measures, explicit axisymmetric Radon measure solutions for Euler (`thm_cone_euler_solution`) and HSD (`thm_cone_hsd_solution`, including weak polytropic entropy inequalities), zero-swirl 3D Cartesian reconstruction (`cartVelOfAxisym`), pushforward scaling `coneScaledVarrho_eq` / `coneScaledVarrho3D_eq` (with exact $\tau^2$ Jacobian-and-radius scaling), pointwise and $\bar{\mu}$-a.e. convergence with $O(\tau^4)$ compact bounds (`thm_cone_hypersonic_similarity`), and curved-cone non-vacuity on $f(x) = x + x^2$ (`nonvacuous_curved_cone_similarity`).
- **Appendices A & B**: Algebraic and differential hyperbolicity analysis of the 2D HSD system (`HyperbolicStructure`), and the classical-versus-distributional multi-scale $\tau$-factor derivation (`WedgeSimilarity`).

## Section-to-Module Mapping

| Source Section (`Main-v6.tex`) | Lean Module | Main Results |
|:--- |:--- |:--- |
| General locally finite signed Radon measures | [`LocallyFiniteSigned.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Measure/LocallyFiniteSigned.lean) | `LocallyFiniteSignedMeasure`, Jordan decomposition, `rnDeriv`, `withDensity`, Riesz–Markov–Kakutani integral bridge |
| Appendix A | [`HyperbolicStructure.lean`](Papers/arxiv_2508_16909/HyperbolicStructure.lean) | `det_hsdCharMatrix_factored`, `hsdEigenvalue_strict_order`, `linearIndependent_hsdEigenvector`, linear degeneracy & genuine nonlinearity, Eq. (A.5) & Eq. (A.9) witnesses |
| Sections 2.1 & 4.1 | [`Basic.lean`](Papers/arxiv_2508_16909/Basic.lean) | Polytropic EOS, `prop_inv_mach_sq_eq`, fixed-$\tau$ limit equivalences (Remark 2.1 witness), domains, unit normals, planar & 3D slip conditions |
| Sections 3.1–3.2 & 4.3–4.4 (measures) | [`CurveMeasures.lean`](Papers/arxiv_2508_16909/CurveMeasures.lean) | `curveDiracFinite`, `nonnegGraphDirac`, `weightedGraphDirac`, `circularLebesgue`, `nonnegCircularGraphDirac`, `coneSurfaceMeasure3D` |
| Sections 3.1–3.2 & 4.3–4.4 (weak defs) | [`Defs.lean`](Papers/arxiv_2508_16909/Defs.lean) | `partialX`, `partialY`, `partialR`, weak Euler/HSD Radon solution & polytropic entropy predicates (`IsWedgeEulerRadonSolution`, `IsWedgeHSDRadonSolution`, `IsConeEulerAxisymRadonSolution`, `IsConeHSDAxisymRadonSolution`) |
| Sections 3.1, 4.3 & Appendix B (calculus) | [`EpigraphCalculus.lean`](Papers/arxiv_2508_16909/EpigraphCalculus.lean) | Planar and radial Gauss–Green formulas (`integral_epigraph_partialX`, `integral_epigraph_partialR`, `integral_epigraph_mul_partialR_add`), $C^2([0,\infty))$ profile lemmas |
| Sections 3.1–3.2 (planar measure calculus) | [`PlanarRadon.lean`](Papers/arxiv_2508_16909/PlanarRadon.lean) | `epigraph_weak_relaxation`, `epigraph_flux_decomp`, `epigraph_rnDeriv_volume_ae` |
| Sections 4.3–4.4 (circular measure calculus) | [`CircularRadon.lean`](Papers/arxiv_2508_16909/CircularRadon.lean) | `circular_weak_relaxation_axial`, `circular_weak_relaxation_radial`, `circular_flux_decomp`, `circular_rnDeriv_ae` |
| Sections 2.2 & 3.1–3.2 (Theorems 2.1 & 2.2) | [`WedgeSolutions.lean`](Papers/arxiv_2508_16909/WedgeSolutions.lean) | `thm_wedge_euler_solutionWith`, `thm_wedge_euler_solution`, Newtonian–Busemann `wedgeWallPressure`, `thm_wedge_hsd_solutionWith`, `thm_wedge_hsd_solution` |
| Sections 4.2–4.4 (Theorems 4.2 & 4.3) | [`ConeSolutions.lean`](Papers/arxiv_2508_16909/ConeSolutions.lean) | `IsConeSlip3DRepaired`, `cartVelOfAxisym`, `thm_cone_euler_solutionWith`, `thm_cone_euler_solution`, `thm_cone_hsd_solutionWith`, `thm_cone_hsd_solution` |
| Sections 4.1, 4.3 & 4.4 (formalization notes witnesses) | [`ConeErrata.lean`](Papers/arxiv_2508_16909/ConeErrata.lean) | Five counterexample witnesses covering Eq. (4.5)/Eq. (4.47), Eq. (4.36), Euler/HSD hoop-stress measures, and Eq. (4.66) |
| Section 3.3 & Appendix B (Theorem 2.3) | [`WedgeSimilarity.lean`](Papers/arxiv_2508_16909/WedgeSimilarity.lean) | `wedgeScaledVarrho_eq`, `thm_wedge_hypersonic_similarity`, `appendix_euler_classical_vs_distributional_factors`, `nonvacuous_curved_wedge_similarity` |
| Section 4.5 (cylindrical scaling) | [`ConeSimilarity.lean`](Papers/arxiv_2508_16909/ConeSimilarity.lean) | `coneScaledVarrho_eq`, `integral_coneScaledVarrho`, `rnDeriv_coneScaledVarrho`, `thm_cone_hypersonic_similarity_cyl` |
| Sections 4.1 & 4.5 (Theorem 4.1) | [`ConeSimilarity3D.lean`](Papers/arxiv_2508_16909/ConeSimilarity3D.lean) | `coneScaledVarrho3D_eq`, `thm_cone_hypersonic_similarity`, `counterexample_cone_rnDeriv_printed_tau`, `nonvacuous_curved_cone_similarity` |

## Verification

Build, lint, and verify standard Lean axioms via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2508_16909'
lake exe axioms --module 'Papers.arxiv_2508_16909'
```
