# A Benamou–Brenier Formulation for the Multi-Marginal Optimal Transport Problem with Infimal Convolution Cost (`arXiv:2512.12555`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical discrepancies were found in the theorem statements of Friedemann Krannich, *A Benamou-Brenier formulation for the multi-marginal optimal transport problem with infimal convolution cost* (`arXiv:2512.12555`, submitted 2025-12-14, updated 2025-12-16, source file `paper_arxiv_version.tex`). All theorem statements in Sections 1–3 are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The following minor notational and proof-methodology conventions are recorded for transparency:

1. **Factor of $2$ in $\nabla c_2(x)$ (Section 2, Corollary 2.3, line 179)**:
   - *Source text*: With $c_p(x) := |x|^p$ (line 136), the proof of Corollary 2.3 writes
     $$\sum_{i=1}^N \bar v^i_0(y) = \sum_{i=1}^N (T^i(y) - y) = \sum_{i=1}^N \nabla c_2(T^i(y) - y) = 0.$$
   - *Exact convention*: For $c_2(x) = \|x\|^2$, the exact gradient is $\nabla c_2(x) = 2x$ (`gradient_norm_sq` in `Papers/arxiv_2512_12555/VelocityEquilibrium.lean`), so $\sum_{i=1}^N \nabla c_2(T^i(y) - y) = 2 \sum_{i=1}^N (T^i(y) - y) = 0$, which is equivalent to $\sum_{i=1}^N (T^i(y) - y) = 0$ upon dividing by $2 \ne 0$.

2. **Pointwise density notation $\bar\nu(y)$ in Corollary 2.3 (Section 2, line 181)**:
   - *Source text*: Line 181 writes $\bar m^i_0(y) = \bar v^i_0(y)\bar\rho^i_0(y) = \bar v^i_0(y)\bar\nu(y)$ for a measure $\bar\nu \in \mathcal{P}_p^{\mathrm{ac}}(\mathbb{R}^d)$, identifying $\bar\nu$ with its Lebesgue Radon–Nikodym density.
   - *Exact formalization*: In `sum_initial_momentum_ae_eq_zero` (`Papers/arxiv_2512_12555/VelocityEquilibrium.lean`), the initial density is represented explicitly as a scalar function `ρ₀ : E → ℝ` multiplying the initial velocity vectors via scalar multiplication `ρ₀ y • vbar i 0 y`.

3. **Unconditional proof of Lemma 2.2 without $\psi_i^{c_p c_p}$ differentiability (Section 2, lines 166–168)**:
   - *Source text*: Line 167 argues $0 = \sum_{i=1}^N \nabla \psi_i^{c_p c_p}(y) = \sum_{i=1}^N -\nabla c_p(T^i(y) - y)$ using $\bar\nu$-a.e. differentiability of Kantorovich potentials.
   - *Exact formalization*: `sum_gradient_cost_transport_ae_eq_zero` (`Papers/arxiv_2512_12555/VelocityEquilibrium.lean`) is proved unconditionally from barycenter optimality `IsMinOn` and `IsKantorovichOptimalTransportMap` by a direct first variation $\nu_\varepsilon := (y \mapsto y - \varepsilon \xi(y))_{\#}\bar\nu$ with dominated convergence and the mean value theorem, without needing external potential or differentiability hypotheses. The contact-set envelope identity $\nabla\psi(y) = -\nabla c_p(T(y) - y)$ is also proved standalone as `gradient_eq_neg_gradient_norm_rpow_of_mem_dualContactSet` in `Papers/arxiv_2512_12555/VelocityEquilibriumWitness.lean`.

4. **Unconditional proof of Theorem 3.1 (`PS = DC`) via Hopf–Lax subsolutions (Section 3, lines 199–215)**:
   - *Source text*: Theorem 3.1 invokes Theorem 2.3 of Pass and Shenfeld (`arXiv:2509.22494v2`) to obtain $PS(\mu_1, \dots, \mu_N) = C(\mu_1, \dots, \mu_N)$.
   - *Exact formalization*: Rather than taking Pass–Shenfeld as a hypothesis or axiom, `PassShenfeldLowerBound.lean` proves $C(\mu_1, \dots, \mu_N) \le PS(\mu_1, \dots, \mu_N)$ unconditionally for all $1 \le p < \infty$ via coercive Hopf–Lax subsolutions on the zero-sum hyperplane $H_0 = \{y \in E^N : \sum_i y_i = 0\}$ (`TauCeti.hopfLax` and `TauCeti.IsContinuityEquation.ofReal_integral_sub_integral_le_lintegral_of_add_smul_le`), narrow continuity, and monotone convergence. Combined with `C = DC` (`Theorem 2.1`) and `PS ≤ DC` (`passShenfeldCost_le_dynamicalMMOTCost`), `passShenfeldCost_eq_dynamicalMMOTCost_and_attained` (`PassShenfeldRel.lean`) establishes `PS = DC`, full admissibility of `(γ̄, V̄)`, and action attainment unconditionally.

## Source & Attribution

- **Title**: *A Benamou-Brenier formulation for the multi-marginal optimal transport problem with infimal convolution cost*
- **Author(s)**: Friedemann Krannich
- **Copyright**: Copyright © 2025 Friedemann Krannich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12555 (`arXiv:2512.12555v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Source File**: `paper_arxiv_version.tex`
- **Lean Namespace**: `Papers.arxiv_2512_12555`

## Formalization Scope & Conditional Boundaries

Every mathematical definition, variational problem, lemma, proposition, theorem, and corollary in Sections 1–3 of `arXiv:2512.12555` is formalized unconditionally on canonical `Mathlib` and `TauCeti` carriers (`MeasureTheory.Measure`, `MeasureTheory.FiniteMeasure`, `TauCeti.wassersteinEDist`, `TauCeti.IsContinuityEquation`, `TauCeti.Measure.IsMultiCoupling`, `TauCeti.IsKantorovichOptimalTransportMap`, `TauCeti.hopfLax`):

- **Unconditionally proved**:
  - Equivalence of the unweighted $p$-Wasserstein barycenter problem $WB(\mu_1, \dots, \mu_N)$ and static multi-marginal optimal transport $C(\mu_1, \dots, \mu_N)$ with infimal convolution cost for all $1 \le p < \infty$ (`wassersteinBarycenterCost_eq_mmotInfConvCost`, `wassersteinBarycenterCostFiniteMoment_eq_wassersteinBarycenterCost`).
  - Identification of the two-marginal Benamou–Brenier action $BB(\mu_1, \mu_2)$ with $W_p(\mu_1, \mu_2)^p$ (`benamouBrenierCost_eq_wassersteinEDist_rpow`).
  - Existence ($1 \le p < \infty$, $N \ge 1$, finite $p$-th moments) and quadratic uniqueness ($p = 2$, one marginal absolutely continuous w.r.t. an additive Haar measure) of unweighted Wasserstein barycenters (`exists_wassersteinBarycenter`, `existsUnique_wassersteinBarycenter_sq`).
  - **Theorem 2.1**: $C(\mu_1, \dots, \mu_N) = DC(\mu_1, \dots, \mu_N)$ (`mmotInfConvCost_eq_dynamicalMMOTCost`), together with construction of McCann displacement-interpolation minimizers $(\bar\rho^i, \bar v^i)_{i \in [N]}$ satisfying $\bar v^i_0(y) = T^i(y) - y$ (`displacementMeasureCurve`, `exists_minimizer_dynamicalMMOTCost`).
  - Convexity, continuity, and zero-sum coercivity for $1 \le q$ (`convexOn_infConvCostReal`, `continuous_infConvCostReal`, `sum_norm_rpow_le_infConvCostReal_of_sum_eq_zero`), strict convexity and Fréchet differentiability for $1 < p$, first-order optimality $\sum_{i=1}^N \nabla c_p(x_i - \bar z) = 0$ (Equation `(9)`), and diagonal $\omega$-translation invariance (`strictConvexOn_norm_rpow`, `isMinOn_sum_norm_rpow_iff_sum_gradient_eq_zero`, `unique_min_sum_norm_rpow`, `isTranslationInvariantCost_infConvCost_diagonal`).
  - **Lemma 2.2**: $\sum_{i=1}^N \nabla c_p(T^i(y) - y) = 0$ for $\bar\nu$-a.e. $y$ (`sum_gradient_cost_transport_ae_eq_zero`).
  - **Corollary 2.3**: $\sum_{i=1}^N \bar v^i_0(y) = 0 = \sum_{i=1}^N \bar m^i_0(y)$ for $\bar\nu$-a.e. $y$ when $p = 2$ (`sum_transport_displacement_ae_eq_zero`, `sum_initial_velocity_ae_eq_zero`, `sum_initial_momentum_ae_eq_zero`, `exists_minimizer_dynamicalMMOTCost_sq_initial_equilibrium`), plus an explicit $N = 3$, $d = 2$, $p = 2$ absolutely continuous uniform-ball joint non-vacuity witness (`nonvacuity_velocityEquilibrium_three_marginals`).
  - Unconditional lower bound $C(\mu_1, \dots, \mu_N) \le PS(\mu_1, \dots, \mu_N)$ (`mmotInfConvCost_le_passShenfeldCost`, `dynamicalMMOTCost_le_passShenfeldCost`).
  - **Theorem 3.1**: unconditional equality $PS(\mu_1, \dots, \mu_N) = DC(\mu_1, \dots, \mu_N)$, full admissibility of $(\bar\gamma_t, \bar V_t)$ (`IsContinuityEquation`, `ContinuousOn`, diagonal initial coupling, terminal marginals), and attainment (`passShenfeldCost_le_dynamicalMMOTCost`, `passShenfeldCost_eq_dynamicalMMOTCost_and_attained`, `exists_minimizer_passShenfeldCost`).
- **Informal sections**:
  - Remark 2.4 and Section 4 (Conclusion) are informal physical commentary and future algorithmic discussion rather than formal theorem statements (the physical setup of Remark 2.4 is instantiated by `nonvacuity_velocityEquilibrium_three_marginals`).

## Module Architecture

| Module | Contents |
|---|---|
| `Papers/arxiv_2512_12555/Defs.lean` | Core functionals (`infConvCostReal`, `infConvCost`, `mmotInfConvCost`, `wassersteinBarycenterCost`, `wassersteinBarycenterCostFiniteMoment`, `benamouBrenierCost`, `dynamicalMMOTCost`, `passShenfeldCost`), `realCTransform`, `displacementInterp`, `IsTranslationInvariantCost`. |
| `Papers/arxiv_2512_12555/InfConvOptimality.lean` | Convexity, continuity, and coercivity (`1 ≤ q`), gradient and strict convexity (`1 < p`) of `u ↦ ‖u‖^p`, first-order optimality and uniqueness for `infConvCostReal` (Equation `(9)`), and diagonal translation invariance (`isTranslationInvariantCost_infConvCost_diagonal`). |
| `Papers/arxiv_2512_12555/BarycenterEquiv.lean` | Static equivalence `WB = C` (Equation `(5)`), two-marginal Benamou–Brenier identification (Equation `(1)`), Theorem 2.1 (`C = DC`), and McCann displacement minimizers with `v̄^i_0 = T^i - id`. |
| `Papers/arxiv_2512_12555/BarycenterExistence.lean` | Existence (`exists_wassersteinBarycenter`) and quadratic uniqueness (`existsUnique_wassersteinBarycenter_sq`) of unweighted Wasserstein barycenters. |
| `Papers/arxiv_2512_12555/PassShenfeldLowerBound.lean` | Unconditional Hopf–Lax lower bound `C ≤ PS` on the zero-sum hyperplane `H₀` (`mmotInfConvCost_le_passShenfeldCost`, `mmotInfConvCost_toReal_le_passShenfeldCost`). |
| `Papers/arxiv_2512_12555/VelocityEquilibrium.lean` | Unconditional Lemma 2.2 via first variation and Corollary 2.3, including `exists_minimizer_dynamicalMMOTCost_sq_initial_equilibrium`. |
| `Papers/arxiv_2512_12555/VelocityEquilibriumWitness.lean` | Contact-set envelope lemma (`gradient_eq_neg_gradient_norm_rpow_of_mem_dualContactSet`) and `N = 3`, `d = 2`, `p = 2` absolutely continuous uniform-ball joint witness (`nonvacuity_velocityEquilibrium_three_marginals`). |
| `Papers/arxiv_2512_12555/PassShenfeldRel.lean` | `diagonalCoupling`, `productDisplacementInterp`, `inducedCouplingCurve`, `productVelocity`, continuity equation on `Fin N → E`, action equality, `PS ≤ DC`, `DC ≤ PS`, and unconditional Theorem 3.1. |
| `Papers/arxiv_2512_12555.lean` | Public barrel module re-exporting all eight submodules. |

## Source-to-Lean Fidelity Table

| Paper Item | LaTeX Label / Location | Source Type | Lean Declaration | Fidelity | Axioms | Carrier / Notes |
|---|---|---|---|---|---|---|
| Two-marginal Benamou–Brenier `BB(μ₁, μ₂) = W_p^p(μ₁, μ₂)` | Eq. `(1)`, Sec. 1 | Definition / Identity | `benamouBrenierCost`, `benamouBrenierCost_eq_wassersteinEDist_rpow` | Exact | Standard | `TauCeti.IsContinuityEquation`, `TauCeti.wassersteinEDist` |
| Static multi-marginal OT `C(μ₁, ..., μ_N)` | Eq. `(2)`, Sec. 1 | Definition | `mmotInfConvCost` | Exact | Standard | `TauCeti.Measure.IsMultiCoupling` |
| Pass–Shenfeld dynamical MMOT `PS(μ₁, ..., μ_N)` | Eq. `(3)`, Sec. 1 | Definition | `passShenfeldCost`, `IsTranslationInvariantCost` | Exact | Standard | `TauCeti.IsContinuityEquation` on `Fin N → E` |
| Infimal convolution cost `c(x₁, ..., x_N)` | Eq. `(4)`, Sec. 1 | Definition | `infConvCostReal`, `infConvCost` | Exact | Standard | `ℝ` and `ℝ≥0∞` infima over `z : E` |
| Wasserstein barycenter `WB(μ₁, ..., μ_N) = C(μ₁, ..., μ_N)` | Eq. `(5)`, Sec. 1 | Definition / Identity | `wassersteinBarycenterCost`, `wassersteinBarycenterCost_eq_mmotInfConvCost` | Exact | Standard | Proved via `TauCeti.iInf_sum_mul_wassersteinEDist_rpow_eq` |
| Existence & quadratic uniqueness of barycenters | Sec. 1, lines 66–70 | Proposition | `exists_wassersteinBarycenter`, `existsUnique_wassersteinBarycenter_sq` | Exact | Standard | `TauCeti.WassersteinSpace.exists_isFrechetBarycenter_sum_smul_dirac`, `TauCeti.existsUnique_isMinOn_sum_mul_wassersteinEDist_sq_of_absolutelyContinuous` |
| Dynamical MMOT `DC(μ₁, ..., μ_N)` | Eq. `(6)`, Sec. 1 | Definition | `dynamicalMMOTCost` | Exact | Standard | Coupled initial slice `ρ i 0 = ρ j 0` |
| Static–dynamical equivalence `C = DC` | Theorem 2.1, Sec. 2 | Theorem | `mmotInfConvCost_eq_dynamicalMMOTCost` | Exact | Standard | Unconditional for `1 ≤ p < ∞` |
| Displacement interpolation minimizers `(ρ̄^i, v̄^i)` | Sec. 2, lines 125–135 | Construction / Theorem | `displacementInterp`, `displacementMeasureCurve`, `exists_minimizer_dynamicalMMOTCost` | Exact | Standard | Includes `v̄^i_0 = T^i - id` via `TauCeti.exists_isContinuityEquation_map_smul_add_smul_of_isOptimalCoupling` |
| `c_p`-transform & Kantorovich contact stationarity | Sec. 2, lines 136–168 | Definition / Lemma | `realCTransform`, `gradient_eq_neg_gradient_norm_rpow_of_mem_dualContactSet` | Exact | Standard | `TauCeti.IsDualCertificate` |
| Barycentric gradient equilibrium `∑ ∇ c_p(T^i(y) - y) = 0` | Lemma 2.2, Sec. 2 | Lemma | `sum_gradient_cost_transport_ae_eq_zero` | Exact | Standard | Unconditional first-variation proof on finite-dim inner product space `E` |
| Quadratic velocity & momentum equilibrium (`p = 2`) | Corollary 2.3, Sec. 2 | Corollary | `sum_initial_velocity_ae_eq_zero`, `sum_initial_momentum_ae_eq_zero`, `exists_minimizer_dynamicalMMOTCost_sq_initial_equilibrium` | Exact | Standard | DC-minimizer linked + `N = 3` AC witness `nonvacuity_velocityEquilibrium_three_marginals` |
| First-order optimality `∑ ∇ c_p(x_i - z̄) = 0` & uniqueness | Eq. `(9)`, Sec. 3 | Lemma | `isMinOn_sum_norm_rpow_iff_sum_gradient_eq_zero`, `unique_min_sum_norm_rpow` | Exact | Standard | Unconditional for `1 < p` |
| Diagonal `ω`-translation invariance & Hopf–Lax bound `C ≤ PS` | Sec. 3, lines 197–215 | Lemma / Theorem | `isTranslationInvariantCost_infConvCost_diagonal`, `mmotInfConvCost_le_passShenfeldCost`, `dynamicalMMOTCost_le_passShenfeldCost` | Exact | Standard | Unconditional via `TauCeti.hopfLax` & `Subsolution` |
| Equality `PS = DC` & construction of minimizers `(γ̄, V̄)` | Theorem 3.1, Sec. 3 | Theorem | `passShenfeldCost_le_dynamicalMMOTCost`, `passShenfeldCost_eq_dynamicalMMOTCost_and_attained`, `exists_minimizer_passShenfeldCost` | Exact | Standard | Unconditional with full admissibility and attainment |

## Verification

- Target: `lake build`
- Linter: `lake exe runLinter --no-build`
- Module system: `lake env .lake/build/bin/module-system 'Papers.arxiv_2512_12555'`
- Axioms: `lake env .lake/build/bin/axioms --module 'Papers.arxiv_2512_12555'`
