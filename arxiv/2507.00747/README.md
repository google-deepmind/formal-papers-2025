# SINDy on slow manifolds (`arXiv:2507.00747v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann,
*SINDy on slow manifolds* ([arXiv:2507.00747v1](https://arxiv.org/abs/2507.00747), submitted
2025-07-01, `math.DS`). All paper-specific declarations are isolated in
`namespace Papers.arxiv_2507_00747`.

## Formalization Notes

The notes below record the mathematical discrepancies encountered when formalizing the compiled source
`manuscript_arxiv.tex` (`arXiv:2507.00747v1`, 2025-07-01), together
with compiling Lean 4 counterexamples on genuine carriers and amended statements verified inside
`namespace Papers.arxiv_2507_00747` across `AutoencoderErratum`, `BeamPDE`, and `BeamErratum`.

---

### 1. Nonlinear Autoencoder Latent Dynamics Formula (`arXiv:2507.00747v1`, Section 2.1, Eq. (`autoencoder`), Line 118)

- **Source statement**: For a nonlinear encoder–decoder pair $\mathbf{z} = \mathcal{E}(\mathbf{q})$,
  $\mathbf{q} = \mathcal{D}(\mathbf{z})$ and full-state ODE $\dot{\mathbf{q}} =
  \tilde{\mathbf{F}}(\mathbf{q})$, Section 2.1 writes:
  $$\dot{\mathbf{z}} = \mathbf{F}(\mathbf{z}) = \mathcal{E}\bigl(\tilde{\mathbf{F}}(\mathcal{D}(\mathbf{z}))\bigr).$$
- **Note**: Differentiating $\mathbf{z}(t) = \mathcal{E}(\mathbf{q}(t))$ along a trajectory
  with $\dot{\mathbf{q}}(t) = \tilde{\mathbf{F}}(\mathbf{q}(t))$ and $\mathbf{q}(t) =
  \mathcal{D}(\mathbf{z}(t))$ yields the chain rule
  $$\dot{\mathbf{z}}(t) = \mathrm{D}\mathcal{E}\bigl(\mathcal{D}(\mathbf{z}(t))\bigr)\bigl[\tilde{\mathbf{F}}(\mathcal{D}(\mathbf{z}(t)))\bigr],$$
  which involves the Fréchet derivative $\mathrm{D}\mathcal{E}$ rather than evaluating the map
  $\mathcal{E}$ directly on $\tilde{\mathbf{F}}(\mathcal{D}(\mathbf{z}))$. The manuscript's
  expression holds when $\mathcal{E}$ is linear (for instance $\mathcal{E}(\mathbf{q}) =
  \mathbf{W}_z^{\mathsf{T}}\mathbf{q}$ in Eq. (`modal`), where $\mathrm{D}\mathcal{E} =
  \mathcal{E}$), but fails in general for nonlinear diffeomorphisms.
- **Counterexample (`Papers/arxiv-2507.00747/AutoencoderErratum.lean`)**:
  - `not_hasDerivAt_autoencoder_naive` and `exists_autoencoder_diffeo_not_hasDerivAt_naive`
    construct the origin-preserving $C^\infty$ diffeomorphism $\mathcal{E}(q) = q + q^3$ on
    $\mathbb{R}^1$ with smooth inverse $\mathcal{D}$, constant full-state velocity field
    $\tilde{F}(q) = 1$, and exact trajectory $q(t) = 1 + t$. At $t = 0$, $q(0) = 1$ and
    $z(0) = \mathcal{E}(1) = 2$, so the true latent time derivative is
    $\dot{z}(0) = \mathcal{E}'(1)\cdot 1 = 4$, whereas $\mathcal{E}(\tilde{F}(\mathcal{D}(2))) =
    \mathcal{E}(1) = 2 \ne 4$.
- **Amended statement (`Papers/arxiv-2507.00747/AutoencoderErratum.lean`)**:
  - `hasDerivAt_autoencoder_repaired` proves, for arbitrary real normed spaces $E_q$ and $E_z$,
    `HasDerivAt (E ∘ q) (dE (Ftilde (D (E (q t))))) t` under `HasFDerivAt E dE (q t)`,
    `D (E (q t)) = q t`, and `HasDerivAt q (Ftilde (q t)) t`, and recovers the paper's formula for
    continuous linear encoders in `hasDerivAt_autoencoder_linear`.

---

### 2. Beam PDE Non-Dimensionalization and Trailing `= 0` (`arXiv:2507.00747v1`, Section 4.2, Eqs. (`eq:beam`)–(`eq:beam_nd`), Lines 350–360)

- **Source statement**: Starting from the dimensional clamped beam PDE on $[0, L]$ (`eq:beam`),
  $$\rho A \frac{\partial^2 w}{\partial t^2} + C \frac{\partial w}{\partial t}
    + EI \frac{\partial^4 w}{\partial x^4}
    + \left(N - \frac{EA}{2L} \int_0^L \left(\frac{\partial w}{\partial x}\right)^2 dx\right)
      \frac{\partial^2 w}{\partial x^2} = 0,$$
  lines 352–360 state that non-dimensionalizing with length scale `$/2L$` (`L/2`) and time scale
  $T_0 = L^2\sqrt{\rho A / (EI)}$ produces the first-order system on $[-1, 1]$:
  $$\frac{\partial w}{\partial t} = v, \qquad
    \frac{\partial v}{\partial t} = -c_1 v - \frac{\partial^4 w}{\partial x^4}
    - \left(c_2 - c_3 \int_{-1}^1 \left(\frac{\partial w}{\partial x}\right)^2 dx\right)
      \frac{\partial^2 w}{\partial x^2} = 0,$$
  with $c_1 = C L^2 / \sqrt{\rho A E I}$, $c_2 = N L^2 / (EI)$, and $c_3 = A L^2 / (4I)$.
- **Note**:
  1. **Trailing `= 0`**: The right-hand equality `= 0` at the end of (`eq:beam_nd`) (likely
     retained from (`eq:beam`)) forces $\partial_\tau v = 0$, excluding all non-stationary
     trajectories with nonzero acceleration.
  2. **Spatial/temporal scaling mismatch**: Affine mapping of $[0, L]$ onto $[-1, 1]$ via
     $\xi = 2x/L - 1$ (length scale $L/2$) scales spatial derivatives by $2/L$, so $\partial_x^4 =
     (16/L^4)\,\partial_\xi^4$. Using the stated time scale $T_0 = L^2\sqrt{\rho A / (EI)}$
     therefore gives a fourth-derivative coefficient of $\alpha_4 = 16$ (and axial-load factor
     $4 c_2$) rather than $1$ and $c_2$. Conversely, using the half-length time scale
     $T_0' = (L/2)^2\sqrt{\rho A / (EI)} = (L^2/4)\sqrt{\rho A / (EI)}$ normalizes $\alpha_4 = 1$
     while introducing a factor of $1/4$ in $c_1' = C L^2 / (4\sqrt{\rho A E I})$ and
     $c_2' = N L^2 / (4EI)$ (with $c_3' = A W_0^2 / (4I)$ for deflection scale $W_0$); the
     paper's formulas $c_1, c_2, c_3$ match a symmetric beam of total length $2L$ on $[-L, L]$
     scaled by half-length $L$ and time $T_0 = L^2\sqrt{\rho A / (EI)}$.
- **Counterexamples (`Papers/arxiv-2507.00747/BeamErratum.lean`)**:
  - `not_beamSolvesPaperND_beamBuckled` and `not_beamSolvesRepairedND_paperParams_beamBuckled`:
    take physical parameters $L = 2, \rho = 1, A = 1, E = 1, I = 1, C \ge 0, N = 2\pi^2$ and the
    exact smooth clamped stationary buckled solution $w(x, t) = 2(1 - \cos(\pi x))$ on $[0, 2]$.
    Under the stated rescaling $w_{\mathrm{nd}}(\xi, \tau) = w(\xi + 1, 4\tau) / W_0$, the PDE
    fails at $\xi = 0$ for every deflection scale $W_0 \ge 1$ (explicitly evaluated to
    $6\pi^4 \ne 0$ at $W_0 = 1$ and $W_0 = 2$), even after dropping the trailing `= 0`.
  - `not_beamSolvesPaperND_beamGrowthProfile`: exhibits an exact smooth time-dependent clamped
    eigenmode solution of the repaired linear dimensionless beam PDE whose acceleration
    $\partial_\tau v$ is $8\pi^4 \ne 0$ at $\tau = 0$, violating the trailing `= 0`.
- **Amended statements (`Papers/arxiv-2507.00747/BeamPDE.lean`)**:
  - `beamSolvesRepairedND_iff_beamSolvesDim` establishes an exact `↔` equivalence between the
    dimensional beam PDE on $[0, L]$ and the repaired dimensionless PDE on $[-1, 1]$ under
    $x = \frac{L}{2}(\xi + 1)$, $t = T_0' \tau$ ($T_0' = \frac{L^2}{4}\sqrt{\rho A/(EI)}$), and
    $w = W_0 w_{\mathrm{nd}}$ with $\alpha_4 = 1$, $c_1' = \frac{C L^2}{4\sqrt{\rho A E I}}$,
    $c_2' = \frac{N L^2}{4EI}$, and $c_3' = \frac{A W_0^2}{4I}$.
  - `beamSolvesRepairedND_iff_beamSolvesDimSymm` establishes an exact `↔` equivalence recovering
    $c_1, c_2, c_3$ verbatim for a symmetric beam of total length $2L$ on $[-L, L]$ under
    $x = L\xi$, $t = T_0 \tau$, and $W_0 = L$.
  - `beamSolvesRepairedND_paperTimeScale_iff_beamSolvesDim` establishes the exact `↔`
    $[0, L] \leftrightarrow [-1, 1]$ scaling equivalence with $T_0 = L^2\sqrt{\rho A/(EI)}$ and
    $W_0 = L/2$ ($\alpha_4 = 16$, $c_1' = c_1$, $c_2' = 4 c_2$, $c_3' = 4 c_3$).

## Source & Attribution

- **Title**: SINDy on slow manifolds
- **Authors**: Diemen Delgado-Cano, Erick Kracht, Urban Fasel, Benjamin Herrmann
- **Copyright**: Copyright © 2025 Diemen Delgado-Cano, Erick Kracht, Urban Fasel, Benjamin Herrmann
  (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2507.00747](https://arxiv.org/abs/2507.00747) (`arXiv:2507.00747v1`, 2025-07-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legalcode: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without
  warranties, as stated in Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2507.00747.lean`,
  `Papers/arxiv-2507.00747/*.lean`, and `README.md`) is an AI-generated adaptation in
  which the mathematical definitions, statements, and proofs of the source preprint have been
  translated and verified in Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

All formalized statements and proofs in this directory are verified in Lean 4 (`v4.36.0`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s,
zero custom axioms, and zero unproved hypotheses.

- **Formally proved in Lean**:
  - Nonlinear encoder–decoder trajectory derivative rule on real normed spaces (with chain-rule
    correction) and linear Petrov–Galerkin / Galerkin trajectory projection and lifting.
  - Slow–fast biorthogonal subspace splitting, oblique projector decomposition, amplitude-splitting
    bridge, and necessity/sufficiency of the slow-manifold tangency condition.
  - Dense polynomial library counting formulas and vector-space dimensions (both bias-included and
    bias-free), Algorithm 1 manifold-informed substitution library, exact representation of
    restricted polynomial slow dynamics, degree bound $d_x = d_z d_y$, upper bound
    $\bar{\ell}_x \le \ell_x$, universal lower bound
    $\bar{\ell}_x \ge \ell(n_x, d_z) + d_z - \lfloor d_z / d_y \rfloor$ with general-$d_y$
    sharpness, and column-submatrix condition-number monotonicity
    $\kappa_2(\bar{\Theta}_x) \le \kappa_2(\Theta_x)$.
  - Snapshot design and target matrices, global minimizer existence for $\ell_0$-regularized
    Frobenius SINDy regressions ($\lambda \ge 0$), polynomial linear dependence, exact rank
    deficiency, and quantitative condition-number lower bounds for manifold-agnostic libraries.
  - The 2D pedagogical slow–fast system (`eq. (19)`), uniqueness of the 4th-order Taylor expansion
    $h_4(x) = x^2/3 + 2x^4/45$ for any $C^4$ invariant graph tangent at the origin, exact
    sixth-order tangency defect, exact 8-term manifold-informed library (omitting $x^7$),
    $O(\delta^{-4})$ ill-conditioning on $[-\delta, \delta]$, and 9-point Vandermonde joint
    non-vacuity.
  - The clamped Euler–Bernoulli / von Kármán beam PDE, exact affine non-dimensionalization
    equivalences, and cubic semi-discretization degree bound ($d_z = 3$); 2D incompressible
    Navier–Stokes PDE on canonical `PaperLib.Analysis.PDE.IncompressibleFluid` carriers,
    Reynolds number scale invariance, and quadratic divergence-free Galerkin reduction ($d_z = 2$);
    Table 1 combinatorial counts and universal size/conditioning bounds; weighted $\mathrm{NMTE}$
    properties; and fast-mode truncation identities.
- **Empirical numerical experiments outside formal scope**:
  The numerical ODE/PDE integrations, PySINDy STLS fits, and floating-point condition-number /
  error tables in Sections 4–5 (computed externally via SciPy, MATLAB, Nek5000/nekStab, and PySINDy)
  are empirical computations rather than formal theorems and are not executed inside Lean.

## Section-to-Module Mapping

All declarations in `Papers.arxiv_2507_00747.*` live inside `namespace Papers.arxiv_2507_00747`.

| Source Section / Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1 (`autoencoder`) | `Papers.arxiv_2507_00747.AutoencoderErratum` | `hasDerivAt_autoencoder_repaired`, `hasDerivAt_autoencoder_linear`, `not_hasDerivAt_autoencoder_naive` |
| §2.1, §2.2, §3.1 (`sys_full`, `modal`, `modal_slowfast`, `modal_slowfast_conditions`, `modal_slowfast_split`) | `Papers.arxiv_2507_00747.LatentReduction` | `petrovGalerkinDynamics`, `IsSlowFastBiorthogonal`, `obliqueProj_fromCols_eq_add`, `hasDerivAt_split_of_fullState` |
| §2.2 (`sys_slowfast`, `manifold`, `sys_on_manifold`, `tangency`) | `Papers.arxiv_2507_00747.SlowManifoldTangency` | `slowManifoldTangencyDefect`, `tangency_of_hasDerivAt_graph`, `hasDerivAt_graph_of_tangency`, `witness_fin3_curved_slow_manifold` |
| §2.1, §3.3 (`eq:dense_library_size`) | `Papers.arxiv_2507_00747.PolynomialDictionary` | `denseLibrarySize`, `denseMonomialExponents`, `card_denseMonomialExponents_eq_finrank`, `card_denseMonomialExponentsNoBias_eq_finrank` |
| §3.3–3.5 (`alg`, `eq:bound`) | `Papers.arxiv_2507_00747.ManifoldLibrary` | `substSlowFast`, `manifoldInformedLibrary`, `restrictedDynamics_degree_le`, `card_manifoldInformedLibrary_le`, `le_card_manifoldInformedLibrary`, `sharpness_manifoldInformedLibrary_monomial_fin_one` |
| §2.1, §3.3, §3.4 (`ansatz_z`, `data_z`, `sindy_opt`, `ansatz_y`, `data_y`, `eq:cost_manifold`, `ansatz_x`, `data_x`) | `Papers.arxiv_2507_00747.SnapshotRegression` | `manifoldAgnosticMatrix`, `manifoldAwareMatrix`, `manifoldInformedMatrix`, `manifoldInformed_exact_representation`, `exists_manifoldInformed_sindyMinimizer` |
| §3.2, §3.4–3.5 (ill-conditioning & conditioning preservation) | `Papers.arxiv_2507_00747.ManifoldConditioning` | `not_linearIndependent_eval_denseMonomialExponents`, `manifoldAgnosticMatrix_rank_deficient_on_manifold`, `manifoldAgnosticMatrix_cond_lower_bound_of_manifold_error`, `l2CondNumberRect_manifoldInformedMatrix_le` |
| §3.2, §3.4–3.5, §4.1, §5.1, Appendix A.1 (`eq:toy_system`, `eq:toy_system DAE`, `app1`) | `Papers.arxiv_2507_00747.PedagogicalSystem` | `toyManifold_iteratedDeriv_unique_Ioo`, `slowManifoldTangencyDefect_toyManifoldFun`, `manifoldInformedLibrary_toyManifoldPoly_eq` |
| §3.2, §4.1, §5.1 (relative error & conditioning) | `Papers.arxiv_2507_00747.PedagogicalConditioning` | `relCoeffError`, `toyAgnosticQuartic_cond_lower_bound`, `toySystem_joint_nonvacuity_witness` |
| §4.2 (`eq:beam`, `eq:beam_nd`) | `Papers.arxiv_2507_00747.BeamPDE`, `Papers.arxiv_2507_00747.BeamErratum` | `EulerBernoulliBeam`, `BeamSolvesDim`, `BeamSolvesRepairedND`, `beamSolvesRepairedND_iff_beamSolvesDim`, `not_beamSolvesPaperND_beamBuckled` |
| §4.2, §4.3 (`eq:beam_nd`, `eq:N-S`) | `Papers.arxiv_2507_00747.PhysicalPDEModels` | `beamGalerkinPoly_totalDegree_le`, `beam_galerkin_nz1_witness`, `IsDimensionalNavierStokesOn`, `nsGalerkinPoly_totalDegree_le`, `navierStokes_galerkin_nz2_witness` |
| §5.2, Table 1, Appendix A.2 (`tab:conditions and sizes`, `eq:NTME`) | `Papers.arxiv_2507_00747.TableAndNMTE` | `beam_table1_library_bounds`, `airfoil_table1_library_bounds`, `nmte`, `nmte_fastModeTruncation_pos` |
| Umbrella re-export | `Papers.arxiv_2507_00747` | Re-exports all paper modules and `PaperLib.NumericalAnalysis.LinearAlgebra.RectangularConditioning` |
| Reusable conditioning & $\ell_0$ least-squares theory | `PaperLib.NumericalAnalysis.LinearAlgebra.RectangularConditioning` | `Matrix.l2CondNumberRect`, `Matrix.l2CondNumberRect_submatrix_cols_le`, `Matrix.l0FrobeniusObjective`, `Matrix.exists_isMin_l0FrobeniusObjective` |
