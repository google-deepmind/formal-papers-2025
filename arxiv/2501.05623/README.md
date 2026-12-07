# A Quadratically-Constrained Convex Approximation for the AC Optimal Power Flow

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, difference-of-convex reformulations, convex
approximations, conic and linear benchmarks, projection metrics, and transmission/distribution
case studies from Gonzalo E. Constante-Flores and Can Li, *A Quadratically-Constrained Convex
Approximation for the AC Optimal Power Flow* (`arXiv:2501.05623v2`).

## Source & Attribution

- **Title**: *A Quadratically-Constrained Convex Approximation for the AC Optimal Power Flow*
- **Author(s)**: Gonzalo E. Constante-Flores, Can Li
- **Copyright**: Copyright © 2025–2026 Gonzalo E. Constante-Flores, Can Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.05623 (`arXiv:2501.05623v2`); arXiv math.OC (2025; v2 updated 2026-01-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture
hypotheses. Empirical solver runtimes, 100-sample random demand sweeps on `PGLib-OPF` instances
up to 30,000 buses, and numerical correlation/ECDF plots reported in Section III.C–D, Tables I–III,
and Figures 2–4 lie outside formal theorem scope.

## Section-to-Module Mapping

- **Nomenclature & Section II.A — Lifted Rectangular AC-OPF Formulation (`eq:1a`–`eq:1n`)**:
  - `Papers/arxiv-2501.05623/PowerFlowCore.lean`: network constants (`PowerGrid`), lifted decision
    vector (`ACState`) with topological vector space structure, nodal active/reactive balance,
    branch $\pi$-model power flow equations, Lorentz thermal bounds, box bounds, and quadratic
    voltage lifting predicates.
  - `Papers/arxiv-2501.05623/PowerFlow.lean`: convexity and closedness of the linear-conic
    operational core, complex $\pi$-equivalent Ohm's law, Jabr polar-lifting equivalence, branch
    active-loss nonnegativity, voltage sign-reversal nonconvexity, unconditional compactness of
    `acFeasibleSet`, global AC-OPF attainment, and concrete two-bus AC feasibility witness.
- **Section II.B & II.C — Difference-of-Convex Reformulation, QCAC Convexification & Figure 1
  (`eq:identity`, `eq:3`, `eq:qcac`, `fig:approximations`)**:
  - `Papers/arxiv-2501.05623/QCACCore.lean`: bilinear polarization identity, Fréchet
    concave-convex procedure (CCP) inner-approximation calculus, exact six-inequality DC
    reformulation (`dcFeasibleSet = acFeasibleSet`), and slack-augmented QCAC constraints and
    objective.
  - `Papers/arxiv-2501.05623/QCACApproximation.lean`: joint convexity and closedness of the QCAC
    feasible region, zero-slack inner approximation and upper-bound guarantees, base-point
    exactness, minimal nonnegative slack lifting, Weierstrass global minimizer attainment for
    zero-slack QCAC (`exists_isZeroSlackQCACOptimal_of_nonempty`) and penalized QCAC with
    $\rho > 0$ (`exists_isQCACOptimal_of_nonempty`), concrete two-bus witnesses proving that
    slack-penalized QCAC provides neither an upper nor a lower bound on the AC-OPF optimal cost,
    and penalty parameter monotonicity in $\rho$ with unconditional optimal-pair existence
    (`exists_isQCACOptimal_monotone_of_nonempty`).
  - `Papers/arxiv-2501.05623/QCACGeometry.lean`: bus- and branch-local structural sparsity
    preservation (`isQCACVoltageApprox_iff_local`) and Figure 1 tightness characterizations
    ($x \ge 0$ for DC convexification vs. $x = 1$ for first-order Taylor linearization).
- **Section III.A & III.B — Taylor Linearization, SOC Relaxation & Evaluation Metrics (`eq:proj`)**:
  - `Papers/arxiv-2501.05623/DispatchMetrics.lean`: first-order Taylor series (`TS`) linearization
    of the voltage lifting equations and polarization curvature cancellation, Jabr's rotated
    second-order cone (`SOC`) relaxation with outer-relaxation, infeasibility, lower-bound,
    tightness global-optimality certificates, and unconditional Weierstrass global attainment
    (`exists_isSOCOptimal_of_nonempty`), unconditional existence of Euclidean active-dispatch
    projections onto `acFeasibleSet`, and exact properties of percentage optimality gap and
    root-mean-square distance to feasibility.
  - `Papers/arxiv-2501.05623/DispatchMetricsWitnesses.lean`: concrete two-bus witnesses for TS
    non-inner approximation, strict SOC relaxation interior membership, SOC and AC global
    attainment, and strictly positive distance to feasibility.
- **Section IV.A — Optimal Reactive Power Flow with Discrete Controllers (`eq:orpd`)**:
  - `Papers/arxiv-2501.05623/ORPFCore.lean`: unified two-sided `SOC ≤ AC ≤ zero-slack QCAC`
    objective sandwich with unconditional Weierstrass attainment and explicit `incompACOpt`
    tightness witness, discrete-shunt ORPF formulation (`ORPFGrid`, `ORPFState`), compactness,
    continuous-relaxation lower bound, and baseline AC-OPF cost-savings embedding.
  - `Papers/arxiv-2501.05623/ORPFControllers.lean`: exact Williams–McCormick binary-continuous
    linearization of bounded shunt susceptance products, joint convexity of fixed-step fibers and
    `[0, 1]` relaxations for `QCAC-ORPF` and `SOC-ORPF`, exact equivalence of Step 3 fixed-step
    restriction with AC-OPF, and a concrete two-bus strict cost-savings witness.
- **Section IV.B — PV Hosting Capacity Problem (`eq:pvhc`, `eq:pvhc_qcac`, `fig:pv_frontier`)**:
  - `Papers/arxiv-2501.05623/PVHostingCapacityCore.lean`: nonconvex PV hosting capacity
    formulation (`PVHCGrid`, `PVHCState`), operational core convexity, sign-reversal nonconvexity,
    compactness, and global attainment of maximum PV hosting capacity.
  - `Papers/arxiv-2501.05623/PVHostingCapacity.lean`: QCAC-approximated and SOC-relaxed PV hosting
    capacity models, flat-voltage `(1, 0)` closed-form specialization, antitonicity of total slack
    and hosted PV capacity along the penalty parameter $\rho$, and a concrete two-bus radial
    distribution feeder witness proving strict `SOC` overestimation of PV hosting capacity over
    exact AC-OPF and flat-voltage QCAC.
- **Umbrella**:
  - `Papers/arxiv-2501.05623.lean`: re-exports all eleven modules above.

## Formalization Notes

None.
