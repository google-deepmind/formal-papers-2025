# $L^p$ Error Estimates for Numerical Approximation of Convex Hamilton–Jacobi Equations (`arXiv:2512.24051v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Alessio Basti and Fabio Camilli,
*"$L^p$ error estimates for numerical approximation of convex Hamilton–Jacobi equations"*
(`arXiv:2512.24051v2`, `Basti_Camilli_accepted.tex`), exported through `Papers/arxiv-2512.24051.lean`
in `namespace Papers.arxiv_2512_24051`.

## Formalization Notes

The notes below record minor statement clarifications and sharpness counterexamples identified during
the Lean 4 formalization of Alessio Basti and Fabio Camilli, *"$L^p$ error estimates for numerical
approximation of convex Hamilton–Jacobi equations"* (`arXiv:2512.24051v2`, *Numerische Mathematik*,
DOI `https://doi.org/10.1007/s00211-026-01569-9`), referencing `Basti_Camilli_accepted.tex`.

None of these points affect any of the paper's main convergence theorems or corollaries
(Proposition 2.2, Theorem 2.3, Remark 2.4, Theorem 2.6, Corollary 2.7, Proposition 2.8,
Remark 2.9, Corollary 2.10, Theorem 3.2, Theorem 3.5, Corollary 3.6, Proposition 3.7, and
Corollary 3.8), all of which are proved in Lean under the exact hypotheses stated in
`Basti_Camilli_accepted.tex`. Machine-checked 1D counterexamples demonstrating sharpness of the
hypotheses are provided in `Papers/arxiv-2512.24051/Errata.lean`.

---

### 1. Semiconcavity Normalization Factor and Continuity (Section 1.1, Definition 1.1 and Lemma 1.2)

- **Source passage**: Section 1.1, Definition 1.1 and Lemma 1.2 (`Basti_Camilli_accepted.tex`).
- **Observation**:
  1. Definition 1.1 defines periodic semiconcavity with constant $C_{\mathrm{conc}}$ by
     $$u(\lambda x_1 + (1 - \lambda) x_2) - \lambda u(x_1) - (1 - \lambda) u(x_2) \ge
       -\lambda (1 - \lambda) C_{\mathrm{conc}} |x_1 - x_2|^2$$
     (omitting the standard $\frac{1}{2}$ factor), whereas items `(ii)` and `(iii)` of Lemma 1.2
     write $u(x + h) + u(x - h) - 2 u(x) \le C_{\mathrm{conc}} |h|^2$ and
     $D^2 u \le C_{\mathrm{conc}} I_d$ with the same constant. Setting $\lambda = \frac{1}{2}$,
     $x_1 = x + h$, $x_2 = x - h$ in Definition 1.1 gives
     $u(x + h) + u(x - h) - 2 u(x) \le 2 C_{\mathrm{conc}} |h|^2$, so the sharp second-difference
     and distributional Hessian constant matching Definition 1.1 is $2 C_{\mathrm{conc}}$.
     (Likewise, in Proposition 2.2(iii), an initial datum $g$ with Definition 1.1 constant $C_g$
     satisfies symmetric second-difference semiconcavity with constant $2 C_g$, and the scheme
     preserves both.)
  2. For a discontinuous $\mathbb{Q}$-linear $\mathbb{Z}^d$-periodic function $u$, the symmetric
     midpoint inequality `(ii)` holds with constant $0$ ($u(x + h) + u(x - h) - 2 u(x) = 0$), while
     the real-weight interpolation inequality `(i)` fails for every constant $C \in \mathbb{R}$, so
     `(ii) ⇒ (i)` requires continuity (or measurability) of $u$.
- **Lean counterexamples**:
  - `Papers.arxiv_2512_24051.equivdefsemicon_factor_two_counterexample` (and
    `Papers.arxiv_2512_24051.not_distributionalHessian_half_periodicCosWitness`): for
    $u(x) = \cos(2\pi x_0) / (4\pi^2)$ on $\mathbb{R}$, `IsPeriodicSemiconcave (1 / 2) u` and
    `Dynamics.IsPeriodicSemiConcaveDiff 1 u` hold, whereas symmetric second-difference and
    distributional Hessian bounds fail for every constant $C < 1$ (in particular $C = 1 / 2$).
  - `Papers.arxiv_2512_24051.equivdefsemicon_continuity_counterexample`: constructs a
    $\mathbb{Z}^1$-periodic $\mathbb{Q}$-linear Hamel function satisfying
    `Dynamics.IsPeriodicSemiConcaveDiff 0` that fails `IsPeriodicSemiconcave C` for all
    $C \in \mathbb{R}$.
- **Formalized statement**: `Papers.arxiv_2512_24051.equivdefsemicon` proves the equivalence
  between `IsPeriodicSemiconcave C u` and the symmetric second-difference, distributional, and
  Alexandrov second-order bounds with constant `2 * C` for continuous $\mathbb{Z}^d$-periodic $u$.

---

### 2. Optimal-Control Regularity in Lemma 3.3(iii)–(iv) (Section 3.1)

- **Source passage**: Section 3.1, Lemma 3.3 (`Basti_Camilli_accepted.tex`, citing `[csl, Lemma 3.3]`),
  under `(H1)`–`(H2)`, `(G1)`, and `(V1)` (where `(V1)` assumes $V: \mathbb{T}^d \to \mathbb{R}$ is
  Lipschitz continuous and semiconcave).
- **Observations**:
  1. **Differentiability of $V$ at $x$ in `(iii)` backward `(⇐)`**:
     Even when $H_0$ is smooth and strictly convex and $V$ is semiconcave under `(V1)`,
     uniqueness of the optimal control at $(x, n)$ implies differentiability of
     $u_n^{\Delta t}(y) - \Delta t V(y)$ at $y = x$, so deducing differentiability of $u_n^{\Delta t}$
     at $x$ requires $V$ to be differentiable at $x$ (which holds almost everywhere by Rademacher's
     theorem; whereas the forward direction `(⇒)` deduces differentiability of $V$ at $x$ from
     differentiability of $u_n^{\Delta t}$ at $x$).
  2. **Strict convexity of $H_0$ in `(iii)` and `(iv)`**:
     The optimality relations in Lemma 3.3(iii)–(iv) evaluate $D_\alpha L(\alpha_k)$; under
     `(H1)`–`(H2)` without strict convexity of $H_0$ (for instance when $H_0$ is $C^2$, convex,
     coercive, and flat on the unit ball), the Legendre transform $L = H_0^*$ has a corner at $0$
     and is not differentiable at the unique optimal control $\alpha_0 = 0$.
  3. **Necessity of semiconcavity in `(V1)`**:
     `Errata.lean` also includes machine-checked counterexamples
     (`lemma_prop_semilag_iii_counterexample` and
     `lemma_optimal_control_ii_and_iv_without_semiconcave_counterexample`) showing that the
     semiconcavity hypothesis on $V$ in `(V1)` is necessary for Lemma 3.1(iii) and Lemma 3.3(ii),(iv).
- **Lean counterexamples**:
  - `Papers.arxiv_2512_24051.lemma_optimal_control_iii_backward_without_diff_V_counterexample`:
    exhibits smooth strictly convex $H_0$, $g = 0$, and semiconcave potential
    $V(y) = |\mathrm{fract}(y_0) - \frac{1}{2}|^2$ (`IsSemiconcavePotential 1 2`) for which
    $\mathcal{A}^{\Delta t, *}(0, 0) = \{0\}$ is a singleton yet $u_0^{\Delta t}$ is not
    differentiable at $0$.
  - `Papers.arxiv_2512_24051.lemma_optimal_control_without_strictConvex_counterexample`:
    exhibits a $C^2$ convex coercive Hamiltonian $H_0(p) = \max(p_0 - 1, 0)^4 + \max(-p_0 - 1, 0)^4$
    with $V = 0, g = 0$ for which $u_0^{\Delta t} = 0$ is smooth and $\alpha = 0$ is the unique
    optimal control, yet `lagrangianOf H₀` is not differentiable at $0$.
- **Formalized statements**: `Papers.arxiv_2512_24051.lemma_optimal_control_i` proves part `(i)`
  under `(H1)`–`(H2)`, `(V1)`, `(G1)`; `Papers.arxiv_2512_24051.lemma_optimal_control_ii`,
  `Papers.arxiv_2512_24051.lemma_optimal_control_iii_forward`,
  `Papers.arxiv_2512_24051.lemma_optimal_control_iii_backward`,
  `Papers.arxiv_2512_24051.lemma_optimal_control_iii_iff`,
  `Papers.arxiv_2512_24051.ae_unique_slOptControl`,
  `Papers.arxiv_2512_24051.lemma_optimal_control_iv`,
  `Papers.arxiv_2512_24051.rem_optimal_control_3`, and
  `Papers.arxiv_2512_24051.lemma_optimal_control` prove parts `(ii)`–`(iv)` and Remark 3.4 under
  `StrictConvexOn ℝ Set.univ H₀` and `IsSemiconcavePotential Kv Cv V` (with `DifferentiableAt ℝ V x`
  for `(iii)` backward). Joint inhabitation of all standing and strengthened hypotheses in dimension
  $d = 1$ is verified in
  `Papers.arxiv_2512_24051.repaired_semilag_hypotheses_jointly_inhabited_fin1`.

---

### 3. Proof Note on Theorem 3.5 (Section 3.1)

- **Source passage**: Proof of Theorem 3.5 (`Basti_Camilli_accepted.tex`).
- **Observation**: The paper's proof of Theorem 3.5 invokes Lemma 3.3(iii)–(iv) (which rely on
  strict convexity of $H_0$ for differentiability of $L = H_0^*$) and applies translation invariance
  to the state-dependent map $x \mapsto x - \tau \Delta t \alpha_n(x, n)$. In the Lean formalization,
  Theorem 3.5 (and hence Corollary 3.6, Proposition 3.7, and Corollary 3.8) is proved
  unconditionally under `(H1)`–`(H2)`, `(V1)`, and `(G1)` — and in fact even for merely Lipschitz
  `V` and coercive convex `H₀` — via the sharp $O(\Delta t)$ discrete-to-continuous convex Bolza
  comparison (`Papers.arxiv_2512_24051.abs_slValue_sub_bolzaValue_le`), formalized in
  `Papers.arxiv_2512_24051.thm_stima_L1_semilag`, together with the forward conservative
  transport-adjoint duality inequality
  `Papers.arxiv_2512_24051.slTimeInterp_forwardTransportDuality_l1_le`.

## Source & Attribution

- **Title**: *$L^p$ error estimates for numerical approximation of convex Hamilton–Jacobi equations*
- **Author(s)**: Alessio Basti, Fabio Camilli
- **Copyright**: Copyright © 2026 Alessio Basti, Fabio Camilli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.24051 (`arXiv:2512.24051v2`); DOI: https://doi.org/10.1007/s00211-026-01569-9; Numerische Mathematik
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source manuscript. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks of
`Basti_Camilli_accepted.tex` (`arXiv:2512.24051v2`), including the Appendix proof of Proposition 2.2
and all cited viscosity comparison, Hopf–Lax, Legendre–Fenchel, parabolic transport-adjoint, and
multilinear grid interpolation ingredients, are proved from first principles under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom `axiom`
declarations, and zero `megatheorem` assumptions.

## Module Architecture

### Reusable Horizon Infrastructure (`PaperLib/Analysis/PDE/PeriodicHamiltonJacobi/`)

- `TorusSemiconcave.lean`: $\mathbb{Z}^d$-lattice periodicity, measure-preserving bridge between
  `UnitAddTorus (Fin d)` and `fundamentalCube d`, interpolation and symmetric second-difference
  semiconcavity, periodic bump mollification, $BV$ partial-derivative bounds, and $O(h)$ $L^1$
  finite-difference gradient bounds.
- `HopfLaxTorus.lean`: convex coercive Legendre–Fenchel duality, evolutionary `hopfLaxConvex`
  semigroup, and periodic Crandall–Lions comparison and uniqueness for Hamilton–Jacobi viscosity
  solutions.
- `PeriodicParabolic.lean`: classical periodic backward and forward parabolic transport-adjoint
  solvers via Schauder estimates, $L^\infty$ maximum principles, and $L^2$ gradient dissipation
  identities.

### Paper Formalization (`Papers/arxiv-2512.24051/`)

- `Semiconcavity.lean`: standing assumptions `(H1)`–`(H2)` (`IsPaperHamiltonian`), `(G1)`
  (`IsPaperInitialDatum`), `(V1)` (`IsSemiconcavePotential`, and Lipschitz `IsPaperPotential`),
  joint non-vacuity witness `standingAssumptions_jointly_inhabited_fin1`, Definition 1.1, Lemma 1.2
  (`equivdefsemicon`), Lemma 1.3 (`bound_hessian`), $L^1$–$L^\infty$ interpolation, and
  `IsForwardHJViscositySolution`.
- `FiniteDifference.lean`: coordinate difference vectors `fwdDiffVec` / `bwdDiffVec`, semi-discrete
  finite-difference scheme `fdScheme`, numerical Hamiltonian hypotheses `(F1)`–`(F3)`
  (`IsNumericalHamiltonian`, `IsMonotoneFDScheme`), Remark 2.1 CFL equivalence
  (`rem_monotonicity_cfl`, `rem_monotonicity_cflBound`), and Lax–Friedrichs / 1D separable
  examples.
- `FiniteDifferenceStability.lean`: Proposition 2.2 (`prop_properties_scheme`, including the full
  Appendix proof of discrete Lipschitz, $L^\infty$, and semiconcavity preservation) and Lemma 2.5
  (`lemma_finite_difference`).
- `FiniteDifferenceLinfty.lean`: Theorem 2.3 (`thm_Linfty_estimate`, `thm_Linfty_estimate_eLpNorm`)
  and convexity-free Remark 2.4 (`thm_Linfty_estimate_monotone`) via periodic Crandall–Lions
  variable doubling.
- `Mollification.lean`: smooth radial Hamiltonian mollification `mollifyHamiltonian`, regularized
  sign `smoothSign`, and space-time convolution mollification `spaceTimeMollify`.
- `LinearizedDrift.lean`: linearized Hamilton–Jacobi drift `linearizedDrift` and one-sided
  divergence upper bound `pointwiseDiv_linearizedDrift_le` (`transportDivConst`).
- `TransportDuality.lean`: regularized parabolic adjoint-method $L^1$ stability bounds
  `lipschitz_backwardTransportDuality_l1_le` and `lipschitz_forwardTransportDuality_l1_le`.
- `FiniteDifferenceAdjoint.lean`: piecewise time-linear interpolant `fdTimeInterp`, Theorem 2.6
  (`thm_stima_L1_finitediff`, `thm_stima_L1_finitediff_eLpNorm`), and Corollary 2.7
  (`cor_stima_Lp`).
- `FiniteDifferenceFullyDiscrete.lean`: Section 2.2 periodic grid and multilinear $\mathbb{Q}_1$
  interpolant `fullyDiscreteFD`, Proposition 2.8 (`prop_stima_semi_fully`), Remark 2.9
  (`rem_fully_fd_Linfty`), and Corollary 2.10 (`cor_stima_fully_fd_L1`, `cor_stima_fully_fd_Lp`,
  `cor_stima_fully_fd`).
- `SemiLagrangian.lean`: Section 3 dual Lagrangian `lagrangianOf`, backward separable viscosity
  solutions `IsBackwardSeparableHJSolution`, and continuous Bolza value function `bolzaValue`.
- `SemiLagrangianDiscrete.lean`: Section 3.1 discrete control problem `slValue`, Bellman scheme
  `slScheme`, Lemma 3.1 (`lemma_prop_semilag`), sharp $O(\Delta t)$ Bolza comparison
  `abs_slValue_sub_bolzaValue_le`, and Theorem 3.2 (`thm_stima_Linfty_semilag`).
- `SemiLagrangianControl.lean`: optimal control set `slOptControls`, Lemma 3.3
  (`lemma_optimal_control_i`, `lemma_optimal_control_ii`, `lemma_optimal_control_iii_iff`,
  `ae_unique_slOptControl`, `lemma_optimal_control_iv`, `lemma_optimal_control`), and Remark 3.4
  (`rem_optimal_control_3`).
- `SemiLagrangianAdjoint.lean`: nonlinear Bellman operator `slNonlinearOp`, time-linear interpolant
  `slTimeInterp`, forward conservative adjoint duality `slTimeInterp_forwardTransportDuality_l1_le`,
  Theorem 3.5 (`thm_stima_L1_semilag`, `thm_stima_L1_semilag_eLpNorm`), and Corollary 3.6
  (`cor_stima_Lp_semilag`).
- `SemiLagrangianFullyDiscrete.lean`: Section 3.2 fully discrete semi-Lagrangian scheme
  `gridSLStep` / `gridSLScheme` / `fullyDiscreteSL`, Proposition 3.7
  (`prop_stima_semi_fully_semilag`), and Corollary 3.8 (`cor_stima_fully_sl_L1`,
  `cor_stima_fully_sl_Lp`, `cor_stima_fully_sl`).
- `Errata.lean`: self-contained sharpness and necessity counterexamples for Section 1.1 and
  Section 3.1, together with joint non-vacuity witnesses.

## Source-to-Lean Correspondence Summary

| Source Item (`Basti_Camilli_accepted.tex`) | Lean Declaration(s) in `Papers.arxiv_2512_24051` |
| --- | --- |
| Standing assumptions `(H1)`–`(H2)`, `(G1)`, `(V1)` | `IsPaperHamiltonian`, `IsPaperInitialDatum`, `IsSemiconcavePotential`, `IsPaperPotential` |
| Sec. 1.1 Definition 1.1 & Lemma 1.2 | `IsPeriodicSemiconcave`, `IsTorusSemiconcave`, `equivdefsemicon` |
| Sec. 1.1 Lemma 1.3 (BV Hessian bound) | `bound_hessian`, `finite_difference_l1_grad_bound` |
| Sec. 2.1 Scheme (2.1) & `(F1)`–`(F3)` | `fdStep`, `fdScheme`, `IsNumericalHamiltonian`, `IsMonotoneFDScheme` |
| Remark 2.1 | `rem_monotonicity_cfl`, `rem_monotonicity_cflBound` |
| Proposition 2.2 & Appendix | `prop_properties_scheme` |
| Theorem 2.3 | `thm_Linfty_estimate`, `thm_Linfty_estimate_eLpNorm` |
| Remark 2.4 | `thm_Linfty_estimate_monotone` |
| Lemma 2.5 | `lemma_finite_difference`, `fdScheme_finite_difference_l1_bound` |
| Theorem 2.6 | `thm_stima_L1_finitediff`, `thm_stima_L1_finitediff_eLpNorm` |
| Corollary 2.7 | `cor_stima_Lp` |
| Sec. 2.2 Fully discrete FD scheme | `gridFDScheme`, `fullyDiscreteFD`, `gridLift_gridFDScheme_eq_fdScheme` |
| Proposition 2.8 | `prop_stima_semi_fully`, `prop_stima_semi_fully_eLpNorm` |
| Remark 2.9 | `rem_fully_fd_Linfty` |
| Corollary 2.10 | `cor_stima_fully_fd_L1`, `cor_stima_fully_fd_Lp`, `cor_stima_fully_fd` |
| Sec. 3 Backward HJ problem & Bolza value | `IsBackwardSeparableHJSolution`, `bolzaValue`, `isBackwardSeparableHJSolution_bolzaValue` |
| Sec. 3.1 Semi-Lagrangian scheme | `slValue`, `slScheme`, `slValue_eq_slScheme` |
| Lemma 3.1 | `lemma_prop_semilag` |
| Theorem 3.2 | `thm_stima_Linfty_semilag`, `thm_stima_Linfty_semilag_eLpNorm` |
| Lemma 3.3 | `lemma_optimal_control` (`_i`, `_ii`, `_iii_iff`, `_iv`) |
| Remark 3.4 | `rem_optimal_control_3` |
| Theorem 3.5 | `thm_stima_L1_semilag`, `thm_stima_L1_semilag_eLpNorm`, `slTimeInterp_forwardTransportDuality_l1_le` |
| Corollary 3.6 | `cor_stima_Lp_semilag` |
| Sec. 3.2 Fully discrete SL scheme | `gridSLStep`, `gridSLScheme`, `fullyDiscreteSL` |
| Proposition 3.7 | `prop_stima_semi_fully_semilag`, `prop_stima_semi_fully_semilag_eLpNorm` |
| Corollary 3.8 | `cor_stima_fully_sl_L1`, `cor_stima_fully_sl_Lp`, `cor_stima_fully_sl` |

## Notes on Auxiliary Statement Adjustments

All main error-estimate results of the paper — Proposition 2.2, Theorem 2.3, Remark 2.4,
Theorem 2.6, Corollary 2.7, Proposition 2.8, Remark 2.9, Corollary 2.10, Theorem 3.2, Theorem 3.5,
Corollary 3.6, Proposition 3.7, and Corollary 3.8 — hold under the exact standing assumptions
stated in `arXiv:2512.24051v2`. Minor precision adjustments in two auxiliary results (Section 1.1
semiconcavity constant normalization and continuity, and Lemma 3.3(iii)–(iv) strict convexity of
`H₀` and differentiability of `V` at `x`), together with explicit 1D counterexamples, are
documented in `## Formalization Notes` and mechanized in `Papers/arxiv-2512.24051/Errata.lean`.
