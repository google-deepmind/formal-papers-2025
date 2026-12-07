# Offset-free Nonlinear MPC with Koopman-based Surrogate Models (`arXiv:2504.10954v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *"Offset-free Nonlinear MPC with Koopman-based Surrogate Models"* by Irene Schimperna, Lea Bold, and Karl Worthmann (`arXiv:2504.10954v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

**Theorem 1 part 2 notice (Section 4.2, `arxiv_version.tex:367-373`, `arXiv:2504.10954v2`)**: While the observer convergence conclusions ($\lim_{k \to \infty}(x(k) - \tilde{x}(k)) = 0$ and $\lim_{k \to \infty}\hat{d}(k) = \bar{w}$) and the augmented steady-state equation ($x_\infty = \widehat{F}(x_\infty, u_\infty) + \bar{w}$) of Theorem 1 hold unconditionally, the literal steady-state output tracking assertion $r(x_\infty) = \bar{y}_\mathrm{c}$ in the second sentence of Theorem 1 is **false** as stated for every prediction horizon $N \ge 1$ without terminal constraints/costs or additional controllability conditions. See `## Formalization Notes`, together with the all-$N \ge 1$ counterexample `Papers.arxiv_2504_10954.theorem1_part2_counterexample` and genuine positive tracking theorems under stabilizing conditions.

## Formalization Notes

The notes below record three mathematical discrepancies identified while formalizing Irene Schimperna, Lea Bold, and Karl Worthmann, *"Offset-free Nonlinear MPC with Koopman-based Surrogate Models"* (`arXiv:2504.10954v2`), together with their Lean 4 counterexamples (verified under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`), standing-hypothesis non-vacuity witnesses, and sharp repaired/sufficient theorems.

---

### 1. Transpose Convention in the EDMD Normal-Equation Formula (Section 3.1, `arxiv_version.tex:201-206`)

#### Source Location (`arXiv:2504.10954v2`)
Section 3.1 (*EDMD for autonomous systems*), unnumbered displays on lines 197–206 of `arxiv_version.tex`:
$$\Psi_X := [\Psi(x_1) \ \dots \ \Psi(x_d)] \quad \text{and} \quad \Psi_Y := [\Psi(y_1) \ \dots \ \Psi(y_d)],$$
$$\widehat{K} = \operatorname{argmin}_{K \in \mathbb{R}^{(M+1)\times(M+1)}} \|K \Psi_X - \Psi_Y\|,$$
$$\widehat{K} = C^{-1} A \quad \text{with} \quad C = \Psi_X \Psi_X^\top, \ A = \Psi_X \Psi_Y^\top.$$

#### Discrepancy Explanation
Because the lifted sample vectors $\Psi(x_i), \Psi(y_i) \in \mathbb{R}^{M+1}$ are arranged as the columns of $\Psi_X, \Psi_Y \in \mathbb{R}^{(M+1) \times d}$ and $\widehat{K}$ acts on the left of column vectors in the surrogate model $x^+ = P_\Omega \widehat{K} \Psi(x)$ (`arxiv_version.tex:207, 211-213, 234, 240-248`), the normal equation for minimizing $\|K \Psi_X - \Psi_Y\|_F^2$ with respect to $K$ is
$$K (\Psi_X \Psi_X^\top) = \Psi_Y \Psi_X^\top,$$
whose unique solution for invertible $C = \Psi_X \Psi_X^\top$ is
$$\widehat{K} = \Psi_Y \Psi_X^\top (\Psi_X \Psi_X^\top)^{-1} = A^\top C^{-1} = (C^{-1} A)^\top$$
rather than $C^{-1} A$ (which is the transposed matrix $\widehat{K}^\top$ representing the row-vector Galerkin compression).

#### Compiling Counterexample and Amended Statements in Lean 4
In `Papers/arxiv_2504_10954/KoopmanEDMD.lean`:
- **Counterexample (`Papers.arxiv_2504_10954.edmdPaperFormulaMatrix_ne_minimizer_counterexample`)**:
  For state dimension $n = 1$, dictionary degree $M = 1$ with standard observable dictionary $\Psi(x) = (1, x_1)^\top$ (`IsStandardDictionary`), sample size $d = 2$ with $x_1 = 0, x_2 = 1$, and affine transition map $F(x) = x + 1$ ($y_1 = 1, y_2 = 2$), the Gram matrix $C = \Psi_X \Psi_X^\top$ is invertible (`IsUnit (edmdGramMatrix ΨX).det`), the transposed normal-equation matrix $\widehat{K} = A^\top C^{-1} = (C^{-1} A)^\top$ (`edmdKoopmanMatrix ΨX ΨY`) satisfies $\widehat{K} \Psi_X = \Psi_Y$ with zero residual `frobeniusNormSq (edmdKoopmanMatrix ΨX ΨY * ΨX - ΨY) = 0`, whereas $C^{-1} A$ (`edmdPaperFormulaMatrix ΨX ΨY`) satisfies $(C^{-1} A) \Psi_X \neq \Psi_Y$ with strictly positive squared residual `0 < frobeniusNormSq (edmdPaperFormulaMatrix ΨX ΨY * ΨX - ΨY)`.
- **Galerkin Bridge & Amended Statements (`Papers.arxiv_2504_10954.edmdPaperFormulaMatrix_galerkin_projection`, `Papers.arxiv_2504_10954.frobeniusNormSq_edmd_pythagorean`, `Papers.arxiv_2504_10954.edmdKoopmanMatrix_least_squares_le`, `Papers.arxiv_2504_10954.edmdKoopmanMatrix_least_squares_eq_iff`, `Papers.arxiv_2504_10954.edmdKoopmanMatrix_row_isLeastSquaresSol`)**:
  Proves both that $(C^{-1} A)$ satisfies the row-space empirical Galerkin relation $\Psi_X^\top (C^{-1} A) c$ matching $\Psi_Y^\top c$ on the span of $\Psi_X^\top$, and that $\widehat{K} = A^\top C^{-1}$ satisfies the exact Frobenius Pythagorean identity $\|K \Psi_X - \Psi_Y\|_F^2 = \|(K - \widehat{K}) \Psi_X\|_F^2 + \|\widehat{K} \Psi_X - \Psi_Y\|_F^2$ and is the unique global minimizer.

---

### 2. Frozen Control Subscript in Remark 2 Lifted Prediction (Section 4.1, `arxiv_version.tex:308`)

#### Source Location (`arXiv:2504.10954v2`)
Section 4.1 (*Case of known system equilibrium (ke)*), Remark 2, lines 305–309 of `arxiv_version.tex`:
$$z(k) = \psi(x(k)), \qquad z(k+i+1) = \widehat{K}_{u(k)} z(k+i) + \hat{d}(k), \quad i \in [0:N-1].$$

#### Discrepancy Explanation
The lifted prediction equation on line 308 writes $\widehat{K}_{u(k)}$ using the initial control $u(k)$ frozen over all prediction steps $i \in [0:N-1]$. To match the finite-horizon MPC prediction model $x(k+i+1) = \widehat{F}(x(k+i), u(k+i)) + \hat{d}(k)$ in eq. (7) (`arxiv_version.tex:289`) when projected via $P_\Omega$, the lifted rollout must apply the time-varying control input $u(k+i)$ at step $i$, i.e., $z(k+i+1) = \widehat{K}_{u(k+i)} z(k+i) + \hat{d}(k)$.

#### Compiling Counterexample and Amended Statements in Lean 4
In `Papers/arxiv_2504_10954/Observer.lean`:
- **Counterexample (`Papers.arxiv_2504_10954.remark2_frozen_control_ne_lifted_rollout`)**:
  On a 1D bilinear SafEDMD model ($n = 1, m = 1, M = 1$) with initial lifted state $z(k) = (1, 0)^\top$ and prediction control sequence $u = (0, 1, \dots)$, the frozen-control rollout `liftedFrozenControlPredictedState` strictly disagrees with the time-varying lifted rollout `liftedPredictedState` at prediction step $i = 2$.
- **Amended Lifted Observer & Projection Commutation (`Papers.arxiv_2504_10954.isLiftedObserverSequence_rollout`, `Papers.arxiv_2504_10954.coordProjMatrix_liftedObserverDisturbance_bilinearEDMD`, `Papers.arxiv_2504_10954.coordProjMatrix_liftedObserverPrediction_bilinearEDMD`)**:
  Shows that under $P_\Omega \Psi(x) = x$, projecting the time-varying lifted observer (`liftedObserverDisturbance`, `liftedObserverPrediction`) recovers the exact state-space observer (`observerDisturbance`, `observerPrediction`) at every time step $k$.

---

### 3. Unconditional Steady-State Output Tracking in Theorem 1 (Section 4.2, `arxiv_version.tex:367-373`)

#### Source Location (`arXiv:2504.10954v2`)
Section 4.2 (*Case of unknown system equilibrium*), Theorem 1 (lines 367–373 of `arxiv_version.tex`):
> **Theorem 1.** *Assume that $w$ is bounded and asymptotically constant, i.e. there exists $\bar{w}$ such that $\lim_{k \to \infty} w(k) = \bar{w}$. Then $\lim_{k \to \infty} x(k) - \tilde{x}(k) = 0$ and $\lim_{k \to \infty} \hat{d}(k) = \bar{w}$, where $\tilde{x}$ is defined in (6). Moreover, if the closed-loop system reaches an equilibrium with input $u_\infty$ and state $x_\infty$, then $r(x_\infty) = \bar{y}_\mathrm{c}$.*

*(Note: equation (6) is the disturbance observer introduced in Section 4.1.)*

#### Discrepancy Explanation
The first sentence of Theorem 1 ($\lim_{k \to \infty} (x(k) - \tilde{x}(k)) = 0$ and $\lim_{k \to \infty} \hat{d}(k) = \bar{w}$) holds unconditionally because observer (6) telescopes to $\hat{d}(k+1) = x(k+1) - \widehat{F}(x(k), u(k)) = w(k)$ and $x(k+1) - \tilde{x}(k+1) = \hat{d}(k+1) - \hat{d}(k)$. Furthermore, at any closed-loop steady state $(x_\infty, u_\infty)$ with $F(x_\infty, u_\infty) = x_\infty$ and continuous $F, \widehat{F}$, the augmented surrogate equilibrium equation $x_\infty = \widehat{F}(x_\infty, u_\infty) + \bar{w}$ also holds unconditionally.

However, the final conclusion $r(x_\infty) = \bar{y}_\mathrm{c}$ fails as literally stated for **every** prediction horizon $N \ge 1$ under the paper's standing hypotheses (without terminal cost/constraint or further controllability/stabilizability assumptions). Even when $F = \widehat{F}$ is a smooth polynomial control-affine SafEDMD model ($w(k) \equiv 0$, $\bar{w} = 0$), $\mathbb{U} = [-2, 2]$ is compact and convex, $\ell = \ell_\mathrm{r}$ are strictly positive-definite quadratic forms, the reference calculator (8) has a unique feasible solution $(\bar{x}, \bar{u})$ with $\bar{u} \in \mathrm{int}(\mathbb{U})$, and each MPC problem (7) has a unique minimizer $u^*_k$:
- For arbitrary $N \ge 1$ on $F(x, u) = x + x^2 u$, starting at $x(0) = 0$, every admissible control sequence predicts $x(k+i) \equiv 0$, so the MPC objective $\sum_{i=0}^{N-1} ((0 - 1)^2 + u(k+i)^2)$ is uniquely minimized by $u^*_k(i) \equiv 0$. The closed-loop trajectory stays identically at the equilibrium $(0, 0)$ with $0 \in \mathrm{int}(\mathbb{U})$ while $r(0) = 0 \neq 1 = \bar{y}_\mathrm{c}$.
- Even for the controllable 1D linear integrator $F(x, u) = x + u$, horizon $N = 1$ yields the single-stage objective $\ell(x(k) - \bar{x}, u(k) - \bar{u})$, which does not depend on $x(k+1)$ and is uniquely minimized at $u^*(k) = \bar{u} = 0$, again stalling at $(0, 0)$ with $r(0) \neq \bar{y}_\mathrm{c}$.

#### Compiling Counterexamples, Non-Vacuity Witness, and Valid Positive Theorems in Lean 4
In `Papers/arxiv_2504_10954/Observer.lean` and `Papers/arxiv_2504_10954/OffsetFreeMPC.lean`:
- **Unconditional Observer Convergence (`Papers.arxiv_2504_10954.theorem1_observer_convergence`, `Papers.arxiv_2504_10954.theorem1_observer_convergence_rollout`, `Papers.arxiv_2504_10954.theorem1_bilinearEDMD_observer_convergence`)**: Proves boundedness of $w$, $\lim_{k \to \infty}(x(k) - \tilde{x}(k)) = 0$, and $\lim_{k \to \infty}\hat{d}(k) = \bar{w}$ unconditionally.
- **Unconditional Augmented Steady-State Consistency (`Papers.arxiv_2504_10954.theorem1_augmented_equilibrium_of_tendsto`, `Papers.arxiv_2504_10954.theorem1_augmented_equilibrium_of_isSystemEquilibrium`)**: Proves $F(x_\infty, u_\infty) = x_\infty$, $\lim_{k \to \infty} w(k) = \bar{w}$, and $x_\infty = \widehat{F}(x_\infty, u_\infty) + \bar{w}$.
- **All-$N \ge 1$ Counterexample (`Papers.arxiv_2504_10954.theorem1_part2_counterexample`)**: Standard-Lean-axioms counterexample for every horizon $N \ge 1$ verifying all standing and local hypotheses jointly on $F(x, u) = \widehat{F}(x, u) = x + x^2 u$ (an exact SafEDMD surrogate on $\Psi(x) = (1, x, x^2)^\top$), $\mathbb{U} = [-2, 2]$, $\ell = \ell_\mathrm{r}$, $r = \mathrm{id}$, and $\bar{y}_\mathrm{c} = 1$, admitting an exact closed-loop execution of Algorithm 1 (`IsOffsetFreeMPCClosedLoop`) with unique feasible reference $(\bar{x}, \bar{u}) = (1, 0)$, unique optimal MPC control sequences $u^*_k(i) \equiv 0$, $u(k) \equiv 0 \in \mathrm{int}(\mathbb{U})$, $w(k) \equiv 0 \to 0$, and equilibrium convergence $(x(k), u(k)) \equiv (0, 0) \to (0, 0)$, yet $r(x_\infty) = 0 \neq 1 = \bar{y}_\mathrm{c}$.
- **Linear $N = 1$ Counterexample (`Papers.arxiv_2504_10954.theorem1_horizon_one_counterexample`)**: Standard-Lean-axioms counterexample at $N = 1$ on the controllable 1D linear integrator $F(x, u) = x + u$.
- **Standing-Hypothesis Non-Vacuity Witness (`Papers.arxiv_2504_10954.theorem1_part2_nonvacuity`)**: Shows all standing and local hypotheses of Theorem 1 hold jointly at $(x_\infty, u_\infty) = (1, 0)$ for $N = 2$ on `counterexampleSystem` (where $r(x_\infty) = 1 = \bar{y}_\mathrm{c}$ also holds).
- **Valid Sufficient Positive Tracking Theorems (`Papers.arxiv_2504_10954.offsetFree_tracking_of_terminalConstraint`, `Papers.arxiv_2504_10954.offsetFree_tracking_scalar_linear_horizon_two`, `Papers.arxiv_2504_10954.offsetFree_tracking_scalar_damped_horizon_two`)**: Proves $x_\infty = \bar{x}$, $u_\infty = \bar{u}$, and $r(x_\infty) = \bar{y}_\mathrm{c}$ without tautological assumptions whenever either (a) a terminal equality constraint $x(N) = \bar{x}$ holds in eq. (7) (for general nonlinear plants and arbitrary $N \ge 1$ via Bellman shifting), or (b) $N = 2$ and $\widehat{F}(x, u) = a x + b u$ is a controllable non-degenerate scalar linear surrogate with $u_\infty \in \mathrm{int}(\mathbb{U})$.
- **Omitted dependent claims**: The unconditional literal steady-state output equality $r(x_\infty) = \bar{y}_\mathrm{c}$ in the second sentence of Theorem 1 (`arxiv_version.tex:372-373`) without stabilizing terminal or controllability/horizon hypotheses, together with the unqualified known-equilibrium closed-loop steady-state convergence reading of Remark 3 (`arxiv_version.tex:375-377`) inherited from that literal claim, is omitted rather than conditionally wrapped. The sound reference-calculator specialization of Remark 3 (`Papers.arxiv_2504_10954.remark3_knownEquilibrium_specialization`), all unconditional observer and augmented-equilibrium conclusions of Theorem 1 (`theorem1_observer_convergence`, `theorem1_augmented_equilibrium_of_tendsto`), and the benchmark closed-loop instantiations are formalized.

## Source & Attribution

- **Title**: *Offset-free Nonlinear MPC with Koopman-based Surrogate Models*
- **Author(s)**: Irene Schimperna, Lea Bold, Karl Worthmann
- **Copyright**: Copyright © 2025 Irene Schimperna, Lea Bold, Karl Worthmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.10954 (`arXiv:2504.10954v2`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All sound definitions, constructions, surrogate structures, observer identities, optimization problems, algorithm specifications, analytical benchmark theorems, and source-discrepancy counterexamples/repairs from `arXiv:2504.10954v2` are formalized in English under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Shared Carriers & Core Definitions (`Papers/arxiv_2504_10954/Defs.lean`)**:
  - Canonical carriers reusing `Mathlib`, `TauCeti`, and `PaperLib`: `EuclideanSpace ℝ (Fin n)`, `Matrix.toQuadraticForm'` (`TauCeti.LinearAlgebra.Matrix.ToQuadraticForm`), `Matrix.toEuclideanLin`, `Matrix.frobeniusNormedAddCommGroup`, `BoundedContinuousFunction` ($C_b$), `ODE.controlAffineField` (`PaperLib.Analysis.ODE.ControlBarrier`), `_root_.rk4Step` (`PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour`), `Matrix.IsLeastSquaresSol` (`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`), and `Dynamics.IsMPCOptimalSeq` / `Dynamics.exists_isMPCOptimalSeq` (`PaperLib.Optimization.ModelPredictiveControl.Stability`).
  - Core structures and predicates (`IsStandardDictionary`, `IsObserverSequence`, `IsLiftedObserverSequence`, `IsReferenceFeasible`, `IsOptimalReference`, `IsOptimalMPCSeq`, `IsOffsetFreeMPCClosedLoop` with explicit $1 \le N$, `modelingError`, `controlRK4Step`).

- **Sections 1–3 (`Papers/arxiv_2504_10954/KoopmanEDMD.lean`)**:
  - Section 1 weighted quadratic forms $\|v\|_Q^2 = v^\top Q v$ (`weightedQuadForm`) and $\ell^2$ induced matrix norm (`inducedMatrixNorm`, `inducedMatrixNorm_eq_l2_opNorm`).
  - Section 2 (eq. (1)) discrete-time control-affine systems (`controlAffineMap`, `IsControlAffine`, `IsControlAffineOn`) and equilibria/trajectories (`IsSystemEquilibrium`, `IsSystemTrajectory`, `systemRollout`).
  - Section 3.1 (eq. (2)) autonomous Koopman operator on functions (`autonomousKoopman`), on bounded continuous observables $C_b$ (`koopmanBoundedContinuous`, `edmdDomainKoopman`), finite-dimensional observable span (`observableSpan`, `observableSpanBounded`), standard dictionaries (`IsStandardDictionary`, `coordProjMatrix`), EDMD normal-equation regression $\widehat{K} = A^\top C^{-1} = (C^{-1} A)^\top$ (`edmdKoopmanMatrix`), Frobenius Pythagorean identity and unique least-squares optimality (`frobeniusNormSq_edmd_pythagorean`, `edmdKoopmanMatrix_least_squares_le`, `edmdKoopmanMatrix_least_squares_eq_iff`, `edmdKoopmanMatrix_l2_opNorm_le`, `Matrix.IsLeastSquaresSol` bridges), plus the Section 3.1 transpose discrepancy counterexample (`edmdPaperFormulaMatrix_ne_minimizer_counterexample`, `edmdPaperFormulaMatrix_galerkin_projection`).
  - Section 3.2 (eqs. (3)–(5)) general input-basis interpolation (`existsUnique_control_basis_coeffs`, `controlKoopmanMatrixOfBasis`), bilinear EDMD surrogate and rollout (`bilinearEDMDSurrogate`, `bilinearEDMDRollout`, `continuous_bilinearEDMDSurrogate`), and SafEDMD block matrices (`safEDMDMatrix0`, `safEDMDMatrixCtrl`, `safEDMD_preserves_origin_equilibrium`).

- **RK4 Sampled-Data Discretization (`Papers/arxiv_2504_10954/ControlRK4.lean`)**:
  - Joint continuity (`continuous_controlRK4Step`), first-order sampled-data consistency $\left.\frac{\mathrm{d}}{\mathrm{d}\Delta t}\right|_{\Delta t = 0} \mathrm{RK4}(f, \Delta t, x, u) = f(x, u)$ matching Section 2 (`controlRK4Step_hasDerivAt_zero`), and exact continuous-to-discrete equilibrium preservation (`isSystemEquilibrium_controlRK4Step_of_vectorField_zero`).

- **Observer, Remark 2 & Theorem 1 Part 1 (`Papers/arxiv_2504_10954/Observer.lean`)**:
  - Section 4.1 (eq. (6)) state-space disturbance observer (`IsObserverSequence`, `isObserverSequence_observerRollout`) and exact cancellation identities $\hat{d}(k+1) = x(k+1) - \widehat{F}(x(k), u(k)) = w(k)$ and $x(k+1) - \tilde{x}(k+1) = \hat{d}(k+1) - \hat{d}(k)$.
  - Section 4.1 Remark 2 lifted observer and prediction rollout (`isLiftedObserverSequence_rollout`, projection commutation `coordProjMatrix_liftedObserverDisturbance_bilinearEDMD`, `coordProjMatrix_liftedObserverPrediction_bilinearEDMD`), plus the Remark 2 frozen-control discrepancy counterexample (`remark2_frozen_control_ne_lifted_rollout`).
  - Section 4.2 Theorem 1 part 1 unconditional convergence (`theorem1_observer_convergence`, `theorem1_observer_convergence_rollout`, `theorem1_bilinearEDMD_observer_convergence`).

- **Offset-Free MPC, Reference Calculator & Theorem 1 Part 2 (`Papers/arxiv_2504_10954/OffsetFreeMPC.lean`)**:
  - Section 4.1 (eq. (7)) augmented MPC formulation and Weierstrass optimal-attainment theorem (`exists_isOptimalMPCSeq`, bridged via `Dynamics.exists_isMPCOptimalSeq`).
  - Section 4.2 (eq. (8), Algorithm 1) reference calculator (`isOptimalReference_of_unique_feasible`), Remark 3 specialization (`remark3_knownEquilibrium_specialization`), unconditional steady-state augmented consistency (`theorem1_augmented_equilibrium_of_tendsto`), Theorem 1 part 2 counterexamples (`theorem1_part2_counterexample`, `theorem1_horizon_one_counterexample`, `theorem1_part2_nonvacuity`), Bellman-shift terminal tracking (`offsetFree_tracking_of_terminalConstraint`), $N = 2$ linear tracking (`offsetFree_tracking_scalar_linear_horizon_two`, `offsetFree_tracking_scalar_damped_horizon_two`), and SafEDMD origin exactness (`safEDMD_zero_modelingError_at_origin`).

- **Section 5.1 Van-der-Pol Benchmark (`Papers/arxiv_2504_10954/VanDerPol.lean`)**:
  - Continuous-time ODE (eq. (9)): `vanDerPolVectorField`, `isControlAffine_vanDerPolVectorField`, `continuous_vanDerPolVectorField`.
  - RK4 discretization at $\nu = 0.1, \Delta t = 0.05$ (eq. (10)): `vanDerPolRK4Step`, `isSystemEquilibrium_origin_vanDerPolRK4Step`, and rigorous proof that `vanDerPolRK4Step ν dt` is **not** control-affine even on $\Omega \times \mathbb{U} = [-2, 2]^2 \times [-2, 2]$ for every $\nu \neq 0, \Delta t \neq 0$ (`not_isControlAffineOn_vanDerPolRK4Step_of_ne_zero`).
  - Compact convex sampling domain $\Omega$ and input set $\mathbb{U}$, 10-monomial cubic dictionary (`vanDerPolCubicDictionary`, `vanDerPolCubicObsBounded`, `vanDerPolMonomialExps`), quadratic MPC cost (`vanDerPolStageCost`), existence of MPC optima (`vanDerPol_exists_isOptimalMPCSeq`), and joint benchmark verification (`vanDerPol_safEDMD_offsetFree_benchmark`).

- **Section 5.2 Four-Tanks Benchmark (`Papers/arxiv_2504_10954/FourTanks.lean`)**:
  - Continuous-time hydraulic ODE (eq. (11)) with explicit physical parameters (`fourTanksVectorField`, `isControlAffine_fourTanksVectorField`, `continuous_fourTanksVectorField`), RK4 discretization at $\Delta t = 25\,\mathrm{s}$ (`fourTanksRK4Step`, `isSystemEquilibrium_fourTanksRK4Step`), and controlled output $r(h) = (h_1, h_2)^\top$ (`fourTanksOutput`).
  - Analytical steady-state mass balance, uniqueness of equilibrium levels and flows from output (`fourTanks_equilibrium_inflow_eq_outflow`, `fourTanks_equilibrium_unique_flows_of_output_eq`, `fourTanks_equilibrium_unique_state_and_flows_of_output_eq`), and exact existence criterion (`fourTanks_exists_equilibrium_of_output`).
  - Compact convex $\Omega = [0.2, 1.36]^2 \times [0.2, 1.30]^2$, $\mathbb{U} = [0, 3.26] \times [0, 4]$, coordinate shift and bijective input scaling onto $[-2, 2]^2$ (`shiftState`, `shiftScaleInput_bijOn`), 15-monomial quadratic 4D dictionary (`fourTanksQuadDictionary`, `fourTanksQuadObsBounded`, `fourTanksQuadMonomialExps`), quadratic stage/tracking costs (`fourTanksStageCost`, `fourTanksTrackingCost`), joint benchmark theorem (`fourTanks_offsetFree_benchmark`), and calibrated physical non-vacuity witness matching the paper's equilibrium $(0.65, 0.66, 0.6417, 0.6882)$ and $(1.666, 1.974)$ (`fourTanks_witness_benchmark`).

Empirical simulation plots in Section 5 (`vanDerPol_EDMDc_SafEDMD.pdf`, `fourTanks_errors_EDMDc.pdf`, `fourTanks_errors.pdf`; Figures 1–3) and Section 6 conclusions/future kEDMD remarks contain no additional theorem statements beyond the formalized equations, dictionaries, costs, constraints, and analytical benchmark properties.

## Section-to-Module Mapping

| Paper Section (`arXiv:2504.10954v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Core Carriers & Shared Definitions (Secs. 1–5) | `Papers/arxiv_2504_10954/Defs.lean` | `inducedMatrixNorm`, `weightedQuadForm`, `IsStandardDictionary`, `IsObserverSequence`, `IsReferenceFeasible`, `IsOptimalMPCSeq`, `IsOffsetFreeMPCClosedLoop` |
| Sections 1–3: Matrix Norms, Systems, Koopman & EDMD/SafEDMD (eqs. (1)–(5)) | `Papers/arxiv_2504_10954/KoopmanEDMD.lean` | `autonomousKoopman`, `edmdDomainKoopman`, `observableSpan`, `edmdKoopmanMatrix_least_squares_le`, `edmdPaperFormulaMatrix_ne_minimizer_counterexample`, `controlKoopmanMatrixOfBasis`, `bilinearEDMDSurrogate`, `safEDMD_preserves_origin_equilibrium` |
| Sections 2 & 5: Sampled-Data RK4 Discretization | `Papers/arxiv_2504_10954/ControlRK4.lean` | `controlRK4Step_hasDerivAt_zero`, `continuous_controlRK4Step`, `isSystemEquilibrium_controlRK4Step_of_vectorField_zero` |
| Section 4.1–4.2: Observer (eq. (6)), Remark 2, Theorem 1 part 1 | `Papers/arxiv_2504_10954/Observer.lean` | `observerDisturbance_succ_eq_modelingError`, `proj_liftedObserverDisturbance_eq_observerDisturbance`, `remark2_frozen_control_ne_lifted_rollout`, `theorem1_observer_convergence` |
| Section 4.1–4.2: MPC (eq. (7)), Reference Calculator (eq. (8)), Alg. 1, Remark 3, Theorem 1 part 2 | `Papers/arxiv_2504_10954/OffsetFreeMPC.lean` | `exists_isOptimalMPCSeq`, `isOptimalReference_of_unique_feasible`, `remark3_knownEquilibrium_specialization`, `theorem1_augmented_equilibrium_of_tendsto`, `theorem1_part2_counterexample`, `theorem1_horizon_one_counterexample`, `theorem1_part2_nonvacuity`, `offsetFree_tracking_of_terminalConstraint`, `offsetFree_tracking_scalar_linear_horizon_two` |
| Section 5.1: Van-der-Pol Oscillator (eqs. (9)–(10)) | `Papers/arxiv_2504_10954/VanDerPol.lean` | `vanDerPolVectorField`, `vanDerPolRK4Step`, `not_isControlAffineOn_vanDerPolRK4Step_of_ne_zero`, `vanDerPolCubicDictionary`, `vanDerPol_exists_isOptimalMPCSeq`, `vanDerPol_safEDMD_offsetFree_benchmark` |
| Section 5.2: Four-Tanks Process (eq. (11)) | `Papers/arxiv_2504_10954/FourTanks.lean` | `fourTanksVectorField`, `fourTanks_equilibrium_unique_state_and_flows_of_output_eq`, `fourTanks_exists_equilibrium_of_output`, `shiftScaleInput_bijOn`, `fourTanksQuadDictionary`, `fourTanks_offsetFree_benchmark`, `fourTanks_witness_benchmark` |
| Umbrella Re-export | `Papers/arxiv_2504_10954.lean` | Re-exports all seven modules above |
