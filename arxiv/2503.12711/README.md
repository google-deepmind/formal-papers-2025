# Intrinsic Successive Convexification: Trajectory Optimization on Smooth Manifolds (`arXiv:2503.12711v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to compiled lines of `root.tex` in `arXiv:2503.12711v1`.

### 1. Inverse of the Canonical Unit-Quaternion Retraction (`Section III`, unnumbered display equation at `root.tex` line 257)

- **Source statement (`arXiv:2503.12711v1`, Section III, `root.tex`, lines 250–259)**:
  Defining the canonical unit-quaternion retraction by $R_q(v) := q \cdot \exp(\omega)$ for $v = q \cdot \omega \in T_q\mathcal{Q}$ ($\omega \in \mathfrak{q} \cong \mathbb{R}^3$), the unnumbered display equation at `root.tex` line 257 states:
  $$R_q^{-1}(p) := q \cdot \log(q \cdot p^{-1}).$$
- **Note**:
  1. Solving $q \cdot \exp(\omega) = p$ on $\mathcal{Q} = S^3 \subset \mathbb{H}$ gives $\exp(\omega) = q^{-1} \cdot p$, so $\omega = \log(q^{-1} \cdot p)$ (and in $T_q\mathcal{Q}$, $q \cdot \log(q^{-1} \cdot p)$). By contrast, $q \cdot p^{-1}$ is not invariant under left multiplication $(q, p) \mapsto (gq, gp)$ and reverses the sign of the vector part at $q = 1$: when $q = 1$ and $p = \exp(\omega)$ with $0 < \|\omega\| < \pi$, $1 \cdot \log(1 \cdot p^{-1}) = \log(p^{-1}) = -\omega \neq \omega$.
  2. In Section V-A (`root.tex`, line 473), the retraction parameter is identified with $\omega \in \mathfrak{q} \cong \mathbb{R}^3$, so the inverse retraction valued in $\mathfrak{q}$ does not carry the left factor of $q$.
- **Machine-checked counterexample**:
  `Papers.arxiv_2503_12711.erratum_quatInvRetract_formula` (`Papers/arxiv_2503_12711/ErrataCounterexamples.lean`) constructs $q = 1 \in \mathcal{Q}$ and $p = R_1(\omega) = \exp(\omega)$ with $\omega = (\pi/4, 0, 0)$ and proves $(q : \mathbb{H}) \cdot \mathrm{pureQuat}(\log(q \cdot p^{-1})) = -\mathrm{pureQuat}(\omega) \neq \mathrm{pureQuat}(\omega)$.
- **Sharp amended statement**:
  `quatInvRetract q p := quatLog ((q : ℍ)⁻¹ * (p : ℍ))` (`Papers/arxiv_2503_12711/QuaternionLieGroup.lean`), proved to satisfy `quatInvRetract_quatRetract_of_lt_pi` ($R_q^{-1}(R_q(\omega)) = \omega$ for $\|\omega\| < \pi$) and `quatRetract_quatInvRetract_of_re_gt_neg_one` ($R_q(R_q^{-1}(p)) = p$ whenever $\mathrm{Re}(q^{-1} \cdot p) > -1$).

### 2. Commutator Order in the Differential of Quaternion Rotation (`Section III`, `root.tex` line 241)

- **Source statement (`arXiv:2503.12711v1`, Section III, `root.tex`, lines 238–242)**:
  For $f(q) := q \cdot y_b \cdot q^{-1}$ with $y_b \in \mathbb{R}^3$ (identified with pure quaternions) and $[a, b] := a \cdot b - b \cdot a$, line 241 writes:
  $$\mathrm{d}f_q(v) = q \cdot [y_b, q^{-1} \cdot v] \cdot q^{-1}.$$
- **Note**:
  Differentiating $q \mapsto q \cdot y_b \cdot q^{-1}$ via $\mathrm{d}(q^{-1})_q(v) = -q^{-1} \cdot v \cdot q^{-1}$ yields
  $$\mathrm{d}f_q(v) = v \cdot y_b \cdot q^{-1} - q \cdot y_b \cdot q^{-1} \cdot v \cdot q^{-1} = q \cdot [q^{-1} \cdot v, y_b] \cdot q^{-1} = -q \cdot [y_b, q^{-1} \cdot v] \cdot q^{-1}.$$
  Section V-A (`root.tex`, line 500) uses the corrected commutator order $\mathbf{S}_i^k(\eta_i) = t_o^\top(q_i^k \cdot [(q_i^k)^{-1} \cdot \eta_i, y_b] \cdot (q_i^k)^{-1})$.
- **Machine-checked counterexample**:
  `Papers.arxiv_2503_12711.erratum_quatRotate_diff_sign` (`Papers/arxiv_2503_12711/ErrataCounterexamples.lean`) evaluates both expressions at $q = 1 \in \mathcal{Q}$, $y_b = e_3$, and $v = e_1 \in T_1\mathcal{Q}$, proving $\mathrm{d}f_1(v) = -2e_2$ whereas $1 \cdot [e_3, 1^{-1} \cdot e_1] \cdot 1^{-1} = +2e_2$.
- **Sharp amended statement**:
  `fderiv_quatRotate_apply` (`Papers/arxiv_2503_12711/QuaternionLieGroup.lean`) and `fderiv_attKeepOut` (`Papers/arxiv_2503_12711/QuaternionAttitude.lean`): $\mathrm{d}f_q(v) = q \cdot [q^{-1} \cdot v, y_b] \cdot q^{-1}$.

### 3. Coercivity Hypothesis Omitted in Lemma 4.2 (Section IV-D, *Geodesic Local Sub-problem*, `root.tex` lines 406–411)

- **Source statement (`arXiv:2503.12711v1`, Section IV-D, Lemma 4.2, `root.tex`, lines 406–408)**:
  *"Suppose the stage costs $\phi(\cdot,\cdot), h(\cdot)$ are twice continuously differentiable and geodesically convex over the strongly geodesically convex sets $U \times V$ and $V$, respectively. Then a solution exists for Problem (14)."*
- **Note**:
  In Problem (14) (`root.tex`, lines 379–386), only the control perturbation is norm-bounded ($\|\xi_i\|_{u_i^k} \leq r^k$), while $\eta_i$ and the slack variables $(v_i, s_i')$ are unbounded in norm. Geodesic convexity of $\phi, h$ gives only positive semi-definiteness ($\nabla^2 \phi \succeq 0$, $\nabla^2 h \succeq 0$), which does not ensure coercivity even when the penalty weights satisfy $\lambda_i > 0$ (Algorithm 1, line 429) and $r^k > 0$. Taking $\mathcal{M} = \mathcal{U} = \mathbb{R}$, $N = 1$, $\phi(x, u) = 0$, $h(x) = x$, $f(x, u) = x$, $s(x, u) = 0$, $P(v, s') = |v| + \max(0, s')$, $\lambda_0 = \frac{1}{2} > 0$, and $r^k = 1 > 0$, every $(\eta_0, \eta_1, \xi_0, v_0, s_0') = (0, t, 0, t, 0)$ with $t \leq 0$ is feasible with $L^k = t + \frac{1}{2}|t| = \frac{t}{2} \to -\infty$ as $t \to -\infty$, so no minimizer exists.
- **Machine-checked counterexample**:
  `Papers.arxiv_2503_12711.erratum_lemma_locp_unbounded` (`Papers/arxiv_2503_12711/ErrataCounterexamples.lean`) proves on $\mathcal{M} = \mathcal{U} = \mathbb{R}$ with $\lambda_0 = \frac{1}{2} > 0$ and $r = 1 > 0$ that `IsLOCPFeasible` is inhabited at arbitrarily negative values of `penalizedLinearizedCost` and that no global minimizer exists.
- **Sharp amended statement**:
  `lemma_locp_exists_minimizer` (`Papers/arxiv_2503_12711/IntrinsicSCvx.lean`) proves existence of a global minimizer on the closed feasible set of Problem (14) under the explicit coercivity bound $c \cdot (\sum_i \|v_i\| + \sum_{i,j} s'_{i,j}) - C_0 \leq L^k(\boldsymbol{\eta}, \boldsymbol{\xi}; \mathbf{v}, \mathbf{s}')$ with $c > 0$.

### 4. Omitted Tangential Connection Term in the Attitude Riemannian Hessian (Section V-A, `root.tex` line 511)

- **Source statement (`arXiv:2503.12711v1`, Section V-A, `root.tex`, lines 507–515)**:
  For $h(q) = \frac{1}{2} d_g(q, q_d)^2 = \frac{1}{2}\|\log(q^{-1}\cdot q_d)\|_2^2$ on $\mathcal{Q} = S^3 \subset \mathbb{H}$, line 510 states $\nabla h(q) = q \cdot \log(q_d^{-1}\cdot q)$ and line 511 states
  $$\nabla^2 h(q)[v] = q \cdot \mathrm{d}\log_{q_d^{-1}\cdot q}(q_d^{-1}\cdot v) \in T_q\mathcal{Q}.$$
- **Note**:
  On the isometric submanifold $\mathcal{Q} = S^3 \subset \mathbb{H}$, the Riemannian Hessian is the tangential projection of the directional derivative of the gradient vector field $X(q) = q \cdot \log(q_d^{-1}\cdot q)$:
  $$\nabla^2 h(q)[v] = \mathrm{Proj}_{T_q\mathcal{Q}}(\mathrm{d}X_q(v)) = \mathrm{Proj}_{T_q\mathcal{Q}}\!\left(v \cdot \log(q_d^{-1}\cdot q)\right) + q \cdot \mathrm{d}\log_{q_d^{-1}\cdot q}(q_d^{-1}\cdot v).$$
  Omitting $\mathrm{Proj}_{T_q\mathcal{Q}}(v \cdot \log(q_d^{-1}\cdot q))$ preserves the diagonal quadratic form $\langle \nabla^2 h(q)[v], v\rangle$ (since $v \cdot \log(q_d^{-1}\cdot q) \perp v$), but breaks symmetry of the linear operator on $T_q\mathcal{Q}$ whenever $q \neq \pm q_d$. Moreover, at $q = q_d$ (and at $z = q_{\mathrm{next}}$ in $\mathbf{D}_i^k$ at line 504), the manifold differential of $p \mapsto \log(q_d^{-1}\cdot p)$ on $T_{q_d}\mathcal{Q}$ is $v \mapsto q_d^{-1}\cdot v$, whereas the ambient Euclidean formula $\arccos(r_0)/\|r_v\|\,r_v$ is not ambient-differentiable at $r = 1$.
- **Machine-checked counterexample**:
  `Papers.arxiv_2503_12711.erratum_attRiemannianHess_nonSymmetric` (`Papers/arxiv_2503_12711/ErrataCounterexamples.lean`) evaluates line 511 at $q_d = 1$, $q = \exp((\pi/4)e_1) \in D$, $w = q\cdot e_2 \in T_q\mathcal{Q}$, and $u = q\cdot e_3 \in T_q\mathcal{Q}$, proving $\langle H_{\mathrm{paper}}(w), u\rangle = +\pi/4$ whereas $\langle w, H_{\mathrm{paper}}(u)\rangle = -\pi/4$.
- **Sharp amended statement**:
  `attRiemannianHess` (`Papers/arxiv_2503_12711/QuaternionAttitude.lean`) includes $\mathrm{Proj}_{T_q\mathcal{Q}}(v \cdot \log(q_d^{-1}\cdot q))$ and the identity projection $\mathrm{Proj}_{T_{q_d}\mathcal{Q}}(v)$ at $q = q_d$ (and similarly `attCurvatureOp` uses $\mathrm{Proj}_{T_{q_{\mathrm{next}}}\mathcal{Q}}(v)$ at $z = q_{\mathrm{next}}$). Away from the antipodal cut-locus (guarded explicitly by $-1 < \mathrm{Re}(q_d^{-1}\cdot q)$ because `quatLog (-1) = 0` under Mathlib's division-by-zero totalization), it is proved to be tangent (`attRiemannianHess_isTangent`), symmetric (`attRiemannianHess_symmetric`), positive definite on $D = \{q : d_g(q, q_d) < \pi/2\}$ (`attRiemannianHess_pos_of_lt_pi_div_two`), equal to $\mathrm{Proj}_{T_q\mathcal{Q}}(\mathrm{d}(\nabla h)_q(v))$ (`attRiemannianHess_eq_proj_deriv_grad`), and equal to the second geodesic derivative of $h$ (`secondDeriv_attTerminalCost_quatRetract`).

## Source & Attribution

- **Title**: *Intrinsic Successive Convexification: Trajectory Optimization on Smooth Manifolds*
- **Author(s)**: Spencer Kraisler, Mehran Mesbahi, Behcet Acikmese
- **Copyright**: Copyright © 2025 Spencer Kraisler, Mehran Mesbahi, Behcet Acikmese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.12711 (`arXiv:2503.12711v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, propositions, lemmas, algorithms, and closed-form Lie-group formulas in Sections II–V-A of `arXiv:2503.12711v1` (`root.tex`) inside `namespace Papers.arxiv_2503_12711`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized mathematical content (Sections II–V-A)**:
  - Discrete-time trajectory optimal control problem (Eq. (2)) on smooth manifolds (using 0-indexed trajectories $(x_0, \dots, x_N)$ and $(u_0, \dots, u_{N-1})$ indexed over `Fin N`, consistent with Eq. (1)), smooth curve differentials (Eq. (3)), partial differentials on product manifolds, smooth retractions, local inverse retractions, Euclidean retractions, and product trajectory retractions.
  - Intrinsic manifold linearization (Eq. (7)), retraction curvature operator $\mathbf{D}_i^k$ (Eq. (9)), feasibility and vector-space special cases ($\mathbf{D}_i^k = \mathrm{id}$), and first-order Taylor approximation (Proposition 4.1).
  - Coordinate-free exact penalty (Eq. (10)), block-diagonal second-order trajectory cost (Eq. (12), summed over `i : Fin N` from $0$ to $N - 1$ to match Eq. (1) and Eq. (13), with $[\eta_i, \eta_i]$ in the state quadratic Hessian term), feasibility of the geodesic local subproblem (Problem (14)), existence of a global minimizer under coercivity of the penalized linearized objective (Lemma 4.2; see `## Formalization Notes` for why coercivity is required), orthonormal frame matrix representations, and Algorithm 1 (`iSCvx`) trust-region acceptance and radius updates (contracting rejected steps $\rho^k < \rho_0$ via $r^k \gets r^k/\alpha$ without the $r_1$ floor, and flooring accepted steps $\rho_0 \leq \rho^k$ at $r_1$).
  - Unit quaternion manifold $\mathcal{Q} = S^3 \subset \mathbb{H}$, tangent space characterization $T_q\mathcal{Q} = \{q \cdot \omega : \omega \in \mathfrak{q}\}$, orthonormal global frame $E_i(q) = q \cdot e_i$, active quaternion rotation differential, quaternion exponential and logarithm (Eq. (4b)), canonical retraction and inverse retraction (Eq. (4a)), closed-form derivatives $\mathrm{d}\exp$ and $\mathrm{d}\log$, attitude kinematics and keep-out cone differentials $\mathbf{A}_i^k, \mathbf{B}_i^k, \mathbf{S}_i^k, \mathbf{D}_i^k$ (with $\mathbf{D}_i^k$ proved equal to the differential of $R_{q_{i+1}^k}^{-1}$), Riemannian gradient $\nabla h$ and repaired symmetric Riemannian Hessian $\nabla^2 h$, and an explicit intended-domain non-vacuity witness on $\mathcal{Q}$.
  - Section V-B (*Numerical Results*, Tables I–II) reports empirical Monte Carlo solver runtimes and iteration counts rather than formal mathematical theorems.

## Module Inventory

| Module | Paper Section | Key Declarations (`Papers.arxiv_2503_12711`) |
| --- | --- | --- |
| `Papers/arxiv_2503_12711/ProblemAndRetraction.lean` | Sections II & III | `trajectoryCost`, `IsFeasibleTrajectory`, `IsOptimalTrajectory`, `differential_eq_curve_deriv`, `mfderiv_prod_eq_add`, `SmoothRetraction`, `LocalInverseRetraction`, `euclideanRetraction`, `trajRetraction` |
| `Papers/arxiv_2503_12711/IntrinsicSCvx.lean` | Section IV | `linDynStateOp`, `linDynControlOp`, `linConStateOp`, `linConControlOp`, `curvatureOp`, `remark_feasible_curvature_eq_id`, `remark_vectorSpace_curvature_eq_id`, `prop_first_order_approx_differential`, `prop_first_order_approx_littleO`, `penalizedCost`, `secondOrderTrajectoryCost`, `penalizedLinearizedCost`, `IsLOCPFeasible`, `lemma_locp_feasible_nonempty`, `lemma_locp_exists_minimizer`, `frameCoords`, `frameMatrix`, `gramMatrix`, `iscvxNextRadius`, `iscvxNextRadius_ge_r1`, `iscvxNextRadius_of_lt_rho0`, `iscvxAcceptUpdate` |
| `Papers/arxiv_2503_12711/QuaternionLieGroup.lean` | Sections III & V-A | `UnitQuaternion`, `pureQuat`, `quatVec`, `quatTangentProj`, `isUnitQuatTangent_iff_inv_mul_re_zero`, `quatGlobalFrame_orthonormal`, `fderiv_quatRotate_apply`, `quatExp`, `quatLog`, `quatLog_quatExp_of_lt_pi`, `quatExp_quatLog_of_re_gt_neg_one`, `quatRetract`, `quatInvRetract`, `fderiv_quatExp_zero`, `fderiv_quatExp_apply`, `fderiv_quatLog_apply` |
| `Papers/arxiv_2503_12711/QuaternionAttitude.lean` | Section V-A | `quatPenalty`, `attDynamics`, `attKeepOut`, `attLinDynState`, `attLinDynControl`, `attLinConState`, `attCurvatureOp`, `fderiv_quatInvRetract_apply`, `hasDerivAt_quatInvRetract_curve`, `attRiemannianGrad`, `hasDerivAt_attTerminalCost`, `attRiemannianHess`, `attRiemannianHess_eq_proj_deriv_grad`, `attRiemannianHess_symmetric`, `attRiemannianHess_pos_of_lt_pi_div_two`, `secondDeriv_attTerminalCost_quatRetract`, `attitude_guidance_concrete_nonvacuity` |
| `Papers/arxiv_2503_12711/ErrataCounterexamples.lean` | Formalization notes verification | `erratum_quatInvRetract_formula`, `erratum_quatRotate_diff_sign`, `erratum_lemma_locp_unbounded`, `erratum_attRiemannianHess_nonSymmetric` |
