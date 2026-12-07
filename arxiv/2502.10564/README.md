# Efficient Stabilization of Hybrid Coulomb Spacecraft Formations using Control Lyapunov Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Adam M. Tahir, *Efficient Stabilization of Hybrid Coulomb Spacecraft Formations using Control Lyapunov Functions* (`arXiv:2502.10564v1`, `math.OC`, 2025-02-14).

## Scope

- **Mathematical coverage**: Formalizes all compiled definitions, matrix identities, dynamics derivations, lemmas, propositions, Algorithm 1 control allocation laws, continuous-time exponential stabilization guarantees, pointwise QCQP optimality results, and numerical benchmark specifications in `arXiv:2502.10564v1`:
  - Section I.A & Section II.D (Lemma 2): symmetric reshaping $\lfloor a \rceil = \mathrm{He}(\mathrm{reshapeRow}(a))$ and quadratic identity $a\,\mathrm{vec}(x x^\top) = x^\top \lfloor a \rceil x$ (`mulVec_vecMat_outerProd_eq_quad`).
  - Section II.A–II.C (Eqs. (1)–(11) and Lemma 1): Newton–Coulomb multi-spacecraft dynamics (Eq. (1)), sign-reversal symmetry $q \leftrightarrow -q$, relative coordinates $\tilde{\xi}_i = x_{i+1} - x_1$ (Eq. (2)), Moore–Penrose right inverse $\tilde{g}_T^\dagger$, Lemma 1 thrust over-actuation (`exists_thrust_of_desired_accel`), relative error state-space dynamics (Eqs. (6)–(8)), Lie derivatives, exponential Control Lyapunov Functions (Eq. (9), `IsControlLyapunovFunction`), and closed-form LMI quadratic CLF synthesis (Eqs. (10)–(11), `exists_isClfLmiSolution`, `exists_quad_isControlLyapunovFunction`).
  - Section III (Eqs. (12)–(21), Proposition 1, and Algorithm 1): minimum-norm thrust QP feasibility (Proposition 1, `thrustQp_feasible`) and closed-form minimizer (`thrustQpMinimizer`), ordered real orthogonal spectral decomposition of $\lfloor L_{g_C} V \rceil$, zero-diagonal / trace-zero negative minimum eigenvalue criterion (`coulombLieMat_minEig_lt_zero_iff`), unclamped and $q_{\max}$-clamped charge allocation with best-approximation optimality (`clampedChargeAllocation_best_approx`), Algorithm 1 continuous-time exponential decay (`algorithm1_clf_decay_rate`, `algorithm1_continuous_time_exp_stabilization`), and topological eigenvector discontinuity (`not_continuous_symmetric_eigenvector`).
  - Section IV (Eqs. (22)–(27)): active constraint equality (`qcqp_minimizer_eq_constraint`), $\gamma_1 = 0$ / $\eta = 1$ equivalence (`qcqp_zero_charge_weight_eq_eta_one`), Lagrangian stationarity, singular positive-semidefinite multiplier characterization, general-multiplicity eigenspace vanishing and simple-eigenvalue KKT equation (`qcqp_kkt_general_multiplicity`, `qcqp_kkt_simple_min_eig`), critical $\gamma_2(\eta)$ threshold, exact global QCQP optimality of Algorithm 1 (`algorithm1_is_global_qcqp_minimizer`), and a compiling 3-spacecraft equilateral-triangle counterexample for repeated minimum eigenvalues (`erratum_repeated_min_eig_counterexample`; see `## Formalization Notes`).
  - Section V: four-spacecraft planar benchmark initial deviation $\|\xi(0)\|^2 = 9300$, positive definiteness of the printed matrix $P$ and exact nominal $(\varepsilon = 0.01, \sigma = 1)$ LMI CLF, thrust impulse integral $I_t = \int_0^{t_f} \|T(t)\|\,dt$ properties across $\eta$-regimes, and joint intended-domain non-vacuity (`benchmark_joint_intended_domain_nonvacuous`).
- **Simulation figures**: Discrete-time ODE trajectory plots and wall-clock benchmark timings in Section V (Figures 2–8, Table I) are numerical simulation illustrations rather than mathematical theorems; the continuous-time vs. sample-and-hold emulation gap discussed in Section III.C is captured formally via `not_continuous_symmetric_eigenvector`.

## Module Map

All declarations live in `namespace Papers.arxiv_2502_10564` and are re-exported by `Papers/arxiv_2502_10564.lean`:

- `Papers/arxiv_2502_10564/Defs.lean` — Euclidean state/input carriers (`SpaceVec`, `ChargeVec`, `ThrustVec`, `RelVec`, `StateVec`), symmetric reshaping $\lfloor a \rceil$, Lemma 2 (`mulVec_vecMat_outerProd_eq_quad`), Newton–Coulomb dynamics, relative coordinates, Moore–Penrose right inverse $\tilde{g}_T^\dagger$, Lemma 1 (`exists_thrust_of_desired_accel`), and error state-space dynamics.
- `Papers/arxiv_2502_10564/CLF.lean` — Lie derivatives, symmetric Coulomb Lie matrix $\lfloor L_{g_C} V \rceil$, CLF evolution, exponential CLF predicate (`IsControlLyapunovFunction`), Rayleigh norm bounds, and closed-form LMI quadratic CLF synthesis.
- `Papers/arxiv_2502_10564/Allocation.lean` — Thrust QP feasibility (Proposition 1) and closed-form minimizer, ordered real orthogonal eigendecomposition, zero-trace negative minimum eigenvalue criterion, unclamped/clamped charge allocation and best-approximation optimality, Algorithm 1 exponential stabilization, and eigenvector discontinuity.
- `Papers/arxiv_2502_10564/PointwiseOptimal.lean` — Pointwise QCQP formulation, active CLF constraint, $\gamma_1 = 0$ limit, Lagrangian stationarity, singular PSD multiplier, general-multiplicity eigenspace vanishing and simple-eigenvalue KKT equation, global QCQP optimality of Algorithm 1, and the repeated-eigenvalue counterexample.
- `Papers/arxiv_2502_10564/Benchmark.lean` — Four-spacecraft planar benchmark verification, quadratic CLF positive definiteness, thrust impulse integral properties, and joint intended-domain non-vacuity.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Adam M. Tahir, *Efficient Stabilization of Hybrid Coulomb Spacecraft Formations using Control Lyapunov Functions* (`arXiv:2502.10564v1`, `Tahir_Coulomb_CLF.tex`), together with their Lean 4 counterexamples and repairs.

### 1. Multiplicity-One Assumption Omitted in KKT Multiplier Deduction (Section IV.A, Eq. (27))

- **Source location**: `Tahir_Coulomb_CLF.tex`, Section IV.A (*The Parameter $\eta$*), Eq. (27) (lines 415–418).
- **Source statement**: After establishing that the unique singular positive-semidefinite Lagrange multiplier for $I + \mu \Lambda$ when $\Lambda_{11} < 0$ is $\mu = -1/\Lambda_{11}$, the paper states:
  > With this $\mu$, it follows from Eq. (25) that $\tilde{q}_i^\star = 0$ for $i = 2, \dots, \mathcal{N}$. Putting this all together with Eq. (26) yields (Eq. (27)):
  > $$\Lambda_{11}\tilde{q}_1^{\star^2}+\frac{1}{2\gamma_2\Lambda_{11}}L_{g_T}VL_{g_T}V^\top+L_fV+\varepsilon V=0.$$
- **Note**: Eq. (25) states $(I + \mu \Lambda)\tilde{q}^\star = 0$, i.e., $(1 - \Lambda_{ii}/\Lambda_{11})\tilde{q}_i^\star = 0$ for each $i = 1, \dots, \mathcal{N}$. This forces $\tilde{q}_i^\star = 0$ for every index $i$ with $\Lambda_{ii} > \Lambda_{11}$, **not** automatically for all $i = 2, \dots, \mathcal{N}$ when the minimum eigenvalue $\Lambda_{11}$ has geometric multiplicity $k \ge 2$ ($\Lambda_{11} = \dots = \Lambda_{kk}$). In the repeated-eigenvalue case, any vector $\tilde{q}^\star$ supported on the $\Lambda_{11}$-eigenspace satisfies Eq. (25), and complementary slackness (Eq. (26)) replaces $\Lambda_{11}\tilde{q}_1^{\star 2}$ by $\Lambda_{11}\sum_{i : \Lambda_{ii} = \Lambda_{11}} \tilde{q}_i^{\star 2}$. Thus concentrating all charge on $\tilde{q}_1^\star$ with $\tilde{q}_2^\star = \dots = \tilde{q}_{\mathcal{N}}^\star = 0$ is a valid optimal representative of the eigenspace rather than a unique consequence of Eq. (25) alone.
- **Lean 4 counterexample & repair** (`Papers/arxiv_2502_10564/PointwiseOptimal.lean`):
  - **Counterexample (`erratum_repeated_min_eig_counterexample`)**: Constructs an explicit planar formation of $\mathcal{N} = 3$ spacecraft in $\mathbb{R}^2$ with unit masses $m_1 = m_2 = m_3 = 1$, $\kappa_c = 1$, equilateral-triangle relative positions, and an exact LMI quadratic CLF $V(\Xi) = \Xi^\top P \Xi$ at a state $\Xi$ with $L_f V(\Xi) + \varepsilon V(\Xi) = 16/3 > 0$, for which $\lfloor L_{g_C} V(\Xi) \rceil$ has repeated minimum eigenvalue $\Lambda_{11} = \Lambda_{22} = -1 < 0 < 2 = \Lambda_{33}$ and $\tilde{q}^\star = (0, 1, 0)^\top$ satisfies $(I + \mu\Lambda)\tilde{q}^\star = 0$ with $\mu = -1/\Lambda_{11} = 1$ and $\tilde{q}_2^\star = 1 \ne 0$.
  - **Repairs**: `qcqp_kkt_general_multiplicity` proves without any simplicity hypothesis that every stationary point satisfies $\tilde{q}_i^\star = 0$ for all indices $i$ with $\Lambda_{11} < \Lambda_{ii}$ (i.e., vanishing outside the minimum eigenspace), and `qcqp_kkt_simple_min_eig` recovers Eq. (27) verbatim under the explicit simplicity hypothesis $\Lambda_{11} < \Lambda_{ii}$ for all $i \ne 1$.

## Source & Attribution

- **Title**: *Efficient Stabilization of Hybrid Coulomb Spacecraft Formations using Control Lyapunov Functions*
- **Author(s)**: Adam M Tahir
- **Copyright**: Copyright © 2025 Adam M Tahir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10564 (`arXiv:2502.10564v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
