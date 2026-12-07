# High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on Complex Domains with Cartesian Meshes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Antonio Baeza, Pep Mulet, and David Zorío, *High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on Complex Domains with Cartesian Meshes* (`arXiv:2501.17106v1`, author-accepted manuscript; *Journal of Scientific Computing* **69**, 2016, DOI `10.1007/s10915-016-0188-7`).

## Formalization Notes

The notes below record verified statement and formula discrepancies found while formalizing `weights_open.tex` (`arXiv:2501.17106v1`: A. Baeza, P. Mulet, D. Zorío, *High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on Complex Domains with Cartesian Meshes*), together with their compiling Lean 4 counterexamples and sharp amended theorems under `namespace Papers.arxiv_2501_17106`.

### Statement and Formula Discrepancies

#### 1. Dirichlet normal stencil sign (Section 3, `weights_open.tex:284-287`)

- **Source statement**: For a ghost cell $P$, nearest boundary point $P_0 = N(P)$, and vector $v = (v_1, v_2)$ determined by $P$ and $P_0$, the Dirichlet stencil is written as
  $$P_q = \bigl(P_0^x + q h_x,\, P_0^y + q \tfrac{v_2}{v_1} h_x\bigr) \quad (|v_1| \ge |v_2|), \qquad P_q = \bigl(P_0^x + q \tfrac{v_1}{v_2} h_y,\, P_0^y + q h_y\bigr) \quad (|v_1| < |v_2|).$$
- **Note**: Adding $+q h_x$ or $+q h_y$ omits the sign of $v_1$ or $v_2$ (replacing $|v_1|$ and $|v_2|$ by $v_1$ and $v_2$). Figure 1(a)–(b) (`horw.pdf`, `verw.pdf`) depict first-quadrant normals ($v_1, v_2 > 0$), whereas whenever the dominant inward component points left ($v_1 < 0$) or down ($v_2 < 0$), the literal formula steps in $-v$ outside $\Omega$.
- **Lean counterexample**: `Mesh.lean` (`dirichletStencilRaw_notMem_closure_openUnitSquare`, paired with `rightBoundaryPoint_mem_frontier_openUnitSquare`) proves that on $\Omega = (-1, 1)^2$ at $P_0 = (1, 0) \in \partial\Omega$, for every $n > 0$, $q \ge 1$, and $v$ with $|v_1| \ge |v_2|$ (e.g., $v = (-1, 0)$), `dirichletStencilRaw` lies outside $\overline{\Omega}$.
- **Formalization**: `dirichletStencil` sets $P_q = P_0 + q (h_x / |v_1|) v$ for $|v_1| \ge |v_2|$ and $P_0 + q (h_y / |v_2|) v$ otherwise, matching `dirichletStencilRaw` when the dominant component is positive (`dirichletStencil_eq_raw_of_pos`), remaining strictly along the inward ray $+v$ (`dirichletStencil_mem_pos_ray`, `dirichletStencil_inward_mem_openUnitSquare`), and preserving $[h, \sqrt{2}\,h]$ node separation (`dirichletStencil_step_norm_bounds_of_ge`, `dirichletStencil_step_norm_bounds_of_lt`, `min_hx_hy_le_norm_dirichletStencil_succ_sub`).

#### 2. Improved Weights monotonicity claim (Section 4.3, Property 1, `weights_open.tex:668-707`)

- **Source statement**: Property 1 asserts that if $r_0 = 1$, then $\alpha_k := I_1 / I_k$ satisfies $0 \le \alpha_k \le 1$ for every $1 \le k \le r$.
- **Note**: The proof applies Cauchy–Schwarz on each grid subinterval $[x_{i-1}, x_i]$ to $p_k'$ (`weights_open.tex:701`), substituting $p_k(x_i) = u_i$ for all $0 \le i \le r$ (valid only when $k = r$, whereas for $k < r$ the greedy stencil $X_k$ interpolates only $k + 1$ points) and equating $\min_{1 \le j \le r} (u_j - u_{j-1})^2$ with $I_1$ rather than $IS_1$ (`weights_open.tex:703`). Both the literal ratio $I_1 / I_k$ and the substencil ratio $IS_1 / I_k$ can strictly exceed $1$ for $1 < k < r$.
- **Lean counterexamples**: On every uniform grid $x_j = j h$ ($h > 0$) with $x_* = -h$:
  - `WeightsSWIW.lean` (`globalSmoothInd_one_div_two_gt_one` on `alphaLiteralCounterData` at $r = 4, k = 2$) proves $I_1 = 1$, $I_2 = 8/15$, and $I_1 / I_2 = 15/8 > 1$.
  - `WeightsSWIW.lean` (`minSubSmoothInd_one_div_two_gt_one` on `alphaMinSubCounterData` at $r = 6, k = 2$) proves $IS_1 = 25/49$, $I_2 = 20/49$, and $IS_1 / I_2 = 5/4 > 1$.
- **Formalization**: `minSubSmoothInd_one_le_globalSmoothInd_top` and `minSubSmoothInd_one_div_globalSmoothInd_top_mem` establish $0 \le IS_1 \le \frac{1}{r}\sum_{i=1}^r (u_i - u_{i-1})^2 \le I_r$ and $IS_1 / I_r \in [0, 1]$ unconditionally at $k = r$; `minSubSmoothInd_one_le_local_jiangShuInd` establishes $IS_1 \le I_k^{\mathrm{loc}}$ for all $1 \le k \le r$ when $I_k$ is integrated over $[x_{i_k}, x_{i_k+k}]$.

#### 3. Simple Weights asymptotic limit in Example 1 (Section 4.4, `weights_open.tex:784-786`, after Table 1)

- **Source statement**: For Example 1 with $s_1 = s_2 = 3$ and $r_0 = 2$, the prose states that $\omega_1, \omega_2$ converge to $(1 - (2/3)^3)^3$ as $h \to 0^+$.
- **Note**: The smoothness indicators integrate squared derivatives, so $IS_k / I_k \to (2/3)^2 = 4/9$ rather than $2/3$, and the outer map in Eq. (3) is $q \mapsto 1 - (1 - q^3)^3$. The exact limit is $1 - (1 - (4/9)^3)^3 = 1 - (665/729)^3$.
- **Lean verification**: `WeightsExample1.lean` proves `ex1_swWeight_tendsto` (convergence to $1 - (1 - (4/9)^3)^3$ whenever $0 \le \varepsilon(h) \le C h^3$) and `ex1_swWeight_limit_ne_paper` ($(1 - (2/3)^3)^3 \neq 1 - (1 - (4/9)^3)^3$). Because $1 - (665/729)^3 \in (0, 1)$, first-order accuracy decay holds as claimed (`WeightsExample1Rates.lean`: `ex1_sw_suboptimal_bounds`, `ex1_sw_not_third_order`).

#### 4. Unique Weight indicator ratio in Eq. (6) exceeding $1$ (Section 4.5, `weights_open.tex:953-962`)

- **Source statement**: Replacing $I_r$ by the substencil average $I_r^* := \frac{1}{r-r_0+1}\sum_{j=0}^{r-r_0} I_{r_0,j}$ (where $I_{r_0,j}$ integrates over $[x_j, x_{j+r_0}]$) in $\omega = 1 - (1 - (IS_{r_0}/I_r^*)^{s_1})^{s_2}$ is claimed to satisfy $0 \le \omega \le 1$ when $r_0 > 1$ without capping.
- **Note**: $IS_{r_0}$ (`minSubSmoothInd`) integrates $q_{r_0,j}^{(\ell)}$ over the global interval $[x_0, x_r]$ with factor $1/r$, whereas $I_r^*$ (`avgLocalSmoothInd`) averages `localSubSmoothInd` ($I_{r_0,j}$) integrated over $[x_j, x_{j+r_0}]$ with factor $1/r_0$. On polynomials of degree $\ge 2$, the wider integration interval makes $IS_{r_0} > I_r^*$ possible, so $\omega > 1$ for every $\varepsilon \ge 0$.
- **Lean counterexample**: `WeightsGlobal.lean` (`erratum4a_avgLocalSmoothInd`, `erratum4a_minSubSmoothInd`, `erratum4a_avgLocalSmoothInd_lt_minSubSmoothInd`, `erratum4a_uwWeight_gt_one`) proves that on $x_j = j h$ ($h > 0$), $u_j = x_j^2$, $r = 4, r_0 = 2$, $I_4^* = 24 h^4 < \frac{76}{3} h^4 = IS_2$ (hence $(IS_2 + \varepsilon)/(I_4^* + \varepsilon) > 1$ for all $\varepsilon \ge 0$), and $\omega = 361/324 > 1$ at $s_1 = 2, s_2 = 1, \varepsilon = 0$.
- **Formalization**: Replacing `minSubSmoothInd` by the matching local-interval minimum `minLocalSmoothInd` ($IS_{r_0}^{\mathrm{loc}} := \min_{0 \le j \le r-r_0} I_{r_0,j}$) yields `uwLocalExtrap`, which unconditionally satisfies $0 \le IS_{r_0}^{\mathrm{loc}} \le I_r^*$, $\omega \in [0, 1]$, and convex-combination bounds (`uwLocalExtrap_weight_mem_Icc`, `uwLocalExtrap_mem_Icc`).

#### 5. Unique Weight smooth convergence order for $k_0 \ge 2$ (Section 4.5, `weights_open.tex:964-967`)

- **Source statement**: Under $\exists k_0 \in \{1, \dots, r_0\}$ with $|u^{(k_0)}| \gg 0$ around the stencil, the UW approximation is claimed to satisfy $u_* = u(x_*) + \mathcal{O}(h^{r'+1})$ with $r' = \min\{s_2(r_0 - k_0 + 1), r\}$.
- **Note**: For the unperturbed ratio $\omega = 1 - (1 - (IS_{r_0}/I_r^*)^{s_1})^{s_2}$ (`weights_open.tex:961`, written without $\varepsilon$), when $k_0 \ge 2$ and $u'(x_0) = 0$ while $u''(x_0) \neq 0$, the shifted substencil indicators $I_{r_0, j}$ have distinct $j$-dependent $\Theta(h^4)$ leading coefficients, keeping $IS_{r_0}^{\mathrm{loc}} / I_r^*$ and $IS_{r_0} / I_r^*$ bounded away from $1$ as $h \to 0^+$. Thus $1 - \omega$ remains $\Theta(1)$, giving $\Theta(h^2)$ extrapolation error rather than $\mathcal{O}(h^5)$.
- **Lean counterexample**: `WeightsGlobal.lean` (`erratum4b_uwLocalExtrap_err`, `erratum4b_uwExtrap_err`) proves on $u(x) = x^2$, $x_j = j h$ ($h > 0$), $x_* = -h$, $r = 4, r_0 = 2, s_1 = 1, s_2 = 4, \varepsilon = 0$ ($k_0 = 2$ with $u'' = 2 \neq 0$) that `uwLocalExtrap` has exact error $(11/18)^4 h^2$ and `uwExtrap` has exact error $(1/18)^4 h^2$.
- **Formalization**: At $k_0 = 1$ ($u'(x_0) \neq 0$), `one_sub_uwRatio_le_of_contDiff` and `uwLocalExtrap_smooth_order_k1` prove the sharp rate $\mathcal{O}(h^{\min(s_2 + 1, r + 1)})$ for `uwLocalExtrap`.

#### 6. Global Average Weight (`GAW`) smooth exponent in Property 2 (Section 4.5.2, Property 2, `weights_open.tex:1047-1132`)

- **Source statement**: Property 2 states that if the stencil is $C^{r_0}$ with an $s$-th order zero derivative ($u^{(j)}(x_0) = 0$ for $0 < j \le s$, $u^{(s+1)}(x_0) \neq 0$), then $\rho = 1 - \mathcal{O}(\Delta x^{2 c_s})$ and $\omega = 1 - \mathcal{O}(\Delta x^{2 s_1 c_s})$ with $c_s = \max\{r_0 - s, 0\}$ (e.g. $1 - \rho = \mathcal{O}(h^4)$ when $s = 0, r_0 = 2$ and $1 - \rho = \mathcal{O}(h^2)$ when $s = 1, r_0 = 2$).
- **Note**: The proof posits $I_{r_0, j} = \Delta x^{2 s} C (1 + \mathcal{O}(\Delta x^{c_s}))$ with a $j$-independent constant $C$ (`weights_open.tex:1086-1088`), ignoring that each substencil $I_{r_0, j}$ integrates over the $j$-shifted interval $[x_j, x_{j+r_0}]$ rather than $[x_0, x_{r_0}]$. Expanding around $x_0$:
  - When $s = 0$ ($u'(x_0) \neq 0$), Taylor expansion gives $I_{r_0, j} = (u'(x_0))^2 h^2 + c_j h^3 + \dots$ with $j$-dependent $c_j \propto u'(x_0) u''(x_0)$, so pairwise differences scale as $\mathcal{O}(h^3)$ and $1 - \rho = \Theta(h^2)$ rather than $\mathcal{O}(h^{2 r_0})$.
  - When $s = 1$ ($u'(x_0) = 0, u''(x_0) \neq 0$), $I_{r_0, j}$ has a $j$-dependent $\Theta(h^4)$ leading term $(4 j^2 + 8 j + 28/3)(u''(x_0))^2 h^4$ when $r_0 = 2$, so $\rho$ converges to a constant strictly less than $1$ rather than $1 - \mathcal{O}(h^2)$.
- **Lean counterexamples**: `WeightsGlobal.lean` proves:
  - `erratum5a_gawRho_sq`: for $s = 1$ on $u(x) = x^2$ ($r = 4, r_0 = 2, m = 1, \varepsilon = 0$), $\rho = 1736/2475$ identically for all $h > 0$ ($1 - \rho = 739/2475$).
  - `erratum5b_gawRho_linear_sq`: for $s = 0$ on $u(x) = x + x^2$ ($r = 4, r_0 = 2, m = 1, \varepsilon = 0$), $1 - \rho \ge \frac{16}{675} h^2$ for all $h \in (0, 1/4)$.
- **Formalization**: `one_sub_gawRho_smooth_le`, `one_sub_gawWeight_smooth_le`, and `one_sub_gawWeight_contDiff_le` prove that for every $C^2$ function with $u'(x_0) \neq 0$ and every $\varepsilon \ge 0$, $1 - \rho = \mathcal{O}(h^2)$ and $1 - \omega = \mathcal{O}(h^{2 s_1})$ (preserving fifth-order $\mathcal{O}(h^5)$ WLS-GAW accuracy at the paper's parameter choice $s_1 = 2, r = 4$ in Section 5).

### Additional Boundary-Regime and Specialization Notes

- **Simple Weights smooth rate for $1 \le k < k_0$ (Section 4.2, `weights_open.tex:481-490`)**: Lines 488–490 state $\omega_k = 1 - \mathcal{O}(h^{s_2})$ under $\exists k_0 \in \{1, \dots, r_0\}$ with $|u^{(k_0)}| \gg 0$, while line 481 adds a small $\varepsilon > 0$ ($\varepsilon = 10^{-100}$) to prevent $0/0$. In `WeightsSWIW.lean`, `swCriticalPoint_minSubSmoothInd_eq_zero` and `swCriticalPoint_globalSmoothInd` show that on $u(t) = t^2$ with $x_j = (-1/2 + j)h$, $r = 4, r_0 = 2, x_* = (9/2)h$ ($k_0 = 2$), for the unperturbed Eq. (3) ($\varepsilon = 0$, or $\varepsilon = o(h^4)$), $IS_1 = 0$ and $I_1 = 36 h^4$, yielding $\omega_1 = 0$ identically; for a strictly positive constant $\varepsilon > 0$ held fixed as $h \to 0^+$, $(0 + \varepsilon)/(36 h^4 + \varepsilon) \to 1$, whereas in practical mesh regimes $h^4 \gg \varepsilon$, $\omega_1 \approx 0$. When $k_0 = 1$ ($u' \neq 0$), `swWeight_smooth_rate_of_quad_bounds` gives the sharp $\mathcal{O}(h^{s_2})$ rate.
- **Total-variation $\beta$ scaling beyond $r_0 = 1$ (Section 4.3, `weights_open.tex:622-666`)**: For general $r_0$, `tvBeta1D_smul` in `WeightsSWIW.lean` shows $\beta = (\frac{1}{n}\sum_{j=1}^n |u_j - u_{j-1}|)^{2 r_0}$ scales by $\mu^{2 r_0}$ under $u \mapsto \mu u$, whereas $IS_k, I_k$ scale by $\mu^2$. Exact scale invariance of $(IS_k + \kappa\beta)/(I_k + \kappa\beta)$ holds at $r_0 = 1$ (`iwSigmaBeta_smul_invariant_one`), matching line 663 ("for that case we will always use $r_0 = 1$"), and for arbitrary $r_0$ when using the parameterized formula $\beta = \lambda^2 h^{2 r_0}$ with $\lambda \mapsto \mu\lambda$ (`iwSigmaBeta_param_smul_invariant`).

## Source & Attribution

- **Title**: *High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on Complex Domains with Cartesian Meshes*
- **Author(s)**: Antonio Baeza, Pep Mulet, David Zorío
- **Copyright**: Copyright © 2025 Antonio Baeza, Pep Mulet, David Zorío (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17106 (`arXiv:2501.17106v1`); DOI: https://doi.org/10.1007/s10915-016-0188-7 (*Journal of Scientific Computing* **69**, 2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2501_17106.lean` and `Papers/arxiv_2501_17106/*.lean` reside inside `namespace Papers.arxiv_2501_17106` and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms and zero `sorry`s.

The formalization covers the compiled mathematical definitions, constructions, algebraic and analytic properties, asymptotic weight/error estimates, benchmark formulations, and source discrepancies in `weights_open.tex` (`arXiv:2501.17106v1`):

- **Section 2 (Numerical scheme)**: 2D hyperbolic conservation-law systems (`IsClassicalConservation2D`) and a bridge to weak conservation solutions (`NumericalAnalysis.FiniteVolume.IsWeakConservationSolution`).
- **Section 3 (Meshing procedure, Figure 1)**: 2D Cartesian grids, discrete computational domains, ghost-cell layers (`CartesianMesh2D.ghostCells`), nearest boundary points and normal orthogonality, normal-line mesh intersections, equally spaced Dirichlet normal stencils with $[h, \sqrt{2}\, h]$ node separation, and a sign repair for the Dirichlet stencil formula (`## Formalization Notes`).
- **Sections 4.1–4.6 (Weighted extrapolation & WLS)**: Greedy stencil selection and contiguity, weighted Lagrange extrapolation recurrence, modified Jiang–Shu global/substencil/local smoothness indicators, Simple Weights (`SW`), Improved Weights (`IW`) and TV-$\beta$ regularization, Property 1 counterexamples and Cauchy–Schwarz repairs, Benchmark Examples 1 and 2 (`SW` degradation vs `IW` and $\beta = h^2$ recovery), Unique Weight (`UW`) analysis and local repair, tuned $\lambda$-UW ($C^\infty$, strict monotonicity, $\pm\infty$ limits, accuracy preservation), Global Average Weight (`GAW`) and Property 2 counterexamples + sharp $\mathcal{O}(h^{2 s_1})$ smooth rates, rectangular Vandermonde WLS full column rank, normal-equation uniqueness, $(r + 1)$-order Taylor error bounds, the five-step `WLS-GAW` algorithm, and joint default-parameter non-vacuity on `(R, r, r_0, s_1, s_2, m) = (8, 4, 2, 2, 1, 2)`.
- **Section 5 (Numerical experiments)**: Analytic models, exact PDE/Rankine–Hugoniot/Lax-shock/Mach invariants, Carpenter RK3-TVD stage formulas and stability bounds, eight-segment complex domain (Figure 8) inflow/outflow partition, and canonical `CompressibleEuler` bridges for 1D linear advection, 1D Burgers, 1D Woodward–Colella blast waves, 2D advection, Double Mach Reflection, circular obstacles, and steady supersonic wedge flow. Empirical finite-difference solver runs and Schlieren figures are floating-point simulations rather than mathematical theorems; their governing equations, initial/boundary conditions, and structural invariants are formalized.

Verified statement and formula discrepancies from `arXiv:2501.17106v1`, together with compiling counterexamples and sharp amended theorems, are documented in `## Formalization Notes`.

## Module Map

| Module | Source sections | Main contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2501_17106` (`Papers/arxiv_2501_17106.lean`) | All | Root export module importing all 12 submodules |
| `Defs` (`Defs.lean`) | Sec. 4.1–4.6 | Greedy stencils (`greedyNextIdx`, `greedyStencil`, `greedyLeft`), `extrapPoly`, `weightedExtrapRec`, `weightedExtrap`, and Jiang–Shu global/substencil/local smoothness indicators |
| `WeightDefs` (`WeightDefs.lean`) | Sec. 4.2–4.6 | `swWeight`, `iwSigma`, `iwSigmaBeta`, `iwTau`, `iwRho`, `iwWeight`, `tvBeta1D`, `uwWeight`, `uwExtrap`, `uwLocalExtrap`, `tunedWeight`, `gawRho`, `gawWeight`, `vandermondeRect`, `wlsPolyCoeff`, `wlsExtrap`, `wlsCombinedExtrap`, `wlsGawExtrap`, `wlsTunedUwExtrap` |
| `Mesh` (`Mesh.lean`) | Sec. 3, Fig. 1 | `CartesianMesh2D`, `ghostCells`, `exists_nearest_frontier_point`, `inner_sub_tangent_eq_zero_of_nearest`, `normalLineIntersectX/Y` $[h, \sqrt{2} h]$ step bounds, `dirichletStencilRaw` counterexample, and `dirichletStencil` repair |
| `ConservationScalar` (`ConservationScalar.lean`) | Sec. 2, 5.1.1, 5.1.2, 5.2.1, Fig. 8 (`CDOK.pdf`) | `IsClassicalConservation2D` weak-solution bridge, 1D advection, Carpenter RK3-TVD boundary stages & stability, Burgers Lax shock, 2D advection on `squareDomain2D` & `complexDomain2D` with inflow/outflow partition |
| `EulerBenchmarks` (`EulerBenchmarks.lean`) | Sec. 5.1.3, 5.2.2–5.2.5 | 1D/2D Euler fluxes, `CompressibleEuler` bridges, Jacobian/eigenvalues, wall reflection, Woodward–Colella blast wave, Double Mach Reflection Mach 10 shock ratios, circles, supersonic $20^\circ$ triangle |
| `WeightsSWIW` (`WeightsSWIW.lean`) | Sec. 4.1–4.3, Prop. 1 | Greedy contiguity, `weightedExtrap_poly_eq`, `SW` rates & `swIssue_*` witness, Property 1 counterexamples & Cauchy–Schwarz repairs, `tvBeta1D_smul`, scale-invariance lemmas |
| `WeightsUniformGrid` (`WeightsUniformGrid.lean`) | Sec. 4.1–4.4 | Uniform boundary greedy stencils, Lebesgue constant bounds, Jiang–Shu indicator bounds, and five-step recursive error lemmas |
| `WeightsExample1` (`WeightsExample1.lean`) | Sec. 4.4 (Ex. 1) | Example 1 exact smoothness indicators, polynomial errors, and exact `SW` weight limit $1 - (1 - (4/9)^3)^3 \neq (1 - (2/3)^3)^3$ |
| `WeightsExample1Rates` (`WeightsExample1Rates.lean`) | Sec. 4.4 (Tables 1–2) | First-order `SW` degradation (`ex1_sw_suboptimal_bounds`, `ex1_sw_not_third_order`) and third-order `IW` recovery (`ex1_iw_third_order`) |
| `WeightsExample2` (`WeightsExample2.lean`) | Sec. 4.4 (Ex. 2, Tables 3–4) | Example 2 exact indicators, unregularized `IW` first-order decay (`ex2_iw_unreg_first_order`, `ex2_iw_not_third_order`), and $\beta = h^2$ third-order restoration (`ex2_iw_beta_third_order`) |
| `WeightsGlobal` (`WeightsGlobal.lean`) | Sec. 4.5, 4.5.1, 4.5.2, Prop. 2 | `UW` Eq. (6) counterexample, `uwLocalExtrap`, `k_0 = 2` vs `k_0 = 1` smooth order, $\lambda$-UW ($C^\infty$, strict antitone, $\pm\infty$ limits, $\mathcal{O}(\delta)$), and `GAW` Property 2 counterexamples & $\mathcal{O}(h^{2 s_1})$ smooth bounds |
| `WeightsWLS` (`WeightsWLS.lean`) | Sec. 4.6, Table 5 | `vandermondeRect` injectivity and normal-equation uniqueness, affine invariance, $(r+1)$-order Taylor error bounds, five-step `WLS-GAW` algorithm, and joint default-parameter non-vacuity |

## Canonical Libraries Reused

- **Mathlib**: `Lagrange.interpolate`, `Matrix.rectVandermonde`, `taylor_mean_remainder_lagrange_iteratedDeriv`, `EuclideanSpace ℝ (Fin 2)`, `ContDiff`, `intervalIntegral`.
- **PaperLib**: `TauCeti.PDE.{burgersFlux,rankineHugoniotSpeed,IsStrictLaxShock}`, `NumericalAnalysis.FiniteVolume.{IsWeakConservationSolution,isWeakConservationSolution_of_classical}`, `NumericalAnalysis.{shuOsherStages,shuOsherRK3Alpha,shuOsherRK3Beta,shuOsherRK3Tableau_isStageSolution,shuOsherRK3_strong_stability}`, `Matrix.{IsLeastSquaresSol,pinv,isLeastSquaresSol_pinv}`, `CompressibleEuler.{eulerPressureOfCons,eulerFlux,eulerAdmissibleSet,finToCons,consToFin,normalShockDensityRatio,normalShockPressureRatio}`.
