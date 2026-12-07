# Combinatorial Calabi Flow for Ideal Circle Pattern (`arXiv:2501.01678v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Shengyu Li and Zhigang Wang, *Combinatorial Calabi flow for ideal circle pattern*, Journal of Geometric Analysis (2025), covering every definition, lemma, and theorem in the paper with `0 sorry` and `0` megatheorems under standard Lean axioms.

## Formalization Notes

During the Lean 4 formalization of Shengyu Li and Zhigang Wang, *Combinatorial Calabi flow for ideal circle pattern* (`arXiv:2501.01678v2`, *Journal of Geometric Analysis* **35** (2025), Article 135), two domain/boundary subtleties were identified in auxiliary convexity lemmas in Sections 3 and 4. Neither issue affects the main theorems of the paper (Theorem A, Theorem 1, Theorem 2, Theorem 3, or Theorem 4), all of which hold unconditionally as stated and are proved in full under standard Lean axioms.

---

### 1. Lemma 7(ii): Omitted Interior / Openness Hypothesis

### Location in Source `.tex`
- File: `ideal-circle-pattern.tex`, Section 3.1, lines 393–399 (Lemma 7, citing Ge–Hua–Zhou [GHZ1, Lemma 2.8]):
  > Let $f$ be a smooth strictly convex function defined in a convex set $\Omega$ with a critical point $p\in \Omega$. Then the following properties hold:
  > (i) $p$ is the unique global minimum point of $f$.
  > (ii) If $\Omega$ is unbounded, then $\lim_{\|x\| \to +\infty} f(x)=+\infty$.

### Mathematical Issue
In the cited source (H. Ge, B. Hua, and Z. Zhou, *Circle patterns on surfaces of finite topological type*, Amer. J. Math. **143** (2021), 1397–1430, Lemma 2.8), $\Omega \subseteq \mathbb{R}^N$ is an **open** convex domain (or $p$ lies in the interior of $\Omega$), so a closed ball $\overline{B(p, r)} \subseteq \Omega$ surrounds the critical point $p$, allowing strict radial slope lower bounds in every direction on the sphere $S(p, r)$.

When "open convex domain" is relaxed to an arbitrary "convex set $\Omega \subset \mathbb{R}^N$", part (i) remains valid, but **part (ii) is false** if $p$ lies on the boundary of $\Omega$:
- Let $\Omega = \{(x, y) \in \mathbb{R}^2 \mid x > 0 \text{ and } y > 0\} \cup \{(0, 0)\} \subseteq \mathbb{R}^2$ and $p = (0, 0) \in \Omega$.
- $\Omega$ is convex and unbounded.
- Let $f : \mathbb{R}^2 \to \mathbb{R}$ be the $C^\infty$ function $f(x, y) = y^2 (1 + e^{-x})$.
- At $p = (0, 0)$, $Df(0, 0) = 0$. Moreover, $f$ is strictly convex on $\Omega$: its Hessian on the open quadrant $\{x > 0, y > 0\}$ has positive trace $y^2 e^{-x} + 2(1 + e^{-x}) > 0$ and determinant $2 y^2 e^{-x} (1 - e^{-x}) > 0$, while segments meeting $(0, 0)$ satisfy strict Jensen inequality directly from strict convexity of $t \mapsto t^2(1 + e^{-c t})$ for $c > 0$.
- Yet along the sequence $z_n = (n + 1, (n + 1)^{-1}) \in \Omega$, we have $\|z_n\| \ge n + 1 \to +\infty$ while
  $$f(z_n) = \frac{1 + e^{-(n+1)}}{(n+1)^2} \longrightarrow 0 = f(0, 0) \neq +\infty.$$

### Formalization in Lean 4
In [HyperbolicCalabiFlow.lean](Papers/arxiv_2501_01678/HyperbolicCalabiFlow.lean) (`namespace Papers.arxiv_2501_01678`):
1. **Counterexample refuting literal part (ii) without openness/interiority**:
   `not_lemma_3_4_1_without_interior` proves under standard Lean axioms that `lemma7CounterexampleDom` is convex and unbounded, `lemma7CounterexampleFn` is $C^\infty$, strictly convex on `lemma7CounterexampleDom`, and satisfies `HasFDerivAt lemma7CounterexampleFn 0 (0, 0)`, while exhibiting $z : \mathbb{N} \to \mathbb{R}^2$ in `lemma7CounterexampleDom` with $\|z_n\| \to +\infty$ and $f(z_n) \to 0$.
2. **Part (i) on arbitrary convex sets**:
   `strictConvexOn_unique_global_min` proves part (i) unconditionally on any convex set $\Omega$.
3. **Sharp repaired part (ii) on open convex sets and interior critical points**:
   `tendsto_atTop_of_strictConvexOn_open` and `tendsto_atTop_of_strictConvexOn_interior` prove $\lim_{\|x\|\to+\infty,\, x \in \Omega} f(x) = +\infty$ whenever $\Omega$ is an **open** convex set or $p \in \mathrm{int}(\Omega)$ (while affine-subspace coercivity applies when $p$ lies in the relative interior of an affine subspace, as in Lemma 8 below). Since $\mathbb{R}_-^V = (-\infty, 0)^V$ is open, Lemma 6 (`tendsto_hyperCalabiLambda_atTop`) follows unconditionally.

---

### 2. Lemma 8: Implicit Restriction to the Constant-Sum Hyperplane $\Upsilon_d$

### Location in Source `.tex`
- File: `ideal-circle-pattern.tex`, Section 4.1, lines 577–582 (Lemma 8, with $\Upsilon$, $\Psi$, and $\Lambda$ defined on $\Upsilon$ at lines 546–575):
  > In Euclidean background geometry, we have
  > $$\lim_{\|u\|\to+\infty}\Lambda(u)=+\infty.$$

### Mathematical Issue
In the Euclidean background geometry, discrete curvature is invariant under uniform scaling of radii, i.e., $K^E(u + s\mathbf{1}) = K^E(u)$ for every $s \in \mathbb{R}$. Consequently, when extended to ambient $\mathbb{R}^V$, the Lyapunov function $\Lambda^E(u) = \Psi^E(u) - \Psi^E(u^*) = \int_{u^*}^u \sum_{i \in V} (K_i^E - k_i)\,du_i$ satisfies $\Lambda^E(u^* + s\mathbf{1}) = 0$ along the entire unbounded line $\{u^* + s\mathbf{1} \mid s \in \mathbb{R}\} \subseteq \mathbb{R}^V$ (since $K_i^E(u^* + t\mathbf{1}) = K_i^E(u^*) = k_i$ for all $t \in \mathbb{R}$). Thus $\Lambda^E$ is only convex (not strictly convex) on ambient $\mathbb{R}^V$, and $\lim_{\|u\|\to+\infty} \Lambda^E(u) = +\infty$ holds **restricted to the affine hyperplane** $\Upsilon_d = \{u \in \mathbb{R}^V \mid \sum_{i \in V} u_i = d\}$ (which the authors introduce as the domain of $\Psi$ and $\Lambda$ immediately preceding Lemma 8 at lines 547–575).

### Formalization in Lean 4
In [EuclideanCalabiFlow.lean](Papers/arxiv_2501_01678/EuclideanCalabiFlow.lean) (`namespace Papers.arxiv_2501_01678`):
1. **Ambient scale-invariance sharpness**:
   `euclidCalabiLambda_add_const_eq_zero` proves $\Lambda^E(u^* + s\mathbf{1}) = 0$ for all $s \in \mathbb{R}$ together with $\|u^* + s\mathbf{1}\| \to +\infty$ as $s \to +\infty$, confirming that coercivity fails on ambient $\mathbb{R}^V$ without the hyperplane restriction $u \in \Upsilon_d$.
2. **Sharp hyperplane coercivity and compactness**:
   - `strictConvexOn_euclidCalabiLambda_on_hyperplane`: $\Lambda^E$ is strictly convex on $\Upsilon_d$.
   - `isCompact_euclidCalabiLambda_sublevel`: for every $c \in \mathbb{R}$, $\{u \in \Upsilon_d \mid \Lambda^E(u) \le c\}$ is compact (proved via the zero-sum linear subspace `zeroSumSubspace V` capturing $\Upsilon_d - u^*$).
   - `exists_norm_le_euclidCalabiLambda_on_hyperplane` and `tendsto_euclidCalabiLambda_atTop_on_hyperplane`: $\lim_{\|u\|\to+\infty,\, u \in \Upsilon_d} \Lambda^E(u) = +\infty$.
3. **Flow invariance**:
   `euclidCalabiFlowU_mem_hyperplane` proves that every Euclidean combinatorial Calabi flow trajectory starting at $u_0$ remains inside $\Upsilon_{\sum_i u_0(i)}$ for all $t \ge 0$, so Theorem 4 (`euclidCalabiFlowU_global_exp_convergence`) and Theorem 1 (`euclidCalabiFlowR_global_exp_convergence`) hold unconditionally for arbitrary initial radii $r_0 \in \mathbb{R}_+^V$.

## Source & Attribution

- **Original Paper**: Shengyu Li and Zhigang Wang, *Combinatorial Calabi flow for ideal circle pattern*, *Journal of Geometric Analysis* **35** (2025), Article 135.
- **Copyright**: Copyright (c) 2025 Shengyu Li and Zhigang Wang.
- **Preprint / DOI**: `arXiv:2501.01678v2` ([https://arxiv.org/abs/2501.01678](https://arxiv.org/abs/2501.01678)) | [https://doi.org/10.1007/s12220-025-01993-7](https://doi.org/10.1007/s12220-025-01993-7)
- **Source License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties.
- **Formalization Adaptation**: Adapted (AI-generated Lean 4 translation and formalization of mathematical statements and proofs) released under Apache 2.0 as part of Formal Papers. No endorsement by the original authors is implied.

## Architecture & Module Overview

### Reusable `PaperLib` Infrastructure

- `PaperLib.Geometry.DiscreteConformal.SurfaceCurvature`: Finite closed connected combinatorial triangulations $T = (V, E, F)$, Euler characteristic $\chi(M) = |V| - |E| + |F|$, discrete conformal curvature maps $K_i = 2\pi - \sum_{\triangle ijk \in F} \theta_i^{jk}$ for hyperbolic and Euclidean circle patterns with arbitrary exterior intersection angles $\Theta \in (0, \pi)^E$ satisfying condition `(C1)`, Euclidean scale invariance, and discrete Gauss–Bonnet $\sum_{i \in V} K_i^E(u) = 2\pi \chi(M)$.
- `PaperLib.Geometry.DiscreteConformal.SurfaceJacobian`: Symmetric discrete Laplace/Jacobian operator $L = \partial(K_1, \dots, K_V)/\partial(u_1, \dots, u_V)$ on closed triangulated surfaces, hyperbolic positive definiteness ($x^T L^H(u) x > 0$ for $x \neq 0$), Euclidean positive semidefiniteness with one-dimensional kernel $\mathbb{R}\mathbf{1}$ and strict positivity on $\Upsilon_0 = \{x \in \mathbb{R}^V \mid \sum_i x_i = 0\}$, $C^\infty$ regularity, and the Glickenstein–Thomas uniform degeneration lemma.

### Paper Modules (`Papers/arxiv_2501_01678/`)

- [Preliminaries.lean](Papers/arxiv_2501_01678/Preliminaries.lean): Thurston's construction, ideal angle condition `(C1)`, polyhedral surface metric realization predicates `ProducesHyperIdealMetric` and `ProducesEuclidIdealMetric`, curvature maps `hyperIdealCurvature` / `euclidIdealCurvature` (`Th`), attainable curvature sets `IsHyperAttainable` / `IsEuclidAttainable`, coordinate diffeomorphisms $u_i = \ln \tanh(r_i/2)$ and $u_i = \ln r_i$, Lemma 4, and Lemma 5.
- [TwoCircleTriangles.lean](Papers/arxiv_2501_01678/TwoCircleTriangles.lean): Geometric two-circle triangle configurations on the Lorentzian hyperboloid model $\mathcal{H}^2$ (`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))`) and Euclidean plane $\mathbb{R} \times \mathbb{R}$, existence and uniqueness up to ambient isometry (Lemma 1), inner-angle radius derivatives and symmetry identities (Lemma 2), and large-radius angle decay ($r_i > M \implies \vartheta_i < \varepsilon$, Lemma 3).
- [RayAsymptotics.lean](Papers/arxiv_2501_01678/RayAsymptotics.lean): Exact ray limits of hyperbolic and Euclidean ideal triangle angles as vertices diverge to $-\infty$, vertex-subset curvature sum limits $2\pi|A| - 2\sum_{e \in E,\, \partial e \cap A \neq \emptyset} \Theta(e)$, and sequential properness of the curvature maps.
- [BobenkoSpringborn.lean](Papers/arxiv_2501_01678/BobenkoSpringborn.lean): Variational potential functions, global injectivity, variational coercivity and surjectivity on attainable polytopes, and the complete standard-Lean-axiom proof of Theorem A (`bobenko_springborn`).
- [HyperbolicCalabiFlow.lean](Papers/arxiv_2501_01678/HyperbolicCalabiFlow.lean): Uniform-in-neighbor Lemma 3 (`exists_radius_hyperTwoCircleAngle_lt_uniform`), strict convexity and coercivity of $\Lambda^H$ on $\mathbb{R}_-^V$ (Lemma 6), sharp analysis (`tendsto_atTop_of_strictConvexOn_open`, `tendsto_atTop_of_strictConvexOn_interior`) and explicit $\mathbb{R}^2$ boundary counterexample for Lemma 7 (`not_lemma_3_4_1_without_interior`), global forward existence in $u$-coordinates (Theorem 2), exponential convergence via combinatorial Calabi energy dissipation (Theorem 3), and the hyperbolic $r$-coordinate flow theorem (Theorem 1, hyperbolic branch).
- [EuclideanCalabiFlow.lean](Papers/arxiv_2501_01678/EuclideanCalabiFlow.lean): Equivalence of $r$-coordinate and $u$-coordinate Euclidean combinatorial Calabi flows, invariance of $\Upsilon_{d_0} = \{u \in \mathbb{R}^V \mid \sum_i u_i = d_0\}$, strict convexity and coercivity of $\Lambda^E$ on $\Upsilon_d$ together with ambient scale-invariance sharpness (Lemma 8), global existence and exponential convergence in $u$-coordinates (Theorem 4) and $r$-coordinates (Theorem 1, Euclidean branch + combined Theorem 1 `combinatorial_calabi_flow_ideal_circle_pattern`), and explicit non-stationary flow witnesses on the regular tetrahedron.
- [Formalization Notes](#formalization-notes): Detailed documentation of two mathematical boundary/domain subtleties in Lemmas 7 and 8, their formal counterexample/sharpness proofs, and their sharp amended formulations.

## Paper-to-Lean Correspondence

| Paper Item | `.tex` Location | Formalized Lean Declarations (`namespace Papers.arxiv_2501_01678`) | Module |
|:--- |:--- |:--- |:--- |
| Definition 1 & `(C1)` | Sec. 1.1, ll. 132–166 | `IsIdealCirclePattern`, `ProducesHyperIdealMetric`, `ProducesEuclidIdealMetric`, `producesHyperIdealMetric_iff`, `producesEuclidIdealMetric_iff` | [Preliminaries.lean](Papers/arxiv_2501_01678/Preliminaries.lean) |
| Theorem A (Bobenko–Springborn) | Sec. 1.2, ll. 206–231 | `bobenko_springborn`, `existsUnique_radius_hyperIdealCurvature_eq`, `exists_radius_euclidIdealCurvature_eq`, `existsUnique_radius_euclidIdealCurvature_eq_of_sum_log_eq` | [BobenkoSpringborn.lean](Papers/arxiv_2501_01678/BobenkoSpringborn.lean) |
| Theorem 1 (Main $r$-flow) | Sec. 1.3, ll. 250–252 | `combinatorial_calabi_flow_ideal_circle_pattern`, `hyperCalabiFlowR_global_exp_convergence`, `euclidCalabiFlowR_global_exp_convergence` | [HyperbolicCalabiFlow.lean](Papers/arxiv_2501_01678/HyperbolicCalabiFlow.lean), [EuclideanCalabiFlow.lean](Papers/arxiv_2501_01678/EuclideanCalabiFlow.lean) |
| Non-stationary witnesses | Sec. 1.3 / Thm. 1 | `tetrahedron_hyperCalabiFlow_witness`, `tetrahedron_euclidCalabiFlow_witness` | [EuclideanCalabiFlow.lean](Papers/arxiv_2501_01678/EuclideanCalabiFlow.lean) |
| Lemma 1 (2-circle triangle) | Sec. 2, ll. 260–262 | `exists_hyperTwoCircleConfig`, `hyperTwoCircleConfig_unique_up_to_isometry`, `exists_euclidTwoCircleConfig`, `euclidTwoCircleConfig_unique_up_to_isometry` | [TwoCircleTriangles.lean](Papers/arxiv_2501_01678/TwoCircleTriangles.lean) |
| Lemma 2 (Angle derivatives) | Sec. 2, ll. 278–290 | `deriv_hyperTwoCircleAngle_left_neg`, `sinh_mul_deriv_hyperTwoCircleAngle_symm`, `deriv_euclidTwoCircleAngle_left_neg`, `mul_deriv_euclidTwoCircleAngle_symm` | [TwoCircleTriangles.lean](Papers/arxiv_2501_01678/TwoCircleTriangles.lean) |
| Lemma 3 (Large-radius angle) | Sec. 2, ll. 295–297 | `exists_radius_hyperTwoCircleAngle_lt`, `exists_radius_hyperTwoCircleAngle_lt_uniform`, `exists_radius_hyperIdealCurvature_gt` | [TwoCircleTriangles.lean](Papers/arxiv_2501_01678/TwoCircleTriangles.lean), [HyperbolicCalabiFlow.lean](Papers/arxiv_2501_01678/HyperbolicCalabiFlow.lean), [Preliminaries.lean](Papers/arxiv_2501_01678/Preliminaries.lean) |
| Lemma 4 (Jacobian $L$) | Sec. 2, ll. 325–335 | `hyperIdealJacobian_isSymm`, `hyperIdealJacobian_posDef`, `euclidIdealJacobian_isSymm`, `euclidIdealJacobian_quadForm_pos_on_hyperplane`, `euclidIdealJacobian_mulVec_eq_zero_iff` | [Preliminaries.lean](Papers/arxiv_2501_01678/Preliminaries.lean) |
| Lemma 5 (Degeneration bound) | Sec. 2, ll. 343–349 | `exists_radius_glickensteinThomas_bound` | [Preliminaries.lean](Papers/arxiv_2501_01678/Preliminaries.lean) |
| Lemma 6 ($\Lambda^H$ properness) | Sec. 3.1, ll. 386–390 | `strictConvexOn_hyperCalabiLambda`, `exists_norm_le_hyperCalabiLambda`, `tendsto_hyperCalabiLambda_atTop` | [HyperbolicCalabiFlow.lean](Papers/arxiv_2501_01678/HyperbolicCalabiFlow.lean) |
| Lemma 7 (Convex coercivity) | Sec. 3.1, ll. 393–399 | `strictConvexOn_unique_global_min`, `tendsto_atTop_of_strictConvexOn_open`, `tendsto_atTop_of_strictConvexOn_interior`, `not_lemma_3_4_1_without_interior` (formalization note counterexample) | [HyperbolicCalabiFlow.lean](Papers/arxiv_2501_01678/HyperbolicCalabiFlow.lean) |
| Theorem 2 ($u$-flow existence) | Sec. 3.2, ll. 415–417 | `hyperCalabiFlowU_global_existence` | [HyperbolicCalabiFlow.lean](Papers/arxiv_2501_01678/HyperbolicCalabiFlow.lean) |
| Theorem 3 ($u$-flow convergence) | Sec. 3.3, ll. 492–495 | `hyperCalabiFlowU_exp_convergence` | [HyperbolicCalabiFlow.lean](Papers/arxiv_2501_01678/HyperbolicCalabiFlow.lean) |
| Lemma 8 ($\Lambda^E$ on $\Upsilon_d$) | Sec. 4.1, ll. 577–582 | `exists_norm_le_euclidCalabiLambda_on_hyperplane`, `tendsto_euclidCalabiLambda_atTop_on_hyperplane`, `euclidCalabiLambda_add_const_eq_zero` (ambient sharpness) | [EuclideanCalabiFlow.lean](Papers/arxiv_2501_01678/EuclideanCalabiFlow.lean) |
| Theorem 4 (Euclidean $u$-flow) | Sec. 4.2, ll. 587–590 | `euclidCalabiFlowU_global_exp_convergence` | [EuclideanCalabiFlow.lean](Papers/arxiv_2501_01678/EuclideanCalabiFlow.lean) |

## Formalization Context

See [Formalization Notes](#formalization-notes) for full mathematical details:

1. **Lemma 7(ii) (Section 3.1, lines 393–399)**: When quoting Lemma 2.8 of Ge–Hua–Zhou (which requires an *open* convex domain $\Omega \subseteq \mathbb{R}^N$), the paper states "a smooth strictly convex function defined in a convex set $\Omega$". If the critical point $p \in \Omega$ lies on the boundary of $\Omega$, radial rays from $p$ can immediately exit $\Omega$ and $\lim_{\|x\|\to+\infty} f(x) = +\infty$ fails; this is shown not to hold as stated by `not_lemma_3_4_1_without_interior` on $\Omega = \{(x, y) \in \mathbb{R}^2 \mid x > 0 \wedge y > 0\} \cup \{(0, 0)\}$ with $f(x, y) = y^2(1 + e^{-x})$ and $p = (0, 0)$. The sharp repairs hold both on open convex sets (`tendsto_atTop_of_strictConvexOn_open`) and when $p \in \mathrm{int}(\Omega)$ (`tendsto_atTop_of_strictConvexOn_interior`). Both paper applications (Lemma 6 on open $\mathbb{R}_-^V$ via `tendsto_atTop_of_strictConvexOn_open`, and Lemma 8 on the affine subspace $\Upsilon_d$ via `isCompact_euclidCalabiLambda_sublevel`) have $p$ in the relative interior and hold unconditionally.
2. **Lemma 8 (Section 4.1, lines 577–582)**: The limit $\lim_{\|u\|\to+\infty} \Lambda^E(u) = +\infty$ holds on each constant-sum affine hyperplane $\Upsilon_d = \{u \in \mathbb{R}^V \mid \sum_{i\in V} u_i = d\}$ (`tendsto_euclidCalabiLambda_atTop_on_hyperplane`, matching the domain $\Upsilon$ introduced at lines 546–575), whereas on ambient $\mathbb{R}^V$ scale invariance yields $\Lambda^E(u^* + s\mathbf{1}) = 0$ for all $s \in \mathbb{R}$ (`euclidCalabiLambda_add_const_eq_zero`). Because the Euclidean combinatorial Calabi flow preserves $\Upsilon_{d_0}$ (`euclidCalabiFlowU_mem_hyperplane`), Theorem 4 and Theorem 1 are unaffected.
