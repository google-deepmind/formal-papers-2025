# Region of Attraction Estimate Learning and Verification for Nonlinear Systems using Neural-Network-based Lyapunov Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Adel Bechihi** and **Aristotelis Kapnopoulos**, *"Region of Attraction Estimate Learning and Verification for Nonlinear Systems using Neural-Network-based Lyapunov Functions"* (`arXiv:2511.11026v1`, 2025).

## Formalization Notes

The notes below record two mathematical discrepancies encountered while formalizing the compiled
source `root.tex` (`arXiv:2511.11026v1`) of Adel Bechihi and
Aristotelis Kapnopoulos, *"Region of Attraction Estimate Learning and Verification for Nonlinear
Systems using Neural-Network-based Lyapunov Functions"*. Each item cites the exact location in
`arXiv:2511.11026v1`, describes the mathematical issue under the paper's standing assumptions,
points to a compiling Lean counterexample on genuine Euclidean and neural-Lyapunov carriers, and
identifies the sharp amended statements proved in `Papers/arxiv_2511_11026/LossAndRoA.lean`.

---

### 1. Sublevel Compactness and Critical-Level Boundary Attainment in Theorem 3

- **Source location (`arXiv:2511.11026v1`)**: Section III-A.2, Theorem 3
  (`root.tex`, lines 187–201), referencing $c_{\max}$ in equation (4)
  (lines 139–142).
- **Compiled statement**: Let $V_\theta : \mathcal{D} \to \mathbb{R}$ be continuously differentiable
  on a domain $\mathcal{D} \subset \mathbb{R}^n$ containing the origin, with $V_\theta(0) = 0$ and
  $V_\theta(x) > 0$ for all $x \neq 0$. For the system $\dot{x} = f(x)$, define
  $$\hat{\mathcal{R}} = \{x \in \mathcal{D} \mid \forall y \in \mathcal{D} \setminus \{0\},\, V_\theta(y) \le V_\theta(x) \Rightarrow \dot{V}_\theta(y) < 0\} \cup \{0\}.$$
  Theorem 3 claims that (a) $\hat{\mathcal{R}}$ is positively invariant and is contained in the
  region of attraction $\mathcal{R}$ of the origin, and (b) $\hat{\mathcal{R}}$ coincides with
  $\Omega_{c_{\max}} = \{x \in \mathcal{D} \mid V_\theta(x) \le c_{\max}\}$, where
  $c_{\max} = \sup\{c > 0 \mid \forall x \in \Omega_c \setminus \{0\},\, \dot{V}_\theta(x) < 0\}$.
- **Note**:
  1. *Bounded domains without sublevel compactness*: Unlike Corollary 1 (line 134),
     which explicitly assumes $\Omega_c \subset \mathcal{D}$ is compact, Theorem 3 omits
     compactness of the sublevel sets $\Omega_{V_\theta(x)} \subset \mathcal{D}$. On a proper open
     domain $\mathcal{D} \subsetneq \mathbb{R}^n$ (even for a composite neural Lyapunov function
     $V_\theta$ from equation (5) whose sublevel sets in $\mathbb{R}^n$ are compact ellipses), a
     sublevel set $\Omega_{c_0} = \{y \in \mathcal{D} \mid V_\theta(y) \le c_0\}$ that meets
     $\partial \mathcal{D}$ is not compact in $\mathcal{D}$: trajectories starting in
     $\hat{\mathcal{R}}$ with strictly decreasing $V_\theta(x(t))$ can swing into larger Euclidean
     norms along elongated level curves and exit $\mathcal{D}$ in finite time.
  2. *Non-attainment of the supremum $c_{\max}$ on compact sublevel sets*: When sublevel sets are
     compact in $\mathcal{D}$ and $0 < c_{\max} < \infty$, continuity of $V_\theta$ and
     $\dot{V}_\theta$ implies that $\dot{V}_\theta$ cannot be strictly negative everywhere on the
     compact boundary $V_\theta^{-1}(c_{\max})$ (otherwise a neighborhood of
     $\Omega_{c_{\max}}$ would also satisfy $\dot{V}_\theta < 0$, contradicting the supremum
     definition of $c_{\max}$). Hence there exists $y_* \in \mathcal{D} \setminus \{0\}$ with
     $V_\theta(y_*) = c_{\max}$ and $\dot{V}_\theta(y_*) = 0$. Consequently, the supremum in
     equation (4) is not attained, $\hat{\mathcal{R}}$ equals the strict sublevel set
     $\{x \in \mathcal{D} \mid V_\theta(x) < c_{\max}\}$ rather than the closed sublevel set
     $\Omega_{c_{\max}} = \{x \in \mathcal{D} \mid V_\theta(x) \le c_{\max}\}$, and points on the
     critical level $V_\theta(x) = c_{\max}$ (such as a non-zero equilibrium on the stability
     boundary) belong to $\Omega_{c_{\max}}$ but neither to $\hat{\mathcal{R}}$ nor to the region of
     attraction $\mathcal{R}$.
- **Lean counterexamples**:
  - [`Papers.arxiv_2511_11026.counterexample_roaHat_bounded_domain_not_invariant`](Papers/arxiv_2511_11026/LossAndRoA.lean#L426-L576):
    On the open square $\mathcal{D} = (-1, 1)^2 = \{x \in \mathbb{R}^2 \mid |x_0| < 1 \land |x_1| < 1\}$,
    for the smooth linear Hurwitz system $f(x_0, x_1) = (-x_0 + 10 x_1, -x_1)$ and the
    positive-definite composite neural Lyapunov candidate $V_\theta(x) = x_0^2 + 100 x_1^2$
    (`neuralLyapunov 0 (Matrix.diagonal ![1, 100])`), the orbital derivative satisfies
    $\dot{V}_\theta(y) = -2(y_0 - 5 y_1)^2 - 150 y_1^2 < 0$ everywhere on $\mathbb{R}^2 \setminus \{0\}$,
    so $\hat{\mathcal{R}} = \mathcal{D}$. However, the trajectory starting at
    $x_0 = (1/2, 1/2) \in \hat{\mathcal{R}}$ reaches $x_0(1/2) = 3 e^{-1/2} > 1$ at $t = 1/2$ and
    exits $\mathcal{D}$.
  - [`Papers.arxiv_2511_11026.counterexample_roaHat_ne_sublevelSet_maxAdmissibleLevel`](Papers/arxiv_2511_11026/LossAndRoA.lean#L583-L753):
    On $\mathcal{D} = \mathbb{R}$, for the smooth cubic system $f(x) = -x(1 - x^2)$ (Hurwitz
    linearization $f'(0) = -1 < 0$) and the composite neural Lyapunov function
    $V_\theta(x) = x^2$ (`neuralLyapunov` with $P_\theta = 1 \succ 0$), every sublevel set is
    compact, $c_{\max} = 1$, $\hat{\mathcal{R}} = (-1, 1) = \{x \mid V_\theta(x) < c_{\max}\}$, and
    $\Omega_{c_{\max}} = [-1, 1]$. The boundary point $x = 1 \in \Omega_{c_{\max}}$ is a fixed point
    ($f(1) = 0$), so $1 \notin \hat{\mathcal{R}}$ and $1 \notin \mathcal{R}$.
- **Amended Lean theorems**:
  - [`Papers.arxiv_2511_11026.roaHat_eq_singleton_zero_union_biUnion`](Papers/arxiv_2511_11026/LossAndRoA.lean#L208-L225):
    Unconditional identity $\hat{\mathcal{R}} = \{0\} \cup \bigcup_{c \in \mathcal{A}} \Omega_c$,
    where $\mathcal{A} = \{c > 0 \mid \forall y \in \Omega_c \setminus \{0\},\, \dot{V}_\theta(y) < 0\}$.
  - [`Papers.arxiv_2511_11026.strictSublevel_maxAdmissibleLevel_subset_roaHat`](Papers/arxiv_2511_11026/LossAndRoA.lean#L228-L237)
    and [`Papers.arxiv_2511_11026.roaHat_subset_sublevelSet_maxAdmissibleLevel`](Papers/arxiv_2511_11026/LossAndRoA.lean#L241-L257):
    Sandwich inclusion $\{x \in \mathcal{D} \mid V_\theta(x) < c_{\max}\} \subseteq \hat{\mathcal{R}} \subseteq \Omega_{c_{\max}}$.
  - [`Papers.arxiv_2511_11026.maxAdmissibleLevel_not_mem_of_isCompact_outer_sublevel`](Papers/arxiv_2511_11026/LossAndRoA.lean#L297-L359)
    and [`Papers.arxiv_2511_11026.roaHat_eq_strictSublevel_of_not_mem`](Papers/arxiv_2511_11026/LossAndRoA.lean#L262-L280):
    When an outer sublevel set is compact, $c_{\max} \notin \mathcal{A}$ and
    $\hat{\mathcal{R}} = \{x \in \mathcal{D} \mid V_\theta(x) < c_{\max}\}$.
  - [`Papers.arxiv_2511_11026.isPositivelyInvariant_roaHat_and_subset_roa`](Papers/arxiv_2511_11026/LossAndRoA.lean#L365-L395)
    and [`Papers.arxiv_2511_11026.neuralLyapunov_roaHat_invariant_and_subset_roa`](Papers/arxiv_2511_11026/LossAndRoA.lean#L401-L416):
    Positive invariance of $\hat{\mathcal{R}}$ and inclusion $\hat{\mathcal{R}} \subseteq \mathcal{R}$
    whenever each sublevel set $\Omega_{V_\theta(x)}$ ($x \in \hat{\mathcal{R}} \setminus \{0\}$) is
    compact in $\mathcal{D}$ (which holds automatically on $\mathcal{D} = \mathbb{R}^n$ for every
    positive-definite `neuralLyapunov` candidate).

---

### 2. Quantifier Duality in the Discrete Cardinality Expression for $\mathrm{card}(\hat{\mathcal{R}}_{\mathcal{G}})$

- **Source location (`arXiv:2511.11026v1`)**: Section III-A.2, unnumbered display between line 211
  and equation (6) (`root.tex`, lines 205–216).
- **Compiled statement**: For a finite grid $\mathcal{G} = \{x_1, \dots, x_N\} \subset \mathcal{D}$
  excluding the origin, the discrete RoA estimate is defined on line 206 by
  $$\hat{\mathcal{R}}_{\mathcal{G}} = \{x_i \in \mathcal{G} \mid \forall x_j \in \mathcal{G},\, V_\theta(x_j) \le V_\theta(x_i) \Rightarrow \dot{V}_\theta(x_j) < 0\}.$$
  Lines 212–216 express its cardinality as
  $$\mathrm{card}(\hat{\mathcal{R}}_{\mathcal{G}}) = \mathrm{card}(\mathcal{G}) - \sum_{i=1}^N \left(\min_{j=1:N} \left[\min\left(\mathbb{I}(V_\theta(x_i) \ge V_\theta(x_j)),\, \mathbb{I}(\dot{V}_\theta(x_j) \ge 0)\right)\right]\right).$$
- **Note**: A point $x_i \in \mathcal{G}$ fails to belong to
  $\hat{\mathcal{R}}_{\mathcal{G}}$ if and only if there *exists* at least one grid point
  $x_j \in \mathcal{G}$ such that $V_\theta(x_i) \ge V_\theta(x_j)$ and
  $\dot{V}_\theta(x_j) \ge 0$. For the conjunction of two indicator functions,
  $\mathbb{I}(V_\theta(x_i) \ge V_\theta(x_j) \land \dot{V}_\theta(x_j) \ge 0) =
  \min(\mathbb{I}(V_\theta(x_i) \ge V_\theta(x_j)),\, \mathbb{I}(\dot{V}_\theta(x_j) \ge 0))$,
  the existential quantifier $\exists j \in \{1, \dots, N\}$ over `{0, 1}`-valued indicators is represented
  by $\max_{j=1:N}$ rather than $\min_{j=1:N}$. Writing $\min_{j=1:N}$ tests whether *every*
  $x_j \in \mathcal{G}$ simultaneously satisfies $V_\theta(x_j) \le V_\theta(x_i)$ and
  $\dot{V}_\theta(x_j) \ge 0$, which vanishes whenever $\mathcal{G}$ contains at least one point
  where $\dot{V}_\theta < 0$.
- **Lean counterexample**:
  - [`Papers.arxiv_2511_11026.counterexample_card_discreteRoaHat_paper_inf'`](Papers/arxiv_2511_11026/LossAndRoA.lean#L1046-L1130):
    On a two-point 1D grid $\mathcal{G} = \{1/2, 2\} \subset \mathbb{R} \setminus \{0\}$ with the
    composite neural Lyapunov function $V_\theta(x) = x^2$ (`neuralLyapunov` with $P_\theta = 1
    \succ 0$) and the smooth bistable cubic system $f(x) = -x + x^3$ (Hurwitz linearization
    $f'(0) = -1 < 0$, with $\dot{V}_\theta(1/2) = -3/8 < 0$ and $\dot{V}_\theta(2) = 24 \ge 0$),
    one has $\hat{\mathcal{R}}_{\mathcal{G}} = \{1/2\}$ so
    $\mathrm{card}(\hat{\mathcal{R}}_{\mathcal{G}}) = 1$, whereas the printed $\min_j$ expression
    evaluates to $2 - (0 + 0) = 2 \neq 1$.
- **Amended Lean theorems**:
  - [`Papers.arxiv_2511_11026.card_discreteRoaHat_eq_sub_sum_sup`](Papers/arxiv_2511_11026/LossAndRoA.lean#L902-L944)
    and [`Papers.arxiv_2511_11026.card_discreteRoaHat_real_eq_sub_sum_sup'`](Papers/arxiv_2511_11026/LossAndRoA.lean#L948-L998):
    Replacing the outer $\min_{j=1:N}$ by $\max_{j=1:N}$ (`Finset.sup` / `Finset.sup'`) gives the
    exact identity
    $$\mathrm{card}(\hat{\mathcal{R}}_{\mathcal{G}}) = \mathrm{card}(\mathcal{G}) - \sum_{x_i \in \mathcal{G}} \max_{x_j \in \mathcal{G}} \min\left(\mathbb{I}(V_\theta(x_i) \ge V_\theta(x_j)),\, \mathbb{I}(\dot{V}_\theta(x_j) \ge 0)\right).$$
  - [`Papers.arxiv_2511_11026.card_discreteRoaHat_real_eq_sum_inf'_max`](Papers/arxiv_2511_11026/LossAndRoA.lean#L1003-L1041):
    Dually, keeping $\min_{j=1:N}$ as the outer reduction directly counts valid grid points via
    $$\mathrm{card}(\hat{\mathcal{R}}_{\mathcal{G}}) = \sum_{x_i \in \mathcal{G}} \min_{x_j \in \mathcal{G}} \max\left(\mathbb{I}(V_\theta(x_i) < V_\theta(x_j)),\, \mathbb{I}(\dot{V}_\theta(x_j) < 0)\right).$$

## Source & Attribution

- **Title**: *Region of Attraction Estimate Learning and Verification for Nonlinear Systems using Neural-Network-based Lyapunov Functions*
- **Author(s)**: Adel Bechihi, Aristotelis Kapnopoulos
- **Copyright**: Copyright © 2025 Adel Bechihi, Aristotelis Kapnopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11026 (`arXiv:2511.11026v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, Taylor and spectral bounds, verification soundness theorems, and benchmark dynamical systems in `arXiv:2511.11026v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2511_11026` on the Euclidean state space `EuclideanSpace ℝ (Fin n)`. No custom axioms or external `megatheorem` declarations are used.

The paper's empirical numerical workflows (Adam gradient-descent training iterations on $50 \times 50$ grids and external `dReal` solver run logs in Section IV) are experimental evaluations; their mathematical specifications and verification guarantees—including the exact dynamical equations, equilibria, linearizations, Hurwitz stability, closed-form Lyapunov matrices $P_1$, unstable equilibrium obstructions, and end-to-end certified neural-Lyapunov region-of-attraction existence theorems for both the reverse-time Van der Pol oscillator and the quartic interaction system—are proved in full.

## Module Architecture

| Module | Lines | Source Section | Description |
|:--- | ---: |:--- |:--- |
| `Papers/arxiv_2511_11026.lean` | 133 | Umbrella | Top-level re-export and mathematical overview |
| [`Papers/arxiv_2511_11026/Preliminaries.lean`](Papers/arxiv_2511_11026/Preliminaries.lean) | 1,257 | Section II | Autonomous ODE solutions from arbitrary initial times $t_0$, positive invariance, Lyapunov and asymptotic stability, Jacobian matrices, Lie derivatives, Theorem 1 (Lyapunov's indirect method), Definition 1 (region of attraction $\mathcal{R}$), Theorem 2 (Lyapunov's direct method), Corollary 1 (compact sublevel RoA inner estimates $\Omega_c \subseteq \mathcal{R}$), and maximal admissible level $c_{\max}$ |
| [`Papers/arxiv_2511_11026/Candidate.lean`](Papers/arxiv_2511_11026/Candidate.lean) | 765 | Section III-A.1 | Hermitian extreme eigenvalues $\lambda_{\min}, \lambda_{\max}$, Rayleigh quotients, $\ell^2$ operator norm identity, general one-hidden-layer feed-forward network $\varphi_\theta$, composite Lyapunov candidate $V_\theta(x) = \|\varphi_\theta(x) - \varphi_\theta(x_e)\|^2 + (x - x_e)^\top P_\theta (x - x_e)$, output-bias invariance, positive definiteness by design, sublevel compactness, scalar $\tanh$ specialization at $x_e = 0$, $C^\infty$ smoothness, and exact Fréchet derivatives |
| [`Papers/arxiv_2511_11026/LossAndRoA.lean`](Papers/arxiv_2511_11026/LossAndRoA.lean) | 1,223 | Sections III-A.2 & III-B | Continuous RoA estimate $\hat{\mathcal{R}}$ (`roaHat`), Theorem 3 level-set characterizations and sublevel-compactness invariance/RoA theorem, discrete grid RoA $\hat{\mathcal{R}}_{\mathcal{G}}$ (`discreteRoaHat`), boolean indicator cardinality identities, loss function $\mathcal{L}(\theta) = -\mathrm{card}(\hat{\mathcal{R}}_{\mathcal{G}})$ (`roaLoss`), margin-reinforced discrete RoA (`discreteRoaHatMargin`), and constructive counterexamples for the two Section III-A.2 statement discrepancies |
| [`Papers/arxiv_2511_11026/OriginAndVerification.lean`](Papers/arxiv_2511_11026/OriginAndVerification.lean) | 1,490 | Section III-C | Dynamics remainder $g(x) = f(x) - A x$, ray and ball smoothness constants $C_f, C_g$, Taylor bounds $\|f(x)\| \le C_f \|x\|$ and $\|g(x)\| \le C_g \|x\|^2$, $\tanh$ neural Taylor remainders $r(x), s(x)$ with sharp $2/5, 4/5$ and $\|W_2\| \|W_1\|^2$ bounds, Lyapunov solution $A^\top P_1 + P_1 A = -I$, threshold $\underline{\alpha}$, matrix $P_\theta = \alpha P_1 - W_1^\top D W_2^\top W_2 D W_1 \succ 0$, orbital remainder $\rho(x)$, strict decay radius $\varepsilon = \min(\delta, \varepsilon_\delta)$ on $\mathcal{B}_\varepsilon$, $\ell_\infty$ hypercubes $\mathcal{C}_\gamma(x_i)$, SMT violation formula $\Phi(x)$, level-closed grid pruning, and end-to-end continuous RoA verification soundness |
| [`Papers/arxiv_2511_11026/Examples.lean`](Papers/arxiv_2511_11026/Examples.lean) | 998 | Section IV | Standard and general quadratic Lyapunov baselines $V(x) = x^\top P x$, reverse-time Van der Pol oscillator (`vanDerPolReverse`), and quartic interaction system (`quarticInteraction`) with exact Jacobians, Hurwitz stability, closed-form $P_1$, unstable equilibrium eigenvalue and RoA-exclusion theorems, and certified neural-Lyapunov RoA estimates |

## Section-by-Section Source Correspondence

| Source Item (`root.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Eq. (1) (lines 99–103) | `IsSolutionFrom`, `IsPositivelyInvariant`, `IsLyapunovStable`, `IsAsymptoticallyStable` |
| Theorem 1 (lines 105–108) | `jacobianMatrix`, `isHurwitzStable_iff_charpoly_roots_re_neg`, `lyapunov_indirect_method`, `lyapunov_indirect_method_of_eigenvalues` |
| Definition 1 (lines 112–117) | `regionOfAttraction`, `regionOfAttraction_indep_t₀`, `mem_regionOfAttraction_iff_exists_of_locallyLipschitzOn` |
| Theorem 2, Eqs. (2)–(3) (lines 121–129) | `IsLyapunovFunction`, `lieDeriv`, `lieDeriv_eq_inner_gradient`, `lyapunov_direct_method` |
| Corollary 1 (lines 132–135) | `sublevelSet`, `strictDecayRegion`, `isPositivelyInvariant_sublevelSet`, `sublevelSet_subset_regionOfAttraction`, `sublevelSet_subset_regionOfAttraction_of_isLyapunovFunction` |
| Eq. (4) (lines 139–142) | `admissibleLevelSet`, `maxAdmissibleLevel`, `admissibleLevelSet_downward`, `maxAdmissibleLevel_pos` |
| Subsection III-A.1, Eq. (5) (lines 156–180) | `feedForwardNet`, `compositeLyapunov`, `compositeLyapunov_indep_b₂`, `compositeLyapunov_pos_of_posDef`, `isCompact_sublevel_compositeLyapunov`, `NeuralLyapunovParams`, `neuralNet`, `neuralLyapunov`, `neuralLyapunov_eq_compositeLyapunov`, `contDiff_neuralLyapunov`, `fderiv_neuralLyapunov_apply` |
| Theorem 3 (lines 187–201) | `roaHat`, `roaHat_eq_singleton_zero_union_biUnion`, `strictSublevel_maxAdmissibleLevel_subset_roaHat`, `roaHat_subset_sublevelSet_maxAdmissibleLevel`, `maxAdmissibleLevel_not_mem_of_isCompact_outer_sublevel`, `roaHat_eq_strictSublevel_of_not_mem`, `isPositivelyInvariant_roaHat_and_subset_roa`, `neuralLyapunov_roaHat_invariant_and_subset_roa`, `counterexample_roaHat_bounded_domain_not_invariant`, `counterexample_roaHat_ne_sublevelSet_maxAdmissibleLevel` |
| Discrete grid RoA $\hat{\mathcal{R}}_{\mathcal{G}}$, cardinality display, Eq. (6) (lines 204–227) | `discreteRoaHat`, `roaHat_inter_grid_subset_discreteRoaHat`, `boolIndicator`, `boolIndicatorNat`, `card_discreteRoaHat_eq_sub_sum_sup`, `card_discreteRoaHat_real_eq_sub_sum_sup'`, `card_discreteRoaHat_real_eq_sum_inf'_max`, `counterexample_card_discreteRoaHat_paper_inf'`, `roaLoss`, `roaLoss_le_iff_card_le` |
| Subsection III-B derivative margin $-\varepsilon_{\dot{V}}$ (lines 283–288) | `discreteRoaHatMargin`, `discreteRoaHatMargin_anti`, `discreteRoaHatMargin_subset_discreteRoaHat` |
| Subsection III-C.1 dynamics bounds, Eq. (7) (lines 297–313) | `nonlinearRemainder`, `nonlinearRemainder_isLittleO`, `rayJacobianBound`, `rayHessianBound`, `ballJacobianBound`, `ballHessianBound`, `norm_apply_and_nonlinearRemainder_le_on_closedBall` |
| Subsection III-C.1 neural bounds, Eqs. (8)–(9) (lines 315–336) | `tanhActivationDiag`, `neuralGradRow`, `neuralLinearMatrix`, `neuralRemainderR`, `neuralGradRemainderS`, `abs_neuralRemainderR_le_two_fifths`, `l2_opNorm_neuralGradRemainderS_le_four_fifths`, `abs_neuralRemainderR_le`, `l2_opNorm_neuralGradRemainderS_le` |
| Subsection III-C.1 design of $P_\theta$ and origin decay radius $\varepsilon = \min(\delta, \varepsilon_\delta)$ (lines 338–357) | `lyapunovIdentityMatrix`, `lyapunovIdentityMatrix_posDef`, `transpose_mul_lyapunovIdentityMatrix_add`, `alphaUnderline`, `constructedPMatrix`, `constructedPMatrix_posDef`, `lyapunovRemainderRho`, `lieDeriv_neuralLyapunov_constructedPMatrix`, `epsilonDelta`, `originDecayRadius`, `strict_decay_on_origin_ball` |
| Subsection III-C.2 SMT verification, Eq. (10) (lines 359–376) | `linftyHypercube`, `violationFormula`, `pruneGridByVerification`, `strict_decay_on_verified_hypercube_union`, `verified_sublevelSet_subset_regionOfAttraction`, `exists_pos_certified_sublevel_neuralLyapunov`, `certified_origin_and_smt_roa_neuralLyapunov` |
| Section IV quadratic baselines, Van der Pol oscillator, and quartic interaction system (lines 377–407) | `quadraticLyapunov`, `standardQuadraticLyapunov`, `vanDerPolReverse`, `vanDerPolLinearMatrix`, `vanDerPolLyapunovMatrix`, `isAsymptoticallyStable_vanDerPolReverse`, `vanDerPolReverse_certified_roa_exists`, `quarticInteraction`, `quarticEqZeroOne`, `quarticEqOneZero`, `quarticEqNegOneZero`, `isAsymptoticallyStable_quarticInteraction`, `quarticEqZeroOne_not_mem_regionOfAttraction`, `quarticEqOneZero_not_mem_regionOfAttraction`, `quarticEqNegOneZero_not_mem_regionOfAttraction`, `quarticInteraction_certified_roa_exists` |
