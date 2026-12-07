# Greedy Techniques for Inverse Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **L. Bruni Bruno, P. Massa, E. Perracchione, and M. Trombini**,
*"Greedy techniques for inverse problems"*, `arXiv:2512.04046v1` (2025), proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two formula discrepancies noted during the Lean 4 formalization of
L. Bruni Bruno, P. Massa, E. Perracchione, and M. Trombini, *"Greedy techniques for inverse
problems"*, `arXiv:2512.04046v1` (submitted 2025-12-03).

---

### 1. Transposed Inverse-Matrix Index in the Cardinal Basis Display (Section 3.1)

#### Source Location (`arXiv:2512.04046v1`)

Section 3.1 (*The cardinal basis and the Lebesgue function*,
`mainArxive.tex`, lines 213–225, and the middle expression on line
342 of Section 3.3):

- Line 179 and line 213 define the collocation matrix $\Phi_{i j} = b_j(\xi_i)$ for
  $i, j = 1, \dots, n$, where $b_1, \dots, b_n \in L_\infty(\mathbb{R}^m) \cap C(\mathbb{R}^m)$ span
  $\mathcal{B}$ and $\det \Phi \neq 0$.
- Lines 213–216 set $d_{\ell k} \coloneqq (\Phi^{-1})_{\ell k}$ and define
  $\psi_\ell(\xi) \coloneqq \sum_{k=1}^n d_{\ell k} b_k(\xi)$, and lines 219–224 write:
  $$\psi_\ell(\xi_i) = \sum_{k=1}^n d_{\ell k} b_k(\xi_i) =
  \sum_{k=1}^n (\Phi^{-1})_{\ell k} \Phi_{k i} =
  (\Phi^{-1} \cdot \Phi)_{\ell i} = \delta_{\ell i}$$
  (similarly, the intermediate step on line 342 writes
  $\sup_{\xi \in \mathbb{R}^m} |\sum_{\ell=1}^n (\Phi^{-1})_{j \ell} b_\ell(\xi)|$, omitting the
  outer $\sum_{j=1}^n$).

#### Mathematical Explanation

Under the definition $\Phi_{i j} = b_j(\xi_i)$, evaluating $b_k$ at $\xi_i$ gives
$b_k(\xi_i) = \Phi_{i k}$ rather than $\Phi_{k i}$. Solving the interpolation system $\Phi c = y$
(`matrix_interp`, line 174) yields $c_k = \sum_{\ell=1}^n (\Phi^{-1})_{k \ell} y_\ell$, so
$$\Pi y(\xi) = \sum_{k=1}^n c_k b_k(\xi) =
\sum_{\ell=1}^n y_\ell \left(\sum_{k=1}^n (\Phi^{-1})_{k \ell} b_k(\xi)\right).$$
Accordingly, for general non-symmetric collocation matrices $\Phi$, the global Lagrange (cardinal)
basis uses the transposed inverse entry $d_{\ell k} = (\Phi^{-1})_{k \ell}$, for which
$\sum_{k=1}^n (\Phi^{-1})_{k \ell} b_k(\xi_i) = \sum_{k=1}^n \Phi_{i k} (\Phi^{-1})_{k \ell} =
(\Phi \Phi^{-1})_{i \ell} = \delta_{\ell i}$. When $\Phi$ is symmetric (as holds automatically for
all symmetric reproducing kernels in Section 3.3), $(\Phi^{-1})_{k \ell} = (\Phi^{-1})_{\ell k}$ and
the two formulas coincide; note also that the final inequality
$\Lambda \le \|\Phi^{-1}\|_\infty \cdot n \cdot \max_{\ell=1,\dots,n} \|b_\ell\|_\infty$ on line 342
holds unconditionally for the repaired cardinal basis under the induced $\ell^\infty$ matrix norm.

#### Lean Counterexample and Amended Statements

In `Papers/arxiv_2512_04046/InterpolationError.lean`:

- **Non-symmetric unisolvent counterexample
  (`exists_unisolventNodes_untransposed_cardinal_ne_delta` and
  `not_forall_untransposed_cardinal_delta`)**: on $C_b(\mathbb{R}^2)$ with $n = 2$, linearly
  independent basis functions $b_0(x) = 1$ and $b_1(x) = (1 + \|x - e_0\|^2)^{-1}$, and unisolvent
  nodes $\xi_0 = 0$, $\xi_1 = e_0$ ($\det \Phi = 1/2 \neq 0$), the un-transposed sum
  $\tilde{\psi}_\ell = \sum_{k=0}^1 (\Phi^{-1})_{\ell k} b_k$ evaluates to
  $\tilde{\psi}_0(\xi_1) = 1 \neq 0$ and $\tilde{\psi}_1(\xi_0) = -1 \neq 0$.
- **Repaired cardinal basis and symmetry coincidence (`cardinalBasis`, `cardinalBasis_apply_node`,
  `cardinalBasis_eq_untransposed_of_isSymm`, and `lebesgueConstant_le_linfty_inv_mul`)**: defines
  `cardinalBasis` with $(\Phi^{-1})_{k \ell}$, proves $\psi_\ell(\xi_i) = \delta_{\ell i}$ for all
  unisolvent configurations, proves equality with the un-transposed sum whenever $\Phi$ is
  symmetric, and proves $\Lambda \le \|\Phi^{-1}\|_\infty \cdot n \cdot \max_\ell \|b_\ell\|_\infty$.

---

### 2. Nodal Quadratic Form Written for the Native-Space Norm $\|y\|_{\mathcal{N}}$ (Section 3.3)

#### Source Location (`arXiv:2512.04046v1`)

Section 3.3 (*Error-based greedy: focus on kernels*,
`mainArxive.tex`, lines 361–376):

- Line 350 introduces the reproducing kernel Hilbert space (native space) $\mathcal{N}$ with inner
  product $\langle \cdot, \cdot \rangle$ and Hilbert norm
  $\|\cdot\|_{\mathcal{N}} = \sqrt{\langle \cdot, \cdot \rangle}$.
- Line 363 states the pointwise power-function error bound for $y \in \mathcal{N}$:
  $$|y(\xi) - \Pi y(\xi)| \le \mathcal{P}(\xi)\,\|y\|_{\mathcal{N}}.$$
- Lines 367–370 define $\mathcal{P}^2(\xi) = k(\xi, \xi) - b(\xi)^\top \Phi^{-1} b(\xi)$ with
  $b(\xi) = (k(\xi, \xi_1), \dots, k(\xi, \xi_n))^\top$ and write:
  $$\|y\|_{\mathcal{N}} = (y_1, \dots, y_n)\,\Phi^{-1}\,(y_1, \dots, y_n)^\top,$$
  followed on lines 374–375 by
  $$\|R_\alpha y - R_\alpha \Pi y\|_{\mathcal{X}} \le
  \|R_\alpha\|_{\mathrm{op}(R_\alpha)}\,\|y\|_{\mathcal{N}}\,\|\mathcal{P}\|_\infty.$$

#### Mathematical Explanation

For a positive-definite kernel collocation matrix $\Phi_{i j} = k(\xi_i, \xi_j)$ on
$\tilde{\Xi} = \{\xi_1, \dots, \xi_n\}$, the finite nodal quadratic form
$(y_1, \dots, y_n)\,\Phi^{-1}\,(y_1, \dots, y_n)^\top$ is the **squared** native-space norm
$\|\Pi y\|_{\mathcal{N}}^2$ of the kernel interpolant
$\Pi y \in \mathrm{span}\{k(\cdot, \xi_i)\}_{i=1}^n$ rather than the native-space norm
$\|y\|_{\mathcal{N}}$ of an arbitrary $y \in \mathcal{N}$:

1. Even for $y \in \mathrm{span}\{k(\cdot, \xi_i)\}_{i=1}^n$ (where $\Pi y = y$), the quadratic form
   equals $\|y\|_{\mathcal{N}}^2$ rather than $\|y\|_{\mathcal{N}}$.
2. On an infinite-dimensional native space such as the Gaussian RKHS on $\mathbb{R}^2$,
   $(y_1, \dots, y_n)\,\Phi^{-1}\,(y_1, \dots, y_n)^\top = \|\Pi y\|_{\mathcal{N}}^2 \le
   \|y\|_{\mathcal{N}}^2$ vanishes identically whenever $y \in \mathcal{N}$ vanishes at the nodes
   $\xi_1, \dots, \xi_n$, even when $|y(\xi) - (\Pi y)(\xi)| = |y(\xi)| > 0$ off $\tilde{\Xi}$. Both
   the pointwise bound (line 363) and the regularized error bound (lines 374–375) hold with the
   Hilbert norm $\|y\|_{\mathcal{N}} = \sqrt{\langle y, y \rangle_{\mathcal{N}}}$ from line 350.

#### Lean Counterexample and Amended Statements

In `Papers/arxiv_2512_04046/KernelGreedy.lean`:

- **Exact interpolant-norm identity (`norm_lagrangeKernelInterpolant_sq_eq_nodalQuadForm`)**: proves
  $\|\Pi y\|_{\mathcal{N}}^2 = y|_{\tilde{\Xi}}^\top \Phi^{-1} y|_{\tilde{\Xi}}$ for all
  positive-definite node sets and all $y \in \mathcal{N}$.
- **Two-dimensional Gaussian RKHS counterexample
  (`exists_gaussianRKHS_2d_nodalQuadForm_counterexample` and
  `not_forall_abs_sub_le_powerFunction_mul_nodalQuadForm`)**: on the Gaussian native space
  ($k(x, z) = e^{-\|x - z\|^2}$) over $\mathbb{R}^2$ with unisolvent node $\xi_0 = (0, 0)$,
  exhibits $y = k(\cdot, e_0) - e^{-1} k(\cdot, 0) \in \mathcal{N}$ satisfying $y(\xi_0) = 0$ and
  nodal quadratic form $0$ while $|y(e_0) - (\Pi y)(e_0)| = 1 - e^{-2} > 0$, as well as
  $y' = 2 k(\cdot, 0)$ with $\|y'\|_{\mathcal{N}} = 2$ and nodal quadratic form $4$.
- **Sharp amended bounds (`abs_sub_kernelInterpolant_le_powerFunction_mul_norm`,
  `norm_rkhsToCb_sub_lagrangeProjector_le_powerFunction`, and
  `norm_regularized_sub_kernelProjector_le_powerFunction`)**: prove both
  $|y(z) - (\Pi y)(z)| \le \mathcal{P}(z)\,\|y\|_{\mathcal{N}}$ and
  $\|R_\alpha y - R_\alpha(\Pi y)\|_{\mathcal{X}} \le
  (\|R_\alpha\|_{\mathrm{op}}\,\|y\|_{\mathcal{N}})\,\|\mathcal{P}\|_\infty$ for the Hilbert norm
  $\|y\|_{\mathcal{N}}$.

## Source & Attribution

- **Title**: *Greedy techniques for inverse problems*
- **Author(s)**: L. Bruni Bruno, P. Massa, E. Perracchione, M. Trombini
- **Copyright**: Copyright © 2025 L. Bruni Bruno, P. Massa, E. Perracchione, M. Trombini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.04046 (`arXiv:2512.04046v1`, submitted 2025-12-03); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Linear inverse problems of the form $A x = y$ with continuous linear injective forward operator
$A : \mathcal{X} \to \mathcal{Y}$ frequently operate under strict measurement budgets where indirect
observations $y(\xi_i)$ are acquired at a small subset $\tilde{\Xi} \subset \Xi$ of candidate
sampling locations. `arXiv:2512.04046v1` develops and analyzes a two-step greedy framework combining
codomain interpolation with regularized inversion:

1. **Residual-based and error-based greedy sampling (Section 2)**:
   - *Residual-based greedy selection (Algorithm 1)* iteratively selects
     $\xi^* \in \arg\max_{\xi \in \Xi \setminus \tilde{\Xi}} \|y(\xi) - (A M_{\tilde{\Xi}})(\xi)\|$
     using observed target values until either a tolerance $\tau$ is reached or a prescribed sample
     budget $n$ is attained, inducing a duplicate-free ranking of $\Xi$ when run to exhaustion.
   - *Error-based greedy selection (Algorithm 2)* exploits multiplicative error splitting
     $\|y - A M_{\tilde{\Xi}}\|_{\mathcal{Y}} \le \mathcal{E}(\tilde{\Xi}, \mathcal{B}) \cdot
     \mathcal{E}(y, \mathcal{B}, A)$ to select nodes solely from an a priori target-independent
     pointwise error indicator $\mathcal{E}(\xi, \tilde{\Xi}, \mathcal{B})$.
2. **Banach-space Lagrange interpolation and regularized error bounds (Section 3.1–3.2)**:
   - For bounded continuous basis functions $b_i \in C_b(\mathbb{R}^m) = L_\infty(\mathbb{R}^m) \cap C(\mathbb{R}^m)$
     and unisolvent nodes $\tilde{\Xi} = \{\xi_1, \dots, \xi_n\}$ ($\det \Phi \neq 0$), the global
     cardinal Lagrange basis $\psi_\ell = \sum_{k=1}^n (\Phi^{-1})_{k \ell} b_k$ represents the
     interpolation projector $\Pi y = \sum_{i=1}^n y(\xi_i) \psi_i$, whose operator norm equals the
     Lebesgue constant (Proposition 3.1):
     $$\|\Pi\|_{\mathrm{op}} = \sup_{\xi \in \mathbb{R}^m} \lambda(\xi) =
     \sup_{\xi \in \mathbb{R}^m} \sum_{i=1}^n |\psi_i(\xi)| = \Lambda.$$
   - Combining $\Pi$ with a continuous linear regularizer
     $R_\alpha : C_b(\mathbb{R}^m) \to \mathcal{X}$ gives the multiplicative propagation bound
     (Theorem 3.2)
     $$\|R_\alpha y - R_\alpha(\Pi y)\|_{\mathcal{X}} \le
     \|R_\alpha\|_{\mathrm{op}} \|y - y^\star\|_\infty
     \left(1 + \sup_{\xi \in \mathbb{R}^m} \lambda(\xi)\right)$$
     for every $y^\star \in \mathcal{B}$ (and in particular for the best uniform approximant, whose
     existence in finite-dimensional $\mathcal{B}$ is proved), together with noisy-data stability
     bounds and a local nonlinear extension for Fréchet-differentiable regularizers $R_\alpha$.
3. **Reproducing kernel Hilbert spaces, power-function $P$-greedy, and two-step inversion
   (Section 3.3–3.4)**:
   - When $K : \mathbb{R}^m \times \mathbb{R}^m \to \mathbb{R}$ is jointly continuous with bounded
     diagonal $K(x, x) \le B^2$, its native RKHS $\mathcal{N}$ embeds continuously into
     $C_b(\mathbb{R}^m)$, intertwining native-space collocation interpolation with the Banach-space
     Lagrange projector $\Pi$.
   - The RKHS power function $\mathcal{P}$ satisfies the closed-form quadratic identity
     $\mathcal{P}^2(z) = K(z, z) - b(z)^\top \Phi^{-1} b(z)$, belongs to $C_b(\mathbb{R}^m)$, and
     yields both $|y(z) - (\Pi y)(z)| \le \mathcal{P}(z) \|y\|_{\mathcal{N}}$ and the regularized
     error bound
     $$\|R_\alpha y - R_\alpha(\Pi y)\|_{\mathcal{X}} \le
     \left(\|R_\alpha\|_{\mathrm{op}} \|y\|_{\mathcal{N}}\right) \|\mathcal{P}\|_\infty.$$
   - Concrete specializations establish strict positive definiteness, Lagrange unisolvence,
     $\ell^\infty$ Lebesgue constant bounds $\Lambda \le \|\Phi^{-1}\|_\infty \cdot n$, and
     regularized error bounds for Gaussian, Matérn-$C^0$, and Matérn-$C^2$ kernels on
     $\mathbb{R}^m$, paired with the $P$-greedy specialization (`pGreedyRun`, `pGreedySteps`,
     `pGreedyRanking`) and two-step reconstruction operators (`twoStepKernelReconstruct`,
     `twoStepGridKernelReconstruct`).
4. **Solar Orbiter / STIX hard X-ray Fourier imaging (Section 4)**:
   - Formalizes the two-dimensional spatial Fourier visibility operator $\mathcal{F}$ on
     $L^1(\mathbb{R}^2)$ (`stixFourierCLM` and `stixRealFluxFourierCLM`), proving injectivity and
     exact operator norm $\|\mathcal{F}\|_{\mathrm{op}} = 1$.
   - Formalizes single-Gaussian and double-Gaussian two-dimensional solar flare photon-flux models
     with closed-form Fourier visibilities (`fourier_singleGaussianFlux`,
     `fourier_doubleGaussianFlux`), the planar Fibonacci frequency spiral (`fibonacciNode`,
     `fibonacciFinset`) including the $N = 400$ sampling set and its $80$-node $P$-greedy subset,
     the $\chi^2$, $\mathrm{RMSE}$, and $\mathrm{MRE}$ visibility-fitting metrics, and an end-to-end
     joint verification (`stix_gaussian_flare_joint_verification`). (Figures 2–6 and Table 1 in
     Section 4.1 display simulation outputs from external astrophysical packages `uv_smooth`,
     `MEM_GE`, and `Clean` rather than mathematical theorems.)

## Section-to-Module Mapping

| Paper Section (`arXiv:2512.04046v1`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2512_04046.lean` | Re-exports all four paper modules |
| §2, §2.1 (Algorithm 1), §2.2 (Algorithm 2) | `Papers/arxiv_2512_04046/GreedyScheme.lean` | `sampleOn`, `eq_of_injective_forward`, `existsUnique_of_mem_range_injective`, `pointwiseResidual`, `maxResidual`, `residualGreedyChoice`, `residualGreedyStep`, `residualGreedyRun`, `residualGreedySteps`, `residualGreedyRanking`, `norm_sub_apply_le_of_error_split`, `maxErrorIndicator`, `errorGreedyChoice`, `errorGreedyStep`, `errorGreedyRun`, `errorGreedySteps`, `errorGreedyRanking`, `uniform_target_bound_of_errorGreedyRun`, `uniform_target_bound_of_errorGreedySteps` |
| §2.2 (`matrix_interp`), §3.1 (Prop. 3.1), §3.2 (Thm. 3.2 & Remarks), §3.3 (`ℓ^∞` bound) | `Papers/arxiv_2512_04046/InterpolationError.lean` | `interpMatrix`, `interpCoeffsVec`, `IsUnisolventNodes`, `cardinalBasis`, `lagrangeProjectorCLM`, `lebesgueFunction`, `lebesgueConstant`, `norm_lagrangeProjectorCLM_eq_lebesgueConstant`, `lebesgueConstant_le_linfty_inv_mul`, `exists_bestUniformApproximant_mem_span`, `norm_regularized_sub_lagrangeProjector_le`, `norm_regularized_lagrangeProjector_sub_le_of_noise`, `exists_open_nhds_nonlinear_lagrangeProjector_error_le` |
| §3.3, §3.4 (`fig:scheme`) & STIX synthesis | `Papers/arxiv_2512_04046/KernelGreedy.lean` | `rkhsToCbCLM`, `rkhsBasisCb`, `interpMatrix_rkhsBasisCb_eq_collocationMatrix`, `rkhsToCbCLM_kernelInterpolant_eq_lagrangeProjectorCLM`, `powerFunction_sq_eq_kernel_sub_quadForm`, `powerFunctionCb`, `abs_sub_kernelInterpolant_le_powerFunction_mul_norm`, `norm_regularized_sub_kernelProjector_le_powerFunction`, `gaussianRKHS_regularized_error_le`, `maternC0RKHS_regularized_error_le`, `maternC2RKHS_regularized_error_le`, `pGreedyRun`, `pGreedySteps`, `twoStepKernelReconstruct`, `stix_gaussian_flare_joint_verification` |
| §4, §4.1 (`sect:numericalresult`, `tab:metrics`) | `Papers/arxiv_2512_04046/SolarImaging.lean` | `stixFourierCLM`, `stixRealFluxFourierCLM`, `injective_stixFourierCLM`, `injective_stixRealFluxFourierCLM`, `norm_stixFourierCLM_eq_one`, `singleGaussianFluxLp`, `doubleGaussianFluxLp`, `fourier_singleGaussianFlux`, `fourier_doubleGaussianFlux`, `fibonacciNode`, `fibonacciFinset`, `injective_fibonacciNode`, `chiSquaredMetric`, `rmseMetric`, `mreMetric` |

## Source Formula Notes

Two formula discrepancies in Section 3.1 (transposed inverse-matrix index in the non-symmetric
cardinal basis display) and Section 3.3 (finite nodal quadratic form written for
$\|y\|_{\mathcal{N}}$) of `arXiv:2512.04046v1` are documented with compiling counterexamples on
genuine function-space carriers and sharp amended theorems in `## Formalization Notes`.
