# Sparse Bayesian Learning for Interaction Kernels in the Motsch–Tadmor Model (`arXiv:2505.07068`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of:
> Jinchao Feng and Sui Tang, *A Sparse Bayesian Learning Algorithm for Estimation of Interaction
> Kernels in Motsch--Tadmor Model*, `arXiv:2505.07068` (`main_SBL.tex`).

## Formalization Notes

Following formalization notes, every mathematical discrepancy
identified in `main_SBL.tex` is documented below with its exact
source location, counterexample, compiling Lean disproof, and repaired declaration.

---

### 1. Reversed position-difference sign in the first-order implicit equation and regression matrix
- **(1) Source location**: `main_SBL.tex`: Section 2 (the implicit constraint, empirical loss
  $\mathcal{E}_{M,L}(\mathbf{c})$, and Proposition 1 regression-matrix entry $\mathbf{A}_{ik}^{(m,l)}$)
  and Section 3.1 (the noisy perturbed matrix $\tilde{\mathbf{A}}_{ik}^{(m,l)}$).
- **(2) Explanation / counterexample**: Clearing the positive denominator
  $\sum_{j=1}^N \phi(\|\mathbf{x}_j - \mathbf{x}_i\|)$ in the first-order Motsch–Tadmor ODE of
  Section 1 produces
  $$\sum_{j=1}^N \phi(\|\mathbf{x}_j - \mathbf{x}_i\|)(\dot{\mathbf{x}}_i - (\mathbf{x}_j - \mathbf{x}_i)) = 0,$$
  whereas the source prints $\dot{\mathbf{x}}_i - (\mathbf{x}_i - \mathbf{x}_j)$. For $N = 2$ agents
  in $d = 1$ with $\phi \equiv 1$, the explicit Motsch–Tadmor ODE of Section 1 holds for every
  agent at $x = (0, 1), v = (1/2, -1/2)$ (printed residual $2 \neq 0$) and at
  $x = (0, 2), v = (1, -1)$ (printed regression column $4 \neq 0$).
- **(3) Compiling Lean disproofs**:
  - `Papers.arxiv_2505_07068.erratum_newode_sign_disproof`
    ([`MotschTadmorODE.lean`](Papers/arxiv_2505_07068/MotschTadmorODE.lean))
  - `Papers.arxiv_2505_07068.erratum_sourcePrintedRegressionMatrix_ne_zero`
    ([`VariationalLoss.lean`](Papers/arxiv_2505_07068/VariationalLoss.lean))
- **(4) Amended definitions and theorems**:
  - `Papers.arxiv_2505_07068.implicitFirstOrderResidual` and
    `Papers.arxiv_2505_07068.implicitFirstOrderResidual_eq_zero_iff`
    ([`MotschTadmorODE.lean`](Papers/arxiv_2505_07068/MotschTadmorODE.lean))
  - `Papers.arxiv_2505_07068.regressionMatrix`, `Papers.arxiv_2505_07068.empiricalLoss`, and
    `Papers.arxiv_2505_07068.regressionMatrix_mulVec_eq_zero_of_dynamics`
    ([`VariationalLoss.lean`](Papers/arxiv_2505_07068/VariationalLoss.lean))

### 2. Reversed relative-velocity sign and row dimension in the second-order system
- **(1) Source location**: `main_SBL.tex`: Section 4.2, second-order regression matrix dimension
  ($\mathbf{A} \in \mathbb{R}^{2dN \times K}$) and assembly formula
  ($m_i \ddot{\mathbf{x}}_i - (\dot{\mathbf{x}}_i - \dot{\mathbf{x}}_j)$).
- **(2) Explanation / counterexample**: Clearing the normalization denominator in the second-order
  Cucker–Smale equation of Section 4.2 gives $m_i \ddot{\mathbf{x}}_i - (\dot{\mathbf{x}}_j - \dot{\mathbf{x}}_i)$,
  not $m_i \ddot{\mathbf{x}}_i - (\dot{\mathbf{x}}_i - \dot{\mathbf{x}}_j)$: on a $2$-agent $1$D state
  with $m_i = 1$, $\phi \equiv 1$, $x = (0, 1)$, $v = (0, 1)$, $a = (1/2, -1/2)$, the explicit
  second-order ODE holds yet the printed implicit residual equals $2 \neq 0$. Moreover, a single
  second-order snapshot has one $\mathbb{R}^d$-valued equation per agent ($dN$ scalar rows, i.e.,
  `RowIdx 1 1 N d`), not $2dN$ rows.
- **(3) Compiling Lean disproofs**:
  - `Papers.arxiv_2505_07068.erratum_eq_2ndOrder_sign_disproof`
    ([`MotschTadmorODE.lean`](Papers/arxiv_2505_07068/MotschTadmorODE.lean))
  - `Papers.arxiv_2505_07068.erratum_eq_assemble_A_2nd_dim_disproof`
    ([`KernelRecovery.lean`](Papers/arxiv_2505_07068/KernelRecovery.lean))
- **(4) Amended definitions and theorems**:
  - `Papers.arxiv_2505_07068.implicitSecondOrderResidual` and
    `Papers.arxiv_2505_07068.implicitSecondOrderResidual_eq_zero_iff`
    ([`MotschTadmorODE.lean`](Papers/arxiv_2505_07068/MotschTadmorODE.lean))
  - `Papers.arxiv_2505_07068.secondOrderRegressionMatrix` on `RowIdx M L N d` and
    `Papers.arxiv_2505_07068.secondOrderRegressionMatrix_mulVec_eq_zero_of_dynamics`
    ([`VariationalLoss.lean`](Papers/arxiv_2505_07068/VariationalLoss.lean))

### 3. Diagonal-term normalization mismatch between the Section 1 ODE and the Section 4.1 opinion-dynamics equation
- **(1) Source location**: `main_SBL.tex`: Section 1 (first-order Motsch–Tadmor ODE) versus
  Section 4.1 (first-order opinion-dynamics ODE).
- **(2) Explanation / counterexample**: Section 1 defines
  $c_i = \sum_{j=1}^N \phi(\|\mathbf{x}_j - \mathbf{x}_i\|)$ (including $j = i$, contributing
  $\phi(0)$), whereas Section 4.1 normalizes by
  $\sum_{j \ne i}^N \phi(\|\mathbf{x}_j - \mathbf{x}_i\|)$. For $\phi \equiv 1$ on $N = 2$ agents in
  $d = 1$ at $x = (0, 1)$, full normalization yields $\frac{1}{2}$ at agent $0$ whereas off-diagonal
  normalization yields $1 \neq \frac{1}{2}$.
- **(3) Compiling Lean disproof**:
  - `Papers.arxiv_2505_07068.erratum_ode1_vs_1storderOD_diag_disproof`
    ([`MotschTadmorODE.lean`](Papers/arxiv_2505_07068/MotschTadmorODE.lean))
- **(4) Amended definitions and theorems**:
  - `Papers.arxiv_2505_07068.totalKernelWeight` / `Papers.arxiv_2505_07068.motschTadmorRhs`
    alongside explicit off-diagonal counterparts `Papers.arxiv_2505_07068.totalKernelWeightOffDiag` /
    `Papers.arxiv_2505_07068.motschTadmorRhsOffDiag`, related by
    `Papers.arxiv_2505_07068.totalKernelWeight_eq_totalKernelWeightOffDiag_add`
    ([`MotschTadmorODE.lean`](Papers/arxiv_2505_07068/MotschTadmorODE.lean))

### 4. Unconstrained criticality claimed for unit-sphere minimization in Proposition 1
- **(1) Source location**: `main_SBL.tex`: Section 2, Proposition 1 and its proof.
- **(2) Explanation / counterexample**: Differentiating $\mathcal{E}_{M,L}(\mathbf{c})$ on the unit
  sphere $\|\mathbf{c}\|_2 = 1$ requires a Lagrange multiplier and yields the eigenvalue equation
  $G \hat{\mathbf{c}} = \mathcal{E}_{M,L}(\hat{\mathbf{c}})\,\hat{\mathbf{c}}$, not
  $G \hat{\mathbf{c}} = \mathbf{0}$ unconditionally. For basis
  $\xi = [r \mapsto 1 - r,\, r \mapsto r]$ and $2$-agent $1$D snapshot $x = (0, 1), v = (1, 0)$, one
  has $\mathcal{E}_{1,1}(c) = \frac{1}{2}(c_0^2 + c_1^2)$, so every unit vector minimizes
  $\mathcal{E}_{1,1}$ on the sphere while $G \hat{\mathbf{c}} = \frac{1}{2} \hat{\mathbf{c}} \neq 0$.
  Zero-multiplication $G \hat{\mathbf{c}} = 0$ holds if and only if $\mathcal{E}_{M,L}$ admits a
  nonzero root $\exists \mathbf{c}_0 \neq 0, \mathcal{E}_{M,L}(\mathbf{c}_0) = 0$.
- **(3) Compiling Lean disproof**:
  - `Papers.arxiv_2505_07068.erratum_prop1_sphere_minimizer_ne_zero`
    ([`VariationalLoss.lean`](Papers/arxiv_2505_07068/VariationalLoss.lean))
- **(4) Amended theorems**:
  - `Papers.arxiv_2505_07068.normalizedGramMatrix_mulVec_of_isMinOn_sphere`,
    `Papers.arxiv_2505_07068.normalizedGramMatrix_mulVec_eq_zero_of_isMinOn_sphere`, and
    `Papers.arxiv_2505_07068.normalizedGramMatrix_mulVec_eq_zero_iff_of_isMinOn_sphere`
    ([`VariationalLoss.lean`](Papers/arxiv_2505_07068/VariationalLoss.lean))

### 5. Relative-position sign ambiguity / error inside Proposition 2
- **(1) Source location**: `main_SBL.tex`: Section 2, Proposition 2, printing
  $\langle \dot{\mathbf{x}}_i - \mathbf{r}_{ij}, \dot{\mathbf{x}}_i - \mathbf{r}_{ij'} \rangle$.
- **(2) Explanation / counterexample**: Under the Section 2 convention
  $\mathbf{r}_{ij} = \mathbf{x}_i - \mathbf{x}_j$, the inner product inside $\mathbb{B}_{kk'}$ has
  the opposite sign; on a Dirac $2$-agent Motsch–Tadmor configuration ($\phi \equiv 1$,
  $\mathbf{c} = [1]$), the literally printed `sourcePrintedPopulationGramMatrix` is strictly positive
  definite (`![[16]]`) and fails to annihilate $\mathbf{c}$, whereas the repaired
  $\mathbf{x}_j - \mathbf{x}_i$ sign annihilates $\mathbf{c}$.
- **(3) Compiling Lean disproof**:
  - `Papers.arxiv_2505_07068.erratum_prop2_wrong_sign_disproof`
    ([`Identifiability.lean`](Papers/arxiv_2505_07068/Identifiability.lean))
- **(4) Amended definitions and theorems**:
  - `Papers.arxiv_2505_07068.populationGramMatrix`,
    `Papers.arxiv_2505_07068.populationGramMatrix_eq_integral_sum_inner`, and
    `Papers.arxiv_2505_07068.proposition2_slln_and_identifiability`
    ([`Identifiability.lean`](Papers/arxiv_2505_07068/Identifiability.lean))

### 6. Outside-support rank deficiency and essential ill-posedness
- **(1) Source location**: `main_SBL.tex`: Section 2 (discussion immediately following Proposition 2)
  and Section 3.1 (essential ill-posedness).
- **(2) Explanation / counterexample**: While Proposition 2 only assumes
  $\mathrm{rank}(\mathbb{B}) = K - 1$ abstractly, choosing any candidate basis function $\xi_k$
  supported outside $\mathrm{supp}(\rho)$ forces column $k$ of $\mathbb{B}$ to vanish; combined with
  a true kernel $\mathbf{c}_{\mathrm{true}} \in \ker(\mathbb{B})$ active inside $\mathrm{supp}(\rho)$,
  one gets $\mathrm{rank}(\mathbb{B}) \le K - 2 < K - 1$ and two linearly independent null vectors
  (`B = !![1, -1, 0; -1, 1, 0; 0, 0, 0]`, `B.rank = 1`), breaking identifiability (Section 3.1).
- **(3) Compiling Lean disproof**:
  - `Papers.arxiv_2505_07068.erratum_prop2_rank_lt_sub_one_ill_posed`
    ([`Identifiability.lean`](Papers/arxiv_2505_07068/Identifiability.lean))
- **(4) Amended theorems**:
  - `Papers.arxiv_2505_07068.identifiable_up_to_smul_of_rank_eq_sub_one`,
    `Papers.arxiv_2505_07068.populationGramMatrix_col_eq_zero_of_disjoint_support`, and
    `Papers.arxiv_2505_07068.rank_le_sub_two_of_two_cols_eq_zero`
    ([`Identifiability.lean`](Papers/arxiv_2505_07068/Identifiability.lean))

### 7. Similarity vs. diagonal congruence for piecewise-constant bases
- **(1) Source location**: `main_SBL.tex`: Section 2 (piecewise-constant basis remark at the end of
  the section).
- **(2) Explanation / counterexample**: The source claims the Gram matrix $\mathbb{B}_{\mathrm{pc}}$
  constructed from $\{\chi_{I_k}\}$ is a perturbation of $\mathbb{B}_{\mathrm{pw}}$ constructed from
  $\{\phi \chi_{I_k}\}$ *up to a similarity transformation*. In fact, columnwise scaling
  $\xi^{\mathrm{pw}}_k = d_k \xi^{\mathrm{pc}}_k$ induces a diagonal *congruence*
  $\mathbb{B}_{\mathrm{pw}} = D \mathbb{B}_{\mathrm{pc}} D$ and
  $\mathbb{B}_{\mathrm{pc}} = D^{-1} \mathbb{B}_{\mathrm{pw}} D^{-1}$ ($D = \mathrm{diag}(d_k)$). On a
  $3$-agent $1$D Motsch–Tadmor system with $D = \mathrm{diag}(1, 2)$,
  $\mathrm{tr}(\mathbb{B}_{\mathrm{pc}}) = 55/8 \neq 11 = \mathrm{tr}(\mathbb{B}_{\mathrm{pw}})$,
  so $\mathbb{B}_{\mathrm{pc}}$ and $\mathbb{B}_{\mathrm{pw}}$ are not similar; on a positive-definite
  $2 \times 2$ matrix with minimal eigenvector $u_{\min} = [1, -1]$, neither $D u_{\min}$ nor
  $D^{-1} u_{\min}$ is an eigenvector of $D^{-1} B_{\mathrm{pw}} D^{-1}$.
- **(3) Compiling Lean disproofs**:
  - `Papers.arxiv_2505_07068.erratum_piecewise_const_similarity_disproof`
    ([`Identifiability.lean`](Papers/arxiv_2505_07068/Identifiability.lean))
  - `Papers.arxiv_2505_07068.erratum_piecewise_const_eigenvector_disproof`
    ([`Identifiability.lean`](Papers/arxiv_2505_07068/Identifiability.lean))
- **(4) Amended theorems**:
  - `Papers.arxiv_2505_07068.congruence_min_eigenvalue_lower_bound` and
    `Papers.arxiv_2505_07068.congruence_min_singularValue_lower_bound`
    ([`Identifiability.lean`](Papers/arxiv_2505_07068/Identifiability.lean))
  - `Papers.arxiv_2505_07068.populationGramMatrix_pw_eq_diagonal_mul`,
    `Papers.arxiv_2505_07068.populationGramMatrix_pc_eq_inv_diagonal_mul`,
    `Papers.arxiv_2505_07068.piecewise_const_congruence_singularValue_bounds`, and
    `Papers.arxiv_2505_07068.davisKahan_piecewise_const_eigenvector_bound`
    ([`KernelRecovery.lean`](Papers/arxiv_2505_07068/KernelRecovery.lean))

### 8. Velocity-noise pushforward variance (Section 3.2.1)
- **(1) Source location**: `main_SBL.tex`: Section 3.2.1, distributions of
  $\tilde{\boldsymbol{\epsilon}}_{ik}^{(m,l)}$ and the observation noise $\boldsymbol{\eta}^{(m,l)}$.
- **(2) Explanation / counterexample**: Additive Gaussian velocity noise
  $\zeta \sim \mathcal{N}(0, \sigma_v^2 I_{dN})$ acts diagonally on $(i,\alpha)$ with scalar
  multiplier $\sum_{j=1}^N \phi(\|\mathbf{x}_j - \mathbf{x}_i\|)$, giving exact pushforward
  coordinate variance $\sigma_v^2 \bigl(\sum_{j=1}^N \xi_k(\|\mathbf{x}_j - \mathbf{x}_i\|)\bigr)^2$
  for single basis $k$ and $\sigma_v^2 \bigl(\sum_{j=1}^N \sum_{k=1}^K c_k \xi_k(\|\mathbf{x}_j - \mathbf{x}_i\|)\bigr)^2$
  for $\boldsymbol{\eta} = \tilde{\epsilon}\mathbf{c}$. The source prints sums of squares
  ($\sigma_v^2 \sum_j \xi_k^2$ for $\tilde{\boldsymbol{\epsilon}}_{ik}^{(m,l)}$ and omits
  cross-neighbor/cross-basis terms as well as $\sum_k$ in the variance of $\boldsymbol{\eta}^{(m,l)}$).
  For $N=2, d=1, \sigma_v=1, \xi_0 \equiv 1$, exact variance is $4 \neq 2$; for
  $N=1, d=1, K=2, \xi_0=\xi_1\equiv 1$, $\mathbf{c}=[1,-1]$ yields destructive cancellation
  ($0 \neq 2$) and $\mathbf{c}=[1,1]$ yields constructive interference ($4 \neq 2$).
- **(3) Compiling Lean disproofs**:
  - `Papers.arxiv_2505_07068.erratum_velocity_noise_variance_disproof`
    ([`SparseBayesianLearning.lean`](Papers/arxiv_2505_07068/SparseBayesianLearning.lean))
  - `Papers.arxiv_2505_07068.erratum_eq_noise_multi_basis_disproof`
    ([`KernelRecovery.lean`](Papers/arxiv_2505_07068/KernelRecovery.lean))
- **(4) Amended definitions and theorems**:
  - `Papers.arxiv_2505_07068.velocityNoiseLinearMap`,
    `Papers.arxiv_2505_07068.velocityNoiseCovariance`,
    `Papers.arxiv_2505_07068.map_velocityNoise_multivariateGaussian`, and
    `Papers.arxiv_2505_07068.variance_eval_map_velocityNoise_multivariateGaussian`
    ([`SparseBayesianLearning.lean`](Papers/arxiv_2505_07068/SparseBayesianLearning.lean))
  - `Papers.arxiv_2505_07068.regressionMatrix_mulVec_velocity_perturbation_eq` and
    `Papers.arxiv_2505_07068.variance_eval_combinedVelocityNoise`
    ([`KernelRecovery.lean`](Papers/arxiv_2505_07068/KernelRecovery.lean))

### 9. ARD prior parameter dimension (`K` vs. `K - 1`)
- **(1) Source location**: `main_SBL.tex`: Section 3.2.3, ARD Gaussian prior equation.
- **(2) Explanation / counterexample**: After column removal (Section 3.2), the unknown vector
  $\mathbf{w} = \mathbf{c}_{-k^\ast}$ lies in $\mathbb{R}^{K-1}$, yet Section 3.2.3 writes the ARD
  prior product over $k = 1, \dots, K$ with $\boldsymbol{\gamma} = (\gamma_1, \dots, \gamma_K)$. For
  every $1 \le K$, $\mathrm{Fin}(K-1)$ and $\mathrm{Fin}\,K$ have unequal cardinalities and no
  bijection.
- **(3) Compiling Lean disproof**:
  - `Papers.arxiv_2505_07068.erratum_ard_prior_index_dim_disproof`
    ([`KernelRecovery.lean`](Papers/arxiv_2505_07068/KernelRecovery.lean))
- **(4) Amended definitions**:
  - `Papers.arxiv_2505_07068.ardPriorPDF` parametric over arbitrary `[Fintype κ]` and specialized to
    `Fin (K - 1)`
    ([`SparseBayesianLearning.lean`](Papers/arxiv_2505_07068/SparseBayesianLearning.lean))

### 10. Noise variance re-estimate (Section 3.2.4)
- **(1) Source location**: `main_SBL.tex`: Section 3.2.4, noise-variance re-estimate
  $\hat{\sigma}_{\mathrm{noise}}^2$.
- **(2) Explanation / counterexample**: The printed formula
  $\hat{\sigma}_{\mathrm{noise}}^2 = \frac{\|\mathbf{b} - \Phi\hat{\mathbf{w}}\|}{dNML - \sum_k \gamma_k}$
  (a) omits the square on the residual norm, scaling linearly by $2$ rather than quadratically by $4$
  under $(\Phi, \mathbf{b}) \mapsto (2\Phi, 2\mathbf{b})$; and (b) subtracts raw precisions
  $\sum_k \gamma_k$ rather than Tipping's effective degrees of freedom
  $\sum_k (1 - \gamma_k \Sigma_{kk})$, so for $d=N=M=L=1$, $K=2$, $\gamma = [2]$, the denominator
  and printed estimate become $-1 < 0$.
- **(3) Compiling Lean disproof**:
  - `Papers.arxiv_2505_07068.erratum_eq_noise_hat_disproof`
    ([`SparseBayesianLearning.lean`](Papers/arxiv_2505_07068/SparseBayesianLearning.lean))
- **(4) Amended definitions and theorems**:
  - `Papers.arxiv_2505_07068.sblNoiseVarMle`, `Papers.arxiv_2505_07068.sblEffectiveDof`,
    `Papers.arxiv_2505_07068.sblNoiseVarTippingUpdate`,
    `Papers.arxiv_2505_07068.sub_sblEffectiveDof_pos`,
    `Papers.arxiv_2505_07068.sblNoiseVarTippingUpdate_nonneg`, and
    `Papers.arxiv_2505_07068.sblLikelihoodPDF_le_sblLikelihoodPDF_mle`
    ([`SparseBayesianLearning.lean`](Papers/arxiv_2505_07068/SparseBayesianLearning.lean))

### 11. Closed-interval basis overlap and Cucker–Smale parameter-table learning-domain mismatch
- **(1) Source location**: `main_SBL.tex`: Section 4.1 (opinion-dynamics parameter table and
  piecewise-constant expansion) and Section 4.2 (Cucker–Smale parameter table).
- **(2) Explanation / counterexample**: Defining $\xi_k = \chi_{[10(k-1)/K, 10k/K]}$ on closed
  intervals double-counts every interior breakpoint $10k/K$: for $K = 100$ at $r = 1/10$,
  $\sum_{k=1}^{100} \xi_k(1/10) = 2 \neq 1$, and at $r = 1/2$ the piecewise-constant expansion of
  Section 4.1 evaluates to $11/10$ rather than $\phi(1/2) = 1/10$ from the opinion-dynamics kernel
  definition. Moreover, the Cucker–Smale parameter table in Section 4.2 lists
  `Learning domain = [0, 5]` while simultaneously defining $\xi_k$ on $[10(k-1)/K, 10k/K]$
  ($K = 100$), whose upper endpoint is $10 \notin [0, 5]$ and whose $k = 100$ subinterval
  $[9.9, 10)$ lies outside $[0, 5]$.
- **(3) Compiling Lean disproofs**:
  - `Papers.arxiv_2505_07068.erratum_piecewise_const_closed_interval_disproof`
    ([`KernelRecovery.lean`](Papers/arxiv_2505_07068/KernelRecovery.lean))
  - `Papers.arxiv_2505_07068.erratum_ck_table_domain_mismatch`
    ([`KernelRecovery.lean`](Papers/arxiv_2505_07068/KernelRecovery.lean))
- **(4) Amended definitions and theorems**:
  - `Papers.arxiv_2505_07068.piecewiseConstBasisHalfOpen`,
    `Papers.arxiv_2505_07068.piecewiseConstBasisHalfOpen_disjoint`, and
    `Papers.arxiv_2505_07068.opinionDynamicsKernel_eq_sum_halfOpen`
    ([`KernelRecovery.lean`](Papers/arxiv_2505_07068/KernelRecovery.lean))

## Source & Attribution

- **Title**: *A Sparse Bayesian Learning Algorithm for Estimation of Interaction Kernels in Motsch-Tadmor Model*
- **Author(s)**: Jinchao Feng, Sui Tang
- **Copyright**: Copyright © 2025 Jinchao Feng, Sui Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.07068 (`arXiv:2505.07068v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Layer 1–3 Infrastructure Reused

* **Mathlib**: finite-dimensional Euclidean spaces (`EuclideanSpace ℝ (Fin d)` / `PiLp 2`), matrix
  rank/symmetry/positivity (`PosDef`, `PosSemidef`, Schur complement), Fréchet derivatives
  (`HasDerivAt`), strong law of large numbers (`strong_law_ae_real`), infinite product probability
  measures (`Measure.infinitePi`, `iIndepFun_infinitePi`, `bernoulliMeasure`, `gammaMeasure`).
* **TauCeti**: `TauCeti.Analysis.InnerProductSpace.SingularValues`,
  `TauCeti.Analysis.InnerProductSpace.YuWangSamworth.Eigenvector`,
  `TauCeti.Analysis.Matrix.Eigenvalues.Basic`,
  `TauCeti.Probability.Distributions.Gaussian.{Density,Affine}`,
  `TauCeti.Probability.Distributions.Gamma.{Basic,PDF}`.
* **PaperLib**:
  - `PaperLib.Statistics.LinearModel.MultipleOLS`
    (`ProbabilityTheory.gramMatrix`)
  - `PaperLib.Analysis.Matrix.RayleighBound`
    (`Matrix.PosSemidef.sq_mul_eigenvalues₀_last_le_diagonal_mul_mul_diagonal`)
  - `PaperLib.Analysis.Matrix.SingularSubspacePerturbation`
    (`LinearMap.IsSymmetric.exists_norm_eq_one_and_norm_smul_sub_eigenvector_le`)
  - `PaperLib.Statistics.Bayesian.RidgePrecision`
    (`ProbabilityTheory.ridgePrecision`, `ridgeMean`, `ridgeRss`, `ridge_completion_of_square`)

## File Inventory & Module Dependency DAG

```text
MotschTadmorODE  ──► VariationalLoss ──► Identifiability ──┐
       │                    │                              ▼
       └────────────────────┴──► SparseBayesianLearning ──► KernelRecovery
                                                                  ▲
Papers.arxiv_2505_07068 (re-exports all 5 submodules) ──────────┘
```

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| `Papers/arxiv-2505.07068.lean` | 35 | Root umbrella re-exporting all 5 submodules |
| [`MotschTadmorODE.lean`](Papers/arxiv_2505_07068/MotschTadmorODE.lean) | 1,204 | 1st/2nd-order Motsch–Tadmor ODEs, scaling invariance, momentum contrast, implicit residuals |
| [`VariationalLoss.lean`](Papers/arxiv_2505_07068/VariationalLoss.lean) | 987 | Regression matrices, empirical loss, Gram kernel equivalences, Repaired Prop 1, column removal |
| [`Identifiability.lean`](Papers/arxiv_2505_07068/Identifiability.lean) | 1,483 | Stochastic/population Gram matrices, Repaired Prop 2 (SLLN + SVD/identifiability), exploration measure, 1-sparse criterion, congruence & Davis–Kahan bounds |
| [`SparseBayesianLearning.lean`](Papers/arxiv_2505_07068/SparseBayesianLearning.lean) | 1,488 | Noisy linear inverse, velocity-noise pushforward, Gaussian likelihood & ARD/Gamma/Jeffreys priors, conjugate Bayes posterior & log marginal likelihood, repaired noise variance update, `wPE`/`wEU`/`wTU`, Algorithm 1, UQ |
| [`KernelRecovery.lean`](Papers/arxiv_2505_07068/KernelRecovery.lean) | 1,222 | Piecewise-constant congruence & Davis–Kahan, multi-basis noise pushforward, initial variance & half-zero pruning, empirical distance measure, $L^1$ normalization, Section 4 kernels, non-Dirac Bernoulli SLLN/Davis–Kahan witness |

## Source-to-Lean Correspondence

| `main_SBL.tex` Location | Paper Content | Lean Declarations (`Papers.arxiv_2505_07068.*`) |
|:--- |:--- |:--- |
| Sec. 1 (first-order ODE) | Asymmetric vs. symmetric first-order interaction weights & ODE | `totalKernelWeight`, `asymmetricInfluence`, `symmetricInfluence`, `motschTadmorRhs`, `symmetricInteractionRhs`, `IsFirstOrderMotschTadmorAt`, `IsFirstOrderMotschTadmorSolution` |
| Sec. 1 (momentum remark) | Momentum conservation for symmetric vs. non-conservation for asymmetric interactions | `sum_symmetricInteractionRhs_eq_zero`, `exists_sum_motschTadmorRhs_ne_zero` |
| Sec. 2 (implicit ODE & loss) | Basis expansion, repaired implicit constraint, empirical loss functional | `implicitFirstOrderResidual`, `implicitFirstOrderResidual_eq_zero_iff`, `implicitFirstOrderResidual_sum_smul`, `empiricalLoss`, `empiricalLoss_eq_zero_of_dynamics` |
| Sec. 2 (Proposition 1) | Regression matrix, quadratic form, null space equivalence, repaired Proposition 1 | `regressionMatrix`, `normalizedGramMatrix`, `empiricalLoss_eq_inv_mul_norm_sq`, `empiricalLoss_eq_dotProduct_normalizedGramMatrix`, `normalizedGramMatrix_mulVec_eq_zero_iff`, `exists_isMinOn_sphere_empiricalLoss`, `normalizedGramMatrix_mulVec_of_isMinOn_sphere`, `normalizedGramMatrix_mulVec_eq_zero_of_isMinOn_sphere` |
| Sec. 2 (Proposition 2) | SLLN for $\frac{1}{NML}\mathbb{A}_{M,L}^\top \mathbb{A}_{M,L} \to \mathbb{B}$ and scale identifiability ($\mathrm{rank}(\mathbb{B}) = K - 1$) | `singleTrialRegressionMatrix`, `singleTrialGramMatrix`, `empiricalStochasticGram`, `populationGramMatrix`, `populationGramMatrix_eq_integral_sum_inner`, `identifiable_up_to_smul_of_rank_eq_sub_one`, `proposition2_slln`, `proposition2_slln_and_identifiability` |
| Sec. 2 (support & 1-sparse remark) | Exploration distance measure $\rho$, outside-support zero columns, 1-sparse criterion | `explorationDistanceMeasure`, `explorationDistanceMeasure_isProbabilityMeasure`, `populationGramMatrix_col_eq_zero_of_disjoint_support`, `rank_eq_sub_one_iff_oneSparse` |
| Sec. 2 (piecewise-constant remark) | Piecewise-constant vs. piecewise-weighted congruence & Davis–Kahan eigenvector perturbation | `congruence_min_singularValue_lower_bound`, `davisKahan_minEigenvector_bound`, `davisKahan_empiricalStochasticGram_asymptotic`, `populationGramMatrix_pw_eq_diagonal_mul`, `piecewise_const_congruence_singularValue_bounds`, `davisKahan_piecewise_const_eigenvector_bound` |
| Sec. 3 (de-homogenization) | Scaling invariance and de-homogenization by column removal | `asymmetricInfluence_smul`, `motschTadmorRhs_smul`, `skipIndex`, `dropCoord`, `insertZeroAt`, `reducedDesignMatrix`, `targetRhsVector`, `mulVec_reducedDesignMatrix_eq_targetRhsVector_iff`, `regressionMatrix_dehomogenize_iff` |
| Sec. 3.1–3.2 (noisy linear inverse) | Essential ill-posedness and noisy de-homogenized linear inverse system | `rank_le_sub_two_of_two_cols_eq_zero`, `noisyResidual_of_mulVec_eq_zero`, `noisyRegressionMatrix_residual_of_dynamics`, `regressionMatrix_mulVec_velocity_perturbation_eq` |
| Sec. 3.2.1 (observation noise) | Velocity-noise Gaussian pushforward | `velocityNoiseLinearMap`, `velocityNoiseCovariance`, `map_velocityNoise_multivariateGaussian`, `covariance_eval_map_velocityNoise_multivariateGaussian`, `variance_eval_map_velocityNoise_multivariateGaussian`, `variance_eval_combinedVelocityNoise` |
| Sec. 3.2.2–3.2.3 (priors) | Gaussian likelihood, ARD prior, hierarchical Gamma & Jeffreys hyperpriors | `sblLikelihoodPDF`, `ardPriorPDF`, `ardGammaHyperpriorPDF`, `integral_ardGammaHyperpriorPDF_eq_one`, `jeffreysHyperpriorWeight`, `jeffreysHyperpriorWeight_smul` |
| Sec. 3.2.4 (Bayesian inference) | Conjugate posterior factorization, log marginal likelihood, repaired noise variance update, initial tuning | `sblPosteriorPrecision`, `sblPosteriorCov`, `sblPosteriorMean`, `sblMarginalCov`, `sblMarginalCov_det_eq`, `sblMarginalCov_inv_eq`, `sblLikelihoodPDF_mul_ardPriorPDF`, `integral_sblLikelihoodPDF_mul_ardPriorPDF`, `sblLogMarginalLikelihood_eq`, `sblNoiseVarMle`, `sblNoiseVarTippingUpdate`, `sblInitialNoiseVar` |
| Sec. 3.3–3.4 (Algorithm 1 & UQ) | Model selection criteria (`wPE`, `wEU`, `wTU`), Algorithm 1 selection & half-zero pruning, UQ region | `weightedPredictiveError`, `weightedEstimationUncertainty`, `weightedTotalUncertainty`, `learnKernelSelectIndex`, `isHalfZeroColumnPruned`, `sblInitialNoiseVar_pos_of_not_isHalfZeroColumnPruned`, `sblReconstructedKernel`, `uqLowerBound`, `uqUpperBound`, `sblReconstructedKernel_mem_uqRegion_posteriorCov`, `uqUpperBound_sub_uqLowerBound_eq` |
| Sec. 4 (numerical setup) | Empirical velocity mean, pairwise-distance measure, $L^1$ normalization | `empiricalMeanVelocity`, `empiricalPairwiseDistanceMeasure`, `empiricalPairwiseDistanceMeasure_isProbabilityMeasure`, `integral_empiricalPairwiseDistanceMeasure`, `kernelL1Norm`, `normalizedKernelEstimate`, `normalizedKernelEstimate_eq_of_smul` |
| Sec. 4.1 (opinion dynamics) | Off-diagonal opinion dynamics and repaired half-open piecewise-constant expansion | `totalKernelWeightOffDiag`, `motschTadmorRhsOffDiag`, `opinionDynamicsKernel`, `opinionDynamicsCoeffs`, `piecewiseConstBasisHalfOpen`, `opinionDynamicsKernel_eq_sum_halfOpen` |
| Sec. 4.2 (Cucker–Smale) | Second-order Cucker–Smale system, regression matrix, cut-off & rapid-decay kernels | `cuckerSmaleMotschTadmorRhs`, `implicitSecondOrderResidual`, `IsSecondOrderMotschTadmorSolution`, `secondOrderRegressionMatrix`, `secondOrderRegressionMatrix_mulVec_eq_zero_of_dynamics`, `cuckerSmaleCutoffKernel`, `cuckerSmaleRapidDecayKernel` |

## Joint Intended-Domain Non-Vacuity Witnesses

1. `Papers.arxiv_2505_07068.exists_isFirstOrderMotschTadmorSolution_fin_two`
   ([`MotschTadmorODE.lean`](Papers/arxiv_2505_07068/MotschTadmorODE.lean)):
   globally collision-free, non-stationary $2$-agent $1$D exponential trajectory satisfying the
   first-order Motsch–Tadmor ODE on `Set.univ`.
2. `Papers.arxiv_2505_07068.exists_isSecondOrderMotschTadmorSolution_fin_two`
   ([`MotschTadmorODE.lean`](Papers/arxiv_2505_07068/MotschTadmorODE.lean)):
   globally collision-free $2$-agent $1$D trajectory satisfying the second-order Cucker–Smale
   Motsch–Tadmor ODE on `Set.univ`.
3. `Papers.arxiv_2505_07068.sbl_pipeline_fin_two_witness`
   ([`SparseBayesianLearning.lean`](Papers/arxiv_2505_07068/SparseBayesianLearning.lean)):
   joint instantiation of the de-homogenized SBL regression, conjugate posterior mean/covariance,
   effective degrees of freedom, `wTU` selection, and UQ envelope on a $2$-agent $1$D trajectory.
4. `Papers.arxiv_2505_07068.prop2_nonDirac_bernoulli_witness`
   ([`KernelRecovery.lean`](Papers/arxiv_2505_07068/KernelRecovery.lean)):
   non-Dirac i.i.d. Bernoulli infinite-product probability space `(ℕ → Fin 2, P)` with $B =
   \mathrm{diag}(0, 34)$ ($\mathrm{rank}(B) = 1 = K - 1$) simultaneously verifying every conclusion
   of both `proposition2_slln_and_identifiability` and `davisKahan_empiricalStochasticGram_asymptotic`.
