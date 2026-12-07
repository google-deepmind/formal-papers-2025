# Nesterov Acceleration for Ensemble Kalman Inversion and Variants (`arXiv:2501.08779v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Sydney Vernon, Eviatar Bach, and Oliver R. A. Dunbar, *Nesterov Acceleration for Ensemble Kalman Inversion and Variants*, *Journal of Computational Physics* **535** (2025), 114063, DOI [`10.1016/j.jcp.2025.114063`](https://doi.org/10.1016/j.jcp.2025.114063) (`arXiv:2501.08779v2`, staged in `Revised_Manuscript.tex`).

All declarations live in the `Papers.arxiv_2501_08779` namespace and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom axioms.

## Formalization Notes

Source manuscript: Sydney Vernon, Eviatar Bach, and Oliver R. A. Dunbar, *Nesterov Acceleration for Ensemble Kalman Inversion and Variants*, *Journal of Computational Physics* **535** (2025), 114063, DOI `10.1016/j.jcp.2025.114063` (`arXiv:2501.08779v2`, compiled LaTeX source `Revised_Manuscript.tex`).

---

### 1. Initialization Subscript in Algorithm 1

1. **Source location (`Revised_Manuscript.tex`, `arXiv:2501.08779v2`, Section 2, Algorithm 1, lines 283–284)**:
   - Line 283: `Compute C_1^{u\mathcal{G}}, C_1^{\mathcal{G}\mathcal{G}}`
   - Line 284: `$u_1^{(n)} \gets u_0^{(n)} + \Delta t C^{u\mathcal{G}}_1(\Gamma + \Delta t C_1^{\mathcal{GG}})^{-1}(y - \mathcal{G}(u_1^{(n)})),\, \forall n=1,\dots,N$`

2. **Explanation**:
   - In the initialization step prior to the main loop (`for j = 1, …, J`), only the initial ensemble $\{u_0^{(n)}\}_{n=1}^N$ has been defined, whereas lines 283–284 print subscript `1` on $C_1^{u\mathcal{G}}$, $C_1^{\mathcal{G}\mathcal{G}}$, and $\mathcal{G}(u_1^{(n)})$ on the right-hand side. Read literally, this turns the explicit first EKI update into an unintended implicit fixed-point equation in $u_1$ that disagrees with the standard explicit EKI step from $u_0$ (cf. lines 288–289 in the loop body and the companion initializations from $u_0$ in Algorithm 2, lines 567–569, and Algorithm 3, lines 610–611).

3. **Compiling Lean counterexample (`Papers/arxiv-2501.08779/DiscreteEKIAndSubspace.lean`)**:
   - `Papers.arxiv_2501_08779.alg1_init_subscript_discrepancy`: on a two-particle linear Gaussian inverse problem in $\mathbb{R}^1$ with $\mathcal{G} = \mathrm{id}$, positive-definite $\Gamma = 1$, $\Delta t = 1 > 0$, distinct initial particles $u_0 = (-1, 1)$, and $y = 0$, the explicit EKI step $u_1 = \mathrm{ekiStep}(u_0) = (-1/2, 1/2)$ does not satisfy $u_1^{(n)} = u_0^{(n)} + \Delta t C_1^{u\mathcal{G}}(\Gamma + \Delta t C_1^{\mathcal{G}\mathcal{G}})^{-1}(y - \mathcal{G}(u_1^{(n)}))$, and no solution of that literal subscript-`1` relation equals $\mathrm{ekiStep}(u_0)$.

4. **Amended Lean declarations (`Papers/arxiv-2501.08779/DiscreteEKIAndSubspace.lean`, `ContinuousTimeLimit.lean`)**:
   - `Papers.arxiv_2501_08779.nesterovEkiSeq_one` and `Papers.arxiv_2501_08779.nesterovEkiAlgorithm_zero`, initializing $u_1 = \mathrm{ekiStep}\,\mathcal{G}\,\Gamma\,y\,\Delta t\,u_0$ from the initial ensemble $u_0$.

---

### 2. Drift Sign Convention in Appendix A Relative to Algorithm 1 and Eq. (9)

1. **Source location (`Revised_Manuscript.tex`, `arXiv:2501.08779v2`, Appendix A, lines 436–448, 504–505, and 513)**:
   - Lines 436–437 define $\mathcal{F}_n(\{w_j^{(\cdot)}\}) = C_j^{u\mathcal{G}}(\{w_j^{(\cdot)}\})(\Gamma + \Delta t C^{\mathcal{G}\mathcal{G}}(\{w_j^{(\cdot)}\}))^{-1}(y - \mathcal{G}(w_j^{(n)}))$ and $\overline{\mathcal{F}}_n(\{W^{(\cdot)}(t)\}) = C^{u\mathcal{G}}(\{W^{(\cdot)}(t)\})\Gamma^{-1}(y - \mathcal{G}(W^{(n)}(t)))$.
   - Line 442 (Eq. (A.1)): `$u^{(n)}_{j+1} = v^{(n)}_j - \Delta t \mathcal{F}_n(\{v_j^{(\cdot)}\})$`, and line 447 (Eq. (A.2)) writes `$-\!\sqrt{\Delta t}\mathcal{F}_n(\{v_j^{(\cdot)}\})$`.
   - Line 505 writes `$+\sqrt{\Delta t}\,\overline{\mathcal{F}}_n(\{U^{(\cdot)}(t)\})$`, while line 513 (Eq. (A.6)) writes `$\ddot U(t) + \frac{3}{t}\dot U(t) = -\overline{\mathcal{F}}_n(\{U^{(\cdot)}(t)\})$`.

2. **Explanation**:
   - Because $\mathcal{F}_n$ and $\overline{\mathcal{F}}_n$ already represent the covariance-preconditioned negative gradient direction $C^{u\mathcal{G}}\Gamma^{-1}(y - \mathcal{G}(u)) \approx -C^{uu}\nabla\mathcal{J}(u)$, Algorithm 1 (line 289), standard discrete EKI (Eq. (7d), line 220), line 505, and mean-field Nesterov-accelerated EKI (Eq. (9), line 259: $\ddot u + \lambda(t)\dot u = C^{u\mathcal{G}}\Gamma^{-1}(y - \mathcal{G}(u))$) all carry a $+$ sign in front of $\mathcal{F}_n$ and $\overline{\mathcal{F}}_n$. Carrying over the gradient-descent minus sign from $u_{j+1} = v_j - s\nabla\mathcal{J}(v_j)$ in Su, Boyd, and Candès (*JMLR* **17**(153), 2016) introduces a $-$ sign in Eqs. (A.1), (A.2), and (A.6).

3. **Compiling Lean counterexample (`Papers/arxiv-2501.08779/ContinuousTimeLimit.lean`)**:
   - `Papers.arxiv_2501_08779.appendixA_sign_discrepancy_witness`: exhibits a smooth $C^2$ three-particle trajectory in $\mathbb{R}^2$ for $\mathcal{G} = \mathrm{id}$ and positive-definite $\Gamma = I_2$ with non-degenerate empirical cross-covariance $C^{u\mathcal{G}}(U(1)) \neq 0$ and nonzero drift $\overline{\mathcal{F}}_0(U(1)) \neq -\overline{\mathcal{F}}_0(U(1))$, satisfying Algorithm 1's $+$ ODE $\ddot U^{(n)}(1) + 3\dot U^{(n)}(1) = +\overline{\mathcal{F}}_n(U(1))$ for every particle while giving a counterexample to the $-$ sign equation at $n = 0$.

4. **Amended Lean declarations (`Papers/arxiv-2501.08779/ContinuousTimeLimit.lean`)**:
   - `Papers.arxiv_2501_08779.ekiPlusStep_iff_dividedDiff`, `Papers.arxiv_2501_08779.nesterovEki_dividedDiff_eq`, `Papers.arxiv_2501_08779.IsEnsembleNesterovFlow`, `Papers.arxiv_2501_08779.dividedDiff_residual_isLittleO_iff_ode`, and `Papers.arxiv_2501_08779.isEnsembleNesterovFlow_iff_dividedDiff_isLittleO` formalize the $+$ sign consistent with Algorithm 1 and Eq. (9) (alongside `Papers.arxiv_2501_08779.ekiMinusStep_iff_dividedDiff` and `Papers.arxiv_2501_08779.minus_dividedDiff_residual_isLittleO_iff_minus_ode` recording the literal $-$ sign).

---

### 3. Index Inversion, Neumann Series Starting Index, and Resolvent Order in Appendix A

1. **Source location (`Revised_Manuscript.tex`, `arXiv:2501.08779v2`, Appendix A, lines 451, 468, 482, and 498)**:
   - Line 451: `via the ansatz $u^{(n)}_j = U^{(n)}(t) = U^{(n)}((j-2)\sqrt{\Delta t})$, that is, set $j = t/\sqrt{\Delta t} - 2$.`
   - Line 468: `$(\eb{A}-\Delta t \eb{B})^{-1} = \eb{A}^{-1}+\sum_{k=0}^\infty (\Delta t)^{k}(\eb{A}^{-1}\eb{B})^k\eb{A}^{-1} = o(\Delta t).$`
   - Line 482: `where we have used the fact that $\eb{D}^{-1}$ is of order $\Delta t$ for sufficiently small $\Delta t$.`
   - Line 498: `Using \eb{again the fact that} $\eb{D}^{-1}$ is $o(\Delta t)$ \eb{for $\Delta t$ sufficiently small}, we deduce ...`

2. **Explanation**:
   - **Index inversion (line 451)**: Solving $t = (j - 2)\sqrt{\Delta t}$ for $j$ gives $j = t/\sqrt{\Delta t} + 2$ (yielding $\frac{j-1}{j+2} = \frac{t/\sqrt{\Delta t} + 1}{t/\sqrt{\Delta t} + 4}$), whereas $j = t/\sqrt{\Delta t} - 2$ corresponds to $t = (j + 2)\sqrt{\Delta t}$ (yielding $\frac{j-1}{j+2} = 1 - \frac{3\sqrt{\Delta t}}{t}$). The two rational expressions are distinct for all $t, \Delta t > 0$, though they agree to order $1 - \frac{3\sqrt{\Delta t}}{t} + O(\Delta t)$, leaving the $\sqrt{\Delta t}$ asymptotic matching unchanged.
   - **Neumann series index and asymptotic order of $D^{-1}$ (lines 468, 482, 498)**: When $A^{-1}$ is separated in front of the Neumann series for $(A - \Delta t B)^{-1}$, the remaining sum begins at $k = 1$; starting at $k = 0$ double-counts the $k = 0$ term $A^{-1}$. Moreover, for $A = \Gamma$ positive definite and $D = \Gamma + \Delta t C^{\mathcal{G}\mathcal{G}}$, $D^{-1} \to \Gamma^{-1} \neq 0$ as $\Delta t \to 0^+$, so $D^{-1}$ is $O(1)$ with perturbation $D^{-1} - \Gamma^{-1} = O(\Delta t)$ rather than $O(\Delta t)$ or $o(\Delta t)$. Using $D^{-1} = O(1)$ and $D^{-1} - \Gamma^{-1} = O(\Delta t)$, both target consistency relations Eq. (A.4) and line 500 hold under mere continuity of $\mathcal{G}$.

3. **Compiling Lean counterexamples (`Papers/arxiv-2501.08779/ContinuousTimeLimit.lean`)**:
   - `Papers.arxiv_2501_08779.ansatzMomentumPlus_ne_ansatzMomentumMinus`: proves $\frac{t/\sqrt{\Delta t} + 1}{t/\sqrt{\Delta t} + 4} \neq \frac{t/\sqrt{\Delta t} - 3}{t/\sqrt{\Delta t}}$ for all $t > 0$ and $\Delta t > 0$.
   - `Papers.arxiv_2501_08779.neumann_zero_index_double_counts`: on any nonempty observation space `[Nonempty k]` with positive-definite $\Gamma$, evaluating $\Gamma^{-1} + \sum_{k=0}^\infty (\Delta t)^k (\Gamma^{-1} B)^k \Gamma^{-1}$ at $\Delta t = 0$ gives $2\Gamma^{-1} \neq \Gamma^{-1}$.
   - `Papers.arxiv_2501_08779.not_isBigO_inv_add_smul_empObsCov_step` and `Papers.arxiv_2501_08779.not_isLittleO_inv_add_smul_empObsCov`: on any nonempty observation space `[Nonempty k]` with positive-definite $\Gamma$, $(\Gamma + \Delta t C^{\mathcal{G}\mathcal{G}})^{-1}$ is neither $O(\Delta t)$ nor $o(\Delta t)$ as $\Delta t \to 0^+$.

4. **Amended Lean declarations (`Papers/arxiv-2501.08779/ContinuousTimeLimit.lean`)**:
   - `Papers.arxiv_2501_08779.isLittleO_ansatzMomentumPlus_sub_sqrt` and `Papers.arxiv_2501_08779.isLittleO_ansatzMomentumMinus_sub_sqrt` (first-order equivalence of both index substitutions).
   - `Papers.arxiv_2501_08779.matrix_inv_sub_smul_eq_tsum` (sum from $k = 0$ without leading $A^{-1}$) and `Papers.arxiv_2501_08779.matrix_inv_sub_smul_eq_add_tsum_succ` ($A^{-1}$ plus sum from $k + 1$).
   - `Papers.arxiv_2501_08779.isBigO_inv_add_smul_empObsCov_one` ($D^{-1} = O(1)$), `Papers.arxiv_2501_08779.isBigO_inv_add_smul_empObsCov_sub_inv` ($D^{-1} - \Gamma^{-1} = O(\Delta t)$), `Papers.arxiv_2501_08779.ekiStepField_ansatzNudged_sub_isLittleO_one` (Eq. (A.4)), and `Papers.arxiv_2501_08779.sqrt_smul_ekiStepField_sub_ekiDriftField_isLittleO` (line 500).

---

### 4. Logarithmic Asymptotic Remainder of the Recursive Momentum Schedule (Appendix B)

1. **Source location (`Revised_Manuscript.tex`, `arXiv:2501.08779v2`, Appendix B, lines 520–525)**:
   - Lines 520–522 define **Original** $\lambda_j = \frac{j-1}{j+2}$ and **Recursive** $\lambda_j = \theta_j(\theta_{j-1}^{-1} - 1)$ with $\theta_0 = 1$, $\theta_{j+1} = \frac{1}{2}(\sqrt{\theta_j^4 + 4\theta_j^2} - \theta_j^2)$.
   - Line 525 states that both the Original and Recursive definitions asymptotically behave as $1 - \frac{3}{j} + O(\frac{1}{j^2})$, a property needed for acceleration of Eq. (8) (citing Su, Boyd, and Candès, 2016).

2. **Explanation**:
   - For the Original schedule, $\frac{j-1}{j+2} - (1 - \frac{3}{j}) = \frac{6}{j(j+2)} = O(1/j^2)$. For the classical Nesterov Recursive schedule, however, $t_j = \theta_j^{-1}$ satisfies $t_{j+1}^2 - t_{j+1} = t_j^2$ with second-order logarithmic growth $t_j = \frac{j+2}{2} + \frac{1}{4}\log j + O(1)$ (cf. Su, Boyd, and Candès, *JMLR* **17**(153), 2016, Section 2). Substituting this expansion into $\lambda_j = (t_{j-1} - 1)/t_j$ produces a positive $\frac{3\log j}{2 j^2}$ term, so $j^2(\lambda_j - (1 - \frac{3}{j})) \to +\infty$ as $j \to \infty$ and literal $O(1/j^2)$ does not hold. The sharp remainder is $O((\log j)/j^2)$, which still implies the $1 - \frac{3}{j} + o(1/j)$ asymptotic condition governing the continuous-time $\frac{3}{t}$ damping coefficient.

3. **Compiling Lean counterexamples (`Papers/arxiv-2501.08779/MomentumSchedules.lean`)**:
   - `Papers.arxiv_2501_08779.tendsto_mul_sq_recursiveMomentum_sub_atTop`: proves $j^2(\mathrm{recursiveMomentum}(j) - (1 - 3/j)) \to +\infty$ as $j \to \infty$.
   - `Papers.arxiv_2501_08779.not_isBigO_recursiveMomentum_sub_inv_sq`: refutes $(\lambda_j - (1 - 3/j)) = O(1/j^2)$ for `Papers.arxiv_2501_08779.recursiveMomentum`.

4. **Amended Lean declarations (`Papers/arxiv-2501.08779/MomentumSchedules.lean`)**:
   - `Papers.arxiv_2501_08779.isBigO_originalMomentum_sub_inv_sq` ($1 - 3/j + O(1/j^2)$ for `originalMomentum`), `Papers.arxiv_2501_08779.isBigO_recursiveMomentum_sub_log_div_sq` (sharp $O((\log j)/j^2)$ remainder for `recursiveMomentum`), and `Papers.arxiv_2501_08779.isLittleO_recursiveMomentum_sub_inv` ($1 - 3/j + o(1/j)$ for `recursiveMomentum`).

---

### 5. Doubled Ensemble Mean in Algorithm 2

1. **Source location (`Revised_Manuscript.tex`, `arXiv:2501.08779v2`, Appendix C, Algorithm 2, lines 561, 569, and 575)**:
   - Line 561 (inside `compute_increment`): `$\delta u \gets \overline{u} + \Delta u (w(u) + \sqrt{N-1}\sqrt{\Omega(u)})$`
   - Line 569: `$u_1 \gets \overline{u}_0 + \delta u_0$`
   - Line 575: `$u_{j+1} \gets \overline{v}_j + \delta v_j$`

2. **Explanation**:
   - Including $\overline{u}$ inside the return value $\delta u$ of `compute_increment` on line 561 and adding $\overline{u}_0$ / $\overline{v}_j$ a second time in the outer updates on lines 569 and 575 produces $2\overline{u} + \Delta u (w(u) + \sqrt{N-1}\sqrt{\Omega(u)})$ (with $w(u) \in \mathbb{R}^N$ broadcast across the $N$ columns of $\sqrt{N-1}\sqrt{\Omega(u)}$). Doubling the mean shifts the Kalman posterior mean by $+\overline{u}$, moves an exact nonzero maximum-likelihood ensemble $u_0^{(n)} = u^* \neq 0$ ($y = \mathcal{G}(u^*)$) to $2u^* \neq u^*$, and causes updates to leave the affine span of the initial ensemble. Returning the centered increment $\Delta u (w(u)\mathbf{1}^\top + \sqrt{N-1}\sqrt{\Omega(u)})$ from `compute_increment` and adding $\overline{u}$ once in the outer update restores the standard ETKF/ETKI square-root update (Tippett et al., *Mon. Wea. Rev.* **131**, 2003).

3. **Compiling Lean counterexamples (`Papers/arxiv-2501.08779/TransformKalman.lean`)**:
   - `Papers.arxiv_2501_08779.alg2_doubled_mean_discrepancy`: for $N = 3 > 1$ particles in $\mathbb{R}^2$, $\mathcal{G} = \mathrm{id}$, positive-definite $\Gamma = I_2$, and $u^* = (1, 0)^\top \neq 0$ with $y = u^*$, adding the mean twice yields $2u^* \neq u^*$, whereas `Papers.arxiv_2501_08779.etkiStep` fixes $u^*$.
   - `Papers.arxiv_2501_08779.alg2_doubled_mean_affineSpan_discrepancy`: for $N = 3 > 1$ pairwise distinct particles in $\mathbb{R}^2$, $\mathcal{G} = \mathrm{id}$, and positive-definite $\Gamma = I_2$, every particle of the doubled-mean update escapes `affineSpan ℝ (Set.range u₀)`, whereas `Papers.arxiv_2501_08779.etkiStep` preserves `affineSpan ℝ (Set.range u₀)`.

4. **Amended Lean declarations (`Papers/arxiv-2501.08779/TransformKalman.lean`)**:
   - `Papers.arxiv_2501_08779.etkiIncrement` (centered ensemble increment) and `Papers.arxiv_2501_08779.etkiStep` (single addition of `Papers.arxiv_2501_08779.ensembleMean`), satisfying `Papers.arxiv_2501_08779.ensembleMean_etkiStep`, `Papers.arxiv_2501_08779.sampleParamCov_etkiStep`, `Papers.arxiv_2501_08779.etkiStep_const_of_exact_obs`, and `Papers.arxiv_2501_08779.nesterovEtkiSeq_mem_affineSpan`.

## Source & Attribution

- **Title**: *Nesterov Acceleration for Ensemble Kalman Inversion and Variants*
- **Author(s)**: Sydney Vernon, Eviatar Bach, Oliver R. A. Dunbar
- **Copyright**: Copyright © 2025 Sydney Vernon, Eviatar Bach, Oliver R. A. Dunbar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08779v2 (`arXiv:2501.08779v2`); DOI: https://doi.org/10.1016/j.jcp.2025.114063; Journal of Computational Physics, 535, 2025, 114063
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized in full (under standard Lean axioms)**:
  - **Inverse problem and mean-field theory (Sections 1.1, 1.2, and 2)**: Additive Gaussian observation law `y = G(u*) + η` (Eq. (1)), quadratic misfit cost `J(u)` and exact equivalence with Gaussian maximum-likelihood estimation (Eq. (2)), Fréchet derivative and negative gradient identity (Eq. (3)), population cross-covariance `C^{uG}` and quantitative `O(‖D²G‖)` Taylor remainder bound (Eq. (4)), first- and second-order covariance-preconditioned gradient and Nesterov flows (Eqs. (5), (6), (9)), and trajectory-level affine invariance under invertible affine reparameterizations `Φ(u) = B u + c` (`B ∈ GL_d(ℝ)`).
  - **Nesterov momentum schedules, Lyapunov decay, and objective non-monotonicity (Sections 1.3, 2, 3.3, and Appendix B)**: Original (`(j - 1)/(j + 2)`), Recursive (`θ_j(θ_{j-1}^{-1} - 1)`), and Constant (`c`) schedules (Appendix B), algebraic identification with `TauCeti.nesterovWeight`, sharp asymptotic expansions (`1 - 3/j + O(1/j²)` for Original, `1 - 3/j + O((log j)/j²)` and `1 - 3/j + o(1/j)` for Recursive, and failure of `1 - 3/j + o(1/j)` for Constant), Su–Boyd–Candès `O(1/t²)` Lyapunov energy decay for the continuous-time Nesterov ODE Eq. (8), and discrete non-monotonicity ("temporary bumps") contrasted with monotonic unaccelerated gradient descent (Section 3.3, line 405).
  - **Discrete EKI, Nesterov-accelerated EKI, and invariant subspaces (Sections 1.2, 2, and Appendix D)**: Empirical ensemble means and covariances, regularized discrete EKI step (Eq. (7d)), positive definiteness of `Γ + Δt C^{GG}` for `Δt ≥ 0`, small-timestep drift consistency as `Δt → 0`, particle-level momentum nudging (Algorithm 1), zero-momentum reduction, all-time affine and linear subspace invariance for arbitrary momentum schedules, and the `N - 1` affine dimension bound (Appendix D, line 643).
  - **Ensemble Transform Kalman Inversion and Unscented Kalman Inversion (Appendix C)**: Ensemble-space transform matrix `Ω(u)`, positive-definite symmetric square root `CFC.sqrt (etkiOmega G Γ u)`, zero-sum centering and all-ones eigenvector preservation, Sherman–Morrison–Woodbury equivalence with Kalman posterior mean and unbiased sample covariance updates, Nesterov-accelerated ETKI (Algorithm 2) and affine/linear subspace invariance; unscented spread `γ = √p min{√(4/p), 1}`, canonical prior/noise regularization (`r = m`, `Σ_ν = 2Γ`, `Σ_ω = (2 - α²)C`, `α ∈ (0, 1]`), exact Cholesky sigma-point moment recovery, Schur–Woodbury covariance update positivity, and all-step Cholesky well-posedness of Nesterov-accelerated UKI (Algorithm 3) for arbitrary nonlinear forward maps.
  - **Small-timestep continuous-time limit (Appendix A)**: Exact `√Δt` divided-difference formulation (Eqs. (A.1), (A.2)), second-order Peano `o(√Δt)` Taylor expansions on normed spaces, nudged trajectory expansion (Eq. (A.3)), matrix Neumann series and `O(Δt)` resolvent perturbation bounds in the Euclidean `L²` operator norm, empirical step-field consistency (Eq. (A.4), line 500) under mere continuity of `G`, exact `iff` asymptotic-matching characterization of the second-order ensemble Nesterov ODE (Eq. (A.6)), and an explicit global smooth 4-particle solution on `(0, ∞)` in `ℝ²`.
- **Empirical studies and open problems outside formal theorem scope**:
  - **Numerical experiments (Section 3.1–3.3 and Appendix D, Figures 1–5)**: Monte Carlo benchmark runs in `EnsembleKalmanProcesses.jl` on the exponential-sine, chaotic Lorenz '96, and 2D finite-difference Darcy flow inverse problems are empirical computational evaluations rather than formal theorems.
  - **Open theoretical questions noted by the authors (Section 2, line 255; Section 5, line 414; Appendix A, lines 300 and 515)**: Proving accelerated convergence rates for covariance-preconditioned Nesterov gradient flows and proving joint `N → ∞`, `Δt → 0` mean-field convergence from Eq. (A.6) to Eq. (9) are stated as open problems for future work in the source paper.

## Module Map

| Module | Source sections (`Revised_Manuscript.tex`) | Key contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2501.08779.lean` | Umbrella | Re-exports all six modules for `arXiv:2501.08779v2`. |
| `Papers/arxiv-2501.08779/CostAndMeanField.lean` | Sections 1.1, 1.2, 2 (Eqs. (1)–(6), (9)) | Gaussian observation law, quadratic misfit cost & MLE equivalence, Fréchet gradient, population cross-covariance & `O(‖D²G‖)` Taylor bound, covariance-preconditioned gradient/Nesterov flows, affine invariance, and bivariate Gaussian witnesses. |
| `Papers/arxiv-2501.08779/MomentumSchedules.lean` | Sections 1.3, 2, 3.3, Appendix B (Eq. (8)) | Original, Recursive, and Constant momentum schedules, `TauCeti.nesterovWeight` identities, sharp `O(1/j²)` vs. `O((log j)/j²)` and `o(1/j)` asymptotics, Su–Boyd–Candès `O(1/t²)` Lyapunov decay, and discrete objective overshoot witnesses. |
| `Papers/arxiv-2501.08779/DiscreteEKIAndSubspace.lean` | Sections 1.2, 2, Appendix D (Eq. (7d), Algorithm 1) | Empirical ensemble moments, regularized discrete EKI step, `Δt → 0` consistency, particle nudging, Nesterov-EKI recursion, affine & linear subspace invariance, and `N - 1` affine dimension bound. |
| `Papers/arxiv-2501.08779/TransformKalman.lean` | Appendix C (Algorithm 2) | Scaled anomaly matrices, `Ω(u)` and `CFC.sqrt (etkiOmega G Γ u)`, all-ones eigenvector preservation, Sherman–Morrison–Woodbury Kalman mean/covariance identities, Nesterov-ETKI subspace invariance, and exact-observation fixed points. |
| `Papers/arxiv-2501.08779/UnscentedKalman.lean` | Appendix C (Algorithm 3) | Unscented spread `γ`, canonical hyperparameter positivity, Cholesky sigma points, exact affine moment recovery, Schur–Woodbury covariance update positivity, and all-step Nesterov-UKI Cholesky well-posedness. |
| `Papers/arxiv-2501.08779/ContinuousTimeLimit.lean` | Section 2, Appendix A (Eqs. (A.1)–(A.6)) | `√Δt` divided differences, `nesterovEkiAlgorithm`, Peano `o(√Δt)` Taylor expansions, matrix Neumann series & `O(Δt)` resolvent perturbation bounds, empirical operator consistency, `iff` characterization of `IsEnsembleNesterovFlow`, and `powerLawEnsemble`. |

See `## Formalization Notes` for formalization notes and statement/pseudocode discrepancies identified in `arXiv:2501.08779v2`.
