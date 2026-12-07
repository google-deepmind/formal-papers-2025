# Convergence of the Micro-Macro Parareal Method for a Linear Scale-Separated Ornstein–Uhlenbeck SDE

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2501.19210v1` by Ignace Bossuyt, Giovanni Samaey, and Stefan Vandewalle, exported via `Papers.arxiv_2501_19210`.

## Formalization Notes

The notes below record minor statement and formula discrepancies observed in the compiled LaTeX source of **Ignace Bossuyt, Giovanni Samaey, and Stefan Vandewalle**, *Convergence of the micro-macro Parareal Method for a Linear Scale-Separated Ornstein-Uhlenbeck SDE: extended version* (`arXiv:2501.19210v1`), together with compiling Lean 4 counterexamples on genuine carriers satisfying the paper's standing assumptions and the corresponding proved amended statements. None of these items affect the validity of the paper's main approximation and micro-macro Parareal convergence theorems (Lemmas 7, 8, and 11).

---

### 1. Affine Parareal Summation Indices and Operator Powers in Lemma 4

- **Compiled source location (`arXiv:2501.19210v1`)**:
  - Section 3, Lemma 4 (`the_rest.tex`, lines 252–275, including Equations (20) and (21)),
  - Section 3 zeroth-iteration formulas (`the_rest.tex`, lines 285–334),
  - Appendix A (`appendices.tex`, lines 30–37 and 79–82).
- **Note**:
  1. In Equation (20) of Lemma 4 (`the_rest.tex`, lines 252–256), the summand inside $A_{\mathcal{C}}^{n-p}(\cdots)$ prints $- A_{\mathcal{C}} U_p^k$, applying one extra factor of $A_{\mathcal{C}}$ to $U_p^k$. In Appendix A (`appendices.tex`, line 36), the derivation writes $- U_p^k$ inside $A_{\mathcal{C}}^{n-p}(\cdots)$ (with a duplicate $\mathcal{R}$ symbol before $B_{\mathcal{F},p}$ on line 34). Similarly, the first line of Equation (21) (`the_rest.tex`, lines 263–269) prints $- A_{\mathcal{C}} E_p^k$ inside $A_{\mathcal{C}}^{n-p}(\cdots)$, whereas Appendix A (`appendices.tex`, line 78) writes $- E_p^k$.
  2. In the second line of Equation (21) (`the_rest.tex`, lines 270–273, repeated in `appendices.tex`, lines 79–81), the sum
     $$\sum_{p=1}^{n-1} A_{\mathcal{C}}^{n-p-1}\left(\mathcal{R} A_{\mathcal{F}} e_p^k - \sum_{p=1}^{n-1} A_{\mathcal{C}}^{n-p} E_p^k\right)$$
     places $-\sum_{p=1}^{n-1} A_{\mathcal{C}}^{n-p} E_p^k$ inside the outer $\sum_{p=1}^{n-1} A_{\mathcal{C}}^{n-p-1}(\cdots)$ parentheses rather than subtracting it outside the outer sum (or writing $- A_{\mathcal{C}} E_p^k$ pointwise inside $A_{\mathcal{C}}^{n-p-1}(\cdots)$); note also that shifting $\mathcal{R} A_{\mathcal{F}} e_{n-1}^k + \sum_{p=1}^{n-1} A_{\mathcal{C}}^{n-p} \mathcal{R} A_{\mathcal{F}} e_{p-1}^k$ to $\sum_{p=1}^{n-1} A_{\mathcal{C}}^{n-p-1} \mathcal{R} A_{\mathcal{F}} e_p^k$ drops the $p = 0$ term using $e_0^k = 0$.
  3. In the zeroth-iteration rollout formulas following Lemma 4 (`the_rest.tex`, lines 291, 302, 325–329), unrolling $x_{m+1} = A x_m + B(t_m)$ from $m = 0$ produces $\sum_{p=1}^n A^{p-1} B(t_{n-p})$ rather than $\sum_{p=1}^n A^p B(t_{n-p})$.
- **Compiling Lean counterexamples**:
  In `Papers/arxiv-2501.19210/Parareal.lean`, on dissipative scalar propagators ($A_{\mathcal{C}} = \frac{1}{2}\mathrm{id}$, $A_{\mathcal{F}} = \frac{1}{4}\mathrm{id}$, $B_{\mathcal{C}} = B_{\mathcal{F}} = 0$, $\mathcal{R} = \mathcal{L} = \mathrm{id}$, $\mathcal{M}(X, u) = X$, $X_0 = u_0 = 1$):
  - `Papers.arxiv_2501_19210.errata_eq13_counterexample` refutes the printed extra-$A_{\mathcal{C}}$ form of Equation (20) at $(k, n) = (0, 2)$ and $(1, 2)$.
  - `Papers.arxiv_2501_19210.errata_eq14_first_counterexample` refutes the printed first line of Equation (21) at $(k, n) = (0, 2)$ and $(1, 3)$.
  - `Papers.arxiv_2501_19210.errata_eq14_nested_sum_counterexample` refutes the printed nested-sum second line of Equation (21) at $(k, n) = (0, 3)$ ($E_3^1 = -5/64 \neq -15/64$).
- **Amended Lean statements**:
  `pararealMacro_affine_succ_eq`, `pararealMacroError_affine_succ_eq_first`, `pararealMacroError_affine_succ_eq_second`, `pararealMacroError_affine_succ_eq_second_sub`, `pararealError_affine_succ_eq_homogeneous_step`, `pararealMacro_affine_zero_eq`, `exactMicro_affine_eq`, and `pararealMacroError_affine_zero_eq` in `Papers/arxiv-2501.19210/Parareal.lean`. The qualitative statement of Lemma 4 — that all coarse and fine inhomogeneities cancel identically from the error recursion for iterations $k \ge 1$ — holds in full generality.

---

### 2. Full-Interval `(0, 1)` vs Small-$\epsilon$ `(0, \epsilon_0)` Bounds on $B_\Sigma(\epsilon)^{-1} b_\Sigma$ in Appendix B

- **Compiled source location (`arXiv:2501.19210v1`)**:
  - Section 4.4 standing assumptions (`the_rest.tex`, lines 673–675),
  - Appendix B, Lemma 9 (`appendices.tex`, lines 109–119), Corollary 1 (`appendices.tex`, lines 164–177), and Lemma 10 (`appendices.tex`, lines 200–214 and 267–279, including Equation (64) and the steady-state expansion in the proof of Lemma 10).
- **Note**:
  1. In Section 4.4 (`the_rest.tex`, line 674), the standing assumptions state $\lambda_{\Sigma,-} \le \lambda_\Sigma \le \lambda_{\Sigma,+}$ (for the $\epsilon$-independent reduced rate $\lambda_\Sigma$) together with $\lambda_\Sigma \neq 0$ and $\lambda_{\Sigma,\epsilon} \neq 0$ for all $\epsilon \in (0, 1)$, without requiring a uniform positive lower bound $0 < \lambda_{\Sigma,-} \le |\lambda_{\Sigma,\epsilon}|$ across all $\epsilon \in (0, 1)$. Meanwhile, Lemma 9 and Corollary 1 claim $\epsilon$-independent upper bounds on $\|\mathcal{R}_{\mathrm{SDE}}^\perp(B_\Sigma(\epsilon)^{-1} b_\Sigma)\|$ for all $\epsilon \in (0, 1)$, and Lemma 10 (lines 201–202) prints both `for all \epsilon < \epsilon_0` and a second line `for all \epsilon \in (0, 1)` (while also writing $b_\Sigma^{-1}$ in place of the vector $b_\Sigma$ in Equation (64) of Lemma 10, the two-term triangle-inequality split in the proof of Lemma 10, and the transient model error bound of Lemma 11, and omitting the minus sign and $\det A_\Sigma(\epsilon)$ denominator in the intermediate steady-state identity in the proof of Lemma 10).
  2. Under the Section 4.4 standing assumptions, $\lambda_{\Sigma,\epsilon}$ can be strictly positive and bounded on $(0, 1)$ while satisfying $\lim_{\epsilon \to 1^-} \lambda_{\Sigma,\epsilon} = 0$, causing $B_\Sigma(\epsilon)^{-1} b_\Sigma$ to diverge as $\epsilon \to 1^-$.
- **Compiling Lean counterexamples**:
  In `Papers/arxiv-2501.19210/InhomogeneousCovariance.lean`, for $(\alpha, \beta, \gamma, \zeta, \sigma, \mu_{\Sigma,-}) = (1, 1, -1/4, -1, 1, 1/5)$:
  - `Papers.arxiv_2501_19210.errata_inhomogeneity_assumptions` proves `HasOUCovarianceAssumptions 1 1 (-1/4) (-1) (1/5)`, with $\lambda_\Sigma = 3/2 \neq 0$, uniform spectral margin $1/5$ for $A_\Sigma(\epsilon)$ on $[0, 1]$, and $\lambda_{\Sigma,\epsilon} = \frac{3(1-\epsilon)}{2(1 - 3\epsilon/4)} > 0$ for every $\epsilon \in (0, 1)$.
  - `Papers.arxiv_2501_19210.errata_lemma10_unbounded_on_Ioo` and `Papers.arxiv_2501_19210.errata_cor1_unbounded_on_Ioo` prove that $\|\mathcal{R}_{\mathrm{SDE}}^\perp(B_\Sigma(\epsilon)^{-1} b_\Sigma)\|$ (and hence $\|\mathcal{R}_{\mathrm{SDE}}^\perp(\Sigma_0 - B_\Sigma(\epsilon)^{-1} b_\Sigma)\|$ at $\Sigma_0 = 0$) has no finite upper bound across $\epsilon \in (0, 1)$.
  - `Papers.arxiv_2501_19210.errata_lemma11_unbounded_on_Ioo` proves that $|\sigma^2/\lambda_\Sigma - \mathcal{R}_{\mathrm{SDE}}(B_\Sigma(\epsilon)^{-1} b_\Sigma)| \le C \epsilon$ fails to hold uniformly on $(0, 1)$.
- **Amended Lean statements**:
  Because $\lim_{\epsilon \to 0} \lambda_{\Sigma,\epsilon} = \lambda_\Sigma \neq 0$ (`tendsto_ouLambdaSigmaEps_nhds_zero`), $|\lambda_{\Sigma,\epsilon}| \ge |\lambda_\Sigma|/2 > 0$ holds automatically on $(0, \epsilon_0)$ for a threshold $\epsilon_0 \in (0, 1)$ depending only on $(\alpha, \beta, \gamma, \zeta)$. In `Papers/arxiv-2501.19210/InhomogeneousCovariance.lean`:
  - `lemma_norm_inhomogeneity`, `lemma_distance_from_initial_condition`, and `lemma_steady_state_slow_variance_error` prove Lemma 9, Corollary 1, and Lemma 10 on $(0, \epsilon_0)$ under `HasOUCovarianceAssumptions` (and `lemma_norm_inhomogeneity_uniform` proves Lemma 9 across all of $(0, 1)$ under an explicit uniform lower bound $0 < \lambda_{\min} \le |\lambda_{\Sigma,\epsilon}|$).
  - `restrictClassical_ouBSigmaInvCLM_ouForcingSigma` establishes the exact algebraic formula $\mathcal{R}_{\mathrm{SDE}}(B_\Sigma(\epsilon)^{-1} b_\Sigma) = \frac{\sigma^2}{\lambda_{\Sigma,\epsilon}} + \frac{2\beta^2\sigma^2\epsilon}{\lambda_{\Sigma,\epsilon}\det A_\Sigma(\epsilon)}$ for the intermediate steady-state identity in the proof of Lemma 10.
  - `lemma_transient_model_error` proves that **Lemma 11 holds across the entire interval $\epsilon \in (0, 1)$** under `HasOUCovarianceAssumptions` without restriction, because $(e^{t B_\Sigma(\epsilon)} - I) B_\Sigma(\epsilon)^{-1} b_\Sigma = \int_0^t e^{r B_\Sigma(\epsilon)} b_\Sigma\,dr$ remains smooth and bounded at $\epsilon = 1$ even when $B_\Sigma(1)$ is singular. Consequently, Lemma 7 (`lemma_nonhomogeneous_error`) and Lemma 8 (`lemma_convergence_mMParareal_variance`) hold under `HasOUCovarianceAssumptions` with no extra assumptions.

---

### 3. Sign Convention in the Inline Conditional Invariant Gaussian Formula

- **Compiled source location (`arXiv:2501.19210v1`)**:
  Section 4.1 (`the_rest.tex`, line 404).
- **Note**:
  Line 404 writes $U^\infty(y \mid x) = \mathcal{N}(\gamma x / \zeta, \sigma^2 / (2\zeta))$ without minus signs. For the dissipative fast Ornstein–Uhlenbeck process $dy = \frac{\gamma x + \zeta y}{\epsilon}\,dt + \frac{\sigma}{\sqrt{\epsilon}}\,dW_2$ ($\zeta < 0$), the unnegated variance $\sigma^2/(2\zeta)$ is strictly negative whenever $\sigma \neq 0$, and integrating $\alpha X + \beta y$ against mean $+\gamma X / \zeta$ yields $(\alpha + \beta\gamma/\zeta)X$ rather than the paper's own reduced drift $(\alpha - \beta\gamma/\zeta)X$ displayed on lines 398 and 410.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2501_19210.uncorrected_ouSlowDrift_ne_ouReducedMeanRate` in `Papers/arxiv-2501.19210/OrnsteinUhlenbeck.lean`.
- **Amended Lean definition and theorems**:
  `Papers.arxiv_2501_19210.ouCondInvariantLaw` in `Papers/arxiv-2501.19210/OrnsteinUhlenbeck.lean` defines $U^\infty(y \mid x) = \mathcal{N}(-\gamma x / \zeta, -\sigma^2 / (2\zeta))$, for which `integral_ouSlowDrift_condInvariantLaw` and `integral_ouSlowDiffSq_condInvariantLaw` recover the exact reduced SDE coefficients $(\alpha - \beta\gamma/\zeta)X$ and $\sigma^2$.

## Source & Attribution

- **Title**: *Convergence of the micro-macro Parareal Method for a Linear Scale-Separated Ornstein-Uhlenbeck SDE: extended version*
- **Author(s)**: Ignace Bossuyt, Giovanni Samaey, Stefan Vandewalle (listed on the manuscript title page as Ignace Bossuyt, Stefan Vandewalle, and Giovanni Samaey)
- **Copyright**: Copyright © 2025 Ignace Bossuyt, Giovanni Samaey, Stefan Vandewalle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.19210 (`arXiv:2501.19210v1`, `arXiv:2501.19210`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, property, lemma, corollary, remark, and convergence theorem in Sections 2–6 and Appendices A–B of `arXiv:2501.19210v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external megatheorem assumptions.

In accordance with the paper's analytical moment-ODE formulation (Sections 4–6, which analyze model-reduction error under exact propagators for the first- and second-moment ODEs):

- The two-dimensional scale-separated Ornstein–Uhlenbeck SDE drift and diffusion matrices (`ouDriftMatrix`, `ouDiffusionMatrix`), the conditional invariant Gaussian probability measure $U^\infty(y \mid x)$ (`ouCondInvariantLaw` via `ProbabilityTheory.gaussianReal`), and the Lebesgue/measure-theoretic averaging integrals deriving the reduced slow drift $(\alpha - \beta\gamma/\zeta)X$ and diffusion $\sigma^2$ (`integral_ouSlowDrift_condInvariantLaw`, `integral_ouSlowDiffSq_condInvariantLaw`) are formalized directly on `MeasureTheory.Measure ℝ`.
- The three-component covariance ODE $\dot{\Sigma} = B_\Sigma(\epsilon)\Sigma + b_\Sigma$ (`ouInhomCovSol`) is bridged directly via symmetric $2 \times 2$ matrix embedding (`ouCovMatrix`) to the differential matrix Lyapunov equation $\dot{P} = D P + P D^\top + G G^\top$ and the Ornstein–Uhlenbeck controllability-Gramian covariance `Matrix.ouCovariance` (`hasDerivAt_ouCovMatrix_iff`, `ouCovMatrix_ouInhomCovSol_eq_ouCovariance`).
- Section 6's numerical benchmark configuration (`testAlpha = -1`, `testBeta = -1`, `testGamma = 1/10`, `testZeta = -1`, `testSigma = 1/2`, `T = 10`, `N = 10`, initial state $(100, 100, 0, 0, 0)$) is verified analytically in Lean: uniform positive real-part spectral margin $9/10$ of $A_\Sigma(\epsilon)$ on $[0, 1]$, invertibility of $A_\Sigma(\epsilon)$ and $B_\Sigma(\epsilon)$ on $(0, 1)$, and simultaneous unconditional Parareal convergence bounds for the mean, inhomogeneous covariance, and full 5D SDE moment systems on a nonempty scale-separation interval $(0, \epsilon_{\mathrm{bench}})$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2501.19210v1`) | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section 2 (intro), Section 3, Appendix A | `Papers/arxiv-2501.19210/Parareal.lean` | General micro-macro Parareal iteration, classical Parareal finite termination ($n \le k$), affine error propagation and inhomogeneity cancellation for $k \ge 1$ (Lemma 4), zeroth-iteration rollout formulas, and even/odd scale-separation induction engines |
| Section 2.1, Section 2.2 (Property 1) | `Papers/arxiv-2501.19210/SingularPerturbation.lean` | Euclidean slow-fast carrier `MicroState d`, classical coupling operators ($\mathcal{R}, \mathcal{M}, \mathcal{L}$), matching continuity bound, `HasSpectralMargin`, boundary-layer time $t_\epsilon^{\mathrm{BL}}$, and uniform multiscale ODE singular perturbation bounds (Lemma 1) |
| Section 2.2 (Lemma 2), Section 2.3 (Lemma 3) | `Papers/arxiv-2501.19210/MultiscaleParareal.lean` | Exact fine/coarse linear step propagators, affine multiscale one-step error bounds, and micro-macro Parareal convergence under conditional-equilibrium lifting (`lemma_micro_macro_convergence`) and initial-condition lifting (`lemma_no_lifting`) |
| Section 4.1–4.4, Section 5.1 | `Papers/arxiv-2501.19210/OrnsteinUhlenbeck.lean` | Multiscale OU drift/diffusion matrices, conditional Gaussian averaging, mean and covariance moment ODEs (`Matrix.ouCovariance` bridge), $\lambda_{\Sigma,\epsilon} \to \lambda_\Sigma$ (Remark 1), 5D/2D SDE coupling operators, Schur-complement inverse $B_\Sigma(\epsilon)^{-1}$ (Lemma 5), uniform $A_\Sigma(\epsilon)$ decay (Property 2), and homogeneous covariance bounds (Lemma 6) |
| Section 5.1 (slow bound), Section 5.2, Appendix B | `Papers/arxiv-2501.19210/InhomogeneousCovariance.lean` | Exact inhomogeneous covariance and reduced variance flows (`ouInhomCovSol`, `ouInhomReducedCovSol`), steady-state shift formulas, amended bounds for $B_\Sigma(\epsilon)^{-1} b_\Sigma$ (Lemma 9, Corollary 1, Lemma 10), uniform $(0, 1)$ transient model error (Lemma 11), and $O(\epsilon)$ inhomogeneous slow-variance error on $[0, T]$ (Lemma 7) |
| Section 4.3, Section 5, Section 5.3, Section 6 | `Papers/arxiv-2501.19210/Convergence.lean` | First-moment Parareal convergence, main inhomogeneous covariance Parareal convergence (`lemma_convergence_mMParareal_variance`, Lemma 8), full 5D SDE moment Parareal decoupling and convergence (`theorem_ou_moment_parareal_convergence`), and Section 6 benchmark verification (`section6_benchmark_parareal_convergence`) |

## Key Formalized Results

- **Affine Parareal Inhomogeneity Cancellation (`Parareal.lean`)**: `pararealMacroError_affine_succ_eq_first`, `pararealMacroError_affine_succ_eq_second`, `pararealMicroError_affine_succ_succ`, and `pararealError_affine_succ_eq_homogeneous_step` prove that for any affine coarse and fine propagators $X \mapsto A_{\mathcal{C}} X + B_{\mathcal{C},n}$ and $u \mapsto A_{\mathcal{F}} u + B_{\mathcal{F},n}$, all inhomogeneous forcing terms cancel identically from the macro and micro error transitions for iterations $k + 1 \ge 1$.
- **Linear Multiscale ODE Parareal Convergence (`SingularPerturbation.lean`, `MultiscaleParareal.lean`)**: `lemma_properties_multiscale_system` proves the uniform $O(\epsilon)$ slow-variable approximation on $[0, T]$ and post-boundary-layer fast contraction on $[t_\epsilon^{\mathrm{BL}}, T]$; `lemma_micro_macro_convergence` and `lemma_no_lifting` establish $O(\epsilon^{1 + \lceil k/2 \rceil})$ / $O(\epsilon^{1 + \lfloor k/2 \rfloor})$ error decay under conditional-equilibrium lifting and $O(\epsilon^{\lceil (k+1)/2 \rceil})$ / $O(\epsilon^{\lfloor (k+1)/2 \rfloor})$ error decay under initial-condition lifting whenever $\Delta t > t_\epsilon^{\mathrm{BL}}$.
- **Inhomogeneous OU Covariance Model Reduction (`OrnsteinUhlenbeck.lean`, `InhomogeneousCovariance.lean`)**: `lemma_inverse_B_Sigma` constructs the two-sided block Schur-complement inverse of $B_\Sigma(\epsilon)$; `lemma_property_matrix_A_Sigma` proves $\epsilon$-uniform exponential decay and inverse norm bounds for the $\epsilon$-dependent fast matrix $A_\Sigma(\epsilon)$; `lemma_transient_model_error` (Lemma 11) proves $\sup_{t \in [0, T]} |(e^{\lambda_\Sigma t} - 1)\frac{\sigma^2}{\lambda_\Sigma} - \mathcal{R}_{\mathrm{SDE}}((e^{t B_\Sigma} - I) B_\Sigma^{-1} b_\Sigma)| \le C\epsilon$ across all $\epsilon \in (0, 1)$; and `lemma_nonhomogeneous_error` (Lemma 7) establishes the $O(\epsilon)$ slow-variance trajectory approximation on $[0, T]$ with $\epsilon_0 \in (0, 1)$ independent of $\sigma$ and $\Sigma_0$.
- **Multiscale OU Parareal Convergence & Benchmark Verification (`Convergence.lean`)**: `lemma_convergence_mMParareal_variance` (Lemma 8) and `theorem_ou_moment_parareal_convergence` prove $O(\epsilon^{\lceil (k+1)/2 \rceil})$ macro error and $O(\epsilon^{\lfloor (k+1)/2 \rfloor})$ micro error for both the 3D inhomogeneous covariance system and the coupled 5D mean-covariance SDE moment system, instantiated unconditionally on the Section 6 test problem in `section6_benchmark_parareal_convergence`.
