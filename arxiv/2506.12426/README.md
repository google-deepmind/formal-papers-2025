# The Gierer-Meinhardt System in the Entire Space with Non-Local Proliferation Rates

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2506.12426v1` in `namespace Papers.arxiv_2506_12426`.

## Formalization Notes

Source: Marius Ghergu, Nikos I. Kavallaris, and Yasuhito Miyamoto, *"The Gierer-Meinhardt system in the entire space with non-local proliferation rates"*, `arXiv:2506.12426v1` (`GM_Nonlocal.tex`), *Journal of Differential Equations* (2025), DOI `https://doi.org/10.1016/j.jde.2025.113559`.

All main results of the paper (Theorem 2.1, Theorem 2.2, and Theorem 2.3(i)–(ii)) hold as stated. During formalization of the preliminary and intermediate lemmas in Sections 3 and 4, three minor hypothesis or quantifier refinements were identified and accompanied by machine-checked counterexamples and sharp amended statements.

---

### 1. Section 3.1, Lemma 3.1 (`GM_Nonlocal.tex` lines 376–385) — Basepoint Finiteness of $J * f$ for Non-Integrable Kernels

- **Compiled statement**: Assumes $J \in C^1(\mathbb{R}^N \setminus \{0\})$ is positive and satisfies condition `(2.2)` ($J(z) \le c \|z\|^{\theta - N}$ and $\|\nabla J(z)\| \le c \|z\|^{\theta - N - 1}$ on $\mathbb{R}^N \setminus \{0\}$ for some $0 < \theta < N$), $\theta - 1 < N / r < \theta$ with $r > 1$, and $f \in L^r(\mathbb{R}^N)$ is nonnegative, concluding that $(J * f) \in C^{0, \theta - N/r}(\mathbb{R}^N)$ with $|(J * f)(x) - (J * f)(y)| \le C \|f\|_{L^r} \|x - y\|^{\theta - N/r}$.
- **Observation**: Condition `(2.2)` does not require $J \in L^1(\mathbb{R}^N)$ and is satisfied by the Riesz potential kernel $J(y) = \|y\|^{\theta - N}$ (as noted at `GM_Nonlocal.tex` line 324). Without assuming $J \in L^1(\mathbb{R}^N)$ or finiteness of $(J * f)(x_0)$ at one point $x_0 \in \mathbb{R}^N$, the convolution integral $\int_{\mathbb{R}^N} J(x - z) f(z)\,dz$ can diverge at every $x \in \mathbb{R}^N$ even when $f \in L^r(\mathbb{R}^N)$ is smooth and strictly positive. Specifically, for $N = 1$, $\theta = 3/4 \in (0, 1)$, $r = 2 > 1$ (so $\theta - 1 = -1/4 < 1/2 = N/r < 3/4 = \theta$), $J(y) = |y|^{-1/4}$, and $f(z) = (1 + |z|^2)^{-5/16} \in L^2(\mathbb{R})$, the integrand decays like $|z|^{-7/8}$ as $|z| \to \infty$ and is non-integrable at every $x \in \mathbb{R}$.
- **Formalized counterexample**: `Papers.arxiv_2506_12426.exists_memLp_not_integrable_kernelConv` in `Papers/arxiv-2506.12426/KernelHolder.lean`.
- **Amended statements**:
  1. The Appendix proof (`GM_Nonlocal.tex` lines 1168–1242) establishes unconditionally that the difference integrand $z \mapsto (J(x - z) - J(y - z)) f(z)$ is integrable on $\mathbb{R}^N$ with $\big|\int_{\mathbb{R}^N} (J(x - z) - J(y - z)) f(z)\,dz\big| \le C \|f\|_{L^r} \|x - y\|^{\theta - N/r}$, formalized as `Papers.arxiv_2506_12426.integrable_sub_kernel_mul_and_abs_integral_le`.
  2. Assuming in addition that $z \mapsto J(x_0 - z) f(z)$ is integrable at a single point $x_0 \in \mathbb{R}^N$ (which holds in every application of Lemma 3.1 in Sections 4, 5, and 6 via Lemmas 3.2, 3.3, and 3.4), $z \mapsto J(x - z) f(z)$ is integrable at every $x \in \mathbb{R}^N$ and $J * f \in C^{0, \theta - N/r}(\mathbb{R}^N)$ satisfies the stated global Hölder seminorm bound, formalized as `Papers.arxiv_2506_12426.integrable_kernelConv_and_abs_sub_le`, `Papers.arxiv_2506_12426.holderWith_kernelConv`, and `Papers.arxiv_2506_12426.memHolder_kernelConv`.

---

### 2. Section 3.2, Lemma 3.8 (`GM_Nonlocal.tex` lines 662–673) — Non-Trivial Decay Exponent $a + b > 0$

- **Compiled statement**: Assumes $s \ge 0$, $\mu > 0$, and $K \in C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$ is positive with $K(x) \simeq (1 + \|x\|)^{-a} e^{-b \|x\|}$ for $a, b \ge 0$ and $\mu > \max\{2a/(1+s) + 2((a+b)/(1+s))^2,\, N(a+b)/(1+s)\}$, concluding that problem `(2.13)` ($-\Delta w + \mu w = K(x) / w^s$, $w > 0$ in $\mathbb{R}^N$, and $w(x) \to 0$ as $\|x\| \to \infty$) admits a unique solution $w \in C^2(\mathbb{R}^N)$ satisfying $w(x) \simeq (1 + \|x\|)^{-a/(1+s)} e^{-b \|x\|/(1+s)}$.
- **Observation**: The boundary choice $a = b = 0$ is permitted by $a, b \ge 0$ (reducing the lower bound on $\mu$ to $\mu > 0$) and allows the constant profile $K \equiv 1$. For $K \equiv 1$, the comparison profile $\Psi_{0,0} \equiv 1$ does not vanish at infinity, and no positive $C^2(\mathbb{R}^N)$ solution of $-\Delta w + \mu w = w^{-s}$ can satisfy $w(x) \to 0$ as $\|x\| \to \infty$ (since near infinity $w(x)$ would be arbitrarily small and hence $\Delta w(x) = \mu w(x) - w(x)^{-s}$ would be strictly negative and bounded away from zero, contradicting positivity via a quadratic comparison test).
- **Formalized counterexample**: `Papers.arxiv_2506_12426.not_exists_isSingularEllipticSolution_const_one` in `Papers/arxiv-2506.12426/SingularComparison.lean`.
- **Formalized statement**: Requiring $a + b > 0$ alongside $a, b \ge 0$ ensures $\Psi_{a/(1+s), b/(1+s)}(x) \to 0$ as $\|x\| \to \infty$ and yields existence, uniqueness, and global comparability $w \simeq \Psi_{a/(1+s), b/(1+s)}$, formalized as `Papers.arxiv_2506_12426.existsUnique_isSingularEllipticSolution` in `Papers/arxiv-2506.12426/SingularExistence.lean`. In every application of Lemma 3.8 in the paper, $a + b > 0$ holds strictly ($b > 0$ in Section 4, $a > 0$ in Section 5, and $a m - \theta > 0$ in Section 6).

---

### 3. Section 4, Lemma 4.2 (`GM_Nonlocal.tex` lines 850–853) — Dependence of $(d_1, D_1, d_2, D_2)$ on $(\lambda, \mu)$

- **Compiled statement**: States that given $C_1 > c_1 > 0$ and $C_2 > c_2 > 0$, there exist constants $c, C > 0$ depending on $c_1, C_1, c_2, C_2, p, q, m, s$ and constants $D_1 > d_1 > 0$, $D_2 > d_2 > 0$ such that for all $\lambda$ and $\mu$ satisfying `(2.8)` ($\mu \ge C$ and $\lambda^{p(s+1)/q - m} \ge c \mu$), relations `(4.10a)`–`(4.10d)` hold.
- **Observation**: Relation `(4.10a)` requires the equality $d_1 = \alpha / (2 \lambda)$, which varies strictly with $\lambda > 0$, and the second inequality in `(4.10b)` ($\beta \le (\lambda / 4) D_1$) also depends on the upper source bound $\beta$. Indeed, the proof (`GM_Nonlocal.tex` lines 854–868) defines $d_1, d_2, D_1, D_2$ as explicit functions of $(\lambda, \mu)$ via `(4.10a)` and `(4.12)`–`(4.14)`, and in the proof of Theorem 2.1 the mortality rates $(\lambda, \mu)$ are fixed before constructing the invariant box $\mathscr{X}$. Consequently, no $(\lambda, \mu)$-independent quadruple $(d_1, D_1, d_2, D_2)$ can satisfy `(4.10a)`–`(4.10d)` simultaneously for all $(\lambda, \mu)$ in the unbounded region `(2.8)`.
- **Formalized counterexamples**: `Papers.arxiv_2506_12426.not_exists_lambda_independent_invariantBox` and `Papers.arxiv_2506_12426.exists_admissible_params_not_exists_lambda_independent_invariantBox` in `Papers/arxiv-2506.12426/ParameterThresholds.lean`.
- **Formalized statement**: Quantifying $\exists c, C > 0$ (depending on $\alpha, \beta, c_1, C_1, c_2, C_2, p, q, m, s$) before $\forall \lambda > 0,\, \mu \ge C$ with $\lambda^{p(s+1)/q - m} \ge c \mu$, the explicit $(\lambda, \mu)$-dependent constants `boxLowerU`, `boxUpperU`, `boxLowerV`, and `boxUpperV` from `(4.10a)` and `(4.12)`–`(4.14)` satisfy $0 < d_1 < D_1$, $0 < d_2 < D_2$, and all inequalities `(4.10a)`–`(4.10d)`, formalized as `Papers.arxiv_2506_12426.exists_mortality_thresholds_invariantBox` and `Papers.arxiv_2506_12426.exists_mortality_thresholds_invariantBox_and_gt` in `Papers/arxiv-2506.12426/ParameterThresholds.lean`.

## Source & Attribution

- **Title**: *The Gierer-Meinhardt system in the entire space with non-local proliferation rates*
- **Author(s)**: Marius Ghergu, Nikos I. Kavallaris, Yasuhito Miyamoto
- **Copyright**: Copyright © 2025 Marius Ghergu, Nikos I. Kavallaris, Yasuhito Miyamoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12426 (`arXiv:2506.12426`, version `arXiv:2506.12426v1`); DOI: https://doi.org/10.1016/j.jde.2025.113559; *Journal of Differential Equations* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

This directory formalizes the existence and nonexistence theory for positive classical solutions $u, v \in C^2(\mathbb{R}^N)$ ($N \ge 1$) to the steady-state Gierer-Meinhardt system with non-local proliferation rates:
$$
\begin{cases}
  -\Delta u + \lambda u = \dfrac{J * u^p}{v^q} + \rho(x) & \text{in } \mathbb{R}^N, \\[6pt]
  -\Delta v + \mu v = \dfrac{J * u^m}{v^s} & \text{in } \mathbb{R}^N, \\[4pt]
  u(x), v(x) \to 0 & \text{as } \|x\| \to \infty,
\end{cases}
$$
where $p > 1$, $q, m, s, \lambda, \mu > 0$, $\rho \in C^{0,\gamma}(\mathbb{R}^N)$ ($0 < \gamma < 1$) is positive, $J \in C^1(\mathbb{R}^N \setminus \{0\})$ is positive with singular Riesz control $J(z) \le c \|z\|^{\theta - N}$ and $\|\nabla J(z)\| \le c \|z\|^{\theta - N - 1}$ ($0 < \theta < N$), and the reaction exponents satisfy the anti-Turing condition
$$
\sigma := \frac{m q}{(p - 1)(s + 1)} \le 1.
$$

Across three classes of convolution kernels $J$, existence of positive classical solutions holds along the mortality region $\mu \ge C$ and $\lambda^{p(s+1)/q - m} \ge c \mu$:

1. **Exponential kernel decay (Theorem 2.1)**: When $0 < \sigma \le 1$, $\rho(x) \simeq (1 + \|x\|)^{-a} e^{-b \|x\|}$ ($a \ge 0$, $b > 0$), and $J$ satisfies exponential convolution decay up to threshold $M_J > (a + b) \max\{m, p\}$.
2. **Polynomial kernel decay (Theorem 2.2)**: When $0 < \sigma \le 1$, $\rho(x) \simeq (1 + \|x\|)^{-a}$ with $\max\{\theta - 1, 0\} / \min\{m, p\} < a < N / \max\{m, p\}$, and $J$ satisfies power convolution decay on $(0, N)$.
3. **Singular Riesz potential kernel $J(y) = \|y\|^{\theta - N}$ (Theorem 2.3)**: Despite $J \notin L^r(\mathbb{R}^N)$ for every $r \ge 1$, the system exhibits a sharp decay threshold at $\theta / \min\{m, p\}$:
   - **(i) Nonexistence**: For $0 < a \le \theta / \min\{m, p\}$, no positive classical solution exists.
   - **(ii) Existence**: For $0 < \sigma < 1$, $\theta / \min\{m, p\} < a < N / \max\{m, p\}$, and $a(p - 1)(1 - \sigma) \ge \theta \big(1 - \frac{q}{s + 1}\big)$, positive classical solutions exist along the mortality curve $\mu \ge C$, $\lambda^{p(s+1)/q - m} \ge c \mu$.

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2506.12426/Defs.lean` | Sections 1–2, 3.2, 5 | `turingSigma`, `deathRateExponent`, `AsympEquiv`, `IsLocHolder`, `psiProfile`, `phiProfile`, `kernelConv`, `expPowerKernel`, `powerKernel`, `rieszKernel`, `IsAdmissibleKernel`, `HasExpKernelDecay`, `HasPowerKernelDecay`, `IsPositiveClassicalSolution`, `IsSingularEllipticSolution` |
| `Papers/arxiv-2506.12426/KernelHolder.lean` | Section 2, Lemma 3.1, Appendix | Benchmark kernel admissibility and $L^p$ properties; Lemma 3.1 (`integrable_sub_kernel_mul_and_abs_integral_le`, `integrable_kernelConv_and_abs_sub_le`, `holderWith_kernelConv`, `memHolder_kernelConv`); `exists_memLp_not_integrable_kernelConv` |
| `Papers/arxiv-2506.12426/KernelAsymptotics.lean` | Section 3.1 (Lemmas 3.2, 3.3, 3.4) | Exponential kernel decay asymptotics (`hasExpKernelDecay_expPowerKernel`, `asympEquiv_kernelConv_psiProfile_of_hasExpKernelDecay`); power kernel decay asymptotics (`hasPowerKernelDecay_powerKernel`, `not_hasExpKernelDecay_powerKernel`, `asympEquiv_kernelConv_phiProfile_of_hasPowerKernelDecay`); Riesz potential asymptotics (`asympEquiv_kernelConv_rieszKernel_of_asympEquiv`) |
| `Papers/arxiv-2506.12426/SingularComparison.lean` | Section 3.2 (Lemmas 3.5, 3.6, 3.7) | Bounded-domain comparison (`le_on_closure_of_singularElliptic_sub_super`), whole-space comparison (`le_of_singularElliptic_sub_super_liminf`, `le_of_singularElliptic_sub_super_tendsto_zero`), explicit Laplacian barrier bounds (`psiProfile_operator_bounds`, `neg_laplacian_add_mul_phiProfile_le`), `not_exists_isSingularEllipticSolution_const_one` |
| `Papers/arxiv-2506.12426/SingularExistence.lean` | Section 3.2 (Lemma 3.8) | Whole-space singular elliptic existence, uniqueness, and asymptotic profile bounds (`existsUnique_isSingularEllipticSolution`) |
| `Papers/arxiv-2506.12426/ParameterThresholds.lean` | Section 4 (Lemma 4.2) | `IsInvariantBoxConstants`, explicit constants `boxLowerU`, `boxUpperU`, `boxLowerV`, `boxUpperV`, mortality-curve threshold theorem (`exists_mortality_thresholds_invariantBox`, `exists_mortality_thresholds_invariantBox_and_gt`), `not_exists_lambda_independent_invariantBox` |
| `Papers/arxiv-2506.12426/DecoupledOperator.lean` | Section 4 (Lemma 4.1 & fixed point) | `InProfileBox`, decoupled whole-space operator invariance (`existsUnique_decoupled_and_inProfileBox`), compact Schauder fixed-point theorem on balls (`exists_ball_fixedPoint_decoupled`) |
| `Papers/arxiv-2506.12426/ExhaustingBalls.lean` | Section 2 (Theorem 2.1), Section 4 | Exhausting-ball $C^{2,\nu}$ convergence engine (`exists_isPositiveClassicalSolution_of_profile_conv`), Theorem 2.1 (`exists_isPositiveClassicalSolution_expKernel`), $\mathbb{R}^3$ witness (`expKernel_existence_witness_dim3`) |
| `Papers/arxiv-2506.12426/RieszNonexistence.lean` | Section 2 (Theorem 2.3(i)), Section 6 | Subsolution activator lower bound, Riesz tail divergence, Theorem 2.3(i) (`not_exists_isPositiveClassicalSolution_rieszKernel`), $\mathbb{R}^3$ witnesses (`rieszKernel_nonexistence_witness_dim3`, `exists_admissible_rieszKernel_nonexistence_dim3`) |
| `Papers/arxiv-2506.12426/PowerAndRiesz.lean` | Section 2 (Theorems 2.2, 2.3(ii)), Sections 5–6 | Theorem 2.2 (`exists_isPositiveClassicalSolution_powerKernel`), Theorem 2.3(ii) (`exists_isPositiveClassicalSolution_rieszKernel`), combined dichotomy (`rieszKernel_dichotomy`), threshold remarks, $\mathbb{R}^3$ witnesses (`powerKernel_existence_witness_dim3`, `rieszKernel_existence_witness_dim3`) |
| `Papers/arxiv-2506.12426.lean` | Umbrella | Re-exports all ten modules above |

## Verification Notes

Concrete multidimensional witnesses in $\mathbb{R}^3$ verify joint satisfiability of all hypotheses for Theorem 2.1, Theorem 2.2, Theorem 2.3(i), and Theorem 2.3(ii). Three minor hypothesis and quantifier refinements in Lemmas 3.1, 3.8, and 4.2 are documented with formalized counterexamples in `## Formalization Notes`.
